module

public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DetTensorMap
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FiberIso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
import TauCeti.AlgebraicGeometry.LineBundle.Power
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Determinant of a Vector Bundle Twisted by a Line Bundle

Proves `det_tensor_invertible`: for a finite locally free sheaf `E` of constant rank `r` and an
invertible sheaf `L` on a scheme `S`,
`det (E ⊗ L) = det E * L ^ r` in `LineBundleClass S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Determinant of a vector bundle twisted by a line bundle**:
for a finite locally free sheaf `E` of constant rank `r` and an invertible sheaf `L` on `S`,
`det (E ⊗ L) = det E * L ^ r` in `LineBundleClass S`. -/
theorem det_tensor_invertible {S : Scheme.{0}} (E : FiniteLocallyFreeSheaf S)
    (L : InvertibleSheaf S) {r : ℕ} (hr : ∀ x : S, E.rank x = r) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det
      (E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj L)) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det E) * (LineBundleClass.mk L) ^ r := by
  let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
  let E_m : SMod S := E.obj; let L_m : SMod S := L.obj; let EL_m : SMod S := E_m ⊗ L_m
  let Tgt : SMod S := (SheafOfModules.exteriorPower S.sheaf r).obj EL_m
  let presheafPhi : (PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val ⊗
      TauCeti.tensorPow L_m.val r ⟶ Tgt.val :=
    { app := fun U ↦ detTensorSecMap E L r U.unop
      naturality := fun {U V} f ↦ by
        apply ModuleCat.hom_ext
        let g : ↥(⋀[S.sheaf.obj.obj U]^r ↑(E_m.val.obj U)) ⊗[S.sheaf.obj.obj U]
            ↑((TauCeti.tensorPow L_m.val r).obj U) →ₗ[S.sheaf.obj.obj U]
            ↑((ModuleCat.restrictScalars (S.sheaf.obj.map f).hom).obj (Tgt.val.obj V)) :=
          (((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val ⊗
              TauCeti.tensorPow L_m.val r).map f ≫
            (ModuleCat.restrictScalars (S.sheaf.obj.map f).hom).map
              (detTensorSecMap E L r V.unop)).hom
        let h : ↥(⋀[S.sheaf.obj.obj U]^r ↑(E_m.val.obj U)) ⊗[S.sheaf.obj.obj U]
            ↑((TauCeti.tensorPow L_m.val r).obj U) →ₗ[S.sheaf.obj.obj U]
            ↑((ModuleCat.restrictScalars (S.sheaf.obj.map f).hom).obj (Tgt.val.obj V)) :=
          (detTensorSecMap E L r U.unop ≫ Tgt.val.map f).hom
        change g = h
        apply TensorProduct.ext'; intro w p
        refine Submodule.span_induction (s := Set.range (exteriorPower.ιMulti (S.sheaf.obj.obj U) r))
          (hx := exteriorPower.mem_span_ιMulti w) ?_ (by simp)
          (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂])
          (fun c w₁ _ ih ↦ by
            have hsm : (c • w₁) ⊗ₜ[S.sheaf.obj.obj U] p = c • (w₁ ⊗ₜ[S.sheaf.obj.obj U] p) :=
              TensorProduct.smul_tmul' c w₁ p
            rw [hsm, _root_.map_smul, _root_.map_smul, ih])
        rintro _ ⟨e, rfl⟩
        let q := tensorPowValObjEquiv L_m U.unop r p
        rw [show p = (tensorPowValObjEquiv L_m U.unop r).symm q from (LinearEquiv.symm_apply_apply _ p).symm]
        refine modTensorPow_induction r
          (fun y ↦ g (exteriorPower.ιMulti (S.sheaf.obj.obj U) r e ⊗ₜ[S.sheaf.obj.obj U]
              (tensorPowValObjEquiv L_m U.unop r).symm y) =
            h (exteriorPower.ιMulti (S.sheaf.obj.obj U) r e ⊗ₜ[S.sheaf.obj.obj U]
              (tensorPowValObjEquiv L_m U.unop r).symm y))
          (by simp)
          (fun a b ha hb ↦ by rw [map_add, TensorProduct.tmul_add, map_add, map_add, ha, hb])
          (fun c a ha ↦ by rw [_root_.map_smul, TensorProduct.tmul_smul, _root_.map_smul, _root_.map_smul, ha])
          (fun l ↦ ?_) q
        have hmap_mk : ∀ (k : ℕ) (l' : Fin k → L_m.val.obj U),
            tensorPowValObjEquiv L_m V.unop k ((TauCeti.tensorPow L_m.val k).map f
              ((tensorPowValObjEquiv L_m U.unop k).symm (modTensorPowMk l'))) =
            modTensorPowMk (fun i ↦ L_m.val.map f (l' i)) := by
          intro k; induction k with
          | zero => intro _; exact map_one (S.sheaf.obj.map f).hom
          | succ k ih =>
            intro l'
            change (L_m.val.map f (l' 0)) ⊗ₜ[S.sheaf.obj.obj V]
              (tensorPowValObjEquiv L_m V.unop k ((TauCeti.tensorPow L_m.val k).map f
                ((tensorPowValObjEquiv L_m U.unop k).symm (modTensorPowMk (fun i ↦ l' i.succ))))) =
              (L_m.val.map f (l' 0)) ⊗ₜ[S.sheaf.obj.obj V]
                modTensorPowMk (fun i ↦ L_m.val.map f (l' i.succ))
            rw [ih (fun i ↦ l' i.succ)]; rfl
        change detTensorSecMap E L r V.unop (((PresheafOfModulesOfCommRing.exteriorPower r).obj
            E_m.val).map f (ModuleCat.exteriorPower.mk (M := ModuleCat.of (S.sheaf.obj.obj U)
              (E_m.val.obj U)) e) ⊗ₜ[S.sheaf.obj.obj V]
            (TauCeti.tensorPow L_m.val r).map f ((tensorPowValObjEquiv L_m U.unop r).symm
              (modTensorPowMk l))) =
          Tgt.val.map f (detTensorSecMap E L r U.unop (ModuleCat.exteriorPower.mk
            (M := ModuleCat.of (S.sheaf.obj.obj U) (E_m.val.obj U)) e ⊗ₜ[S.sheaf.obj.obj U]
              (tensorPowValObjEquiv L_m U.unop r).symm (modTensorPowMk l)))
        rw [detTensorSecMap_mk E L r U.unop e l]
        erw [SheafOfModules.exteriorPower_obj_map_mk]
        have hres : (fun k : Fin r ↦ EL_m.val.map f (sheafTensorMk E_m L_m U.unop (e k) (l k))) =
            fun k ↦ sheafTensorMk E_m L_m V.unop (E_m.val.map f (e k)) (L_m.val.map f (l k)) :=
          funext fun k ↦ (ConcreteCategory.congr_hom
            ((Functor.LaxMonoidal.μ (SheafOfModules.forget R) E_m L_m).naturality f)
            (e k ⊗ₜ[S.sheaf.obj.obj U] l k)).symm
        erw [hres, ← detTensorSecMap_mk E L r V.unop]
        congr 1
        rw [PresheafOfModulesOfCommRing.exteriorPower_obj_map_mk]
        congr 1
        apply (tensorPowValObjEquiv L_m V.unop r).injective
        rw [LinearEquiv.apply_symm_apply, hmap_mk]; rfl }
  let Fsh := PresheafOfModules.sheafification (𝟙 R.obj)
  let adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction S.sheaf
  let G := SheafOfModules.forget R
  let eSrcSh : ((SheafOfModules.exteriorPower S.sheaf r).obj E_m) ⊗ TauCeti.tensorPow L_m r ≅
      Fsh.obj ((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val ⊗
        TauCeti.tensorPow L_m.val r) :=
    ((SheafOfModules.exteriorPowerIso r E_m) ⊗ᵢ (sheafifyTensorPowIso L_m r).symm) ≪≫
      Functor.Monoidal.μIso Fsh _ _
  let Φ : ((SheafOfModules.exteriorPower S.sheaf r).obj E_m) ⊗ TauCeti.tensorPow L_m r ⟶ Tgt :=
    eSrcSh.hom ≫ (adj.homEquiv _ _).symm presheafPhi
  have hΦ_eval_U : ∀ (U : S.Opens) (e : Fin r → E_m.val.obj (op U)) (l : Fin r → L_m.val.obj (op U)),
      Φ.val.app (op U) (sheafTensorMk ((SheafOfModules.exteriorPower S.sheaf r).obj E_m)
        (TauCeti.tensorPow L_m r) U
        (E_m.exteriorPowerMk (R := S.sheaf) (op U) e) (sheafTensorPowMk L_m U l)) =
      EL_m.exteriorPowerMk (R := S.sheaf) (op U) (fun k ↦ sheafTensorMk E_m L_m U (e k) (l k)) := by
    intro U e l
    have hcomm : ((adj.unit.app ((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val) ≫
        G.map (SheafOfModules.exteriorPowerIso r E_m).inv) ⊗ₘ
        (adj.unit.app (TauCeti.tensorPow L_m.val r) ≫ G.map (sheafifyTensorPowIso L_m r).hom)) ≫
        Functor.LaxMonoidal.μ G _ _ ≫ G.map Φ = presheafPhi := by
      have h1 : ((adj.unit.app _ ≫ G.map (SheafOfModules.exteriorPowerIso r E_m).inv) ⊗ₘ
          (adj.unit.app _ ≫ G.map (sheafifyTensorPowIso L_m r).hom)) ≫
          Functor.LaxMonoidal.μ G _ _ = adj.unit.app _ ≫ G.map eSrcSh.inv := by
        rw [← tensorHom_comp_tensorHom, Category.assoc, Functor.LaxMonoidal.μ_natural G,
          ← Category.assoc, ← sheafification_unit_comp_μ_inv, Category.assoc, ← G.map_comp]; rfl
      rw [← Category.assoc, h1, Category.assoc, ← G.map_comp]
      change adj.unit.app _ ≫ G.map (eSrcSh.inv ≫ eSrcSh.hom ≫ (adj.homEquiv _ _).symm presheafPhi) = _
      rw [Iso.inv_hom_id_assoc]
      exact (adj.homEquiv _ _).apply_symm_apply presheafPhi
    let mkE := ModuleCat.exteriorPower.mk (M := ModuleCat.of (S.sheaf.obj.obj (op U)) (E_m.val.obj (op U))) e
    let x0 : ((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val ⊗
        TauCeti.tensorPow L_m.val r).obj (op U) :=
      mkE ⊗ₜ[S.sheaf.obj.obj (op U)] (tensorPowValObjEquiv L_m U r).symm (modTensorPowMk l)
    have heval := congrArg (fun (φ : (PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val ⊗
        TauCeti.tensorPow L_m.val r ⟶ G.obj Tgt) ↦ φ.app (op U) x0) hcomm
    have hE : (adj.unit.app ((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val) ≫
        G.map (SheafOfModules.exteriorPowerIso r E_m).inv).app (op U) mkE =
        E_m.exteriorPowerMk (R := S.sheaf) (op U) e := by
      rw [SheafOfModules.exteriorPowerMk_def]
      change (SheafOfModules.exteriorPowerIso r E_m).inv.val.app (op U) ((adj.unit.app _).app (op U) _) = _
      rw [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app]; rfl
    have hL : (adj.unit.app (TauCeti.tensorPow L_m.val r) ≫
        G.map (sheafifyTensorPowIso L_m r).hom).app (op U)
        ((tensorPowValObjEquiv L_m U r).symm (modTensorPowMk l)) = sheafTensorPowMk L_m U l :=
      sheafifyTensorPowIso_hom_unit_mk L_m U r l
    have hLhs : (((adj.unit.app ((PresheafOfModulesOfCommRing.exteriorPower r).obj E_m.val) ≫
        G.map (SheafOfModules.exteriorPowerIso r E_m).inv) ⊗ₘ
        (adj.unit.app (TauCeti.tensorPow L_m.val r) ≫ G.map (sheafifyTensorPowIso L_m r).hom)) ≫
        Functor.LaxMonoidal.μ G _ _ ≫ G.map Φ).app (op U) x0 =
        Φ.val.app (op U) (sheafTensorMk ((SheafOfModules.exteriorPower S.sheaf r).obj E_m)
          (TauCeti.tensorPow L_m r) U
          (E_m.exteriorPowerMk (R := S.sheaf) (op U) e) (sheafTensorPowMk L_m U l)) := by
      change Φ.val.app (op U) ((Functor.LaxMonoidal.μ G _ _).app (op U)
        (((adj.unit.app _ ≫ G.map (SheafOfModules.exteriorPowerIso r E_m).inv).app (op U) mkE) ⊗ₜ[
            S.sheaf.obj.obj (op U)]
          ((adj.unit.app _ ≫ G.map (sheafifyTensorPowIso L_m r).hom).app (op U)
            ((tensorPowValObjEquiv L_m U r).symm (modTensorPowMk l))))) = _
      rw [hE, hL]; rfl
    exact hLhs.symm.trans (heval.trans (detTensorSecMap_mk E L r U e l))
  have hΦ_iso : IsIso Φ := by
    let SrcMod : SMod S := ((SheafOfModules.exteriorPower S.sheaf r).obj E_m) ⊗ TauCeti.tensorPow L_m r
    let ΦS : (show S.Modules from SrcMod) ⟶ (show S.Modules from Tgt) := Φ
    change IsIso ΦS
    apply isIso_of_stalkₗ_bijective ΦS; intro x
    let R_x := ↑(TopCat.Presheaf.stalk S.sheaf.obj x)
    let eSrc_x : ↑(TopCat.Presheaf.stalk SrcMod.val.presheaf x) ≃ₗ[R_x]
        (⋀[R_x]^r ↑(TopCat.Presheaf.stalk E_m.val.presheaf x)) ⊗[R_x]
          modTensorPow R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) r :=
      (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf _ _ x).trans
        (TensorProduct.congr (E_m.exteriorPowerStalkEquiv (R := S.sheaf) x r)
          (tensorPowStalkEquiv L_m x r))
    let eTgt_x : ↑(TopCat.Presheaf.stalk Tgt.val.presheaf x) ≃ₗ[R_x]
        ⋀[R_x]^r (↑(TopCat.Presheaf.stalk E_m.val.presheaf x) ⊗[R_x]
          ↑(TopCat.Presheaf.stalk L_m.val.presheaf x)) :=
      (EL_m.exteriorPowerStalkEquiv (R := S.sheaf) x r).trans
        (LinearEquiv.exteriorPower (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf E_m L_m x) r)
    let Φ_x : (⋀[R_x]^r ↑(TopCat.Presheaf.stalk E_m.val.presheaf x)) ⊗[R_x]
          modTensorPow R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) r →ₗ[R_x]
        ⋀[R_x]^r (↑(TopCat.Presheaf.stalk E_m.val.presheaf x) ⊗[R_x]
          ↑(TopCat.Presheaf.stalk L_m.val.presheaf x)) :=
      (eTgt_x.toLinearMap.comp (Scheme.Modules.Hom.stalkₗ ΦS x)).comp eSrc_x.symm.toLinearMap
    have hΦ_x_eval : ∀ (m : Fin r → ↑(TopCat.Presheaf.stalk E_m.val.presheaf x))
        (l : Fin r → ↑(TopCat.Presheaf.stalk L_m.val.presheaf x)),
        Φ_x (exteriorPower.ιMulti R_x r m ⊗ₜ[R_x] modTensorPowMk l) =
          exteriorPower.ιMulti R_x r (fun i ↦ m i ⊗ₜ[R_x] l i) := by
      intro m l
      choose Um hxUm sm hsm using fun i : Fin r ↦ TopCat.Presheaf.exists_germ_eq E_m.val.presheaf (m i)
      choose Ul hxUl sl hsl using fun i : Fin r ↦ TopCat.Presheaf.exists_germ_eq L_m.val.presheaf (l i)
      let U : S.Opens := (Finset.univ.inf Um) ⊓ (Finset.univ.inf Ul)
      have hinf : ∀ (F : Fin r → S.Opens), (∀ i, x ∈ F i) → x ∈ Finset.univ.inf F := fun F hF ↦
        Finset.induction_on (s := Finset.univ) (motive := fun s ↦ x ∈ s.inf F) trivial
          (fun a _ _ hs ↦ by rw [Finset.inf_insert]; exact ⟨hF a, hs⟩)
      have hxU : x ∈ U := ⟨hinf Um hxUm, hinf Ul hxUl⟩
      let sm' : Fin r → E_m.val.obj (op U) := fun i ↦
        E_m.val.presheaf.map (homOfLE (inf_le_left.trans (Finset.inf_le (Finset.mem_univ i)))).op (sm i)
      let sl' : Fin r → L_m.val.obj (op U) := fun i ↦
        L_m.val.presheaf.map (homOfLE (inf_le_right.trans (Finset.inf_le (Finset.mem_univ i)))).op (sl i)
      have hm' : m = fun i ↦ TopCat.Presheaf.germ E_m.val.presheaf U x hxU (sm' i) :=
        funext fun i ↦ ((TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans (hsm i)).symm
      have hl' : l = fun i ↦ TopCat.Presheaf.germ L_m.val.presheaf U x hxU (sl' i) :=
        funext fun i ↦ ((TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans (hsl i)).symm
      rw [hm', hl']
      have hsrc : eSrc_x.symm (exteriorPower.ιMulti R_x r
            (fun i ↦ TopCat.Presheaf.germ E_m.val.presheaf U x hxU (sm' i)) ⊗ₜ[R_x]
          modTensorPowMk (fun i ↦ TopCat.Presheaf.germ L_m.val.presheaf U x hxU (sl' i))) =
          TopCat.Presheaf.germ SrcMod.val.presheaf U x hxU
            (sheafTensorMk ((SheafOfModules.exteriorPower S.sheaf r).obj E_m)
              (TauCeti.tensorPow L_m r) U
              (E_m.exteriorPowerMk (R := S.sheaf) (op U) sm') (sheafTensorPowMk L_m U sl')) := by
        apply eSrc_x.injective; rw [LinearEquiv.apply_symm_apply]
        simp only [eSrc_x, LinearEquiv.trans_apply]
        have hg : (TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf _ _ x)
            (TopCat.Presheaf.germ SrcMod.val.presheaf U x hxU
              (sheafTensorMk _ _ U (E_m.exteriorPowerMk (R := S.sheaf) (op U) sm')
                (sheafTensorPowMk L_m U sl'))) = _ :=
          TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf
            ((SheafOfModules.exteriorPower S.sheaf r).obj E_m) (TauCeti.tensorPow L_m r) x U hxU
            (E_m.exteriorPowerMk (R := S.sheaf) (op U) sm') (sheafTensorPowMk L_m U sl')
        rw [hg]; simp only [TensorProduct.congr_tmul]; congr 1
        · erw [← E_m.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := S.sheaf) x r U hxU,
            LinearEquiv.apply_symm_apply]; rfl
        · exact (tensorPowStalkEquiv_germ_mk L_m x U hxU r sl').symm
      change eTgt_x (Scheme.Modules.Hom.stalkₗ ΦS x (eSrc_x.symm _)) = _
      rw [hsrc]
      have hstalk_eval : Scheme.Modules.Hom.stalkₗ ΦS x (TopCat.Presheaf.germ SrcMod.val.presheaf U x hxU
            (sheafTensorMk ((SheafOfModules.exteriorPower S.sheaf r).obj E_m)
              (TauCeti.tensorPow L_m r) U
              (E_m.exteriorPowerMk (R := S.sheaf) (op U) sm') (sheafTensorPowMk L_m U sl'))) =
          TopCat.Presheaf.germ Tgt.val.presheaf U x hxU
            (EL_m.exteriorPowerMk (R := S.sheaf) (op U)
              (fun k ↦ sheafTensorMk E_m L_m U (sm' k) (sl' k))) := by
        erw [Hom.stalkₗ_germ]
        exact congrArg (TopCat.Presheaf.germ Tgt.val.presheaf U x hxU) (hΦ_eval_U U sm' sl')
      rw [hstalk_eval]; simp only [eTgt_x, LinearEquiv.trans_apply]
      erw [← EL_m.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := S.sheaf) x r U hxU,
        LinearEquiv.apply_symm_apply, LinearEquiv.exteriorPower_apply_ιMulti]
      congr 1; funext i
      exact TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf E_m L_m x U hxU (sm' i) (sl' i)
    let Lflf := (InvertibleSheaf.toFiniteLocallyFree S).obj L
    have : Nontrivial R_x := inferInstanceAs (Nontrivial (S.presheaf.stalk x))
    have : Module.Free R_x ↑(TopCat.Presheaf.stalk E_m.val.presheaf x) :=
      inferInstanceAs (Module.Free (S.presheaf.stalk x) (E.obj.presheaf.stalk x))
    have : Module.Finite R_x ↑(TopCat.Presheaf.stalk E_m.val.presheaf x) :=
      inferInstanceAs (Module.Finite (S.presheaf.stalk x) (E.obj.presheaf.stalk x))
    have : Module.Free R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
      inferInstanceAs (Module.Free (S.presheaf.stalk x) (Lflf.obj.presheaf.stalk x))
    have : Module.Finite R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
      inferInstanceAs (Module.Finite (S.presheaf.stalk x) (Lflf.obj.presheaf.stalk x))
    let bE : Module.Basis (Fin r) R_x ↑(TopCat.Presheaf.stalk E_m.val.presheaf x) :=
      Module.finBasisOfFinrankEq R_x _ ((E.finrank_stalk x).trans (hr x))
    have hLrk : Module.finrank R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) = 1 :=
      (Lflf.finrank_stalk x).trans (InvertibleSheaf.rank_toFiniteLocallyFree_apply L x)
    let bL : Module.Basis PUnit.{1} R_x ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
      (Module.finBasisOfFinrankEq R_x _ hLrk).reindex (Equiv.equivPUnit (Fin 1))
    have hbij := exteriorPower_tensor_rankOne_stalk_bijective bE bL Φ_x hΦ_x_eval
    have heq : Scheme.Modules.Hom.stalkₗ ΦS x =
        (eTgt_x.symm.toLinearMap.comp Φ_x).comp eSrc_x.toLinearMap := by
      ext v
      exact ((eTgt_x.symm_apply_apply (Scheme.Modules.Hom.stalkₗ ΦS x (eSrc_x.symm (eSrc_x v)))).trans
        (congrArg (Scheme.Modules.Hom.stalkₗ ΦS x) (eSrc_x.symm_apply_apply v))).symm
    rw [heq]; exact (eTgt_x.symm.bijective.comp hbij).comp eSrc_x.bijective
  let E_fr : FiniteLocallyFreeSheaf.FixedRank S r :=
    ⟨E, (FiniteLocallyFreeSheaf.isConstantRank_iff E r).mpr hr⟩
  let EL : FiniteLocallyFreeSheaf S := E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj L
  have hEL_rk : ∀ x : S, EL.rank x = r := fun x ↦ by
    change (E ⊗ (InvertibleSheaf.toFiniteLocallyFree S).obj L).rank x = r
    rw [FiniteLocallyFreeSheaf.rank_tensor_apply, hr x,
      InvertibleSheaf.rank_toFiniteLocallyFree_apply, mul_one]
  let EL_fr : FiniteLocallyFreeSheaf.FixedRank S r :=
    ⟨EL, (FiniteLocallyFreeSheaf.isConstantRank_iff EL r).mpr hEL_rk⟩
  let e1 : ((FiniteLocallyFreeSheaf.det E) ⊗ TauCeti.tensorPow L r).obj ≅
      (((SheafOfModules.exteriorPower S.sheaf r).obj E_m) ⊗ TauCeti.tensorPow L_m r : SMod S) :=
    (((SheafOfModules.isInvertible S).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant E_fr) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E_fr)) ⊗ᵢ invTensorPowObjIso L r)
  let e2 : (Tgt : S.Modules) ≅ (FiniteLocallyFreeSheaf.det EL).obj :=
    eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj EL_fr).symm ≪≫
      ((SheafOfModules.isInvertible S).ι.mapIso (FiniteLocallyFreeSheaf.detIsoDeterminant EL_fr)).symm
  have heq : LineBundleClass.mk (FiniteLocallyFreeSheaf.det EL) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det E ⊗ TauCeti.tensorPow L r) :=
    LineBundleClass.mk_eq_mk_iff.mpr ⟨(e1 ≪≫ @asIso _ _ _ _ Φ hΦ_iso ≪≫ e2).symm⟩
  rw [heq, LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
