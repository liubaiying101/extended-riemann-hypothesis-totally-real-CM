module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux2
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for AbelianOmegaPullback (Part 4)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma exteriorPower_sq_add_eq_zero {R : Type u} [CommRing R] (N₀ : ModuleCat.{u} R)
    [Module.Projective R N₀] (θ : N₀.exteriorPower 2)
    (hθ : ModuleCat.exteriorPower.map (biprod.inl + biprod.inr : N₀ ⟶ N₀ ⊞ N₀) 2 θ =
      ModuleCat.exteriorPower.map (biprod.inl : N₀ ⟶ N₀ ⊞ N₀) 2 θ +
        ModuleCat.exteriorPower.map (biprod.inr : N₀ ⟶ N₀ ⊞ N₀) 2 θ) :
    θ = 0 := by
  let P := N₀ ⊞ N₀
  let πT : TensorPower R 2 P →ₗ[R] TensorPower R 2 N₀ :=
    PiTensorProduct.map (Fin.cases (motive := fun _ ↦ (↑P →ₗ[R] ↑N₀))
      (biprod.fst : P ⟶ N₀).hom fun _ ↦ (biprod.snd : P ⟶ N₀).hom)
  have hdiag (g : N₀ ⟶ P) : πT.comp ((PiTensorProduct.map fun _ : Fin 2 ↦ g.hom).comp
      (exteriorPower.toTensorPower R N₀ 2)) =
      (PiTensorProduct.map (Fin.cases (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
        ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
        fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom)).comp
        (exteriorPower.toTensorPower R N₀ 2) := by
    have hpi : πT.comp (PiTensorProduct.map fun _ : Fin 2 ↦ g.hom) =
        PiTensorProduct.map (Fin.cases (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
          ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
          fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom) := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
      change πT ((PiTensorProduct.map fun _ : Fin 2 ↦ g.hom) (PiTensorProduct.tprod R v)) =
        (PiTensorProduct.map (Fin.cases (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
          ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
          fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom)) (PiTensorProduct.tprod R v)
      dsimp only [πT]
      rw [PiTensorProduct.map_tprod (fun _ : Fin 2 ↦ g.hom) v,
        PiTensorProduct.map_tprod (Fin.cases (motive := fun _ ↦ (↑P →ₗ[R] ↑N₀))
          (biprod.fst : P ⟶ N₀).hom fun _ ↦ (biprod.snd : P ⟶ N₀).hom) (fun i ↦ g.hom (v i)),
        PiTensorProduct.map_tprod (Fin.cases (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
          ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
          fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom) v]
      congr 1; funext i; fin_cases i <;> rfl
    rw [← LinearMap.comp_assoc, hpi]
  have h1 : πT (exteriorPower.toTensorPower R P 2
      (ModuleCat.exteriorPower.map (biprod.inl + biprod.inr : N₀ ⟶ P) 2 θ)) =
      exteriorPower.toTensorPower R N₀ 2 θ := by
    change πT ((exteriorPower.toTensorPower R P 2 ∘ₗ
      exteriorPower.map 2 (biprod.inl + biprod.inr : N₀ ⟶ P).hom) θ) = _
    rw [exteriorPower.toTensorPower_comp_map]
    change (πT.comp ((PiTensorProduct.map fun _ : Fin 2 ↦ (biprod.inl + biprod.inr : N₀ ⟶ P).hom).comp
      (exteriorPower.toTensorPower R N₀ 2))) θ = _
    rw [hdiag]
    have hid0 : (biprod.fst : P ⟶ N₀).hom.comp (biprod.inl + biprod.inr : N₀ ⟶ P).hom =
        LinearMap.id := by
      rw [← ModuleCat.hom_comp, Preadditive.add_comp, biprod.inl_fst, biprod.inr_fst, add_zero,
        ModuleCat.hom_id]
    have hid1 : (biprod.snd : P ⟶ N₀).hom.comp (biprod.inl + biprod.inr : N₀ ⟶ P).hom =
        LinearMap.id := by
      rw [← ModuleCat.hom_comp, Preadditive.add_comp, biprod.inl_snd, biprod.inr_snd, zero_add,
        ModuleCat.hom_id]
    have hmap : PiTensorProduct.map (Fin.cases (n := 1) (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
        ((biprod.fst : P ⟶ N₀).hom.comp (biprod.inl + biprod.inr : N₀ ⟶ P).hom)
        fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp (biprod.inl + biprod.inr : N₀ ⟶ P).hom) =
        (LinearMap.id : TensorPower R 2 N₀ →ₗ[R] TensorPower R 2 N₀) := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
      rw [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
        LinearMap.compMultilinearMap_apply, LinearMap.id_apply]
      congr 1; funext i; fin_cases i
      · exact congrFun (congrArg DFunLike.coe hid0) (v 0)
      · exact congrFun (congrArg DFunLike.coe hid1) (v 1)
    rw [hmap, LinearMap.id_comp]
  have h0_zero (g : N₀ ⟶ P) (idx : Fin 2)
      (hz : (Fin.cases (n := 1) (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
          ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
          fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom) idx = 0) :
      πT (exteriorPower.toTensorPower R P 2 (ModuleCat.exteriorPower.map g 2 θ)) = 0 := by
    change πT ((exteriorPower.toTensorPower R P 2 ∘ₗ exteriorPower.map 2 g.hom) θ) = 0
    rw [exteriorPower.toTensorPower_comp_map]
    change (πT.comp ((PiTensorProduct.map fun _ : Fin 2 ↦ g.hom).comp
      (exteriorPower.toTensorPower R N₀ 2))) θ = 0
    rw [hdiag]
    have hmap : PiTensorProduct.map (Fin.cases (n := 1) (motive := fun _ ↦ (↑N₀ →ₗ[R] ↑N₀))
        ((biprod.fst : P ⟶ N₀).hom.comp g.hom)
        fun _ ↦ (biprod.snd : P ⟶ N₀).hom.comp g.hom) =
        (0 : TensorPower R 2 N₀ →ₗ[R] TensorPower R 2 N₀) := by
      refine PiTensorProduct.ext (MultilinearMap.ext fun v ↦ ?_)
      dsimp only [LinearMap.compMultilinearMap_apply, LinearMap.zero_apply]
      rw [PiTensorProduct.map_tprod]
      exact MultilinearMap.map_coord_zero (PiTensorProduct.tprod R) idx
        (congrFun (congrArg DFunLike.coe hz) (v idx))
    rw [hmap]; rfl
  have h01 := h0_zero (biprod.inl : N₀ ⟶ P) 1
    (by change (biprod.snd : P ⟶ N₀).hom.comp (biprod.inl : N₀ ⟶ P).hom = 0
        rw [← ModuleCat.hom_comp, biprod.inl_snd, ModuleCat.hom_zero])
  have h02 := h0_zero (biprod.inr : N₀ ⟶ P) 0
    (by change (biprod.fst : P ⟶ N₀).hom.comp (biprod.inr : N₀ ⟶ P).hom = 0
        rw [← ModuleCat.hom_comp, biprod.inr_fst, ModuleCat.hom_zero])
  have htot : exteriorPower.toTensorPower R N₀ 2 θ = 0 := by
    have hadd1 : ∀ u v : P.exteriorPower 2, exteriorPower.toTensorPower R P 2 (u + v) =
        exteriorPower.toTensorPower R P 2 u + exteriorPower.toTensorPower R P 2 v :=
      fun u v ↦ _root_.map_add _ u v
    rw [← h1, hθ, hadd1, _root_.map_add, h01, h02, add_zero]
  exact exteriorPower.toTensorPower_injective_of_projective (R := R) (M := N₀)
    (htot.trans (LinearMap.map_zero _).symm)


def twoIso {R : Type u} [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    (M : ModuleCat.{u} R)
    (eY : (Scheme.Modules.pullback (Y ↘ Spec (.of R))).obj (tilde (R := .of R) M) ≅
      Y.relativeDifferentials R) :
    (Scheme.Modules.pullback (Y ↘ Spec (.of R))).obj (tilde (R := .of R) (M.exteriorPower 2)) ≅
      TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) 2 :=
  (Scheme.Modules.pullback (Y ↘ Spec (.of R))).mapIso
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := .of R) 2 M) ≪≫
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison (Y ↘ Spec (.of R)) 2).app
      (tilde (R := .of R) M)) ≪≫
    (SheafOfModules.exteriorPower Y.sheaf 2).mapIso eY ≪≫
    eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R Y 2).symm

def eTwoY {R : Type u} [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    [IsIso (Y ↘ Spec (.of R)).appTop] (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (eY : (Scheme.Modules.pullback (Y ↘ Spec (.of R))).obj (tilde (R := .of R) M) ≅
      Y.relativeDifferentials R) :
    M.exteriorPower 2 ≃ₗ[R]
      Γ(TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) 2, ⊤) :=
  have ⟨_, _⟩ := finite_projective_exteriorPower M 2
  (tildeToTopEquiv (M.exteriorPower 2)).trans
    ((pullbackSectionsTildeEquiv (Y ↘ Spec (.of R)) (M.exteriorPower 2)).trans
      (isoLinearEquivTop Y (twoIso Y M eY)))

lemma pullbackSectionsLE_congr_comp {X P S : Scheme.{u}}
    (g : P ⟶ X) (π : X ⟶ S) (πP : P ⟶ S) (hg : g ≫ π = πP)
    (N : S.Modules) (s : Γ(N, ⊤)) :
    (((Scheme.Modules.pullbackCongr hg.symm).hom.app N ≫
        ((Scheme.Modules.pullbackComp g π).app N).inv).app ⊤)
        (πP.pullbackSectionsLE N ⊤ ⊤ πP.preimage_top.ge s) =
      g.pullbackSectionsLE ((Scheme.Modules.pullback π).obj N) ⊤ ⊤ g.preimage_top.ge
        (π.pullbackSectionsLE N ⊤ ⊤ π.preimage_top.ge s) := by
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSectionsLE_congr πP N ⊤ ⊤ πP.preimage_top.ge hg.symm s]
  exact Scheme.Hom.pullbackSectionsLE_comp π N ⊤ g ⊤ π.preimage_top.ge g.preimage_top.ge s

lemma pullbackComparison_pullbackSectionsLE_mk {Y Z : Scheme.{u}} (h : Y ⟶ Z)
    (N : Z.Modules) (v : Fin 2 → Γ(N, ⊤)) :
    ((Scheme.Modules.pullbackExteriorPowerComparison h 2).app N).app ⊤
        (h.pullbackSectionsLE ((SheafOfModules.exteriorPower Z.sheaf 2).obj N) ⊤ ⊤
          h.preimage_top.ge (N.exteriorPowerMk (R := Z.sheaf) (op ⊤) v)) =
      ((Scheme.Modules.pullback h).obj N).exteriorPowerMk (R := Y.sheaf) (op ⊤)
        (fun i ↦ h.pullbackSectionsLE N ⊤ ⊤ h.preimage_top.ge (v i)) := by
  have hnat := PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackExteriorPowerComparison h 2).app N).val
    (homOfLE h.preimage_top.ge).op
    (h.pullbackSections _ ⊤ (N.exteriorPowerMk (R := Z.sheaf) (op ⊤) v))
  change _ = _ at hnat
  have hpb := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    (Scheme.Modules.pullbackPushforwardAdjunction h) 2 N (op ⊤) v
  rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hpb
  erw [Scheme.Hom.pullbackSectionsLE_apply, hnat, Scheme.Hom.pullbackSections_apply, hpb,
    SheafOfModules.exteriorPower_obj_map_mk (R := Y.sheaf)]
  refine congrArg _ (funext fun i ↦ ?_)
  erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
  rfl

lemma eTwoY_mk {R : Type u} [CommRing R] (Y : Scheme.{u}) [Y.Over (Spec (.of R))]
    [IsIso (Y ↘ Spec (.of R)).appTop] (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    (eY : (Scheme.Modules.pullback (Y ↘ Spec (.of R))).obj (tilde (R := .of R) M) ≅
      Y.relativeDifferentials R) (m : Fin 2 → M) :
    eTwoY Y M eY (ModuleCat.exteriorPower.mk m) =
      (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y 2).symm).app ⊤
        ((Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op ⊤)
          (fun i ↦ eY.hom.app ⊤ ((Y ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M)
            ⊤ ⊤ (Y ↘ Spec (.of R)).preimage_top.ge (tilde.toOpen (R := .of R) M ⊤ (m i))))) := by
  let πY := Y ↘ Spec (.of R)
  let tM := tilde (R := .of R) M
  let tPowM := tilde (R := .of R) (M.exteriorPower 2)
  change ((Scheme.Modules.pullback πY).map
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := .of R) 2 M).hom ≫
    ((Scheme.Modules.pullbackExteriorPowerComparison πY 2).app tM ≫
      ((SheafOfModules.exteriorPower Y.sheaf 2).map eY.hom ≫
        eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y 2).symm))).app ⊤
      (πY.pullbackSectionsLE tPowM ⊤ ⊤ πY.preimage_top.ge
        (tilde.toOpen (R := .of R) (M.exteriorPower 2) ⊤ (ModuleCat.exteriorPower.mk m))) = _
  have h1 := Scheme.Hom.pullbackSectionsLE_naturality πY tPowM ⊤ ⊤ πY.preimage_top.ge
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := .of R) 2 M).hom
    (tilde.toOpen (R := .of R) (M.exteriorPower 2) ⊤ (ModuleCat.exteriorPower.mk m))
  have h2 := TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_hom_toOpen_mk (R := .of R) 2 M ⊤ m
  have h3 := pullbackComparison_pullbackSectionsLE_mk πY tM
    (fun i ↦ tilde.toOpen (R := .of R) M ⊤ (m i))
  have h4 := SheafOfModules.exteriorPower_map_val_app_mk 2 eY.hom (op ⊤)
    (fun i ↦ πY.pullbackSectionsLE tM ⊤ ⊤ πY.preimage_top.ge
      (tilde.toOpen (R := .of R) M ⊤ (m i)))
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    h1, h2, h3, h4]
  rfl

lemma pullback_unit_comp_app_top {X P S : Scheme.{u}} (g : P ⟶ X)
    (π : X ⟶ S) (πP : P ⟶ S) (hg : g ≫ π = πP)
    (tM : S.Modules) (MX : X.Modules) (MP : P.Modules)
    (eA : (Scheme.Modules.pullback π).obj tM ⟶ MX)
    (ψ : (Scheme.Modules.pullback g).obj MX ⟶ MP) (s : Γ(tM, ⊤)) :
    ψ.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app MX).val.app (op ⊤)
        (eA.app ⊤ (π.pullbackSectionsLE tM ⊤ ⊤ π.preimage_top.ge s))) =
      (((Scheme.Modules.pullbackCongr hg.symm).hom.app tM ≫
          ((Scheme.Modules.pullbackComp g π).app tM).inv ≫
          (Scheme.Modules.pullback g).map eA ≫ ψ).app ⊤)
        (πP.pullbackSectionsLE tM ⊤ ⊤ πP.preimage_top.ge s) := by
  erw [← Scheme.Hom.pullbackSections_apply, ← Scheme.Hom.pullbackSectionsLE_top g MX]
  rw [← Scheme.Hom.pullbackSectionsLE_naturality g _ ⊤ ⊤ g.preimage_top.ge eA,
    ← pullbackSectionsLE_congr_comp g π πP hg tM s,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Category.assoc]

lemma cotangentMap_eA_top {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))]
    (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ (X ↘ Spec (.of R)) = (P ↘ Spec (.of R)))
    {M M' : ModuleCat.{u} R}
    (eA : (Scheme.Modules.pullback (X ↘ Spec (.of R))).obj (tilde (R := .of R) M) ≅
      X.relativeDifferentials R)
    (eP : (Scheme.Modules.pullback (P ↘ Spec (.of R))).obj (tilde (R := .of R) M') ≅
      P.relativeDifferentials R)
    (f : M ⟶ M')
    (hf : (Scheme.Modules.pullbackCongr hg.symm).hom.app (tilde (R := .of R) M) ≫
        ((Scheme.Modules.pullbackComp g (X ↘ Spec (.of R))).app (tilde (R := .of R) M)).inv ≫
        (Scheme.Modules.pullback g).map eA.hom ≫ cotangentMap R g =
      (Scheme.Modules.pullback (P ↘ Spec (.of R))).map (tilde.map f) ≫ eP.hom)
    (x : M) :
    (cotangentMap R g).app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        (X.relativeDifferentials R)).val.app (op ⊤)
      (eA.hom.app ⊤ ((X ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M) ⊤ ⊤
        (X ↘ Spec (.of R)).preimage_top.ge (tilde.toOpen (R := .of R) M ⊤ x)))) =
    eP.hom.app ⊤ ((P ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M') ⊤ ⊤
      (P ↘ Spec (.of R)).preimage_top.ge (tilde.toOpen (R := .of R) M' ⊤ (f x))) := by
  have hL := pullback_unit_comp_app_top g (X ↘ Spec (.of R)) (P ↘ Spec (.of R)) hg
    (tilde (R := .of R) M) (X.relativeDifferentials R) (P.relativeDifferentials R)
    eA.hom (cotangentMap R g) (tilde.toOpen (R := .of R) M ⊤ x)
  have hhf : ((Scheme.Modules.pullbackCongr hg.symm).hom.app (tilde (R := .of R) M) ≫
      ((Scheme.Modules.pullbackComp g (X ↘ Spec (.of R))).app (tilde (R := .of R) M)).inv ≫
      (Scheme.Modules.pullback g).map eA.hom ≫ cotangentMap R g).app ⊤ =
    ((Scheme.Modules.pullback (P ↘ Spec (.of R))).map (tilde.map f) ≫ eP.hom).app ⊤ :=
    congrArg (fun φ : (Scheme.Modules.pullback (P ↘ Spec (.of R))).obj (tilde (R := .of R) M) ⟶
      P.relativeDifferentials R ↦ φ.app ⊤) hf
  have h1 := ConcreteCategory.congr_hom hhf
    ((P ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M) ⊤ ⊤
      (P ↘ Spec (.of R)).preimage_top.ge (tilde.toOpen (R := .of R) M ⊤ x))
  have h2 : (((Scheme.Modules.pullback (P ↘ Spec (.of R))).map (tilde.map f) ≫ eP.hom).app ⊤)
      ((P ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M) ⊤ ⊤
        (P ↘ Spec (.of R)).preimage_top.ge (tilde.toOpen (R := .of R) M ⊤ x)) =
    eP.hom.app ⊤ ((P ↘ Spec (.of R)).pullbackSectionsLE (tilde (R := .of R) M') ⊤ ⊤
      (P ↘ Spec (.of R)).preimage_top.ge
      ((tilde.map (R := .of R) f).app ⊤ (tilde.toOpen (R := .of R) M ⊤ x))) :=
    (ConcreteCategory.comp_apply _ _ _).trans <|
      congrArg (eP.hom.app ⊤) (Scheme.Hom.pullbackSectionsLE_naturality (P ↘ Spec (.of R))
        (tilde (R := .of R) M) ⊤ ⊤ (P ↘ Spec (.of R)).preimage_top.ge (tilde.map (R := .of R) f)
        (tilde.toOpen (R := .of R) M ⊤ x))
  have h3 := congrArg (fun u ↦ eP.hom.app ⊤ ((P ↘ Spec (.of R)).pullbackSectionsLE
      (tilde (R := .of R) M') ⊤ ⊤ (P ↘ Spec (.of R)).preimage_top.ge u))
    (tilde_map_val_app_toOpen f ⊤ x)
  exact hL.trans (h1.trans (h2.trans h3))

lemma eTwoY_pullback {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))]
    [IsIso (X ↘ Spec (.of R)).appTop] [IsIso (P ↘ Spec (.of R)).appTop]
    (g : P ⟶ X) [g.IsOver (Spec (.of R))] (hg : g ≫ (X ↘ Spec (.of R)) = (P ↘ Spec (.of R)))
    {M M' : ModuleCat.{u} R} [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R M'] [Module.Projective R M']
    (eA : (Scheme.Modules.pullback (X ↘ Spec (.of R))).obj (tilde (R := .of R) M) ≅
      X.relativeDifferentials R)
    (eP : (Scheme.Modules.pullback (P ↘ Spec (.of R))).obj (tilde (R := .of R) M') ≅
      P.relativeDifferentials R)
    (f : M ⟶ M')
    (hf : (Scheme.Modules.pullbackCongr hg.symm).hom.app (tilde (R := .of R) M) ≫
        ((Scheme.Modules.pullbackComp g (X ↘ Spec (.of R))).app (tilde (R := .of R) M)).inv ≫
        (Scheme.Modules.pullback g).map eA.hom ≫ cotangentMap R g =
      (Scheme.Modules.pullback (P ↘ Spec (.of R))).map (tilde.map f) ≫ eP.hom)
    (θ : M.exteriorPower 2) :
    TauCeti.AlgebraicGeometry.differentialFormsPullback R g 2 (eTwoY X M eA θ) =
      eTwoY P M' eP (ModuleCat.exteriorPower.map f 2 θ) := by
  suffices hgen : ∀ m : Fin 2 → M,
      TauCeti.AlgebraicGeometry.differentialFormsPullback R g 2
        (eTwoY X M eA (ModuleCat.exteriorPower.mk m)) =
      eTwoY P M' eP (ModuleCat.exteriorPower.map f 2 (ModuleCat.exteriorPower.mk m)) by
    let φ₁ : M.exteriorPower 2 ⟶ ModuleCat.of R
        Γ(TauCeti.AlgebraicGeometry.differentialForms R (P ↘ Spec (.of R)) 2, ⊤) :=
      ModuleCat.ofHom ((TauCeti.AlgebraicGeometry.differentialFormsPullback R g 2).comp
        (eTwoY X M eA).toLinearMap)
    let φ₂ : M.exteriorPower 2 ⟶ ModuleCat.of R
        Γ(TauCeti.AlgebraicGeometry.differentialForms R (P ↘ Spec (.of R)) 2, ⊤) :=
      ModuleCat.ofHom ((eTwoY P M' eP).toLinearMap.comp (ModuleCat.exteriorPower.map f 2).hom)
    have heq : φ₁ = φ₂ := by
      apply ModuleCat.exteriorPower.hom_ext
      ext m
      simp only [ModuleCat.AlternatingMap.postcomp_apply]
      exact hgen m
    exact ConcreteCategory.congr_hom heq θ
  intro m
  let π := X ↘ Spec (.of R)
  let tM := tilde (R := .of R) M
  rw [TauCeti.AlgebraicGeometry.differentialFormsPullback_apply, eTwoY_mk X M eA m,
    ModuleCat.exteriorPower.map_mk]
  change _ = eTwoY P M' eP (ModuleCat.exteriorPower.mk fun i ↦ f (m i))
  rw [eTwoY_mk P M' eP (fun i ↦ f (m i)), TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_def]
  let MX' : X.Modules := (SheafOfModules.exteriorPower X.sheaf 2).obj (X.relativeDifferentials R)
  let MqX := TauCeti.AlgebraicGeometry.differentialForms R π 2
  let v : Fin 2 → Γ(X.relativeDifferentials R, ⊤) := fun i ↦
    eA.hom.app ⊤ (π.pullbackSectionsLE tM ⊤ ⊤ π.preimage_top.ge (tilde.toOpen (R := .of R) M ⊤ (m i)))
  have hnat_pb := Scheme.Hom.pullbackSections_naturality g MqX ⊤
    (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X 2) : MqX ⟶ MX')
    ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X 2).symm).app ⊤
      ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op ⊤) v))
  have hcan : ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X 2) : MqX ⟶ MX').app ⊤)
      (((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X 2).symm).app ⊤)
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op ⊤) v)) =
      (X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op ⊤) v :=
    ConcreteCategory.congr_hom (congrArg (fun φ : MX' ⟶ MX' ↦ φ.app ⊤) (eqToHom_trans _ _)) _
  have hpb := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
    (Scheme.Modules.pullbackPushforwardAdjunction g) 2 (X.relativeDifferentials R) (op ⊤) v
  rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hpb
  have hmk := SheafOfModules.exteriorPower_map_val_app_mk 2 (cotangentMap R g) (op ⊤)
    (fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
      (X.relativeDifferentials R)).val.app (op ⊤) (v i))
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hnat_pb, hcan,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Hom.pullbackSections_apply, hpb, hmk]
  refine congrArg ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R P 2).symm).app ⊤)
    (congrArg ((P.relativeDifferentials R).exteriorPowerMk (R := P.sheaf) (op ⊤))
      (funext fun i ↦ ?_))
  change (cotangentMap R g).app ⊤ _ = _
  exact cotangentMap_eA_top g hg eA eP f hf (m i)

end Lib.HilbertModularForms.Geometry.Crystalline
