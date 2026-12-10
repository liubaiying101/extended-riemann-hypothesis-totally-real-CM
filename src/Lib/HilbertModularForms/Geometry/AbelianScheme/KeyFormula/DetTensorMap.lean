module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.TensorPowStalk
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Stalk
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk

/-!
# Section-Level Map for `det (E ⊗ L) ≅ det E ⊗ L^{⊗ r}`

Constructs the sectionwise map `detTensorSecMap` on opens `U : S.Opens` sending
`(e₁ ∧ ... ∧ e_r) ⊗ (l₁ ⊗ ... ⊗ l_r)` to `(e₁ ⊗ l₁) ∧ ... ∧ (e_r ⊗ l_r)`,
together with the evaluation lemma `detTensorSecMap_mk` and `invTensorPowObjIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma exteriorPowerMk_tensor_eq_zero_of_eq {S : Scheme.{0}}
    (E : FiniteLocallyFreeSheaf S) (L : InvertibleSheaf S) {r : ℕ}
    (U : S.Opens) (l : Fin r → (L.obj : SMod S).val.obj (op U))
    (e : Fin r → (E.obj : SMod S).val.obj (op U)) (i j : Fin r) (heij : e i = e j) (hij : i ≠ j) :
    ((E.obj : SMod S) ⊗ (L.obj : SMod S)).exteriorPowerMk (R := S.sheaf) (op U)
      (fun k ↦ sheafTensorMk (E.obj : SMod S) (L.obj : SMod S) U (e k) (l k)) = 0 := by
  let R := TauCeti.SheafOfModules.ringCatSheaf S.sheaf
  let E_m : SMod S := E.obj; let L_m : SMod S := L.obj; let EL_m : SMod S := E_m ⊗ L_m
  apply TopCat.Presheaf.section_ext ((SheafOfModules.toSheaf R).obj
    ((SheafOfModules.exteriorPower S.sheaf r).obj EL_m)) U _ 0
  intro x hx
  apply (EL_m.exteriorPowerStalkEquiv (R := S.sheaf) x r).injective
  change (EL_m.exteriorPowerStalkEquiv (R := S.sheaf) x r)
      (TopCat.Presheaf.germ ((SheafOfModules.exteriorPower S.sheaf r).obj EL_m).val.presheaf U x hx
        (EL_m.exteriorPowerMk (R := S.sheaf) (op U) (fun k ↦ sheafTensorMk E_m L_m U (e k) (l k)))) =
    (EL_m.exteriorPowerStalkEquiv (R := S.sheaf) x r)
      (TopCat.Presheaf.germ ((SheafOfModules.exteriorPower S.sheaf r).obj EL_m).val.presheaf U x hx 0)
  rw [map_zero, map_zero]
  let Rx := ↑(TopCat.Presheaf.stalk S.sheaf.obj x)
  have hgerm : (EL_m.exteriorPowerStalkEquiv (R := S.sheaf) x r)
      (TopCat.Presheaf.germ ((SheafOfModules.exteriorPower S.sheaf r).obj EL_m).val.presheaf U x hx
        (EL_m.exteriorPowerMk (R := S.sheaf) (op U) (fun k ↦ sheafTensorMk E_m L_m U (e k) (l k)))) =
      exteriorPower.ιMulti Rx r
        (fun k ↦ TopCat.Presheaf.germ EL_m.val.presheaf U x hx (sheafTensorMk E_m L_m U (e k) (l k))) := by
    erw [← EL_m.exteriorPowerStalkEquiv_symm_ιMulti_germ (R := S.sheaf) x r U hx,
      LinearEquiv.apply_symm_apply]; rfl
  rw [hgerm]
  let Lflf := (InvertibleSheaf.toFiniteLocallyFree S).obj L
  have : Nontrivial Rx := inferInstanceAs (Nontrivial (S.presheaf.stalk x))
  have : Module.Free Rx ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
    inferInstanceAs (Module.Free (S.presheaf.stalk x) (Lflf.obj.presheaf.stalk x))
  have : Module.Finite Rx ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
    inferInstanceAs (Module.Finite (S.presheaf.stalk x) (Lflf.obj.presheaf.stalk x))
  let bL : Module.Basis (Fin 1) Rx ↑(TopCat.Presheaf.stalk L_m.val.presheaf x) :=
    Module.finBasisOfFinrankEq _ _
      ((Lflf.finrank_stalk x).trans (InvertibleSheaf.rank_toFiniteLocallyFree_apply L x))
  let tx := bL 0
  have hcoord : ∀ k : Fin r, ∃ a : Rx,
      TopCat.Presheaf.germ L_m.val.presheaf U x hx (l k) = a • tx := fun k ↦
    ⟨bL.repr (TopCat.Presheaf.germ L_m.val.presheaf U x hx (l k)) 0, by
      simpa [Fin.sum_univ_one, tx] using
        (bL.sum_repr (TopCat.Presheaf.germ L_m.val.presheaf U x hx (l k))).symm⟩
  choose a ha using hcoord
  let eStalk := TauCeti.SheafOfModules.tensorStalkEquivMonoidal S.sheaf E_m L_m x
  have hterm : ∀ k : Fin r,
      TopCat.Presheaf.germ EL_m.val.presheaf U x hx (sheafTensorMk E_m L_m U (e k) (l k)) =
        a k • eStalk.symm (TopCat.Presheaf.germ E_m.val.presheaf U x hx (e k) ⊗ₜ[Rx] tx) := fun k ↦ by
    apply eStalk.injective
    rw [_root_.map_smul, LinearEquiv.apply_symm_apply, ← TensorProduct.tmul_smul, ← ha k]
    exact TauCeti.SheafOfModules.tensorStalkEquivMonoidal_germ S.sheaf E_m L_m x U hx (e k) (l k)
  let v : Fin r → ↑(TopCat.Presheaf.stalk EL_m.val.presheaf x) :=
    fun k ↦ eStalk.symm (TopCat.Presheaf.germ E_m.val.presheaf U x hx (e k) ⊗ₜ[Rx] tx)
  rw [show (fun k ↦ TopCat.Presheaf.germ EL_m.val.presheaf U x hx
      (sheafTensorMk E_m L_m U (e k) (l k))) = fun k ↦ a k • v k from funext hterm]
  have hsm : exteriorPower.ιMulti Rx r (fun k ↦ a k • v k) =
      (∏ k, a k) • exteriorPower.ιMulti Rx r v :=
    (exteriorPower.ιMulti Rx r).toMultilinearMap.map_smul_univ a v
  rw [hsm, (exteriorPower.ιMulti Rx r).map_eq_zero_of_eq v (by simp [v, heij]) hij, smul_zero]

private lemma fun_update_comp {ι α β : Type*} [DecidableEq ι] (f : ι → α → β) (g : ι → α)
    (k : ι) (x : α) :
    (fun j ↦ f j (Function.update g k x j)) = Function.update (fun j ↦ f j (g j)) k (f k x) := by
  funext j; by_cases hjk : j = k <;> simp [hjk]

/-- Sectionwise alternating-multilinear map `(⋀^r E)(U) ⊗ L(U)^{⊗ r} ⟶ (⋀^r (E ⊗ L))(U)`. -/
def detTensorSecMap {S : Scheme.{0}} (E : FiniteLocallyFreeSheaf S)
    (L : InvertibleSheaf S) (r : ℕ) (U : S.Opens) :
    ((PresheafOfModulesOfCommRing.exteriorPower r).obj (E.obj : SMod S).val ⊗
      TauCeti.tensorPow (L.obj : SMod S).val r).obj (op U) ⟶
    ((SheafOfModules.exteriorPower S.sheaf r).obj ((E.obj : SMod S) ⊗ (L.obj : SMod S))).val.obj (op U) :=
  let E_m : SMod S := E.obj; let L_m : SMod S := L.obj; let EL_m : SMod S := E_m ⊗ L_m
  let Tgt : SMod S := (SheafOfModules.exteriorPower S.sheaf r).obj EL_m
  let A := S.sheaf.obj.obj (op U)
  let M_E : ModuleCat A := ModuleCat.of A (E_m.val.obj (op U))
  let M_T : ModuleCat A := ModuleCat.of A (Tgt.val.obj (op U))
  let altL (l : Fin r → L_m.val.obj (op U)) : M_E.AlternatingMap M_T r :=
    { toFun := fun e ↦ EL_m.exteriorPowerMk (R := S.sheaf) (op U)
        (fun k ↦ sheafTensorMk E_m L_m U (e k) (l k))
      map_update_add' := fun e k x y ↦ by
        simp only [fun_update_comp (fun j a ↦ sheafTensorMk E_m L_m U a (l j)),
          ← SheafOfModules.exteriorPowerAlternatingMap_apply]
        rw [sheafTensorMk_add_left]
        exact (EL_m.exteriorPowerAlternatingMap (R := S.sheaf) r (op U)).map_update_add _ k _ _
      map_update_smul' := fun e k c x ↦ by
        simp only [fun_update_comp (fun j a ↦ sheafTensorMk E_m L_m U a (l j)),
          ← SheafOfModules.exteriorPowerAlternatingMap_apply]
        rw [sheafTensorMk_smul_left]
        exact (EL_m.exteriorPowerAlternatingMap (R := S.sheaf) r (op U)).map_update_smul _ k c _
      map_eq_zero_of_eq' := fun e i j heij hij ↦
        exteriorPowerMk_tensor_eq_zero_of_eq E L U l e i j heij hij }
  let ml : MultilinearMap (RingHom.id A) (fun _ : Fin r ↦ L_m.val.obj (op U))
      ((M_E.exteriorPower r) →ₗ[A] M_T) :=
    { toFun := fun l ↦ (ModuleCat.exteriorPower.desc (altL l)).hom
      map_update_add' := fun l k x y ↦ congrArg ModuleCat.Hom.hom (ModuleCat.exteriorPower.hom_ext
        (f := ModuleCat.exteriorPower.desc (altL (Function.update l k (x + y))))
        (g := ModuleCat.exteriorPower.desc (altL (Function.update l k x)) +
          ModuleCat.exteriorPower.desc (altL (Function.update l k y)))
        (ModuleCat.AlternatingMap.ext fun e ↦ by
          change ModuleCat.exteriorPower.desc (altL (Function.update l k (x + y)))
              (ModuleCat.exteriorPower.mk e) =
            ModuleCat.exteriorPower.desc (altL (Function.update l k x)) (ModuleCat.exteriorPower.mk e) +
            ModuleCat.exteriorPower.desc (altL (Function.update l k y)) (ModuleCat.exteriorPower.mk e)
          simp only [ModuleCat.exteriorPower.desc_mk]
          change EL_m.exteriorPowerMk (R := S.sheaf) (op U) _ =
            EL_m.exteriorPowerMk (R := S.sheaf) (op U) _ + EL_m.exteriorPowerMk (R := S.sheaf) (op U) _
          simp only [fun_update_comp (fun j b ↦ sheafTensorMk E_m L_m U (e j) b),
            sheafTensorMk_add_right, ← SheafOfModules.exteriorPowerAlternatingMap_apply]
          exact (EL_m.exteriorPowerAlternatingMap (R := S.sheaf) r (op U)).map_update_add _ k _ _))
      map_update_smul' := fun l k c x ↦ congrArg ModuleCat.Hom.hom (ModuleCat.exteriorPower.hom_ext
        (f := ModuleCat.exteriorPower.desc (altL (Function.update l k (c • x))))
        (g := c • ModuleCat.exteriorPower.desc (altL (Function.update l k x)))
        (ModuleCat.AlternatingMap.ext fun e ↦ by
          change ModuleCat.exteriorPower.desc (altL (Function.update l k (c • x)))
              (ModuleCat.exteriorPower.mk e) =
            c • ModuleCat.exteriorPower.desc (altL (Function.update l k x)) (ModuleCat.exteriorPower.mk e)
          simp only [ModuleCat.exteriorPower.desc_mk]
          change EL_m.exteriorPowerMk (R := S.sheaf) (op U) _ =
            c • EL_m.exteriorPowerMk (R := S.sheaf) (op U) _
          simp only [fun_update_comp (fun j b ↦ sheafTensorMk E_m L_m U (e j) b),
            ← SheafOfModules.exteriorPowerAlternatingMap_apply]
          rw [sheafTensorMk_smul_right]
          exact (EL_m.exteriorPowerAlternatingMap (R := S.sheaf) r (op U)).map_update_smul _ k c _)) }
  ModuleCat.ofHom (TensorProduct.lift
    { toFun := fun w ↦ (LinearMap.applyₗ w).comp
        ((multilinearToModTensorPowLinear ml).comp (tensorPowValObjEquiv L_m U r).toLinearMap)
      map_add' := fun w₁ w₂ ↦ LinearMap.ext fun p ↦
        map_add (multilinearToModTensorPowLinear ml (tensorPowValObjEquiv L_m U r p)) w₁ w₂
      map_smul' := fun c w ↦ LinearMap.ext fun p ↦
        _root_.map_smul (multilinearToModTensorPowLinear ml (tensorPowValObjEquiv L_m U r p)) c w })

lemma detTensorSecMap_mk {S : Scheme.{0}} (E : FiniteLocallyFreeSheaf S)
    (L : InvertibleSheaf S) (r : ℕ) (U : S.Opens)
    (e : Fin r → (E.obj : SMod S).val.obj (op U)) (l : Fin r → (L.obj : SMod S).val.obj (op U)) :
    detTensorSecMap E L r U (ModuleCat.exteriorPower.mk (M := ModuleCat.of (S.sheaf.obj.obj (op U))
        ((E.obj : SMod S).val.obj (op U))) e ⊗ₜ[S.sheaf.obj.obj (op U)]
        (tensorPowValObjEquiv (L.obj : SMod S) U r).symm (modTensorPowMk l)) =
      ((E.obj : SMod S) ⊗ (L.obj : SMod S)).exteriorPowerMk (R := S.sheaf) (op U)
        (fun k ↦ sheafTensorMk (E.obj : SMod S) (L.obj : SMod S) U (e k) (l k)) := by
  change (TensorProduct.lift _) _ = _
  erw [TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    multilinearToModTensorPowLinear_mk, LinearMap.applyₗ_apply_apply]
  exact ModuleCat.exteriorPower.desc_mk (M := ModuleCat.of (S.sheaf.obj.obj (op U))
    ((E.obj : SMod S).val.obj (op U))) _ e

/-- Bridges `(TauCeti.tensorPow L r).obj` for `L : InvertibleSheaf S` with `TauCeti.tensorPow L.obj r`
in `SMod S`. -/
def invTensorPowObjIso {S : Scheme.{0}} (L : InvertibleSheaf S) :
    ∀ r : ℕ, ((TauCeti.tensorPow L r).obj : SMod S) ≅ TauCeti.tensorPow (L.obj : SMod S) r
  | 0 => Iso.refl _
  | n + 1 => Iso.refl _ ⊗ᵢ invTensorPowObjIso L n

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
