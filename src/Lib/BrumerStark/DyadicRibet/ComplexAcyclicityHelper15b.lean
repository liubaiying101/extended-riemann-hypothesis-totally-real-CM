module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BarWordDiffCompatZero

lemma tensorBMap_tmul {M₁ N₁ M₂ N₂ : RationalGL2.BMod ℤ} (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂)
    (m : M₁) (n : N₁) :
    tensorBMap ℤ f g (m ⊗ₜ[ℤ] n) = (f m ⊗ₜ[ℤ] g n : ↥(RationalGL2.tensorB ℤ M₂ N₂)) := rfl

lemma tensorBAssoc_hom_tmul {A B C : RationalGL2.BMod ℤ} (a : A) (b : B) (c : C) :
    (tensorBAssoc ℤ A B C).hom ((a ⊗ₜ[ℤ] b) ⊗ₜ[ℤ] c) =
      (a ⊗ₜ[ℤ] (b ⊗ₜ[ℤ] c) : ↥(RationalGL2.tensorB ℤ A (RationalGL2.tensorB ℤ B C))) := rfl

lemma rPolyTensorMap_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ} (f : M ⟶ N)
    (p : RPoly sh) (m : M) :
    rPolyTensorMap sh f (rPolyTensorTmul p m) = rPolyTensorTmul p (f m) := rfl

lemma rPolyTensorMap_zero {sh : MatrixShape} {M N : RationalGL2.BMod ℤ} (x : RPolyTensor sh M) :
    rPolyTensorMap sh (0 : M ⟶ N) x = 0 := by
  refine rPolyTensor_induction (motive := fun x ↦ rPolyTensorMap sh (0 : M ⟶ N) x = 0)
    (fun p m ↦ by
      apply rPolyTensor_ext
      change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (0 : N) = 0
      exact TensorProduct.tmul_zero _ _)
    (fun u v hu hv ↦ by rw [map_add, hu, hv, add_zero]) x

lemma rPolyTensorMap_add {sh : MatrixShape} {M N : RationalGL2.BMod ℤ} (f g : M ⟶ N)
    (x : RPolyTensor sh M) :
    rPolyTensorMap sh (f + g) x = rPolyTensorMap sh f x + rPolyTensorMap sh g x := by
  refine rPolyTensor_induction
    (motive := fun x ↦ rPolyTensorMap sh (f + g) x = rPolyTensorMap sh f x + rPolyTensorMap sh g x)
    (fun p m ↦ by
      apply rPolyTensor_ext
      change ((p : RPoly sh) : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (f m + g m) = _
      exact TensorProduct.tmul_add _ _ _)
    (fun u v hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]; abel) x

lemma bHom_comp_apply {A B C : RationalGL2.BMod ℤ} (f : A ⟶ B) (g : B ⟶ C) (a : A) :
    (f ≫ g) a = g (f a) := rfl

lemma bHom_zsmul_apply {A B : RationalGL2.BMod ℤ} (n : ℤ) (f : A ⟶ B) (a : A) :
    (n • f) a = n • f a := by
  change (n • (RationalGL2.toBLinearMap ℤ f)) a = _
  rw [LinearMap.smul_apply, intModule_smul_eq_zsmul]; rfl

lemma bHom_id_apply {A : RationalGL2.BMod ℤ} (a : A) : (𝟙 A) a = a := rfl

lemma barWordEquiv_tmul (sh : MatrixShape) (n : ℕ) (s : Fin n → Fin 2)
    (p : RPoly sh) (i : barWordIdx n s) :
    barWordEquiv sh n s (rPolyTensorTmul p (barWordBaseBasis n s i)) =
      p • barWordModBasis (RPoly sh) n s i :=
  rPolyTensorBasisEquiv_tmul sh (barWordBase n s) (barWordBaseBasis n s)
    (barWordModBasis (RPoly sh) n s) p i

lemma barWordEquiv_symm_basis (sh : MatrixShape) (n : ℕ) (s : Fin n → Fin 2)
    (i : barWordIdx n s) :
    (barWordEquiv sh n s).symm (barWordModBasis (RPoly sh) n s i) =
      rPolyTensorTmul 1 (barWordBaseBasis n s i) :=
  rPolyTensorBasisEquiv_symm_basis sh (barWordBase n s) (barWordBaseBasis n s)
    (barWordModBasis (RPoly sh) n s) i

lemma barWordModBasis_zero (R : Type) [CommRing R] (s : Fin 0 → Fin 2) (u : barWordIdx 0 s) :
    barWordModBasis R 0 s u = (1 : R) :=
  Module.Basis.singleton_apply PUnit.{1} R u

lemma barWordModBasis_succ (R : Type) [CommRing R] (n : ℕ) (s : Fin (n + 1) → Fin 2)
    (x : barWordIdx (n + 1) s) :
    barWordModBasis R (n + 1) s x =
      (barWordModBasis R n (Fin.init s) x.1 ⊗ₜ[R] barWordModStepBasis R (s (Fin.last n)) x.2 :
        Lib.General.Algebra.Determinantal.barWordMod R (Fin 2 → R) (n + 1) s) :=
  Module.Basis.tensorProduct_apply (barWordModBasis R n (Fin.init s))
    (barWordModStepBasis R (s (Fin.last n))) x.1 x.2

lemma barWordBaseBasis_zero (s : Fin 0 → Fin 2) (u : barWordIdx 0 s) :
    barWordBaseBasis 0 s u = ((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) :=
  trivialBBasis_apply u

lemma barWordBaseBasis_succ (n : ℕ) (s : Fin (n + 1) → Fin 2) (x : barWordIdx (n + 1) s) :
    barWordBaseBasis (n + 1) s x =
      (barWordBaseBasis n (Fin.init s) x.1 ⊗ₜ[ℤ] barWordStepBasis (s (Fin.last n)) x.2 :
        ↥(barWordBase (n + 1) s)) :=
  tensorBBasis_apply (barWordBaseBasis n (Fin.init s)) (barWordStepBasis (s (Fin.last n))) x

lemma barWordDiffComp_compat_zero (sh : MatrixShape)
    (s : Fin 2 → Fin 2) (t : Fin 1 → Fin 2) :
    (barWordEquiv sh 1 t).symm.toLinearMap.comp
      ((Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) 0 s t).comp
        (barWordEquiv sh 2 s).toLinearMap) =
    rPolyTensorMap sh (barWordDiffB 0 s t) := by
  by_cases h : s 0 = 0 ∧ s 1 = 0 ∧ t 0 = 1
  · have hs : s = fun _ ↦ 0 := funext fun j ↦ by fin_cases j <;> simp [h.1, h.2.1]
    have ht : t = fun _ ↦ 1 := funext fun j ↦ by fin_cases j; exact h.2.2
    subst hs; subst ht
    refine rPolyTensor_linearMap_ext_basis (barWordBaseBasis 2 (fun _ ↦ 0)) fun i ↦ ?_
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [barWordEquiv_tmul, one_smul]
    let a0 : Fin 2 := i.1.2
    let b0 : Fin 2 := i.2
    let j1 : barWordIdx 1 (fun _ ↦ (1 : Fin 2)) := (PUnit.unit, PUnit.unit)
    have hL : Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) 0
          (fun _ ↦ 0) (fun _ ↦ 1) (barWordModBasis (RPoly sh) 2 (fun _ ↦ 0) i) =
        ((-1 : ℤ) * wedge11Sign a0 b0) • barWordModBasis (RPoly sh) 1 (fun _ ↦ 1) j1 := by
      have hi : barWordModBasis (RPoly sh) 2 (fun _ ↦ 0) i =
          (((1 : RPoly sh) ⊗ₜ[RPoly sh] ext1DualFin2Basis (RPoly sh) a0) ⊗ₜ[RPoly sh]
            ext1DualFin2Basis (RPoly sh) b0 :
              Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) 2 (fun _ ↦ 0)) := by
        rw [barWordModBasis_succ (RPoly sh) 1 _ i, barWordModBasis_succ (RPoly sh) 0 _ i.1,
          barWordModBasis_zero]; rfl
      have hdiff : Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) 0
            (fun _ ↦ 0) (fun _ ↦ 1) (barWordModBasis (RPoly sh) 2 (fun _ ↦ 0) i) =
          ((-1 : RPoly sh) • ((1 : RPoly sh) ⊗ₜ[RPoly sh]
            Lib.General.Algebra.Determinantal.wedge11 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))
              (ext1DualFin2Basis (RPoly sh) a0) (ext1DualFin2Basis (RPoly sh) b0)) :
            RPoly sh ⊗[RPoly sh] ⋀[RPoly sh]^2 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))) := by
        rw [hi]
        dsimp only [Lib.General.Algebra.Determinantal.barWordDiffComp]
        rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
        rfl
      have hm : ((1 : RPoly sh) ⊗ₜ[RPoly sh] ext2DualFin2Basis (RPoly sh) PUnit.unit :
            RPoly sh ⊗[RPoly sh] ⋀[RPoly sh]^2 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))) =
          barWordModBasis (RPoly sh) 1 (fun _ ↦ 1) j1 := by
        rw [barWordModBasis_succ (RPoly sh) 0 (fun _ ↦ 1) j1, barWordModBasis_zero]; rfl
      have hmid : ((-1 : RPoly sh) • ((1 : RPoly sh) ⊗ₜ[RPoly sh]
            Lib.General.Algebra.Determinantal.wedge11 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))
              (ext1DualFin2Basis (RPoly sh) a0) (ext1DualFin2Basis (RPoly sh) b0)) :
            RPoly sh ⊗[RPoly sh] ⋀[RPoly sh]^2 (Module.Dual (RPoly sh) (Fin 2 → RPoly sh))) =
          ((-1 : ℤ) * wedge11Sign a0 b0) •
            ((1 : RPoly sh) ⊗ₜ[RPoly sh] ext2DualFin2Basis (RPoly sh) PUnit.unit) := by
        rw [wedge11_ext1DualFin2Basis, TensorProduct.tmul_smul,
          show (-1 : RPoly sh) = ((-1 : ℤ) : RPoly sh) by push_cast; rfl,
          Int.cast_smul_eq_zsmul (RPoly sh), smul_smul]
      exact hdiff.trans (hmid.trans (congrArg (((-1 : ℤ) * wedge11Sign a0 b0) • ·) hm))
    have hR : rPolyTensorMap sh (barWordDiffB 0 (fun _ ↦ 0) (fun _ ↦ 1))
          (rPolyTensorTmul 1 (barWordBaseBasis 2 (fun _ ↦ 0) i)) =
        ((-1 : ℤ) * wedge11Sign a0 b0) •
          rPolyTensorTmul 1 (barWordBaseBasis 1 (fun _ ↦ 1) j1) := by
      have hdb : barWordDiffB 0 (fun _ ↦ 0) (fun _ ↦ 1) (barWordBaseBasis 2 (fun _ ↦ 0) i) =
          ((-1 : ℤ) * wedge11Sign a0 b0) • barWordBaseBasis 1 (fun _ ↦ 1) j1 := by
        let x0 : ↥(barWordBase 2 (fun _ ↦ 0)) :=
          ((((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) ⊗ₜ[ℤ] bVmatDual a0) ⊗ₜ[ℤ] bVmatDual b0)
        let y0 : ↥(RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ) (RationalGL2.tensorB ℤ VmatDual VmatDual)) :=
          (((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) ⊗ₜ[ℤ] (bVmatDual a0 ⊗ₜ[ℤ] bVmatDual b0))
        have hx0 : barWordBaseBasis 2 (fun _ ↦ 0) i = x0 := by
          rw [barWordBaseBasis_succ 1 _ i, barWordBaseBasis_succ 0 _ i.1, barWordBaseBasis_zero]
          rfl
        let e1 : barWordBase 2 (fun _ ↦ 0) ⟶
            RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ) (RationalGL2.tensorB ℤ VmatDual VmatDual) :=
          tensorBMap ℤ (tensorBMap ℤ (𝟙 _) (eqToHom (by simp [Fin.init_def])))
            (eqToHom (by simp)) ≫ (tensorBAssoc ℤ _ _ _).hom
        let e2 : RationalGL2.tensorB ℤ (RationalGL2.trivialB ℤ)
              (RationalGL2.tensorB ℤ VmatDual VmatDual) ⟶ barWordBase 1 (fun _ ↦ 1) :=
          tensorBMap ℤ (𝟙 _) wedge11B ≫ tensorBMap ℤ (𝟙 _) (eqToHom (by simp))
        have hbd : barWordDiffB 0 (fun _ ↦ 0) (fun _ ↦ 1) = (-1 : ℤ) • (e1 ≫ e2) := by
          dsimp only [barWordDiffB]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
        have he1 : e1 x0 = y0 := rfl
        have he2 : e2 y0 =
            ((((1 : ℤ) : ↥(RationalGL2.trivialB ℤ)) ⊗ₜ[ℤ]
              wedge11B (bVmatDual a0 ⊗ₜ[ℤ] bVmatDual b0)) : ↥(barWordBase 1 (fun _ ↦ 1))) := rfl
        rw [hx0, hbd, bHom_zsmul_apply, bHom_comp_apply, he1, he2, wedge11B_apply]
        let t1 : ↥(RationalGL2.trivialB ℤ) := (1 : ℤ)
        let u1 : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
        let w1 : ↥(RationalGL2.charModule ℤ (-1) 1) := (wedge11Sign a0 b0 : ℤ)
        have h1 : w1 = wedge11Sign a0 b0 • u1 := by
          dsimp only [w1, u1]
          rw [charModuleBasisR_apply]
          change wedge11Sign a0 b0 = wedge11Sign a0 b0 • (1 : ℤ)
          simp
        have hj1 : barWordBaseBasis 1 (fun _ ↦ 1) j1 =
            ((t1 ⊗ₜ[ℤ] u1) : ↥(barWordBase 1 (fun _ ↦ 1))) := by
          rw [barWordBaseBasis_succ 0 _ j1, barWordBaseBasis_zero]; rfl
        rw [hj1]
        change (-1 : ℤ) • (t1 ⊗ₜ[ℤ] w1) = ((-1 : ℤ) * wedge11Sign a0 b0) • (t1 ⊗ₜ[ℤ] u1)
        rw [h1, TensorProduct.tmul_smul, smul_smul]
      rw [rPolyTensorMap_tmul, hdb, rPolyTensor_zsmul_tmul]
    rw [hL, map_zsmul, barWordEquiv_symm_basis, hR]
  · have hC0 : Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) 0 s t = 0 := by
      simp [Lib.General.Algebra.Determinantal.barWordDiffComp, h]
    have hB0 : barWordDiffB 0 s t = 0 := by simp [barWordDiffB, h]
    rw [hC0, hB0]
    refine LinearMap.ext fun x ↦ ?_
    simp [rPolyTensorMap_zero]

end BarWordDiffCompatZero

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
