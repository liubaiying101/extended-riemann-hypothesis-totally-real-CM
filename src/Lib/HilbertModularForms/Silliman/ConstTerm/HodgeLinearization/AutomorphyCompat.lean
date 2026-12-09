module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLin
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.DiamondIdealReps
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Complex Automorphy Factor Match for RM Möbius Isogenies

Proves the complex-analytic automorphy factor identity for any `γ ∈ GL₂⁺(F)` and nonzero
integral ideal `𝔞` satisfying the polarization-lattice relation `v ∈ L ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L`:
1. `rmMoebiusEquiv` & `det_rmMoebiusMap_one_eq`:
   `(rmMoebiusMap 1 γ τ).toLinearMap.det = ∏ w, (denom(γ_w, τ_w))⁻¹`.
2. `spanSingleton_det_inv_eq_sq_of_lattice`, `norm_det_of_lattice`, `detNormFactor_one_eq_absNorm_inv`:
   `(γ⁻¹.det) = 𝔞²`, `N_{F/ℚ}(det γ) = N(𝔞)⁻²`, and `detNormFactor 1 γ = (Ideal.absNorm 𝔞 : ℂ)⁻¹`.
3. `absNorm_inv_mul_det_rmMoebiusMap_eq_automorphyFactor`:
   `(Ideal.absNorm 𝔞 : ℂ)⁻¹ * (rmMoebiusMap 1 γ τ).toLinearMap.det = automorphyFactor 1 γ τ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section AutomorphyFactorMatch

variable {F : Type} [Field F] [NumberField F]

/-- `rmMoebiusMap 1 γ τ` as a continuous `ℂ`-linear automorphism of `RMComplexSpace F`. -/
def rmMoebiusEquiv [NumberField.IsTotallyReal F] (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    RMComplexSpace F ≃L[ℂ] RMComplexSpace F where
  toFun := rmMoebiusMap 1 γ τ
  map_add' := map_add (rmMoebiusMap 1 γ τ)
  map_smul' := map_smul (rmMoebiusMap 1 γ τ)
  continuous_toFun := (rmMoebiusMap 1 γ τ).continuous
  invFun z w := UpperHalfPlane.denom (toGLReal w γ) (τ w) * z w
  left_inv z := by
    ext w
    have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    simp [rmMoebiusMap, hne]
  right_inv z := by
    ext w
    have hne := UpperHalfPlane.denom_ne_zero (toGLReal w γ) (τ w)
    simp [rmMoebiusMap, hne]
  continuous_invFun := continuous_pi fun w ↦ continuous_const.mul (continuous_apply w)

/-- The determinant of `rmMoebiusMap 1 γ τ` on `RMComplexSpace F` equals
`∏ w, (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹`. -/
theorem det_rmMoebiusMap_one_eq [NumberField.IsTotallyReal F] (γ : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) :
    (rmMoebiusMap 1 γ τ).toLinearMap.det =
      ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ := by
  classical
  let b := Pi.basisFun ℂ (InfinitePlace F)
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (rmMoebiusMap 1 γ τ).toLinearMap =
      Matrix.diagonal (fun w : InfinitePlace F ↦ (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹) := by
    ext i j
    simp only [LinearMap.toMatrix_apply, b, Pi.basisFun_repr, Pi.basisFun_apply,
      ContinuousLinearMap.coe_coe, rmMoebiusMap, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, map_one, Complex.ofReal_one,
      one_div, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]

/-- Exterior-determinant identity: if `v ↦ v ᵥ* γ⁻¹` carries `polarizationLattice P₀` bijectively
onto `𝔞 • polarizationLattice P₀`, then `FractionalIdeal.spanSingleton (γ⁻¹.det) = 𝔞²`. -/
theorem spanSingleton_det_inv_eq_sq_of_lattice
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) =
      ((𝔞 : FractionalIdeal (𝓞 F)⁰ F) ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let A : FractionalIdeal (𝓞 F)⁰ F := (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  let J : FractionalIdeal (𝓞 F)⁰ F :=
    (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  have hJ0 : J ≠ 0 := by
    have hP0 : (P₀ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≠ 0 := inv_ne_zero (Units.ne_zero P₀)
    have hd0 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
    exact mul_ne_zero hP0 hd0
  have hdet_mul (u v : Fin 2 → F) :
      (Matrix.of ![u ᵥ* M, v ᵥ* M]).det = (Matrix.of ![u, v]).det * M.det := by
    have hmul : Matrix.of ![u ᵥ* M, v ᵥ* M] = Matrix.of ![u, v] * M := by
      ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hmul, Matrix.det_mul]
  have hMdet : M.det = ((γ⁻¹).det : F) := by simp [M, Matrix.GeneralLinearGroup.det]
  have hle₁ : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J ≤ A ^ 2 * J := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
    let u : Fin 2 → F := ![1, 0]
    let v : Fin 2 → F := ![0, y]
    have hu : u ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
      mem_polarizationLattice.mpr ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _⟩
    have hv : v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
      mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, hy⟩
    obtain ⟨hu0, hu1⟩ := (mem_ideal_smul_polarizationLattice_iff 𝔞 P₀ _).mp ((hlat u).mp hu)
    obtain ⟨hv0, hv1⟩ := (mem_ideal_smul_polarizationLattice_iff 𝔞 P₀ _).mp ((hlat v).mp hv)
    have hdet_uv : (Matrix.of ![u, v]).det = y := by simp [u, v, Matrix.det_fin_two]
    have hdet_y : y * ((γ⁻¹).det : F) =
        (u ᵥ* M) 0 * (v ᵥ* M) 1 - (u ᵥ* M) 1 * (v ᵥ* M) 0 := by
      rw [← hMdet, ← hdet_uv, ← hdet_mul u v, Matrix.det_fin_two]; rfl
    have hmem : y * ((γ⁻¹).det : F) ∈ A ^ 2 * J := by
      rw [hdet_y, sq, mul_assoc]
      refine (A * (A * J)).coeToSubmodule.sub_mem
        (FractionalIdeal.mul_mem_mul hu0 hv1) ?_
      rw [mul_comm ((u ᵥ* M) 1)]
      exact FractionalIdeal.mul_mem_mul hv0 hu1
    have hreq : (r • ((γ⁻¹).det : F)) * y = r • (y * ((γ⁻¹).det : F)) := by
      simp only [Algebra.smul_def]; ring
    rw [hreq]
    exact (A ^ 2 * J).coeToSubmodule.smul_mem r hmem
  have hle₂ : A ^ 2 * J ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J := by
    rw [sq, mul_assoc, FractionalIdeal.mul_le]
    intro x₁ hx₁ z hz
    obtain ⟨a₁, ha₁, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx₁
    have hz' : z ∈ (A : Submodule (𝓞 F) F) * (J : Submodule (𝓞 F) F) := by
      rw [← FractionalIdeal.coeToSubmodule_mul]; exact hz
    refine Submodule.mul_induction_on hz' (fun x₂ hx₂ y hy ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨a₂, ha₂, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx₂
      let w₁ : Fin 2 → F := ![(a₁ : F), 0]
      let w₂ : Fin 2 → F := ![0, (a₂ : F) * y]
      have hw₁ : w₁ ∈ 𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_ideal_smul_polarizationLattice_iff 𝔞 P₀ w₁).mpr
          ⟨(FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a₁, ha₁, rfl⟩, FractionalIdeal.zero_mem _⟩
      have hw₂ : w₂ ∈ 𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_ideal_smul_polarizationLattice_iff 𝔞 P₀ w₂).mpr
          ⟨FractionalIdeal.zero_mem _,
            FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a₂, ha₂, rfl⟩) hy⟩
      let u := w₁ ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)
      let v := w₂ ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)
      have huM : u ᵥ* M = w₁ := by dsimp only [u, M]; rw [Matrix.vecMul_vecMul]; simp
      have hvM : v ᵥ* M = w₂ := by dsimp only [v, M]; rw [Matrix.vecMul_vecMul]; simp
      obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp ((hlat u).mpr (huM ▸ hw₁))
      obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp ((hlat v).mpr (hvM ▸ hw₂))
      have hdetJ : (Matrix.of ![u, v]).det ∈ J := by
        rw [Matrix.det_fin_two]
        have h1 : u 0 * v 1 ∈ J := by simpa using FractionalIdeal.mul_mem_mul hu0 hv1
        have h2 : v 0 * u 1 ∈ J := by simpa using FractionalIdeal.mul_mem_mul hv0 hu1
        exact J.coeToSubmodule.sub_mem h1 (by rwa [mul_comm])
      have hprod : (a₁ : F) * ((a₂ : F) * y) = ((γ⁻¹).det : F) * (Matrix.of ![u, v]).det := by
        have h1 := hdet_mul u v
        rw [huM, hvM, hMdet] at h1
        have hw : (Matrix.of ![w₁, w₂]).det = (a₁ : F) * ((a₂ : F) * y) := by
          simp [w₁, w₂, Matrix.det_fin_two]
        rw [hw] at h1; rw [h1, mul_comm]
      rw [hprod]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hdetJ
    · rw [mul_add]
      exact (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J).coeToSubmodule.add_mem hu hv
  have heq := le_antisymm hle₁ hle₂
  calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F)
      = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J) * J⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ hJ0, mul_one]
    _ = (A ^ 2 * J) * J⁻¹ := by rw [heq]
    _ = A ^ 2 := by rw [mul_assoc, mul_inv_cancel₀ hJ0, mul_one]

/-- Exact norm identity `Algebra.norm ℚ (γ.det : F) = ((Ideal.absNorm 𝔞 : ℚ) ^ 2)⁻¹` for any
`γ ∈ GL₂⁺(F)` and integral ideal `𝔞` satisfying the polarization-lattice relation. -/
theorem norm_det_of_lattice [NumberField.IsTotallyReal F] {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    Algebra.norm ℚ (γ.det : F) = (((Ideal.absNorm 𝔞 : ℚ) ^ 2)⁻¹) := by
  have hsp := spanSingleton_det_inv_eq_sq_of_lattice hlat
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) ≤ 1 := by
    rw [hsp, ← FractionalIdeal.coeIdeal_pow]
    exact FractionalIdeal.coeIdeal_le_one
  obtain ⟨d, hd⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
    (hle1 (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _))
  have hd_span : Ideal.span ({d} : Set (𝓞 F)) = 𝔞 ^ 2 := by
    apply FractionalIdeal.coeIdeal_injective (K := F)
    dsimp only
    rw [FractionalIdeal.coeIdeal_span_singleton, hd, hsp, FractionalIdeal.coeIdeal_pow]
  have hd_pos : NumberField.IsTotallyPositive (d : F) := by
    change NumberField.IsTotallyPositive (algebraMap (𝓞 F) F d)
    rw [hd, NumberField.isTotallyPositive_iff]
    intro w hw
    have hdet : ((γ⁻¹).det : F) = (γ.det : F)⁻¹ := by rw [map_inv, Units.val_inv_eq_inv_val]
    rw [hdet, map_inv₀]
    exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw)
  have hnorm_d : Algebra.norm ℚ ((γ⁻¹).det : F) = ((Ideal.absNorm 𝔞 : ℚ) ^ 2) := by
    rw [← hd, ← Algebra.coe_norm_int (K := F) d,
      ← absNorm_span_singleton_eq_algebraNorm_of_isTotallyPositive hd_pos, hd_span, map_pow]
    push_cast; rfl
  have hinv : Algebra.norm ℚ ((γ⁻¹).det : F) = (Algebra.norm ℚ (γ.det : F))⁻¹ := by
    rw [map_inv, Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one])
  rw [hinv] at hnorm_d
  exact inv_eq_iff_eq_inv.mp hnorm_d

/-- Weight-1 determinant normalization factor matches `(Ideal.absNorm 𝔞 : ℂ)⁻¹` exactly. -/
theorem detNormFactor_one_eq_absNorm_inv [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F)) :
    detNormFactor 1 γ = ((Ideal.absNorm 𝔞 : ℂ)⁻¹) := by
  have hN0 : (Ideal.absNorm 𝔞 : ℝ) ≥ 0 := Nat.cast_nonneg _
  simp only [detNormFactor, norm_det_of_lattice hγ hlat, Rat.cast_inv, Rat.cast_pow,
    Rat.cast_natCast, abs_inv, abs_pow, abs_of_nonneg hN0, Int.cast_one]
  rw [← Real.rpow_natCast (Ideal.absNorm 𝔞 : ℝ) 2, Real.inv_rpow (Real.rpow_nonneg hN0 _),
    ← Real.rpow_mul hN0]
  norm_num

/-- **Exact automorphy factor identity:** for any `γ ∈ GL₂⁺(F)` and integral ideal `𝔞`
satisfying the polarization-lattice relation,
`(Ideal.absNorm 𝔞 : ℂ)⁻¹ * det(rmMoebiusMap 1 γ τ) = automorphyFactor 1 γ τ`. -/
theorem absNorm_inv_mul_det_rmMoebiusMap_eq_automorphyFactor [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₀ : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) :
    ((Ideal.absNorm 𝔞 : ℂ)⁻¹) * (rmMoebiusMap 1 γ τ).toLinearMap.det =
      automorphyFactor 1 γ τ := by
  rw [automorphyFactor, detNormFactor_one_eq_absNorm_inv hγ hlat, det_rmMoebiusMap_one_eq]
  congr 1
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [zpow_neg_one]

end AutomorphyFactorMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
