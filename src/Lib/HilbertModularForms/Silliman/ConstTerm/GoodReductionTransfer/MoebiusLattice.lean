module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Mathlib.Tactic.Lemma

/-!
# Möbius Maps Between RM Period Lattices

Public versions of the lattice facts behind `exists_rm_moebius_isogeny_pair`:

1. `natMul_mem_polarizationLattice`: some `s ≠ 0` in `ℕ` multiplies
   `v ↦ v ᵥ* γ⁻¹` from `polarizationLattice P₁` into `polarizationLattice P₂`;
2. `rmMoebiusMap_mem_rmLattice`: `rmMoebiusMap s γ τ` maps `rmLattice P₁ τ` into
   `rmLattice P₂ (γ • τ)`;
3. `rmMoebiusMap_inv_comp`, `rmMoebiusMap_comp_inv`: the two Möbius maps compose to the diagonal
   scaling by `s₁ s₂` (the denominator cocycle);
4. `rmMoebiusEquiv`: for `s ≠ 0`, `rmMoebiusMap s γ⁻¹ (γ • τ)` as a `ℂ`-linear homeomorphism.
-/

@[expose] public section

noncomputable section

open NumberField NumberField.InfinitePlace TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Some nonzero natural multiple of `x` lies in the nonzero fractional ideal `J`. -/
lemma natMul_mem_fractional {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≠ 0) (x : F) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : F) * x ∈ J := by
  obtain ⟨d, hdx⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 F)⁰ ({x} : Finset F)
  obtain ⟨x', hx'⟩ := hdx x (Finset.mem_singleton_self x)
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (J : Submodule (𝓞 F) F) ≠ ⊥ from fun hbot ↦
      hJ (FractionalIdeal.coeToSubmodule_injective (hbot.trans FractionalIdeal.coeToSubmodule_zero.symm)))
  obtain ⟨dy, hdy'⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 F)⁰ ({y} : Finset F)
  obtain ⟨y', hy'⟩ := hdy' y (Finset.mem_singleton_self y)
  have hdy_ne : algebraMap (𝓞 F) F (dy : 𝓞 F) ≠ 0 := by
    have : ((dy : 𝓞 F) : F) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp dy.2
    exact this
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hy0 (by
    have := hy'; rw [h0, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdy_ne)
  have hd_ne : (d : 𝓞 F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  obtain ⟨m, c', hm0, hcm⟩ := exists_nat_dvd_of_ne_zero (mul_ne_zero hd_ne hy'_ne)
  refine ⟨m, hm0, ?_⟩
  have h_eq : (m : F) * x = ((c' * x' * (dy : 𝓞 F) : 𝓞 F) : F) * y := by
    have h1 : ((d : 𝓞 F) : F) * x = (x' : F) := by simpa [Algebra.smul_def] using hx'.symm
    have h2 : ((dy : 𝓞 F) : F) * y = (y' : F) := by simpa [Algebra.smul_def] using hy'.symm
    have h3 : (c' : F) * (((d : 𝓞 F) : F) * (y' : F)) = (m : F) := by exact_mod_cast hcm
    calc (m : F) * x = (c' : F) * (((d : 𝓞 F) : F) * (y' : F)) * x := by rw [h3]
      _ = (c' : F) * (((d : 𝓞 F) : F) * x) * (y' : F) := by ring
      _ = (c' : F) * (x' : F) * (((dy : 𝓞 F) : F) * y) := by rw [h1, h2]
      _ = ((c' * x' * (dy : 𝓞 F) : 𝓞 F) : F) * y := by push_cast; ring
  rw [h_eq]
  exact (J : Submodule (𝓞 F) F).smul_mem (c' * x' * (dy : 𝓞 F)) hyJ

omit [NumberField.IsTotallyReal F] in
/-- Some nonzero natural `s` multiplies `v ↦ v ᵥ* γ⁻¹` from `polarizationLattice P₁` into
`polarizationLattice P₂`. -/
lemma natMul_mem_polarizationLattice
    (P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : GL (Fin 2) F) :
    ∃ s : ℕ, s ≠ 0 ∧ ∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s : F) • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
  let L₁ := (P₁ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  let L₂ := (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  have h1_ne : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := one_ne_zero
  have hL2_ne : L₂ ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero P₂)) (by
    intro h0; exact one_ne_zero (FractionalIdeal.dual_eq_zero_iff.mp h0))
  obtain ⟨cL1, hcL1_ne, hcL1⟩ := L₁.isFractional
  obtain ⟨mL1, rL1, hmL1, hcmL1⟩ :=
    exists_nat_dvd_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hcL1_ne)
  let M : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  obtain ⟨m00, hm00, h00⟩ := natMul_mem_fractional h1_ne (M 0 0)
  obtain ⟨m01, hm01, h01⟩ := natMul_mem_fractional hL2_ne (M 0 1)
  obtain ⟨m10, hm10, h10⟩ := natMul_mem_fractional h1_ne (M 1 0)
  obtain ⟨m11, hm11, h11⟩ := natMul_mem_fractional hL2_ne (M 1 1)
  let s : ℕ := mL1 * m00 * m01 * m10 * m11
  refine ⟨s, by positivity, fun v hv ↦ ?_⟩
  obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
  have hv1_int : (mL1 : F) * v 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨b, hb⟩ := hcL1 (v 1) hv1
    have hcm : (rL1 : F) * (cL1 : F) = (mL1 : F) := by exact_mod_cast hcmL1
    rw [Algebra.smul_def] at hb
    rw [← hcm, mul_assoc, ← hb]
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨rL1 * b, by push_cast; ring⟩
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · have h_eq : ((s : F) • (v ᵥ* M)) 0 =
        ((mL1 * m01 * m10 * m11 : ℕ) : F) * (v 0 * ((m00 : F) * M 0 0)) +
        ((m00 * m01 * m11 : ℕ) : F) * (((mL1 : F) * v 1) * ((m10 : F) * M 1 0)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, s]
      push_cast; ring
    rw [h_eq]
    refine ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
    · simpa [Algebra.smul_def] using ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
        ((mL1 * m01 * m10 * m11 : ℕ) : 𝓞 F) (by simpa using FractionalIdeal.mul_mem_mul hv0 h00)
    · simpa [Algebra.smul_def] using ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
        ((m00 * m01 * m11 : ℕ) : 𝓞 F) (by simpa using FractionalIdeal.mul_mem_mul hv1_int h10)
  · have h_eq : ((s : F) • (v ᵥ* M)) 1 =
        ((mL1 * m00 * m10 * m11 : ℕ) : F) * (v 0 * ((m01 : F) * M 0 1)) +
        ((m00 * m01 * m10 : ℕ) : F) * (((mL1 : F) * v 1) * ((m11 : F) * M 1 1)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, s]
      push_cast; ring
    rw [h_eq]
    refine (L₂ : Submodule (𝓞 F) F).add_mem ?_ ?_
    · simpa [Algebra.smul_def] using (L₂ : Submodule (𝓞 F) F).smul_mem
        ((mL1 * m00 * m10 * m11 : ℕ) : 𝓞 F) (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hv0 h01)
    · simpa [Algebra.smul_def] using (L₂ : Submodule (𝓞 F) F).smul_mem
        ((m00 * m01 * m10 : ℕ) : 𝓞 F) (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hv1_int h11)

/-- `rmMoebiusMap s γ τ` maps `rmLattice P₁ τ` into `rmLattice P₂ (γ • τ)` when `s` multiplies
`v ↦ v ᵥ* γ⁻¹` from `polarizationLattice P₁` into `polarizationLattice P₂`. -/
lemma rmMoebiusMap_mem_rmLattice {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {s : ℕ}
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F)
    (hs : ∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s : F) • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    ∀ l ∈ rmLattice P₁ τ, rmMoebiusMap (s : F) γ τ l ∈ rmLattice P₂ (γ • τ) := by
  rintro _ ⟨v, hv, rfl⟩
  rw [rmMoebiusMap_rmPeriodMap _ hγ]
  exact ⟨_, hs v hv, rfl⟩

/-- The denominator cocycle `j(γ⁻¹, γ τ) j(γ, τ) = 1` at each infinite place. -/
lemma denom_inv_mul_denom {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F)
    (w : InfinitePlace F) :
    UpperHalfPlane.denom (toGLReal w γ⁻¹) ((γ • τ) w) *
      UpperHalfPlane.denom (toGLReal w γ) (τ w) = 1 := by
  have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
    rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ w)]
  have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ⁻¹) (toGLReal w γ) (τ w)
  rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
    ContinuousAlgEquiv.refl_apply] at hc
  exact hc.symm

/-- `rmMoebiusMap s₂ γ⁻¹ (γ • τ) ∘ rmMoebiusMap s₁ γ τ` is the diagonal scaling by `s₁ s₂`. -/
lemma rmMoebiusMap_inv_comp (s₁ s₂ : F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) (w : InfinitePlace F) :
    rmMoebiusMap s₂ γ⁻¹ (γ • τ) (rmMoebiusMap s₁ γ τ z) w =
      (realEmb w (s₁ * s₂) : ℂ) * z w := by
  have hc := denom_inv_mul_denom hγ τ w
  have hd : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hd' : UpperHalfPlane.denom (toGLReal w γ⁻¹) ((γ • τ) w) =
      (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ := eq_inv_of_mul_eq_one_left hc
  simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, map_mul, Complex.ofReal_mul, hd']
  field_simp

/-- `rmMoebiusMap s₁ γ τ ∘ rmMoebiusMap s₂ γ⁻¹ (γ • τ)` is the diagonal scaling by `s₁ s₂`. -/
lemma rmMoebiusMap_comp_inv (s₁ s₂ : F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) (w : InfinitePlace F) :
    rmMoebiusMap s₁ γ τ (rmMoebiusMap s₂ γ⁻¹ (γ • τ) z) w =
      (realEmb w (s₁ * s₂) : ℂ) * z w := by
  have hc := denom_inv_mul_denom hγ τ w
  have hd : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hd' : UpperHalfPlane.denom (toGLReal w γ⁻¹) ((γ • τ) w) =
      (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ := eq_inv_of_mul_eq_one_left hc
  simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, map_mul, Complex.ofReal_mul, hd']
  field_simp

/-- For `s ≠ 0`, the Möbius map `rmMoebiusMap s γ⁻¹ (γ • τ)` as a `ℂ`-linear homeomorphism of
`RMComplexSpace F`, with inverse `rmMoebiusMap s⁻¹ γ τ`. -/
def rmMoebiusEquiv {s : F} (hs : s ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) : RMComplexSpace F ≃L[ℂ] RMComplexSpace F :=
  ContinuousLinearEquiv.ofContinuousLinearMap (rmMoebiusMap s γ⁻¹ (γ • τ))
    (rmMoebiusMap s⁻¹ γ τ)
    (ContinuousLinearMap.ext fun z ↦ funext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, rmMoebiusMap_inv_comp _ _ hγ, inv_mul_cancel₀ hs,
        map_one, Complex.ofReal_one, one_mul, ContinuousLinearMap.id_apply])
    (ContinuousLinearMap.ext fun z ↦ funext fun w ↦ by
      rw [ContinuousLinearMap.comp_apply, rmMoebiusMap_comp_inv _ _ hγ, inv_mul_cancel₀ hs,
        map_one, Complex.ofReal_one, one_mul, ContinuousLinearMap.id_apply])

/-- `rmMoebiusEquiv` is `rmMoebiusMap s γ⁻¹ (γ • τ)`. -/
@[simp]
lemma rmMoebiusEquiv_apply {s : F} (hs : s ≠ 0) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) (z : RMComplexSpace F) :
    rmMoebiusEquiv hs hγ τ z = rmMoebiusMap s γ⁻¹ (γ • τ) z :=
  rfl

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
