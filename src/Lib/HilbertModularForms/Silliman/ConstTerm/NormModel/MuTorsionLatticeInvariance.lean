module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionApprox
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalInvariance
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMPrincipalRigidity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lattice, Form, Multiplier, and Torsion-Vector Invariance (`MuTorsionLatticeInvariance`)

Algebraic and analytic invariance lemmas for `γ ∈ SL₂(F)` with off-diagonals in
`2 * M_odd * torsNorm 𝔫 * periodIdeal^±1` and diagonals `≡ 1 mod M_odd`, working for ALL primes `p`
(including `p = 2` with inert `2`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section LatticeInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [IsTotallyReal F] in
lemma inv_fin_two_entries {γ : GL (Fin 2) F} (hdet : γ.det = 1) :
    ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ∧
    ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 = -(γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∧
    ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 = -(γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∧
    ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 = (γ : Matrix (Fin 2) (Fin 2) F) 0 0 := by
  have hinv : ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      (γ : Matrix (Fin 2) (Fin 2) F).adjugate := by
    rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply, hdet]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hinv, Matrix.adjugate_fin_two]

omit [IsTotallyReal F] in
lemma vecMul_inv_mem_polarizationLattice_of_bounds (P : PolarizationData F) (c : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hdet : γ.det = 1) {α ε : 𝓞 F}
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε)
    (h01 : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    {u : Fin 2 → F} (hu : u ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)) :
    u ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) ∈
      polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin_two_entries hdet
  obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp hu
  have hu1' : u 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by simpa [periodIdeal] using hu1
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi00, hi10, h11]
    have ht1 : u 0 * algebraMap (𝓞 F) F ε ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ ε hu0
    have ht2 : u 1 * -(γ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_neg]
      refine Submodule.neg_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ?_
      have hp := FractionalIdeal.mul_mem_mul h10 hu1'
      rw [inv_mul_cancel₀ (periodIdeal P c).ne_zero, mul_comm] at hp
      exact hp
    exact Submodule.add_mem _ ht1 ht2
  · suffices h : (u ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by
      simpa [periodIdeal] using h
    simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi01, hi11, h00]
    have ht1 : u 0 * -(γ : Matrix (Fin 2) (Fin 2) F) 0 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_neg]
      refine Submodule.neg_mem _ ?_
      simpa [one_mul] using FractionalIdeal.mul_mem_mul hu0 h01
    have ht2 : u 1 * algebraMap (𝓞 F) F α ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mul_comm, ← Algebra.smul_def]
      exact Submodule.smul_mem _ α hu1'
    exact Submodule.add_mem _ ht1 ht2

lemma rmAutomorphyForm_moebius_of_det_one (e : F) (N : ℕ) {γ : GL (Fin 2) F}
    (_hγ : γ ∈ GL2Plus F) (hdet : γ.det = 1) (τ : HilbertHalfSpace F) (u v : RMComplexSpace F) :
    rmAutomorphyForm e N (γ • τ) (rmMoebiusMap 1 γ τ u) (rmMoebiusMap 1 γ τ v) =
      rmAutomorphyForm e N τ u v := by
  simp only [rmAutomorphyForm_apply, rmMoebiusMap, ContinuousLinearMap.pi_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, map_one,
    Complex.ofReal_one, one_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have him : ((γ • τ) w).im =
      (τ w).im / Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
    change (toGLReal w γ • τ w).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq]
    have hwd : (toGLReal w γ).det.val = 1 := by
      simp [toGLReal, Matrix.GeneralLinearGroup.map_det, hdet]
    simp [hwd]
  have hdn : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hns : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hdn).ne'
  rw [him]
  have hconj : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ *
      (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ =
      (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ)⁻¹ := by
    rw [map_inv₀, ← mul_inv_rev, Complex.mul_conj', Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hdiv : ((Real.pi * (N : ℝ) * realEmb w e /
      ((τ w).im / Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w))) : ℝ) : ℂ) *
      (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ)⁻¹ =
      ((Real.pi * (N : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) := by
    push_cast; field_simp [hns, (τ w).im_pos.ne']
  calc ((Real.pi * (N : ℝ) * realEmb w e /
          ((τ w).im / Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w))) : ℝ) : ℂ) *
        (starRingEnd ℂ ((UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ * u w)) *
        ((UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ * v w)
      = ((Real.pi * (N : ℝ) * realEmb w e /
          ((τ w).im / Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w))) : ℝ) : ℂ) *
          (starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹ *
            (UpperHalfPlane.denom (toGLReal w γ) (τ w))⁻¹) *
          starRingEnd ℂ (u w) * v w := by
        rw [map_mul, map_inv₀]; ring
    _ = ((Real.pi * (N : ℝ) * realEmb w e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (u w) * v w := by
        rw [hconj, hdiv]

lemma rmMultiplier_moebius_eq_of_even_offDiag (P : PolarizationData F) {p0 : ℕ} {e : F}
    {c : NarrowClassGroup F} (he : IsOddPolChoice (P.t c) p0 e) (N : ℕ)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hdet : γ.det = 1) {α ε : 𝓞 F}
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε)
    (h01 : ∃ β' : F, (γ : Matrix (Fin 2) (Fin 2) F) 0 1 = 2 * β' ∧
      β' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10 : ∃ δ' : F, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 2 * δ' ∧
      δ' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (τ : HilbertHalfSpace F) {l : RMComplexSpace F}
    (hl : l ∈ rmLattice (P.t c) τ) :
    rmMultiplier e N τ l = rmMultiplier e N (γ • τ) (rmMoebiusMap 1 γ τ l) := by
  obtain ⟨u, hu, rfl⟩ := hl
  obtain ⟨β', hβ_eq, hβ_mem⟩ := h01
  obtain ⟨δ', hδ_eq, hδ_mem⟩ := h10
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin_two_entries hdet
  let u' : Fin 2 → F := u ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  have hu'0 : u' 0 = (ε : F) * u 0 - 2 * δ' * u 1 := by
    simp only [u', Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi00, hi10, h11, hδ_eq]
    ring
  have hu'1 : u' 1 = -2 * β' * u 0 + (α : F) * u 1 := by
    simp only [u', Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi01, hi11, h00, hβ_eq]
    ring
  have hdet_alg : (α : F) * (ε : F) - (2 * β') * (2 * δ') = 1 := by
    have hd : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
      rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply, hdet]; rfl
    rwa [h00, h11, hβ_eq, hδ_eq] at hd
  have hdiff_u : u' 0 * u' 1 - u 0 * u 1 =
      2 * (-(ε : F) * (u 0 * u 0) * β' + 4 * (u 0 * β') * (δ' * u 1) -
        (α : F) * (δ' * u 1) * u 1) := by
    rw [hu'0, hu'1]
    linear_combination (u 0 * u 1) * hdet_alg
  have h_tr_int : ∀ x y : F, x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) →
      y ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) →
      ∃ k : ℤ, ∑ pl : InfinitePlace F, (realEmb pl (e * x * y) : ℝ) = k := by
    intro x y hx hy
    have hey : e * x * y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hxy := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul he.1 hx) hy
      rw [mul_one, periodIdeal, coe_polarizationCoordinateIdeal, ← mul_assoc,
        mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at hxy
      exact hxy
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hey 1
      (FractionalIdeal.one_mem_one _)
    refine ⟨k, ?_⟩
    rw [sum_realEmb_eq_trace, show e * x * y = (e * x * y) * 1 from (mul_one _).symm,
      ← Algebra.traceForm_apply, ← hk]; simp
  obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp hu
  have hu1' : u 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by simpa [periodIdeal] using hu1
  have h_prod1 : -(ε : F) * (u 0 * u 0) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [neg_mul]
    refine Submodule.neg_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ?_
    have h00_1 := FractionalIdeal.mul_mem_mul hu0 hu0
    rw [mul_one] at h00_1
    simpa [Algebra.smul_def] using
      Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ε h00_1
  have h_u0β : u 0 * β' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [one_mul] using FractionalIdeal.mul_mem_mul hu0 hβ_mem
  have h_δu1 : δ' * u 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hp := FractionalIdeal.mul_mem_mul hδ_mem hu1'
    rwa [inv_mul_cancel₀ (periodIdeal P c).ne_zero] at hp
  have h_prod2 : 4 * (δ' * u 1) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Algebra.smul_def, map_ofNat] using
      Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (4 : 𝓞 F) h_δu1
  have h_prod3 : (α : F) * (δ' * u 1) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Algebra.smul_def] using
      Submodule.smul_mem ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) α h_δu1
  obtain ⟨k₁, hk₁⟩ := h_tr_int _ β' h_prod1 hβ_mem
  obtain ⟨k₂, hk₂⟩ := h_tr_int _ (u 0 * β') h_prod2 h_u0β
  obtain ⟨k₃, hk₃⟩ := h_tr_int _ (u 1) h_prod3 hu1'
  rw [rmMoebiusMap_rmPeriodMap _ hγ]
  simp only [rmMultiplier, rmCoord_rmPeriodMap, one_smul]
  rw [eq_comm, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨(N : ℤ) * (k₁ + k₂ - k₃), ?_⟩
  have hsum : ∑ pl : InfinitePlace F, (realEmb pl (e * (u' 0 * u' 1 - u 0 * u 1)) : ℝ) =
      2 * ((k₁ + k₂ - k₃ : ℤ) : ℝ) := by
    have hsplit : e * (u' 0 * u' 1 - u 0 * u 1) =
        2 * (e * (-(ε : F) * (u 0 * u 0)) * β' + e * (4 * (δ' * u 1)) * (u 0 * β') -
          e * ((α : F) * (δ' * u 1)) * u 1) := by
      rw [hdiff_u]; ring
    have hterm : ∀ pl : InfinitePlace F,
        (realEmb pl (e * (u' 0 * u' 1 - u 0 * u 1)) : ℝ) =
        2 * ((realEmb pl (e * (-(ε : F) * (u 0 * u 0)) * β') : ℝ) +
          (realEmb pl (e * (4 * (δ' * u 1)) * (u 0 * β')) : ℝ) -
          (realEmb pl (e * ((α : F) * (δ' * u 1)) * u 1) : ℝ)) := fun pl ↦ by
      rw [hsplit]
      simp only [map_mul, map_sub, map_add, map_ofNat]
    simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hk₁, hk₂, hk₃]
    push_cast; ring
  have h_exp : ∑ pl : InfinitePlace F, realEmb pl (e * u' 0 * u' 1) -
      ∑ pl : InfinitePlace F, realEmb pl (e * u 0 * u 1) =
      ∑ pl : InfinitePlace F, realEmb pl (e * (u' 0 * u' 1 - u 0 * u 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun pl _ ↦ ?_
    rw [← map_sub]; congr 1; ring
  have h_real : (∑ pl : InfinitePlace F, realEmb pl (e * u' 0 * u' 1) : ℝ) -
      ∑ pl : InfinitePlace F, realEmb pl (e * u 0 * u 1) = 2 * ((k₁ + k₂ - k₃ : ℤ) : ℝ) :=
    h_exp.trans hsum
  have hmul_c (x : Fin 2 → F) :
      (∑ w : InfinitePlace F,
        (((N : ℝ) * realEmb w e * realEmb w (x 0) * realEmb w (x 1) : ℝ) : ℂ)) =
      (N : ℂ) * ((∑ w : InfinitePlace F, realEmb w (e * x 0 * x 1) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by simp only [map_mul, Complex.ofReal_mul]; ring
  rw [show (u ᵥ* ((γ : Matrix (Fin 2) (Fin 2) F)⁻¹)) = u' from by
    simp only [u', Matrix.coe_units_inv]]
  rw [hmul_c u', hmul_c u]
  have hc : Real.pi * Complex.I * ((N : ℂ) *
      ((∑ pl : InfinitePlace F, realEmb pl (e * u' 0 * u' 1) : ℝ) : ℂ)) -
      Real.pi * Complex.I * ((N : ℂ) *
      ((∑ pl : InfinitePlace F, realEmb pl (e * u 0 * u 1) : ℝ) : ℂ)) =
      ↑((N : ℤ) * (k₁ + k₂ - k₃)) * (2 * ↑Real.pi * Complex.I) := by
    rw [← mul_sub, ← mul_sub, ← Complex.ofReal_sub, h_real]
    push_cast; ring
  linear_combination hc

lemma levelLiftVec_sub_mem_polarizationLattice (P : PolarizationData F) (c : NarrowClassGroup F)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t c) p0 e) {L_lev : ℕ} (hL : L_lev ≠ 0)
    {γ : GL (Fin 2) F} (hdet : γ.det = 1) {α ε : 𝓞 F}
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h11 : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε)
    (hα : α - 1 ∈ Ideal.span {((L_lev * polDegree (P.t c) e : ℕ) : 𝓞 F)})
    (hε : ε - 1 ∈ Ideal.span {((L_lev * polDegree (P.t c) e : ℕ) : 𝓞 F)})
    (h01 : ∃ β₁ : F, (γ : Matrix (Fin 2) (Fin 2) F) 0 1 =
        ((L_lev * polDegree (P.t c) e : ℕ) : F) * β₁ ∧
      β₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (h10 : ∃ δ₁ : F, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 =
        ((L_lev * polDegree (P.t c) e : ℕ) : F) * δ₁ ∧
      δ₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (ω : RMLevelIndex (P.t c) e L_lev) :
    rmLevelLiftVec (P.t c) e L_lev ω ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
      rmLevelLiftVec (P.t c) e L_lev ω ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  set M_odd : ℕ := L_lev * polDegree (P.t c) e
  have hw := rmLevelLift_vec_mul_mem he hL ω
  obtain ⟨hw0, hw1⟩ := mem_polarizationLattice.mp hw
  have hw1' : (M_odd : F) * rmLevelLiftVec (P.t c) e L_lev ω 1 ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by simpa [periodIdeal, M_odd] using hw1
  obtain ⟨kα, hkα⟩ := Ideal.mem_span_singleton.mp hα
  obtain ⟨kε, hkε⟩ := Ideal.mem_span_singleton.mp hε
  obtain ⟨β₁, hβ_eq, hβ_mem⟩ := h01
  obtain ⟨δ₁, hδ_eq, hδ_mem⟩ := h10
  obtain ⟨hi00, hi01, hi10, hi11⟩ := inv_fin_two_entries hdet
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · have h0 : (rmLevelLiftVec (P.t c) e L_lev ω ᵥ*
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
        rmLevelLiftVec (P.t c) e L_lev ω) 0 =
        (kε : F) * ((M_odd : F) * rmLevelLiftVec (P.t c) e L_lev ω 0) -
        δ₁ * ((M_odd : F) * rmLevelLiftVec (P.t c) e L_lev ω 1) := by
      simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi00, hi10, h11,
        hδ_eq]
      have hε' : (ε : F) - 1 = (M_odd : F) * (kε : F) := by exact_mod_cast hkε
      linear_combination (rmLevelLiftVec (P.t c) e L_lev ω 0) * hε'
    rw [h0]
    refine Submodule.sub_mem _ ?_ ?_
    · simpa [Algebra.smul_def, M_odd] using Submodule.smul_mem _ kε hw0
    · have hp := FractionalIdeal.mul_mem_mul hδ_mem hw1'
      rwa [inv_mul_cancel₀ (periodIdeal P c).ne_zero] at hp
  · suffices h : (rmLevelLiftVec (P.t c) e L_lev ω ᵥ*
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
        rmLevelLiftVec (P.t c) e L_lev ω) 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by
      simpa [periodIdeal] using h
    have h1 : (rmLevelLiftVec (P.t c) e L_lev ω ᵥ*
        ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) -
        rmLevelLiftVec (P.t c) e L_lev ω) 1 =
        -β₁ * ((M_odd : F) * rmLevelLiftVec (P.t c) e L_lev ω 0) +
        (kα : F) * ((M_odd : F) * rmLevelLiftVec (P.t c) e L_lev ω 1) := by
      simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi01, hi11, h00,
        hβ_eq]
      have hα' : (α : F) - 1 = (M_odd : F) * (kα : F) := by exact_mod_cast hkα
      linear_combination (rmLevelLiftVec (P.t c) e L_lev ω 1) * hα'
    rw [h1]
    refine Submodule.add_mem _ ?_ ?_
    · rw [neg_mul]
      refine Submodule.neg_mem _ ?_
      dsimp only [M_odd]
      simpa [mul_one] using FractionalIdeal.mul_mem_mul hβ_mem hw0
    · simpa [Algebra.smul_def, M_odd] using Submodule.smul_mem _ kα hw1'

omit [IsTotallyReal F] in
lemma muTorsVec_sub_mem_polarizationLattice (P : PolarizationData F) (p : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ)
    {γ : GL (Fin 2) F} (hdet : γ.det = 1) {α : 𝓞 F}
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α)
    (h10 : ∃ δ₁ : F, (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = (torsNorm 𝔫 : F) * δ₁ ∧
      δ₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
    (hα_mod : α - crtRep p 𝔫 a ∈ 𝔫.1) (t : MuTorsIdx P 𝔫 c) :
    (![0, muTorsRep t] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
      ![0, muTorsRep (muTorsAct (crtRep p 𝔫 a) t)] ∈
        polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨-, -, hi10, hi11⟩ := inv_fin_two_entries hdet
  obtain ⟨δ₁, hδ_eq, hδ_mem⟩ := h10
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi10, hδ_eq,
      zero_mul, zero_add, sub_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [show muTorsRep t * -((torsNorm 𝔫 : F) * δ₁) =
        -(δ₁ * ((torsNorm 𝔫 : F) * muTorsRep t)) by ring]
    refine Submodule.neg_mem _ ?_
    have htm : (torsNorm 𝔫 : F) * muTorsRep t ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := muTorsRep_torsNorm_mem P 𝔫 c t
      change _ ∈ muTorsFracIdeal P c at hm
      rw [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at hm
      exact hm
    have hp := FractionalIdeal.mul_mem_mul hδ_mem htm
    rwa [inv_mul_cancel₀ (periodIdeal P c).ne_zero] at hp
  · suffices h : ((![0, muTorsRep t] ᵥ* ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) -
        ![0, muTorsRep (muTorsAct (crtRep p 𝔫 a) t)]) 1 ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) by
      simpa [periodIdeal] using h
    simp only [Pi.sub_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hi11, h00,
      zero_mul, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hsplit : muTorsRep t * (α : F) - muTorsRep (muTorsAct (crtRep p 𝔫 a) t) =
        ((α - crtRep p 𝔫 a : 𝓞 F) : F) * muTorsRep t -
          (muTorsRep (muTorsAct (crtRep p 𝔫 a) t) - (crtRep p 𝔫 a : F) * muTorsRep t) := by
      push_cast; ring
    rw [hsplit]
    have hm1 : ((α - crtRep p 𝔫 a : 𝓞 F) : F) * muTorsRep t ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := muTorsRep_mem P 𝔫 c t _ hα_mod
      change _ ∈ muTorsFracIdeal P c at hm
      rw [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at hm
      exact hm
    have hm2 : muTorsRep (muTorsAct (crtRep p 𝔫 a) t) - (crtRep p 𝔫 a : F) * muTorsRep t ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := muTorsRep_smul_sub_mem (crtRep p 𝔫 a) t
      change _ ∈ muTorsFracIdeal P c at hm
      rw [muTorsFracIdeal, ← coe_polarizationCoordinateIdeal (P.t c)] at hm
      exact hm
    exact Submodule.sub_mem _ hm1 hm2

omit [IsTotallyReal F] in
lemma mem_mul_span_factor {J : FractionalIdeal (𝓞 F)⁰ F} {d m : ℕ}
    (hdvd : d ∣ m) (hm : m ≠ 0) {x : F}
    (hx : x ∈ J * ((natIdeal F hm).1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ y : F, x = (d : F) * y ∧ y ∈ J := by
  obtain ⟨q, rfl⟩ := hdvd
  have hle : ((natIdeal F hm).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (d : F) := by
    dsimp [natIdeal]
    rw [FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_le_iff_mem,
      Nat.cast_mul, mul_comm, FractionalIdeal.mem_spanSingleton]
    exact ⟨(q : 𝓞 F), by rw [Algebra.smul_def]; simp⟩
  have hx' := (FractionalIdeal.mul_le.mpr fun a ha b hb ↦
    FractionalIdeal.mul_mem_mul ha (hle hb)) hx
  rw [mul_comm] at hx'
  obtain ⟨y, hy, hyx⟩ := FractionalIdeal.mem_singleton_mul.mp hx'
  exact ⟨y, hyx, hy⟩

end LatticeInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
