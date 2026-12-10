module

public import Lib.HilbertModularForms.Silliman.ThetaGeneric.Data
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Basic.Complex.Basic
public import TauCeti.Algebra.Module.ZLattice.Covolume
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import TauCeti.Analysis.Fourier.Poisson.Lattice
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Tactic.Lemma

/-!
# Rank divisibility (`(-I) ^ m = 1`) for `ThetaLatticeData`

Proves Milnor's signature congruence `(-Complex.I) ^ m = 1` (equivalently `4 ∣ m`, i.e.,
`8 ∣ 2m`) for any even unimodular positive-definite lattice `D : ThetaLatticeData m p F`, via
1-dimensional lattice Poisson summation of the Gaussian theta series `θ(τ)` around the 5-step
`SL₂(ℤ)` cycle `i → 1 + i → (-1 + i)/2 → (1 + i)/2 → -1 + i → i`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Module
open scoped Classical FourierTransform Matrix Real RealInnerProductSpace SchwartzMap

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

namespace ThetaLatticeData

variable {m p : ℕ} {F : Type} [Field F] [NumberField F] (D : ThetaLatticeData m p F)

private abbrev StdReal (m : ℕ) := EuclideanSpace ℝ (Fin (m + m))

private def stdALin : StdReal m ≃ₗ[ℝ] StdReal m where
  toFun u := WithLp.toLp 2 (D.A.mulVec u.ofLp)
  invFun u := WithLp.toLp 2 (D.A⁻¹.mulVec u.ofLp)
  map_add' u v := by ext i; simp [Matrix.mulVec_add]
  map_smul' c u := by ext i; simp [Matrix.mulVec_smul]
  left_inv u := by
    have hu : IsUnit D.A.det := by rw [D.hA_det]; exact isUnit_one
    ext i
    change (D.A⁻¹.mulVec (D.A.mulVec u.ofLp)) i = u i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul D.A hu, Matrix.one_mulVec]
  right_inv u := by
    have hu : IsUnit D.A.det := by rw [D.hA_det]; exact isUnit_one
    ext i
    change (D.A.mulVec (D.A⁻¹.mulVec u.ofLp)) i = u i
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv D.A hu, Matrix.one_mulVec]

private def stdBasis : Basis (Fin (m + m)) ℝ (StdReal m) :=
  (EuclideanSpace.basisFun (Fin (m + m)) ℝ).toBasis.map D.stdALin

private lemma stdBasis_apply (j : Fin (m + m)) (k : Fin (m + m)) :
    D.stdBasis j k = D.A k j := by
  simp only [stdBasis, Basis.map_apply, stdALin, LinearEquiv.coe_mk, LinearMap.coe_mk,
    AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single j]
  · simp [EuclideanSpace.basisFun_apply]
  · intro i _ hi
    simp [EuclideanSpace.basisFun_apply, hi]
  · intro h; exact absurd (Finset.mem_univ j) h

private def stdLat : Submodule ℤ (StdReal m) :=
  Submodule.span ℤ (Set.range D.stdBasis)

private instance : DiscreteTopology D.stdLat := by unfold stdLat; infer_instance
private instance : IsZLattice ℝ D.stdLat := by unfold stdLat; infer_instance

private lemma inner_stdBasis (i j : Fin (m + m)) :
    ⟪D.stdBasis i, D.stdBasis j⟫ = (D.G i j : ℝ) := by
  rw [PiLp.inner_apply]
  have hgram := congrFun (congrFun D.hA_gram i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Int.coe_castRingHom] at hgram
  rw [← hgram]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, stdBasis_apply, mul_comm]

private lemma covolume_stdLat : ZLattice.covolume D.stdLat = 1 := by
  have hsq : ZLattice.covolume D.stdLat ^ 2 = 1 ^ 2 := by
    rw [stdLat, ZLattice.covolume_span_sq_eq_det_gram, one_pow]
    have hgram : Matrix.gram ℝ D.stdBasis = D.G.map (Int.castRingHom ℝ) := by
      ext i j
      simp [Matrix.gram_apply, inner_stdBasis]
    rw [hgram, show (D.G.map (Int.castRingHom ℝ)).det = ((D.G.det : ℤ) : ℝ) from
      ((Int.castRingHom ℝ).map_det D.G).symm, D.hG_det, Int.cast_one]
  exact (pow_left_inj₀ (ZLattice.covolume_nonneg _ _) zero_le_one two_ne_zero).mp hsq

private lemma mem_stdLat_iff (u : StdReal m) :
    u ∈ D.stdLat ↔ ∃ x : Fin (m + m) → ℤ, ∑ i, (x i : ℝ) • D.stdBasis i = u := by
  rw [stdLat, Finsupp.mem_span_range_iff_exists_finsupp]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun i ↦ c i, ?_⟩
    rw [Finsupp.sum_fintype c (fun i a ↦ a • D.stdBasis i) (fun _ ↦ zero_smul ℤ _)]
    exact Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul ℝ (c i) (D.stdBasis i))
  · rintro ⟨x, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm x, ?_⟩
    rw [Finsupp.sum_fintype _ (fun i a ↦ a • D.stdBasis i) (fun _ ↦ zero_smul ℤ _)]
    exact Finset.sum_congr rfl fun i _ ↦ (Int.cast_smul_eq_zsmul ℝ (x i) (D.stdBasis i)).symm

private lemma dual_stdLat : ZLattice.dual D.stdLat = D.stdLat := by
  ext v
  rw [ZLattice.mem_dual, D.mem_stdLat_iff]
  constructor
  · intro hv
    have hb_mem (i : Fin (m + m)) : D.stdBasis i ∈ D.stdLat :=
      Submodule.subset_span ⟨i, rfl⟩
    choose n hn using fun i ↦ hv (D.stdBasis i) (hb_mem i)
    let x : Fin (m + m) → ℤ := (D.G_GL⁻¹).val.mulVec n
    refine ⟨x, ?_⟩
    refine ext_inner_left ℝ fun w ↦ ?_
    have hw : w ∈ Submodule.span ℝ (Set.range D.stdBasis) := by rw [D.stdBasis.span_eq]; trivial
    induction hw using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨i, rfl⟩ := hm
      rw [inner_sum]
      simp_rw [inner_smul_right, inner_stdBasis]
      have hmul : (D.G.mulVec x) i = n i := by
        change (D.G_GL.val.mulVec ((D.G_GL⁻¹).val.mulVec n)) i = n i
        rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
      have hsum : ∑ j, (x j : ℝ) * (D.G i j : ℝ) = (n i : ℝ) := by
        have h' : ((D.G.mulVec x i : ℤ) : ℝ) = (n i : ℝ) := congrArg Int.cast hmul
        rw [← h']
        simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hsum, real_inner_comm, hn i]
    | zero => simp
    | add _ _ _ _ h1 h2 => rw [inner_add_left, inner_add_left, h1, h2]
    | smul c _ _ h1 => rw [inner_smul_left, inner_smul_left, h1]
  · rintro ⟨x, rfl⟩ u hu
    obtain ⟨y, rfl⟩ := (D.mem_stdLat_iff u).mp hu
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_stdBasis]
    refine ⟨∑ i, ∑ j, x i * (y j * D.G i j), ?_⟩
    simp [Int.cast_sum, Int.cast_mul]

private lemma norm_sq_mem_stdLat (ℓ : D.stdLat) :
    ∃ k : ℤ, ‖(ℓ : StdReal m)‖ ^ 2 = 2 * (k : ℝ) := by
  obtain ⟨x, hx⟩ := (D.mem_stdLat_iff ℓ.1).mp ℓ.2
  refine ⟨Q_mat D.G x, ?_⟩
  rw [← real_inner_self_eq_norm_sq, ← hx, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right, inner_stdBasis]
  have h2 := two_mul_Q_mat D.G D.hG_symm D.hG_even x
  have h2R : (2 : ℝ) * ((Q_mat D.G x : ℤ) : ℝ) = ((B_mat D.G x x : ℤ) : ℝ) := by exact_mod_cast h2
  rw [h2R]
  simp only [B_mat, Int.cast_sum, Int.cast_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [conj_trivial, Int.cast_id]; ring

private lemma stdParam_re_pos (τ : UpperHalfPlane) :
    0 < (-(Real.pi * Complex.I * (τ : ℂ))).re := by
  simpa [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im, Real.pi_pos] using
    mul_pos Real.pi_pos τ.im_pos

private def stdTheta (τ : UpperHalfPlane) : ℂ :=
  ∑' ℓ : D.stdLat, SchwartzMap.gaussian (V := StdReal m) (stdParam_re_pos τ) ℓ.1

private lemma stdTheta_add_one (τ τ' : UpperHalfPlane) (h : (τ' : ℂ) = (τ : ℂ) + 1) :
    D.stdTheta τ' = D.stdTheta τ := by
  refine tsum_congr fun ℓ ↦ ?_
  obtain ⟨k, hk⟩ := D.norm_sq_mem_stdLat ℓ
  simp only [SchwartzMap.gaussian_apply]
  have hexp : -(-(Real.pi * Complex.I * (τ' : ℂ))) * (‖(ℓ : StdReal m)‖ : ℂ) ^ 2 =
      -(-(Real.pi * Complex.I * (τ : ℂ))) * (‖(ℓ : StdReal m)‖ : ℂ) ^ 2 +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    have hkC : ((‖(ℓ : StdReal m)‖ : ℂ) ^ 2) = 2 * (k : ℂ) := by
      have := congrArg Complex.ofReal hk
      simpa [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_intCast] using this
    rw [h, hkC]; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma stdTheta_neg_inv (τ τ' : UpperHalfPlane) (h : (τ' : ℂ) = -(τ : ℂ)⁻¹) :
    D.stdTheta τ' = (-Complex.I * (τ : ℂ)) ^ m * D.stdTheta τ := by
  let g := SchwartzMap.gaussian (V := StdReal m) (stdParam_re_pos τ')
  have hpois := SchwartzMap.tsum_eq_tsum_dual_fourier g D.stdLat 0
  simp only [zero_add, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, D.covolume_stdLat, Complex.ofReal_one, inv_one, one_mul] at hpois
  rw [stdTheta, hpois]
  have hmem : ∀ u, u ∈ ZLattice.dual D.stdLat ↔ u ∈ D.stdLat := fun u ↦ by rw [D.dual_stdLat]
  let eqv : D.stdLat ≃ ZLattice.dual D.stdLat :=
    ⟨fun ℓ ↦ ⟨ℓ.1, (hmem ℓ.1).mpr ℓ.2⟩,
      fun ℓ ↦ ⟨ℓ.1, (hmem ℓ.1).mp ℓ.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← eqv.tsum_eq, stdTheta, ← tsum_mul_left]
  refine tsum_congr fun ℓ ↦ ?_
  have hcoe : ((eqv ℓ : ZLattice.dual D.stdLat) : StdReal m) = (ℓ : StdReal m) := rfl
  rw [hcoe]
  change 𝓕 (g : StdReal m → ℂ) ℓ.1 = _
  rw [SchwartzMap.coe_gaussian, fourier_gaussian_innerProductSpace (stdParam_re_pos τ'),
    SchwartzMap.gaussian_apply]
  have hτ0 : (τ : ℂ) ≠ 0 := UpperHalfPlane.ne_zero τ
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdim : (Module.finrank ℝ (StdReal m) / 2 : ℂ) = (m : ℂ) := by
    rw [finrank_euclideanSpace_fin]
    push_cast
    ring
  have hc1 : (Real.pi : ℂ) / -(Real.pi * Complex.I * (τ' : ℂ)) = -Complex.I * (τ : ℂ) := by
    rw [h]; field_simp [hpi, hτ0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  have hc2 : -(Real.pi : ℂ) ^ 2 * (‖(ℓ : StdReal m)‖ : ℂ) ^ 2 / -(Real.pi * Complex.I * (τ' : ℂ)) =
      -(-(Real.pi * Complex.I * (τ : ℂ))) * (‖(ℓ : StdReal m)‖ : ℂ) ^ 2 := by
    rw [h]; field_simp [hpi, hτ0, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [hdim, hc1, hc2, Complex.cpow_natCast]

include D in
/-- Milnor's signature congruence: for any even unimodular positive-definite lattice of rank `2m`,
`(-I)^m = 1` (equivalently `4 ∣ m`). -/
theorem neg_I_pow_eq_one : (-Complex.I) ^ m = 1 := by
  let w₀ : UpperHalfPlane := ⟨Complex.I, by simp⟩
  let w₁ : UpperHalfPlane := ⟨1 + Complex.I, by simp⟩
  let w₂ : UpperHalfPlane := ⟨(-1 + Complex.I) / 2, by norm_num⟩
  let w₃ : UpperHalfPlane := ⟨(1 + Complex.I) / 2, by norm_num⟩
  let w₄ : UpperHalfPlane := ⟨-1 + Complex.I, by simp⟩
  have hw₁ : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  have h01 : D.stdTheta w₁ = D.stdTheta w₀ :=
    D.stdTheta_add_one w₀ w₁ (by simp [w₀, w₁, add_comm])
  have h12 : D.stdTheta w₂ = (-Complex.I * (w₁ : ℂ)) ^ m * D.stdTheta w₁ := by
    refine D.stdTheta_neg_inv w₁ w₂ ?_
    change (-1 + Complex.I) / 2 = -(1 + Complex.I)⁻¹
    field_simp [hw₁]; linear_combination Complex.I_sq
  have h23 : D.stdTheta w₃ = D.stdTheta w₂ := by
    refine D.stdTheta_add_one w₂ w₃ ?_
    change (1 + Complex.I) / 2 = (-1 + Complex.I) / 2 + 1; ring
  have h34 : D.stdTheta w₄ = (-Complex.I * (w₃ : ℂ)) ^ m * D.stdTheta w₃ := by
    refine D.stdTheta_neg_inv w₃ w₄ ?_
    change -1 + Complex.I = -((1 + Complex.I) / 2)⁻¹
    rw [inv_div]; field_simp [hw₁]; linear_combination Complex.I_sq
  have h40 : D.stdTheta w₀ = D.stdTheta w₄ := by
    refine D.stdTheta_add_one w₄ w₀ ?_
    change Complex.I = -1 + Complex.I + 1; ring
  have hcycle : D.stdTheta w₀ = (-Complex.I) ^ m * D.stdTheta w₀ := by
    calc D.stdTheta w₀ = D.stdTheta w₄ := h40
      _ = (-Complex.I * (w₃ : ℂ)) ^ m * D.stdTheta w₃ := h34
      _ = (-Complex.I * (w₃ : ℂ)) ^ m * ((-Complex.I * (w₁ : ℂ)) ^ m * D.stdTheta w₀) := by
          rw [h23, h12, h01]
      _ = ((-Complex.I * (w₃ : ℂ)) * (-Complex.I * (w₁ : ℂ))) ^ m * D.stdTheta w₀ := by
          rw [← mul_assoc, ← mul_pow]
      _ = (-Complex.I) ^ m * D.stdTheta w₀ := by
          congr 2
          change (-Complex.I * ((1 + Complex.I) / 2)) * (-Complex.I * (1 + Complex.I)) = -Complex.I
          apply Complex.ext
          · simp
          · simp; norm_num
  have hne : D.stdTheta w₀ ≠ 0 := by
    have hterm (ℓ : D.stdLat) :
        SchwartzMap.gaussian (V := StdReal m) (stdParam_re_pos w₀) ℓ.1 =
          ((Real.exp (-Real.pi * ‖(ℓ : StdReal m)‖ ^ 2) : ℝ) : ℂ) := by
      simp only [SchwartzMap.gaussian_apply, Complex.ofReal_exp]
      congr 1
      change -(-(Real.pi * Complex.I * Complex.I)) * (‖(ℓ : StdReal m)‖ : ℂ) ^ 2 = _
      rw [mul_assoc (Real.pi : ℂ), Complex.I_mul_I]
      push_cast; ring
    have hsumR : Summable fun ℓ : D.stdLat ↦ Real.exp (-Real.pi * ‖(ℓ : StdReal m)‖ ^ 2) := by
      have hs := ZLattice.summable_norm_poisson_left D.stdLat
        (SchwartzMap.gaussian (V := StdReal m) (stdParam_re_pos w₀)) 0
      refine hs.congr fun ℓ ↦ ?_
      rw [zero_add, hterm ℓ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hval : D.stdTheta w₀ = ((∑' ℓ : D.stdLat, Real.exp (-Real.pi * ‖(ℓ : StdReal m)‖ ^ 2) : ℝ) : ℂ) := by
      rw [stdTheta, Complex.ofReal_tsum]
      exact tsum_congr hterm
    have hpos : (0 : ℝ) < ∑' ℓ : D.stdLat, Real.exp (-Real.pi * ‖(ℓ : StdReal m)‖ ^ 2) :=
      lt_of_lt_of_le (Real.exp_pos _)
        (hsumR.le_tsum (0 : D.stdLat) fun ℓ _ ↦ (Real.exp_pos _).le)
    rw [hval]
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  exact mul_right_cancel₀ hne (by rw [one_mul]; exact hcycle.symm)

end ThetaLatticeData

end Lib.HilbertModularForms.Silliman.ThetaGeneric
