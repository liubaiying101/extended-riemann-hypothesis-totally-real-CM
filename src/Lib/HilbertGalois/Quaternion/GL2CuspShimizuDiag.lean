module

public import Lib.HilbertGalois.Quaternion.GL2CuspCoords
public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.BergmanPoincareKernel
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.CongruenceLevel.Conj

/-!
# Shimizu diagonal kernel bound, modular quadratic counting, and cusp stabilizer structure

Round-8 helper ticket 2/3 for Shimizu (1963) Lemma 5 (`GL2CuspHoroballInt`):
* `bergmanDiag_mul_center_norm`: `‖bergmanDiag P k φ c (γ * a) z‖ₑ = ‖bergmanDiag P k φ c γ z‖ₑ`
  for `a ∈ gl2CenterUnitsIn 𝔫` (unconditional, no `hZ` needed).
* `bergmanDiagArch_shimizu_le`: pointwise Shimizu Lemma 5 bound on `‖bergmanDiagArch k γ (hilbertXT x l)‖ₑ`
  when `γ.1 1 0 ≠ 0`, via `shimizu_denom_sq_lower`.
* `card_mul_eq_mod_ideal_le`: elementary bound `#{a, d ∈ 𝓞_F / (c') | a d = D'} ≤ N(c') * N(D')`.
* `exists_cusp_stab_subgroup`: explicit finite-index `U_σ ⋊ V_σ` matrices inside `Gamma P 𝔫 c`
  fixing `cuspOfBottomRow σ`.
* `exists_finite_det_denom`: finite totally positive determinant set `F_D`, common denominator `N₀`,
  and unit-power balancing constant `c_bal` for support matrices of `φ`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The extended norm `‖bergmanDiag P k φ c γ z‖ₑ` is invariant under multiplying `γ` by any
central element `a ∈ gl2CenterUnitsIn 𝔫`. -/
theorem bergmanDiag_mul_center_norm (P : PolarizationData F) (k : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ) (c : NarrowClassGroup F)
    {γ a : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (ha : a ∈ gl2CenterUnitsIn 𝔫)
    (z : HilbertHalfSpace F) :
    ‖bergmanDiag P k φ c (γ * a) z‖ₑ = ‖bergmanDiag P k φ c γ z‖ₑ := by
  obtain ⟨⟨α, rfl⟩, haK⟩ := ha; let s := Matrix.GeneralLinearGroup.scalar (Fin 2) α
  have hs_pos : s ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α.ne_zero
  have hs_smul : s • z = z := smul_eq_self_of_mem_center
    (Subgroup.mem_center_iff.mpr fun M ↦ Units.ext (Matrix.ext fun i j ↦ by simp [s, Matrix.GeneralLinearGroup.coe_scalar, mul_comm])) z
  have hs_comm : diagEmb s * componentRep P c = componentRep P c * diagEmb s := Units.ext (Matrix.ext fun i j ↦ by
    simp [s, diagEmb, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hφ_eq : φ ((componentRep P c)⁻¹ * diagEmb (γ * s) * componentRep P c) = φ ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) := by
    rw [map_mul, show (componentRep P c)⁻¹ * (diagEmb γ * diagEmb s) * componentRep P c =
      ((componentRep P c)⁻¹ * diagEmb γ * componentRep P c) * diagEmb s by simp only [mul_assoc, hs_comm]]; exact hφ.2.1 _ haK _
  have haut_mul : automorphyFactor (k : ℤ) (γ * s) z = automorphyFactor (k : ℤ) γ z * automorphyFactor (k : ℤ) s z := by
    simpa [slash, hs_smul, mul_comm] using congrFun (slash_mul (k : ℤ) hγ hs_pos (fun _ ↦ (1 : ℂ))) z
  have haut_s : ‖automorphyFactor (k : ℤ) s z‖ = 1 := by
    have h1 := prodIm_smul_eq k hs_pos z; rw [hs_smul, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h1
    have hsq : ‖automorphyFactor (k : ℤ) s z‖ ^ 2 = 1 := by
      exact_mod_cast mul_right_cancel₀ (pow_ne_zero k (Complex.ofReal_ne_zero.mpr (prod_im_pos z).ne')) (h1.symm.trans (one_mul _).symm)
    nlinarith [norm_nonneg (automorphyFactor (k : ℤ) s z)]
  have hnorm : ‖bergmanDiag P k φ c (γ * s) z‖ = ‖bergmanDiag P k φ c γ z‖ := by
    simp only [bergmanDiag, bergmanDiagArch, norm_mul, Complex.norm_conj, hφ_eq, mul_smul, hs_smul, haut_mul, haut_s, mul_one]
  simpa only [← ofReal_norm] using congrArg ENNReal.ofReal hnorm

/-- Pointwise Shimizu (1963) Lemma 5 upper bound on `‖bergmanDiagArch k γ (hilbertXT x l)‖ₑ`
for any `γ ∈ GL₂⁺(F)` with `γ.1 1 0 ≠ 0`. -/
theorem bergmanDiagArch_shimizu_le {k : ℕ} (hk : 3 ≤ k) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hc : γ.1 1 0 ≠ 0) (x l : InfinitePlace F → ℝ) :
    ‖bergmanDiagArch k γ (hilbertXT x l)‖ₑ ≤
      ENNReal.ofReal ((((k : ℝ) - 1) / (4 * Real.pi)) ^ Fintype.card (InfinitePlace F) *
        4 ^ (k * Fintype.card (InfinitePlace F)) *
        ∏ τ : InfinitePlace F, (realEmb τ (γ.det : F)) ^ ((k : ℝ) / 2) *
          ((realEmb τ (γ.1 1 0)) ^ 2 * (Real.exp (l τ)) ^ 2 +
            (realEmb τ (γ.1 0 0 + γ.1 1 1)) ^ 2 +
            (realEmb τ (γ.1 1 0)) ^ 2 *
              (x τ + realEmb τ (γ.1 1 1 - γ.1 0 0) / (2 * realEmb τ (γ.1 1 0))) ^ 2 +
            realEmb τ (γ.det : F)) ^ (-(k : ℝ) / 2)) := by
  let z := hilbertXT x l
  have hdet_pos (τ : InfinitePlace F) : 0 < realEmb τ (γ.det : F) :=
    NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) τ (IsTotallyReal.isReal τ)
  have hdet_eq (τ : InfinitePlace F) : ((toGLReal τ γ).det : ℝ) = realEmb τ (γ.det : F) := by simp [toGLReal, RingHom.map_det]
  have hdet_prod : ‖detNormFactor (k : ℤ) γ‖ = ∏ τ : InfinitePlace F, (realEmb τ (γ.det : F)) ^ ((k : ℝ) / 2) := by
    have hnorm_pos : 0 < (Algebra.norm ℚ (γ.det : F) : ℝ) := by rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hdet_pos τ
    rw [detNormFactor, Int.cast_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_pos hnorm_pos, ← prod_realEmb_eq_norm, prod_rpow_eq _ _ (fun τ _ ↦ (hdet_pos τ).le)]
  have hconst_nn : 0 ≤ ((k : ℝ) - 1) / (4 * Real.pi) := div_nonneg (by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith) (by positivity)
  have hnorm_diag : ‖bergmanDiagArch k γ z‖ = (((k : ℝ) - 1) / (4 * Real.pi)) ^ Fintype.card (InfinitePlace F) *
      ∏ τ : InfinitePlace F, (realEmb τ (γ.det : F)) ^ ((k : ℝ) / 2) *
        (‖bergmanFactor1D k (z τ) (toGLReal τ γ • z τ)‖ * ‖UpperHalfPlane.denom (toGLReal τ γ) (z τ)‖ ^ (-(k : ℤ)) * (z τ).im ^ k) := by
    simp only [bergmanDiagArch, bergmanKernel, automorphyFactor, prodIm, HilbertModularForms.smul_apply, norm_mul, norm_pow,
      Complex.norm_conj, norm_prod, norm_zpow, show (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) = ((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_of_nonneg hconst_nn, hdet_prod, Real.norm_of_nonneg (UpperHalfPlane.im_pos _).le]
    rw [← Finset.prod_pow, show ∀ (A B C D E : ℝ), (A * B * (C * D)) * E = A * (B * C * D * E) by intros; ring]
    congr 1; simp_rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun τ _ ↦ by ring
  have hplace (τ : InfinitePlace F) : ‖bergmanFactor1D k (z τ) (toGLReal τ γ • z τ)‖ *
        ‖UpperHalfPlane.denom (toGLReal τ γ) (z τ)‖ ^ (-(k : ℤ)) * (z τ).im ^ k ≤
      4 ^ k * ((realEmb τ (γ.1 1 0)) ^ 2 * (Real.exp (l τ)) ^ 2 + (realEmb τ (γ.1 0 0 + γ.1 1 1)) ^ 2 +
          (realEmb τ (γ.1 1 0)) ^ 2 * (x τ + realEmb τ (γ.1 1 1 - γ.1 0 0) / (2 * realEmb τ (γ.1 1 0))) ^ 2 +
          realEmb τ (γ.det : F)) ^ (-(k : ℝ) / 2) := by
    let g := toGLReal τ γ; let a := realEmb τ (γ.1 0 0); let b := realEmb τ (γ.1 0 1); let c := realEmb τ (γ.1 1 0)
    let d := realEmb τ (γ.1 1 1); let D := realEmb τ (γ.det : F); let y := Real.exp (l τ)
    have hcτ : c ≠ 0 := (map_ne_zero (realEmb τ)).mpr hc; have hdτ : 0 < D := hdet_pos τ; have hyτ : 0 < y := Real.exp_pos _
    let w : ℂ := (z τ : ℂ); let Z : ℂ := w * ((c : ℂ) * conj w + d) - ((a : ℂ) * conj w + b)
    have hden_ne : (c : ℂ) * conj w + d ≠ 0 := by
      simpa [UpperHalfPlane.denom, g, toGLReal, c, d, w] using (map_ne_zero (starRingEnd ℂ)).mpr (UpperHalfPlane.denom_ne_zero g (z τ))
    have hsub_eq : w - conj ((g • z τ : UpperHalfPlane) : ℂ) = Z / ((c : ℂ) * conj w + d) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos (hdet_eq τ ▸ hdτ), map_div₀,
        show conj (UpperHalfPlane.num g (z τ)) = (a : ℂ) * conj w + b by simp [UpperHalfPlane.num, g, toGLReal, a, b, w],
        show conj (UpperHalfPlane.denom g (z τ)) = (c : ℂ) * conj w + d by simp [UpperHalfPlane.denom, g, toGLReal, c, d, w],
        eq_div_iff hden_ne, sub_mul, div_mul_cancel₀ _ hden_ne]
    have hZ_ne : Z ≠ 0 := fun h0 ↦ by have hne := sub_conj_ne_zero (z τ) (g • z τ); rw [show ((z τ : ℂ) - conj ((g • z τ : UpperHalfPlane) : ℂ)) = _ from hsub_eq, h0, zero_div] at hne; exact hne rfl
    have hfac_eq : ‖bergmanFactor1D k (z τ) (g • z τ)‖ * ‖UpperHalfPlane.denom g (z τ)‖ ^ (-(k : ℤ)) * (z τ).im ^ k = (2 * y / ‖Z‖) ^ k := by
      have hden_norm : ‖UpperHalfPlane.denom g (z τ)‖ = ‖(c : ℂ) * conj w + d‖ := by rw [← Complex.norm_conj]; simp [UpperHalfPlane.denom, g, toGLReal, c, d, w]
      rw [bergmanFactor1D, norm_zpow, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, hsub_eq, norm_div, hden_norm, show (z τ).im = y from rfl, div_pow, div_pow, div_pow, mul_pow]
      field_simp [norm_ne_zero_iff.mpr hZ_ne, norm_ne_zero_iff.mpr hden_ne]
    let x' := x τ + (d - a) / (2 * c); let t := a + d
    have hZ_sq : ‖Z‖ ^ 2 = (c * (x' ^ 2 + y ^ 2) - (t ^ 2 - 4 * D) / (4 * c)) ^ 2 + (t * y) ^ 2 := by
      have hdet_abcd : a * d - b * c = D := by simp [a, b, c, d, D, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
      have hb : b = (a * d - D) / c := by field_simp [hcτ]; linarith
      have hre : Z.re = c * (x' ^ 2 + y ^ 2) - (t ^ 2 - 4 * D) / (4 * c) := by
        have h1 : Z.re = c * (w.re ^ 2 + w.im ^ 2) + (d - a) * w.re - b := by
          simp only [Z, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_im, Complex.add_im]; ring
        rw [h1, show w.re = x τ from rfl, show w.im = y from rfl, hb]; dsimp only [x', t]; field_simp [hcτ]; ring
      have him : Z.im = t * y := by
        simp only [Z, Complex.sub_im, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.add_re]
        rw [show w.im = y from rfl]; ring
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hre, him]
    let A := c ^ 2 * y ^ 2 + t ^ 2 + c ^ 2 * x' ^ 2 + D; have hA_pos : 0 < A := by positivity
    have hshim := hZ_sq ▸ shimizu_denom_sq_lower hcτ hdτ hyτ (x' := x') (t := t)
    have hsq_le : (2 * y / ‖Z‖) ^ 2 ≤ 16 / A := by rw [div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hZ_ne)) hA_pos]; linarith
    have hk_eq : (2 * y / ‖Z‖) ^ k = ((2 * y / ‖Z‖) ^ 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    have h16_eq : (16 : ℝ) ^ ((k : ℝ) / 2) = 4 ^ k := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 2, ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
    rw [hfac_eq, hk_eq]
    calc ((2 * y / ‖Z‖) ^ 2) ^ ((k : ℝ) / 2) ≤ (16 / A) ^ ((k : ℝ) / 2) := Real.rpow_le_rpow (sq_nonneg _) hsq_le (by positivity)
      _ = 16 ^ ((k : ℝ) / 2) * A ^ (-(k : ℝ) / 2) := by rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (inv_nonneg.mpr hA_pos.le), Real.inv_rpow hA_pos.le, ← Real.rpow_neg hA_pos.le, neg_div]
      _ = _ := by rw [h16_eq]; simp only [A, a, c, d, D, y, x', t, map_add, map_sub]
  rw [← ofReal_norm, hnorm_diag]; apply ENNReal.ofReal_le_ofReal
  have hprod_nn : ∀ τ ∈ Finset.univ, 0 ≤ (realEmb τ (γ.det : F)) ^ ((k : ℝ) / 2) *
      (‖bergmanFactor1D k (z τ) (toGLReal τ γ • z τ)‖ * ‖UpperHalfPlane.denom (toGLReal τ γ) (z τ)‖ ^ (-(k : ℤ)) * (z τ).im ^ k) := fun τ _ ↦
    mul_nonneg (Real.rpow_nonneg (hdet_pos τ).le _) (mul_nonneg (mul_nonneg (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _)) (pow_nonneg (UpperHalfPlane.im_pos _).le _))
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ hprod_nn fun τ _ ↦
    mul_le_mul_of_nonneg_left (hplace τ) (Real.rpow_nonneg (hdet_pos τ).le _)) (pow_nonneg hconst_nn _)).trans_eq ?_
  have h4 : (∏ _τ : InfinitePlace F, (4 : ℝ) ^ k) = 4 ^ (k * Fintype.card (InfinitePlace F)) := by rw [Finset.prod_const, Finset.card_univ, ← pow_mul]
  simp_rw [← mul_assoc _ (4 ^ k : ℝ), mul_comm _ (4 ^ k : ℝ), mul_assoc (4 ^ k : ℝ), Finset.prod_mul_distrib, h4]; ring

omit [IsTotallyReal F] in
/-- For nonzero `D', c' : 𝓞 F` and `I = Ideal.span {c'}`, the number of pairs
`(a, d) ∈ (𝓞 F ⧸ I)²` solving `a * d = D'` is at most `N(I) * N(Ideal.span {D'})`. -/
theorem card_mul_eq_mod_ideal_le {D' c' : 𝓞 F} (hD' : D' ≠ 0) (hc' : c' ≠ 0) :
    Nat.card {p : (𝓞 F ⧸ Ideal.span ({c'} : Set (𝓞 F))) ×
        (𝓞 F ⧸ Ideal.span ({c'} : Set (𝓞 F))) //
      p.1 * p.2 = Ideal.Quotient.mk (Ideal.span ({c'} : Set (𝓞 F))) D'} ≤
      Ideal.absNorm (Ideal.span ({c'} : Set (𝓞 F))) *
        Ideal.absNorm (Ideal.span ({D'} : Set (𝓞 F))) := by
  let I : Ideal (𝓞 F) := Ideal.span ({c'} : Set (𝓞 F)); let J : Ideal (𝓞 F) := Ideal.span ({D'} : Set (𝓞 F))
  have hI_ne : I ≠ ⊥ := fun h ↦ hc' (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton c')))
  have hJ_ne : J ≠ ⊥ := fun h ↦ hD' (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton D')))
  have : Finite (𝓞 F ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI_ne
  have : Finite (𝓞 F ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient hJ_ne
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let P_set := {p : (𝓞 F ⧸ I) × (𝓞 F ⧸ I) // p.1 * p.2 = Ideal.Quotient.mk I D'}
  let S (a : 𝓞 F ⧸ I) := {d : 𝓞 F ⧸ I // a * d = Ideal.Quotient.mk I D'}
  have hP_eq : P_set ≃ Σ a : 𝓞 F ⧸ I, S a := ⟨fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, fun q ↦ ⟨(q.1, q.2.1), q.2.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hS_le (a : 𝓞 F ⧸ I) : Nat.card (S a) ≤ Nat.card (𝓞 F ⧸ J) := by
    by_cases hne : Nonempty (S a)
    · obtain ⟨d₀⟩ := hne
      have hdiv (d : S a) : ∃ y : 𝓞 F, D' * Quotient.out (d.1 - d₀.1) = c' * y := by
        have h0 : Ideal.Quotient.mk I (D' * Quotient.out (d.1 - d₀.1)) = 0 := by
          rw [map_mul, Ideal.Quotient.mk_out]
          calc Ideal.Quotient.mk I D' * (d.1 - d₀.1) = (a * d₀.1) * (d.1 - d₀.1) := by rw [d₀.2]
            _ = d₀.1 * (a * d.1 - a * d₀.1) := by ring
            _ = 0 := by rw [d.2, d₀.2, sub_self, mul_zero]
        exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      choose y hy using hdiv
      refine Nat.card_le_card_of_injective (fun d ↦ Ideal.Quotient.mk J (y d)) fun d₁ d₂ heq ↦ ?_
      obtain ⟨k, hk⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp heq)
      have hdiff : D' * (Quotient.out (d₁.1 - d₀.1) - Quotient.out (d₂.1 - d₀.1)) = D' * (c' * k) := by
        calc D' * (Quotient.out (d₁.1 - d₀.1) - Quotient.out (d₂.1 - d₀.1)) = c' * y d₁ - c' * y d₂ := by rw [mul_sub, hy d₁, hy d₂]
          _ = D' * (c' * k) := by rw [← mul_sub, hk]; ring
      have hq : d₁.1 - d₀.1 = d₂.1 - d₀.1 := by
        have hr := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr ⟨k, mul_left_cancel₀ hD' hdiff⟩ : _ ∈ I)
        rwa [Ideal.Quotient.mk_out, Ideal.Quotient.mk_out] at hr
      exact Subtype.ext (sub_left_inj.mp hq)
    · rw [not_nonempty_iff] at hne; simp
  calc Nat.card P_set = ∑ a : 𝓞 F ⧸ I, Nat.card (S a) := by rw [Nat.card_congr hP_eq, Nat.card_sigma]
    _ ≤ ∑ _a : 𝓞 F ⧸ I, Nat.card (𝓞 F ⧸ J) := Finset.sum_le_sum fun a _ ↦ hS_le a
    _ = Ideal.absNorm I * Ideal.absNorm J := by simp [Nat.card_eq_fintype_card, Ideal.absNorm_apply, Submodule.cardQuot_apply]

/-- For any `σ ∈ GL₂⁺(F)`, there exist positive integers `N₁, N₂` such that every upper-triangular
matrix `!![u^(2*N₂), N₁*λ; 0, 1]` (`u ∈ (𝓞 F)ˣ`, `λ ∈ 𝓞 F`) conjugates by `σ⁻¹` into
`Gamma P 𝔫 c` and fixes `cuspOfBottomRow σ`. -/
theorem exists_cusp_stab_subgroup (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F) :
    ∃ N₁ N₂ : ℕ, 0 < N₁ ∧ 0 < N₂ ∧
      ∀ (u : (𝓞 F)ˣ) (x : 𝓞 F),
        let M : Matrix (Fin 2) (Fin 2) F := !![(((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F), (N₁ : F) * (x : F); 0, 1]
        ∃ (g : GL (Fin 2) F), (g : Matrix (Fin 2) (Fin 2) F) = M ∧
          σ⁻¹ * g * σ ∈ Gamma P 𝔫 c ∧ (σ⁻¹ * g * σ) • cuspOfBottomRow σ = cuspOfBottomRow σ := by
  let _ := hσ; have h𝔫0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
  obtain ⟨M, hM0, hconj⟩ := exists_map_conj_principalLevel_le F (diagEmb σ * componentRep P c) h𝔫0
  let N₁ : ℕ := Ideal.absNorm M
  have : Finite (𝓞 F ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient hM0
  have : Finite (𝓞 F ⧸ M)ˣ := Finite.of_injective _ Units.val_injective
  let _ : Fintype (𝓞 F ⧸ M)ˣ := Fintype.ofFinite _; let N₂ : ℕ := Fintype.card (𝓞 F ⧸ M)ˣ
  refine ⟨N₁, N₂, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hM0), Fintype.card_pos, fun u x ↦ ?_⟩
  let u2N := u ^ (2 * N₂)
  let g₀ : GL (Fin 2) (𝓞 F) := ⟨!![(u2N : 𝓞 F), (N₁ : 𝓞 F) * x; 0, 1],
    !![((u2N⁻¹ : (𝓞 F)ˣ) : 𝓞 F), -((u2N⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((N₁ : 𝓞 F) * x); 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [u2N], by ext i j; fin_cases i <;> fin_cases j <;> simp [u2N]⟩
  let g : GL (Fin 2) F := Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) F) g₀
  have hg_coe : (g : Matrix (Fin 2) (Fin 2) F) = !![(((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F), (N₁ : F) * (x : F); 0, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, g₀, u2N]
  have hcong : ((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M := by
    have h1 : (Units.map (Ideal.Quotient.mk M).toMonoidHom u) ^ N₂ = 1 := pow_card_eq_one
    have h2 : Ideal.Quotient.mk M ((u ^ N₂ : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
      simpa [← map_pow] using congrArg (fun z : (𝓞 F ⧸ M)ˣ ↦ (z : 𝓞 F ⧸ M)) h1
    exact Ideal.Quotient.eq.mp (by rw [show 2 * N₂ = N₂ * 2 by ring, pow_mul, Units.val_pow_eq_pow_val, map_pow, h2, one_pow, map_one])
  have hg₀_mem : diagEmb g ∈ principalLevel F (Fin 2) M := by
    rw [show diagEmb g = Matrix.GeneralLinearGroup.map (algebraMap (𝓞 F) 𝔸ᶠ[𝓞 F, F]) g₀ from
      Units.ext (Matrix.ext fun i j ↦ by simp [diagEmb, g, IsScalarTower.algebraMap_apply (𝓞 F) F 𝔸ᶠ[𝓞 F, F]])]
    refine map_algebraMap_mem_principalLevel fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · simpa [g₀, u2N] using hcong
    · simpa [g₀] using M.mul_mem_right x (Ideal.absNorm_mem M)
    · simp [g₀]
    · simp [g₀]
  have hconj_mem : diagEmb (σ⁻¹ * g * σ) ∈ (K1 𝔫).map (MulAut.conj (componentRep P c)).toMonoidHom := by
    have hk : (componentRep P c)⁻¹ * diagEmb (σ⁻¹ * g * σ) * componentRep P c ∈ K1 𝔫 := by
      simpa [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply, map_mul,
        map_inv, mul_assoc] using principalLevel_le_level1 F 𝔫.1 (hconj ⟨diagEmb g, hg₀_mem, rfl⟩)
    refine ⟨_, hk, ?_⟩; rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; group
  have hdet_pos : σ⁻¹ * g * σ ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, map_mul, map_mul, map_inv, inv_mul_cancel_comm, Matrix.GeneralLinearGroup.val_det_apply,
      hg_coe, Matrix.det_fin_two_of, mul_zero, sub_zero, mul_one, show 2 * N₂ = N₂ * 2 by ring, pow_mul,
      Units.val_pow_eq_pow_val, RingOfIntegers.coe_eq_algebraMap, map_pow]
    exact NumberField.isTotallyPositive_sq (by simp [Units.ne_zero])
  exact ⟨g, hg_coe, ⟨hdet_pos, hconj_mem⟩, by rw [cuspOfBottomRow_fixed_iff, show σ * (σ⁻¹ * g * σ) * σ⁻¹ = g by group, hg_coe]; rfl⟩

private lemma exists_unit_pow_balance (M : ℕ) (hM : 0 < M) :
    ∃ c_bal : ℝ, 0 < c_bal ∧ ∀ x : F, x ≠ 0 → ∃ u : (𝓞 F)ˣ, ∀ τ : InfinitePlace F,
      |realEmb τ ((((u ^ (2 * M) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹ * x)| ≤
        c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  obtain ⟨c, hc_pos, hbal⟩ := exists_totallyPositiveUnit_balance F; refine ⟨(c ^ (2 * M))⁻¹, by positivity, fun x hx ↦ ?_⟩
  let g := Fintype.card (InfinitePlace F); let y : InfinitePlace F → ℝ := fun τ ↦ |realEmb τ x|
  have hy_pos (τ : InfinitePlace F) : 0 < y τ := abs_pos.mpr ((map_ne_zero (realEmb τ)).mpr hx)
  let y₁ : InfinitePlace F → ℝ := fun τ ↦ (y τ) ^ (-(1 : ℝ) / (2 * M))
  obtain ⟨u, hu, hu_bal⟩ := hbal y₁ fun τ ↦ Real.rpow_pos_of_pos (hy_pos τ) _; refine ⟨u, fun τ ↦ ?_⟩
  have hu_pos : 0 < realEmb τ ((u : 𝓞 F) : F) :=
    (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hu)) τ (IsTotallyReal.isReal τ)
  have hprod_y : ∏ v : InfinitePlace F, y v = |(Algebra.norm ℚ x : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  have hprod_y₁ : ∏ v : InfinitePlace F, y₁ v = (∏ v : InfinitePlace F, y v) ^ (-(1 : ℝ) / (2 * M)) :=
    Finset.univ.induction_on (by simp) fun a s ha ih ↦ by
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, ← Real.mul_rpow (hy_pos a).le (Finset.prod_nonneg fun v _ ↦ (hy_pos v).le)]
  have hpow := pow_le_pow_left₀ (by positivity) (hu_bal τ) (2 * M)
  have hy₁_pow : y₁ τ ^ (2 * M) = (y τ)⁻¹ := by
    dsimp [y₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hy_pos τ).le,
      show -(1 : ℝ) / (2 * M) * ((2 * M : ℕ) : ℝ) = -1 by push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne'], Real.rpow_neg_one]
  let Q := |(Algebra.norm ℚ x : ℝ)| ^ (1 / (g : ℝ))
  have hQ_pos : 0 < Q := Real.rpow_pos_of_pos (hprod_y ▸ Finset.prod_pos fun v _ ↦ hy_pos v) _
  have hprod_pow : ((∏ v, y₁ v) ^ (1 / (g : ℝ))) ^ (2 * M) = Q⁻¹ := by
    rw [hprod_y₁, hprod_y, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _)]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.mpr hM.ne']
  rw [mul_pow, mul_pow, hy₁_pow, hprod_pow] at hpow
  have hle : c ^ (2 * M) * y τ ≤ (realEmb τ ((u : 𝓞 F) : F)) ^ (2 * M) * Q :=
    calc c ^ (2 * M) * y τ = c ^ (2 * M) * Q⁻¹ * (y τ * Q) := by field_simp [hQ_pos.ne']
      _ ≤ (realEmb τ ((u : 𝓞 F) : F)) ^ (2 * M) * (y τ)⁻¹ * (y τ * Q) := mul_le_mul_of_nonneg_right hpow (mul_pos (hy_pos τ) hQ_pos).le
      _ = (realEmb τ ((u : 𝓞 F) : F)) ^ (2 * M) * Q := by field_simp [(hy_pos τ).ne']
  rw [map_mul, map_inv₀, abs_mul, abs_inv, show realEmb τ (((u ^ (2 * M) : (𝓞 F)ˣ) : 𝓞 F) : F) = (realEmb τ ((u : 𝓞 F) : F)) ^ (2 * M) by simp,
    abs_of_pos (pow_pos hu_pos _), inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ (pow_pos hu_pos _) (pow_pos hc_pos _)]; linarith

omit [IsTotallyReal F] in
private lemma exists_nat_mul_mat_isIntegral (M : Matrix (Fin 2) (Fin 2) F) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ i j : Fin 2, IsIntegral ℤ ((D : F) * M i j) := by
  have h1 (i j : Fin 2) : ∃ D : ℕ, D ≠ 0 ∧ IsIntegral ℤ ((D : F) * M i j) := by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 F) (M i j)
    let I : Ideal (𝓞 F) := Ideal.span {(b : 𝓞 F)}
    have hI0 : I ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero hb (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
    refine ⟨Ideal.absNorm I, Ideal.absNorm_eq_zero_iff.not.mpr hI0, ?_⟩
    have hbF : ((b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hb
    rw [show (Ideal.absNorm I : F) * M i j = ((q * a : 𝓞 F) : F) by
      rw [← hab, show (Ideal.absNorm I : F) = ((Ideal.absNorm I : 𝓞 F) : F) by norm_cast, hq]; push_cast [RingOfIntegers.coe_eq_algebraMap]; field_simp [hbF]]; exact (q * a).2
  choose d hd_ne hd_int using h1
  refine ⟨∏ i : Fin 2, ∏ j : Fin 2, d i j, Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ hd_ne i j, fun i j ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i ↦ ∏ j, d i j) (Finset.mem_univ i); obtain ⟨q', hq'⟩ := Finset.dvd_prod_of_mem (d i) (Finset.mem_univ j)
  rw [show (∏ i, ∏ j, d i j) = q * q' * d i j by rw [hq, hq']; ring, Nat.cast_mul, mul_assoc]; exact IsIntegral.mul (isIntegral_natCast (q * q')) (hd_int i j)

omit [IsTotallyReal F] in
private lemma exists_nat_mul_fracIdeal_isIntegral (I : FractionalIdeal (𝓞 F)⁰ F) :
    ∃ D : ℕ, D ≠ 0 ∧ ∀ x ∈ I, IsIntegral ℤ ((D : F) * x) := by
  let J : Ideal (𝓞 F) := Ideal.span {(I.den : 𝓞 F)}
  have hJ0 : J ≠ ⊥ := fun h ↦ nonZeroDivisors.ne_zero I.den.2 (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)))
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem J)
  refine ⟨Ideal.absNorm J, Ideal.absNorm_eq_zero_iff.not.mpr hJ0, fun x hx ↦ ?_⟩
  obtain ⟨r, -, hr⟩ := show I.den • x ∈ Submodule.map (Algebra.linearMap (𝓞 F) F) I.num by rw [← FractionalIdeal.den_mul_self_eq_num I]; exact ⟨x, hx, rfl⟩
  have hr' : ((I.den : 𝓞 F) : F) * x = (r : F) := by simpa [Algebra.smul_def, Submonoid.smul_def] using hr.symm
  rw [show (Ideal.absNorm J : F) * x = ((q * r : 𝓞 F) : F) by
    rw [show (Ideal.absNorm J : F) = ((Ideal.absNorm J : 𝓞 F) : F) by norm_cast, hq]; push_cast [RingOfIntegers.coe_eq_algebraMap]; rw [mul_comm ((I.den : 𝓞 F) : F), mul_assoc, hr', mul_comm]]
  exact (q * r).2

omit [NumberField F] [IsTotallyReal F] in
private lemma isIntegral_mat_mul {A B : Matrix (Fin 2) (Fin 2) F} (hA : ∀ i j, IsIntegral ℤ (A i j)) (hB : ∀ i j, IsIntegral ℤ (B i j)) :
    ∀ i j, IsIntegral ℤ ((A * B) i j) := fun i j ↦ show IsIntegral ℤ (∑ k : Fin 2, A i k * B k j) from IsIntegral.sum _ fun k _ ↦ IsIntegral.mul (hA i k) (hB k j)

/-- Compact support of `φ` yields a finite set `F_D` of totally positive determinants and common
denominator `N₀ > 0` for `σ * γ * σ⁻¹`, and any `N₂ > 0` yields a uniform balancing constant
`c_bal > 0` for `u^(2*N₂)` scaling on `Fˣ`. -/
theorem exists_finite_det_denom (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {φ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → ℂ} (hφ : IsGL2TestFn (K1 𝔫) φ)
    (c : NarrowClassGroup F) {σ : GL (Fin 2) F} (hσ : σ ∈ GL2Plus F) {N₂ : ℕ} (hN₂ : 0 < N₂) :
    ∃ (F_D : Finset {D : F // NumberField.IsTotallyPositive D}) (N₀ : ℕ) (c_bal : ℝ),
      N₀ ≠ 0 ∧ 0 < c_bal ∧
      (∀ y : GL2PlusQuot 𝔫,
        φ ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) ≠ 0 →
        ∃ γ : GL2Plus F, QuotientGroup.mk γ = y ∧
          ⟨(γ.1.det : F), mem_GL2Plus_iff.mp γ.2⟩ ∈ F_D ∧
          ∀ i j : Fin 2, IsIntegral ℤ ((N₀ : F) * (σ * γ.1 * σ⁻¹).1 i j)) ∧
      (∀ x : F, x ≠ 0 → ∃ u : (𝓞 F)ˣ, ∀ τ : InfinitePlace F,
        |realEmb τ ((((u ^ (2 * N₂) : (𝓞 F)ˣ) : 𝓞 F) : F)⁻¹ * x)| ≤
          c_bal * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))) := by
  let _ := hσ; obtain ⟨N, hN_pos, hN_mem⟩ := scalar_pow_mem_gl2CenterUnitsIn (F := F) 𝔫
  obtain ⟨c₁, _, hbal₁⟩ := exists_unit_pow_balance (F := F) N hN_pos; obtain ⟨c_bal, hc_bal_pos, hbal₂⟩ := exists_unit_pow_balance (F := F) N₂ hN₂
  have hS_U_fin : Set.Finite {x : F | IsIntegral ℤ x ∧ ∀ τ : InfinitePlace F, |realEmb τ x| ≤ c₁} := by
    refine (NumberField.Embeddings.finite_of_norm_le F ℂ c₁).subset fun x hx ↦ ⟨hx.1, fun ψ ↦ ?_⟩
    let τ := InfinitePlace.mk ψ; rw [← InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal ψ)]
    change ‖τ.embedding x‖ ≤ c₁; rw [← show (realEmb τ x : ℂ) = τ.embedding x from
      InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) x, Complex.norm_real, Real.norm_eq_abs]; exact hx.2 τ
  let S_U := hS_U_fin.toFinset
  let f : GL2PlusQuot 𝔫 → GL (Fin 2) 𝔸ᶠ[𝓞 F, F] ⧸ K1 𝔫 := fun y ↦ QuotientGroup.mk ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c)
  let S_K := hφ.2.2.toFinset.filter fun r ↦ ∃ y : GL2PlusQuot 𝔫, f y = r
  choose y_r hy_r using fun r : S_K ↦ (Finset.mem_filter.mp r.2).2
  let F_D : Finset {D : F // NumberField.IsTotallyPositive D} :=
    ((S_K.attach ×ˢ S_U).image fun p ↦ ((y_r p.1).out.1.det : F) * p.2).subtype (fun D ↦ NumberField.IsTotallyPositive D)
  obtain ⟨D_σ, hD_σ_ne, hD_σ_int⟩ := exists_nat_mul_mat_isIntegral (F := F) σ.1
  obtain ⟨D_σinv, hD_σinv_ne, hD_σinv_int⟩ := exists_nat_mul_mat_isIntegral (F := F) σ⁻¹.1
  choose d_rep hd_rep_ne hd_rep_int using fun r : S_K ↦ exists_nat_mul_mat_isIntegral (F := F) (σ * (y_r r).out.1 * σ⁻¹).1
  obtain ⟨d_per, hd_per_ne, hd_per_int⟩ := exists_nat_mul_fracIdeal_isIntegral (F := F) (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨d_bot, hd_bot_ne, hd_bot_int⟩ := exists_nat_mul_fracIdeal_isIntegral (F := F)
    (((periodIdeal P c)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F))
  let D_rep := ∏ r : S_K, d_rep r; let N₀ := D_rep * D_σ * D_σinv * d_per * d_bot
  have hN₀_ne : N₀ ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ hd_rep_ne r) hD_σ_ne) hD_σinv_ne) hd_per_ne) hd_bot_ne
  refine ⟨F_D, N₀, c_bal, hN₀_ne, hc_bal_pos, fun y hy ↦ ?_, hbal₂⟩
  have hr_mem : f y ∈ S_K := Finset.mem_filter.mpr ⟨hφ.2.2.mem_toFinset.mpr <| by
    obtain ⟨k₀, hk₀⟩ := QuotientGroup.mk_out_eq_mul (K1 𝔫) ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c)
    change (f y).out = _ at hk₀; simpa [hk₀, hφ.2.1 k₀ k₀.2] using hy, y, rfl⟩
  let r : S_K := ⟨f y, hr_mem⟩; let γ₀ : GL2Plus F := (y_r r).out; let δ : GL (Fin 2) F := γ₀.1⁻¹ * y.out.1
  have hδ_mem : δ ∈ Gamma P 𝔫 c := by
    refine ⟨(GL2Plus F).mul_mem ((GL2Plus F).inv_mem γ₀.2) y.out.2, ?_⟩
    have hconj_eq : (componentRep P c)⁻¹ * diagEmb δ * componentRep P c =
        ((componentRep P c)⁻¹ * diagEmb γ₀.1 * componentRep P c)⁻¹ * ((componentRep P c)⁻¹ * diagEmb y.out.1 * componentRep P c) := by
      have h1 : diagEmb δ = (diagEmb γ₀.1)⁻¹ * diagEmb y.out.1 := by simp only [δ, map_mul, map_inv]
      rw [h1, mul_inv_rev, mul_inv_rev, inv_inv]; simp only [mul_assoc, mul_inv_cancel_left]
    refine ⟨_, hconj_eq ▸ QuotientGroup.eq.mp (hy_r r), ?_⟩
    rw [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulAut.conj_apply]; simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  obtain ⟨_, hδ00, hδ01, hδ10, hδ11, _, ε, hε⟩ := (mem_Gamma_iff P 𝔫 c).mp hδ_mem
  obtain ⟨u, hu⟩ := hbal₁ ((ε : 𝓞 F) : F) (by simp [Units.ne_zero])
  let u' : (𝓞 F)ˣ := u⁻¹; let α_a : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom (u' ^ N)
  let a : GL (Fin 2) F := Matrix.GeneralLinearGroup.scalar (Fin 2) α_a
  have ha_pos : a ∈ GL2Plus F := by rw [mem_GL2Plus_iff, Matrix.GeneralLinearGroup.det_scalar]; exact NumberField.isTotallyPositive_sq α_a.ne_zero
  let γ : GL2Plus F := y.out * ⟨a, ha_pos⟩; refine ⟨γ, ?_, ?_, fun i j ↦ ?_⟩
  · rw [← QuotientGroup.out_eq' y]; apply QuotientGroup.eq.mpr; rw [Subgroup.mem_subgroupOf]; show γ.1⁻¹ * y.out.1 ∈ gl2CenterUnitsIn 𝔫
    rw [show γ.1⁻¹ * y.out.1 = a⁻¹ by simp [γ, mul_assoc]]; exact (gl2CenterUnitsIn 𝔫).inv_mem (hN_mem u')
  · let ε' : F := (((u' ^ (2 * N) : (𝓞 F)ˣ) : 𝓞 F) : F) * ((ε : 𝓞 F) : F)
    have hε'_norm : |(Algebra.norm ℚ ((ε : 𝓞 F) : F) : ℝ)| = 1 := by
      have h2 : |Algebra.norm ℤ (ε : 𝓞 F)| = 1 := by rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
      rw [← Algebra.coe_norm_int (ε : 𝓞 F), Rat.cast_intCast, ← Int.cast_abs, h2, Int.cast_one]
    have hε'_mem : ε' ∈ S_U := by rw [Set.Finite.mem_toFinset]; exact ⟨(u' ^ (2 * N) * ε : 𝓞 F).2, fun τ ↦ by simpa [ε', u', inv_pow, hε'_norm] using hu τ⟩
    have hdet_eq : (γ.1.det : F) = (γ₀.1.det : F) * ε' := by
      have hy_eq : y.out.1 = γ₀.1 * δ := by simp [δ]
      have hδ_det : (δ.det : F) = ((ε : 𝓞 F) : F) := by simpa [δ] using congrArg Units.val hε.symm
      have ha_det : (a.det : F) = (((u' ^ (2 * N) : (𝓞 F)ˣ) : 𝓞 F) : F) := by simp [a, α_a, Matrix.GeneralLinearGroup.det_scalar, pow_mul, sq]
      simp only [γ, Subgroup.coe_mul, Units.val_mul, map_mul, hy_eq, hδ_det, ha_det, ε']; ring
    exact Finset.mem_subtype.mpr (Finset.mem_image.mpr ⟨(⟨r, r.2⟩, ε'), Finset.mem_product.mpr ⟨Finset.mem_univ _, hε'_mem⟩, hdet_eq.symm⟩)
  · have h_rep : ∀ i' j', IsIntegral ℤ ((D_rep : F) * (σ * γ₀.1 * σ⁻¹).1 i' j') := fun i' j' ↦ by
      obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d_rep (Finset.mem_univ r)
      rw [show D_rep = q * d_rep r by dsimp only [D_rep]; rw [hq]; ring, Nat.cast_mul, mul_assoc]; exact IsIntegral.mul (isIntegral_natCast q) (hd_rep_int r i' j')
    have h_δ : ∀ i' j', IsIntegral ℤ (((d_per * d_bot : ℕ) : F) * δ.1 i' j') := fun i' j' ↦ by
      rw [Nat.cast_mul]; fin_cases i' <;> fin_cases j'
      · exact IsIntegral.mul ((isIntegral_natCast d_per).mul (isIntegral_natCast d_bot)) (((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hδ00).elim fun z hz ↦ hz ▸ z.2)
      · rw [mul_comm (d_per : F), mul_assoc]; exact IsIntegral.mul (isIntegral_natCast d_bot) (hd_per_int _ hδ01)
      · rw [mul_assoc]; exact IsIntegral.mul (isIntegral_natCast d_per) (hd_bot_int _ hδ10)
      · exact IsIntegral.mul ((isIntegral_natCast d_per).mul (isIntegral_natCast d_bot)) (((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hδ11).elim fun z hz ↦ hz ▸ z.2)
    have hu'N : IsIntegral ℤ (α_a : F) := ((u' ^ N : (𝓞 F)ˣ) : 𝓞 F).2
    have ha_int : ∀ i' j', IsIntegral ℤ (a.1 i' j') := fun i' j' ↦ by
      fin_cases i' <;> fin_cases j' <;> simp only [a, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      exacts [hu'N, isIntegral_zero, isIntegral_zero, hu'N]
    have hmat_eq : (N₀ : F) • (σ * γ.1 * σ⁻¹).1 = ((D_rep : F) • (σ * γ₀.1 * σ⁻¹).1) * ((D_σ : F) • σ.1) *
        (((d_per * d_bot : ℕ) : F) • δ.1) * ((D_σinv : F) • σ⁻¹.1) * a.1 := by
      have hsc : a * σ⁻¹ = σ⁻¹ * a := Units.ext (Matrix.ext fun i' j' ↦ by
        fin_cases i' <;> fin_cases j' <;> simp [a, Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_apply, Fin.sum_univ_two, mul_comm])
      have hmul : σ * γ.1 * σ⁻¹ = (σ * γ₀.1 * σ⁻¹) * σ * δ * σ⁻¹ * a := by
        calc σ * γ.1 * σ⁻¹ = σ * γ₀.1 * δ * (a * σ⁻¹) := by simp [γ, δ]; group
          _ = (σ * γ₀.1 * σ⁻¹) * σ * δ * σ⁻¹ * a := by rw [hsc]; group
      rw [hmul]; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, N₀]; congr 1; push_cast; ring
    have h_all := isIntegral_mat_mul (isIntegral_mat_mul (isIntegral_mat_mul (isIntegral_mat_mul h_rep hD_σ_int) h_δ) hD_σinv_int) ha_int
    rw [show (N₀ : F) * (σ * γ.1 * σ⁻¹).1 i j = ((N₀ : F) • (σ * γ.1 * σ⁻¹).1) i j from rfl, hmat_eq]; exact h_all i j

end Lib.HilbertGalois
