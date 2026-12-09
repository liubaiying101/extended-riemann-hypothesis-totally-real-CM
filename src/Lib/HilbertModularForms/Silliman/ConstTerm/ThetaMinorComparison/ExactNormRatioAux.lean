module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspLatticeSplit
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchLattice
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ExactTightenedMinorAux
import Lib.HilbertModularForms.Hecke.CuspFiniteness
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Auxiliary Automorphy & `cuspU1` Lemmas for Weight-1 Normalization (`ExactNormRatioAux`)

1. `eq_scalarGLF_mul_of_smul_eq`: `GL₂⁺(F)` matrices with the same action on `ℍ^F` differ by a scalar.
2. `normSignUnit`, `automorphyFactor_one_scalarGLF`, `automorphyFactor_one_borelPlus_inv`.
3. `cuspU1_mul_borel`: right multiplication by upper-triangular `b` scales `cuspU1` by `(b 0 0)`.
4. `isUnit_natCast_oUnr_of_not_dvd`: `¬ p ∣ n → IsUnit (n : U.S.OUnr)`.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal IsLocalRing NumberField NumberField.InfinitePlace
  TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section NormRatioAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two `GL₂⁺(F)` matrices inducing the same Möbius action on `ℍ^F` differ by `scalarGLF r`. -/
lemma eq_scalarGLF_mul_of_smul_eq {γ₁ γ₂ : GL (Fin 2) F}
    (h₁ : γ₁ ∈ GL2Plus F) (h₂ : γ₂ ∈ GL2Plus F)
    (hsm : ∀ τ : HilbertHalfSpace F, γ₁ • τ = γ₂ • τ) :
    ∃ r : Fˣ, γ₁ = scalarGLF r * γ₂ := by
  let h : GL (Fin 2) F := γ₁ * γ₂⁻¹
  have hh : h ∈ GL2Plus F := mul_mem h₁ (inv_mem h₂)
  have hfix (τ : HilbertHalfSpace F) : h • τ = τ := by
    dsimp only [h]; rw [gl2_mul_smul, hsm (γ₂⁻¹ • τ), ← gl2_mul_smul, mul_inv_cancel, one_smul]
  let w : InfinitePlace F := (Fintype.card_pos_iff.mp Fintype.card_pos).some
  have hdet_pos : 0 < (toGLReal w h).det.val := toGLReal_det_pos hh w
  set a := (h : Matrix (Fin 2) (Fin 2) F) 0 0
  set b := (h : Matrix (Fin 2) (Fin 2) F) 0 1
  set c := (h : Matrix (Fin 2) (Fin 2) F) 1 0
  set d := (h : Matrix (Fin 2) (Fin 2) F) 1 1
  have heq_at (z : UpperHalfPlane) :
      (realEmb w a : ℂ) * (z : ℂ) + (realEmb w b : ℂ) =
        (z : ℂ) * ((realEmb w c : ℂ) * (z : ℂ) + (realEmb w d : ℂ)) := by
    have hz := congrArg UpperHalfPlane.coe (congrFun (hfix (fun _ ↦ z)) w)
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet_pos] at hz
    have hden_ne : (realEmb w c : ℂ) * (z : ℂ) + (realEmb w d : ℂ) ≠ 0 := by
      simpa [toGLReal, UpperHalfPlane.denom, c, d] using
        UpperHalfPlane.denom_ne_zero (toGLReal w h) z
    change ((realEmb w a : ℂ) * (z : ℂ) + (realEmb w b : ℂ)) /
      ((realEmb w c : ℂ) * (z : ℂ) + (realEmb w d : ℂ)) = (z : ℂ) at hz
    exact (div_eq_iff hden_ne).mp hz
  let z₁ : UpperHalfPlane := ⟨I, by simp⟩
  let z₂ : UpperHalfPlane := ⟨2 * I, by simp⟩
  have h1_re := congrArg Complex.re (heq_at z₁)
  have h1_im := congrArg Complex.im (heq_at z₁)
  have h2_re := congrArg Complex.re (heq_at z₂)
  simp only [z₁, z₂, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, re_ofNat, im_ofNat,
    add_im, mul_im, mul_zero, mul_one, zero_mul, one_mul, sub_zero, zero_sub,
    add_zero, zero_add] at h1_re h1_im h2_re
  have hc : c = 0 := (realEmb w).injective (by rw [map_zero]; linarith)
  have hb : b = 0 := (realEmb w).injective (by rw [map_zero]; linarith)
  have had : a = d := (realEmb w).injective (by linarith)
  have ha_ne : a ≠ 0 := fun ha0 ↦ by
    have hdet := h.det.ne_zero
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at hdet
    change a * d - b * c ≠ 0 at hdet
    simp [ha0, hb] at hdet
  refine ⟨Units.mk0 a ha_ne, ?_⟩
  have hh_eq : h = scalarGLF (Units.mk0 a ha_ne) := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [scalarGLF_coe, a, b, c, d, hb, hc, had]
  rw [← hh_eq]; dsimp only [h]; group

/-- Sign of `Algebra.norm ℚ x` in `ℤˣ`. -/
def normSignUnit (x : F) : ℤˣ :=
  if 0 < Algebra.norm ℚ x then 1 else -1

omit [IsTotallyReal F] in
lemma normSignUnit_mul_norm {x : F} (hx : x ≠ 0) :
    ((normSignUnit x : ℤ) : ℝ) * (Algebra.norm ℚ x : ℝ) = |(Algebra.norm ℚ x : ℝ)| := by
  have hne : (Algebra.norm ℚ x : ℝ) ≠ 0 := by exact_mod_cast Algebra.norm_ne_zero_iff.mpr hx
  dsimp only [normSignUnit]
  by_cases hpos : 0 < Algebra.norm ℚ x
  · rw [ite_eq_left hpos, Units.val_one, Int.cast_one, one_mul, abs_of_pos (Rat.cast_pos.mpr hpos)]
  · have hneg : (Algebra.norm ℚ x : ℝ) < 0 := lt_of_le_of_ne (Rat.cast_nonpos.mpr (not_lt.mp hpos)) hne
    rw [ite_eq_right hpos, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul,
      abs_of_neg hneg]

lemma automorphyFactor_one_scalarGLF (r : Fˣ) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (scalarGLF r) τ = ((normSignUnit (r : F) : ℤ) : ℂ) := by
  set nr : ℝ := (Algebra.norm ℚ (r : F) : ℝ)
  have hnr : nr ≠ 0 := by dsimp only [nr]; exact_mod_cast Algebra.norm_ne_zero_iff.mpr r.ne_zero
  have hdet : detNormFactor 1 (scalarGLF r) = ((|nr| : ℝ) : ℂ) := by
    unfold detNormFactor
    rw [scalarGLF_det, map_pow, Rat.cast_pow, abs_pow, Int.cast_one,
      ← Real.rpow_natCast |nr| 2, ← Real.rpow_mul (abs_nonneg _),
      show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hden : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w (scalarGLF r)) (τ w)) ^ (-(1 : ℤ)) =
      (nr : ℂ)⁻¹ := by
    have hw (w : InfinitePlace F) :
        (UpperHalfPlane.denom (toGLReal w (scalarGLF r)) (τ w)) ^ (-(1 : ℤ)) =
          ((realEmb w (r : F) : ℂ))⁻¹ := by
      simp [toGLReal, UpperHalfPlane.denom, scalarGLF_coe]
    rw [Finset.prod_congr rfl fun w _ ↦ hw w, Finset.prod_inv_distrib, ← Complex.ofReal_prod,
      prod_realEmb_eq_norm]
  unfold automorphyFactor; rw [hdet, hden]
  have hs : ((normSignUnit (r : F) : ℤ) : ℝ) * nr = |nr| := normSignUnit_mul_norm r.ne_zero
  rw [← hs, Complex.ofReal_mul, Complex.ofReal_intCast,
    mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hnr)]

lemma automorphyFactor_one_borelPlus_inv {b : GL (Fin 2) F} (hb : b ∈ BorelPlus F)
    (τ : HilbertHalfSpace F) :
    (automorphyFactor 1 b τ)⁻¹ =
      ((normSignUnit ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℤ) : ℂ) *
        ((|(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) : ℝ)| ^ (-(1 / 2 : ℝ)) *
          |(Algebra.norm ℚ ((b : Matrix (Fin 2) (Fin 2) F) 1 1) : ℝ)| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) := by
  set α := (b : Matrix (Fin 2) (Fin 2) F) 0 0
  set δ := (b : Matrix (Fin 2) (Fin 2) F) 1 1
  have hα0 : α ≠ 0 := (borel_diag_entries_ne_zero hb).1
  have hδ0 : δ ≠ 0 := (borel_diag_entries_ne_zero hb).2
  set nα : ℝ := (Algebra.norm ℚ α : ℝ)
  set nδ : ℝ := (Algebra.norm ℚ δ : ℝ)
  have hnα : 0 < |nα| := abs_pos.mpr (by dsimp only [nα]; exact_mod_cast Algebra.norm_ne_zero_iff.mpr hα0)
  have hnδ : 0 < |nδ| := abs_pos.mpr (by dsimp only [nδ]; exact_mod_cast Algebra.norm_ne_zero_iff.mpr hδ0)
  have hdet_eq : (b.det : F) = α * δ := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hb.2, mul_zero, sub_zero]
  have hdet : detNormFactor 1 b = ((|nα| ^ (1 / 2 : ℝ) * |nδ| ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    unfold detNormFactor
    rw [hdet_eq, map_mul, Rat.cast_mul, abs_mul, Int.cast_one, Real.mul_rpow hnα.le hnδ.le]
  have hden : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w b) (τ w)) ^ (-(1 : ℤ)) =
      (nδ : ℂ)⁻¹ := by
    have hw (w : InfinitePlace F) :
        (UpperHalfPlane.denom (toGLReal w b) (τ w)) ^ (-(1 : ℤ)) = ((realEmb w δ : ℂ))⁻¹ := by
      simp [toGLReal, UpperHalfPlane.denom, hb.2, δ]
    rw [Finset.prod_congr rfl fun w _ ↦ hw w, Finset.prod_inv_distrib, ← Complex.ofReal_prod,
      prod_realEmb_eq_norm]
  have hs : nδ = ((normSignUnit δ : ℤ) : ℝ) * |nδ| := by
    have h1 : ((normSignUnit δ : ℤ) : ℝ) * nδ = |nδ| := normSignUnit_mul_norm hδ0
    have hsq : ((normSignUnit δ : ℤ) : ℝ) * ((normSignUnit δ : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (normSignUnit δ) with h | h <;> simp [h]
    rw [← h1, ← mul_assoc, hsq, one_mul]
  have hr : (|nα| ^ (1 / 2 : ℝ) * |nδ| ^ (1 / 2 : ℝ))⁻¹ * nδ =
      ((normSignUnit δ : ℤ) : ℝ) * (|nα| ^ (-(1 / 2 : ℝ)) * |nδ| ^ (1 / 2 : ℝ)) := by
    rw [mul_inv, ← Real.rpow_neg hnα.le, ← Real.rpow_neg hnδ.le]
    conv_lhs => rhs; rw [hs]
    have hδ_pow : |nδ| ^ (-(1 / 2 : ℝ)) * |nδ| = |nδ| ^ (1 / 2 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one |nδ|]
      rw [← Real.rpow_add hnδ]; norm_num
    linear_combination ((normSignUnit δ : ℤ) : ℝ) * |nα| ^ (-(1 / 2 : ℝ)) * hδ_pow
  unfold automorphyFactor
  rw [hdet, hden, mul_inv, inv_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
    ← Complex.ofReal_intCast, ← Complex.ofReal_mul, hr]

omit [IsTotallyReal F] in
lemma cuspU1_mul_borel (P : PolarizationData F) (cl : NarrowClassGroup F)
    (γ₀ : GL (Fin 2) F) {b : GL (Fin 2) F} (hb10 : (b : Matrix (Fin 2) (Fin 2) F) 1 0 = 0) :
    (cuspU1 P cl (γ₀ * b) : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ ((b : Matrix (Fin 2) (Fin 2) F) 0 0) *
        (cuspU1 P cl γ₀ : FractionalIdeal (𝓞 F)⁰ F) := by
  have h00 : ((γ₀ * b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10, mul_comm]
  have h10 : ((γ₀ * b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 0 =
      (b : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ₀ : Matrix (Fin 2) (Fin 2) F) 1 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, hb10, mul_comm]
  change spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _ =
    spanSingleton (𝓞 F)⁰ _ * (spanSingleton (𝓞 F)⁰ _ + spanSingleton (𝓞 F)⁰ _ * _)
  rw [h00, h10, map_mul, map_mul, mul_assoc, mul_add]

lemma isUnit_natCast_oUnr_of_not_dvd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {n : ℕ} (hn : ¬ p ∣ n) : IsUnit (n : U.S.OUnr) := by
  by_contra hnu
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible U.S.OUnr
  have hmem : ((n : ℤ) : U.S.OUnr) ∈ Ideal.span {ϖ} := by
    rw [Int.cast_natCast, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    exact (IsLocalRing.mem_maximalIdeal (n : U.S.OUnr)).mpr hnu
  exact hn (Int.natCast_dvd_natCast.mp (int_dvd_of_mem_span_irreducible_oUnr U ϖ hϖ hmem))

end NormRatioAux

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
