module

public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadGaussCollapse
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaGaussSum
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full-Level Theta Modular Transformation Law (`c = 0` and `c ≠ 0`)

Proves:
- `slash_rmThetaAb_pow_eight`: weight-`4` invariance of `rmThetaAb e n a b · ^ 8` under ALL
  matrices `γ : GL (Fin 2) F` satisfying `IsThetaCongruence P e n r γ` (both `γ 1 0 = 0` and
  `γ 1 0 ≠ 0`, via `rmThetaAb_cNeZero_eq_gauss_mul` + `FiniteQuadForm.gaussSum_pow_eight`).
- `slash_rmLevelThetaCoord_pow_eight`: weight-`4` invariance of `rmLevelThetaCoord P e n r · s 0 ^ 8`
  under ALL `γ ∈ rmThetaCongSubgroup P e n r`.
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine.GAGA

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section FullModularLaw

private lemma prod_realEmb_eq_norm_real (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]; simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl)]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      (fun w : InfinitePlace F ↦ InfinitePlace.embedding w x) (fun φ : F →+* ℂ ↦ φ x) fun _ ↦ rfl
  exact_mod_cast h

private lemma cpow_half_pow_eight {z : ℂ} (hz : z ≠ 0) : (z ^ (1 / 2 : ℂ)) ^ 8 = z ^ 4 := by
  have hsq : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by rw [sq, ← Complex.cpow_add _ _ hz]; norm_num
  rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, hsq]

private lemma slash_rmThetaAb_pow_eight_of_c_ne_zero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) (hc : γ 1 0 ≠ 0) {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      FractionalIdeal.dual ℤ ℚ 1) :
    slash 4 γ (fun τ ↦ rmThetaAb e n a b τ ^ 8) = fun τ ↦ rmThetaAb e n a b τ ^ 8 := by
  obtain ⟨γ', hdet', hGL, hc', _, hslash, ⟨a₀, d₀, hA, hD⟩, hB, hC⟩ :=
    scale_unit_reduction_cNeZero hγ hc
  rw [← hslash]; ext τ
  let C := γ' 1 0; let D := γ' 1 1; let he0 := ne_zero_of_isTotallyPositive he.2.1
  let J₀ := cosetJ0 e C n he0 hn hc'
  let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
  have hI0_coe : (I₀ : FractionalIdeal (𝓞 F)⁰ F) = (J₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn hc' hC)
  have hI0_ne : I₀ ≠ 0 := fun h ↦ J₀.ne_zero (by rw [← hI0_coe, h]; simp)
  let _ : Finite (𝓞 F ⧸ I₀) := finite_idealQuot hI0_ne
  let _ : Fintype (𝓞 F ⧸ I₀) := Fintype.ofFinite _
  let F_Q := thetaCosetQuadForm he hn hc' hdet' hA hD hB hC
  let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
      Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
    ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
      (-Complex.I * ((realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)))) ^ (1 / 2 : ℂ)
  have hmain := rmThetaAb_cNeZero_eq_gauss_mul he hn hr hGL hc' hdet' hA hD hB hC ha hb τ
  have hpow8 : rmThetaAb e n a b (γ' • τ) ^ 8 =
      (pre ^ 8 * (Fintype.card (𝓞 F ⧸ I₀) : ℂ) ^ 4) * rmThetaAb e n a b τ ^ 8 := by
    rw [hmain, mul_pow, mul_pow, F_Q.gaussSum_pow_eight]
  have hcard_eq : (Fintype.card (𝓞 F ⧸ I₀) : ℂ) =
      (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) := by
    have hnat : (Fintype.card (𝓞 F ⧸ I₀) : ℚ) =
        FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← Nat.card_eq_fintype_card, natCard_idealQuot, ← FractionalIdeal.coeIdeal_absNorm (K := F), hI0_coe]
    exact_mod_cast hnat
  have hne0 : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he0
  have hJ0_norm : (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) *
      |(NumberField.discr F : ℚ)| =
      |Algebra.norm ℚ C| / |Algebra.norm ℚ ((n : F) * e)| := by
    have hJ0_def : (J₀ : FractionalIdeal (𝓞 F)⁰ F) =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (C / ((n : F) * e)) * FractionalIdeal.dual ℤ ℚ 1 := rfl
    have hdiscr0 : |(NumberField.discr F : ℚ)| ≠ 0 :=
      abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
    have hne_n0 : |Algebra.norm ℚ ((n : F) * e)| ≠ 0 :=
      abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hne0)
    rw [hJ0_def, map_mul, FractionalIdeal.absNorm_span_singleton, absNorm_dual_one_rat,
      mul_assoc, inv_mul_cancel₀ hdiscr0, mul_one, eq_div_iff hne_n0, ← abs_mul, ← map_mul,
      div_mul_cancel₀ _ hne0]
  have hJ0_ne : (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ≠ 0 := by
    have hpos : (0 : ℚ) < FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← hI0_coe, FractionalIdeal.coeIdeal_absNorm (K := F)]
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI0_ne))
    exact_mod_cast hpos.ne'
  have hdiscr_pos : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))
  have hne_pos (w : InfinitePlace F) : 0 < (n : ℝ) * realEmb w e :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      (NumberField.isTotallyPositive_iff.mp he.2.1 w (IsTotallyReal.isReal w))
  have hpre8 : pre ^ 8 * (Fintype.card (𝓞 F ⧸ I₀) : ℂ) ^ 4 =
      ∏ w : InfinitePlace F, ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) ^ 4 := by
    dsimp only [pre]
    rw [mul_pow, Complex.ofReal_inv, inv_pow, ← Finset.prod_pow, hcard_eq]
    have hsqrt_d : (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) ^ 8 =
        ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hdiscr_pos.le]
    rw [show (((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ) =
        (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) *
          (Real.sqrt |(NumberField.discr F : ℝ)| : ℂ) by push_cast; rfl, mul_pow, hsqrt_d]
    have hprod_fac : ∏ w : InfinitePlace F, ((Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (-Complex.I * ((realEmb w C : ℂ) * ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)))) ^ (1 / 2 : ℂ)) ^ 8 =
        (∏ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) ^ 4)⁻¹ *
          (∏ w : InfinitePlace F, (realEmb w C : ℂ) ^ 4) *
          ∏ w : InfinitePlace F, ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) ^ 4 := by
      conv_lhs => simp only [mul_pow, inv_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
      rw [mul_assoc]; refine congrArg₂ (· * ·) ?_ ?_
      · refine congrArg Inv.inv (Finset.prod_congr rfl fun w _ ↦ ?_)
        rw [show (8 : ℕ) = 2 * 4 from rfl, pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt (hne_pos w).le,
          Complex.ofReal_mul]
      · rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hcw : (realEmb w C : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc')
        have hden : (realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ) ≠ 0 := by
          simpa [toGLReal, UpperHalfPlane.denom] using UpperHalfPlane.denom_ne_zero (toGLReal w γ') (τ w)
        have hI4 : (-Complex.I) ^ 4 = 1 := by
          rw [show (-Complex.I) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
        rw [cpow_half_pow_eight (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (mul_ne_zero hcw hden)),
          mul_pow, mul_pow, hI4, one_mul]
    rw [hprod_fac]
    have hnorm_ne : (∏ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) ^ 4) =
        ((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) ^ 4 := by
      rw [Finset.prod_pow, show (∏ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ)) =
          ((∏ w : InfinitePlace F, realEmb w ((n : F) * e) : ℝ) : ℂ) by
        rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun w _ ↦ by simp [map_mul, map_natCast],
        prod_realEmb_eq_norm_real]
      have hpos_prod : 0 ≤ (Algebra.norm ℚ ((n : F) * e) : ℝ) := by
        rw [← prod_realEmb_eq_norm_real]
        exact Finset.prod_nonneg fun w _ ↦ by simpa [map_mul, map_natCast] using (hne_pos w).le
      rw [← abs_of_nonneg hpos_prod, ← Rat.cast_abs, Complex.ofReal_ratCast]
    have hnorm_C : (∏ w : InfinitePlace F, (realEmb w C : ℂ) ^ 4) =
        ((|Algebra.norm ℚ C| : ℚ) : ℂ) ^ 4 := by
      rw [Finset.prod_pow, ← Complex.ofReal_prod, prod_realEmb_eq_norm_real, ← Complex.ofReal_pow,
        show (Algebra.norm ℚ C : ℝ) ^ 4 = |(Algebra.norm ℚ C : ℝ)| ^ 4 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs],
        ← Rat.cast_abs, Complex.ofReal_pow, Complex.ofReal_ratCast]
    have hJ0_norm_c : (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) *
        ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) =
        ((|Algebra.norm ℚ C| : ℚ) : ℂ) / ((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) := by
      have h := congrArg ((↑) : ℚ → ℂ) hJ0_norm
      have hd : ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) = ((|(NumberField.discr F : ℚ)| : ℚ) : ℂ) := by
        rw [show (NumberField.discr F : ℝ) = ((NumberField.discr F : ℚ) : ℝ) by norm_cast,
          ← Rat.cast_abs, Complex.ofReal_ratCast]
      rw [hd]; simpa only [Rat.cast_mul, Rat.cast_div] using h
    have hne_norm_ne : ((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hne0))
    have hC_norm_ne : ((|Algebra.norm ℚ C| : ℚ) : ℂ) ≠ 0 :=
      Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hc'))
    have hdiscr_ne : ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hdiscr_pos.ne'
    rw [hnorm_ne, hnorm_C]
    have hcancel : ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ^ 8 *
          ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ 4)⁻¹ *
        (((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) ^ 4)⁻¹ *
        ((|Algebra.norm ℚ C| : ℚ) : ℂ) ^ 4 *
        (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ^ 4 = 1 := by
      have h4 : (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ^ 4 *
          ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ 4 *
          ((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) ^ 4 =
          ((|Algebra.norm ℚ C| : ℚ) : ℂ) ^ 4 := by
        rw [← mul_pow, ← mul_pow, hJ0_norm_c, div_mul_cancel₀ _ hne_norm_ne]
      rw [← h4]; field_simp [hJ0_ne, hdiscr_ne, hne_norm_ne]
    calc _ = (((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ^ 8 *
            ((|(NumberField.discr F : ℝ)| : ℝ) : ℂ) ^ 4)⁻¹ *
          (((|Algebra.norm ℚ ((n : F) * e)| : ℚ) : ℂ) ^ 4)⁻¹ *
          ((|Algebra.norm ℚ C| : ℚ) : ℂ) ^ 4 *
          (FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℂ) ^ 4) *
        ∏ w : InfinitePlace F, ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) ^ 4 := by ring
      _ = _ := by rw [hcancel, one_mul]
  rw [slash, automorphyFactor, show detNormFactor 4 γ' = 1 by simp [detNormFactor, hdet'], one_mul,
    hpow8, hpre8, ← mul_assoc]
  have hden_cancel : (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ') (τ w)) ^ (-4 : ℤ)) *
      ∏ w : InfinitePlace F, ((realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ)) ^ 4 = 1 := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun w _ ↦ ?_
    have hden_eq : UpperHalfPlane.denom (toGLReal w γ') (τ w) =
        (realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ) := by simp [toGLReal, UpperHalfPlane.denom, C, D]
    have hden_ne : (realEmb w C : ℂ) * (τ w : ℂ) + (realEmb w D : ℂ) ≠ 0 :=
      hden_eq ▸ UpperHalfPlane.denom_ne_zero (toGLReal w γ') (τ w)
    rw [hden_eq, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero 4 hden_ne)]
  rw [hden_cancel, one_mul]

/-- **Full-level weight-`4` theta modular transformation law (`c = 0` and `c ≠ 0`):**
for EVERY `γ : GL (Fin 2) F` satisfying `IsThetaCongruence P e n r γ`,
`slash 4 γ (fun τ ↦ rmThetaAb e n a b τ ^ 8) = fun τ ↦ rmThetaAb e n a b τ ^ 8`. -/
theorem slash_rmThetaAb_pow_eight {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
      FractionalIdeal.dual ℤ ℚ 1) :
    slash 4 γ (fun τ ↦ rmThetaAb e n a b τ ^ 8) = fun τ ↦ rmThetaAb e n a b τ ^ 8 := by
  by_cases hc : γ 1 0 = 0
  · exact slash_rmThetaAb_pow_eight_of_c_zero he hn hr hγ hc ha hb
  · exact slash_rmThetaAb_pow_eight_of_c_ne_zero he hn hr hγ hc ha hb

/-- **Full-level weight-`4` modular invariance of `rmLevelThetaCoord P e n r · s 0 ^ 8`**
under ALL `γ ∈ rmThetaCongSubgroup P e n r`. -/
theorem slash_rmLevelThetaCoord_pow_eight (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r)
    (s : RMLevelIndex P e (r * r * n)) :
    slash 4 γ (fun τ ↦ rmLevelThetaCoord P e n r τ s 0 ^ 8) =
      fun τ ↦ rmLevelThetaCoord P e n r τ s 0 ^ 8 := by
  obtain ⟨C, a, b, ha, hb, hC⟩ := rmLevelThetaCoord_eq_const_mul_rmThetaAb P he hn hr s
  ext τ; simp only [slash]; rw [hC (γ • τ), hC τ, mul_pow, mul_pow]
  have h := congrFun (slash_rmThetaAb_pow_eight he hn hr hγ ha hb) τ
  simp only [slash] at h; linear_combination C ^ 8 * h

end FullModularLaw

end Lib.HilbertModularForms.Geometry.Engine.GAGA
