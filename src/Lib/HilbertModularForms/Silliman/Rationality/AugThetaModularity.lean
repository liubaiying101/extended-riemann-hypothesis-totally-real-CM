module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugClosures
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugNullMap
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaModularLaw
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.GAGA.ThetaQuadGaussCollapse
import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularLawCZero
import Lib.HilbertModularForms.Geometry.Engine.RMThetaNoCommonZero
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Uniform Theta Multiplier and `rmAugE0` Modularity

Proves for all totally real `F`:
1. `rmThetaAb_exists_uniform_mul`: for every `γ ∈ rmThetaCongSubgroup P e n r` and `τ : ℍ^F`,
   there exists a single `(a, b)`-independent nonzero scalar `μ` with `automorphyFactor 4 γ τ * μ^8 = 1`
   and `rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ` for all level-`(2 r n e)` characteristics.
2. `slash_rmAugE0` & `slash_rmAugNullCoords`: weight-`2 · 2^[F:ℚ]` modularity of `rmAugE0` and all
   coordinates of `rmAugNullCoords` under `rmThetaCongSubgroup P e n r`, yielding
   `rmAugNullClosure_point_smul`: `C0.point (γ • τ) = C0.point τ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Finset Limits NumberField NumberField.InfinitePlace
  Over Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section UniformThetaMultiplier

/-- **Uniform `(a, b)`-independent multiplier for `rmThetaAb` (`c = 0` and `c ≠ 0`):**
for every `γ ∈ rmThetaCongSubgroup P e n r` and `τ : ℍ^F`, there exists `μ ≠ 0` with
`automorphyFactor 4 γ τ * μ ^ 8 = 1` such that `rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ`
for all `(a, b)` in `(2 r n e)⁻¹ P × (2 r n e)⁻¹ 𝔡⁻¹`. -/
theorem rmThetaAb_exists_uniform_mul {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r) (τ : HilbertHalfSpace F) :
    ∃ μ : ℂ, μ ≠ 0 ∧ automorphyFactor 4 γ τ * μ ^ 8 = 1 ∧
      ∀ {a b : F},
        a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) →
        b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 →
        rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ := by
  have hmul_ex : ∃ μ : ℂ, ∀ {a b : F},
      a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
        (P : FractionalIdeal (𝓞 F)⁰ F) →
      b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ 1 →
      rmThetaAb e n a b (γ • τ) = μ * rmThetaAb e n a b τ := by
    by_cases hc : γ 1 0 = 0
    · exact ⟨1, fun ha hb ↦ by rw [one_mul]; exact rmThetaAb_c_zero he hn.pos.ne' hr.pos.ne' hγ hc ha hb τ⟩
    · obtain ⟨γ', hdet', hGL, hc', hsmul, _, ⟨a₀, d₀, hA, hD⟩, hB, hC⟩ :=
        scale_unit_reduction_cNeZero hγ hc
      let he0 := ne_zero_of_isTotallyPositive he.2.1
      let J₀ := cosetJ0 e (γ' 1 0) n he0 hn.pos.ne' hc'
      let I₀ : Ideal (𝓞 F) := (J₀ : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)
      let _ : Finite (𝓞 F ⧸ I₀) := finite_idealQuot (fun h ↦ J₀.ne_zero (by
        rw [← coeIdeal_comap_eq_of_le_one (cosetJ0_le_one he hn.pos.ne' hc' hC)]
        change (I₀ : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h]; simp))
      let _ : Fintype (𝓞 F ⧸ I₀) := Fintype.ofFinite _
      let pre : ℂ := ((FractionalIdeal.absNorm (J₀ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) *
          Real.sqrt |(NumberField.discr F : ℝ)|)⁻¹ *
        ∏ w : InfinitePlace F, (Real.sqrt ((n : ℝ) * realEmb w e) : ℂ)⁻¹ *
          (-Complex.I * ((realEmb w (γ' 1 0) : ℂ) *
            ((realEmb w (γ' 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 1 1) : ℂ)))) ^ (1 / 2 : ℂ)
      refine ⟨pre * ∑ u : 𝓞 F ⧸ I₀, (thetaCosetQuadForm he hn.pos.ne' hc' hdet' hA hD hB hC).q u,
        fun ha hb ↦ ?_⟩
      rw [← hsmul τ]
      exact rmThetaAb_cNeZero_eq_gauss_mul he hn.pos.ne' hr.pos.ne' hGL hc' hdet' hA hD hB hC ha hb τ
  obtain ⟨μ, hμ⟩ := hmul_ex
  obtain ⟨s, hs_ne⟩ := exists_rmLevelThetaCoord_apply_ne_zero P he hn hr τ hr1 0
  obtain ⟨C, a_s, b_s, ha_s, hb_s, hC_s⟩ :=
    rmLevelThetaCoord_eq_const_mul_rmThetaAb P he hn.pos.ne' hr.pos.ne' s
  have hθ_ne : rmThetaAb e n a_s b_s τ ≠ 0 := fun h0 ↦ hs_ne (by rw [hC_s τ, h0, mul_zero])
  have hsl := congrFun (slash_rmThetaAb_pow_eight he hn.pos.ne' hr.pos.ne' hγ ha_s hb_s) τ
  simp only [slash, hμ ha_s hb_s, mul_pow] at hsl
  have hpow8 : automorphyFactor 4 γ τ * μ ^ 8 = 1 :=
    mul_right_cancel₀ (pow_ne_zero 8 hθ_ne) (by linear_combination hsl)
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by norm_num), mul_zero] at hpow8; exact zero_ne_one hpow8
  exact ⟨μ, hμ_ne, hpow8, fun ha hb ↦ hμ ha hb⟩

end UniformThetaMultiplier

section AugE0Modularity

private lemma coeff_prod_X_sub_C_scale_gen {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℂ)
    (f : ι → ℂ) (k : ℕ) (hk : k ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (c * f i))).coeff k =
      c ^ (s.card - k) * (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k := by
  induction s using Finset.induction generalizing k with
  | empty => simp only [Finset.card_empty, Nat.le_zero] at hk; subst hk; simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has,
      sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, zero_sub, Nat.sub_zero, pow_succ']
      rw [ih 0 (Nat.zero_le _), Nat.sub_zero]; ring
    | succ k' =>
      simp only [Polynomial.coeff_X_mul]
      rw [Finset.card_insert_of_notMem has] at hk
      have hk' : k' ≤ s.card := Nat.le_of_succ_le_succ hk
      by_cases hk1 : k' + 1 ≤ s.card
      · rw [ih k' hk', ih (k' + 1) hk1, show s.card + 1 - (k' + 1) = s.card - k' by omega,
          show s.card - k' = (s.card - (k' + 1)) + 1 by omega, pow_succ']; ring
      · have hdeg (g : ι → ℂ) : (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))).natDegree ≤ s.card :=
          (Polynomial.natDegree_prod_le _ _).trans (by simp)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) (lt_of_not_ge hk1)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) (lt_of_not_ge hk1)),
          ih k' hk', show s.card + 1 - (k' + 1) = 0 by omega, show s.card - k' = 0 by omega]; simp

private lemma automorphyFactor_mul_nat (k : ℤ) (m : ℕ) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    automorphyFactor (k * m) γ τ = automorphyFactor k γ τ ^ m := by
  induction m with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ m ih =>
    have h := congrFun (slash_add_weight (k * m) k γ (fun _ ↦ 1) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at h
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, h]

private lemma twoTorsion_char_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (δ : RMTwoTorsionIndex P) :
    (r : F) * rmTwoTorsionLift0 P δ ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      (r : F) * rmTwoTorsionLift1 P δ ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ *
          FractionalIdeal.dual ℤ ℚ 1 := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hn0 : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
  have hr0 : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr.pos.ne'
  have hα : rmTwoTorsionLift0 P δ ∈ rmHalfIdeal0 F := by
    dsimp only [rmTwoTorsionLift0]; split_ifs
    · exact zero_mem _
    · exact (Quotient.out δ.1 : rmHalfIdeal0 F).2
  have hβ : rmTwoTorsionLift1 P δ ∈ rmHalfIdeal1 P := by
    dsimp only [rmTwoTorsionLift1]; split_ifs
    · exact zero_mem _
    · exact (Quotient.out δ.2 : rmHalfIdeal1 P).2
  rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hα
  rw [rmHalfIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
    FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hβ
  obtain ⟨u, hu, hu_eq⟩ := hα
  obtain ⟨v, hv, hv_eq⟩ := hβ
  have hve : e * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one] at hv
    have hm := FractionalIdeal.mul_mem_mul he.1 hv
    rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
  have hue : e * u ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [mul_one] using FractionalIdeal.mul_mem_mul he.1 hu
  constructor
  · rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨((r * r * n : ℕ) : 𝓞 F) • (e * u), (P : Submodule (𝓞 F) F).smul_mem _ hue, ?_⟩
    rw [hu_eq, Algebra.smul_def, map_natCast]; push_cast; field_simp [he0, hn0, hr0]
  · rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    refine ⟨((r * r * n : ℕ) : 𝓞 F) • (e * v),
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hve, ?_⟩
    rw [hv_eq, Algebra.smul_def, map_natCast]; push_cast; field_simp [he0, hn0, hr0]

/-- **Weight-`2 · 2^[F:ℚ]` modularity of `rmAugE0` under `rmThetaCongSubgroup P e n r`.** -/
theorem slash_rmAugE0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r) :
    slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) γ (rmAugE0 P e n r) = rmAugE0 P e n r := by
  ext τ
  obtain ⟨μ, -, hμ8, hμ⟩ := rmThetaAb_exists_uniform_mul he hn hr hr1 hγ τ
  have := finite_rmTwoTorsionIndex P
  let _ : Fintype (RMTwoTorsionIndex P) := Fintype.ofFinite _
  have hcard : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * Module.finrank ℚ F) := by
    rw [← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P]
  have h2g : 2 ^ Module.finrank ℚ F ≤ 2 ^ (2 * Module.finrank ℚ F) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hθ4 (δ : RMTwoTorsionIndex P) :
      rmTwoTorsionTheta4 P e n r (γ • τ) δ = μ ^ 4 * rmTwoTorsionTheta4 P e n r τ δ := by
    rw [rmTwoTorsionTheta4_eq_fourier P he hn hr (γ • τ) δ,
      rmTwoTorsionTheta4_eq_fourier P he hn hr τ δ]
    have ⟨ha, hb⟩ := twoTorsion_char_mem P he hn hr δ
    have hEq : rmThetaAb e n ((r : F) * rmTwoTorsionLift0 P δ) ((r : F) * rmTwoTorsionLift1 P δ) (γ • τ) =
        μ * rmThetaAb e n ((r : F) * rmTwoTorsionLift0 P δ) ((r : F) * rmTwoTorsionLift1 P δ) τ :=
      hμ ha hb
    have hsum (z : HilbertHalfSpace F) :
        (∑' m : 𝓞 F, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ) : ℂ) ^ 2 * (z w : ℂ) +
              2 * (realEmb w ((m : F) + (r : F) * rmTwoTorsionLift0 P δ) : ℂ) *
                ((r : ℂ) * (realEmb w (rmTwoTorsionLift1 P δ) : ℂ))))) =
        rmThetaAb e n ((r : F) * rmTwoTorsionLift0 P δ) ((r : F) * rmTwoTorsionLift1 P δ) z := by
      refine tsum_congr fun m ↦ ?_
      simp [rmThetaTerm, map_mul, map_natCast]
    rw [hsum, hsum, hEq, mul_pow]
  have hE0_smul : rmAugE0 P e n r (γ • τ) =
      (μ ^ 4) ^ (2 ^ Module.finrank ℚ F) * rmAugE0 P e n r τ := by
    rw [rmAugE0_eq_coeff_prod, rmAugE0_eq_coeff_prod]
    simp_rw [hθ4]
    rw [coeff_prod_X_sub_C_scale_gen Finset.univ (μ ^ 4) _ _ (by rw [Finset.card_univ, hcard]; exact Nat.sub_le _ _),
      Finset.card_univ, hcard, Nat.sub_sub_self h2g]
  have hg1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos.nat_succ_le
  have h2pow : 2 ^ Module.finrank ℚ F = 2 * 2 ^ (Module.finrank ℚ F - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hg1, pow_succ']
  have hwt : ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) = 4 * (2 ^ (Module.finrank ℚ F - 1) : ℕ) := by
    rw [h2pow]; push_cast; ring
  have hμ_pow : (μ ^ 4) ^ (2 ^ Module.finrank ℚ F) = (μ ^ 8) ^ (2 ^ (Module.finrank ℚ F - 1)) := by
    rw [h2pow, pow_mul, ← pow_mul, ← pow_mul]; ring
  rw [slash, hE0_smul, hwt, automorphyFactor_mul_nat, hμ_pow, ← mul_assoc, ← mul_pow, hμ8, one_pow, one_mul]

/-- **Weight-`2 · 2^[F:ℚ]` modularity of every coordinate of `rmAugNullCoords`** under
`rmThetaCongSubgroup P e n r`. -/
theorem slash_rmAugNullCoords (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r)
    (j : RMLevelIndex P e (r * r * n) ⊕ Unit) :
    slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) γ (fun τ ↦ rmAugNullCoords P e n r τ j) =
      fun τ ↦ rmAugNullCoords P e n r τ j := by
  rcases j with s | ⟨⟩
  · ext τ
    have hg1 : 1 ≤ Module.finrank ℚ F := Module.finrank_pos.nat_succ_le
    have h2pow : 2 ^ Module.finrank ℚ F = 2 * 2 ^ (Module.finrank ℚ F - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hg1, pow_succ']
    have hwt : ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) = 4 * (2 ^ (Module.finrank ℚ F - 1) : ℕ) := by
      rw [h2pow]; push_cast; ring
    have hexp : 4 * 2 ^ Module.finrank ℚ F = 8 * 2 ^ (Module.finrank ℚ F - 1) := by
      rw [h2pow]; ring
    have h8 := congrFun (slash_rmLevelThetaCoord_pow_eight P he hn.pos.ne' hr.pos.ne' hγ s) τ
    simp only [slash] at h8 ⊢
    dsimp only [rmAugNullCoords]
    rw [hwt, automorphyFactor_mul_nat, hexp, pow_mul, pow_mul, ← mul_pow, h8]
  · exact slash_rmAugE0 P he hn hr hr1 hγ

/-- **Projective invariance of `RMAugNullClosure.point` under `rmThetaCongSubgroup P e n r`.** -/
theorem rmAugNullClosure_point_smul {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r}
    {O : Type} [CommRing O] {ιO : O →+* ℂ} (C0 : RMAugNullClosure P he hn hr hr1 ιO)
    {γ : GL (Fin 2) F} (hγ : γ ∈ rmThetaCongSubgroup P e n r) (τ : HilbertHalfSpace F) :
    C0.point (γ • τ) = C0.point τ := by
  have : Finite (RMLevelIndex P e (r * r * n)) :=
    finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  apply Over.OverMorphism.ext
  refine (cancel_mono (C0.proj ()).left).1 ?_
  rw [← Over.comp_left, C0.point_comp_proj, ← Over.comp_left, C0.point_comp_proj]
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hnorm_ne : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  have haf_ne : automorphyFactor w0 γ τ ≠ 0 :=
    mul_ne_zero (by rw [detNormFactor, Complex.ofReal_ne_zero]; exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero (-w0) (UpperHalfPlane.denom_ne_zero _ _))
  have hcoord_eq : automorphyFactor w0 γ τ • rmAugNullCoords P e n r (γ • τ) =
      rmAugNullCoords P e n r τ := by
    ext j
    simpa [w0, Pi.smul_apply, smul_eq_mul, slash] using
      congrFun (slash_rmAugNullCoords P he hn hr hr1 hγ j) τ
  have hc1 := (rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO (γ • τ)).smul haf_ne.isUnit
  rw [hcoord_eq] at hc1
  exact isProjEmbedding_projSpace.eq_of_isHomogeneousCoords
    (by
      have hw1 := Over.w (rmAugNullCoordPoint P he hn hr hr1 ιO (γ • τ))
      have hw2 := Over.w (rmAugNullCoordPoint P he hn hr hr1 ιO τ)
      dsimp at hw1 hw2; rw [hw1, hw2])
    hc1 (rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ) (LineBundle.exists_landsIn _ _)

end AugE0Modularity

end Lib.HilbertModularForms.Silliman.Rationality
