module

public import Lib.HilbertModularForms.Eisenstein.Analytic.XiIntegralEval
public import Mathlib.RingTheory.DedekindDomain.Different
import Lib.HilbertModularForms.FiniteDim.Bound
import Lib.HilbertModularForms.FiniteDim.SiegelGeometry
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.Tactic.TypeStar

/-!
# Definitions and unit-balance helpers for `archFourierCont` and `partialEisNonconstCont`

Defines `archFourierCont` and `partialEisNonconstCont`, proves unit scaling invariance
`norm_archFourierCont_unit_smul`, finite-index subgroup balancing `exists_subgroup_unit_balance`,
exponential-polynomial domination `one_add_rpow_mul_exp_le`, and `am_gm_infinitePlace`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField Set UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Continued archimedean Fourier factor `∏_w xiContinued k s (u_w y_w) t_w · e^{2πi ∑ u_w t_w x_w}`. -/
def archFourierCont (k : ℤ) (s : ℂ) (u t : F) (z : HilbertHalfSpace F) : ℂ :=
  (∏ w : InfinitePlace F, xiContinued k s (realEmb w u * (z w).im) (realEmb w t)) *
    Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w (u * t) : ℂ) * ((z w).re : ℂ))

/-- Analytically continued non-constant Fourier series (`u ≠ 0, t ≠ 0`) of `partialEis`. -/
def partialEisNonconstCont (k : ℤ) (U : Subgroup (𝓞 F)ˣ)
    (L₁ L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ v₀ : F)
    (z : HilbertHalfSpace F) (s : ℂ) : ℂ :=
  letI : MulAction U F := diagUnitActionF U
  open Classical in
  (idealCovolume L₂ : ℂ)⁻¹ *
    ∑' q : Quotient (MulAction.orbitRel U F),
      if Quotient.out q ≠ 0 ∧ Quotient.out q - u₀ ∈ (L₁ : FractionalIdeal (𝓞 F)⁰ F) then
        ∑' t : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (L₂ : FractionalIdeal (𝓞 F)⁰ F)},
          if t.1 = 0 then 0
          else archFourierCont k s (Quotient.out q) t.1 z *
            Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ F (t.1 * v₀) : ℚ) : ℂ))
      else 0

theorem prod_rpow_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (Finset.mem_insert_self a s)) (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

theorem prod_abs_realEmb (x : F) :
    ∏ w : InfinitePlace F, |realEmb w x| = |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Finset.abs_prod, prod_realEmb_eq_norm]

theorem prod_abs_unit (ε : (𝓞 F)ˣ) :
    ∏ w : InfinitePlace F, |realEmb w ((ε : 𝓞 F) : F)| = 1 := by
  rw [prod_abs_realEmb]
  rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with hN | hN <;>
    simp [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), hN]

theorem norm_archFourierCont_eq (k : ℤ) (s : ℂ) (u t : F) (z : HilbertHalfSpace F) :
    ‖archFourierCont k s u t z‖ =
      ∏ w : InfinitePlace F, ‖xiContinued k s (realEmb w u * (z w).im) (realEmb w t)‖ := by
  rw [archFourierCont, norm_mul, norm_prod,
    show 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (u * t) : ℂ) * ((z w).re : ℂ) =
      (((2 * Real.pi * ∑ w : InfinitePlace F, realEmb w (u * t) * (z w).re : ℝ) : ℂ) * Complex.I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

theorem norm_xiContinued_mul_inv (k : ℤ) (s : ℂ) {a y t : ℝ} (ha : a ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) :
    ‖xiContinued k s (a * y) (a⁻¹ * t)‖ = |a| ^ (1 - (k : ℝ) - 2 * s.re) * ‖xiContinued k s y t‖ := by
  have hpos_mul (b : ℝ) (hb : 0 < b) (y' t' : ℝ) (hy' : y' ≠ 0) (ht' : t' ≠ 0) :
      xiContinued k s (b * y') (b⁻¹ * t') = ((b : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * xiContinued k s y' t' := by
    have hcpow (z : ℝ) : ((4 * Real.pi * (b * z) : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) =
        ((b : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * ((4 * Real.pi * z : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) := by
      rw [show (4 * Real.pi * (b * z) : ℝ) = b * (4 * Real.pi * z) by ring,
        show ((b * (4 * Real.pi * z) : ℝ) : ℂ) = (b : ℂ) * ((4 * Real.pi * z : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_mul_cpow hb.le]
    have hplus (y₁ t₁ : ℝ) : xiPlusCont k s (b * y₁) (b⁻¹ * t₁) =
        ((b : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * xiPlusCont k s y₁ t₁ := by
      simp only [xiPlusCont, show 4 * Real.pi * (b⁻¹ * t₁) * (b * y₁) = 4 * Real.pi * t₁ * y₁ by field_simp [hb.ne'],
        show -2 * Real.pi * (b⁻¹ * t₁) * (b * y₁) = -2 * Real.pi * t₁ * y₁ by field_simp [hb.ne'], hcpow]; ring
    have hminus (y₁ t₁ : ℝ) : xiMinusCont k s (b * y₁) (b⁻¹ * t₁) =
        ((b : ℝ) : ℂ) ^ (1 - (k : ℂ) - 2 * s) * xiMinusCont k s y₁ t₁ := by
      simp only [xiMinusCont, show 4 * Real.pi * -(b⁻¹ * t₁) * (b * y₁) = 4 * Real.pi * -t₁ * y₁ by field_simp [hb.ne'],
        show -2 * Real.pi * -(b⁻¹ * t₁) * (b * y₁) = -2 * Real.pi * -t₁ * y₁ by field_simp [hb.ne'], hcpow]; ring
    have hcond (r : ℝ) : (0 < b⁻¹ * r ↔ 0 < r) := mul_pos_iff_of_pos_left (inv_pos.mpr hb)
    simp only [xiContinued, mul_ne_zero hb.ne' hy', hy', mul_ne_zero (inv_ne_zero hb.ne') ht', ht',
      ↓reduceIte, mul_pos_iff_of_pos_left hb]
    by_cases hy0 : 0 < y'
    · simp only [hy0, ↓reduceIte, hcond]; split_ifs <;> simp [hplus, hminus]
    · simp only [hy0, ↓reduceIte]
      rw [show -(b * y') = b * (-y') by ring, show -(b⁻¹ * t') = b⁻¹ * (-t') by ring]
      simp only [hcond]
      split_ifs <;> [rw [hplus]; rw [hminus]] <;> ring
  have hneg (y' t' : ℝ) (hy' : y' ≠ 0) (ht' : t' ≠ 0) : ‖xiContinued k s (-y') (-t')‖ = ‖xiContinued k s y' t'‖ := by
    rcases lt_or_gt_of_ne hy' with hy_lt | hy_gt
    · rw [show xiContinued k s y' t' = (-1 : ℂ) ^ k * xiContinued k s (-y') (-t') by
        simp only [xiContinued, hy', neg_ne_zero.mpr hy', ht', neg_ne_zero.mpr ht', ↓reduceIte,
          not_lt.mpr hy_lt.le, neg_pos.mpr hy_lt], norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    · rw [show xiContinued k s (-y') (-t') = (-1 : ℂ) ^ k * xiContinued k s y' t' by
        simp only [xiContinued, hy', neg_ne_zero.mpr hy', ht', neg_ne_zero.mpr ht', ↓reduceIte,
          not_lt.mpr (neg_nonpos.mpr hy_gt.le), hy_gt, neg_neg], norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  rcases lt_or_gt_of_ne ha with ha_lt | ha_gt
  · have ha' : 0 < -a := neg_pos.mpr ha_lt
    rw [show a * y = -((-a) * y) by ring, show a⁻¹ * t = -((-a)⁻¹ * t) by ring,
      hneg _ _ (mul_ne_zero ha'.ne' hy) (mul_ne_zero (inv_ne_zero ha'.ne') ht),
      hpos_mul (-a) ha' y t hy ht, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha', abs_of_neg ha_lt]; simp
  · rw [hpos_mul a ha_gt y t hy ht, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ha_gt, abs_of_pos ha_gt]; simp

theorem norm_archFourierCont_unit_smul (k : ℤ) (s : ℂ) (ε : (𝓞 F)ˣ)
    {u t : F} (hu : u ≠ 0) (ht : t ≠ 0) (z : HilbertHalfSpace F) :
    ‖archFourierCont k s (((ε : 𝓞 F) : F) * u) ((((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * t) z‖ =
      ‖archFourierCont k s u t z‖ := by
  rw [norm_archFourierCont_eq, norm_archFourierCont_eq]
  have hterm : ∀ w : InfinitePlace F,
      ‖xiContinued k s (realEmb w (((ε : 𝓞 F) : F) * u) * (z w).im)
          (realEmb w ((((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * t))‖ =
        |realEmb w ((ε : 𝓞 F) : F)| ^ (1 - (k : ℝ) - 2 * s.re) *
          ‖xiContinued k s (realEmb w u * (z w).im) (realEmb w t)‖ := fun w ↦ by
    have hεw : realEmb w ((ε : 𝓞 F) : F) ≠ 0 := (map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero)
    have hinv : realEmb w (((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = (realEmb w ((ε : 𝓞 F) : F))⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [← map_mul, show ((((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((ε : 𝓞 F) : F)) = 1 by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one], map_one]
    rw [map_mul, mul_assoc, map_mul, hinv]
    exact norm_xiContinued_mul_inv k s hεw (mul_ne_zero ((map_ne_zero _).mpr hu) (z w).im_pos.ne') ((map_ne_zero _).mpr ht)
  simp_rw [hterm, Finset.prod_mul_distrib, prod_rpow_eq _ _ (fun _ _ ↦ abs_nonneg _), prod_abs_unit, Real.one_rpow, one_mul]

omit [NumberField.IsTotallyReal F] in
theorem absNorm_le_norm_of_mem_ideal {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {x : F}
    (hx : x ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) (hx0 : x ≠ 0) :
    ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ x * ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (FractionalIdeal.spanSingleton_le_iff_mem.mpr hx) bot_le).trans_eq
      (by rw [Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I)])
  obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
  have hJ0 : J ≠ ⊥ := fun hb ↦ (mul_eq_zero.mp (by rw [← hJ, hb, FractionalIdeal.coeIdeal_bot])).elim
    (fun h ↦ hx0 (FractionalIdeal.spanSingleton_eq_zero_iff.mp h)) (Units.ne_zero I⁻¹)
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.coeIdeal_absNorm]; exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ0))
  rw [hJ, map_mul, FractionalIdeal.absNorm_span_singleton] at h1
  have hIpos : (0 : ℚ) < FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) :=
    lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _) (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I)))
  have hprod : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) *
      FractionalIdeal.absNorm ((I⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) = 1 := by
    rw [← map_mul, Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero I), FractionalIdeal.absNorm_one]
  exact_mod_cast (by have hm := mul_le_mul_of_nonneg_left h1 hIpos.le; rwa [mul_one, mul_left_comm, hprod, mul_one] at hm)

omit [NumberField.IsTotallyReal F] in
theorem exists_unit_ideal_containing_coset (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (u₀ : F) :
    ∃ I : (FractionalIdeal (𝓞 F)⁰ F)ˣ, ∀ x : F, x - u₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) → x ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := by
  let J := (L : FractionalIdeal (𝓞 F)⁰ F) ⊔ FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀
  refine ⟨Units.mk0 J (fun hb ↦ (Units.ne_zero L) (le_bot_iff.mp (le_sup_left.trans hb.le))), fun x hx ↦ ?_⟩
  simpa using (J : Submodule (𝓞 F) F).add_mem ((le_sup_left : (L : FractionalIdeal (𝓞 F)⁰ F) ≤ J) hx)
    ((le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ u₀ ≤ J) (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ u₀))

theorem exists_subgroup_unit_balance {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ u : F, u ≠ 0 → ∃ ε ∈ U, ∀ w : InfinitePlace F,
      c * |(Algebra.norm ℚ u : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤ |realEmb w (((ε : 𝓞 F) : F) * u)| ∧
      |realEmb w (((ε : 𝓞 F) : F) * u)| ≤ C * |(Algebra.norm ℚ u : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  classical
  have : Finite ((𝓞 F)ˣ ⧸ U) := @Subgroup.finite_quotient_of_finiteIndex _ _ U hU
  let : Fintype ((𝓞 F)ˣ ⧸ U) := Fintype.ofFinite _
  let cR : ℝ := Finset.univ.inf' Finset.univ_nonempty fun q : (𝓞 F)ˣ ⧸ U ↦
    Finset.univ.inf' Finset.univ_nonempty fun w : InfinitePlace F ↦ |realEmb w (((Quotient.out q)⁻¹ : (𝓞 F)ˣ) : F)|
  have hcR : 0 < cR := (Finset.lt_inf'_iff _).mpr fun q _ ↦ (Finset.lt_inf'_iff _).mpr fun w _ ↦
    abs_pos.mpr ((map_ne_zero _).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (Quotient.out q)⁻¹.ne_zero))
  obtain ⟨c_bal, hc_bal, hbal⟩ := exists_totallyPositiveUnit_balance F
  let g : ℕ := Fintype.card (InfinitePlace F); let c : ℝ := cR * c_bal; have hc : 0 < c := mul_pos hcR hc_bal
  refine ⟨c, max c ((c ^ (g - 1))⁻¹), hc, le_max_left _ _, fun u hu ↦ ?_⟩
  let y : InfinitePlace F → ℝ := fun w ↦ |realEmb w u|
  have hy : ∀ w, 0 < y w := fun w ↦ abs_pos.mpr ((map_ne_zero _).mpr hu)
  have hyprod : ∏ v : InfinitePlace F, y v = |(Algebra.norm ℚ u : ℝ)| := prod_abs_realEmb u
  obtain ⟨ε₀, hε₀pos, hε₀bal⟩ := hbal y hy
  obtain ⟨hU_rep, hq₀⟩ := QuotientGroup.mk_out_eq_mul U ε₀
  let ε : (𝓞 F)ˣ := (hU_rep⁻¹ : U)
  have hε_eq : ε = (Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ * ε₀ := by rw [hq₀, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]; rfl
  refine ⟨ε, (hU_rep⁻¹).2, fun w ↦ ?_⟩
  have hlb : ∀ v : InfinitePlace F, c * |(Algebra.norm ℚ u : ℝ)| ^ (1 / (g : ℝ)) ≤ |realEmb v (((ε : 𝓞 F) : F) * u)| := fun v ↦ by
    have hε₀v : 0 < realEmb v ((ε₀ : 𝓞 F) : F) :=
      (NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε₀pos)) v (IsTotallyReal.isReal v)
    have hcRv : cR ≤ |realEmb v (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| :=
      (Finset.inf'_le _ (Finset.mem_univ _)).trans (Finset.inf'_le _ (Finset.mem_univ v))
    have hcoe : ((ε : 𝓞 F) : F) = (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F) * ((ε₀ : 𝓞 F) : F) := by
      rw [hε_eq, Units.val_mul]; simp
    calc c * |(Algebra.norm ℚ u : ℝ)| ^ (1 / (g : ℝ))
        = cR * (c_bal * (∏ v', y v') ^ (1 / (g : ℝ))) := by rw [hyprod]; dsimp [c]; ring
      _ ≤ cR * (realEmb v ((ε₀ : 𝓞 F) : F) * y v) := mul_le_mul_of_nonneg_left (hε₀bal v) hcR.le
      _ ≤ |realEmb v (((Quotient.out (ε₀ : (𝓞 F)ˣ ⧸ U))⁻¹ : (𝓞 F)ˣ) : F)| * (realEmb v ((ε₀ : 𝓞 F) : F) * y v) :=
          mul_le_mul_of_nonneg_right hcRv (mul_nonneg hε₀v.le (hy v).le)
      _ = |realEmb v (((ε : 𝓞 F) : F) * u)| := by rw [hcoe, map_mul, map_mul, abs_mul, abs_mul, abs_of_pos hε₀v, mul_assoc]
  refine ⟨hlb w, ?_⟩
  let G : ℝ := |(Algebra.norm ℚ u : ℝ)| ^ (1 / (g : ℝ))
  have hGpos : 0 < G := Real.rpow_pos_of_pos (hyprod ▸ Finset.prod_pos fun v _ ↦ hy v) _
  have hprod_eq : ∏ v : InfinitePlace F, |realEmb v (((ε : 𝓞 F) : F) * u)| = G ^ g := by
    simp_rw [map_mul, abs_mul, Finset.prod_mul_distrib, prod_abs_unit, one_mul, prod_abs_realEmb]
    have hg0 : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hg0, Real.rpow_one]
  have hsplit : |realEmb w (((ε : 𝓞 F) : F) * u)| * ∏ v ∈ Finset.univ.erase w, |realEmb v (((ε : 𝓞 F) : F) * u)| = G ^ g := by
    rw [Finset.mul_prod_erase Finset.univ (fun v ↦ |realEmb v (((ε : 𝓞 F) : F) * u)|) (Finset.mem_univ w), hprod_eq]
  have hrest : (c * G) ^ (g - 1) ≤ ∏ v ∈ Finset.univ.erase w, |realEmb v (((ε : 𝓞 F) : F) * u)| := by
    calc (c * G) ^ (g - 1) = ∏ _v ∈ Finset.univ.erase w, (c * G) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg hc.le hGpos.le) fun v _ ↦ hlb v
  have hgpow : G ^ g = G * G ^ (g - 1) := by
    have hg1 : g - 1 + 1 = g := Nat.sub_add_cancel Fintype.card_pos
    conv_lhs => rw [← hg1, pow_succ']
  have hmul_le : |realEmb w (((ε : 𝓞 F) : F) * u)| * c ^ (g - 1) * G ^ (g - 1) ≤ G * G ^ (g - 1) := by
    calc |realEmb w (((ε : 𝓞 F) : F) * u)| * c ^ (g - 1) * G ^ (g - 1)
        = |realEmb w (((ε : 𝓞 F) : F) * u)| * (c * G) ^ (g - 1) := by rw [mul_pow]; ring
      _ ≤ |realEmb w (((ε : 𝓞 F) : F) * u)| * ∏ v ∈ Finset.univ.erase w, |realEmb v (((ε : 𝓞 F) : F) * u)| :=
          mul_le_mul_of_nonneg_left hrest (abs_nonneg _)
      _ = G * G ^ (g - 1) := hsplit.trans hgpow
  have h1 : |realEmb w (((ε : 𝓞 F) : F) * u)| * c ^ (g - 1) ≤ G := le_of_mul_le_mul_right hmul_le (pow_pos hGpos _)
  exact ((le_inv_mul_iff₀ (pow_pos hc _)).mpr (by linarith [mul_comm (c ^ (g - 1)) G])).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hGpos.le)

omit [NumberField.IsTotallyReal F] in
theorem one_add_rpow_mul_exp_le (δ M : ℝ) (hδ : 0 < δ) (_hM : 0 ≤ M) :
    ∃ K > 0, ∀ x : ℝ, 0 ≤ x → (1 + x) ^ M * Real.exp (-δ * x) ≤ K * (1 + x) ^ (-(2 : ℝ)) := by
  let n : ℕ := ⌈M + 2⌉₊
  refine ⟨(Nat.factorial n : ℝ) * Real.exp δ / δ ^ n, by positivity, fun x hx ↦ ?_⟩
  have hpow : (1 + x) ^ (M + 2) ≤ (1 + x) ^ n := by
    rw [← Real.rpow_natCast (1 + x) n]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
  have hexp_ge : δ ^ n * (1 + x) ^ n / (Nat.factorial n : ℝ) ≤ Real.exp δ * Real.exp (δ * x) := by
    rw [← mul_pow, ← Real.exp_add, show δ + δ * x = δ * (1 + x) by ring]
    exact (Finset.single_le_sum (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (n + 1))
  have hle_n : (1 + x) ^ n * Real.exp (-δ * x) ≤ (Nat.factorial n : ℝ) * Real.exp δ / δ ^ n := by
    have h1 : (1 + x) ^ n ≤ (Nat.factorial n : ℝ) * Real.exp δ / δ ^ n * Real.exp (δ * x) := by
      have h2 := mul_le_mul_of_nonneg_right hexp_ge (by positivity : 0 ≤ (Nat.factorial n : ℝ) / δ ^ n)
      calc (1 + x) ^ n = (δ ^ n * (1 + x) ^ n / (Nat.factorial n : ℝ)) * ((Nat.factorial n : ℝ) / δ ^ n) := by field_simp [hδ.ne']
        _ ≤ (Real.exp δ * Real.exp (δ * x)) * ((Nat.factorial n : ℝ) / δ ^ n) := h2
        _ = (Nat.factorial n : ℝ) * Real.exp δ / δ ^ n * Real.exp (δ * x) := by ring
    rw [show -δ * x = -(δ * x) by ring, Real.exp_neg]; exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr h1
  calc (1 + x) ^ M * Real.exp (-δ * x)
      = ((1 + x) ^ (M + 2) * Real.exp (-δ * x)) * (1 + x) ^ (-(2 : ℝ)) := by
        rw [mul_right_comm, ← Real.rpow_add (by positivity)]; ring_nf
    _ ≤ ((Nat.factorial n : ℝ) * Real.exp δ / δ ^ n) * (1 + x) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hle_n)
          (Real.rpow_pos_of_pos (by positivity) _).le

omit [NumberField.IsTotallyReal F] in
theorem am_gm_infinitePlace (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 ≤ f w) :
    (Fintype.card (InfinitePlace F) : ℝ) * (∏ w : InfinitePlace F, f w) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
      ∑ w : InfinitePlace F, f w := by
  let g : ℝ := Fintype.card (InfinitePlace F); have hg : 0 < g := Nat.cast_pos.mpr Fintype.card_pos
  have h := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 / g : ℝ)) f
    (fun _ _ ↦ by positivity) (by simp [g, hg.ne']) (fun w _ ↦ hf w)
  rw [prod_rpow_eq _ _ (fun w _ ↦ hf w), ← Finset.mul_sum] at h
  exact (le_div_iff₀' hg).mp (by simpa [one_div, div_eq_inv_mul] using h)

end Lib.HilbertModularForms
