module

public import Lib.HilbertGalois.Quaternion.QuadPlacePairing
import Lib.HilbertGalois.Quaternion.GL2CuspAnalytic
import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Relative norm-1 congruence units and twisted cusp denominator summability

* `RelNormOneUnits F d N₂`: subgroup of totally positive units `u ∈ (𝓞 F₀)ˣ` with
  `u ≡ 1 mod N₂` and `σ(u) * u = 1`.
* `exists_relNormOne_compact_fundDomain`: closed-box fundamental domain `[-M, M]^g`.
* `tsum_exp_neg_relNormOne_lt_top`: summability of `∏_τ exp(-θ |log |u_{s τ}||)` over `σ(u) * u = 1`.
* `tsum_quadTwisted_c_lt_top`: summability of `|N(x)|^{-(1+δ)} ∏_τ exp(-θ |log(|x_{s τ}|/|x_{σ s τ}|)|)`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

section RelNormOne

variable {d N₂ : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField F] [NumberField.IsTotallyReal (quadExtField F d)] in
private lemma coe_inv_unit_QTCU (u : (𝓞 (quadExtField F d))ˣ) :
    algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) (u⁻¹ : (𝓞 (quadExtField F d))ˣ).1 =
      (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) (u : 𝓞 (quadExtField F d)))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])

/-- Subgroup of totally positive units `u ∈ (𝓞 (quadExtField F d))ˣ` satisfying
`u ≡ 1 mod N₂` and `σ(u) * u = 1`. -/
def RelNormOneUnits (d N₂ : ℕ) [NumberField.IsTotallyReal (quadExtField F d)] :
    Subgroup (𝓞 (quadExtField F d))ˣ where
  carrier := {u | (∀ w : InfinitePlace (quadExtField F d), 0 < realEmb w ((u : 𝓞 (quadExtField F d)) : quadExtField F d)) ∧
    ((u : 𝓞 (quadExtField F d)) - 1 ∈ Ideal.span {(N₂ : 𝓞 (quadExtField F d))}) ∧
    quadExtGalAut F d ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * ((u : 𝓞 (quadExtField F d)) : quadExtField F d) = 1}
  one_mem' := ⟨fun _ ↦ by simp, by simp, by simp⟩
  mul_mem' {u v} hu hv := ⟨fun w ↦ by simpa using mul_pos (hu.1 w) (hv.1 w),
    (show ((u * v : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)) - 1 = ((u : 𝓞 (quadExtField F d)) - 1) * (v : 𝓞 (quadExtField F d)) +
      ((v : 𝓞 (quadExtField F d)) - 1) by simp only [Units.val_mul]; ring) ▸ Ideal.add_mem _ (Ideal.mul_mem_right _ _ hu.2.1) hv.2.1,
    by simp only [Units.val_mul, map_mul]; linear_combination (quadExtGalAut F d ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * ((u : 𝓞 (quadExtField F d)) : quadExtField F d)) * hv.2.2 + hu.2.2⟩
  inv_mem' {u} hu := ⟨fun w ↦ by change 0 < realEmb w (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) (u⁻¹ : (𝓞 (quadExtField F d))ˣ).1); rw [coe_inv_unit_QTCU F u, map_inv₀]; exact inv_pos.mpr (hu.1 w),
    by have huv : ((u⁻¹ : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)) * (u : 𝓞 (quadExtField F d)) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
       exact (show ((u⁻¹ : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)) - 1 = -((u⁻¹ : (𝓞 (quadExtField F d))ˣ) : 𝓞 (quadExtField F d)) * ((u : 𝓞 (quadExtField F d)) - 1) by linear_combination huv) ▸ Ideal.mul_mem_left _ _ hu.2.1,
    by change quadExtGalAut F d (algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) (u⁻¹ : (𝓞 (quadExtField F d))ˣ).1) * algebraMap (𝓞 (quadExtField F d)) (quadExtField F d) (u⁻¹ : (𝓞 (quadExtField F d))ˣ).1 = 1
       rw [coe_inv_unit_QTCU F u, map_inv₀, ← mul_inv, hu.2.2, inv_one]⟩

omit [NumberField F] in
private lemma realEmb_sigma_QTCU (w : InfinitePlace (quadExtField F d)) (x : quadExtField F d) :
    realEmb (quadSigmaInfPlace F d w) x = realEmb w (quadExtGalAut F d x) := by
  have hreal : (quadSigmaInfPlace F d w).embedding = w.embedding.comp (quadExtGalAut F d).toRingHom := by
    rw [quadSigmaInfPlace, InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal _)]
  exact Complex.ofReal_injective (by simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal])

omit [NumberField F] [NumberField.IsTotallyReal (quadExtField F d)] in
private lemma quadExtGalAut_sq_QTCU (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (x : quadExtField F d) : quadExtGalAut F d (quadExtGalAut F d x) = x := by
  have hint : IsIntegral F (Rational.realQuadSqrt d) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero, by simp [Rational.realQuadSqrt_sq]⟩
  exact congrArg (· x) ((IntermediateField.adjoin.powerBasis hint).algHom_ext
    (f := (quadExtGalAut F d).toAlgHom.comp (quadExtGalAut F d).toAlgHom) (g := AlgHom.id F _)
    (by erw [AlgHom.comp_apply, hσ, map_neg, hσ, neg_neg]; rfl))

omit [NumberField.IsTotallyReal (quadExtField F d)] in
private lemma abs_norm_unit_QTCU (u : (𝓞 (quadExtField F d))ˣ) :
    |(Algebra.norm ℚ ((u : 𝓞 (quadExtField F d)) : quadExtField F d) : ℝ)| = 1 := by
  have h1 : |Algebra.norm ℤ (u : 𝓞 (quadExtField F d))| = 1 := by
    rcases Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  rw [← Algebra.coe_norm_int (u : 𝓞 (quadExtField F d)), Rat.cast_intCast, ← Int.cast_abs, h1, Int.cast_one]

end RelNormOne

variable [NumberField.IsTotallyReal F]

/-- Compact closed-box fundamental domain for the action of `RelNormOneUnits F d N₂` on
`InfinitePlace F → ℝ` via `r τ + 2 * Real.log (realEmb (s τ) u)`. -/
theorem exists_relNormOne_compact_fundDomain {d N₂ : ℕ} (hN₂ : 0 < N₂)
    [NumberField.IsTotallyReal (quadExtField F d)] (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : InfinitePlace F → ℝ, ∃ u ∈ RelNormOneUnits F d N₂, ∀ τ : InfinitePlace F,
      r τ + 2 * Real.log (realEmb (quadPlaceSection F d τ) ((u : 𝓞 (quadExtField F d)) : quadExtField F d)) ∈ Set.Icc (-M) M := by
  let F₀ := quadExtField F d; let σ := quadExtGalAut F d; let s := quadPlaceSection F d; let ePair := quadPlacePairEquiv F h2 hσ
  let I : Ideal (𝓞 F₀) := Ideal.span {(N₂ : 𝓞 F₀)}
  have hI0 : I ≠ ⊥ := fun h ↦ hN₂.ne' (by exact_mod_cast (Ideal.mem_bot.mp (h ▸ Ideal.subset_span (Set.mem_singleton _)) : (N₂ : 𝓞 F₀) = 0))
  have : Finite (𝓞 F₀ ⧸ I) := Ring.HasFiniteQuotients.finiteQuotient hI0
  have : Finite (𝓞 F₀ ⧸ I)ˣ := Finite.of_injective _ Units.val_injective
  let _ : Fintype (𝓞 F₀ ⧸ I)ˣ := Fintype.ofFinite _; let m : ℕ := Fintype.card (𝓞 F₀ ⧸ I)ˣ
  have hm_pos : 0 < m := Fintype.card_pos
  obtain ⟨c, hc0, _, hfund⟩ := exists_totallyPositiveUnit_compact_fundDomain (F := F₀)
  let C : ℝ := c ^ (-(Fintype.card (InfinitePlace F₀) - 1 : ℤ))
  let M₀ : ℝ := max |(m : ℝ) * Real.log c| |(m : ℝ) * Real.log C|
  refine ⟨4 * M₀, by positivity, fun r ↦ ?_⟩
  let l : InfinitePlace F₀ → ℝ := fun w ↦ match ePair.symm w with | Sum.inl τ => r τ / 4 | Sum.inr τ => -(r τ / 4)
  have hl_sum : ∑ w : InfinitePlace F₀, l w = 0 := by rw [← ePair.sum_comp, Fintype.sum_sum_type]; simp [l, Finset.sum_neg_distrib]
  obtain ⟨ε, hε_tp, hε_box⟩ := hfund (fun w ↦ Real.exp (l w / (m : ℝ))) (fun _ ↦ Real.exp_pos _) (by simp [← Real.exp_sum, ← Finset.sum_div, hl_sum])
  let v : (𝓞 F₀)ˣ := ε ^ m
  have hε_pos (w : InfinitePlace F₀) : 0 < realEmb w ((ε : 𝓞 F₀) : F₀) :=
    NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hε_tp) w (IsTotallyReal.isReal w)
  have hv_pos (w : InfinitePlace F₀) : 0 < realEmb w ((v : 𝓞 F₀) : F₀) := by simpa [v] using pow_pos (hε_pos w) m
  have hv_cong : (v : 𝓞 F₀) - 1 ∈ I := by
    have h1 := congrArg (fun z : (𝓞 F₀ ⧸ I)ˣ ↦ (z : 𝓞 F₀ ⧸ I))
      (pow_card_eq_one (G := (𝓞 F₀ ⧸ I)ˣ) (x := Units.map (Ideal.Quotient.mk I).toMonoidHom ε))
    refine Ideal.Quotient.eq.mp ?_
    rw [show (v : 𝓞 F₀) = (ε : 𝓞 F₀) ^ m from Units.val_pow_eq_pow_val ε m, map_pow]
    exact h1
  have hv_box (w : InfinitePlace F₀) : |l w + Real.log (realEmb w ((v : 𝓞 F₀) : F₀))| ≤ M₀ := by
    have hexp : Real.exp (l w / (m : ℝ)) ^ m = Real.exp (l w) := by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
    have hv_mul : realEmb w ((v : 𝓞 F₀) : F₀) = (realEmb w ((ε : 𝓞 F₀) : F₀)) ^ m := by simp [v]
    have hlow := pow_le_pow_left₀ hc0.le (hε_box w).1 m; have hupp := pow_le_pow_left₀ (mul_pos (hε_pos w) (Real.exp_pos _)).le (hε_box w).2 m
    rw [mul_pow, hexp, ← hv_mul] at hlow hupp
    rw [show l w + Real.log (realEmb w ((v : 𝓞 F₀) : F₀)) = Real.log (realEmb w ((v : 𝓞 F₀) : F₀) * Real.exp (l w)) by
      rw [Real.log_mul (hv_pos w).ne' (Real.exp_pos _).ne', Real.log_exp, add_comm], abs_le]
    have hL : (m : ℝ) * Real.log c ≤ Real.log (realEmb w ((v : 𝓞 F₀) : F₀) * Real.exp (l w)) := (Real.log_pow (x := c) m).symm ▸ Real.log_le_log (pow_pos hc0 m) hlow
    have hU : Real.log (realEmb w ((v : 𝓞 F₀) : F₀) * Real.exp (l w)) ≤ (m : ℝ) * Real.log C := (Real.log_pow (x := C) m).symm ▸ Real.log_le_log (mul_pos (hv_pos w) (Real.exp_pos _)) hupp
    exact ⟨(neg_le_neg (le_max_left _ _)).trans (by linarith [neg_le_abs ((m : ℝ) * Real.log c)]), hU.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  let eO : 𝓞 F₀ ≃+* 𝓞 F₀ := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  let σv : (𝓞 F₀)ˣ := Units.map eO.toMonoidHom v; let u : (𝓞 F₀)ˣ := v * σv⁻¹
  have hu_val : ((u : 𝓞 F₀) : F₀) = ((v : 𝓞 F₀) : F₀) * (σ ((v : 𝓞 F₀) : F₀))⁻¹ := by
    change algebraMap (𝓞 F₀) F₀ (v.1 * (σv⁻¹ : (𝓞 F₀)ˣ).1) = _; rw [map_mul, coe_inv_unit_QTCU F σv]; rfl
  have hσv_cong : (σv : 𝓞 F₀) - 1 ∈ I := by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hv_cong
    exact Ideal.mem_span_singleton.mpr ⟨eO q, by have h1 := congrArg eO hq; rwa [map_sub, map_one, map_mul, map_natCast] at h1⟩
  have hu_mem : u ∈ RelNormOneUnits F d N₂ := ⟨fun w ↦ by
    change 0 < realEmb w ((u : 𝓞 F₀) : F₀)
    rw [hu_val, map_mul, map_inv₀, ← realEmb_sigma_QTCU F w]; exact mul_pos (hv_pos w) (inv_pos.mpr (hv_pos _)), by
    have hmul : (σv : 𝓞 F₀) * (σv⁻¹ : (𝓞 F₀)ˣ).1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact (show (u : 𝓞 F₀) - 1 = ((v : 𝓞 F₀) - 1 - ((σv : 𝓞 F₀) - 1)) * (σv⁻¹ : (𝓞 F₀)ˣ).1 by simp only [u, Units.val_mul]; linear_combination hmul) ▸
      Ideal.mul_mem_right _ _ (Ideal.sub_mem _ hv_cong hσv_cong), by
    have hsq : σ (σ ((v : 𝓞 F₀) : F₀)) = ((v : 𝓞 F₀) : F₀) := quadExtGalAut_sq_QTCU F hσ _
    have hv0 : ((v : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast v.ne_zero
    change σ ((u : 𝓞 F₀) : F₀) * ((u : 𝓞 F₀) : F₀) = 1; rw [hu_val, map_mul, map_inv₀, hsq]; field_simp [hv0, (map_ne_zero σ).mpr hv0]⟩
  refine ⟨u, hu_mem, fun τ ↦ ?_⟩
  rw [show realEmb (s τ) ((u : 𝓞 F₀) : F₀) = realEmb (s τ) ((v : 𝓞 F₀) : F₀) / realEmb (quadSigmaInfPlace F d (s τ)) ((v : 𝓞 F₀) : F₀) by
    rw [hu_val, map_mul, map_inv₀, ← realEmb_sigma_QTCU F (s τ), div_eq_mul_inv], Real.log_div (hv_pos _).ne' (hv_pos _).ne']
  have hl1 : l (s τ) = r τ / 4 := by change (match ePair.symm (ePair (Sum.inl τ)) with | Sum.inl t => r t / 4 | Sum.inr t => -(r t / 4)) = _; rw [ePair.symm_apply_apply]
  have hl2 : l (quadSigmaInfPlace F d (s τ)) = -(r τ / 4) := by change (match ePair.symm (ePair (Sum.inr τ)) with | Sum.inl t => r t / 4 | Sum.inr t => -(r t / 4)) = _; rw [ePair.symm_apply_apply]
  rw [show r τ + 2 * (Real.log (realEmb (s τ) ((v : 𝓞 F₀) : F₀)) - Real.log (realEmb (quadSigmaInfPlace F d (s τ)) ((v : 𝓞 F₀) : F₀))) =
      2 * (l (s τ) + Real.log (realEmb (s τ) ((v : 𝓞 F₀) : F₀))) - 2 * (l (quadSigmaInfPlace F d (s τ)) + Real.log (realEmb (quadSigmaInfPlace F d (s τ)) ((v : 𝓞 F₀) : F₀))) by
    rw [hl1, hl2]; ring, Set.mem_Icc, ← abs_le]
  exact (abs_sub _ _).trans (by
    rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    linarith [hv_box (s τ), hv_box (quadSigmaInfPlace F d (s τ))])

private lemma tsum_pi_prod_QTCU {ι : Type*} [Fintype ι] (f : ι → ℤ → ℝ≥0∞) :
    ∑' m : ι → ℤ, ∏ i, f i (m i) = ∏ i, ∑' n : ℤ, f i n := by
  have hnat : ∀ (n : ℕ) (g : Fin n → ℤ → ℝ≥0∞), ∑' m : Fin n → ℤ, ∏ i, g i (m i) = ∏ i, ∑' k : ℤ, g i k := by
    intro n; induction n with
    | zero => intro g; simp [Fin.prod_univ_zero, tsum_fintype]
    | succ n ih =>
      intro g; let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
        ⟨fun p ↦ Fin.cons p.1 p.2, fun m ↦ (m 0, Fin.tail m), fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext i; rfl), fun m ↦ by ext i; cases i using Fin.cases <;> rfl⟩
      rw [← e.tsum_eq]; simp_rw [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ih (fun i ↦ g i.succ), ENNReal.tsum_mul_right]
  let e := (Fintype.equivFin ι).symm; let ePi : (Fin (Fintype.card ι) → ℤ) ≃ (ι → ℤ) := Equiv.piCongrLeft (fun _ : ι ↦ ℤ) e
  rw [← ePi.tsum_eq, show (fun m : Fin (Fintype.card ι) → ℤ ↦ ∏ i : ι, f i (ePi m i)) =
    fun m : Fin (Fintype.card ι) → ℤ ↦ ∏ j : Fin (Fintype.card ι), f (e j) (m j) by
      ext m; rw [← e.prod_comp]; exact Finset.prod_congr rfl fun j _ ↦ by simp [ePi, Equiv.piCongrLeft_apply_apply], hnat, ← e.prod_comp]

private lemma tsum_exp_neg_abs_int_lt_top_QTCU {θ : ℝ} (hθ : 0 < θ) :
    ∑' n : ℤ, ENNReal.ofReal (Real.exp (-θ * |(n : ℝ)|)) < ⊤ := by
  let e : Bool × ℕ ≃ ℤ :=
    { toFun := fun p ↦ if p.1 then Int.ofNat p.2 else Int.negSucc p.2
      invFun := fun | Int.ofNat k => (true, k) | Int.negSucc k => (false, k)
      left_inv := fun ⟨b, k⟩ ↦ by cases b <;> rfl
      right_inv := fun | Int.ofNat _ => rfl | Int.negSucc _ => rfl }
  rw [← e.tsum_eq, tsum_prod']; simp_rw [tsum_fintype, Fintype.sum_bool]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [show (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-θ * |(e (true, k) : ℝ)|))) = fun k : ℕ ↦ (ENNReal.ofReal (Real.exp (-θ))) ^ k by
      ext k; simp [e, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul, mul_comm θ],
      tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact Real.exp_lt_one_iff.mpr (by linarith)
  · have hsum : (fun k : ℕ ↦ ENNReal.ofReal (Real.exp (-θ * |(e (false, k) : ℝ)|))) ≤ fun k : ℕ ↦ (ENNReal.ofReal (Real.exp (-θ))) ^ k := fun k ↦ by
      change ENNReal.ofReal (Real.exp (-θ * |(e (false, k) : ℝ)|)) ≤ (ENNReal.ofReal (Real.exp (-θ))) ^ k
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]; refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hk : (k : ℝ) ≤ |(Int.negSucc k : ℝ)| := by
        rw [Int.cast_negSucc, abs_neg, abs_of_nonneg (by positivity)]; simp
      simpa [e] using show -θ * |(Int.negSucc k : ℝ)| ≤ (k : ℝ) * (-θ) by nlinarith
    exact (tsum_le_tsum hsum).trans_lt (by rw [tsum_geometric_lt_top, ENNReal.ofReal_lt_one]; exact Real.exp_lt_one_iff.mpr (by linarith))

/-- Summability of `∏_τ exp(-θ |log |u_{s τ}||)` over all relative norm-1 units `σ(u) * u = 1`. -/
theorem tsum_exp_neg_relNormOne_lt_top {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {θ : ℝ} (hθ : 0 < θ) :
    ∑' u : {u : (𝓞 (quadExtField F d))ˣ //
        quadExtGalAut F d ((u : 𝓞 (quadExtField F d)) : quadExtField F d) * ((u : 𝓞 (quadExtField F d)) : quadExtField F d) = 1},
      ENNReal.ofReal (∏ τ : InfinitePlace F,
        Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) ((u.1 : 𝓞 (quadExtField F d)) : quadExtField F d)|)|)) < ⊤ := by
  let F₀ := quadExtField F d; let σ := quadExtGalAut F d; let s := quadPlaceSection F d; let ePair := quadPlacePairEquiv F h2 hσ
  let U₁ := {u : (𝓞 F₀)ˣ // σ ((u : 𝓞 F₀) : F₀) * ((u : 𝓞 F₀) : F₀) = 1}
  let boxIdx (u : U₁) : InfinitePlace F → ℤ := fun τ ↦ ⌊Real.log (|realEmb (s τ) ((u.1 : 𝓞 F₀) : F₀)|)⌋
  have hS_fin : Set.Finite {x : F₀ | IsIntegral ℤ x ∧ ∀ w : InfinitePlace F₀, |realEmb w x| ≤ Real.exp 1} := by
    refine (NumberField.Embeddings.finite_of_norm_le F₀ ℂ (Real.exp 1)).subset fun x hx ↦ ⟨hx.1, fun ψ ↦ ?_⟩
    let w := InfinitePlace.mk ψ; rw [← InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal ψ)]
    change ‖w.embedding x‖ ≤ Real.exp 1
    rw [← show (realEmb w x : ℂ) = w.embedding x from InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal w) x,
      Complex.norm_real, Real.norm_eq_abs]; exact hx.2 w
  let B₀ := hS_fin.toFinset
  have hfiber_le (m : InfinitePlace F → ℤ) : Finite {u : U₁ // boxIdx u = m} ∧ Nat.card {u : U₁ // boxIdx u = m} ≤ B₀.card := by
    by_cases hne : Nonempty {u : U₁ // boxIdx u = m}
    · obtain ⟨u₀, hu₀⟩ := hne
      let f : {u : U₁ // boxIdx u = m} → B₀ := fun u ↦ ⟨(((u.1.1 * u₀.1⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) : F₀), by
        rw [Set.Finite.mem_toFinset]; refine ⟨(u.1.1 * u₀.1⁻¹ : (𝓞 F₀)ˣ).1.2, fun w ↦ ?_⟩
        let v : (𝓞 F₀)ˣ := u.1.1 * u₀.1⁻¹
        have hv_val : ((v : 𝓞 F₀) : F₀) = ((u.1.1 : 𝓞 F₀) : F₀) * (((u₀.1 : 𝓞 F₀) : F₀))⁻¹ := by
          change algebraMap (𝓞 F₀) F₀ (u.1.1.1 * (u₀.1⁻¹ : (𝓞 F₀)ˣ).1) = _; rw [map_mul, coe_inv_unit_QTCU F u₀.1]
        have hv_norm : σ ((v : 𝓞 F₀) : F₀) * ((v : 𝓞 F₀) : F₀) = 1 := by
          have ha : ((u.1.1 : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast u.1.1.ne_zero
          have hb : ((u₀.1 : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast u₀.1.ne_zero
          rw [hv_val, map_mul, map_inv₀]
          calc (σ ((u.1.1 : 𝓞 F₀) : F₀) * (σ ((u₀.1 : 𝓞 F₀) : F₀))⁻¹) * (((u.1.1 : 𝓞 F₀) : F₀) * (((u₀.1 : 𝓞 F₀) : F₀))⁻¹)
              = (σ ((u.1.1 : 𝓞 F₀) : F₀) * ((u.1.1 : 𝓞 F₀) : F₀)) * (σ ((u₀.1 : 𝓞 F₀) : F₀) * ((u₀.1 : 𝓞 F₀) : F₀))⁻¹ := by
                  field_simp [ha, hb, (map_ne_zero σ).mpr ha, (map_ne_zero σ).mpr hb]
            _ = 1 := by rw [u.1.2, u₀.2, inv_one, mul_one]
        have hlog_bd (τ : InfinitePlace F) : |Real.log (|realEmb (s τ) ((v : 𝓞 F₀) : F₀)|)| ≤ 1 := by
          have hu_ne : realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast u.1.1.ne_zero)
          have hu₀_ne : realEmb (s τ) ((u₀.1 : 𝓞 F₀) : F₀) ≠ 0 := (map_ne_zero _).mpr (by exact_mod_cast u₀.1.ne_zero)
          rw [hv_val, map_mul, map_inv₀, abs_mul, abs_inv, ← div_eq_mul_inv, Real.log_div (abs_pos.mpr hu_ne).ne' (abs_pos.mpr hu₀_ne).ne']
          have hm1 : (⌊Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)⌋ : ℝ) = (m τ : ℝ) := congrArg Int.cast (congrFun u.2 τ)
          have hm2 : (⌊Real.log (|realEmb (s τ) ((u₀.1 : 𝓞 F₀) : F₀)|)⌋ : ℝ) = (m τ : ℝ) := congrArg Int.cast (congrFun hu₀ τ)
          rw [abs_le]; constructor <;> linarith [Int.floor_le (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)),
            Int.lt_floor_add_one (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)),
            Int.floor_le (Real.log (|realEmb (s τ) ((u₀.1 : 𝓞 F₀) : F₀)|)), Int.lt_floor_add_one (Real.log (|realEmb (s τ) ((u₀.1 : 𝓞 F₀) : F₀)|))]
        obtain ⟨p, hp⟩ := ePair.surjective w; rcases p with τ | τ
        · rw [← hp]; change |realEmb (s τ) ((v : 𝓞 F₀) : F₀)| ≤ Real.exp 1
          rw [← Real.exp_log (abs_pos.mpr ((map_ne_zero _).mpr (by exact_mod_cast v.ne_zero)))]
          exact Real.exp_le_exp.mpr (abs_le.mp (hlog_bd τ)).2
        · rw [← hp]; change |realEmb (quadSigmaInfPlace F d (s τ)) ((v : 𝓞 F₀) : F₀)| ≤ Real.exp 1
          have hmul1 : |realEmb (quadSigmaInfPlace F d (s τ)) ((v : 𝓞 F₀) : F₀)| * |realEmb (s τ) ((v : 𝓞 F₀) : F₀)| = 1 := by
            rw [← abs_mul, realEmb_sigma_QTCU F (s τ), ← map_mul, hv_norm, map_one, abs_one]
          rw [eq_inv_of_mul_eq_one_left hmul1, ← Real.exp_log (abs_pos.mpr ((map_ne_zero _).mpr (by exact_mod_cast v.ne_zero))), ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hlog_bd τ)).1])⟩
      have hf_inj : Function.Injective f := fun u₁ u₂ heq ↦ Subtype.ext (Subtype.ext (mul_right_cancel
        (Units.val_injective (RingOfIntegers.coe_injective (congrArg (fun p : B₀ ↦ (p : F₀)) heq)))))
      have hfin := Finite.of_injective f hf_inj; let _ : Fintype {u : U₁ // boxIdx u = m} := Fintype.ofFinite _
      exact ⟨hfin, by simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective f hf_inj⟩
    · rw [not_nonempty_iff] at hne; exact ⟨inferInstance, by simp⟩
  let g := Fintype.card (InfinitePlace F)
  have hterm_le (m : InfinitePlace F → ℤ) (u : {u : U₁ // boxIdx u = m}) :
      ENNReal.ofReal (∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)|)) ≤
      ENNReal.ofReal (Real.exp (g * θ)) * ∏ τ : InfinitePlace F, ENNReal.ofReal (Real.exp (-θ * |(m τ : ℝ)|)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfac (τ : InfinitePlace F) : Real.exp (-θ * |Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)|) ≤ Real.exp θ * Real.exp (-θ * |(m τ : ℝ)|) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hm : (⌊Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)⌋ : ℝ) = (m τ : ℝ) := congrArg Int.cast (congrFun u.2 τ)
      have habs : |(m τ : ℝ)| ≤ |Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)| + 1 := by
        rw [abs_le]; constructor <;> linarith [Int.floor_le (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)),
          Int.lt_floor_add_one (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)),
          neg_le_abs (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)), le_abs_self (Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|))]
      nlinarith
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun τ _ ↦ hfac τ).trans_eq
      (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul])
  let eSig : (Σ m : InfinitePlace F → ℤ, {u : U₁ // boxIdx u = m}) ≃ U₁ := Equiv.sigmaFiberEquiv boxIdx
  calc ∑' u : U₁, ENNReal.ofReal (∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) ((u.1 : 𝓞 F₀) : F₀)|)|))
      = ∑' m : InfinitePlace F → ℤ, ∑' u : {u : U₁ // boxIdx u = m}, ENNReal.ofReal (∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) ((u.1.1 : 𝓞 F₀) : F₀)|)|)) := by
        rw [← eSig.tsum_eq, tsum_sigma']; simp only [eSig, Equiv.sigmaFiberEquiv_apply]
    _ ≤ ∑' m : InfinitePlace F → ℤ, (B₀.card : ℝ≥0∞) * (ENNReal.ofReal (Real.exp (g * θ)) * ∏ τ : InfinitePlace F, ENNReal.ofReal (Real.exp (-θ * |(m τ : ℝ)|))) := by
        refine tsum_le_tsum fun m ↦ ?_; obtain ⟨hfin, hle⟩ := hfiber_le m; let _ : Fintype {u : U₁ // boxIdx u = m} := Fintype.ofFinite _
        refine (tsum_le_tsum fun u ↦ hterm_le m u).trans ?_; rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]; gcongr
    _ = (B₀.card : ℝ≥0∞) * ENNReal.ofReal (Real.exp (g * θ)) * ∏ τ : InfinitePlace F, ∑' n : ℤ, ENNReal.ofReal (Real.exp (-θ * |(n : ℝ)|)) := by
        simp_rw [ENNReal.tsum_mul_left]; rw [tsum_pi_prod_QTCU (f := fun _ (n : ℤ) ↦ ENNReal.ofReal (Real.exp (-θ * |(n : ℝ)|))), ← mul_assoc]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top) (ENNReal.prod_lt_top fun _ _ ↦ tsum_exp_neg_abs_int_lt_top_QTCU hθ)

/-- Summability of `|N(x)|^{-(1+δ)} ∏_τ exp(-θ |log(|x_{s τ}|/|x_{σ s τ}|)|)` over nonzero
elements of `(1/N₀) 𝓞_{F₀}` balanced in `|x_{s τ} x_{σ s τ}|`. -/
theorem tsum_quadTwisted_c_lt_top {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]
    (h2 : Module.finrank F (quadExtField F d) = 2) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0) {c_bal_F δ θ : ℝ} (hc : 0 < c_bal_F) (hδ : 0 < δ) (hθ : 0 < θ) :
    ∑' x : {x : quadExtField F d // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : quadExtField F d) * x) ∧
        ∀ τ : InfinitePlace F, |realEmb (quadPlaceSection F d τ) x * realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) x| ≤
          c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))},
      ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-(1 + δ)) *
        ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (quadPlaceSection F d τ) x.1| /
          |realEmb (quadSigmaInfPlace F d (quadPlaceSection F d τ)) x.1|)|)) < ⊤ := by
  let F₀ := quadExtField F d; let σ := quadExtGalAut F d; let s := quadPlaceSection F d; let σ_inf := quadSigmaInfPlace F d
  let ePair := quadPlacePairEquiv F h2 hσ; let g := Fintype.card (InfinitePlace F); let g₀ := Fintype.card (InfinitePlace F₀)
  have hg₀_eq : g₀ = 2 * g := by dsimp [g₀, g]; rw [← Fintype.card_congr ePair, Fintype.card_sum, two_mul]
  obtain ⟨M, _, hfund⟩ := exists_relNormOne_compact_fundDomain F (d := d) (N₂ := 1) one_pos h2 hσ
  let c_bal₀ : ℝ := Real.sqrt (c_bal_F * Real.exp M)
  have hc_bal₀_pos : 0 < c_bal₀ := Real.sqrt_pos.mpr (mul_pos hc (Real.exp_pos M))
  let BalancedCF := {x : F₀ // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F₀) * x) ∧
    ∀ τ : InfinitePlace F, |realEmb (s τ) x * realEmb (σ_inf (s τ)) x| ≤ c_bal_F * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (g : ℝ))}
  let BalancedF₀ := {x : F₀ // x ≠ 0 ∧ IsIntegral ℤ ((N₀ : F₀) * x) ∧
    ∀ w : InfinitePlace F₀, |realEmb w x| ≤ c_bal₀ * |(Algebra.norm ℚ x : ℝ)| ^ (1 / (g₀ : ℝ))}
  let U₁ := {u : (𝓞 F₀)ˣ // σ ((u : 𝓞 F₀) : F₀) * ((u : 𝓞 F₀) : F₀) = 1}
  let rOf (x : BalancedCF) : InfinitePlace F → ℝ := fun τ ↦ Real.log (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|)
  choose ux hux_mem hux_box using fun x : BalancedCF ↦ hfund (rOf x)
  let x₀Of (x : BalancedCF) : BalancedF₀ :=
    ⟨((ux x : 𝓞 F₀) : F₀) * x.1, by
      have hu_ne : ((ux x : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast (ux x).ne_zero
      have hnorm_eq : |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| = |(Algebra.norm ℚ x.1 : ℝ)| := by
        rw [map_mul, Rat.cast_mul, abs_mul, abs_norm_unit_QTCU F (ux x), one_mul]
      refine ⟨mul_ne_zero hu_ne x.2.1,
        (show (N₀ : F₀) * (((ux x : 𝓞 F₀) : F₀) * x.1) = ((ux x : 𝓞 F₀) : F₀) * ((N₀ : F₀) * x.1) by ring) ▸
          (RingOfIntegers.isIntegral_coe _).mul x.2.2.1, fun w ↦ ?_⟩
      have hprod_bd (τ : InfinitePlace F) :
          |realEmb (s τ) (((ux x : 𝓞 F₀) : F₀) * x.1) * realEmb (σ_inf (s τ)) (((ux x : 𝓞 F₀) : F₀) * x.1)| ≤
          c_bal_F * |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g : ℝ)) := by
        have hu_prod : realEmb (s τ) ((ux x : 𝓞 F₀) : F₀) * realEmb (σ_inf (s τ)) ((ux x : 𝓞 F₀) : F₀) = 1 := by
          rw [realEmb_sigma_QTCU F (s τ), mul_comm, ← map_mul, (hux_mem x).2.2, map_one]
        rw [map_mul, map_mul, show realEmb (s τ) ((ux x : 𝓞 F₀) : F₀) * realEmb (s τ) x.1 *
            (realEmb (σ_inf (s τ)) ((ux x : 𝓞 F₀) : F₀) * realEmb (σ_inf (s τ)) x.1) =
            (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀) * realEmb (σ_inf (s τ)) ((ux x : 𝓞 F₀) : F₀)) *
              (realEmb (s τ) x.1 * realEmb (σ_inf (s τ)) x.1) by ring, hu_prod, one_mul, hnorm_eq]
        exact x.2.2.2 τ
      have hlog_bd (τ : InfinitePlace F) : Real.log (|realEmb (s τ) (((ux x : 𝓞 F₀) : F₀) * x.1)| / |realEmb (σ_inf (s τ)) (((ux x : 𝓞 F₀) : F₀) * x.1)|) ∈ Set.Icc (-M) M := by
        have hu_s_pos := (hux_mem x).1 (s τ); have hu_σ_pos := (hux_mem x).1 (σ_inf (s τ))
        have hu_inv : realEmb (σ_inf (s τ)) ((ux x : 𝓞 F₀) : F₀) = (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))⁻¹ :=
          eq_inv_of_mul_eq_one_left (by rw [realEmb_sigma_QTCU F (s τ), ← map_mul, (hux_mem x).2.2, map_one])
        rw [show |realEmb (s τ) (((ux x : 𝓞 F₀) : F₀) * x.1)| / |realEmb (σ_inf (s τ)) (((ux x : 𝓞 F₀) : F₀) * x.1)| =
            (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀)) ^ 2 * (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|) by
          rw [map_mul, map_mul, abs_mul, abs_mul, abs_of_pos hu_s_pos, abs_of_pos hu_σ_pos, hu_inv]; field_simp [hu_s_pos.ne'],
          Real.log_mul (sq_pos_of_pos hu_s_pos).ne' (div_ne_zero (abs_pos.mpr ((map_ne_zero _).mpr x.2.1)).ne' (abs_pos.mpr ((map_ne_zero _).mpr x.2.1)).ne'),
          Real.log_pow, Nat.cast_ofNat, add_comm]; exact hux_box x τ
      have hrpow_sqrt : Real.sqrt (|(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g : ℝ))) = |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g₀ : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg _)]; congr 1; rw [hg₀_eq, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [show c_bal₀ * |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g₀ : ℝ)) =
          Real.sqrt (c_bal_F * |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g : ℝ)) * Real.exp M) by
        dsimp [c_bal₀]; rw [mul_right_comm c_bal_F _ (Real.exp M), Real.sqrt_mul (mul_pos hc (Real.exp_pos M)).le, hrpow_sqrt]]
      refine Real.abs_le_sqrt ?_
      have hpair_sq (a b : F₀ →+* ℝ) (hb : b (((ux x : 𝓞 F₀) : F₀) * x.1) ≠ 0)
          (hab : |a (((ux x : 𝓞 F₀) : F₀) * x.1) * b (((ux x : 𝓞 F₀) : F₀) * x.1)| ≤ c_bal_F * |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g : ℝ)))
          (hrat_le : |a (((ux x : 𝓞 F₀) : F₀) * x.1)| / |b (((ux x : 𝓞 F₀) : F₀) * x.1)| ≤ Real.exp M) :
          (a (((ux x : 𝓞 F₀) : F₀) * x.1)) ^ 2 ≤ c_bal_F * |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| ^ (1 / (g : ℝ)) * Real.exp M := by
        rw [← sq_abs, show |a (((ux x : 𝓞 F₀) : F₀) * x.1)| ^ 2 = |a (((ux x : 𝓞 F₀) : F₀) * x.1) * b (((ux x : 𝓞 F₀) : F₀) * x.1)| *
          (|a (((ux x : 𝓞 F₀) : F₀) * x.1)| / |b (((ux x : 𝓞 F₀) : F₀) * x.1)|) by rw [abs_mul]; field_simp [(abs_pos.mpr hb).ne']]
        exact mul_le_mul hab hrat_le (by positivity) (by positivity)
      have hne0 : (((ux x : 𝓞 F₀) : F₀) * x.1) ≠ 0 := mul_ne_zero hu_ne x.2.1
      obtain ⟨p, hp⟩ := ePair.surjective w; rcases p with τ | τ
      · rw [← hp]; refine hpair_sq (realEmb (s τ)) (realEmb (σ_inf (s τ))) ((map_ne_zero _).mpr hne0) (hprod_bd τ) ?_
        rw [← Real.exp_log (div_pos (abs_pos.mpr ((map_ne_zero _).mpr hne0)) (abs_pos.mpr ((map_ne_zero _).mpr hne0)))]; exact Real.exp_le_exp.mpr (hlog_bd τ).2
      · rw [← hp]; refine hpair_sq (realEmb (σ_inf (s τ))) (realEmb (s τ)) ((map_ne_zero _).mpr hne0) (by rw [mul_comm]; exact hprod_bd τ) ?_
        rw [← Real.exp_log (div_pos (abs_pos.mpr ((map_ne_zero _).mpr hne0)) (abs_pos.mpr ((map_ne_zero _).mpr hne0))), ← inv_div, Real.log_inv]; exact Real.exp_le_exp.mpr (by linarith [(hlog_bd τ).1])⟩
  let uInvOf (x : BalancedCF) : U₁ := ⟨(ux x)⁻¹, ((RelNormOneUnits F d 1).inv_mem (hux_mem x)).2.2⟩
  let Φ : BalancedCF → BalancedF₀ × U₁ := fun x ↦ (x₀Of x, uInvOf x)
  have hΦ_inj : Function.Injective Φ := fun x₁ x₂ heq ↦ by
    have hx₀ : (x₀Of x₁ : F₀) = (x₀Of x₂ : F₀) := congrArg (fun p : BalancedF₀ × U₁ ↦ p.1.1) heq
    have hu' : ux x₁ = ux x₂ := inv_injective (congrArg (fun p : BalancedF₀ × U₁ ↦ p.2.1) heq)
    have hne : ((ux x₁ : 𝓞 F₀) : F₀) ≠ 0 := by exact_mod_cast (ux x₁).ne_zero
    exact Subtype.ext (mul_left_cancel₀ hne (by simpa [x₀Of, hu'] using hx₀))
  let f₀ (x₀ : BalancedF₀) : ℝ≥0∞ := ENNReal.ofReal (|(Algebra.norm ℚ x₀.1 : ℝ)| ^ (-(1 + δ)))
  let g₁ (u : U₁) : ℝ≥0∞ := ENNReal.ofReal (∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) ((u.1 : 𝓞 F₀) : F₀)|)|))
  have hterm_le (x : BalancedCF) :
      ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-(1 + δ)) * ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|)|)) ≤
      ENNReal.ofReal (Real.exp (g * θ * M)) * (f₀ (x₀Of x) * g₁ (uInvOf x)) := by
    have hnorm_eq : |(Algebra.norm ℚ (x₀Of x).1 : ℝ)| = |(Algebra.norm ℚ x.1 : ℝ)| := by
      change |(Algebra.norm ℚ (((ux x : 𝓞 F₀) : F₀) * x.1) : ℝ)| = _; rw [map_mul, Rat.cast_mul, abs_mul, abs_norm_unit_QTCU F (ux x), one_mul]
    dsimp [f₀, g₁]; rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), ← ENNReal.ofReal_mul (Real.exp_pos _).le, hnorm_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hprod_le : ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|)|) ≤
        Real.exp (g * θ * M) * ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) (((uInvOf x).1 : 𝓞 F₀) : F₀)|)|) := by
      have hfac (τ : InfinitePlace F) : Real.exp (-θ * |Real.log (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|)|) ≤
          Real.exp (θ * M) * Real.exp (-θ * |Real.log (|realEmb (s τ) (((uInvOf x).1 : 𝓞 F₀) : F₀)|)|) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hu_s_pos : 0 < realEmb (s τ) ((ux x : 𝓞 F₀) : F₀) := (hux_mem x).1 (s τ); have hbox := hux_box x τ
        have hlog_u : |Real.log (|realEmb (s τ) (((uInvOf x).1 : 𝓞 F₀) : F₀)|)| = |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| := by
          change |Real.log (|realEmb (s τ) (algebraMap (𝓞 F₀) F₀ ((ux x)⁻¹ : (𝓞 F₀)ˣ).1)|)| = _
          rw [coe_inv_unit_QTCU F (ux x), map_inv₀, abs_inv, abs_of_pos hu_s_pos, Real.log_inv, abs_neg]
        have htri : 2 * |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| ≤ |rOf x τ| + M := by
          rw [show 2 * |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| = |2 * Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)], abs_le]
          constructor <;> linarith [hbox.1, hbox.2, neg_le_abs (rOf x τ), le_abs_self (rOf x τ)]
        rw [hlog_u]; have h1 : |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| ≤ 2 * |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))| := by linarith [abs_nonneg (Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀)))]
        change -θ * |rOf x τ| ≤ θ * M + -θ * |Real.log (realEmb (s τ) ((ux x : 𝓞 F₀) : F₀))|; nlinarith
      exact (Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun τ _ ↦ hfac τ).trans_eq
        (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]; congr 2; dsimp [g]; ring)
    exact (mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg (abs_nonneg _) _)).trans_eq (by ring)
  calc ∑' x : BalancedCF, ENNReal.ofReal (|(Algebra.norm ℚ x.1 : ℝ)| ^ (-(1 + δ)) * ∏ τ : InfinitePlace F, Real.exp (-θ * |Real.log (|realEmb (s τ) x.1| / |realEmb (σ_inf (s τ)) x.1|)|))
      ≤ ∑' x : BalancedCF, ENNReal.ofReal (Real.exp (g * θ * M)) * (f₀ (x₀Of x) * g₁ (uInvOf x)) := tsum_le_tsum hterm_le
    _ = ENNReal.ofReal (Real.exp (g * θ * M)) * ∑' x : BalancedCF, (f₀ (Φ x).1 * g₁ (Φ x).2) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal (Real.exp (g * θ * M)) * ∑' p : BalancedF₀ × U₁, (f₀ p.1 * g₁ p.2) := by gcongr; exact tsum_comp_le_tsum_of_injective hΦ_inj (fun p ↦ f₀ p.1 * g₁ p.2)
    _ = ENNReal.ofReal (Real.exp (g * θ * M)) * ((∑' x₀ : BalancedF₀, f₀ x₀) * (∑' u : U₁, g₁ u)) := by rw [tsum_prod']; simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (tsum_balanced_norm_rpow_lt_top (F := F₀) N₀ hN₀ hc_bal₀_pos (by linarith)) (tsum_exp_neg_relNormOne_lt_top F h2 hσ hθ))

end Lib.HilbertGalois
