module

public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCoordBridge
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoissonBase
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDoublePoisson
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# Double-Poisson `q`-Series and `(σ_ℂ, δ_b)` Reciprocity (`ThetaWeylBase`)

1. `e21ThetaQSeries` & `isConvergentQSeries_e21ThetaQSeries`: convergent `q`-series expansion of
   `(∏ w, (c_w τ_w + 1) ^ (1/2))⁻¹ * rmThetaAb e n a b (E21 c • τ)` via `rmThetaAb_e21_doublePoisson`.
2. `e21ThetaQSeries_gal_shift`: exact `(σ_ℂ, δ_b)` shift formula matching `galPhaseUnit` across
   all `ExtIndex` components.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DoublePoissonQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Quadratic exponent `(n / 2) * e * (m + x₀ / M_W)^2` in the double-Poisson expansion. -/
def quadE21 (e : F) (n M_W : ℕ) (m : 𝓞 F)
    (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) : F :=
  (n : F) / 2 * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) ^ 2

/-- Coefficient at `(m, x₀)` in the double-Poisson `q`-series expansion of `rmThetaAb e n a b (E21 c • τ)`. -/
def coeffE21Term (e : F) (n M_W : ℕ) (a b c : F) (m : 𝓞 F)
    (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : ℂ :=
  C_e21 e n M_W a b c x₀ *
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((n : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b)) : ℂ))

lemma finite_quadE21_fiber {e : F} (he : NumberField.IsTotallyPositive e) {n M_W : ℕ}
    (hn : n ≠ 0) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) (ν : F) :
    {m : 𝓞 F | quadE21 e n M_W m x₀ = ν}.Finite := by
  by_cases hne : Set.Nonempty {m : 𝓞 F | quadE21 e n M_W m x₀ = ν}
  · obtain ⟨m₀, hm₀⟩ := hne
    have hcoeff : (n : F) / 2 * e ≠ 0 := mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hn) two_ne_zero)
      (ne_zero_of_isTotallyPositive he)
    let cx : F := (Quotient.out x₀ : 𝓞 F) / (M_W : F)
    refine ((({(m₀ : F), -((m₀ : F) + 2 * cx)} : Set F).toFinite).preimage
      Subtype.coe_injective.injOn).subset fun m hm ↦ ?_
    have hsq : ((m : F) + cx) ^ 2 = ((m₀ : F) + cx) ^ 2 :=
      mul_left_cancel₀ hcoeff ((hm : quadE21 e n M_W m x₀ = ν).trans hm₀.symm)
    rw [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · left; linear_combination h
    · right; linear_combination h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

/-- Double-Poisson `q`-series of `(∏ w, (c_w τ_w + 1)^(1/2))⁻¹ * rmThetaAb e n a b (E21 c • τ)`. -/
def e21ThetaQSeries (e : F) (he : NumberField.IsTotallyPositive e) (n M_W : ℕ) (hn : n ≠ 0)
    (a b c : F) (M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] : FormalQSeries F M_L ℂ where
  coeff ν := ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) *
    ∑ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)},
      ∑ m ∈ (finite_quadE21_fiber he hn x₀ ν.1).toFinset, coeffE21Term e n M_W a b c m x₀

private lemma coeff_constHom_mul_q {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (r : ℂ)
    (f : FormalQSeries F M ℂ) (ν : PosSupport M) :
    (FormalQSeries.constHom r * f).coeff ν = r * f.coeff ν := by
  change ∑ p ∈ posPairs M ν, (if p.1 = PosSupport.zero M then r else 0) * f.coeff p.2 = r * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν) (fun p hp hne ↦ if h0 : p.1 = PosSupport.zero M then
      absurd (Prod.ext h0 (Subtype.ext (by
        have h := FormalQSeries.mem_posPairs.mp hp
        change p.2.1 = ν.1; rw [congrArg Subtype.val h0] at h
        change (0 : F) + p.2.1 = ν.1 at h; rw [zero_add] at h; exact h))) hne
    else by simp [h0]) (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (zero_add _)) h)]; simp

lemma isConvergentQSeries_e21ThetaQSeries {e : F} (he : NumberField.IsTotallyPositive e)
    {n M₀ M_W : ℕ} (hn : n ≠ 0) (hM0 : 0 < M₀) (hMW : 0 < M_W) {a b c : F}
    {M_L : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hm_le : ∀ x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}, ∀ m : 𝓞 F,
      quadE21 e n M_W m x₀ ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * ((n : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M₀ : 𝓞 F)})]
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    IsConvergentQSeries (e21ThetaQSeries e he n M_W hn a b c M_L)
      (fun τ ↦ (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ))⁻¹ *
        rmThetaAb e n a b (E21 c • τ)) := by
  intro τ
  have hpois := rmThetaAb_e21_doublePoisson he hn hM0 hMW a b c hb_M0 hc1 hc_cross_b ha_MW τ
  have hprod_ne : (∏ w : InfinitePlace F, ((realEmb w c : ℂ) * (τ w : ℂ) + 1) ^ (1 / 2 : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ h ↦ by
      have hd := UpperHalfPlane.denom_ne_zero (toGLReal w (E21 c)) (τ w)
      simp only [toGLReal, UpperHalfPlane.denom, E21_coe, Matrix.GeneralLinearGroup.map_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Complex.ofReal_one] at hd
      rw [Complex.cpow_eq_zero_iff] at h; exact hd h.1
  let q_x₀ (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) : FormalQSeries F M_L ℂ :=
    ⟨fun ν ↦ ∑ m ∈ (finite_quadE21_fiber he hn x₀ ν.1).toFinset, coeffE21Term e n M_W a b c m x₀⟩
  have hconv_x₀ (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) :
      IsConvergentQSeries (q_x₀ x₀)
        (fun τ' ↦ C_e21 e n M_W a b c x₀ *
          rmThetaAb e n ((Quotient.out x₀ : 𝓞 F) / (M_W : F)) (-b) τ') := by
    intro τ'
    have hsplit (m : 𝓞 F) :
        coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ' =
          C_e21 e n M_W a b c x₀ *
            rmThetaTerm e n τ' ((Quotient.out x₀ : 𝓞 F) / (M_W : F))
              (fun w ↦ (realEmb w (-b) : ℂ)) m := by
      dsimp only [coeffE21Term]; rw [mul_assoc]; congr 1
      simp only [rmThetaTerm, eF, quadE21, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_div,
        Complex.ofReal_natCast, Complex.ofReal_pow, Complex.ofReal_ofNat,
        map_mul, map_div₀, map_add, map_pow, map_natCast, map_neg, map_ofNat]
      rw [← Complex.exp_add]; congr 1
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; ring
    have hnorm : Summable (fun m : 𝓞 F ↦
        ‖coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ'‖) :=
      ((summable_rmThetaTerm he hn τ' _ _).norm.mul_left ‖C_e21 e n M_W a b c x₀‖).congr
        fun m ↦ by rw [hsplit m, norm_mul]
    have hhas : HasSum (fun m : 𝓞 F ↦ coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ')
        (C_e21 e n M_W a b c x₀ * rmThetaAb e n ((Quotient.out x₀ : 𝓞 F) / (M_W : F)) (-b) τ') :=
      ((summable_rmThetaTerm he hn τ' _ _).hasSum.mul_left _).congr_fun fun m ↦ hsplit m
    let proj : 𝓞 F → PosSupport M_L := fun m ↦ ⟨quadE21 e n M_W m x₀,
      hm_le x₀ m, by
        by_cases hz : ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) = 0
        · left; simp [quadE21, hz]
        · right
          refine NumberField.isTotallyPositive_iff.mpr fun w _ ↦ ?_
          have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          have hew : 0 < realEmb w e :=
            NumberField.isTotallyPositive_iff.mp he w (NumberField.IsTotallyReal.isReal w)
          have hnz : realEmb w ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) ≠ 0 :=
            mt (map_eq_zero (realEmb w)).mp hz
          change 0 < realEmb w ((n : F) / 2 * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) ^ 2)
          simp only [map_mul, map_div₀, map_pow, map_natCast, map_ofNat]
          exact mul_pos (mul_pos (div_pos hn0 two_pos) hew) (sq_pos_iff.mpr hnz)⟩
    let fibFintype (ν : PosSupport M_L) : Fintype {m // proj m = ν} :=
      ((finite_quadE21_fiber he hn x₀ ν.1).subset (t := {m : 𝓞 F | proj m = ν})
        fun _ hm ↦ congrArg Subtype.val hm).fintype
    have hfib_coe (ν : PosSupport M_L) :
        ∑ m : {m // proj m = ν}, coeffE21Term e n M_W a b c m.1 x₀ * eF (quadE21 e n M_W m.1 x₀) τ' =
          (q_x₀ x₀).coeff ν * eF ν.1 τ' := by
      let : Fintype {m // proj m = ν} := fibFintype ν
      let e_f : {m // proj m = ν} ≃ (finite_quadE21_fiber he hn x₀ ν.1).toFinset :=
        ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩,
         fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Fintype.sum_equiv e_f
          (fun m : {m // proj m = ν} ↦ coeffE21Term e n M_W a b c (m : 𝓞 F) x₀ *
            eF (quadE21 e n M_W (m : 𝓞 F) x₀) τ')
          (fun y : (finite_quadE21_fiber he hn x₀ ν.1).toFinset ↦ coeffE21Term e n M_W a b c (y : 𝓞 F) x₀ *
            eF (quadE21 e n M_W (y : 𝓞 F) x₀) τ')
          (fun _ ↦ rfl),
        Finset.sum_coe_sort _ (fun m ↦ coeffE21Term e n M_W a b c m x₀ * eF (quadE21 e n M_W m x₀) τ')]
      dsimp only [q_x₀]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [show quadE21 e n M_W m x₀ = ν.1 from (Set.Finite.mem_toFinset _).mp hm]
    have hsum_norm : Summable (fun ν : PosSupport M_L ↦ ‖(q_x₀ x₀).coeff ν * eF ν.1 τ'‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_)
        ((Equiv.sigmaFiberEquiv proj).summable_iff.mpr hnorm).sigma
      let : Fintype {m // proj m = ν} := fibFintype ν; rw [← hfib_coe ν]
      exact (norm_sum_le _ _).trans_eq (tsum_fintype _).symm
    refine ⟨hsum_norm, ((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hhas).sigma fun ν ↦ ?_⟩
    let : Fintype {m // proj m = ν} := fibFintype ν; rw [← hfib_coe ν]; exact hasSum_fintype _
  have hS := hasSum_formalQSeries_mul
    (isConvergentQSeries_constHom (M := M_L) ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)))
    (isConvergentQSeries_sum Finset.univ (fun x₀ _ ↦ hconv_x₀ x₀))
  have hser_eq : e21ThetaQSeries e he n M_W hn a b c M_L =
      FormalQSeries.constHom ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) * ∑ x₀, q_x₀ x₀ := by
    ext ν; change ((M_W : ℂ)⁻¹ ^ Fintype.card (InfinitePlace F)) * ∑ x₀, (q_x₀ x₀).coeff ν = _
    have hsum_coeff : ∀ s : Finset (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}),
        (∑ x₀ ∈ s, q_x₀ x₀).coeff ν = ∑ x₀ ∈ s, (q_x₀ x₀).coeff ν := fun s ↦ by
      induction s using Finset.induction with
      | empty => rfl
      | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg (_ + ·) ih
    rw [coeff_constHom_mul_q, hsum_coeff]
  rw [hser_eq]; obtain ⟨hs, hh⟩ := hS τ
  refine ⟨hs, ?_⟩
  convert hh using 1; dsimp only
  rw [hpois, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hprod_ne, one_mul]

private lemma c_e21_summand_invariant {e : F} (he0 : e ≠ 0) {n M_W : ℕ} (hn : n ≠ 0) (hMW : 0 < M_W)
    (a b c : F) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})
    (hc1 : (M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_b : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (r₁ r₂ : dualOneZ F) (ξ : dualOneZ F) (hr : (r₁ : F) = (r₂ : F) + (M_W : F) * (ξ : F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w ((r₁ : F) - (n : F) * e * b) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
          2 * (realEmb w (r₁ : F) : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w (r₁ : F) : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w ((r₂ : F) - (n : F) * e * b) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
          2 * (realEmb w (r₂ : F) : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w (r₂ : F) : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) := by
  have h1m : (-1 : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * ((ξ : F) * (ξ : F))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hc1 ξ.2) ξ.2
    change (M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1 * (ξ : F) * (ξ : F) ∈
        ((FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) at hm
    rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), one_mul, mul_one,
      mul_assoc ((M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹)] at hm
    exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hm
  have h2m : (-1 : 𝓞 F) • (((r₂ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul (hc_cross_b r₂) ξ.2
    change ((r₂ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹) *
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) at hm
    rw [mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), one_mul] at hm
    exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hm
  have h3m : (M_W : F) * a * (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul ha_MW ξ.2; rwa [one_mul] at hm
  have h4m : ((Quotient.out x₀ : 𝓞 F) : F) * (ξ : F) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← Algebra.smul_def]
    exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ ξ.2
  have hcross : (-1 : 𝓞 F) • ((M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * ((ξ : F) * (ξ : F))) +
      (-1 : 𝓞 F) • (((r₂ : F) - (n : F) * e * b) * (M_W : F) * c * ((n : F) * e)⁻¹ * (ξ : F)) +
      (M_W : F) * a * (ξ : F) + ((Quotient.out x₀ : 𝓞 F) : F) * (ξ : F) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ h1m h2m) h3m) h4m
  conv_rhs => rw [← mul_one (Complex.exp _), ← exp_pi_I_two_trace_one hcross, ← Complex.exp_add]
  congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hew : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
  have hnC : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hMWC : (M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  rw [hr]; simp only [Algebra.smul_def, map_add, map_sub, map_neg, map_one, map_mul, map_div₀,
    map_pow, map_natCast, map_ofNat, map_inv₀, Complex.ofReal_add, Complex.ofReal_sub,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat, Complex.ofReal_inv]
  field_simp [hew, hnC, hMWC]; ring

lemma C_e21_gal_shift {σ_ℂ : ℂ ≃+* ℂ} {D c_σ : ℕ} (hD : 0 < D) (hEven : Even D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    (hcop : Nat.Coprime c_σ D)
    {e : F} (he0 : e ≠ 0) {n M_W : ℕ} (hn : n ≠ 0) (hMW : 0 < M_W) (hMW_D : M_W ∣ (D / 2))
    {a b b_σ δ_b c : F} (hbσ : b_σ = (c_σ : F) * b + δ_b)
    (hδb : (n : F) * e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hc1 : (M_W : F) ^ 2 * c * (2 * (n : F) * e)⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hc_cross_bσ : ∀ r₀ : dualOneZ F,
      ((r₀ : F) - (n : F) * e * b_σ) * (M_W : F) * c * ((n : F) * e)⁻¹ ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹)
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    σ_ℂ (C_e21 e n M_W a b ((c_σ : F) * c) x₀) =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * a * δ_b) : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w ((n : F) * e * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * δ_b) : ℂ)) *
      C_e21 e n M_W a b_σ c x₀ := by
  dsimp only [C_e21]; rw [map_sum, Finset.mul_sum]
  let Q_r := dualOneZ F ⧸ dualOneMulSubmod F M_W
  let mkQ : dualOneZ F →+ Q_r := (Submodule.mkQ (dualOneMulSubmod F M_W)).toAddMonoidHom
  let δ_r : dualOneZ F := ⟨(n : F) * e * δ_b, hδb⟩
  have hc_pos : 0 < c_σ := Nat.pos_of_ne_zero fun h ↦ by
    have hD1 : D = 1 := by simpa [h] using hcop
    exact absurd (hD1 ▸ hEven) (by decide)
  have hcopW : Nat.Coprime c_σ M_W :=
    hcop.coprime_dvd_right (dvd_trans hMW_D (Nat.div_dvd_of_dvd (even_iff_two_dvd.mp hEven)))
  have : NeZero M_W := ⟨hMW.ne'⟩
  let d_W : ℕ := if M_W = 1 then 1 else ((ZMod.unitOfCoprime c_σ hcopW)⁻¹ : (ZMod M_W)ˣ).val.val
  have hcdW : ∃ q : ℕ, c_σ * d_W = 1 + M_W * q := by
    by_cases hM1 : M_W = 1
    · exact ⟨c_σ - 1, by simp only [d_W, hM1, ↓reduceIte]; have := hc_pos; omega⟩
    · have : Nontrivial (ZMod M_W) := ZMod.nontrivial_iff.mpr hM1
      have hd0 : 0 < d_W := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        have hnz : ((d_W : ℕ) : ZMod M_W) ≠ 0 := by
          simp only [d_W, hM1, ↓reduceIte, ZMod.natCast_val, ZMod.cast_id', id_eq]; exact Units.ne_zero _
        exact hnz (by simp [h0])
      have hmd := (ZMod.natCast_eq_natCast_iff (c_σ * d_W) 1 M_W).mp (by
        simp only [d_W, hM1, ↓reduceIte]; push_cast; simp)
      have h1le : 1 ≤ c_σ * d_W := Nat.mul_pos hc_pos hd0
      obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' h1le).mp hmd.symm
      exact ⟨q, by omega⟩
  let fwd : Q_r → Q_r := fun r ↦ (c_σ : ℤ) • r + mkQ δ_r
  let bwd : Q_r → Q_r := fun r ↦ (d_W : ℤ) • (r - mkQ δ_r)
  have hcancel_Q (r : Q_r) : (c_σ : ℤ) • ((d_W : ℤ) • r) = r := by
    obtain ⟨q, hq⟩ := hcdW; obtain ⟨x, rfl⟩ := Quotient.exists_rep r
    rw [← mul_zsmul]; refine (Submodule.Quotient.eq (dualOneMulSubmod F M_W)).mpr ⟨(q : ℤ) • x, ?_⟩
    apply Subtype.ext
    change ((M_W : ℤ) • ((q : ℤ) • x) : dualOneZ F).1 = (((c_σ * d_W : ℤ) • x - x : dualOneZ F)).1
    simp only [SetLike.val_smul, zsmul_eq_mul, Submodule.coe_sub]
    have hcdZ : (c_σ : ℤ) * (d_W : ℤ) = 1 + (M_W : ℤ) * (q : ℤ) := by exact_mod_cast hq
    push_cast [hcdZ]; ring
  let eqv_q : Q_r ≃ Q_r :=
    ⟨fwd, bwd, fun r ↦ by dsimp [fwd, bwd]; rw [add_sub_cancel_right, smul_comm, hcancel_Q],
     fun r ↦ by dsimp [fwd, bwd]; rw [hcancel_Q, sub_add_cancel]⟩
  refine Fintype.sum_equiv eqv_q _ _ fun r₀ ↦ ?_
  let rF : F := (Quotient.out r₀ : dualOneZ F)
  let r' : dualOneZ F := Quotient.out (eqv_q r₀)
  let r_comb : dualOneZ F := (c_σ : ℤ) • Quotient.out r₀ + δ_r
  have hmk_eq : mkQ r_comb = mkQ r' := by
    have hq0 : mkQ (Quotient.out r₀) = r₀ := Quotient.out_eq r₀
    have hq1 : mkQ r' = eqv_q r₀ := Quotient.out_eq (eqv_q r₀)
    rw [show mkQ r_comb = fwd (mkQ (Quotient.out r₀)) from by simp only [r_comb, fwd, map_add, map_zsmul],
      hq0, hq1]; rfl
  obtain ⟨ξ, hξ⟩ := (Submodule.Quotient.eq (dualOneMulSubmod F M_W)).mp hmk_eq.symm
  have hr_eq : (r_comb : F) = (r' : F) + (M_W : F) * (-ξ : dualOneZ F) := by
    have h1 := congrArg Subtype.val hξ
    change (M_W : ℤ) • (ξ : F) = (r' : F) - (r_comb : F) at h1
    rw [zsmul_eq_mul, Int.cast_natCast] at h1
    simp only [Submodule.coe_neg]; linear_combination h1
  have h1sig := exp_pi_I_sigma hD hEven hζσ (x := -(rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * c) +
      2 * rF * a + 2 * rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) (by
    have ht1 : ((D / 2 : ℕ) : F) * (-(rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * c)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ((D / 2 : ℕ) : F) * (-(rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * c)) =
          (-(c_σ : ℤ) : 𝓞 F) • (((D / 2 : ℕ) : F) * ((rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * c)) by
        simp [Algebra.smul_def]; ring]
      exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _
        (hD_quad (Quotient.out r₀))
    obtain ⟨qW, hqW⟩ := hMW_D
    have hD_a : ((D / 2 : ℕ) : F) * (2 * rF * a) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ((D / 2 : ℕ) : F) * (2 * rF * a) = ((2 : 𝓞 F) * (qW : 𝓞 F)) • (((M_W : F) * a) * rF) by
        rw [Algebra.smul_def, hqW]; simp only [map_mul, map_natCast, map_ofNat, Nat.cast_mul]; ring]
      have hm := FractionalIdeal.mul_mem_mul ha_MW (Quotient.out r₀).2; rw [one_mul] at hm
      exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hm
    have hD_x : ((D / 2 : ℕ) : F) * (2 * rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      rw [show ((D / 2 : ℕ) : F) * (2 * rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) =
          ((2 : 𝓞 F) * (qW : 𝓞 F) * (Quotient.out x₀ : 𝓞 F)) • rF by
        rw [Algebra.smul_def, hqW]; simp only [map_mul, map_natCast, map_ofNat, Nat.cast_mul]
        field_simp [hMWF]]
      exact (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _
        (Quotient.out r₀).2
    rw [mul_add, mul_add]; exact Submodule.add_mem _ (Submodule.add_mem _ ht1 hD_a) hD_x)
  rw [show Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w (rF - (n : F) * e * b) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w ((c_σ : F) * c) : ℂ) +
          2 * (realEmb w rF : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w rF : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (-(rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * c) +
          2 * rF * a + 2 * rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) : ℂ)) from by
    congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_add, map_sub, map_neg, map_div₀, map_mul, map_pow, map_natCast, map_ofNat,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat], h1sig]
  have hcomb_eq : Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((c_σ : F) * (-(rF - (n : F) * e * b) ^ 2 / ((n : F) * e) * ((c_σ : F) * c) +
        2 * rF * a + 2 * rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)))) : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((n : F) * e * a * δ_b) : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w ((n : F) * e * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * δ_b) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (-(realEmb w ((r_comb : F) - (n : F) * e * b_σ) : ℂ) ^ 2 / ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
            2 * (realEmb w (r_comb : F) : ℂ) * (realEmb w a : ℂ) +
            2 * (realEmb w (r_comb : F) : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hnC : ((n : ℝ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hew (w : InfinitePlace F) : (realEmb w e : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
    have hcb : (r_comb : F) = (c_σ : F) * rF + (n : F) * e * δ_b := by simp [r_comb, δ_r, rF]
    rw [show ∀ A B C : ℂ, -2 * Real.pi * Complex.I * A + -2 * Real.pi * Complex.I * B + Real.pi * Complex.I * C =
        Real.pi * Complex.I * ((-2) * A + (-2) * B + C) from fun _ _ _ ↦ by ring]
    congr 1; simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [hcb, hbσ]
    simp only [map_add, map_sub, map_neg, map_div₀, map_mul, map_pow, map_natCast, map_ofNat,
      Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
    field_simp [hnC, hew w]; ring
  rw [hcomb_eq]; congr 1
  exact c_e21_summand_invariant he0 hn hMW a b_σ c x₀ hc1 hc_cross_bσ ha_MW r_comb r' (-ξ) hr_eq

end DoublePoissonQSeries

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
