module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
public import Mathlib.NumberTheory.Modular
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.PoincareCuspBound
import Lib.HilbertGalois.Rational.PoincareProps
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Totally-positive trace summability, cusp bounds, and `Γ₀(N)`-automorphy of `Ω^c(z; τ)`

* `summable_totallyPositive_poly_exp`: `∑_{ν ≫ 0} (Tr ν)^p · exp(-2π δ Tr ν) < ∞` (`0 < δ`).
* `exists_kernelOmegaConj_slash_bound`: uniform cusp bound `‖(Ω^c(z; ·) ∣_k γ)(τ)‖ ≤ C · (Im τ)^{1 - k}`
  on `ModularGroup.fdo` for all `z` with `δ ≤ Im z_w` and all `γ ∈ SL(2, ℤ)`.
* `kernelOmegaConj_slash_gamma0_tau`: weight-`k` `Γ₀(N)`-automorphy of `τ ↦ Ω^c(z; τ)` with
  nebentypus `ratDirichletChar 𝔫 ψ`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms UpperHalfPlane
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

private lemma isTotallyPositive_iff_pos_neg {d : ℕ} [Fact d.Prime]
    [NumberField.IsTotallyReal (realQuadField d)] (ν : realQuadField d) :
    NumberField.IsTotallyPositive ν ↔
      0 < realEmb (realQuadPosPlace d) ν ∧ 0 < realEmb (realQuadNegPlace d) ν := by
  rw [NumberField.isTotallyPositive_iff]
  refine ⟨fun h ↦ ⟨h _ (IsTotallyReal.isReal _), h _ (IsTotallyReal.isReal _)⟩, fun ⟨hp, hn⟩ w _ ↦ ?_⟩
  have hw : w ∈ ({realQuadPosPlace d, realQuadNegPlace d} : Finset (InfinitePlace (realQuadField d))) :=
    (realQuad_places_univ (Fact.out : d.Prime)).2 ▸ Finset.mem_univ w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl <;> assumption

private lemma realQuadTrace_coe_eq_add_embs {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (ν : 𝓞 (realQuadField d)) :
    (realQuadTrace d ν : ℝ) =
      realEmb (realQuadPosPlace d) (ν : realQuadField d) +
        realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
  have hadd : (ν : realQuadField d) + quadGalAut d (ν : realQuadField d) =
      (realQuadTrace d ν : realQuadField d) := by
    simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d))
      (realQuadConj_add_self (Fact.out : d.Prime) hd8 ν)
  rw [realEmb_negPlace_eq_posPlace_conj Fact.out, ← map_add, hadd]; simp

private lemma realQuadNorm_coe_eq_mul_embs {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (ν : 𝓞 (realQuadField d)) :
    (realQuadNorm d ν : ℝ) =
      realEmb (realQuadPosPlace d) (ν : realQuadField d) *
        realEmb (realQuadNegPlace d) (ν : realQuadField d) := by
  have hmul : (ν : realQuadField d) * quadGalAut d (ν : realQuadField d) =
      (realQuadNorm d ν : realQuadField d) := by
    simpa [realQuadConj] using congrArg (algebraMap (𝓞 (realQuadField d)) (realQuadField d))
      (realQuadConj_mul_self (Fact.out : d.Prime) hd8 ν)
  rw [realEmb_negPlace_eq_posPlace_conj Fact.out, ← map_mul, hmul]; simp

private lemma summable_exp_neg_abs_int {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ ↦ Real.exp (-c * |(n : ℝ)|) := by
  have hgn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  exact summable_int_iff_summable_nat_and_neg.mpr
    ⟨hgn.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm],
     hgn.congr fun k ↦ by simp [← Real.exp_natCast_mul, mul_comm]⟩

/-- Summability of `(Tr ν)^p · exp(-2π δ Tr ν)` over totally positive `ν ∈ 𝓞 K_d` (`0 < δ`). -/
theorem summable_totallyPositive_poly_exp {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Summable fun ν : { ν : 𝓞 (realQuadField d) //
        NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
      (realQuadTrace d ν.1 : ℝ) ^ p * Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) := by
  let α : ℝ := Real.pi * δ; have hα : 0 < α := mul_pos Real.pi_pos hδ
  let c : ℝ := α / 2; have hc : 0 < c := half_pos hα
  let g : ℤ → ℝ := fun n ↦ Real.exp (-c * |(n : ℝ)|)
  have hg : Summable g := summable_exp_neg_abs_int hc
  have hg2 : Summable fun x : ℤ × ℤ ↦ g x.1 * g x.2 :=
    (summable_prod_of_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le).mpr
      ⟨fun x ↦ hg.mul_left (g x), (hg.mul_right (∑' y, g y)).congr fun x ↦ (tsum_mul_left).symm⟩
  let coord : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } →
      ℤ × ℤ := fun ν ↦ (exists_unique_int_omega Fact.out hd8 ν.1).choose
  have hcoord_inj : Function.Injective coord := fun ν₁ ν₂ h ↦ by
    have h₁ := (exists_unique_int_omega Fact.out hd8 ν₁.1).choose_spec.1
    have h₂ := (exists_unique_int_omega Fact.out hd8 ν₂.1).choose_spec.1
    change (exists_unique_int_omega Fact.out hd8 ν₁.1).choose =
      (exists_unique_int_omega Fact.out hd8 ν₂.1).choose at h
    exact Subtype.ext (by rw [h₁, h, ← h₂])
  refine ((hg2.comp_injective hcoord_inj).mul_left ((p.factorial : ℝ) / α ^ p)).of_nonneg_of_le
    (fun ν ↦ ?_) (fun ν ↦ ?_)
  · have hpos := (isTotallyPositive_iff_pos_neg _).mp ν.2
    exact mul_nonneg (pow_nonneg (by rw [realQuadTrace_coe_eq_add_embs hd8]; linarith) p) (Real.exp_pos _).le
  · have hpos := (isTotallyPositive_iff_pos_neg _).mp ν.2
    have htr_pos : 0 < realQuadTrace d ν.1 := Int.cast_pos.mp <| by
      rw [realQuadTrace_coe_eq_add_embs hd8]; exact add_pos hpos.1 hpos.2
    have hnorm_pos : 0 < realQuadNorm d ν.1 := Int.cast_pos.mp <| by
      rw [realQuadNorm_coe_eq_mul_embs hd8]; exact mul_pos hpos.1 hpos.2
    set u : ℤ := (coord ν).1; set B : ℤ := (coord ν).2
    have hrep : ν.1 = (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8 :=
      (exists_unique_int_omega Fact.out hd8 ν.1).choose_spec.1
    obtain ⟨hnorm_eq, htrace_eq⟩ := realQuadNorm_trace_omega (Fact.out : d.Prime) hd8 u B
    rw [← hrep] at hnorm_eq htrace_eq
    have hd4 : (d : ℤ) - 1 = 4 * (((d : ℤ) - 1) / 4) := by omega
    have hdiff : (realQuadTrace d ν.1) ^ 2 - (d : ℤ) * B ^ 2 = 4 * realQuadNorm d ν.1 := by
      rw [htrace_eq, hnorm_eq]; nlinarith
    have hd2 : (2 : ℤ) ≤ d := Int.ofNat_le.mpr (Fact.out : d.Prime).two_le
    have hB_sq : B ^ 2 < (realQuadTrace d ν.1) ^ 2 := by nlinarith [sq_nonneg B]
    have hB_lt : |B| < realQuadTrace d ν.1 := by
      nlinarith [sq_abs B, abs_nonneg B, le_abs_self B, neg_le_abs B]
    have hu_lt : 2 * |u| < 2 * realQuadTrace d ν.1 := by
      have h2u : 2 * u = realQuadTrace d ν.1 - B := by linarith
      have habs : |2 * u| ≤ |realQuadTrace d ν.1| + |B| := by
        rw [h2u, sub_eq_add_neg]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      rw [abs_mul, show |(2 : ℤ)| = 2 by decide, abs_of_pos htr_pos] at habs; linarith
    have hub_le : |(u : ℝ)| + |(B : ℝ)| ≤ 2 * (realQuadTrace d ν.1 : ℝ) := by
      exact_mod_cast (by omega : |u| + |B| ≤ 2 * realQuadTrace d ν.1)
    set T : ℝ := (realQuadTrace d ν.1 : ℝ)
    have hT_pos : 0 < T := Int.cast_pos.mpr htr_pos
    have htaylor : (α * T) ^ p / (p.factorial : ℝ) ≤ Real.exp (α * T) :=
      Real.pow_div_factorial_le_exp (x := α * T) (mul_nonneg hα.le hT_pos.le) p
    have hpow_le : T ^ p ≤ ((p.factorial : ℝ) / α ^ p) * Real.exp (α * T) := by
      rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos p))] at htaylor
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hα p)]; nlinarith
    have hexp_le : Real.exp (-α * T) ≤ g u * g B := by
      dsimp only [g]; rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have : -c * |(u : ℝ)| + -c * |(B : ℝ)| = -(α / 2) * (|(u : ℝ)| + |(B : ℝ)|) := by
        dsimp only [c]; ring
      rw [this]; nlinarith
    calc T ^ p * Real.exp (-2 * Real.pi * δ * T)
        = T ^ p * Real.exp (-2 * α * T) := by dsimp only [α]; ring_nf
      _ ≤ ((p.factorial : ℝ) / α ^ p) * Real.exp (α * T) * Real.exp (-2 * α * T) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      _ = ((p.factorial : ℝ) / α ^ p) * Real.exp (-α * T) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ ((p.factorial : ℝ) / α ^ p) * (g u * g B) := mul_le_mul_of_nonneg_left hexp_le (by positivity)

private lemma norm_dirichletChar_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · have hpow : (χ a) ^ Fintype.card (ZMod N)ˣ = 1 := by
      rw [← hu.unit_spec, ← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow,
        pow_card_eq_one, map_one, Units.val_one]
    exact ((pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp
      (by rw [← norm_pow, hpow, norm_one])).le
  · rw [MulChar.map_nonunit χ hu, norm_zero]; exact zero_le_one

private lemma norm_kernelBCChar_le_one {d : ℕ} [Fact d.Prime] (𝔫 : (Ideal (𝓞 ℚ))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) (r : ℕ) : ‖kernelBCChar d 𝔫 ψ r‖ ≤ 1 := by
  have : NeZero (Ideal.absNorm 𝔫.1) := ⟨absNorm_ne_zero_of_mem 𝔫⟩
  unfold kernelBCChar; rw [norm_mul]
  have hleg : ‖(legendreSym d (r : ℤ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]
    by_cases hr : ((r : ℤ) : ZMod d) = 0
    · rw [(legendreSym.eq_zero_iff d (r : ℤ)).mpr hr]; norm_num
    · rcases legendreSym.eq_one_or_neg_one d hr with h | h <;> rw [h] <;> norm_num
  calc ‖(legendreSym d (r : ℤ) : ℂ)‖ * ‖ratDirichletChar 𝔫 ψ (r : ZMod (Ideal.absNorm 𝔫.1))‖
      ≤ 1 * 1 := mul_le_mul hleg (norm_dirichletChar_le_one _ _) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private lemma kernelDivisors_props {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d)) :
    0 < realQuadNorm d ν ∧
      ∀ r ∈ kernelDivisors d ν, 1 ≤ r ∧ r ^ 2 ∣ (realQuadNorm d ν).natAbs ∧
        1 ≤ (realQuadNorm d ν).natAbs / r ^ 2 := by
  classical
  have hpos := (isTotallyPositive_iff_pos_neg _).mp hν
  have hnorm_pos : 0 < realQuadNorm d ν := Int.cast_pos.mp <| by
    rw [realQuadNorm_coe_eq_mul_embs hd8]; exact mul_pos hpos.1 hpos.2
  have hnat_ne : (realQuadNorm d ν).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hnorm_pos.ne'
  refine ⟨hnorm_pos, fun r hr ↦ ?_⟩
  have hrm := Finset.mem_filter.mp hr
  have h1 : 1 ≤ r := Nat.pos_of_mem_divisors hrm.1
  obtain ⟨μ, hμ⟩ := hrm.2
  have hsq : r ^ 2 ∣ (realQuadNorm d ν).natAbs := by
    have hmul : realQuadNorm d (((r : ℕ) : 𝓞 (realQuadField d)) * μ) =
        (r : ℤ) ^ 2 * realQuadNorm d μ := by
      apply Int.cast_injective (α := 𝓞 (realQuadField d))
      rw [← realQuadConj_mul_self Fact.out hd8, map_mul, map_natCast, Int.cast_mul,
        Int.cast_pow, Int.cast_natCast, ← realQuadConj_mul_self Fact.out hd8 μ]
      ring
    have hn := congrArg Int.natAbs (hμ ▸ hmul)
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at hn
    exact ⟨(realQuadNorm d μ).natAbs, hn⟩
  exact ⟨h1, hsq, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hnat_ne) hsq) (pow_pos h1 2)⟩

private lemma mul_kernel_sum {α : Type*} (s : Finset α) (c K E : ℂ) (a b : α → ℂ) :
    c * ((K * ∑ r ∈ s, a r * b r) * E) = K * (∑ r ∈ s, a r * (c * b r)) * E := by
  rw [show c * ((K * ∑ r ∈ s, a r * b r) * E) = K * (c * ∑ r ∈ s, a r * b r) * E by ring,
    Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma norm_eF_le_exp_trace {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] {ν : 𝓞 (realQuadField d)}
    (hν : NumberField.IsTotallyPositive (ν : realQuadField d))
    {z : HilbertHalfSpace (realQuadField d)} {δ : ℝ} (hz : ∀ w, δ ≤ (z w).im) :
    ‖eF (ν : realQuadField d) z‖ ≤ Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν : ℝ)) := by
  have hnorm_eF : ‖eF (ν : realQuadField d) z‖ =
      Real.exp (-2 * Real.pi * ∑ w : InfinitePlace (realQuadField d),
        realEmb w (ν : realQuadField d) * (z w).im) := by
    rw [eF, Complex.norm_exp]; congr 1
    simp [Complex.mul_re, Finset.mul_sum]
  rw [hnorm_eF]; apply Real.exp_le_exp.mpr
  have huniv := realQuad_places_univ (Fact.out : d.Prime)
  have hsplit : ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * (z w).im =
      realEmb (realQuadPosPlace d) (ν : realQuadField d) * (z (realQuadPosPlace d)).im +
        realEmb (realQuadNegPlace d) (ν : realQuadField d) * (z (realQuadNegPlace d)).im := by
    calc ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * (z w).im
        = ∑ w ∈ ({realQuadPosPlace d, realQuadNegPlace d} : Finset _),
            realEmb w (ν : realQuadField d) * (z w).im := by rw [← huniv.2]
      _ = _ := Finset.sum_pair huniv.1
  have hpos := (isTotallyPositive_iff_pos_neg _).mp hν
  have hsum_im : δ * (realQuadTrace d ν : ℝ) ≤
      ∑ w : InfinitePlace (realQuadField d), realEmb w (ν : realQuadField d) * (z w).im := by
    rw [hsplit, realQuadTrace_coe_eq_add_embs hd8]
    nlinarith [hz (realQuadPosPlace d), hz (realQuadNegPlace d)]
  nlinarith [Real.pi_pos]

/-- Uniform cusp decay `‖(Ω^c(z; ·) ∣_k γ)(τ)‖ ≤ C · (Im τ)^{1 - k}` on `ModularGroup.fdo`,
uniform over all `z` with `δ ≤ Im z_w` and all `γ ∈ SL(2, ℤ)`. -/
theorem exists_kernelOmegaConj_slash_bound {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : HilbertHalfSpace (realQuadField d)), (∀ w, δ ≤ (z w).im) →
      ∀ (γ : SL(2, ℤ)) (τ : UpperHalfPlane), τ ∈ ModularGroup.fdo →
        ‖(((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
            ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
          kernelOmegaConj d k 𝔫 ψ z (γ • τ)‖ ≤ C * τ.im ^ (1 - (k : ℝ)) := by
  have hN1 : 1 ≤ Ideal.absNorm 𝔫.1 := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  obtain ⟨C_P, hC_P, hP⟩ := exists_poincareSeries_slash_bound (k := k) (N := Ideal.absNorm 𝔫.1) hk3 hN1
  have hsum_tr := summable_totallyPositive_poly_exp hd8 (2 * k) hδ
  set S : ℝ := ∑' ν : { ν : 𝓞 (realQuadField d) //
      NumberField.IsTotallyPositive (ν : realQuadField d) },
    (realQuadTrace d ν.1 : ℝ) ^ (2 * k) * Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ))
  have hS_nn : 0 ≤ S := tsum_nonneg fun ν ↦ mul_nonneg (Even.pow_nonneg (even_two_mul k) _) (Real.exp_pos _).le
  refine ⟨(‖kernelFourierConst d k 𝔫 ψ‖ * S + 1) * C_P, by positivity, fun z hz γ τ hτ ↦ ?_⟩
  let j : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ))
  have hhas := (hasSum_conj_kernelOmegaConj_poincare hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 z (γ • τ)).mul_left
    (starRingEnd ℂ j)
  let M : ℝ := ‖kernelFourierConst d k 𝔫 ψ‖ * C_P * τ.im ^ (1 - (k : ℝ))
  have hterm_bd : ∀ ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) },
      ‖starRingEnd ℂ j * ((kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ kernelDivisors d ν.1, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
            ((realQuadNorm d ν.1).natAbs / r ^ 2) (γ • τ))) * eF (ν.1 : realQuadField d) z)‖ ≤
        M * ((realQuadTrace d ν.1 : ℝ) ^ (2 * k) *
          Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ))) := fun ν ↦ by
    obtain ⟨hnorm_pos, hr_props⟩ := kernelDivisors_props hd8 ν.2
    have hnorm_nn : (0 : ℝ) ≤ (realQuadNorm d ν.1 : ℝ) := (Int.cast_pos.mpr hnorm_pos).le
    have hnat_eq : ((realQuadNorm d ν.1).natAbs : ℝ) = (realQuadNorm d ν.1 : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnorm_pos.le]
    have hnorm_le_tr : (realQuadNorm d ν.1 : ℝ) ≤ (realQuadTrace d ν.1 : ℝ) ^ 2 := by
      rw [realQuadNorm_coe_eq_mul_embs hd8, realQuadTrace_coe_eq_add_embs hd8]
      nlinarith [sq_nonneg (realEmb (realQuadPosPlace d) (ν.1 : realQuadField d) -
        realEmb (realQuadNegPlace d) (ν.1 : realQuadField d))]
    have hcard_le : ((kernelDivisors d ν.1).card : ℝ) ≤ (realQuadNorm d ν.1 : ℝ) := by
      have hsub : kernelDivisors d ν.1 ⊆ Finset.Icc 1 (realQuadNorm d ν.1).natAbs := fun r hr ↦
        Finset.mem_Icc.mpr ⟨(hr_props r hr).1, Nat.le_of_dvd (Int.natAbs_pos.mpr hnorm_pos.ne')
          (Nat.dvd_trans (dvd_pow_self r two_ne_zero) (hr_props r hr).2.1)⟩
      have hcr : ((kernelDivisors d ν.1).card : ℝ) ≤ ((realQuadNorm d ν.1).natAbs : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
      rwa [hnat_eq] at hcr
    have hsum_le : ‖∑ r ∈ kernelDivisors d ν.1,
        kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          (starRingEnd ℂ j * starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1)
            (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν.1).natAbs / r ^ 2) (γ • τ)))‖ ≤
        (realQuadNorm d ν.1 : ℝ) ^ k * (C_P * τ.im ^ (1 - (k : ℝ))) := by
      refine (norm_sum_le _ _).trans ?_
      have hrt : ∀ r ∈ kernelDivisors d ν.1,
          ‖kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
            (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
            (starRingEnd ℂ j * starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1)
              (⇑(ratDirichletChar 𝔫 ψ)) ((realQuadNorm d ν.1).natAbs / r ^ 2) (γ • τ)))‖ ≤
            (realQuadNorm d ν.1 : ℝ) ^ (k - 1) * (C_P * τ.im ^ (1 - (k : ℝ))) := fun r hr ↦ by
        obtain ⟨hr1, hsq, hnr⟩ := hr_props r hr
        rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, norm_pow,
          Complex.norm_natCast, ← map_mul, Complex.norm_conj]
        have hrn_le : (r : ℝ) * (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℝ) ≤
            (realQuadNorm d ν.1 : ℝ) := by
          have hnr_r : ((r * ((realQuadNorm d ν.1).natAbs / r ^ 2) : ℕ) : ℝ) ≤
              ((realQuadNorm d ν.1).natAbs : ℝ) := by
            exact_mod_cast (Nat.mul_le_mul_right _ (Nat.le_mul_self r)).trans_eq
              (by rw [← sq, Nat.mul_div_cancel' hsq])
          rwa [Nat.cast_mul, hnat_eq] at hnr_r
        have hpow_le : (r : ℝ) ^ (k - 1) * (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℝ) ^ (k - 1) ≤
            (realQuadNorm d ν.1 : ℝ) ^ (k - 1) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hrn_le (k - 1)
        calc ‖kernelBCChar d 𝔫 ψ r‖ * (r : ℝ) ^ (k - 1) *
              (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℝ) ^ (k - 1) *
              ‖j * poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
                ((realQuadNorm d ν.1).natAbs / r ^ 2) (γ • τ)‖
            ≤ 1 * ((r : ℝ) ^ (k - 1) * (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℝ) ^ (k - 1)) *
                (C_P * τ.im ^ (1 - (k : ℝ))) := by
              rw [mul_assoc (‖kernelBCChar d 𝔫 ψ r‖)]
              exact mul_le_mul (mul_le_mul (norm_kernelBCChar_le_one 𝔫 ψ r) le_rfl (by positivity) zero_le_one)
                (hP _ _ hnr γ τ hτ) (norm_nonneg _) (by positivity)
          _ ≤ (realQuadNorm d ν.1 : ℝ) ^ (k - 1) * (C_P * τ.im ^ (1 - (k : ℝ))) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hC_P.le (Real.rpow_nonneg τ.im_pos.le _))
      calc ∑ r ∈ kernelDivisors d ν.1, _
          ≤ ∑ _r ∈ kernelDivisors d ν.1, (realQuadNorm d ν.1 : ℝ) ^ (k - 1) * (C_P * τ.im ^ (1 - (k : ℝ))) :=
            Finset.sum_le_sum hrt
        _ = ((kernelDivisors d ν.1).card : ℝ) *
              ((realQuadNorm d ν.1 : ℝ) ^ (k - 1) * (C_P * τ.im ^ (1 - (k : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (realQuadNorm d ν.1 : ℝ) *
              ((realQuadNorm d ν.1 : ℝ) ^ (k - 1) * (C_P * τ.im ^ (1 - (k : ℝ)))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = (realQuadNorm d ν.1 : ℝ) ^ k * (C_P * τ.im ^ (1 - (k : ℝ))) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    have hnorm_pow_le : (realQuadNorm d ν.1 : ℝ) ^ k ≤ (realQuadTrace d ν.1 : ℝ) ^ (2 * k) :=
      (pow_le_pow_left₀ hnorm_nn hnorm_le_tr k).trans_eq (by rw [← pow_mul])
    rw [mul_kernel_sum, norm_mul, norm_mul]
    calc ‖kernelFourierConst d k 𝔫 ψ‖ * ‖∑ r ∈ kernelDivisors d ν.1, _‖ * ‖eF (ν.1 : realQuadField d) z‖
        ≤ ‖kernelFourierConst d k 𝔫 ψ‖ * ((realQuadNorm d ν.1 : ℝ) ^ k * (C_P * τ.im ^ (1 - (k : ℝ)))) *
            Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _))
            (norm_eF_le_exp_trace hd8 ν.2 hz) (norm_nonneg _) (by positivity)
      _ ≤ ‖kernelFourierConst d k 𝔫 ψ‖ * ((realQuadTrace d ν.1 : ℝ) ^ (2 * k) * (C_P * τ.im ^ (1 - (k : ℝ)))) *
            Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hnorm_pow_le (mul_nonneg hC_P.le (Real.rpow_nonneg τ.im_pos.le _))
      _ = M * ((realQuadTrace d ν.1 : ℝ) ^ (2 * k) *
            Real.exp (-2 * Real.pi * δ * (realQuadTrace d ν.1 : ℝ))) := by dsimp only [M]; ring
  have hsum_bd := hsum_tr.mul_left M
  have hsum_norm := hsum_bd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_bd
  have hnorm_eq : ‖j * kernelOmegaConj d k 𝔫 ψ z (γ • τ)‖ =
      ‖starRingEnd ℂ j * starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z (γ • τ))‖ := by
    rw [← map_mul, Complex.norm_conj]
  have htsum_bd : ‖starRingEnd ℂ j * starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z (γ • τ))‖ ≤ M * S := by
    rw [← hhas.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum_norm).trans ((hsum_norm.tsum_le_tsum hterm_bd hsum_bd).trans_eq tsum_mul_left)
  rw [hnorm_eq]; refine htsum_bd.trans ?_
  have hτim : 0 ≤ C_P * τ.im ^ (1 - (k : ℝ)) := mul_nonneg hC_P.le (Real.rpow_nonneg τ.im_pos.le _)
  calc M * S = (‖kernelFourierConst d k 𝔫 ψ‖ * S) * (C_P * τ.im ^ (1 - (k : ℝ))) := by dsimp only [M]; ring
    _ ≤ (‖kernelFourierConst d k 𝔫 ψ‖ * S + 1) * (C_P * τ.im ^ (1 - (k : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτim
    _ = (‖kernelFourierConst d k 𝔫 ψ‖ * S + 1) * C_P * τ.im ^ (1 - (k : ℝ)) := by ring

/-- Weight-`k` `Γ₀(N)`-automorphy of `τ ↦ Ω^c(z; τ)` with nebentypus `ratDirichletChar 𝔫 ψ`. -/
theorem kernelOmegaConj_slash_gamma0_tau {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (P' : PolarizationData (realQuadField d)) (ht1 : P'.t 1 = 1)
    (z : HilbertHalfSpace (realQuadField d)) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 (Ideal.absNorm 𝔫.1)) (τ : UpperHalfPlane) :
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ)) *
      kernelOmegaConj d k 𝔫 ψ z (γ • τ) =
      ratDirichletChar 𝔫 ψ (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1)) *
        kernelOmegaConj d k 𝔫 ψ z τ := by
  have hN1 : 1 ≤ Ideal.absNorm 𝔫.1 := Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)
  have hγ_dvd : (Ideal.absNorm 𝔫.1 : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (CongruenceSubgroup.Gamma0_mem.mp hγ)
  let j : ℂ := (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℂ) * (τ : ℂ) +
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℂ)) ^ (-(k : ℤ))
  let dγ : ℂ := ratDirichletChar 𝔫 ψ
    (((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℤ) : ZMod (Ideal.absNorm 𝔫.1))
  have h1 := (hasSum_conj_kernelOmegaConj_poincare hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 z (γ • τ)).mul_left
    (starRingEnd ℂ j)
  have h2 := (hasSum_conj_kernelOmegaConj_poincare hd8 hk hk3 𝔫 hdN ψ hodd P' ht1 z τ).mul_left
    (starRingEnd ℂ dγ)
  have heq : (fun ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
      starRingEnd ℂ j * ((kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ kernelDivisors d ν.1, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
            ((realQuadNorm d ν.1).natAbs / r ^ 2) (γ • τ))) * eF (ν.1 : realQuadField d) z)) =
      fun ν : { ν : 𝓞 (realQuadField d) // NumberField.IsTotallyPositive (ν : realQuadField d) } ↦
      starRingEnd ℂ dγ * ((kernelFourierConst d k 𝔫 ψ *
        ∑ r ∈ kernelDivisors d ν.1, kernelBCChar d 𝔫 ψ r * (r : ℂ) ^ (k - 1) *
          (((realQuadNorm d ν.1).natAbs / r ^ 2 : ℕ) : ℂ) ^ (k - 1) *
          starRingEnd ℂ (poincareSeries k (Ideal.absNorm 𝔫.1) (⇑(ratDirichletChar 𝔫 ψ))
            ((realQuadNorm d ν.1).natAbs / r ^ 2) τ)) * eF (ν.1 : realQuadField d) z) := by
    ext ν; obtain ⟨_, hr_props⟩ := kernelDivisors_props hd8 ν.2
    rw [mul_kernel_sum, mul_kernel_sum]
    congr 2; refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [← map_mul, ← map_mul, poincareSeries_slash_gamma0 hk hk3 hN1 (ratDirichletChar 𝔫 ψ) hodd
      (hr_props r hr).2.2 γ hγ_dvd τ]
  rw [heq] at h1
  exact (starRingEnd ℂ).injective <| by simpa only [map_mul] using h1.unique h2

end Lib.HilbertGalois.Rational
