module

public import Lib.HilbertModularForms.Silliman.Dyadic.DyadicU2Operator
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Dyadic `U₂`-descent, step 3: `q`-expansion and cusp behaviour of `U₂`, and iteration

* `DyadicU2.hasSum_u2`: `U₂ F = ∑ a_{2m}(F) q^m` (odd `M'`).
* `DyadicU2.exists_u2_step`: `U₂` maps a `ϖ`-good form on `Γ₀(2^{n+2}) ∩ Γ₁(M')` vanishing at
  `[[1,0],[2^{n+2},1]] · ∞` to a `ϖ`-good form on `Γ₀(2^{n+1}) ∩ Γ₁(M')` vanishing at
  `[[1,0],[2^{n+1},1]] · ∞`.
* `DyadicU2.exists_descent_to_one`: iterating, down to `Γ₀(2) ∩ Γ₁(M')`.
* `DyadicU2.gamma1_two_mul_le`: `Γ₁(2M') ≤ Γ₀(2) ∩ Γ₁(M')`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

namespace DyadicU2

open CongruenceSubgroup Filter ModularForm UpperHalfPlane Matrix.SpecialLinearGroup Complex
open scoped MatrixGroups ModularForm Topology Real

lemma coe_lowerTwoPow (b : ℕ) :
    (lowerTwoPow b : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (2 : ℤ) ^ b, 1] := rfl

/-- `ε = [[1 + 2^{n+1}M' + M'^2 2^{2n+2}, -M'^2 2^n], [2^{2n+3} M', 1 - 2^{n+1} M']]`. -/
def epsU (n M' : ℕ) : SL(2, ℤ) :=
  ⟨!![1 + 2 ^ (n + 1) * (M' : ℤ) + (M' : ℤ) ^ 2 * 2 ^ (2 * n + 2), -((M' : ℤ) ^ 2 * 2 ^ n);
      2 ^ (2 * n + 3) * (M' : ℤ), 1 - 2 ^ (n + 1) * (M' : ℤ)], by rw [Matrix.det_fin_two_of]; ring⟩

lemma coe_epsU (n M' : ℕ) : (epsU n M' : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1 + 2 ^ (n + 1) * (M' : ℤ) + (M' : ℤ) ^ 2 * 2 ^ (2 * n + 2), -((M' : ℤ) ^ 2 * 2 ^ n);
      2 ^ (2 * n + 3) * (M' : ℤ), 1 - 2 ^ (n + 1) * (M' : ℤ)] := rfl

lemma epsU_mem (n M' : ℕ) : epsU n M' ∈ gammaMixed (n + 2) M' := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, coe_epsU]
    exact ⟨2 ^ (n + 1) * M', by simp; ring⟩
  · rw [Gamma1_mem, coe_epsU]
    simp

lemma alpha_zero_mul_lower (M' n : ℕ) :
    alpha M' 0 * mapGL ℝ (lowerTwoPow (n + 1)) = mapGL ℝ (lowerTwoPow (n + 2)) * alpha M' 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, alpha_val, coe_lowerTwoPow]
  ring

lemma alpha_one_mul_lower (M' n : ℕ) :
    alpha M' 1 * mapGL ℝ (lowerTwoPow (n + 1)) =
      mapGL ℝ (epsU n M') * mapGL ℝ (lowerTwoPow (n + 2)) * alpha M' 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, alpha_val, coe_lowerTwoPow, coe_epsU] <;> ring

lemma GoodPS.evenPart {O : Type*} [CommRing O] {ιO : O →+* ℂ} {ϖ : O} {P : PowerSeries ℂ}
    (hP : GoodPS ιO ϖ P) : GoodPS ιO ϖ (PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) P) := by
  obtain ⟨q, hq, rfl⟩ := hP
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hq
  refine ⟨PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) q,
    Ideal.mem_span_singleton'.mpr ⟨PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) r, ?_⟩, ?_⟩
  · ext m
    have h := congrArg (PowerSeries.coeff (2 * m)) hr
    simp only [PowerSeries.coeff_mul_C, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk] at h ⊢
    rw [h]
    simp
  · ext m
    simp [PowerSeries.coeff_map]

lemma hasSum_u2 {n M' : ℕ} [NeZero M'] (hM' : Odd M') {k : ℤ}
    (F : ModularForm (gammaMixed (n + 2) M') k) (τ : ℍ) :
    HasSum (fun m ↦ PowerSeries.coeff (2 * m) (qExpansion 1 ⇑F) • Function.Periodic.qParam 1 τ ^ m)
      (u2 hM' F τ) := by
  set c := fun m ↦ PowerSeries.coeff m (qExpansion 1 ⇑F) with hc
  have hF (z : ℍ) := ModularForm.hasSum_qExpansion (f := F) one_pos
    (one_mem_strictPeriods_gammaMixed (n + 2) M') z
  set w := Function.Periodic.qParam 1 ((alpha M' 0 • τ : ℍ) : ℂ) with hw
  have hw1 : Function.Periodic.qParam 1 ((alpha M' 1 • τ : ℍ) : ℂ) = -w := by
    simp only [hw, Function.Periodic.qParam, coe_alpha_smul]
    rw [show 2 * (π : ℂ) * Complex.I * ((τ + ((1 : ℤ) : ℂ) * M') / 2) / ((1 : ℝ) : ℂ) =
        2 * (π : ℂ) * Complex.I * ((τ + ((0 : ℤ) : ℂ) * M') / 2) / ((1 : ℝ) : ℂ) +
          M' * ((π : ℂ) * Complex.I) by
      push_cast; ring]
    rw [Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_pi_mul_I, hM'.neg_one_pow]
    ring
  have hw2 : w ^ 2 = Function.Periodic.qParam 1 (τ : ℂ) := by
    simp only [hw, Function.Periodic.qParam, coe_alpha_smul]
    rw [sq, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hsum := ((hF (alpha M' 0 • τ)).add (hF (alpha M' 1 • τ))).div_const 2
  rw [hw1] at hsum
  have hval : u2 hM' F τ = (F (alpha M' 0 • τ) + F (alpha M' 1 • τ)) / 2 := by
    rw [coe_u2, Pi.add_apply, slash_alpha_apply, slash_alpha_apply, add_div]
  rw [hval]
  have hzero : ∀ x ∉ Set.range (fun m : ℕ ↦ 2 * m),
      (c x * w ^ x + c x * (-w) ^ x) / 2 = 0 := by
    intro x hx
    have hodd : Odd x := by
      rw [← Nat.not_even_iff_odd]
      rintro ⟨r, rfl⟩
      exact hx ⟨r, by ring⟩
    rw [hodd.neg_pow]
    ring
  have key := (Function.Injective.hasSum_iff (mul_right_injective₀ two_ne_zero) hzero).mpr hsum
  convert key using 1
  ext m
  simp only [Function.comp_apply, smul_eq_mul, Even.neg_pow ⟨m, two_mul m⟩, pow_mul, hw2, hc]
  ring

/-- **`U₂` step**: from `Γ₀(2^{n+2}) ∩ Γ₁(M')` to `Γ₀(2^{n+1}) ∩ Γ₁(M')`. -/
theorem exists_u2_step {O : Type*} [CommRing O] {ιO : O →+* ℂ} {ϖ : O} {n M' : ℕ} (hM' : Odd M')
    {k : ℤ} (F : ModularForm (gammaMixed (n + 2) M') k) (hgood : IsGood ιO ϖ ⇑F)
    (htend : Tendsto (⇑F ∣[k] mapGL ℝ (lowerTwoPow (n + 2))) atImInfty (𝓝 0)) :
    ∃ G : ModularForm (gammaMixed (n + 1) M') k, IsGood ιO ϖ ⇑G ∧
      Tendsto (⇑G ∣[k] mapGL ℝ (lowerTwoPow (n + 1))) atImInfty (𝓝 0) := by
  have : NeZero M' := ⟨by rintro rfl; exact Nat.not_odd_zero hM'⟩
  refine ⟨u2 hM' F, ?_, ?_⟩
  · have hq : qExpansion 1 ⇑(u2 hM' F) =
        PowerSeries.mk fun m ↦ PowerSeries.coeff (2 * m) (qExpansion 1 ⇑F) := by
      ext m
      rw [PowerSeries.coeff_mk]
      exact (ModularFormClass.qExpansion_coeff_unique one_pos
        (one_mem_strictPeriods_gammaMixed (n + 1) M') (hasSum_u2 hM' F) m).symm
    rw [IsGood, hq]
    exact GoodPS.evenPart hgood
  · rw [coe_u2, SlashAction.add_slash, ← SlashAction.slash_mul, ← SlashAction.slash_mul,
      alpha_zero_mul_lower, alpha_one_mul_lower]
    simp only [SlashAction.slash_mul]
    rw [SlashInvariantFormClass.slash_action_eq F _ (Subgroup.mem_map_of_mem _ (epsU_mem n M'))]
    have h := (tendsto_slash_alpha htend k M' 0).add (tendsto_slash_alpha htend k M' 1)
    rw [add_zero] at h
    exact h

/-- Iterating `U₂`: from `Γ₀(2^{n+1}) ∩ Γ₁(M')` down to `Γ₀(2) ∩ Γ₁(M')`. -/
theorem exists_descent_to_one {O : Type*} [CommRing O] {ιO : O →+* ℂ} {ϖ : O} {M' : ℕ}
    (hM' : Odd M') (n k : ℕ) (hk : 1 ≤ k) (F : ModularForm (gammaMixed (n + 1) M') (k : ℤ))
    (hgood : IsGood ιO ϖ ⇑F)
    (htend : Tendsto (⇑F ∣[(k : ℤ)] mapGL ℝ (lowerTwoPow (n + 1))) atImInfty (𝓝 0)) :
    ∃ (k₁ : ℕ) (_ : 1 ≤ k₁) (F₁ : ModularForm (gammaMixed 1 M') (k₁ : ℤ)),
      IsGood ιO ϖ ⇑F₁ ∧ Tendsto (⇑F₁ ∣[(k₁ : ℤ)] mapGL ℝ (lowerTwoPow 1)) atImInfty (𝓝 0) := by
  induction n with
  | zero => exact ⟨k, hk, F, hgood, htend⟩
  | succ n ih =>
    obtain ⟨G, hG, hGt⟩ := exists_u2_step hM' F hgood htend
    exact ih G hG hGt

/-- `Γ₁(2M') ≤ Γ₀(2) ∩ Γ₁(M')`. -/
lemma gamma1_two_mul_le (M' : ℕ) : Gamma1 (2 * M') ≤ gammaMixed 1 M' := by
  intro γ hγ
  obtain ⟨ha, hd, hc⟩ := (Gamma1_mem _ γ).mp hγ
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [Gamma0_mem, pow_one]
    simpa using congrArg (ZMod.castHom (dvd_mul_right 2 M') (ZMod 2)) hc
  · rw [Gamma1_mem]
    exact ⟨by simpa using congrArg (ZMod.castHom (dvd_mul_left M' 2) (ZMod M')) ha,
      by simpa using congrArg (ZMod.castHom (dvd_mul_left M' 2) (ZMod M')) hd,
      by simpa using congrArg (ZMod.castHom (dvd_mul_left M' 2) (ZMod M')) hc⟩

end DyadicU2

end Lib.HilbertModularForms.Silliman.Dyadic
