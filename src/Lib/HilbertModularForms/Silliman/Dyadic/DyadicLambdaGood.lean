module

public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `ϖ`-Good `q`-Expansions of `λ`-Combinations of Diagonal Restrictions

Abstracts the `q`-expansion bookkeeping of the dyadic `λ/c` reduction: if the forms
`F_i ∈ M_k(Γ₁(N))` have constant terms `ιK (x i)` and higher coefficients that are sums of
`ιK (v i)` with `v ∈ B`, and the functional `λ = ∑ μ_i (·)_i` satisfies `λ(x)/c ∈ 1 + 𝔪` and
`λ(B)/c ⊆ 𝔪`, then `∑ ιK(μ_i / c) • F_i` has `q`-expansion `≡ 1 mod ϖ` with coefficients in `O'`
(`isGood_sum_smul_of_lambda`). Also records linearity of the slash action on such sums
(`slash_sum_smul`).
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.Dyadic

open CongruenceSubgroup IsLocalRing ModularForm UpperHalfPlane
open scoped MatrixGroups

section LambdaGood

private lemma one_mem_strictPeriods_Gamma1' (N : ℕ) :
    (1 : ℝ) ∈ (Gamma1 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine Subgroup.mem_map.mpr ⟨ModularGroup.T, ?_, ?_⟩
  · rw [Gamma1_mem]; simp [ModularGroup.T]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

/-- `qExpansion 1` is linear on finite `ℂ`-combinations of `Γ₁(N)`-forms. -/
theorem qExpansion_one_sum_smul {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (F : ι → ModularForm (Gamma1 N) k) :
    qExpansion 1 (⇑(∑ i ∈ s, w i • F i) : ℍ → ℂ) = ∑ i ∈ s, w i • qExpansion 1 (⇑(F i) : ℍ → ℂ) := by
  classical
  have h1 := one_mem_strictPeriods_Gamma1' N
  induction s using Finset.induction_on with
  | empty => simp [UpperHalfPlane.qExpansion_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos h1, FunLike.coe_smul,
      ModularForm.qExpansion_smul one_pos h1, ih]

/-- Coercion of a finite `ℂ`-combination of `Γ₁(N)`-forms. -/
theorem coe_sum_smul {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (F : ι → ModularForm (Gamma1 N) k) :
    (⇑(∑ i ∈ s, w i • F i) : ℍ → ℂ) = ∑ i ∈ s, w i • (⇑(F i) : ℍ → ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, FunLike.coe_smul, ih]

/-- The slash action is linear on finite `ℂ`-combinations of `Γ₁(N)`-forms. -/
theorem slash_sum_smul {N : ℕ} {k : ℤ} {ι : Type*} (s : Finset ι) (w : ι → ℂ)
    (F : ι → ModularForm (Gamma1 N) k) (γ : SL(2, ℤ)) :
    (⇑(∑ i ∈ s, w i • F i) : ℍ → ℂ) ∣[k] γ = ∑ i ∈ s, w i • ((⇑(F i) : ℍ → ℂ) ∣[k] γ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SlashAction.zero_slash]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, SlashAction.add_slash,
      FunLike.coe_smul, ModularForm.SL_smul_slash, ih]

variable {O' : Type*} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']

/-- **`ϖ`-goodness of `λ`-combinations.** -/
theorem isGood_sum_smul_of_lambda {ϖ : O'} (hϖ : Irreducible ϖ)
    (ιK : FractionRing O' →+* ℂ) {ι β : Type*} [Fintype ι] {N : ℕ} {k : ℤ}
    (F : ι → ModularForm (Gamma1 N) k) (x : ι → FractionRing O')
    (B : Submodule O' (ι → FractionRing O')) (S : ℕ → Finset β)
    (v : ℕ → β → ι → FractionRing O') (hv : ∀ n j, v n j ∈ B)
    (hq0 : ∀ i, (qExpansion 1 (⇑(F i) : ℍ → ℂ)).coeff 0 = ιK (x i))
    (hqn : ∀ i n, 1 ≤ n → (qExpansion 1 (⇑(F i) : ℍ → ℂ)).coeff n = ∑ j ∈ S n, ιK (v n j i))
    (μ : ι → FractionRing O') (c : FractionRing O')
    (h1 : ∃ a ∈ maximalIdeal O', (∑ i, μ i * x i) / c = 1 + algebraMap O' _ a)
    (hm : ∀ m ∈ B, ∃ a ∈ maximalIdeal O', (∑ i, μ i * m i) / c = algebraMap O' _ a) :
    ∃ q : PowerSeries O', q - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
      qExpansion 1 (⇑(∑ i, ιK (μ i / c) • F i) : ℍ → ℂ) =
        q.map (ιK.comp (algebraMap O' (FractionRing O'))) := by
  classical
  let K := FractionRing O'
  let ιO : O' →+* ℂ := ιK.comp (algebraMap O' K)
  have hmax : maximalIdeal O' = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ
  obtain ⟨a₀, ha₀, ha₀e⟩ := h1
  have hcoef (n : ℕ) : (qExpansion 1 (⇑(∑ i, ιK (μ i / c) • F i) : ℍ → ℂ)).coeff n =
      ∑ i, ιK (μ i / c) * (qExpansion 1 (⇑(F i) : ℍ → ℂ)).coeff n := by
    rw [qExpansion_one_sum_smul, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_smul, smul_eq_mul]
  have hc0 : (qExpansion 1 (⇑(∑ i, ιK (μ i / c) • F i) : ℍ → ℂ)).coeff 0 = ιO (1 + a₀) := by
    rw [hcoef]
    simp only [hq0, ← map_mul, ← map_sum]
    have hsum : (∑ i, μ i / c * x i) = 1 + algebraMap O' K a₀ := by
      rw [← ha₀e, Finset.sum_div]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; simp [ιO]
  have hpos (n : ℕ) (hn : 1 ≤ n) : ∃ d : O',
      (qExpansion 1 (⇑(∑ i, ιK (μ i / c) • F i) : ℍ → ℂ)).coeff n = ιO (ϖ * d) := by
    have hterm (j : β) : ∃ a ∈ maximalIdeal O', (∑ i, μ i * v n j i) / c = algebraMap O' K a :=
      hm _ (hv n j)
    choose a ha ha' using hterm
    choose d hd using fun j ↦ Ideal.mem_span_singleton'.mp (hmax ▸ ha j)
    refine ⟨∑ j ∈ S n, d j, ?_⟩
    rw [hcoef, Finset.mul_sum, map_sum]
    simp only [hqn _ n hn, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum : (∑ i, ιK (μ i / c) * ιK (v n j i)) = ιK ((∑ i, μ i * v n j i) / c) := by
      rw [Finset.sum_div, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← map_mul]; congr 1; ring
    rw [hsum, ha', ← hd j]
    simp only [ιO, RingHom.comp_apply, mul_comm]
  have hd_all : ∀ n : ℕ, ∃ d : O', 1 ≤ n →
      (qExpansion 1 (⇑(∑ i, ιK (μ i / c) • F i) : ℍ → ℂ)).coeff n = ιO (ϖ * d) := fun n ↦
    if hn : 1 ≤ n then
      let ⟨d, hd⟩ := hpos n hn
      ⟨d, fun _ ↦ hd⟩
    else ⟨0, fun hn' ↦ absurd hn' hn⟩
  choose d hd' using hd_all
  let cs : ℕ → O' := fun n ↦ if n = 0 then 1 + a₀ else ϖ * d n
  refine ⟨PowerSeries.mk cs, ?_, ?_⟩
  · rw [Ideal.mem_span_singleton]
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.mp (hmax ▸ ha₀)
    refine ⟨PowerSeries.mk fun n ↦ if n = 0 then e else d n, ?_⟩
    ext n
    cases n with
    | zero => simp [cs, ← he, mul_comm]
    | succ n => simp [cs, PowerSeries.coeff_C_mul]
  · ext n
    rw [PowerSeries.coeff_map]
    cases n with
    | zero => simp only [cs, PowerSeries.coeff_mk]; exact hc0
    | succ n =>
      simp only [cs, PowerSeries.coeff_mk, Nat.succ_ne_zero, ite_false]
      exact hd' (n + 1) (by omega)

end LambdaGood

end Lib.HilbertModularForms.Silliman.Dyadic
