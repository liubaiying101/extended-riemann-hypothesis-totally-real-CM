module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MinNormThetaPower
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Norm-Growth Bounds for Powers of `FormalRingQ0Lat.augIdeal`

Provides `posNormReal_rpow_add_le'` and `pow_augIdeal_posNormReal_le` for arbitrary base rings `A`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp

section NormBounds

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma prod_rpow_eq_rpow_prod' {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Real.mul_rpow (hf i (Finset.mem_insert_self i s))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma prod_le_prod_nn' {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_le_mul (hfg i (Finset.mem_insert_self _ _))
      (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
        (fun j hj ↦ hfg j (Finset.mem_insert_of_mem hj)))
      (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      ((hf i (Finset.mem_insert_self _ _)).trans (hfg i (Finset.mem_insert_self _ _)))

lemma posNormReal_rpow_add_le' {M₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {a b : PosSupport M₁} (ha : a ≠ PosSupport.zero M₁) (hb : b ≠ PosSupport.zero M₁) :
    posNormReal a ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) +
        posNormReal b ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) ≤
      posNormReal (a.add b) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  have hg_pos : (0 : ℝ) < g := by
    dsimp only [g]; rw [card_infinitePlace_eq_finrank]
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have ha_pos (w : InfinitePlace F) : 0 < realEmb w a.1 :=
    isTotallyPositive_iff.mp (a.2.2.resolve_left fun h ↦ ha (Subtype.ext h)) w
      (IsTotallyReal.isReal w)
  have hb_pos (w : InfinitePlace F) : 0 < realEmb w b.1 :=
    isTotallyPositive_iff.mp (b.2.2.resolve_left fun h ↦ hb (Subtype.ext h)) w
      (IsTotallyReal.isReal w)
  have hs_pos (w : InfinitePlace F) : 0 < realEmb w (a.add b).1 := by
    change 0 < realEmb w (a.1 + b.1); rw [map_add]; exact add_pos (ha_pos w) (hb_pos w)
  have hwt_sum : ∑ _ : InfinitePlace F, (1 : ℝ) / g = 1 := by simp [g, hg_pos.ne']
  have hga := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / g)
    (fun w ↦ realEmb w a.1 / realEmb w (a.add b).1) (fun _ _ ↦ by positivity) hwt_sum
    (fun w _ ↦ div_nonneg (ha_pos w).le (hs_pos w).le)
  have hgb := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ ↦ (1 : ℝ) / g)
    (fun w ↦ realEmb w b.1 / realEmb w (a.add b).1) (fun _ _ ↦ by positivity) hwt_sum
    (fun w _ ↦ div_nonneg (hb_pos w).le (hs_pos w).le)
  have hS_pos : 0 < posNormReal (a.add b) := Finset.prod_pos fun w _ ↦ hs_pos w
  rw [prod_rpow_eq_rpow_prod' _ _ (fun w _ ↦ div_nonneg (ha_pos w).le (hs_pos w).le),
    Finset.prod_div_distrib] at hga
  rw [prod_rpow_eq_rpow_prod' _ _ (fun w _ ↦ div_nonneg (hb_pos w).le (hs_pos w).le),
    Finset.prod_div_distrib] at hgb
  change (posNormReal a / posNormReal (a.add b)) ^ (1 / (g : ℝ)) ≤ _ at hga
  change (posNormReal b / posNormReal (a.add b)) ^ (1 / (g : ℝ)) ≤ _ at hgb
  rw [Real.div_rpow (posNormReal_nonneg a) hS_pos.le] at hga
  rw [Real.div_rpow (posNormReal_nonneg b) hS_pos.le] at hgb
  have hsum_ab : ∑ w : InfinitePlace F, (1 : ℝ) / g * (realEmb w a.1 / realEmb w (a.add b).1) +
      ∑ w : InfinitePlace F, (1 : ℝ) / g * (realEmb w b.1 / realEmb w (a.add b).1) = 1 := by
    rw [← Finset.sum_add_distrib]; simp_rw [← mul_add, ← add_div]
    have h1 (w : InfinitePlace F) :
        (realEmb w a.1 + realEmb w b.1) / realEmb w (a.add b).1 = 1 := by
      rw [← map_add (realEmb w)]; exact div_self (hs_pos w).ne'
    simpa [h1, mul_one] using hwt_sum
  have hle := add_le_add hga hgb
  rwa [hsum_ab, ← add_div, div_le_one (Real.rpow_pos_of_pos hS_pos _)] at hle

lemma pow_augIdeal_posNormReal_le
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (A : Type*) [CommRing A]
    (M : ℕ) (f : FormalRingQ0Lat L M_hi hL U hU hUL A)
    (hf : f ∈ FormalRingQ0Lat.augIdeal A ^ M)
    (ν : PosSupport M_hi) (hν : f.1.1.coeff ν ≠ 0) :
    (M : ℝ) ≤ (posNormScale M_hi * posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := by
  let gR := Fintype.card (InfinitePlace F)
  induction M generalizing f ν with
  | zero => simpa using Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (posNormReal_nonneg ν)) _
  | succ M ih =>
    rw [pow_succ] at hf
    suffices H : ∀ (x : FormalRingQ0Lat L M_hi hL U hU hUL A),
        x ∈ FormalRingQ0Lat.augIdeal A ^ M * FormalRingQ0Lat.augIdeal A →
        ∀ ν : PosSupport M_hi, x.1.1.coeff ν ≠ 0 →
          ((M + 1 : ℕ) : ℝ) ≤ (posNormScale M_hi * posNormReal ν) ^ (1 / (gR : ℝ)) from
      H f hf ν hν
    intro x hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ν hν ↦ ?_) (fun u v hu hv ν hν ↦ ?_)
    · change ∑ p ∈ posPairs M_hi ν, a.1.1.coeff p.1 * b.1.1.coeff p.2 ≠ 0 at hν
      obtain ⟨⟨ν₁, ν₂⟩, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hν
      have hν₁ := left_ne_zero_of_mul hne
      have hν₂ := right_ne_zero_of_mul hne
      have hne₂ : ν₂ ≠ PosSupport.zero M_hi := fun h0 ↦ hν₂ (by rw [h0]; exact hb)
      have hsc_pos : (0 : ℝ) < posNormScale M_hi := Nat.cast_pos.mpr (posNormScale_pos M_hi)
      have h1_le : (1 : ℝ) ≤ (posNormScale M_hi * posNormReal ν₂) ^ (1 / (gR : ℝ)) := by
        have h1 := mul_pos hsc_pos (posNormReal_pos hne₂)
        rw [posNormReal_eq_div_scale, mul_div_cancel₀ _ hsc_pos.ne'] at h1 ⊢
        exact Real.one_le_rpow (by exact_mod_cast (by exact_mod_cast h1 : 0 < posNormInt M_hi ν₂))
          (by positivity)
      have hp_add : ν₁.add ν₂ = ν := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      by_cases hM0 : M = 0
      · subst hM0; simp only [zero_add, Nat.cast_one]
        have hle_real : posNormReal ν₂ ≤ posNormReal ν := prod_le_prod_nn' Finset.univ
          (fun w _ ↦ (isTotallyPositive_iff.mp
            (ν₂.2.2.resolve_left fun h ↦ hne₂ (Subtype.ext h)) w (IsTotallyReal.isReal w)).le)
          fun w _ ↦ by
            have hnn1 : 0 ≤ realEmb w ν₁.1 := by
              rcases ν₁.2.2 with h0 | hp1 <;>
                [simp [h0]; exact (isTotallyPositive_iff.mp hp1 w (IsTotallyReal.isReal w)).le]
            rw [← hp_add]; change realEmb w ν₂.1 ≤ realEmb w (ν₁.1 + ν₂.1)
            rw [map_add]; linarith
        exact h1_le.trans (Real.rpow_le_rpow (mul_nonneg hsc_pos.le (posNormReal_pos hne₂).le)
          (mul_le_mul_of_nonneg_left hle_real hsc_pos.le) (by positivity))
      · have hne₁ : ν₁ ≠ PosSupport.zero M_hi := fun h0 ↦
          hν₁ (by have ha1 : a ∈ FormalRingQ0Lat.augIdeal A := Ideal.pow_le_self hM0 ha; rw [h0]; exact ha1)
        have hne_ν : ν ≠ PosSupport.zero M_hi := fun h0 ↦
          (add_pos (isTotallyPositive_iff.mp (ν₁.2.2.resolve_left fun h ↦ hne₁ (Subtype.ext h))
              (Classical.arbitrary _) (IsTotallyReal.isReal _))
            (isTotallyPositive_iff.mp (ν₂.2.2.resolve_left fun h ↦ hne₂ (Subtype.ext h))
              (Classical.arbitrary _) (IsTotallyReal.isReal _))).ne'
            (by have hv := congrArg (fun x : PosSupport M_hi ↦ realEmb (Classical.arbitrary _) x.1)
                  (hp_add.trans h0)
                rwa [show (PosSupport.zero M_hi).1 = (0 : F) from rfl, map_zero,
                  show (ν₁.add ν₂).1 = ν₁.1 + ν₂.1 from rfl, map_add] at hv)
        rw [Nat.cast_add, Nat.cast_one]
        calc (M + 1 : ℝ)
            ≤ (posNormScale M_hi * posNormReal ν₁) ^ (1 / (gR : ℝ)) +
                (posNormScale M_hi * posNormReal ν₂) ^ (1 / (gR : ℝ)) := by linarith [ih a ha ν₁ hν₁]
          _ = (posNormScale M_hi) ^ (1 / (gR : ℝ)) *
                (posNormReal ν₁ ^ (1 / (gR : ℝ)) + posNormReal ν₂ ^ (1 / (gR : ℝ))) := by
              rw [Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne₁).le,
                Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne₂).le, ← mul_add]
          _ ≤ (posNormScale M_hi) ^ (1 / (gR : ℝ)) * posNormReal ν ^ (1 / (gR : ℝ)) :=
              mul_le_mul_of_nonneg_left (hp_add ▸ posNormReal_rpow_add_le' hne₁ hne₂) (by positivity)
          _ = (posNormScale M_hi * posNormReal ν) ^ (1 / (gR : ℝ)) :=
              (Real.mul_rpow (Nat.cast_nonneg _) (posNormReal_pos hne_ν).le).symm
    · by_cases hu0 : u.1.1.coeff ν = 0
      · exact hv ν (by change u.1.1.coeff ν + v.1.1.coeff ν ≠ 0 at hν; rwa [hu0, zero_add] at hν)
      · exact hu ν hu0

omit [NumberField.IsTotallyReal F] in
/-- Any invertible fractional ideal `M_lo` of `𝓞 F` contains a positive integer `d₁ : ℕ`. -/
theorem exists_pos_nat_mem_fracIdeal (M_lo : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ d₁ : ℕ, 0 < d₁ ∧ (d₁ : F) ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
  have hM_ne : (M_lo : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero M_lo
  obtain ⟨y, hy_mem, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ≠ ⊥ from fun hbot ↦
      hM_ne (FractionalIdeal.ext fun x ↦ by
        change x ∈ ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↔ x ∈ (0 : FractionalIdeal (𝓞 F)⁰ F)
        rw [hbot, Submodule.mem_bot, FractionalIdeal.mem_zero_iff]))
  obtain ⟨d₁, b, hd₁_pos, hb⟩ := exists_pos_nat_mul_mem_ringOfIntegers y⁻¹
  refine ⟨d₁, hd₁_pos, ?_⟩
  have hmul : (d₁ : F) = (b : F) * y := by
    rw [hb, mul_assoc, inv_mul_cancel₀ hy_ne, mul_one]
  rw [hmul]
  exact ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem b hy_mem

end NormBounds

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
