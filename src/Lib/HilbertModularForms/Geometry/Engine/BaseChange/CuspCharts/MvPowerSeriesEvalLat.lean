module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormFiltration
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Formal `MvPowerSeries` Evaluation into `FormalRingQ0Lat` (`M2a`)

Constructs the ring homomorphism
`mvPowerSeriesEvalLat : MvPowerSeries (Fin K) O →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O`
sending `X j ↦ y j` whenever every `y j` has zero constant term, using ONLY the `ℕ`-valued
superadditive norm filtration `posNormInt`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section MvPowerSeriesEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Total degree of a finitely supported multi-index `α : Fin K →₀ ℕ`. -/
def expDeg {K : ℕ} (α : Fin K →₀ ℕ) : ℕ := α.sum fun _ n ↦ n

lemma expDeg_zero {K : ℕ} : expDeg (0 : Fin K →₀ ℕ) = 0 := by simp [expDeg]

lemma expDeg_single {K : ℕ} (j : Fin K) (n : ℕ) : expDeg (Finsupp.single j n) = n := by
  simp [expDeg]

lemma expDeg_add {K : ℕ} (α β : Fin K →₀ ℕ) : expDeg (α + β) = expDeg α + expDeg β := by
  simp only [expDeg]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib]

lemma expDeg_mono {K : ℕ} {α β : Fin K →₀ ℕ} (h : α ≤ β) : expDeg α ≤ expDeg β := by
  simp only [expDeg]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact Finset.sum_le_sum fun j _ ↦ h j

lemma le_expDeg {K : ℕ} (α : Fin K →₀ ℕ) (j : Fin K) : α j ≤ expDeg α := by
  rw [expDeg, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  exact Finset.single_le_sum (f := fun i : Fin K ↦ α i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Finite set of all multi-indices `α : Fin K →₀ ℕ` of total degree `≤ N`. -/
def boundedExps (K N : ℕ) : Finset (Fin K →₀ ℕ) :=
  (Finset.univ.image fun f : Fin K → Fin (N + 1) ↦
    Finsupp.equivFunOnFinite.symm fun j ↦ (f j).1).filter fun α ↦ expDeg α ≤ N

lemma mem_boundedExps {K N : ℕ} {α : Fin K →₀ ℕ} : α ∈ boundedExps K N ↔ expDeg α ≤ N := by
  simp only [boundedExps, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
    and_iff_right_iff_imp]
  intro hle
  refine ⟨fun j ↦ ⟨α j, Nat.lt_succ_of_le ((le_expDeg α j).trans hle)⟩, ?_⟩
  ext j; rfl

/-- Finite set of all multi-indices `α : Fin K →₀ ℕ` of exact total degree `d`. -/
def exactDegExps (K d : ℕ) : Finset (Fin K →₀ ℕ) :=
  (boundedExps K d).filter fun α ↦ expDeg α = d

lemma mem_exactDegExps {K d : ℕ} {α : Fin K →₀ ℕ} : α ∈ exactDegExps K d ↔ expDeg α = d := by
  simp only [exactDegExps, Finset.mem_filter, mem_boundedExps, and_iff_right_iff_imp]
  exact le_of_eq

/-- Monomial power `∏ j, (y j) ^ (α j)` in any commutative monoid. -/
def monomPow {R : Type*} [CommMonoid R] {K : ℕ} (y : Fin K → R) (α : Fin K →₀ ℕ) : R :=
  ∏ j : Fin K, (y j) ^ (α j)

lemma monomPow_zero {R : Type*} [CommMonoid R] {K : ℕ} (y : Fin K → R) :
    monomPow y 0 = 1 := by simp [monomPow]

lemma monomPow_add {R : Type*} [CommMonoid R] {K : ℕ} (y : Fin K → R) (α β : Fin K →₀ ℕ) :
    monomPow y (α + β) = monomPow y α * monomPow y β := by
  simp only [monomPow, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]

lemma monomPow_single {R : Type*} [CommMonoid R] {K : ℕ} (y : Fin K → R) (j : Fin K) (n : ℕ) :
    monomPow y (Finsupp.single j n) = (y j) ^ n := by
  rw [monomPow, Finset.prod_eq_single j]
  · simp
  · intro i _ hij; simp [Finsupp.single_eq_of_ne hij]
  · intro h; exact absurd (Finset.mem_univ j) h

lemma coeff_mul_vanish_of_lt {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O]
    {f g : FormalRingQ0Lat L M_hi hL_hi U hU hUL O} {a b : ℕ}
    (hf : ∀ lam, posNormInt M_hi lam < a → f.1.1.coeff lam = 0)
    (hg : ∀ lam, posNormInt M_hi lam < b → g.1.1.coeff lam = 0)
    (lam : PosSupport M_hi) (hlam : posNormInt M_hi lam < a + b) :
    (f * g).1.1.coeff lam = 0 := by
  change ∑ p ∈ posPairs M_hi lam, f.1.1.coeff p.1 * g.1.1.coeff p.2 = 0
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
  have hge : posNormInt M_hi p.1 + posNormInt M_hi p.2 ≤ posNormInt M_hi lam := by
    rw [← hadd]; exact posNormInt_add_ge M_hi p.1 p.2
  by_cases h1 : posNormInt M_hi p.1 < a
  · rw [hf p.1 h1, zero_mul]
  · rw [hg p.2 (by omega), mul_zero]

lemma coeff_monomPow_vanish {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    {y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O}
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0)
    (α : Fin K →₀ ℕ) (lam : PosSupport M_hi) (hlam : posNormInt M_hi lam < expDeg α) :
    (monomPow y α).1.1.coeff lam = 0 := by
  induction α using Finsupp.induction generalizing lam with
  | zero => rw [expDeg_zero] at hlam; omega
  | single_add j n α hj hn ih =>
    rw [expDeg_add, expDeg_single] at hlam
    rw [monomPow_add, monomPow_single]
    have hpow : ∀ m : ℕ, ∀ ν, posNormInt M_hi ν < m → ((y j) ^ m).1.1.coeff ν = 0 := by
      intro m
      induction m with
      | zero => intro ν h; omega
      | succ m ihm =>
        intro ν h
        rw [pow_succ]
        refine coeff_mul_vanish_of_lt ihm (fun μ hμ ↦ ?_) ν h
        have hμ0 : μ = PosSupport.zero M_hi :=
          (posNormInt_eq_zero_iff M_hi μ).mp (by omega)
        rw [hμ0]; exact hy j
    exact coeff_mul_vanish_of_lt (hpow n) ih lam hlam

/-- Algebraic `MvPowerSeries` evaluation homomorphism `O[[X_1, ..., X_K]] →+* FormalRingQ0Lat`
sending `X_j ↦ y_j` whenever every `y_j` has zero constant term. -/
def mvPowerSeriesEvalLat {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0) :
    MvPowerSeries (Fin K) O →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O where
  toFun P :=
    ⟨⟨⟨fun lam ↦ ∑ α ∈ boundedExps K (posNormInt M_hi lam),
          MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff lam⟩,
      fun u ↦ by
        ext lam
        change ∑ α ∈ boundedExps K (posNormInt M_hi
          (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam)),
            MvPowerSeries.coeff α P *
              (monomPow y α).1.1.coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) lam) = _
        rw [posNormInt_smulUnit]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        exact congrArg (MvPowerSeries.coeff α P * ·) (coeff_smulUnit_eq (monomPow y α) u⁻¹ lam)⟩,
      fun lam hlam ↦ Finset.sum_eq_zero fun α _ ↦ by rw [(monomPow y α).2 lam hlam, mul_zero]⟩
  map_zero' := Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ by
    change ∑ α ∈ boundedExps K (posNormInt M_hi lam), (0 : O) * _ = 0; simp)))
  map_one' := Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ by
    change ∑ α ∈ boundedExps K (posNormInt M_hi lam),
      MvPowerSeries.coeff α (1 : MvPowerSeries (Fin K) O) * (monomPow y α).1.1.coeff lam =
        (1 : FormalRingQ0Lat L M_hi hL_hi U hU hUL O).1.1.coeff lam
    rw [Finset.sum_eq_single (0 : Fin K →₀ ℕ)]
    · rw [MvPowerSeries.coeff_zero_one, one_mul, monomPow_zero]
    · intro α _ hα0; rw [MvPowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hα0), zero_mul]
    · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_zero]; exact Nat.zero_le _)) hnot)))
  map_add' P Q := Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ by
    change ∑ α ∈ boundedExps K (posNormInt M_hi lam),
      MvPowerSeries.coeff α (P + Q) * (monomPow y α).1.1.coeff lam =
      (∑ α ∈ boundedExps K (posNormInt M_hi lam), MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff lam) +
      (∑ α ∈ boundedExps K (posNormInt M_hi lam), MvPowerSeries.coeff α Q * (monomPow y α).1.1.coeff lam)
    simp_rw [map_add, add_mul, Finset.sum_add_distrib])))
  map_mul' P Q := Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ by
    let N := posNormInt M_hi lam
    change ∑ γ ∈ boundedExps K N, MvPowerSeries.coeff γ (P * Q) * (monomPow y γ).1.1.coeff lam =
      ∑ p ∈ posPairs M_hi lam,
        (∑ α ∈ boundedExps K (posNormInt M_hi p.1), MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff p.1) *
        (∑ β ∈ boundedExps K (posNormInt M_hi p.2), MvPowerSeries.coeff β Q * (monomPow y β).1.1.coeff p.2)
    have hp_expand (p : PosSupport M_hi × PosSupport M_hi) (hp : p ∈ posPairs M_hi lam) :
        (∑ α ∈ boundedExps K (posNormInt M_hi p.1), MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff p.1) *
        (∑ β ∈ boundedExps K (posNormInt M_hi p.2), MvPowerSeries.coeff β Q * (monomPow y β).1.1.coeff p.2) =
        (∑ α ∈ boundedExps K N, MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff p.1) *
        (∑ β ∈ boundedExps K N, MvPowerSeries.coeff β Q * (monomPow y β).1.1.coeff p.2) := by
      have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
      have hge := posNormInt_add_ge M_hi p.1 p.2; rw [hadd] at hge
      congr 1
      · refine Finset.sum_subset (fun α hα ↦ mem_boundedExps.mpr ((mem_boundedExps.mp hα).trans (by omega)))
          fun α _ hα ↦ by
            rw [mem_boundedExps, not_le] at hα
            rw [coeff_monomPow_vanish hy α p.1 hα, mul_zero]
      · refine Finset.sum_subset (fun β hβ ↦ mem_boundedExps.mpr ((mem_boundedExps.mp hβ).trans (by omega)))
          fun β _ hβ ↦ by
            rw [mem_boundedExps, not_le] at hβ
            rw [coeff_monomPow_vanish hy β p.2 hβ, mul_zero]
    rw [Finset.sum_congr rfl hp_expand]
    have hrhs : ∑ p ∈ posPairs M_hi lam,
        (∑ α ∈ boundedExps K N, MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff p.1) *
        (∑ β ∈ boundedExps K N, MvPowerSeries.coeff β Q * (monomPow y β).1.1.coeff p.2) =
        ∑ α ∈ boundedExps K N, ∑ β ∈ boundedExps K N,
          (MvPowerSeries.coeff α P * MvPowerSeries.coeff β Q) * (monomPow y (α + β)).1.1.coeff lam := by
      simp_rw [Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [monomPow_add]
      change ∑ p ∈ posPairs M_hi lam,
        MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff p.1 *
          (MvPowerSeries.coeff β Q * (monomPow y β).1.1.coeff p.2) =
        MvPowerSeries.coeff α P * MvPowerSeries.coeff β Q *
          ∑ p ∈ posPairs M_hi lam, (monomPow y α).1.1.coeff p.1 * (monomPow y β).1.1.coeff p.2
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrhs]
    simp_rw [MvPowerSeries.coeff_mul, Finset.sum_mul]
    have hlhs : ∑ γ ∈ boundedExps K N, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ,
        MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q * (monomPow y γ).1.1.coeff lam =
        ∑ γ ∈ boundedExps K N, ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ,
        MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q * (monomPow y (ab.1 + ab.2)).1.1.coeff lam :=
      Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun ab hab ↦ by
        rw [Finset.HasAntidiagonal.mem_antidiagonal.mp hab]
    rw [hlhs, ← Finset.sum_product']
    symm
    have hkill : ∑ ab ∈ boundedExps K N ×ˢ boundedExps K N,
        (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q) * (monomPow y (ab.1 + ab.2)).1.1.coeff lam =
        ∑ ab ∈ (boundedExps K N ×ˢ boundedExps K N).filter (fun ab ↦ ab.1 + ab.2 ∈ boundedExps K N),
        (MvPowerSeries.coeff ab.1 P * MvPowerSeries.coeff ab.2 Q) * (monomPow y (ab.1 + ab.2)).1.1.coeff lam := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ab _ hnot ↦ ?_
      have hgt : N < expDeg (ab.1 + ab.2) := by
        simp only [Finset.mem_filter, mem_boundedExps, not_and, not_le] at hnot
        exact hnot ‹_›
      rw [coeff_monomPow_vanish hy (ab.1 + ab.2) lam hgt, mul_zero]
    rw [hkill, Finset.sum_sigma']
    refine Finset.sum_bij (fun ab _ ↦ ⟨ab.1 + ab.2, ab⟩)
      (fun ab hab ↦ by
        rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨(Finset.mem_filter.mp hab).2, rfl⟩)
      (fun _ _ _ _ h ↦ by simpa using congrArg Sigma.snd h)
      (fun x hx ↦ by
        rw [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hx
        refine ⟨x.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩, ?_⟩
        · have hN := mem_boundedExps.mp hx.1; rw [← hx.2, expDeg_add] at hN
          exact mem_boundedExps.mpr (by omega)
        · have hN := mem_boundedExps.mp hx.1; rw [← hx.2, expDeg_add] at hN
          exact mem_boundedExps.mpr (by omega)
        · rw [hx.2]; exact hx.1
        · exact Sigma.ext hx.2 (heq_of_eq rfl))
      (fun _ _ ↦ rfl))))

lemma coeff_mvPowerSeriesEvalLat {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0)
    (P : MvPowerSeries (Fin K) O) (lam : PosSupport M_hi) :
    (mvPowerSeriesEvalLat y hy P).1.1.coeff lam =
      ∑ α ∈ boundedExps K (posNormInt M_hi lam),
        MvPowerSeries.coeff α P * (monomPow y α).1.1.coeff lam := rfl

lemma mvPowerSeriesEvalLat_C {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0) (r : O) :
    mvPowerSeriesEvalLat y hy (MvPowerSeries.C r) = FormalRingQ0Lat.constHom O r := by
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ ?_)))
  rw [coeff_mvPowerSeriesEvalLat y hy]
  change ∑ α ∈ boundedExps K (posNormInt M_hi lam),
    MvPowerSeries.coeff α (MvPowerSeries.C r) * (monomPow y α).1.1.coeff lam =
      if lam = PosSupport.zero M_hi then r else 0
  rw [Finset.sum_eq_single (0 : Fin K →₀ ℕ)]
  · rw [MvPowerSeries.coeff_zero_C, monomPow_zero]
    change r * (if lam = PosSupport.zero M_hi then 1 else 0) = _
    split_ifs <;> simp
  · intro α _ hα0
    rw [MvPowerSeries.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h hα0, zero_mul]
  · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_zero]; exact Nat.zero_le _)) hnot

lemma mvPowerSeriesEvalLat_X {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} {O : Type*} [CommRing O] {K : ℕ}
    (y : Fin K → FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (hy : ∀ j, (y j).1.1.coeff (PosSupport.zero M_hi) = 0) (j : Fin K) :
    mvPowerSeriesEvalLat y hy (MvPowerSeries.X j) = y j := by
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ ?_)))
  rw [coeff_mvPowerSeriesEvalLat y hy]
  by_cases h0 : lam = PosSupport.zero M_hi
  · subst h0; rw [hy j]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hα : α = Finsupp.single j 1
    · subst hα; rw [monomPow_single, pow_one, hy j, mul_zero]
    · rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hα, zero_mul]
  · have hpos : 1 ≤ posNormInt M_hi lam := posNormInt_pos_of_ne_zero M_hi h0
    rw [Finset.sum_eq_single (Finsupp.single j 1)]
    · rw [MvPowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        monomPow_single, pow_one]
    · intro α _ hα
      rw [MvPowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ absurd h hα, zero_mul]
    · intro hnot; exact absurd (mem_boundedExps.mpr (by rw [expDeg_single]; exact hpos)) hnot

end MvPowerSeriesEval

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
