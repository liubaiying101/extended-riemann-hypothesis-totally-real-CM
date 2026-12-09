module

public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# Normed-Field Structure on the Fraction Field of a Complete DVR

Bridges any discrete valuation ring `V` with fraction field `E` to Mathlib/TauCeti's
nonarchimedean normed-field API via the type synonym `DVRFrac V E := WithVal (dvrValuation V E)`,
without polluting global typeclass synthesis on `E`.

## Main Definitions

* `Lib.AlgebraicGeometry.Degeneration.dvrValuation`: the normalized `ℤᵐ⁰`-valued discrete
  valuation on `E` induced by `IsDiscreteValuationRing.maximalIdeal V`.
* `Lib.AlgebraicGeometry.Degeneration.dvrValued`: the explicit `Valued E ℤᵐ⁰` structure.
* `Lib.AlgebraicGeometry.Degeneration.DVRFrac`: the type synonym `WithVal (dvrValuation V E)`
  carrying `NontriviallyNormedField`, `IsUltrametricDist`, and (when `V` is adically complete)
  `CompleteSpace`.

## Main Results

* Norm characterization lemmas for elements of `V` and uniformizers `ϖ`
  (`norm_algebraMap_le_one`, `norm_algebraMap_eq_one_iff`, `norm_algebraMap_lt_one_iff`,
  `norm_uniformizer_eq`, `norm_le_one_iff_mem_range`, `norm_le_pow_iff`).
* `Lib.AlgebraicGeometry.Degeneration.completeSpace_dvrFrac`: completeness of `DVRFrac V E` when `V`
  is `maximalIdeal V`-adically complete.
* `Lib.AlgebraicGeometry.Degeneration.isAdicComplete_of_moduleFinite_local`: adic completeness of a
  finite local extension of a complete Noetherian local ring.
-/

@[expose] public section

namespace Lib.AlgebraicGeometry.Degeneration

open IsDedekindDomain IsLocalRing WithZero WithZeroMulInt
open scoped NNReal

section Valuation

variable (V E : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- The canonical `ℤᵐ⁰`-valued discrete valuation on the fraction field `E` of a DVR `V`,
sending a uniformizer to `WithZero.exp (-1)`. -/
noncomputable def dvrValuation : Valuation E ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal V).valuation E

/-- The explicit `Valued E ℤᵐ⁰` structure induced by `dvrValuation V E` (not registered as a
global instance to avoid polluting typeclass search on arbitrary fields). -/
@[instance_reducible]
noncomputable def dvrValued : Valued E ℤᵐ⁰ :=
  Valued.mk' (dvrValuation V E)

/-- On elements of `V`, `dvrValuation V E` agrees with `IsDiscreteValuationRing.addVal V`. -/
theorem dvrValuation_algebraMap {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Field E] [Algebra V E] [IsFractionRing V E] (a : V) :
    dvrValuation V E (algebraMap V E a) =
      (ENat.recTopCoe 0 (WithZero.coe <| Multiplicative.ofAdd <| Nat.cast ·)
        (IsDiscreteValuationRing.addVal V a))⁻¹ := by
  rw [dvrValuation, HeightOneSpectrum.valuation_of_algebraMap,
    IsDiscreteValuationRing.intValuation_maximalIdeal]

/-- On a uniformizer `ϖ` of `V`, `dvrValuation V E` takes the value `WithZero.exp (-1)`. -/
theorem dvrValuation_uniformizer {V E : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field E] [Algebra V E] [IsFractionRing V E]
    {ϖ : V} (hϖ : Irreducible ϖ) :
    dvrValuation V E (algebraMap V E ϖ) = exp (-1 : ℤ) := by
  rw [dvrValuation_algebraMap, IsDiscreteValuationRing.addVal_uniformizer hϖ]
  rfl

/-- `RankOne` instance on `dvrValuation V E`, sending `exp (-1)` to `1 / 2 : ℝ≥0`. -/
noncomputable instance instRankOneDVRValuation : (dvrValuation V E).RankOne where
  hom' := (toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    refine ⟨algebraMap V E ϖ, ?_, ?_⟩
    · rw [dvrValuation_uniformizer hϖ]
      exact exp_ne_zero
    · rw [dvrValuation_uniformizer hϖ]
      simp

end Valuation

section NormedField

variable (V E : Type*) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- Type synonym for `E` equipped with the normed-field structure induced by `dvrValuation V E`
(sending uniformizers to norm `1 / 2`). -/
abbrev DVRFrac : Type _ := WithVal (dvrValuation V E)

/-- `RankOne` instance on `Valued.v` for `DVRFrac V E`, sending `exp (-1)` to `1 / 2 : ℝ≥0`. -/
noncomputable instance instRankOneDVRFrac :
    (Valued.v : Valuation (DVRFrac V E) ℤᵐ⁰).RankOne where
  hom' := (toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0)).comp MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := (toNNReal_strictMono (by norm_num : (1 : ℝ≥0) < 2)).comp
    MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
    refine ⟨algebraMap V (DVRFrac V E) ϖ, ?_, ?_⟩
    · change dvrValuation V E (algebraMap V E ϖ) ≠ 0
      rw [dvrValuation_uniformizer hϖ]
      exact exp_ne_zero
    · change dvrValuation V E (algebraMap V E ϖ) ≠ 1
      rw [dvrValuation_uniformizer hϖ]
      simp

/-- Nontrivially normed field structure on `DVRFrac V E` induced by `Valued.toNontriviallyNormedField`. -/
noncomputable instance instNontriviallyNormedFieldDVRFrac :
    NontriviallyNormedField (DVRFrac V E) :=
  Valued.toNontriviallyNormedField (DVRFrac V E) ℤᵐ⁰

/-- Ultrametric distance instance on `DVRFrac V E`. -/
instance instIsUltrametricDistDVRFrac : IsUltrametricDist (DVRFrac V E) :=
  ⟨fun x y z ↦ by
    refine (Valuation.norm_add_le _ (x - y) (y - z)).trans_eq' ?_
    simp only [sub_add_sub_cancel]
    rfl⟩

end NormedField

section NormLemmas

variable {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- Explicit formula for the norm on `DVRFrac V E` in terms of `Valued.v`. -/
theorem norm_dvrFrac_def (x : DVRFrac V E) :
    ‖x‖ = (toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0) (Valued.v x) : ℝ) := by
  rw [Valued.toNormedField.norm_def]
  change ((toNNReal (by norm_num : (2 : ℝ≥0) ≠ 0) (MonoidWithZeroHom.ValueGroup₀.embedding
    (Valued.v.restrict x)) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]

/-- Elements of `V` have norm at most `1` in `DVRFrac V E`. -/
theorem norm_algebraMap_le_one (a : V) : ‖algebraMap V (DVRFrac V E) a‖ ≤ 1 := by
  rw [Valued.toNormedField.norm_le_one_iff]
  exact HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal V) a

/-- An element of `V` has norm `1` in `DVRFrac V E` if and only if it is a unit of `V`. -/
theorem norm_algebraMap_eq_one_iff (a : V) :
    ‖algebraMap V (DVRFrac V E) a‖ = 1 ↔ IsUnit a := by
  rw [Valued.toNormedField.norm_eq_one_iff]
  change dvrValuation V E (algebraMap V E a) = 1 ↔ IsUnit a
  rw [← not_iff_not, ← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
    ← TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem E a]
  exact (HeightOneSpectrum.valuation_le_one (IsDiscreteValuationRing.maximalIdeal V) a).lt_iff_ne.symm

/-- An element of `V` has norm `< 1` in `DVRFrac V E` if and only if it lies in the maximal ideal. -/
theorem norm_algebraMap_lt_one_iff (a : V) :
    ‖algebraMap V (DVRFrac V E) a‖ < 1 ↔ a ∈ IsLocalRing.maximalIdeal V := by
  rw [Valued.toNormedField.norm_lt_one_iff]
  exact TauCeti.IsDiscreteValuationRing.valuation_algebraMap_lt_one_iff_mem E a

/-- A uniformizer of `V` has norm `1 / 2` in `DVRFrac V E`. -/
theorem norm_uniformizer_eq {ϖ : V} (hϖ : Irreducible ϖ) :
    ‖algebraMap V (DVRFrac V E) ϖ‖ = (1 / 2 : ℝ) := by
  rw [norm_dvrFrac_def]
  have hv : Valued.v (algebraMap V (DVRFrac V E) ϖ) = exp (-1 : ℤ) :=
    dvrValuation_uniformizer hϖ
  rw [hv, toNNReal_neg_apply (by norm_num : (2 : ℝ≥0) ≠ 0) exp_ne_zero, log_exp, zpow_neg_one]
  norm_num

/-- An element of `DVRFrac V E` has norm `≤ 1` if and only if it lies in the image of `V`. -/
theorem norm_le_one_iff_mem_range (x : DVRFrac V E) :
    ‖x‖ ≤ 1 ↔ ∃ a : V, algebraMap V (DVRFrac V E) a = x := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rw [Valued.toNormedField.norm_le_one_iff] at hx
    obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := V) (K := E) hx
    exact ⟨a, WithVal.ofVal_injective _ ha⟩
  · rintro ⟨a, rfl⟩
    exact norm_algebraMap_le_one a

/-- For a uniformizer `ϖ`, an element `a : V` has norm `≤ (1 / 2) ^ n` iff `ϖ ^ n ∣ a`. -/
theorem norm_le_pow_iff {ϖ : V} (hϖ : Irreducible ϖ) (n : ℕ) (a : V) :
    ‖algebraMap V (DVRFrac V E) a‖ ≤ (1 / 2 : ℝ) ^ n ↔ ϖ ^ n ∣ a := by
  have hpow : ‖algebraMap V (DVRFrac V E) (ϖ ^ n)‖ = (1 / 2 : ℝ) ^ n := by
    rw [map_pow, norm_pow, norm_uniformizer_eq hϖ]
  rw [← hpow, Valued.toNormedField.norm_le_iff]
  change dvrValuation V E (algebraMap V E a) ≤ dvrValuation V E (algebraMap V E (ϖ ^ n)) ↔ _
  simp only [dvrValuation, HeightOneSpectrum.valuation_of_algebraMap,
    TauCeti.IsDiscreteValuationRing.intValuation_le_intValuation_iff_dvd]

end NormLemmas

section Completeness

variable {V E : Type*} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [Field E] [Algebra V E] [IsFractionRing V E]

/-- If `V` is adically complete at its maximal ideal, then `DVRFrac V E` is a complete normed
field. -/
instance completeSpace_dvrFrac [IsAdicComplete (IsLocalRing.maximalIdeal V) V] :
    CompleteSpace (DVRFrac V E) := by
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  set π : DVRFrac V E := algebraMap V (DVRFrac V E) ϖ
  have hπ_norm : ‖π‖ = (1 / 2 : ℝ) := norm_uniformizer_eq hϖ
  have hπ_ne : π ≠ 0 := by
    rw [← norm_ne_zero_iff, hπ_norm]
    norm_num
  -- Scale `u` by `π ^ k` so all terms lie in `V`.
  obtain ⟨C, hC⟩ := hu.isBounded_range.exists_norm_le
  obtain ⟨k, hk⟩ : ∃ k : ℕ, C * (1 / 2 : ℝ) ^ k ≤ 1 := by
    by_cases hC0 : C ≤ 0
    · exact ⟨0, by simp; linarith⟩
    · have hCpos : 0 < C := lt_of_not_ge hC0
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hCpos)
        (by norm_num : (1 / 2 : ℝ) < 1)
      exact ⟨k, by simpa [← le_div_iff₀' hCpos, one_div] using hk.le⟩
  let v : ℕ → DVRFrac V E := fun n ↦ π ^ k * u n
  have hv_le : ∀ n, ‖v n‖ ≤ 1 := fun n ↦ by
    calc ‖v n‖ = ‖π‖ ^ k * ‖u n‖ := by rw [norm_mul, norm_pow]
      _ ≤ (1 / 2 : ℝ) ^ k * C := by
        rw [hπ_norm]
        exact mul_le_mul_of_nonneg_left (hC _ ⟨n, rfl⟩) (by positivity)
      _ = C * (1 / 2 : ℝ) ^ k := mul_comm _ _
      _ ≤ 1 := hk
  choose a ha using fun n ↦ (norm_le_one_iff_mem_range (v n)).mp (hv_le n)
  have hv_cauchy : CauchySeq v := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    calc dist (v i) (v j) = ‖π‖ ^ k * dist (u i) (u j) := by
          simp only [v, dist_eq_norm, ← mul_sub, norm_mul, norm_pow]
      _ ≤ 1 * dist (u i) (u j) := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (norm_nonneg _) (by rw [hπ_norm]; norm_num)) dist_nonneg
      _ < ε := by simpa using hN i hi j hj
  -- For each `m`, choose an index `N m` after which `‖v i - v j‖ ≤ (1 / 2) ^ m`.
  have hN_exists : ∀ m : ℕ, ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ‖v i - v j‖ ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hv_cauchy ((1 / 2 : ℝ) ^ m) (by positivity)
    exact ⟨N, fun i hi j hj ↦ (by simpa [dist_eq_norm] using (hN i hi j hj).le)⟩
  choose N hN using hN_exists
  let M : ℕ → ℕ := fun m ↦ (Finset.Iic m).sup N
  have hM_ge : ∀ m, N m ≤ M m := fun m ↦ Finset.le_sup (Finset.mem_Iic.mpr le_rfl)
  have hM_mono : Monotone M := fun m n hmn ↦
    Finset.sup_mono (Finset.Iic_subset_Iic.mpr hmn)
  have h_smod : ∀ {m n}, m ≤ n →
      a (M m) ≡ a (M n) [SMOD (maximalIdeal V ^ m • ⊤ : Submodule V V)] := by
    intro m n hmn
    simp only [smul_eq_mul, Ideal.mul_top]
    rw [hϖ.smodEq_maximalIdeal_pow_iff_dvd, ← norm_le_pow_iff (E := E) hϖ m,
      map_sub, ha, ha]
    exact hN m (M m) (hM_ge m) (M n) ((hM_ge m).trans (hM_mono hmn))
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete (maximalIdeal V) V) h_smod
  refine ⟨π⁻¹ ^ k * algebraMap V (DVRFrac V E) L, ?_⟩
  have hv_tendsto : Filter.Tendsto v Filter.atTop (nhds (algebraMap V (DVRFrac V E) L)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨M m, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖v n - v (M m)‖ ≤ (1 / 2 : ℝ) ^ m := hN m n ((hM_ge m).trans hn) (M m) (hM_ge m)
    have h2 : ‖v (M m) - algebraMap V (DVRFrac V E) L‖ ≤ (1 / 2 : ℝ) ^ m := by
      rw [← ha, ← map_sub, norm_le_pow_iff hϖ m, ← hϖ.smodEq_maximalIdeal_pow_iff_dvd]
      simpa only [smul_eq_mul, Ideal.mul_top] using hL m
    calc ‖v n - algebraMap V (DVRFrac V E) L‖
        = ‖(v n - v (M m)) + (v (M m) - algebraMap V (DVRFrac V E) L)‖ := by ring_nf
      _ ≤ max ‖v n - v (M m)‖ ‖v (M m) - algebraMap V (DVRFrac V E) L‖ :=
        IsUltrametricDist.norm_add_le_max _ _
      _ ≤ (1 / 2 : ℝ) ^ m := max_le h1 h2
      _ < ε := hm
  have hu_eq : u = fun n ↦ π⁻¹ ^ k * v n := by
    ext n
    simp only [v, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hπ_ne), one_mul]
  rw [hu_eq]
  exact tendsto_const_nhds.mul hv_tendsto

/-- A finite local algebra over an adically complete Noetherian local ring is adically complete at
its own maximal ideal. -/
theorem isAdicComplete_of_moduleFinite_local (V V' : Type*) [CommRing V] [IsLocalRing V]
    [IsNoetherianRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [CommRing V'] [IsLocalRing V'] [Algebra V V'] [Module.Finite V V'] :
    IsAdicComplete (IsLocalRing.maximalIdeal V') V' :=
  IsAdicComplete.of_finite_of_isLocalRing V V'

end Completeness

end Lib.AlgebraicGeometry.Degeneration
