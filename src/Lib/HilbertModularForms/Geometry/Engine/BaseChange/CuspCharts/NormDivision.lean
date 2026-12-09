module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalLat
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionStep
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalUnique
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Tactic.TypeStar

/-!
# Norm-Division / Weierstrass Finite-Generation Theorem (`M2a`)

Establishes the main algebraic consequences of a `NormDivisionSystem` `S` on
`T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O` with `[U.FiniteIndex]`:
1. `moduleFinite_of_normDivisionSystem`: `Module.Finite (MvPowerSeries (Fin K) O) T` via
   `mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero`.
2. `isNoetherianRing_of_normDivisionSystem`: `[IsNoetherianRing O] → IsNoetherianRing T`.
3. `isIntegral_of_normDivisionSystem`: for any `ψ : A →+* T` receiving a map
   `Φ_A : MvPowerSeries (Fin K) O →+* A` lifting `constHom` and `S.y`, `ψ.IsIntegral`.
4. `adicCompletionMvPowerSeriesHom` and `isIntegral_adicCompletion_of_normDivisionSystem`:
   for any `AdicCompletion I R` with lifts `x j` vanishing mod `I`, `ψ.IsIntegral`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section WeierstrassFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Explicit Orbit-Sum Finite Generation (`M2a`):**
If `S : NormDivisionSystem L M_hi hL_hi U hU hUL O K` and `[U.FiniteIndex]`, then there exists a
finite set `S₀ ⊆ PosSupport M_hi` supported on `L` such that the orbit sums
`{orbitSumLat O s _ | s ∈ S₀}` span `T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O` as a module
over `MvPowerSeries (Fin K) O` via `mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero`. -/
theorem exists_orbitSumLat_span_top
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) :
    let : Algebra (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
      (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
    ∃ (S₀ : Finset (PosSupport M_hi)) (hS₀ : ∀ s ∈ S₀, s.1 ∈ L),
      Submodule.span (MvPowerSeries (Fin K) O)
        (S₀.attach.image (fun s ↦ orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL_hi)
          (U := U) (hU := hU) (hUL := hUL) s.1 (hS₀ s.1 s.2)) :
          Set (FormalRingQ0Lat L M_hi hL_hi U hU hUL O)) = ⊤ := by
  intro _
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O
  let Φ := mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero
  obtain ⟨B₀, _, hinner⟩ := normDivision_inner S
  -- Build a deduplicated finite set `S₀` of `U`-orbit reps for `{ν ∈ L | posNormInt M_hi ν < B₀}`.
  let repAt (k : ℕ) := (exists_unique_orbit_reps (L := L) (M_hi := M_hi) U hU hUL k).choose
  have hrepAt (k : ℕ) := (exists_unique_orbit_reps (L := L) (M_hi := M_hi) U hU hUL k).choose_spec
  let S₀ : Finset (PosSupport M_hi) := (Finset.range B₀).biUnion repAt
  have hS₀_L (s : PosSupport M_hi) (hs : s ∈ S₀) : s.1 ∈ L := by
    obtain ⟨k, _, hsk⟩ := Finset.mem_biUnion.mp hs
    exact ((hrepAt k).1 s hsk).1
  have hS₀_uniq (s₁ : PosSupport M_hi) (hs₁ : s₁ ∈ S₀) (s₂ : PosSupport M_hi) (hs₂ : s₂ ∈ S₀)
      (horb : ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) s₁ = s₂) : s₁ = s₂ := by
    obtain ⟨k₁, _, hsk₁⟩ := Finset.mem_biUnion.mp hs₁
    obtain ⟨k₂, _, hsk₂⟩ := Finset.mem_biUnion.mp hs₂
    obtain ⟨u, hu⟩ := horb
    have hk_eq : k₁ = k₂ := by
      have h1 := ((hrepAt k₁).1 s₁ hsk₁).2
      have h2 := ((hrepAt k₂).1 s₂ hsk₂).2
      rw [← hu, posNormInt_smulUnit] at h2; omega
    subst hk_eq
    exact (hrepAt k₁).2.1 s₁ hsk₁ s₂ hsk₂ ⟨u, hu⟩
  have hS₀_cov (ν : PosSupport M_hi) (hνL : ν.1 ∈ L) (hνlt : posNormInt M_hi ν < B₀) :
      ∃ s ∈ S₀, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) s = ν := by
    obtain ⟨s, hs, u, hu⟩ := (hrepAt (posNormInt M_hi ν)).2.2 ν hνL rfl
    exact ⟨s, Finset.mem_biUnion.mpr ⟨posNormInt M_hi ν, Finset.mem_range.mpr hνlt, hs⟩, u, hu⟩
  let basis (s : {ν // ν ∈ S₀}) : T :=
    orbitSumLat O (L := L) (M_hi := M_hi) (hL_hi := hL_hi) (U := U) (hU := hU) (hUL := hUL)
      s.1 (hS₀_L s.1 s.2)
  -- One-step decomposition: every `f ∈ T` decomposes as `∑ c_s θ_s + ∑ g_j y_j`.
  have hsplit (f : T) : ∃ g : Fin K → T,
      f = (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O (f.1.1.coeff s.1) * basis s) +
        ∑ j : Fin K, g j * S.y j := by
    let rem : T := f - ∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O (f.1.1.coeff s.1) * basis s
    have hrem_zero (lam : PosSupport M_hi) (hlam : posNormInt M_hi lam < B₀) : rem.1.1.coeff lam = 0 := by
      change f.1.1.coeff lam -
        (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O (f.1.1.coeff s.1) * basis s).1.1.coeff lam = 0
      rw [coeff_finset_sum]
      by_cases hlamL : lam.1 ∈ L
      · obtain ⟨s₀, hs₀, u₀, hu₀⟩ := hS₀_cov lam hlamL hlam
        rw [Finset.sum_eq_single ⟨s₀, hs₀⟩]
        · rw [coeff_constHom_mul, coeff_orbitSumLat,
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨u₀, hu₀⟩ h, mul_one,
            ← hu₀, coeff_smulUnit_eq f u₀ s₀, sub_self]
        · intro s _ hne
          rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_right_iff.mpr, mul_zero]
          rintro ⟨u, hu⟩
          exfalso; apply hne; apply Subtype.ext
          refine hS₀_uniq s.1 s.2 s₀ hs₀ ⟨u₀⁻¹ * u, ?_⟩
          exact (smulUnit_mul (inv_mem (hU u₀.2)) (hU u.2) s.1).symm.trans (by
            rw [hu, ← hu₀, smulUnit_inv_smulUnit])
        · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
      · rw [f.2 lam hlamL, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun s _ ↦ ?_
        rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_right_iff.mpr, mul_zero]
        rintro ⟨u, rfl⟩; exact False.elim (hlamL (hUL u.1 u.2 s.1.1 (hS₀_L s.1 s.2)))
    obtain ⟨g, hg⟩ := hinner rem hrem_zero
    exact ⟨g, by linear_combination hg⟩
  -- Prove `T` is spanned over `MvPowerSeries (Fin K) O` by `S₀.attach.image basis`.
  refine ⟨S₀, hS₀_L, eq_top_iff.mpr fun f _ ↦ ?_⟩
  let gOf (h : T) : Fin K → T := (hsplit h).choose
  have hgOf (h : T) : h = (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O (h.1.1.coeff s.1) * basis s) +
      ∑ j : Fin K, gOf h j * S.y j := (hsplit h).choose_spec
  let hRec : ℕ → (Fin K →₀ ℕ) → T :=
    Nat.rec (fun α ↦ if α = 0 then f else 0)
      (fun _ prev β ↦ ∑ j : Fin K, if 0 < β j then gOf (prev (β - Finsupp.single j 1)) j else 0)
  have hRec_zero (α : Fin K →₀ ℕ) : hRec 0 α = if α = 0 then f else 0 := rfl
  have hRec_succ (d : ℕ) (β : Fin K →₀ ℕ) :
      hRec (d + 1) β = ∑ j : Fin K, if 0 < β j then gOf (hRec d (β - Finsupp.single j 1)) j else 0 := rfl
  have hstep_sum (d : ℕ) :
      ∑ β ∈ exactDegExps K (d + 1), hRec (d + 1) β * monomPow S.y β =
        ∑ α ∈ exactDegExps K d, (∑ j : Fin K, gOf (hRec d α) j * S.y j) * monomPow S.y α := by
    simp_rw [hRec_succ, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner_j (j : Fin K) :
        ∑ β ∈ exactDegExps K (d + 1),
          (if 0 < β j then gOf (hRec d (β - Finsupp.single j 1)) j else 0) * monomPow S.y β =
        ∑ α ∈ exactDegExps K d, gOf (hRec d α) j * S.y j * monomPow S.y α := by
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter (p := fun β : Fin K →₀ ℕ ↦ 0 < β j)]
      refine Finset.sum_bij (fun β _ ↦ β - Finsupp.single j 1) ?_ ?_ ?_ ?_
      · intro β hβ
        rw [Finset.mem_filter, mem_exactDegExps] at hβ
        rw [mem_exactDegExps]
        have hadd : (β - Finsupp.single j 1) + Finsupp.single j 1 = β :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hβ.2)
        have hd := congrArg expDeg hadd
        rw [expDeg_add, expDeg_single, hβ.1] at hd; omega
      · intro β₁ hβ₁ β₂ hβ₂ heq
        have h1 : (β₁ - Finsupp.single j 1) + Finsupp.single j 1 = β₁ :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Finset.mem_filter.mp hβ₁).2)
        have h2 : (β₂ - Finsupp.single j 1) + Finsupp.single j 1 = β₂ :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Finset.mem_filter.mp hβ₂).2)
        rw [← h1, ← h2, heq]
      · intro α hα
        refine ⟨α + Finsupp.single j 1, ?_, by simp⟩
        rw [Finset.mem_filter, mem_exactDegExps, expDeg_add, mem_exactDegExps.mp hα,
          expDeg_single, Finsupp.add_apply, Finsupp.single_eq_same]
        exact ⟨rfl, Nat.succ_pos _⟩
      · intro β hβ
        have hpos : 0 < β j := (Finset.mem_filter.mp hβ).2
        have hadd : (β - Finsupp.single j 1) + Finsupp.single j 1 = β :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
        have hmon : monomPow S.y β = monomPow S.y (β - Finsupp.single j 1) * S.y j :=
          (congrArg (monomPow S.y) hadd.symm).trans (by rw [monomPow_add, monomPow_single, pow_one])
        rw [hmon]; ring
    simp_rw [hinner_j]
    rw [Finset.sum_comm]
  have htele (D : ℕ) :
      f = (∑ α ∈ boundedExps K D,
            (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O ((hRec (expDeg α) α).1.1.coeff s.1) * basis s) *
              monomPow S.y α) +
          ∑ β ∈ exactDegExps K (D + 1), hRec (D + 1) β * monomPow S.y β := by
    induction D with
    | zero =>
      have h0 : boundedExps K 0 = {0} := by
        ext α; simp only [mem_boundedExps, Finset.mem_singleton, Nat.le_zero]
        refine ⟨fun h ↦ Finsupp.ext fun j ↦ Nat.eq_zero_of_le_zero ((le_expDeg α j).trans h.le),
          fun h ↦ h ▸ expDeg_zero⟩
      have he0 : exactDegExps K 0 = {0} := by
        ext α; simp only [mem_exactDegExps, Finset.mem_singleton]
        refine ⟨fun h ↦ Finsupp.ext fun j ↦ Nat.eq_zero_of_le_zero ((le_expDeg α j).trans h.le),
          fun h ↦ h ▸ expDeg_zero⟩
      rw [h0, Finset.sum_singleton, expDeg_zero, hstep_sum 0, he0, Finset.sum_singleton,
        monomPow_zero, mul_one, mul_one, hRec_zero]
      simpa using hgOf f
    | succ D ih =>
      have hpart : boundedExps K (D + 1) = boundedExps K D ∪ exactDegExps K (D + 1) := by
        ext α; simp only [Finset.mem_union, mem_boundedExps, mem_exactDegExps]; omega
      have hdisj : Disjoint (boundedExps K D) (exactDegExps K (D + 1)) := by
        rw [Finset.disjoint_left]; intro α h1 h2
        rw [mem_boundedExps] at h1; rw [mem_exactDegExps] at h2; omega
      rw [hpart, Finset.sum_union hdisj, add_assoc, hstep_sum (D + 1)]
      have hsplit_D : ∑ β ∈ exactDegExps K (D + 1), hRec (D + 1) β * monomPow S.y β =
          (∑ α ∈ exactDegExps K (D + 1),
            (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O ((hRec (expDeg α) α).1.1.coeff s.1) * basis s) *
              monomPow S.y α) +
          ∑ α ∈ exactDegExps K (D + 1), (∑ j : Fin K, gOf (hRec (D + 1) α) j * S.y j) * monomPow S.y α := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [mem_exactDegExps.mp hα, ← add_mul, ← hgOf (hRec (D + 1) α)]
      rw [← hsplit_D]; exact ih
  let P (s : {ν // ν ∈ S₀}) : MvPowerSeries (Fin K) O :=
    fun α ↦ (hRec (expDeg α) α).1.1.coeff s.1
  have hf_eq : f = ∑ s ∈ S₀.attach, Φ (P s) * basis s := by
    refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun lam ↦ ?_)))
    let D := posNormInt M_hi lam
    have hrem0 : (∑ β ∈ exactDegExps K (D + 1), hRec (D + 1) β * monomPow S.y β).1.1.coeff lam = 0 := by
      rw [coeff_finset_sum]
      refine Finset.sum_eq_zero fun β hβ ↦ ?_
      exact coeff_mul_vanish_of_lt (a := 0) (b := D + 1) (fun _ h ↦ by omega)
        (fun ν hν ↦ coeff_monomPow_vanish S.coeff_zero_eq_zero β ν (by
          rw [mem_exactDegExps.mp hβ]; exact hν)) lam (by omega)
    have h1 := congrArg (fun z : T ↦ z.1.1.coeff lam) (htele D)
    change f.1.1.coeff lam =
      (∑ α ∈ boundedExps K D,
        (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O ((hRec (expDeg α) α).1.1.coeff s.1) * basis s) *
          monomPow S.y α).1.1.coeff lam +
      (∑ β ∈ exactDegExps K (D + 1), hRec (D + 1) β * monomPow S.y β).1.1.coeff lam at h1
    rw [hrem0, add_zero] at h1
    have hswap : (∑ α ∈ boundedExps K D,
          (∑ s ∈ S₀.attach, FormalRingQ0Lat.constHom O ((hRec (expDeg α) α).1.1.coeff s.1) * basis s) *
            monomPow S.y α) =
        ∑ s ∈ S₀.attach,
          (∑ α ∈ boundedExps K D, FormalRingQ0Lat.constHom O (MvPowerSeries.coeff α (P s)) * monomPow S.y α) *
            basis s := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun α _ ↦ by
        change FormalRingQ0Lat.constHom O (MvPowerSeries.coeff α (P s)) * basis s * monomPow S.y α = _
        ring
    rw [h1, hswap, coeff_finset_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ∑ p ∈ posPairs M_hi lam,
        (∑ α ∈ boundedExps K D, FormalRingQ0Lat.constHom O (MvPowerSeries.coeff α (P s)) * monomPow S.y α).1.1.coeff p.1 *
          (basis s).1.1.coeff p.2 =
      ∑ p ∈ posPairs M_hi lam, (Φ (P s)).1.1.coeff p.1 * (basis s).1.1.coeff p.2
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    congr 1
    rw [coeff_finset_sum]
    simp_rw [coeff_constHom_mul]
    have hadd : PosSupport.add p.1 p.2 = lam := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
    have hge := posNormInt_add_ge M_hi p.1 p.2; rw [hadd] at hge
    symm
    refine Finset.sum_subset
      (fun α hα ↦ mem_boundedExps.mpr ((mem_boundedExps.mp hα).trans (by omega)))
      fun α _ hα ↦ ?_
    rw [mem_boundedExps, not_le] at hα
    rw [coeff_monomPow_vanish S.coeff_zero_eq_zero α p.1 hα, mul_zero]
  rw [hf_eq]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  change P s • basis s ∈ Submodule.span (MvPowerSeries (Fin K) O) (S₀.attach.image basis : Set T)
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨s, Finset.mem_attach _ _, rfl⟩))

/-- **Norm-Division / Weierstrass Finite-Generation Theorem (`M2a`):**
If `S : NormDivisionSystem L M_hi hL_hi U hU hUL O K` and `[U.FiniteIndex]`, then
`T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O` is a finite `MvPowerSeries (Fin K) O`-module
via `mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero`. -/
theorem moduleFinite_of_normDivisionSystem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O : Type*} [CommRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) :
    let : Algebra (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
      (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
    Module.Finite (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := by
  intro _
  obtain ⟨S₀, hS₀, hspan⟩ := exists_orbitSumLat_span_top S
  exact Module.finite_def.mpr ⟨_, hspan⟩

/-- **Noetherianity (`M2a`):** Over any Noetherian base `O`, existence of a `NormDivisionSystem`
implies `FormalRingQ0Lat L M_hi hL_hi U hU hUL O` is Noetherian. -/
theorem isNoetherianRing_of_normDivisionSystem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O : Type*} [CommRing O] [IsNoetherianRing O] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K) :
    IsNoetherianRing (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) := by
  let : Algebra (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
    (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
  have : Module.Finite (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
    moduleFinite_of_normDivisionSystem S
  have : IsNoetherian (MvPowerSeries (Fin K) O) (FormalRingQ0Lat L M_hi hL_hi U hU hUL O) :=
    inferInstance
  exact isNoetherian_of_tower (MvPowerSeries (Fin K) O) this

/-- **Integrality (`M2a`):** If `ψ : A →+* T` receives `Φ_A : MvPowerSeries (Fin K) O →+* A`
such that `ψ (Φ_A (C r)) = constHom r` and `ψ (Φ_A (X j)) = S.y j`, then `ψ.IsIntegral`. -/
theorem isIntegral_of_normDivisionSystem
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL_hi : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {O A : Type*} [CommRing O] [CommRing A] {K : ℕ}
    (S : NormDivisionSystem L M_hi hL_hi U hU hUL O K)
    (ψ : A →+* FormalRingQ0Lat L M_hi hL_hi U hU hUL O)
    (Φ_A : MvPowerSeries (Fin K) O →+* A)
    (hC : ∀ r, ψ (Φ_A (MvPowerSeries.C r)) = FormalRingQ0Lat.constHom O r)
    (hX : ∀ j, ψ (Φ_A (MvPowerSeries.X j)) = S.y j) :
    ψ.IsIntegral := by
  let T := FormalRingQ0Lat L M_hi hL_hi U hU hUL O
  have hcomp : ψ.comp Φ_A = mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero :=
    mvPowerSeriesEvalLat_unique S.y S.coeff_zero_eq_zero (ψ.comp Φ_A) hC hX
  let : Algebra (MvPowerSeries (Fin K) O) A := Φ_A.toAlgebra
  let : Algebra A T := ψ.toAlgebra
  let : Algebra (MvPowerSeries (Fin K) O) T := (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
  have : IsScalarTower (MvPowerSeries (Fin K) O) A T :=
    .of_algebraMap_eq fun P ↦ (congrArg (fun f : MvPowerSeries (Fin K) O →+* T ↦ f P) hcomp).symm
  have : Module.Finite (MvPowerSeries (Fin K) O) T := moduleFinite_of_normDivisionSystem S
  have : Module.Finite A T := Module.Finite.of_restrictScalars_finite (MvPowerSeries (Fin K) O) A T
  exact Algebra.IsIntegral.isIntegral (R := A) (A := T)

end WeierstrassFinite

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
