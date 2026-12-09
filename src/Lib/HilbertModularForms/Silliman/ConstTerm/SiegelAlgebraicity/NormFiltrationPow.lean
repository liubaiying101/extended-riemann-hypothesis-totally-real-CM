module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.NormShiftQuot
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionCover
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionInner
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDomination
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatBounds
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Uniform Norm-Filtration Powers & Denominator Clearing (`NormFiltrationPow`)

1. `exists_posNormFiltration_le_pow_augIdeal`: uniform cutoff `C_n` independent of `R` with
   `posNormFiltration C_n R ≤ (FormalRingQ0Lat.augIdeal R) ^ n`.
2. `exists_unique_orbit_reps_lt` & `sub_truncation_mem_posNormFiltration`: finite orbit-rep
   truncation modulo `posNormFiltration C R`.
3. `augIdeal_pow_le_map_sup_posNormFiltration`: for any ring hom `φ : R₁ →+* R₂`,
   `(augIdeal R₂) ^ n ≤ ((augIdeal R₁) ^ n).map (formalRingQ0LatMap φ) ⊔ posNormFiltration C R₂`.
4. `augIdeal_pow_comap_of_isDomain`: denominator clearing for `(augIdeal K') ^ n` over a domain `O'`.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section NormFiltrationPow

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_uniform_normDivisionSystem (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) :
    ∃ (K B₀ : ℕ), 1 ≤ B₀ ∧
      ∀ (A : Type) [CommRing A],
        ∃ S : NormDivisionSystem L M_hi hL U hU hUL A K, normDivisionCutoff S = B₀ := by
  obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg hUL hL_ne
  obtain ⟨d₀, hd₀_pos, hd₀_mem⟩ := exists_pos_nat_mem_fracIdeal M_lo
  obtain ⟨ε, t₀, hε, hε_lt, ht₀, ht₀_half, hdom⟩ := exists_norm_domination_params U hU 2 one_lt_two
  obtain ⟨K, a, ha_pos, -, ha_net⟩ :=
    exists_torus_eps_net_coprime U hU 1 isTotallyPositive_one 1 one_ne_zero ε hε
  have hμ_tot (j : Fin K) : NumberField.IsTotallyPositive ((d₀ : F) * ((a j : 𝓞 F) : F) ^ 2) :=
    (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₀_pos).mul
      (by simpa [sq] using (ha_pos j).mul (ha_pos j))
  have hμ_mem (j : Fin K) : (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ L :=
    hM_lo (by
      rw [mul_comm, ← map_pow]
      exact ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (a j ^ 2) hd₀_mem)
  let μ (j : Fin K) : PosSupport M_hi :=
    ⟨(d₀ : F) * ((a j : 𝓞 F) : F) ^ 2, hL (hμ_mem j), Or.inr (hμ_tot j)⟩
  have hμ_ne (j : Fin K) : μ j ≠ PosSupport.zero M_hi := fun h0 ↦
    (isTotallyPositive_iff.mp (hμ_tot j) (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
      (by have heq := congrArg (fun x : PosSupport M_hi ↦ realEmb (Classical.arbitrary _) x.1) h0
          rwa [show (PosSupport.zero M_hi).1 = (0 : F) from rfl, map_zero] at heq)
  let g := Fintype.card (InfinitePlace F)
  let B₀ := max 1 (Nat.ceil (((Finset.univ.sup fun j : Fin K ↦ posNormInt M_hi (μ j) : ℕ) : ℝ) / t₀ ^ g) + 1)
  refine ⟨K, B₀, le_max_left _ _, fun A _ ↦ ⟨
    { y := fun j ↦ orbitSumLat A (μ j) (hμ_mem j), μ := μ, r_gap := 2, hr_gap := one_lt_two,
      hμ_ne := hμ_ne, hμ_L := hμ_mem,
      hy_unit := fun j ↦ by
        rw [coeff_orbitSumLat, ite_eq_left ⟨1, Subtype.ext (by simp [PosSupport.smulUnit])⟩]
        exact isUnit_one,
      hy_support := fun j ν hνc ↦ Or.inl (by
        rw [coeff_orbitSumLat] at hνc; by_contra h; exact hνc (ite_eq_right h)),
      ε := ε, t₀ := t₀, hε_pos := hε, hε_lt := hε_lt, ht₀_pos := ht₀, ht₀_half := ht₀_half,
      hdom := fun j ν hν ht ↦ hdom M_hi (μ j) (hμ_ne j) ν hν ht,
      hcover := fun ν hν ↦ by
        obtain ⟨j, u, hj⟩ := ha_net ν.1 (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h))
        refine ⟨j, u, ?_⟩
        have hr_eq := rayApprox_pos_rat_mul (c := d₀) (by exact_mod_cast hd₀_pos) hj
          (by simpa [sq] using (ha_pos j).mul (ha_pos j))
          ((mem_totallyPositiveIntegerUnits.mp (hU u.2)).mul
            (ν.2.2.resolve_left fun h ↦ hν (Subtype.ext h)))
        dsimp only [RayApprox, posNormReal] at hr_eq ⊢
        simpa only [one_div, μ, PosSupport.smulUnit, map_mul, map_natCast, one_mul, map_one,
          Rat.cast_natCast, map_ratCast] using hr_eq }, rfl⟩⟩

/-- Uniform norm-filtration containment: for every `n : ℕ`, there exists `C ≥ 1` (independent of
the coefficient ring `R`) such that `posNormFiltration C R ≤ (FormalRingQ0Lat.augIdeal R) ^ n`. -/
theorem exists_posNormFiltration_le_pow_augIdeal (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (n : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (R : Type) [CommRing R],
      posNormFiltration (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL) C R ≤
        (FormalRingQ0Lat.augIdeal R) ^ n := by
  obtain ⟨K, B₀, hB₀, hsys⟩ := exists_uniform_normDivisionSystem hg hL_ne (hL := hL) (hU := hU) (hUL := hUL)
  let g := Fintype.card (InfinitePlace F)
  let seq : ℕ → ℕ := Nat.rec 1 (fun _ prev ↦ max B₀ (2 ^ g * prev))
  have hseq_pos : ∀ m, 1 ≤ seq m := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m _ => exact hB₀.trans (le_max_left _ _)
  have hseq_le : ∀ m (R : Type) [CommRing R],
      posNormFiltration (L := L) (M_hi := M_hi) (hL := hL) (U := U) (hU := hU) (hUL := hUL) (seq m) R ≤
        (FormalRingQ0Lat.augIdeal R) ^ m := by
    intro m
    induction m with
    | zero => intro R _ f _; simp
    | succ m ih =>
      intro R _ f hf
      obtain ⟨S, hSB₀⟩ := hsys R
      obtain ⟨gs, hgs_filt, hfeq⟩ := normDivision_inner_shift S
        (hSB₀.symm ▸ le_max_left B₀ (2 ^ g * seq m)) (le_max_right B₀ (2 ^ g * seq m)) hf
      rw [hfeq, pow_succ]
      refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_mul (ih R (hgs_filt j)) (S.coeff_zero_eq_zero j)
  exact ⟨seq n, hseq_pos n, hseq_le n⟩

/-- Deduplicated finite set of `U`-orbit representatives for `{ ν ∈ L | posNormInt M_hi ν < C }`. -/
lemma exists_unique_orbit_reps_lt {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (U : Subgroup (𝓞 F)ˣ) (hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F))
    (hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L) [U.FiniteIndex] (C : ℕ) :
    ∃ reps : Finset (PosSupport M_hi),
      (∀ r ∈ reps, r.1 ∈ L ∧ posNormInt M_hi r < C) ∧
      (∀ r₁ ∈ reps, ∀ r₂ ∈ reps, (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r₁ = r₂) → r₁ = r₂) ∧
      (∀ ν : PosSupport M_hi, ν.1 ∈ L → posNormInt M_hi ν < C →
        ∃ r ∈ reps, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r = ν) := by
  classical
  choose repsOf hrepsOf using fun k : ℕ ↦ exists_unique_orbit_reps U hU hUL k
  refine ⟨(Finset.range C).biUnion repsOf, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨k, hk, hrk⟩ := Finset.mem_biUnion.mp hr
    exact ⟨(hrepsOf k).1 r hrk |>.1, (hrepsOf k).1 r hrk |>.2 ▸ Finset.mem_range.mp hk⟩
  · intro r₁ hr₁ r₂ hr₂ ⟨u, hu⟩
    obtain ⟨k₁, _, hr₁k⟩ := Finset.mem_biUnion.mp hr₁
    obtain ⟨k₂, _, hr₂k⟩ := Finset.mem_biUnion.mp hr₂
    have hk : k₁ = k₂ := by
      have h1 := ((hrepsOf k₁).1 r₁ hr₁k).2
      have h2 := ((hrepsOf k₂).1 r₂ hr₂k).2
      rw [← hu, posNormInt_smulUnit, h1] at h2; exact h2
    subst hk
    exact (hrepsOf k₁).2.1 r₁ hr₁k r₂ hr₂k ⟨u, hu⟩
  · intro ν hνL hνC
    obtain ⟨r, hr, u, hu⟩ := (hrepsOf (posNormInt M_hi ν)).2.2 ν hνL rfl
    exact ⟨r, Finset.mem_biUnion.mpr ⟨posNormInt M_hi ν, Finset.mem_range.mpr hνC, hr⟩, u, hu⟩

/-- Any `f ∈ FormalRingQ0Lat ... R` equals a finite `R`-linear combination of `orbitSumLat` modulo
`posNormFiltration C R`. -/
lemma sub_truncation_mem_posNormFiltration {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {C : ℕ} {reps : Finset (PosSupport M_hi)}
    (hreps_mem : ∀ r ∈ reps, r.1 ∈ L ∧ posNormInt M_hi r < C)
    (hreps_uniq : ∀ r₁ ∈ reps, ∀ r₂ ∈ reps,
      (∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r₁ = r₂) → r₁ = r₂)
    (hreps_cov : ∀ ν : PosSupport M_hi, ν.1 ∈ L → posNormInt M_hi ν < C →
      ∃ r ∈ reps, ∃ u : U, PosSupport.smulUnit u.1 (hU u.2) r = ν)
    {R : Type*} [CommRing R] (f : FormalRingQ0Lat L M_hi hL U hU hUL R) :
    f - ∑ r ∈ reps.attach,
        FormalRingQ0Lat.constHom R (f.1.1.coeff r.1) *
          orbitSumLat R (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
            r.1 (hreps_mem r.1 r.2).1 ∈
      posNormFiltration C R := by
  classical
  let trunc : FormalRingQ0Lat L M_hi hL U hU hUL R :=
    ∑ r ∈ reps.attach,
      FormalRingQ0Lat.constHom R (f.1.1.coeff r.1) *
        orbitSumLat R (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps_mem r.1 r.2).1
  intro lam hlam
  change f.1.1.coeff lam - trunc.1.1.coeff lam = 0
  dsimp only [trunc]
  rw [coeff_finset_sum]
  by_cases hlamL : lam.1 ∈ L
  · obtain ⟨r₀, hr₀, u₀, hu₀⟩ := hreps_cov lam hlamL hlam
    rw [Finset.sum_eq_single ⟨r₀, hr₀⟩]
    · rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_left ⟨u₀, hu₀⟩, mul_one,
        ← hu₀, coeff_smulUnit_eq f u₀ r₀, sub_self]
    · intro r _ hne
      rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_right, mul_zero]
      rintro ⟨u, hu⟩
      apply hne; apply Subtype.ext
      refine hreps_uniq r.1 r.2 r₀ hr₀ ⟨u₀⁻¹ * u, ?_⟩
      exact (smulUnit_mul (inv_mem (hU u₀.2)) (hU u.2) r.1).symm.trans (by
        rw [hu, ← hu₀, smulUnit_inv_smulUnit])
    · intro hnot; exact absurd (Finset.mem_attach _ _) hnot
  · rw [f.2 lam hlamL, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [coeff_constHom_mul, coeff_orbitSumLat, ite_eq_right, mul_zero]
    rintro ⟨u, rfl⟩
    exact hlamL (hUL u.1 u.2 r.1.1 (hreps_mem r.1 r.2).1)

lemma formalRingQ0LatMap_constHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂) (r : R₁) :
    formalRingQ0LatMap L M_hi hL U hU hUL φ (FormalRingQ0Lat.constHom R₁ r) =
      FormalRingQ0Lat.constHom R₂ (φ r) := by
  classical
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
  change φ (if ν = PosSupport.zero M_hi then r else 0) =
    if ν = PosSupport.zero M_hi then φ r else 0
  split_ifs <;> simp

lemma formalRingQ0LatMap_orbitSumLat
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂)
    (ν₀ : PosSupport M_hi) (hν₀L : ν₀.1 ∈ L) :
    formalRingQ0LatMap L M_hi hL U hU hUL φ (orbitSumLat R₁ ν₀ hν₀L) = orbitSumLat R₂ ν₀ hν₀L := by
  classical
  refine Subtype.ext (Subtype.ext (FormalQSeries.ext (funext fun ν ↦ ?_)))
  change φ ((orbitSumLat R₁ ν₀ hν₀L).1.1.coeff ν) = (orbitSumLat R₂ ν₀ hν₀L).1.1.coeff ν
  rw [coeff_orbitSumLat, coeff_orbitSumLat]
  split_ifs <;> simp

lemma orbitSumLat_mem_augIdeal
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type*) [CommRing R] {ν₀ : PosSupport M_hi} (hν₀L : ν₀.1 ∈ L)
    (hν₀_ne : ν₀ ≠ PosSupport.zero M_hi) :
    orbitSumLat R (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
      ν₀ hν₀L ∈ FormalRingQ0Lat.augIdeal R := by
  classical
  change (orbitSumLat R (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
    ν₀ hν₀L).1.1.coeff (PosSupport.zero M_hi) = 0
  rw [coeff_orbitSumLat, ite_eq_right]
  rintro ⟨u, hu⟩
  apply hν₀_ne
  have h1 := congrArg (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2))) hu
  rw [smulUnit_inv_smulUnit] at h1
  exact h1.trans (Subtype.ext (by simp [PosSupport.smulUnit, PosSupport.zero]))

private lemma ideal_sup_pow_le {A : Type*} [CommRing A] (J P : Ideal A) (n : ℕ) :
    (J ⊔ P) ^ n ≤ J ^ n ⊔ P := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    refine (Ideal.mul_mono_left ih).trans ?_
    rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    exact sup_le
      (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
      (sup_le (Ideal.mul_le_left.trans le_sup_right) (Ideal.mul_le_left.trans le_sup_right))

/-- For any ring hom `φ : R₁ →+* R₂`, `(augIdeal R₂) ^ n` is contained in
`((augIdeal R₁) ^ n).map (formalRingQ0LatMap φ) ⊔ posNormFiltration C R₂`. -/
theorem augIdeal_pow_le_map_sup_posNormFiltration
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂] (φ : R₁ →+* R₂) (C n : ℕ) :
    (FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
      (hUL := hUL) R₂) ^ n ≤
      ((FormalRingQ0Lat.augIdeal R₁) ^ n).map (formalRingQ0LatMap L M_hi hL U hU hUL φ) ⊔
        posNormFiltration C R₂ := by
  classical
  let ι := formalRingQ0LatMap L M_hi hL U hU hUL φ
  have h1 : FormalRingQ0Lat.augIdeal R₂ ≤
      (FormalRingQ0Lat.augIdeal R₁).map ι ⊔ posNormFiltration C R₂ := by
    obtain ⟨reps, hreps_mem, hreps_uniq, hreps_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C
    intro f hf
    let trunc := ∑ r ∈ reps.attach,
      FormalRingQ0Lat.constHom R₂ (f.1.1.coeff r.1) *
        orbitSumLat R₂ (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
          r.1 (hreps_mem r.1 r.2).1
    have hrem : f - trunc ∈ posNormFiltration C R₂ :=
      sub_truncation_mem_posNormFiltration hreps_mem hreps_uniq hreps_cov f
    have htr_mem : trunc ∈ (FormalRingQ0Lat.augIdeal R₁).map ι := by
      refine Ideal.sum_mem _ fun r _ ↦ ?_
      by_cases hr0 : r.1 = PosSupport.zero M_hi
      · have hc0 : f.1.1.coeff r.1 = 0 := hr0 ▸ hf
        rw [hc0, map_zero, zero_mul]; exact Ideal.zero_mem _
      · rw [← formalRingQ0LatMap_orbitSumLat φ r.1 (hreps_mem r.1 r.2).1]
        exact Ideal.mul_mem_left _ _
          (Ideal.mem_map_of_mem ι (orbitSumLat_mem_augIdeal R₁ (hreps_mem r.1 r.2).1 hr0))
    rw [show f = trunc + (f - trunc) by ring]
    exact Submodule.add_mem_sup htr_mem hrem
  calc (FormalRingQ0Lat.augIdeal R₂) ^ n
      ≤ ((FormalRingQ0Lat.augIdeal R₁).map ι ⊔ posNormFiltration C R₂) ^ n :=
        Ideal.pow_right_mono h1 n
    _ ≤ ((FormalRingQ0Lat.augIdeal R₁).map ι) ^ n ⊔ posNormFiltration C R₂ :=
        ideal_sup_pow_le _ _ n
    _ = ((FormalRingQ0Lat.augIdeal R₁) ^ n).map ι ⊔ posNormFiltration C R₂ := by
        rw [Ideal.map_pow]

/-- Denominator clearing for powers of `augIdeal`: if `ι a ∈ (augIdeal K') ^ n` for `a ∈ T_{O'}`,
then `constHom O' d * a ∈ (augIdeal O') ^ n` for some nonzero `d ∈ O'`. -/
theorem augIdeal_pow_comap_of_isDomain (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] (n : ℕ)
    (a : FormalRingQ0Lat L M_hi hL U hU hUL O')
    (ha : formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O' (FractionRing O')) a ∈
      (FormalRingQ0Lat.augIdeal (FractionRing O')) ^ n) :
    ∃ d : O', d ≠ 0 ∧
      FormalRingQ0Lat.constHom O' d * a ∈ (FormalRingQ0Lat.augIdeal O') ^ n := by
  classical
  let K' := FractionRing O'
  let T := FormalRingQ0Lat L M_hi hL U hU hUL O'
  let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K'
  let ι : T →+* T_K := formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O' K')
  obtain ⟨C, _, hC⟩ := exists_posNormFiltration_le_pow_augIdeal hg hL_ne n (hL := hL) (hU := hU) (hUL := hUL)
  obtain ⟨reps, hreps_mem, hreps_uniq, hreps_cov⟩ := exists_unique_orbit_reps_lt U hU hUL C
  have hmem := augIdeal_pow_le_map_sup_posNormFiltration (algebraMap O' K') C n ha
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hmem
  rw [Ideal.map, Submodule.mem_span_iff_exists_finset_subset] at hy
  obtain ⟨c, s, hs_sub, hs_supp, hc_eq⟩ := hy
  let hOf (x : s) : T := (hs_sub x.2).choose
  have hhOf_mem (x : s) : hOf x ∈ (FormalRingQ0Lat.augIdeal O') ^ n := (hs_sub x.2).choose_spec.1
  have hhOf_eq (x : s) : ι (hOf x) = x.1 := (hs_sub x.2).choose_spec.2
  let t₀ (x : s) : T_K := ∑ r ∈ reps.attach,
    FormalRingQ0Lat.constHom K' ((c x.1).1.1.coeff r.1) *
      orbitSumLat K' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
        r.1 (hreps_mem r.1 r.2).1
  have hdiff_filt : ι a - ∑ x ∈ s.attach, t₀ x * ι (hOf x) ∈ posNormFiltration C K' := by
    have hy_eq : y = ∑ x ∈ s.attach, c x.1 * ι (hOf x) := by
      rw [← hc_eq, ← Finset.sum_coe_sort s]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [smul_eq_mul, hhOf_eq x]
    have hsplit : ι a - ∑ x ∈ s.attach, t₀ x * ι (hOf x) =
        z + ∑ x ∈ s.attach, (c x.1 - t₀ x) * ι (hOf x) := by
      rw [← hyz, add_comm y z, add_sub_assoc, hy_eq, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hsplit]
    refine (posNormFiltration C K').add_mem hz (Ideal.sum_mem _ fun x _ ↦ ?_)
    exact Ideal.mul_mem_right _ _
      (sub_truncation_mem_posNormFiltration hreps_mem hreps_uniq hreps_cov (c x.1))
  choose num den hden_mem hdiv using fun (p : s × reps) ↦
    IsFractionRing.div_surjective (A := O') ((c p.1.1).1.1.coeff p.2.1)
  let d : O' := ∏ p : s × reps, den p
  have hd_ne : d ≠ 0 := nonZeroDivisors.ne_zero (Submonoid.prod_mem O'⁰ fun p _ ↦ hden_mem p)
  let coeffO (x : s) (r : reps) : O' := num (x, r) * ∏ q ∈ Finset.univ.erase (x, r), den q
  have hcoeffO_eq (x : s) (r : reps) :
      algebraMap O' K' (coeffO x r) = algebraMap O' K' d * (c x.1).1.1.coeff r.1 := by
    dsimp only [coeffO, d]
    rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ (den q : O')) (Finset.mem_univ (x, r)),
      ← hdiv (x, r), map_mul, map_mul]
    have hden0 : algebraMap O' K' (den (x, r)) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem (x, r))
    field_simp [hden0]
  let sO (x : s) : T := ∑ r ∈ reps.attach,
    FormalRingQ0Lat.constHom O' (coeffO x r) *
      orbitSumLat O' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
        r.1 (hreps_mem r.1 r.2).1
  have hι_sO (x : s) : ι (sO x) = FormalRingQ0Lat.constHom K' (algebraMap O' K' d) * t₀ x := by
    dsimp only [sO, t₀]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, formalRingQ0LatMap_constHom, formalRingQ0LatMap_orbitSumLat, hcoeffO_eq x r,
      map_mul, mul_assoc]
  have hrem_O : FormalRingQ0Lat.constHom O' d * a - ∑ x ∈ s.attach, sO x * hOf x ∈
      posNormFiltration C O' := by
    intro lam hlam
    apply IsFractionRing.injective O' K'
    rw [map_zero]
    have h1 : ι (FormalRingQ0Lat.constHom O' d * a - ∑ x ∈ s.attach, sO x * hOf x) =
        FormalRingQ0Lat.constHom K' (algebraMap O' K' d) * (ι a - ∑ x ∈ s.attach, t₀ x * ι (hOf x)) := by
      rw [map_sub, map_mul, formalRingQ0LatMap_constHom, map_sum, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ by rw [map_mul, hι_sO x, mul_assoc]
    have h2 : (ι (FormalRingQ0Lat.constHom O' d * a - ∑ x ∈ s.attach, sO x * hOf x)).1.1.coeff lam = 0 := by
      rw [h1]; exact (Ideal.mul_mem_left _ _ hdiff_filt) lam hlam
    exact h2
  refine ⟨d, hd_ne, ?_⟩
  have hsum_mem : ∑ x ∈ s.attach, sO x * hOf x ∈ (FormalRingQ0Lat.augIdeal O') ^ n :=
    Ideal.sum_mem _ fun x _ ↦ Ideal.mul_mem_left _ _ (hhOf_mem x)
  rw [show FormalRingQ0Lat.constHom O' d * a =
    (FormalRingQ0Lat.constHom O' d * a - ∑ x ∈ s.attach, sO x * hOf x) +
      ∑ x ∈ s.attach, sO x * hOf x by ring]
  exact Ideal.add_mem _ (hC O' hrem_O) hsum_mem

end NormFiltrationPow

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
