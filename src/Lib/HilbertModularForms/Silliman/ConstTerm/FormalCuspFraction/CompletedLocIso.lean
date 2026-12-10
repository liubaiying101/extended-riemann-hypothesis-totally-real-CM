module

public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatSpecialFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatFullRank
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspDim
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.PuncturedCuspHilbert
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.FlatLocalCompletion
public import Mathlib.RingTheory.Henselian
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionMvPowerSeries
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.MvPowerSeriesEvalUnique
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivision
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionCover
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDomination
import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.FormalRingQ0LatBounds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Henselian.Basic

/-!
# Completed Localization of `FormalRingQ0Lat` at `augIdeal`

1. `isAdicComplete_maximalIdeal_formalRingQ0Lat_field`: `FormalRingQ0Lat ... K` is complete at
   its maximal ideal `augIdeal K` for any field `K` (`2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, `L ≠ ⊥`).
2. `formalRingQ0Lat_locCompletion_surjective`: for `T = FormalRingQ0Lat ... O'` (`O'` a Noetherian
   domain, `K' = FractionRing O'`), the canonical lift
   `AdicCompletion (maximalIdeal T_{I_aug}) T_{I_aug} →+* FormalRingQ0Lat ... K'` is surjective.
-/

@[expose] public section

noncomputable section

open IsLocalRing NumberField TauCeti
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction

section FormalRingQ0LatCompletion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_normDivisionSystem_of_ne_bot (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) :
    ∃ (K : ℕ) (μ : Fin K → PosSupport M_hi) (hμ_mem : ∀ j, (μ j).1 ∈ L),
      ∀ (A : Type) [CommRing A],
        Nonempty { S : NormDivisionSystem L M_hi hL U hU hUL A K //
          ∀ j, S.y j = orbitSumLat A (μ j) (hμ_mem j) } := by
  obtain ⟨M_lo, hM_lo⟩ := exists_fracIdeal_le_of_ne_bot hg hUL hL_ne
  obtain ⟨d₀, hd₀_pos, hd₀_mem⟩ := exists_pos_nat_mem_fracIdeal M_lo
  obtain ⟨ε, t₀, hε, hε_lt, ht₀, ht₀_half, hdom⟩ := exists_norm_domination_params U hU 2 one_lt_two
  obtain ⟨K, a, ha_pos, -, ha_net⟩ :=
    exists_torus_eps_net_coprime U hU 1 isTotallyPositive_one 1 one_ne_zero ε hε
  have hμ_tot (j : Fin K) : NumberField.IsTotallyPositive ((d₀ : F) * ((a j : 𝓞 F) : F) ^ 2) :=
    (isTotallyPositive_iff.mpr fun _ _ ↦ by simpa using hd₀_pos).mul
      (by simpa [sq] using (ha_pos j).mul (ha_pos j))
  have hμ_mem_lo (j : Fin K) :
      (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ (M_lo : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_comm, ← map_pow]
    exact ((M_lo : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (a j ^ 2) hd₀_mem
  have hμ_mem (j : Fin K) : (d₀ : F) * ((a j : 𝓞 F) : F) ^ 2 ∈ L := hM_lo (hμ_mem_lo j)
  let μ (j : Fin K) : PosSupport M_hi :=
    ⟨(d₀ : F) * ((a j : 𝓞 F) : F) ^ 2, hL (hμ_mem j), Or.inr (hμ_tot j)⟩
  have hμ_ne (j : Fin K) : μ j ≠ PosSupport.zero M_hi := fun h0 ↦
    (isTotallyPositive_iff.mp (hμ_tot j) (Classical.arbitrary _) (IsTotallyReal.isReal _)).ne'
      (by have heq := congrArg (fun x : PosSupport M_hi ↦ realEmb (Classical.arbitrary _) x.1) h0
          rwa [show (PosSupport.zero M_hi).1 = (0 : F) from rfl, map_zero] at heq)
  refine ⟨K, μ, hμ_mem, fun A _ ↦ ⟨⟨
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
          Rat.cast_natCast, map_ratCast] using hr_eq }, fun _ ↦ rfl⟩⟩⟩

private lemma constCoeffHom_constHom
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (R : Type) [CommRing R] (r : R) :
    FormalRingQ0Lat.constCoeffHom (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU)
      (hUL := hUL) R (FormalRingQ0Lat.constHom R r) = r := by
  change (if PosSupport.zero M_hi = PosSupport.zero M_hi then r else 0) = r; simp

/-- For any field `K` (when `2 ≤ [F : ℚ]`, `[U.FiniteIndex]`, `L ≠ ⊥`), `FormalRingQ0Lat ... K`
is complete at its maximal ideal. -/
theorem isAdicComplete_maximalIdeal_formalRingQ0Lat_field (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (K : Type) [Field K] :
    letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) (R := K)
    IsAdicComplete (maximalIdeal (FormalRingQ0Lat L M_hi hL U hU hUL K))
      (FormalRingQ0Lat L M_hi hL U hU hUL K) := by
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := K)
  obtain ⟨K_n, _, _, exS⟩ := exists_normDivisionSystem_of_ne_bot hg hL_ne (hL := hL) (hU := hU)
    (hUL := hUL)
  obtain ⟨S, _⟩ := (exS K).some
  let P_K := MvPowerSeries (Fin K_n) K
  let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K
  let : Algebra P_K T_K := (mvPowerSeriesEvalLat S.y S.coeff_zero_eq_zero).toAlgebra
  have : Module.Finite P_K T_K := moduleFinite_of_normDivisionSystem S
  have : IsAdicComplete (maximalIdeal P_K) P_K := isAdicComplete_maximalIdeal_mvPowerSeries
  exact IsAdicComplete.of_finite_of_isLocalRing P_K T_K

theorem maximalIdeal_formalRingQ0Lat_field_eq_augIdeal
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} (K : Type*) [Field K] :
    letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) (R := K)
    maximalIdeal (FormalRingQ0Lat L M_hi hL U hU hUL K) = FormalRingQ0Lat.augIdeal K := by
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := K)
  refine (IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective
    (FormalRingQ0Lat.constCoeffHom K) fun x ↦ ⟨FormalRingQ0Lat.constHom K x, by
      change (if PosSupport.zero M_hi = PosSupport.zero M_hi then x else 0) = x; simp⟩)).symm

/-- For any Noetherian domain `O'` with `K' = FractionRing O'` (`2 ≤ [F : ℚ]`, `[U.FiniteIndex]`,
`L ≠ ⊥`), the canonical lift `AdicCompletion (maximalIdeal T_{I_aug}) T_{I_aug} →+* T_{K'}` is
surjective. -/
theorem formalRingQ0Lat_locCompletion_surjective (hg : 2 ≤ Module.finrank ℚ F)
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L} [U.FiniteIndex]
    (hL_ne : L ≠ ⊥) (O' : Type) [CommRing O'] [IsDomain O'] [IsNoetherianRing O'] :
    let T := FormalRingQ0Lat L M_hi hL U hU hUL O'
    let K' := FractionRing O'
    let T_K := FormalRingQ0Lat L M_hi hL U hU hUL K'
    let I_aug := FormalRingQ0Lat.augIdeal (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) O'
    letI : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
    let T_loc := Localization.AtPrime I_aug
    let ι : T →+* T_K := formalRingQ0LatMap L M_hi hL U hU hUL (algebraMap O' K')
    let ι_loc : T_loc →+* T_K :=
      IsLocalization.lift (M := I_aug.primeCompl) (S := T_loc) (g := ι) fun s ↦ by
        let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
          (U := U) (hU := hU) (hUL := hUL) (R := K')
        refine (isUnit_iff_constCoeff_formalRingQ0Lat (ι s.1)).mpr (IsUnit.mk0 _ ?_)
        change algebraMap O' K' (FormalRingQ0Lat.constCoeffHom O' s.1) ≠ 0
        exact (map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr s.2
    letI := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
      (U := U) (hU := hU) (hUL := hUL) (R := K')
    letI := isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL_ne K' (hL := hL) (hU := hU)
      (hUL := hUL)
    have hle : (maximalIdeal T_loc).map ι_loc ≤ maximalIdeal T_K := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I_aug T_loc, Ideal.map_map]
      refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
      rw [Ideal.mem_comap, maximalIdeal_formalRingQ0Lat_field_eq_augIdeal K', RingHom.comp_apply,
        IsLocalization.lift_eq]
      change algebraMap O' K' (FormalRingQ0Lat.constCoeffHom O' a) = 0
      rw [show FormalRingQ0Lat.constCoeffHom O' a = 0 from ha, map_zero]
    Function.Surjective (adicCompletionLiftHom (maximalIdeal T_loc) (maximalIdeal T_K) ι_loc hle) := by
  classical
  intro T K' T_K I_aug T_loc ι ι_loc hle
  let _ : I_aug.IsPrime := isPrime_augIdeal_of_isDomain O'
  let _ := isLocalRing_formalRingQ0Lat (L := L) (M_hi := M_hi) (hL_hi := hL)
    (U := U) (hU := hU) (hUL := hUL) (R := K')
  let _ := isAdicComplete_maximalIdeal_formalRingQ0Lat_field hg hL_ne K' (hL := hL) (hU := hU)
    (hUL := hUL)
  have : IsDomain T := isDomain_formalRingQ0Lat
  have : IsNoetherianRing T := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O'
  have : IsNoetherianRing T_K := isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne K'
  obtain ⟨K_n, μ, hμ_mem, exS⟩ := exists_normDivisionSystem_of_ne_bot hg hL_ne (hL := hL)
    (hU := hU) (hUL := hUL)
  obtain ⟨S_O, hSO_y⟩ := (exS O').some
  obtain ⟨S_K, hSK_y⟩ := (exS K').some
  obtain ⟨S₀, hS₀_L, hspan_K⟩ := exists_orbitSumLat_span_top S_K
  let basis_O (s : {ν // ν ∈ S₀}) : T :=
    orbitSumLat O' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
      s.1 (hS₀_L s.1 s.2)
  let basis_K (s : {ν // ν ∈ S₀}) : T_K :=
    orbitSumLat K' (L := L) (M_hi := M_hi) (hL_hi := hL) (U := U) (hU := hU) (hUL := hUL)
      s.1 (hS₀_L s.1 s.2)
  have hι_const (o : O') :
      ι (FormalRingQ0Lat.constHom O' o) = FormalRingQ0Lat.constHom K' (algebraMap O' K' o) := by
    ext ν; change algebraMap O' K' (if ν = PosSupport.zero M_hi then o else 0) =
      if ν = PosSupport.zero M_hi then algebraMap O' K' o else 0
    split_ifs <;> simp
  have hι_orb (ν : PosSupport M_hi) (hν : ν.1 ∈ L) :
      ι (orbitSumLat O' ν hν) = orbitSumLat K' ν hν := by
    ext ν'
    change algebraMap O' K' ((orbitSumLat O' ν hν).1.1.coeff ν') =
      (orbitSumLat K' ν hν).1.1.coeff ν'
    rw [coeff_orbitSumLat, coeff_orbitSumLat]
    split_ifs <;> simp
  have hι_y (j : Fin K_n) : ι (S_O.y j) = S_K.y j := by
    rw [hSO_y j, hSK_y j]; exact hι_orb (μ j) (hμ_mem j)
  have hSK_y_mem (j : Fin K_n) : S_K.y j ∈ maximalIdeal T_K := by
    rw [maximalIdeal_formalRingQ0Lat_field_eq_augIdeal K']
    exact S_K.coeff_zero_eq_zero j
  have happrox (f : T_K) (n : ℕ) :
      ∃ (a : T) (d : O'), d ≠ 0 ∧
        FormalRingQ0Lat.constHom K' (algebraMap O' K' d) * f - ι a ∈ maximalIdeal T_K ^ n := by
    let : Algebra (MvPowerSeries (Fin K_n) K') T_K :=
      (mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero).toAlgebra
    have hset_eq : (S₀.attach.image basis_K : Set T_K) = Set.range basis_K := by
      ext x; simp
    have hf_mem : f ∈ Submodule.span (MvPowerSeries (Fin K_n) K') (Set.range basis_K) := by
      rw [← hset_eq, hspan_K]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf_mem
    have hcoeff_ev (P : MvPowerSeries (Fin K_n) K') :
        mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero P -
          ∑ α ∈ boundedExps K_n n,
            FormalRingQ0Lat.constHom K' (MvPowerSeries.coeff α P) * monomPow S_K.y α ∈
          maximalIdeal T_K ^ n := by
      have h1 : mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero P =
          adicCompleteMvPowerSeriesHom (maximalIdeal T_K) (FormalRingQ0Lat.constHom K') S_K.y
            hSK_y_mem P :=
        congrArg (fun g : MvPowerSeries (Fin K_n) K' →+* T_K ↦ g P)
          (mvPowerSeriesEvalLat_unique S_K.y S_K.coeff_zero_eq_zero _
            (fun r ↦ adicCompleteMvPowerSeriesHom_C _ _ _ hSK_y_mem r)
            (fun j ↦ adicCompleteMvPowerSeriesHom_X _ _ _ hSK_y_mem j)).symm
      rw [h1, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, adicCompleteMvPowerSeriesHom,
        IsAdicComplete.mk_liftRingHom]
      dsimp only [evalModPow, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [map_sum]
      exact Finset.sum_congr rfl fun α _ ↦ (map_mul _ _ _).symm
    choose num den hden_mem hdiv using fun (p : S₀ × boundedExps K_n n) ↦
      IsFractionRing.div_surjective (A := O') (MvPowerSeries.coeff p.2.1 (c p.1))
    let D : O' := ∏ p : S₀ × boundedExps K_n n, den p
    have hD_ne : D ≠ 0 := nonZeroDivisors.ne_zero
      (Submonoid.prod_mem O'⁰ fun p _ ↦ hden_mem p)
    let coeffO (s : S₀) (α : boundedExps K_n n) : O' :=
      num (s, α) * ∏ q ∈ Finset.univ.erase (s, α), den q
    have hcoeffO_eq (s : S₀) (α : boundedExps K_n n) :
        algebraMap O' K' (coeffO s α) =
          algebraMap O' K' D * MvPowerSeries.coeff α.1 (c s) := by
      dsimp only [coeffO, D]
      rw [← Finset.mul_prod_erase Finset.univ (fun q ↦ (den q : O')) (Finset.mem_univ (s, α)),
        ← hdiv (s, α), map_mul, map_mul]
      have hden0 : algebraMap O' K' (den (s, α)) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hden_mem (s, α))
      field_simp [hden0]
    let a : T := ∑ s : S₀,
      (∑ α ∈ (boundedExps K_n n).attach,
        FormalRingQ0Lat.constHom O' (coeffO s α) * monomPow S_O.y α.1) * basis_O s
    refine ⟨a, D, hD_ne, ?_⟩
    have hι_monom (α : Fin K_n →₀ ℕ) : ι (monomPow S_O.y α) = monomPow S_K.y α := by
      induction α using Finsupp.induction with
      | zero => simp [monomPow_zero]
      | single_add j k α _ _ ih => simp [monomPow_add, monomPow_single, hι_y, ih]
    have hι_a : ι a = FormalRingQ0Lat.constHom K' (algebraMap O' K' D) *
        ∑ s : S₀, (∑ α ∈ boundedExps K_n n,
          FormalRingQ0Lat.constHom K' (MvPowerSeries.coeff α (c s)) *
            monomPow S_K.y α) * basis_K s := by
      dsimp only [a]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_mul, map_sum, hι_orb s.1 (hS₀_L s.1 s.2), ← mul_assoc, Finset.mul_sum,
        ← Finset.sum_coe_sort (boundedExps K_n n)]
      congr 1
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [map_mul, hι_const, hι_monom, hcoeffO_eq s α, map_mul, mul_assoc]
    have hf_sum : f = ∑ s : S₀,
        mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero (c s) * basis_K s := by
      rw [← hc, Finsupp.sum_fintype c (fun i a ↦ a • basis_K i) (fun _ ↦ zero_smul _ _)]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [Algebra.smul_def]; rfl
    rw [hι_a, hf_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun s _ ↦ ?_
    rw [show FormalRingQ0Lat.constHom K' (algebraMap O' K' D) *
        (mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero (c s) * basis_K s) -
        FormalRingQ0Lat.constHom K' (algebraMap O' K' D) *
          ((∑ α ∈ boundedExps K_n n,
            FormalRingQ0Lat.constHom K' (MvPowerSeries.coeff α (c s)) *
              monomPow S_K.y α) * basis_K s) =
        (FormalRingQ0Lat.constHom K' (algebraMap O' K' D) * basis_K s) *
          (mvPowerSeriesEvalLat S_K.y S_K.coeff_zero_eq_zero (c s) -
            ∑ α ∈ boundedExps K_n n,
              FormalRingQ0Lat.constHom K' (MvPowerSeries.coeff α (c s)) *
                monomPow S_K.y α) by ring]
    exact Ideal.mul_mem_left _ _ (hcoeff_ev (c s))
  have happrox_loc (f : T_K) (n : ℕ) :
      ∃ x : T_loc, f - ι_loc x ∈ maximalIdeal T_K ^ n := by
    obtain ⟨a, d, hd0, hmem⟩ := happrox f n
    have hd_nmem : FormalRingQ0Lat.constHom O' d ∈ I_aug.primeCompl := by
      change FormalRingQ0Lat.constCoeffHom O' (FormalRingQ0Lat.constHom O' d) ≠ 0
      rw [constCoeffHom_constHom]; exact hd0
    let x : T_loc := IsLocalization.mk' T_loc a ⟨FormalRingQ0Lat.constHom O' d, hd_nmem⟩
    have hx_eq : FormalRingQ0Lat.constHom K' (algebraMap O' K' d) * ι_loc x = ι a := by
      have h1 := IsLocalization.mk'_spec' T_loc a ⟨FormalRingQ0Lat.constHom O' d, hd_nmem⟩
      have h2 := congrArg ι_loc h1
      rw [map_mul, show ι_loc (algebraMap T T_loc a) = ι a from IsLocalization.lift_eq _ a,
        show ι_loc (algebraMap T T_loc (FormalRingQ0Lat.constHom O' d)) =
          FormalRingQ0Lat.constHom K' (algebraMap O' K' d) from
          (IsLocalization.lift_eq _ (FormalRingQ0Lat.constHom O' d)).trans (hι_const d)] at h2
      exact h2
    have hu : IsUnit (FormalRingQ0Lat.constHom K' (algebraMap O' K' d) : T_K) :=
      (IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective O' K')).mpr hd0)).map
        (FormalRingQ0Lat.constHom K' : K' →+* T_K)
    refine ⟨x, ?_⟩
    rw [← Ideal.mul_unit_mem_iff_mem (maximalIdeal T_K ^ n) hu, mul_comm _ (FormalRingQ0Lat.constHom K' (algebraMap O' K' d)), mul_sub, hx_eq]
    exact hmem
  have hmap_max : (maximalIdeal T_loc).map ι_loc = maximalIdeal T_K := by
    apply le_antisymm hle
    have hnak : maximalIdeal T_K ≤ (maximalIdeal T_loc).map ι_loc + maximalIdeal T_K ^ 2 := by
      intro f hf
      obtain ⟨x, hx⟩ := happrox_loc f 2
      have hx1 : ι_loc x ∈ maximalIdeal T_K := by
        have hx' : f - ι_loc x ∈ maximalIdeal T_K := Ideal.pow_le_self (by decide : 2 ≠ 0) hx
        simpa using Ideal.sub_mem _ hf hx'
      have hx_loc : x ∈ maximalIdeal T_loc :=
        (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp hx1 (hu.map ι_loc)
      rw [show f = ι_loc x + (f - ι_loc x) by ring]
      exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ hx_loc) hx
    have hnak' : maximalIdeal T_K ≤
        ((maximalIdeal T_loc).map ι_loc) ⊔ maximalIdeal T_K • maximalIdeal T_K := by
      simpa [pow_two, smul_eq_mul] using hnak
    exact Submodule.le_of_le_smul_of_le_jacobson
      (IsNoetherian.noetherian (maximalIdeal T_K))
      (IsLocalRing.ringJacobson_eq_maximalIdeal T_K).ge hnak'
  have hres : Function.Surjective (Ideal.quotientMap (maximalIdeal T_K) ι_loc
      (Ideal.map_le_iff_le_comap.mp hmap_max.le)) := by
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, hx⟩ := happrox_loc f 1
    rw [pow_one] at hx
    refine ⟨Ideal.Quotient.mk _ x, ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq]
    simpa [neg_sub] using (maximalIdeal T_K).neg_mem hx
  have hsurj := adicCompletionLiftHom_surjective_of_map_maximalIdeal_eq ι_loc hmap_max hres
  refine fun y ↦ ?_
  obtain ⟨x, hx⟩ := hsurj y
  exact ⟨x, by simpa using hx⟩

end FormalRingQ0LatCompletion

end Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
