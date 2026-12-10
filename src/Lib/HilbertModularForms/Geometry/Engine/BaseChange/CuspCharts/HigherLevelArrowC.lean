module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.AdicCompletionUnique
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelArrowA
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelFiniteFiber
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0LatIso
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.BaseChangeCuspPoint
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.HigherLevelJoinProps
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.Tactic.Ext
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Arrow C (`R̂_join → Q_join`) Integrality (`M2b`)
Defines `joinUnitSubgroup`, `joinNullChartToQ0Lat`, `joinC0StalkToQ0Lat`, and proves **Arrow C**
(`isIntegral_adicCompletion_join_to_q0`) via `thetaNormDivisionSystem` and
`isIntegral_of_normDivisionSystem_unitLe`.
-/
@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over Scheme
open TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open New New.LineBundle New.ProjSpace New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section JoinUnits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]

/-- Joint unit subgroup `U_j := rmLevelTorsionUnitSubgroup(r, i) ⊓ rmAugCuspUnitSubgroup(r_big)`. -/
def joinUnitSubgroup (par : ThetaHigherLevelParams P he hn hr hr3 i p) : Subgroup (𝓞 F)ˣ :=
  rmLevelTorsionUnitSubgroup P e n r i ⊓ rmAugCuspUnitSubgroup P e n par.r_big
theorem joinUnitSubgroup_le_sqCong (par : ThetaHigherLevelParams P he hn hr hr3 i p) :
    joinUnitSubgroup par ≤ sqCongUnitSubgroup (F := F) par.C_odd := by
  refine inf_le_left.trans ?_; rintro u ⟨v, hv, rfl⟩; refine ⟨v, ?_, rfl⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  refine Ideal.mem_span_singleton.mpr ⟨(4 : 𝓞 F) * w, ?_⟩; rw [hw, par.hC_eq]; push_cast; ring
theorem joinUnitSubgroup_le_totPos (par : ThetaHigherLevelParams P he hn hr hr3 i p) :
    joinUnitSubgroup par ≤ NumberField.totallyPositiveIntegerUnits (K := F) :=
  (joinUnitSubgroup_le_sqCong par).trans (sqCongUnitSubgroup_le_totPos par.C_odd)
theorem joinUnitSubgroup_stab (par : ThetaHigherLevelParams P he hn hr hr3 i p) :
    ∀ u ∈ joinUnitSubgroup par, ∀ ν ∈ par.L_big, ((u : (𝓞 F)ˣ) : F) * ν ∈ par.L_big :=
  fun u hu ↦ par.stab_L_big u (joinUnitSubgroup_le_sqCong par hu)

/-- Canonical inclusion `par.L_big ≤ par.M_hi_big`. -/
theorem L_big_le_M_hi_big (par : ThetaHigherLevelParams P he hn hr hr3 i p) :
    par.L_big ≤ ((par.M_hi_big : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ :=
  le_rfl

theorem joinUnitSubgroup_finiteIndex_in_sqCong (par : ThetaHigherLevelParams P he hn hr hr3 i p) :
    ((joinUnitSubgroup par).subgroupOf (sqCongUnitSubgroup (F := F) par.C_odd)).FiniteIndex := by
  have _ : (rmLevelTorsionUnitSubgroup (F := F) P e n r i).FiniteIndex :=
    rmLevelTorsionUnitSubgroup_finiteIndex P he hn hr i
  have h_aug_eq : rmAugCuspUnitSubgroup (F := F) P e n par.r_big =
      sqCongUnitSubgroup (4 * par.r_big * Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n))) := by
    ext u; constructor <;> rintro ⟨v, hv, rfl⟩ <;> refine ⟨v, ?_, rfl⟩ <;>
      · show (v : 𝓞 F) - 1 ∈ Ideal.span _; push_cast at hv ⊢; exact hv
  have _ : (rmAugCuspUnitSubgroup (F := F) P e n par.r_big).FiniteIndex := by
    have hNbig0 : par.r_big * par.r_big * n ≠ 0 :=
      mul_ne_zero (mul_ne_zero par.hr_big_odd.pos.ne' par.hr_big_odd.pos.ne') hn.pos.ne'
    have _ : Finite (RMLevelIndex P e (par.r_big * par.r_big * n)) := finite_rmLevelIndex P he hNbig0
    have hne : 4 * par.r_big * Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) par.hr_big_odd.pos.ne') Nat.card_pos.ne'
    rw [h_aug_eq]
    exact CuspCharts.sqCongUnitSubgroup_finiteIndex (C := _) hne
  have _ : (joinUnitSubgroup par).FiniteIndex := by
    change (rmLevelTorsionUnitSubgroup P e n r i ⊓ rmAugCuspUnitSubgroup P e n par.r_big).FiniteIndex
    infer_instance
  exact inferInstance

end JoinUnits

section ArrowC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {hpad : RMHasPadding F r 1} {i : ℕ}
  {h_deg : IsCutDegree (RMLevelIndex P e (r * r * n)) i r (rmThetaRank P e n r)}
  [Fintype (RMLevelIndex P e (r * r * n))] [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {M m p : ℕ} [NeZero M] [NeZero m] [Fact p.Prime]
  {G : GlobalAugmentedSetup P he hn hr hr3 hpad i h_deg M m}
  {hpD : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n)) * M * m}
  [NeZero (Nat.card (RMLevelIndex P e (r * r * n)) * M * m)]
  {S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * n)) * M * m) p hpD}
  {par : ThetaHigherLevelParams P he hn hr hr3 i p}
  {ζ_T : (OGlob (Nat.card (RMLevelIndex P e (r * r * n))) M m)ˣ}
  {hζ_T : G.ιO ζ_T = zetaLevelComplex P e n r}

/-- Completed base DVR `MD.B.S_big.OUnr`. -/
abbrev JoinOUnrBig (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Type :=
  let _ := MD.instNeZero_Mbig; MD.B.S_big.OUnr

/-- Ambient formal `q`-expansion ring `Q_join` at level `par.M_hi_big` with unit subgroup `joinUnitSubgroup par`. -/
abbrev JoinQ0LatRing (MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T) : Type :=
  FormalRingQ0Lat par.L_big par.M_hi_big (L_big_le_M_hi_big par) (joinUnitSubgroup par)
    (joinUnitSubgroup_le_totPos par) (joinUnitSubgroup_stab par) (JoinOUnrBig MD)

theorem joinNullChartToFormalQSeries_mem_formalRingQ0_base
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (x : Γ(C0_j.scheme.left, joinNullV0 C0_j)) :
    joinNullChartToFormalQSeries C0_j x ∈
      FormalRingQ0 par.M_hi_big (joinUnitSubgroup par) (joinUnitSubgroup_le_totPos par) (JoinOBig MD) := by
  let _ := MD.instNeZero_Mbig; let _ := MD.instFin_big
  obtain ⟨Q, rfl⟩ := joinNullChartPresentation_surj C0_j x
  induction Q using MvPolynomial.induction_on with
  | C o =>
    rw [joinNullChartToFormalQSeries_apply_C]
    intro u; ext ν
    have h0 : PosSupport.smulUnit u.1⁻¹ (inv_mem (joinUnitSubgroup_le_totPos par u.2)) ν = PosSupport.zero _ ↔
        ν = PosSupport.zero _ := by
      simp only [Subtype.ext_iff]; change (((u.1⁻¹ : (𝓞 F)ˣ) : F) * ν.1 = 0) ↔ ν.1 = 0
      exact mul_eq_zero.trans (or_iff_right ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero _)))
    change (if _ then o else 0) = (if _ then o else 0)
    by_cases hν : ν = PosSupport.zero _
    · rw [ite_eq_left (h0.mpr hν), ite_eq_left hν]
    · rw [ite_eq_right (mt h0.mp hν), ite_eq_right hν]
  | add p₁ p₂ h1 h2 =>
    rw [map_add (joinNullChartPresentation C0_j), map_add (joinNullChartToFormalQSeries C0_j)]
    exact Subring.add_mem _ h1 h2
  | mul_X p₁ k h1 =>
    rw [map_mul (joinNullChartPresentation C0_j), map_mul (joinNullChartToFormalQSeries C0_j)]
    refine Subring.mul_mem _ h1 ?_
    rw [joinNullChartToFormalQSeries_apply_X]
    intro u
    let hle_big : (rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ≤ par.M_hi_big := le_sup_left
    change FormalQSeries.smulUnit u.1 (joinUnitSubgroup_le_totPos par u.2)
        (formalQSeriesOfLe hle_big _ _ *
          formalQSeriesOfLe (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par)) _ _) = _
    rw [map_mul (FormalQSeries.smulUnit u.1 (joinUnitSubgroup_le_totPos par u.2)),
      formalQSeriesOfLe_smulUnit, formalQSeriesOfLe_smulUnit]
    have hζ_big_pow : MD.ζ_big ^ Nat.card (RMLevelIndex P e (par.r_big * par.r_big * n)) = 1 := by
      apply Units.ext; apply MD.B.hιO_big_inj
      rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, MD.hζ_big]
      dsimp only [zetaLevelComplex]
      rw [Units.val_mk0, ← Complex.exp_natCast_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
    have hζ_T_big_pow : MD.ζ_T_big ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1 := by
      apply Units.ext; apply MD.B.hιO_big_inj
      rw [Units.val_pow_eq_pow_val, Units.val_one, map_pow, map_one, MD.hζ_T_big]
      dsimp only [zetaLevelComplex]
      rw [Units.val_mk0, ← Complex.exp_natCast_mul,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), Complex.exp_two_pi_mul_I]
    exact congrArg₂ (· * ·)
      (congrArg (formalQSeriesOfLe _ _) ((rmAugNullRatioQSeries_mem_formalRingQ0 P he hn par.hr_big_odd (k false) hζ_big_pow) ⟨u.1, u.2.2⟩))
      (congrArg (formalQSeriesOfLe _ _) ((rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr (k true) hζ_T_big_pow)
        ⟨u.1, rmLevelTorsionUnitSubgroup_le_aug P he hn hr i u.2.1⟩))

theorem joinNullChartToFormalQSeries_mem_formalRingQ0
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (x : Γ(C0_j.scheme.left, joinNullV0 C0_j)) :
    let _ := MD.instNeZero_Mbig
    TateCuspData.mapFormalQSeries MD.B.S_big.toUnr (joinNullChartToFormalQSeries C0_j x) ∈
      FormalRingQ0 par.M_hi_big (joinUnitSubgroup par) (joinUnitSubgroup_le_totPos par) (JoinOUnrBig MD) :=
  let _ := MD.instNeZero_Mbig
  fun u ↦ congrArg (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr) (joinNullChartToFormalQSeries_mem_formalRingQ0_base C0_j x u)

/-- Chart `q`-expansion hom `Γ(C0_join, joinNullV0 C0_j) →+* JoinQ0LatRing MD`. -/
def joinNullChartToQ0Lat {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    Γ(C0_j.scheme.left, joinNullV0 C0_j) →+* JoinQ0LatRing MD :=
  let _ := MD.instNeZero_Mbig
  let raw : Γ(C0_j.scheme.left, joinNullV0 C0_j) →+* FormalQSeries F par.M_hi_big (JoinOUnrBig MD) :=
    (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr).comp (joinNullChartToFormalQSeries C0_j)
  let raw0 : Γ(C0_j.scheme.left, joinNullV0 C0_j) →+*
      FormalRingQ0 par.M_hi_big (joinUnitSubgroup par) (joinUnitSubgroup_le_totPos par) (JoinOUnrBig MD) :=
    raw.codRestrict (FormalRingQ0 par.M_hi_big (joinUnitSubgroup par) (joinUnitSubgroup_le_totPos par)
      (JoinOUnrBig MD)) (joinNullChartToFormalQSeries_mem_formalRingQ0 C0_j)
  raw0.codRestrict (FormalRingQ0Lat par.L_big par.M_hi_big (L_big_le_M_hi_big par) (joinUnitSubgroup par)
    (joinUnitSubgroup_le_totPos par) (joinUnitSubgroup_stab par) (JoinOUnrBig MD))
    fun _ ν hν ↦ absurd ν.2.1 hν

theorem isUnit_joinNullChartToQ0Lat_of_notMem
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (s : Γ(C0_j.scheme.left, joinNullV0 C0_j))
    (hs : s ∉ joinC0CuspIdeal C0_j) :
    IsUnit (joinNullChartToQ0Lat C0_j s) := by
  let _ := MD.instNeZero_Mbig
  refine (isUnit_iff_constCoeff_formalRingQ0Lat (joinNullChartToQ0Lat C0_j s)).mpr ?_
  change IsUnit (MD.B.S_big.toUnr (FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j s)))
  have hnot : FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j s) ∉ MD.B.S_big.𝔭 := hs
  exact (IsLocalization.map_units MD.B.S_big.RLoc (⟨_, hnot⟩ : MD.B.S_big.𝔭.primeCompl)).map
    (algebraMap MD.B.S_big.RLoc (JoinOUnrBig MD))

/-- Local stalk hom `𝒪_{C0_join, c_join} →+* JoinQ0LatRing MD`. -/
def joinC0StalkToQ0Lat {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    let _ : (joinC0CuspIdeal C0_j).IsPrime := isPrime_joinC0CuspIdeal C0_j
    Localization.AtPrime (joinC0CuspIdeal C0_j) →+* JoinQ0LatRing MD :=
  let _ : (joinC0CuspIdeal C0_j).IsPrime := isPrime_joinC0CuspIdeal C0_j
  IsLocalization.lift (M := (joinC0CuspIdeal C0_j).primeCompl) (g := joinNullChartToQ0Lat C0_j)
    (fun s ↦ isUnit_joinNullChartToQ0Lat_of_notMem C0_j s.1 s.2)

theorem joinC0StalkToQ0Lat_algebraMap {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) (a : Γ(C0_j.scheme.left, joinNullV0 C0_j)) :
    let _ : (joinC0CuspIdeal C0_j).IsPrime := isPrime_joinC0CuspIdeal C0_j
    joinC0StalkToQ0Lat C0_j (algebraMap _ (Localization.AtPrime (joinC0CuspIdeal C0_j)) a) =
      joinNullChartToQ0Lat C0_j a :=
  IsLocalization.lift_eq (fun s ↦ isUnit_joinNullChartToQ0Lat_of_notMem C0_j s.1 s.2) a

theorem isLocalHom_joinC0StalkToQ0Lat {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    let _ := MD.instNeZero_Mbig; let _ : (joinC0CuspIdeal C0_j).IsPrime := isPrime_joinC0CuspIdeal C0_j
    let _ := isLocalRing_formalRingQ0Lat (L := par.L_big) (M_hi := par.M_hi_big) (hL_hi := L_big_le_M_hi_big par)
      (U := joinUnitSubgroup par) (hU := joinUnitSubgroup_le_totPos par) (hUL := joinUnitSubgroup_stab par) (R := JoinOUnrBig MD)
    IsLocalHom (joinC0StalkToQ0Lat C0_j) := by
  intro _ _ _; refine ⟨fun x hx ↦ ?_⟩
  obtain ⟨⟨a, s⟩, hmk⟩ := IsLocalization.mk'_surjective (joinC0CuspIdeal C0_j).primeCompl x
  dsimp only at hmk; rw [← hmk] at hx ⊢
  have hunit_a : IsUnit (joinNullChartToQ0Lat C0_j a) := by
    have hsp : joinC0StalkToQ0Lat C0_j (IsLocalization.mk' _ a s) * joinNullChartToQ0Lat C0_j s.1 =
        joinNullChartToQ0Lat C0_j a := by
      have h1 := congrArg (joinC0StalkToQ0Lat C0_j) (IsLocalization.mk'_spec (S := Localization.AtPrime (joinC0CuspIdeal C0_j)) a s)
      rw [map_mul (joinC0StalkToQ0Lat C0_j), joinC0StalkToQ0Lat_algebraMap, joinC0StalkToQ0Lat_algebraMap] at h1
      exact h1
    rw [← hsp]; exact hx.mul (isUnit_joinNullChartToQ0Lat_of_notMem C0_j s.1 s.2)
  have hunit_a' := (isUnit_iff_constCoeff_formalRingQ0Lat (joinNullChartToQ0Lat C0_j a)).mp hunit_a
  have ha_not : a ∉ joinC0CuspIdeal C0_j := fun ha ↦ by
    have hm1 : algebraMap (JoinOBig MD) MD.B.S_big.RLoc
        (FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j a)) ∈ maximalIdeal MD.B.S_big.RLoc := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ ha
    have hm2 : MD.B.S_big.toUnr (FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j a)) ∈
        maximalIdeal (JoinOUnrBig MD) := by
      rw [AdicCompletion.maximalIdeal_eq_map (R := MD.B.S_big.RLoc)]; exact Ideal.mem_map_of_mem _ hm1
    exact ((mem_maximalIdeal _).mp hm2) hunit_a'
  have hu_s : IsUnit (algebraMap Γ(C0_j.scheme.left, joinNullV0 C0_j)
      (Localization.AtPrime (joinC0CuspIdeal C0_j)) s.1) :=
    IsLocalization.map_units _ s
  have hu_a : IsUnit (algebraMap Γ(C0_j.scheme.left, joinNullV0 C0_j)
      (Localization.AtPrime (joinC0CuspIdeal C0_j)) a) :=
    IsLocalization.map_units _ (⟨a, ha_not⟩ : (joinC0CuspIdeal C0_j).primeCompl)
  exact (IsUnit.mul_iff.mp (by rw [IsLocalization.mk'_spec]; exact hu_a)).1

/-- **Arrow C (`M2b`):** `formalRingQ0LatAdicLiftHom (joinC0StalkToQ0Lat C0_j)` is integral. -/
theorem isIntegral_adicCompletion_join_to_q0
    {MD : HigherLevelModelData P he hn hr hr3 hpad i h_deg G S par ζ_T hζ_T}
    (C0_j : RMJoinNullClosure MD) :
    let _ := MD.instNeZero_Mbig; let _ : (joinC0CuspIdeal C0_j).IsPrime := isPrime_joinC0CuspIdeal C0_j
    let _ := isLocalHom_joinC0StalkToQ0Lat C0_j
    (formalRingQ0LatAdicLiftHom (joinC0StalkToQ0Lat C0_j)).IsIntegral := by
  intro _ _ _; let _ := MD.instFin_big
  let _ : IsNoetherianRing (JoinOBig MD) := isNoetherianRing_cycAway _ _
  let _ : IsNoetherianRing Γ(C0_j.scheme.left, joinNullV0 C0_j) := isNoetherianRing_joinNull C0_j
  let p_j := joinC0CuspIdeal C0_j; let R_j := Localization.AtPrime p_j
  let Rhat_j := AdicCompletion (maximalIdeal R_j) R_j
  let _ : IsAdicComplete (maximalIdeal Rhat_j) Rhat_j := inferInstance
  let _ := isLocalRing_formalRingQ0Lat (L := par.L_big) (M_hi := par.M_hi_big) (hL_hi := L_big_le_M_hi_big par)
    (U := joinUnitSubgroup par) (hU := joinUnitSubgroup_le_totPos par) (hUL := joinUnitSubgroup_stab par) (R := JoinOUnrBig MD)
  let ψhat : Rhat_j →+* JoinQ0LatRing MD := formalRingQ0LatAdicLiftHom (joinC0StalkToQ0Lat C0_j)
  let baseJ : JoinOBig MD →+* Γ(C0_j.scheme.left, joinNullV0 C0_j) := openBaseRingHom C0_j.scheme.hom (joinNullV0 C0_j)
  have hbase_q (o : JoinOBig MD) : joinNullChartToFormalQSeries C0_j (baseJ o) = FormalQSeries.constHom o := by
    have h1 : baseJ o = ((joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j))
        (openBaseRingHom MD.C0_r.scheme.hom ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) o) := by
      have ha := openBaseRingHom_comp_app (joinNullProjR C0_j).left C0_j.scheme.hom MD.C0_r.scheme.hom
        (Over.w (joinNullProjR C0_j)) ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) o
      have hr_app : (joinNullProjR C0_j).left.appLE _ _ (joinNullV0_le_r C0_j)
          (openBaseRingHom MD.C0_r.scheme.hom _ o) =
          C0_j.scheme.left.presheaf.map (homOfLE (joinNullV0_le_r C0_j)).op
            ((joinNullProjR C0_j).left.app _ (openBaseRingHom MD.C0_r.scheme.hom _ o)) := rfl
      rw [hr_app, ha]; dsimp only [baseJ, openBaseRingHom]
      have hc : C0_j.scheme.left.presheaf.map (homOfLE (le_top : _ ≤ ⊤)).op ≫
          C0_j.scheme.left.presheaf.map (homOfLE (joinNullV0_le_r C0_j)).op =
          C0_j.scheme.left.presheaf.map (homOfLE (le_top : joinNullV0 C0_j ≤ ⊤)).op := by
        rw [← Functor.map_comp]; rfl
      exact (ConcreteCategory.congr_hom hc (((Scheme.ΓSpecIso (.of (JoinOBig MD))).inv ≫ C0_j.scheme.hom.appTop) o)).symm
    have hconst_val : (rmAugNullChartToFormalRingQ0 MD.B.hιO_big_inj MD.ζ_T_big MD.hζ_T_big MD.C0_r
        (openBaseRingHom MD.C0_r.scheme.hom ((rmAugC0Bundle MD.C0_r).opens (Sum.inl 0)) o)).1 =
        FormalQSeries.constHom o := by
      rw [rmAugNullChartToFormalRingQ0_openBaseRingHom]; rfl
    rw [h1, joinNullChartToFormalQSeries_comp_r C0_j, hconst_val]
    apply FormalQSeries.ext; funext ν
    change (formalQSeriesOfLe (hle_aug_r_big (he := he) (hn := hn) (hr := hr) (par := par))
      (JoinOBig MD) (FormalQSeries.constHom o)).coeff ν = (FormalQSeries.constHom o).coeff ν
    dsimp only [formalQSeriesOfLe, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    by_cases h0 : ν = PosSupport.zero _
    · subst h0
      split_ifs with hz
      · change (if (⟨(PosSupport.zero par.M_hi_big).1, hz, (PosSupport.zero par.M_hi_big).2.2⟩ :
            PosSupport _) = PosSupport.zero _ then o else 0) =
          if PosSupport.zero par.M_hi_big = PosSupport.zero par.M_hi_big then o else 0
        split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h2 | exact absurd (Subtype.ext rfl) h1
      · exact absurd (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F).zero_mem hz
    · change (if hm : ↑ν ∈ (rmAugQLattice P he hn hr : FractionalIdeal (𝓞 F)⁰ F) then
        if (⟨ν.1, hm, ν.2.2⟩ : PosSupport _) = PosSupport.zero _ then o else 0 else 0) =
        if ν = PosSupport.zero _ then o else 0
      rw [ite_eq_right h0]; split_ifs with hm hz
      · exact absurd (Subtype.ext (Subtype.mk.inj hz)) h0
      · rfl
      · rfl
  have hbase_over : p_j.comap baseJ = MD.B.S_big.𝔭 := by
    ext o; change FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j (baseJ o)) ∈ MD.B.S_big.𝔭 ↔ _
    rw [hbase_q o]; change (if PosSupport.zero _ = PosSupport.zero _ then o else 0) ∈ _ ↔ _
    split_ifs with h
    · rfl
    · exact absurd rfl h
  let base_loc : MD.B.S_big.RLoc →+* R_j := Localization.localRingHom MD.B.S_big.𝔭 p_j baseJ hbase_over.symm
  have hbase_le : (maximalIdeal MD.B.S_big.RLoc).map base_loc ≤ maximalIdeal R_j :=
    Ideal.map_le_iff_le_comap.mpr fun x hx ↦ (mem_maximalIdeal _).mpr fun hu ↦
      (mem_maximalIdeal _).mp hx (isUnit_of_map_unit base_loc x hu)
  let cA : JoinOUnrBig MD →+* Rhat_j := adicCompletionLiftQuotHom (maximalIdeal MD.B.S_big.RLoc) (maximalIdeal R_j) base_loc hbase_le
  have hcA_compat : ψhat.comp cA = FormalRingQ0Lat.constHom (JoinOUnrBig MD) := by
    have _ : IsNoetherianRing MD.B.S_big.RLoc := inferInstance
    refine adicCompletion_hom_eq_of_of_eq (ψhat.comp cA) (FormalRingQ0Lat.constHom (JoinOUnrBig MD))
      (fun m hm ↦ ?_) (fun m hm ↦ ?_) fun r₀ ↦ ?_
    · rw [RingHom.comp_apply, show cA (AdicCompletion.of _ _ m) = AdicCompletion.of _ R_j (base_loc m) from by
        ext n; exact adicCompletionLiftQuotHom_val _ _ base_loc hbase_le (AdicCompletion.of _ _ m) n m rfl,
        formalRingQ0LatAdicLiftHom_of]
      exact (mem_maximalIdeal _).mpr fun hu ↦ (mem_maximalIdeal _).mp (hbase_le (Ideal.mem_map_of_mem _ hm))
        (isUnit_of_map_unit (joinC0StalkToQ0Lat C0_j) _ hu)
    · rw [mem_maximalIdeal, mem_nonunits_iff]
      refine (isUnit_iff_constCoeff_formalRingQ0Lat (FormalRingQ0Lat.constHom (JoinOUnrBig MD) (AdicCompletion.of _ _ m))).not.mpr ?_
      change ¬ IsUnit (if PosSupport.zero par.M_hi_big = PosSupport.zero par.M_hi_big then
        AdicCompletion.of _ _ m else 0)
      split_ifs with h
      · exact (mem_maximalIdeal _).mp (AdicCompletion.maximalIdeal_eq_map (R := MD.B.S_big.RLoc) ▸ Ideal.mem_map_of_mem _ hm)
      · exact absurd rfl h
    · rw [RingHom.comp_apply, show cA (AdicCompletion.of _ _ r₀) = AdicCompletion.of _ R_j (base_loc r₀) from by
        ext n; exact adicCompletionLiftQuotHom_val _ _ base_loc hbase_le (AdicCompletion.of _ _ r₀) n r₀ rfl,
        formalRingQ0LatAdicLiftHom_of]
      obtain ⟨⟨o, s⟩, hmk⟩ := IsLocalization.mk'_surjective MD.B.S_big.𝔭.primeCompl r₀
      dsimp only at hmk; have hsp := IsLocalization.mk'_spec (S := MD.B.S_big.RLoc) o s; rw [hmk] at hsp
      have hunit_s : IsUnit (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
          (AdicCompletion.of (maximalIdeal MD.B.S_big.RLoc) MD.B.S_big.RLoc
            (algebraMap (JoinOBig MD) MD.B.S_big.RLoc s.1)) : JoinQ0LatRing MD) :=
        ((IsLocalization.map_units MD.B.S_big.RLoc s).map (algebraMap MD.B.S_big.RLoc (JoinOUnrBig MD))).map _
      have halg (o' : JoinOBig MD) : joinC0StalkToQ0Lat C0_j (base_loc (algebraMap (JoinOBig MD) MD.B.S_big.RLoc o')) =
          FormalRingQ0Lat.constHom (JoinOUnrBig MD) (MD.B.S_big.toUnr o') := by
        rw [Localization.localRingHom_to_map, joinC0StalkToQ0Lat_algebraMap]; apply Subtype.ext; apply Subtype.ext
        change (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr (joinNullChartToFormalQSeries C0_j (baseJ o'))) = _
        rw [hbase_q o']; apply FormalQSeries.ext; funext ν
        change MD.B.S_big.toUnr (if ν = PosSupport.zero _ then o' else 0) = if ν = PosSupport.zero _ then MD.B.S_big.toUnr o' else 0
        by_cases h : ν = PosSupport.zero _
        · rw [ite_eq_left h, ite_eq_left h]
        · rw [ite_eq_right h, ite_eq_right h, map_zero]
      refine hunit_s.mul_right_cancel ?_
      have hlhs : joinC0StalkToQ0Lat C0_j (base_loc r₀) * (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
          (AdicCompletion.of (maximalIdeal MD.B.S_big.RLoc) MD.B.S_big.RLoc
            (algebraMap (JoinOBig MD) MD.B.S_big.RLoc s.1)) : JoinQ0LatRing MD) =
          FormalRingQ0Lat.constHom (JoinOUnrBig MD) (MD.B.S_big.toUnr o) := by
        change joinC0StalkToQ0Lat C0_j (base_loc r₀) *
            FormalRingQ0Lat.constHom (JoinOUnrBig MD) (MD.B.S_big.toUnr s.1) = _
        rw [← halg s.1, ← map_mul (joinC0StalkToQ0Lat C0_j), ← map_mul base_loc, hsp, halg o]
      have hrhs : (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
            (AdicCompletion.of (maximalIdeal MD.B.S_big.RLoc) MD.B.S_big.RLoc r₀) : JoinQ0LatRing MD) *
          (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
            (AdicCompletion.of (maximalIdeal MD.B.S_big.RLoc) MD.B.S_big.RLoc
              (algebraMap (JoinOBig MD) MD.B.S_big.RLoc s.1)) : JoinQ0LatRing MD) =
          FormalRingQ0Lat.constHom (JoinOUnrBig MD) (MD.B.S_big.toUnr o) := by
        change (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
            (algebraMap MD.B.S_big.RLoc (JoinOUnrBig MD) r₀) : JoinQ0LatRing MD) *
          (FormalRingQ0Lat.constHom (JoinOUnrBig MD)
            (algebraMap MD.B.S_big.RLoc (JoinOUnrBig MD)
              (algebraMap (JoinOBig MD) MD.B.S_big.RLoc s.1)) : JoinQ0LatRing MD) = _
        rw [← map_mul (FormalRingQ0Lat.constHom (JoinOUnrBig MD) : JoinOUnrBig MD →+* JoinQ0LatRing MD),
          ← map_mul (algebraMap MD.B.S_big.RLoc (JoinOUnrBig MD)), hsp]; rfl
      exact hlhs.trans hrhs.symm
  let ζ_unr : (JoinOUnrBig MD)ˣ := Units.map MD.B.S_big.toUnr.toMonoidHom MD.ζ_big
  have hlift (j : Fin par.K) := exists_join_thetaHigherLevelSum C0_j j
  let x_j (j : Fin par.K) : Rhat_j := AdicCompletion.of (maximalIdeal R_j) R_j (algebraMap _ R_j (hlift j).choose)
  have hx_mem (j : Fin par.K) : x_j j ∈ maximalIdeal Rhat_j := by
    rw [TauCeti.AdicCompletion.maximalIdeal_eq_map_of_le le_rfl (IsNoetherian.noetherian _)]
    refine Ideal.mem_map_of_mem _ ?_
    change algebraMap Γ(C0_j.scheme.left, joinNullV0 C0_j) R_j (hlift j).choose ∈ maximalIdeal R_j
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    refine Ideal.mem_map_of_mem _ ?_
    change FormalQSeries.constCoeffHom (joinNullChartToFormalQSeries C0_j (hlift j).choose) ∈ MD.B.S_big.𝔭
    rw [(hlift j).choose_spec]
    have h0 : (thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j).1.1.coeff (PosSupport.zero _) = 0 :=
      (thetaNormDivisionSystem par (JoinOBig MD) MD.ζ_big).coeff_zero_eq_zero j
    change (thetaHigherLevelSum par (JoinOBig MD) MD.ζ_big j).1.1.coeff (PosSupport.zero _) ∈ MD.B.S_big.𝔭
    rw [h0]; exact Ideal.zero_mem _
  have _ : (sqCongUnitSubgroup (F := F) par.C_odd).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F) (C := par.C_odd) par.hC_odd.pos.ne'
  have _ : ((joinUnitSubgroup par).subgroupOf (sqCongUnitSubgroup (F := F) par.C_odd)).FiniteIndex :=
    joinUnitSubgroup_finiteIndex_in_sqCong par
  refine isIntegral_of_normDivisionSystem_unitLe (joinUnitSubgroup_le_sqCong par)
    (thetaNormDivisionSystem par (JoinOUnrBig MD) ζ_unr) (maximalIdeal Rhat_j) ψhat cA hcA_compat x_j hx_mem fun j ↦ ?_
  dsimp only [ψhat, x_j]; rw [formalRingQ0LatAdicLiftHom_of, joinC0StalkToQ0Lat_algebraMap]
  apply Subtype.ext; apply Subtype.ext
  change TateCuspData.mapFormalQSeries MD.B.S_big.toUnr (joinNullChartToFormalQSeries C0_j (hlift j).choose) =
    (thetaHigherLevelSum par (JoinOUnrBig MD) ζ_unr j).1.1
  rw [(hlift j).choose_spec]
  dsimp only [thetaHigherLevelSum, TateCuspData.mapFormalQSeries, formalQSeriesOfLe,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  apply FormalQSeries.ext; funext ν; dsimp only
  split_ifs with hν
  · rw [coeff_finset_sum_qseries, coeff_finset_sum_qseries, map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    change (TateCuspData.mapFormalQSeries MD.B.S_big.toUnr _).coeff ⟨ν.1, hν, ν.2.2⟩ = _
    rw [rmAugNullRatioQSeries_map]
  · exact map_zero _

end ArrowC
end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
