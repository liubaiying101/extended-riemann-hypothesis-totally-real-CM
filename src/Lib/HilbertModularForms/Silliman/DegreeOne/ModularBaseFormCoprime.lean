module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModuleBase
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseForm
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeCol
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormCoprimeEight
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12QExp
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartIntegrality
import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity

/-!
# Unified Coprime-Level Base Forms (`BaseCuspWeightForm`, `g = 1`)

Combines the `p`-divisible and coprime-level cases into `mkBaseCuspWeightForm_all`, producing
`BaseCuspWeightForm B pe w` for odd `w ≥ 13` whenever `(p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m`
(via `mkBaseCuspWeightForm_of_raw` and `nonempty_baseCuspWeightForm_coprime_aux`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm TauCeti
  TauCeti.EisensteinSeries TauCeti.ModularForm UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped MatrixGroups Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section CoprimeUnified

private lemma cycRoots_mem_of_dvd {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {L q : ℕ} [NeZero L] {hmL : m ∣ L}
    (C : CuspLocalLiftBridge B hmL) (hq : q ∣ L) :
    ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ C.rNToComplex.range := fun ζ hζ ↦
  cycRoots_mem_rNToComplex_range C hq ζ hζ

private lemma nat_ge3_decomp (m : ℕ) (hm3 : 3 ≤ m) :
    4 ∣ m ∨ 3 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ m := by
  have hlt5 : ∀ x : ℕ, 2 ≤ x → x < 5 → x = 2 ∨ x = 3 ∨ x = 4 := fun _ _ _ ↦ by omega
  by_cases h4 : 4 ∣ m
  · exact Or.inl h4
  · by_cases h3 : 3 ∣ m
    · exact Or.inr (Or.inl h3)
    · right; right
      by_cases h2 : 2 ∣ m
      · obtain ⟨r, hr⟩ := h2
        have hr2 : ¬ 2 ∣ r := fun ⟨t, ht⟩ ↦ h4 ⟨t, by rw [hr, ht]; ring⟩
        have hr_ge : 3 ≤ r := by
          by_contra hlt; have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
          rcases this with rfl | rfl | rfl <;> [omega; omega; exact hr2 (dvd_refl 2)]
        let q := r.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqr : q ∣ r := Nat.minFac_dvd r
        have hq2 : q ≠ 2 := fun h2' ↦ h4 ⟨r / 2, by
          obtain ⟨t, ht⟩ := h2' ▸ hqr; rw [hr, ht]; simp; ring⟩
        have hq3 : q ≠ 3 := fun h3' ↦ h3 (dvd_trans (h3' ▸ hqr) ⟨2, by rw [hr]; ring⟩)
        refine ⟨q, hqp, Nat.le_of_not_lt fun h5 ↦ ?_, dvd_trans hqr ⟨2, by rw [hr]; ring⟩⟩
        rcases hlt5 q hqp.two_le h5 with h | h | h <;> [exact hq2 h; exact hq3 h; exact absurd (h ▸ hqp) (by decide)]
      · let q := m.minFac
        have hqp : q.Prime := Nat.minFac_prime (by omega)
        have hqm : q ∣ m := Nat.minFac_dvd m
        refine ⟨q, hqp, Nat.le_of_not_lt fun h5 ↦ ?_, hqm⟩
        rcases hlt5 q hqp.two_le h5 with h | h | h <;>
          [exact h2 (h ▸ hqm); exact h3 (h ▸ hqm); exact absurd (h ▸ hqp) (by decide)]

private lemma liftWeight_mul_even {N w0 w : ℕ} [NeZero N] (hw0_le : w0 ≤ 5)
    (hw_odd : Odd w) (hw0_odd : Odd w0) (hw13 : 13 ≤ w)
    (F0 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ))
    (_hF0_q : ∀ n : ℕ, (qExpansion 1 F0).coeff n ∈ Subfield.closure {z : ℂ | z ^ N = 1}) :
    let hdiff_ge : 4 ≤ w - w0 := by omega
    let hdiff_ev : Even (w - w0) := Nat.even_iff.mpr (by
      have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw0_odd; omega)
    let hw_eq : (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) = (w : ℤ) := by omega
    let U := evenLevelOneUnitForm (w - w0) (Or.inr hdiff_ge) hdiff_ev N
    let F := _root_.ModularForm.mcast hw_eq (F0.mul U)
    (∀ (R : Subring ℂ), (∀ n : ℕ, (qExpansion 1 F0).coeff n ∈ R) →
      ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ R) ∧
    (∀ (R : Subring ℂ), F0 ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) →
      F ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) ∧
    (∀ (A : SL(2, ℤ)),
      (qExpansion N (slashToGamma F A)).coeff 0 = (qExpansion N (slashToGamma F0 A)).coeff 0) := by
  intro hdiff_ge hdiff_ev hw_eq U F
  obtain ⟨hU0, hUq⟩ := evenLevelOneUnitForm_qExpansion_int (w - w0) (Or.inr hdiff_ge) hdiff_ev N
  refine ⟨fun R hR n ↦ ?_, fun R hR0 ↦ ?_, fun A ↦ ?_⟩
  · have hq : qExpansion 1 F = qExpansion 1 F0 * qExpansion 1 U := by
      change qExpansion 1 (F0.mul U : ℍ → ℂ) = _
      simpa using _root_.ModularForm.qExpansion_mul_coe one_pos
        (TauCeti.one_mem_strictPeriods_Gamma1_map N) F0 U
    rw [hq, PowerSeries.coeff_mul]
    exact R.sum_mem fun x _ ↦ R.mul_mem (hR x.1) (let ⟨z, hz⟩ := hUq x.2; hz ▸ intCast_mem R z)
  · have hU_int : U ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) ((w - w0 : ℕ) : ℤ) := by
      let U0 : _root_.ModularForm 𝒮ℒ ((w - w0 : ℕ) : ℤ) :=
        _root_.ModularForm.mcast (evenLevelOne_wt (w - w0) (Or.inr hdiff_ge) hdiff_ev)
          ((_root_.ModularForm.E₄.pow (evenLevelOneA (w - w0))).mul
            (_root_.ModularForm.E₆.pow (evenLevelOneB (w - w0))))
      exact eq_SL2Z_mem_integralAtCusps (R := R) U U0 rfl hUq
    exact (mcast_mem_integralAtCusps_iff hw_eq _).mpr (mul_mem_integralAtCusps hR0 hU_int)
  · have hU_sl : (U : ℍ → ℂ) ∣[((w - w0 : ℕ) : ℤ)] mapGL ℝ A = (U : ℍ → ℂ) :=
      evenLevelOneUnitForm_slash (w - w0) (Or.inr hdiff_ge) hdiff_ev N A
    have hmul_sl : ((F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) =
        ((F0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) * (U : ℍ → ℂ) := by
      have hm : ((F0.mul U : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(w0 : ℤ) + ((w - w0 : ℕ) : ℤ)]
          mapGL ℝ A = ((F0 : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A) *
            ((U : ℍ → ℂ) ∣[((w - w0 : ℕ) : ℤ)] mapGL ℝ A) := by
        simpa using _root_.ModularForm.mul_slash (w0 : ℤ) ((w - w0 : ℕ) : ℤ) (mapGL ℝ A)
          (F0 : ℍ → ℂ) (U : ℍ → ℂ)
      have hFu : (F : ℍ → ℂ) = (F0.mul U : ℍ → ℂ) := by
        ext τ; exact congrFun (_root_.ModularForm.coe_mcast hw_eq (F0.mul U)) τ
      rw [hFu, show (w : ℤ) = (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) from hw_eq.symm, hm, hU_sl]
    let UN : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) ((w - w0 : ℕ) : ℤ) :=
      _root_.ModularForm.restrict (Subgroup.map_mono (Gamma_le_Gamma1 N)) U
    have hF_eq : (slashToGamma F A : ℍ → ℂ) =
        ((slashToGamma F0 A).mul UN : ℍ → ℂ) := hmul_sl
    have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
      simpa only [map_one, inv_one, one_smul] using
        natCast_mem_strictPeriods_conjAct_of_Gamma_le
          (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
    have hq_mul : qExpansion N (slashToGamma F A) =
        qExpansion N (slashToGamma F0 A) * qExpansion N UN := by
      rw [hF_eq]
      simpa using _root_.ModularForm.qExpansion_mul_coe (Nat.cast_pos.mpr (NeZero.pos N)) hN_per
        (slashToGamma F0 A) UN
    have hUN0 : (qExpansion N UN).coeff 0 = 1 := by
      rw [qExpansion_coeff_zero_eq_of_coe_eq UN U (Nat.cast_pos.mpr (NeZero.pos N)) one_pos
        hN_per (TauCeti.one_mem_strictPeriods_Gamma1_map N) rfl, hU0]
    rw [hq_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, hUN0, mul_one]

lemma cycRoots_mem_of_dvd_pub {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m}
    {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {L q : ℕ} [NeZero L] {hmL : m ∣ L}
    (C : CuspLocalLiftBridge B hmL) (hq : q ∣ L) :
    ∀ ζ : ℂ, ζ ^ q = 1 → ζ ∈ C.rNToComplex.range :=
  cycRoots_mem_of_dvd C hq

lemma nat_ge3_decomp_pub (m : ℕ) (hm3 : 3 ≤ m) :
    4 ∣ m ∨ 3 ∣ m ∨ ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ m :=
  nat_ge3_decomp m hm3

lemma liftWeight_mul_even_pub {N w0 w : ℕ} [NeZero N] (hw0_le : w0 ≤ 5)
    (hw_odd : Odd w) (hw0_odd : Odd w0) (hw13 : 13 ≤ w)
    (F0 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ))
    (hF0_q : ∀ n : ℕ, (qExpansion 1 F0).coeff n ∈ Subfield.closure {z : ℂ | z ^ N = 1}) :
    let hdiff_ge : 4 ≤ w - w0 := by omega
    let hdiff_ev : Even (w - w0) := Nat.even_iff.mpr (by
      have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw0_odd; omega)
    let hw_eq : (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) = (w : ℤ) := by omega
    let U := evenLevelOneUnitForm (w - w0) (Or.inr hdiff_ge) hdiff_ev N
    let F := _root_.ModularForm.mcast hw_eq (F0.mul U)
    (∀ (R : Subring ℂ), (∀ n : ℕ, (qExpansion 1 F0).coeff n ∈ R) →
      ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ R) ∧
    (∀ (R : Subring ℂ), F0 ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ) →
      F ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) ∧
    (∀ (A : SL(2, ℤ)),
      (qExpansion N (slashToGamma F A)).coeff 0 = (qExpansion N (slashToGamma F0 A)).coeff 0) :=
  liftWeight_mul_even hw0_le hw_odd hw0_odd hw13 F0 hF0_q

def mkBaseCuspWeightForm_of_raw {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {w : ℕ}
    (F : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ))
    (hF0 : F ≠ 0)
    (hF_q : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hF_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
      ∀ (C : CuspLocalLiftBridge B hmL),
      F ∈ integralAtCusps C.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ))
    (hFa_q : ∀ (a : (ZMod (pe * m))ˣ) (n : ℕ),
      (qExpansion 1 (diamondOp (w : ℤ) a F)).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hFa_int : ∀ (a : (ZMod (pe * m))ˣ) (L : ℕ) [NeZero L] (hmL : m ∣ L),
      12 * p * (p - 1) ∣ L → ∀ (C : CuspLocalLiftBridge B hmL),
      diamondOp (w : ℤ) a F ∈
        integralAtCusps C.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)) :
    BaseCuspWeightForm B pe w := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  let L := 12 * p * (p - 1) * pe * m
  have _ : NeZero L := ⟨by
    have h1 := NeZero.ne pe; have h2 := NeZero.ne m; have h3 := hp_pos.ne'
    have h4 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    positivity⟩
  have hmL : m ∣ L := ⟨12 * p * (p - 1) * pe, by dsimp only [L]; ring⟩
  have hLp : 12 * p * (p - 1) ∣ L := ⟨pe * m, by dsimp only [L]; ring⟩
  let C_L := mkCuspLocalLiftBridge B hmL
  have hF_int_L := hF_int L hmL hLp C_L
  have haFin_ex := mfPow12DivDelta_mem_finiteChart B hmN hmL C_L rfl F hF_q hF_int_L
  have haInf_ex := mfPow12DivE4_mem_infinityChart B hmN hmL C_L rfl F hF_q hF_int_L
  exact
    { F := F, hF0 := hF0, hF_q := hF_q, hF_int := hF_int, hFa_q := hFa_q, hFa_int := hFa_int,
      aFin := haFin_ex.choose, haFin := haFin_ex.choose_spec,
      aInf := haInf_ex.choose, haInf := haInf_ex.choose_spec }

lemma nonempty_baseCuspWeightForm_coprime_aux {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) (hm3 : 3 ≤ m)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w) :
    Nonempty (BaseCuspWeightForm B pe w) := by
  let N := pe * m
  have hp : p.Prime := Fact.out
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  have build_of_fn (w0 : ℕ) (hw0_le : w0 ≤ 5) (hw0_odd : Odd w0)
      (f_all : ∀ A : SL(2, ℤ), (N : ℤ) ∣ A 1 0 →
        _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ))
      (hf_sl : ∀ A (hA : (N : ℤ) ∣ A 1 0),
        (f_all A hA : ℍ → ℂ) = ((f_all 1 (by simp) : ℍ → ℂ) ∣[(w0 : ℤ)] mapGL ℝ A))
      (hf_0 : (qExpansion 1 (f_all 1 (by simp))).coeff 0 ≠ 0)
      (hf_q : ∀ A (hA : (N : ℤ) ∣ A 1 0) (n : ℕ), ∃ z : ℤ, (qExpansion 1 (f_all A hA)).coeff n = z)
      (hf_int : ∀ A (hA : (N : ℤ) ∣ A 1 0) (L : ℕ) [NeZero L] (hmL : m ∣ L),
        12 * p * (p - 1) ∣ L → ∀ (C : CuspLocalLiftBridge B hmL),
        f_all A hA ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w0 : ℤ)) :
      Nonempty (BaseCuspWeightForm B pe w) := by
    let F0 := f_all 1 (by simp)
    have hdiff_ge : 4 ≤ w - w0 := by omega
    have hdiff_ev : Even (w - w0) := Nat.even_iff.mpr (by
      have h1 := Nat.odd_iff.mp hw_odd; have h2 := Nat.odd_iff.mp hw0_odd; omega)
    have hw_eq : (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) = (w : ℤ) := by omega
    let U := evenLevelOneUnitForm (w - w0) (Or.inr hdiff_ge) hdiff_ev N
    let lift_A := fun A (hA : (N : ℤ) ∣ A 1 0) ↦ _root_.ModularForm.mcast hw_eq ((f_all A hA).mul U)
    have hF0_q : ∀ n : ℕ, (qExpansion 1 F0).coeff n ∈ Subfield.closure {z : ℂ | z ^ N = 1} :=
      fun n ↦ let ⟨z, hz⟩ := hf_q 1 (by simp) n; hz ▸ intCast_mem _ z
    obtain ⟨_, _, hl_c⟩ := liftWeight_mul_even hw0_le hw_odd hw0_odd hw13 F0 hF0_q
    have hF_ne0 : lift_A 1 (by simp) ≠ 0 := fun h0 ↦ hf_0 <| by
      have hN_per : (N : ℝ) ∈ (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
        simpa only [map_one, inv_one, one_smul] using
          natCast_mem_strictPeriods_conjAct_of_Gamma_le
            (le_refl (_root_.CongruenceSubgroup.Gamma N : Subgroup (GL (Fin 2) ℝ))) 1
      have h1 := hl_c 1
      have hcoe0 : (slashToGamma (lift_A 1 (by simp)) 1 : ℍ → ℂ) = 0 := by
        rw [coe_slashToGamma, map_one, SlashAction.slash_one]; ext τ; simp [h0]
      have hlhs : (qExpansion N (slashToGamma (lift_A 1 (by simp)) 1)).coeff 0 = 0 := by
        rw [show (slashToGamma (lift_A 1 (by simp)) 1 : ℍ → ℂ) =
            ((0 : _root_.ModularForm (_root_.CongruenceSubgroup.Gamma N) (w : ℤ)) : ℍ → ℂ) from hcoe0,
          FunLike.coe_zero, UpperHalfPlane.qExpansion_zero, map_zero]
      have hrhs : (qExpansion N (slashToGamma F0 1)).coeff 0 = (qExpansion 1 F0).coeff 0 :=
        qExpansion_coeff_zero_eq_of_coe_eq (slashToGamma F0 1) F0 (Nat.cast_pos.mpr (NeZero.pos N))
          one_pos hN_per (TauCeti.one_mem_strictPeriods_Gamma1_map N)
          (by rw [coe_slashToGamma, map_one, SlashAction.slash_one])
      rw [← hrhs, ← h1, hlhs]
    have h_q_int : ∀ A (hA : (N : ℤ) ∣ A 1 0) (n : ℕ),
        (qExpansion 1 (lift_A A hA)).coeff n ∈ Km := fun A hA n ↦ by
      have hFA_q : ∀ k : ℕ, (qExpansion 1 (f_all A hA)).coeff k ∈ Subfield.closure {z : ℂ | z ^ N = 1} :=
        fun k ↦ let ⟨z, hz⟩ := hf_q A hA k; hz ▸ intCast_mem _ z
      obtain ⟨hl_q, _, _⟩ := liftWeight_mul_even hw0_le hw_odd hw0_odd hw13 (f_all A hA) hFA_q
      exact hl_q Km.toSubring (fun k ↦ let ⟨z, hz⟩ := hf_q A hA k; hz ▸ intCast_mem _ z) n
    have h_int_fn : ∀ A (hA : (N : ℤ) ∣ A 1 0) (L : ℕ) [NeZero L] (hmL : m ∣ L),
        12 * p * (p - 1) ∣ L → ∀ (C : CuspLocalLiftBridge B hmL),
        lift_A A hA ∈ integralAtCusps C.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ) :=
      fun A hA L _ hmL hLp C ↦ by
        have hFA_q : ∀ k : ℕ, (qExpansion 1 (f_all A hA)).coeff k ∈ Subfield.closure {z : ℂ | z ^ N = 1} :=
          fun k ↦ let ⟨z, hz⟩ := hf_q A hA k; hz ▸ intCast_mem _ z
        obtain ⟨_, hl_i, _⟩ := liftWeight_mul_even hw0_le hw_odd hw0_odd hw13 (f_all A hA) hFA_q
        exact hl_i C.rNToComplex.range (hf_int A hA L hmL hLp C)
    have h_dia (a : (ZMod N)ˣ) :
        ∃ (A : SL(2, ℤ)) (hA : (N : ℤ) ∣ A 1 0), diamondOp (w : ℤ) a (lift_A 1 (by simp)) = lift_A A hA := by
      obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
      obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
      have hNγ : (N : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (Gamma0_mem.mp hγ0)
      refine ⟨γ, hNγ, _root_.ModularForm.ext fun τ ↦ ?_⟩
      have hd := congrFun (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu (lift_A 1 (by simp))) τ
      rw [hd]
      have hU_sl := evenLevelOneUnitForm_slash (w - w0) (Or.inr hdiff_ge) hdiff_ev N γ
      have hmul := _root_.ModularForm.mul_slash_SL2 (w0 : ℤ) ((w - w0 : ℕ) : ℤ) γ
        (F0 : ℍ → ℂ) (U : ℍ → ℂ)
      have hF_cast : (lift_A 1 (by simp) : ℍ → ℂ) = (F0.mul U : ℍ → ℂ) := by
        ext τ'; rw [← _root_.ModularForm.coe_mcast hw_eq (F0.mul U)]
      have hFA_cast : (lift_A γ hNγ : ℍ → ℂ) = ((f_all γ hNγ).mul U : ℍ → ℂ) := by
        ext τ'; rw [← _root_.ModularForm.coe_mcast hw_eq ((f_all γ hNγ).mul U)]
      rw [hFA_cast, hF_cast]
      have hF_sl : (((F0.mul U : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ) =
          ((f_all γ hNγ).mul U : ℍ → ℂ) := by
        have h1 : (((F0.mul U : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ) =
            ((F0.mul U : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(w : ℤ)] γ := by
          rw [_root_.ModularForm.SL_slash]; rfl
        have hF0_sl : ((F0 : ℍ → ℂ) ∣[(w0 : ℤ)] γ) = (f_all γ hNγ : ℍ → ℂ) := by
          rw [_root_.ModularForm.SL_slash]; dsimp only [F0]; exact (hf_sl γ hNγ).symm
        have hU_sl' : ((U : ℍ → ℂ) ∣[((w - w0 : ℕ) : ℤ)] γ) = (U : ℍ → ℂ) := by
          rw [_root_.ModularForm.SL_slash]; exact hU_sl
        rw [h1, show (w : ℤ) = (w0 : ℤ) + ((w - w0 : ℕ) : ℤ) from hw_eq.symm,
          _root_.ModularForm.coe_mul, hmul, hF0_sl, hU_sl']; rfl
      exact congrFun hF_sl τ
    exact ⟨mkBaseCuspWeightForm_of_raw B (lift_A 1 (by simp)) hF_ne0 (h_q_int 1 (by simp))
      (h_int_fn 1 (by simp))
      (fun a n ↦ by obtain ⟨A, hA, heq⟩ := h_dia a; rw [heq]; exact h_q_int A hA n)
      (fun a L _ hmL hLp C ↦ by obtain ⟨A, hA, heq⟩ := h_dia a; rw [heq]; exact h_int_fn A hA L hmL hLp C)⟩
  rcases nat_ge3_decomp m hm3 with h4m | h3m | ⟨q, hq_prime, hq5, hqm⟩
  · have h4N : 4 ∣ N := dvd_trans h4m (dvd_mul_left m pe)
    have h4N' : 4 * 1 ∣ N := by simpa using h4N
    obtain ⟨F0, _, hF0, _, hA_ex⟩ := baseForm_p2 (pe := 4) (m := 1) (dvd_refl 4)
    let incl := Gamma1_map_le_Gamma1_map_of_dvd h4N'
    have hA4 (A : SL(2, ℤ)) (hA : (N : ℤ) ∣ A 1 0) : (4 : ℤ) ∣ A 1 0 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr h4N) hA
    refine build_of_fn 3 (by decide) (by decide)
      (fun A hA ↦ _root_.ModularForm.restrict incl (hA_ex A (hA4 A hA)).choose)
      (fun A hA ↦ ?_) ?_
      (fun A hA n ↦ (hA_ex A (hA4 A hA)).choose_spec.2.1 n)
      (fun A hA L _ hmL hLp C ↦ (restrict_mem_integralAtCusps_iff incl).mpr
        ((hA_ex A (hA4 A hA)).choose_spec.2.2.2 _
          (cycRoots_mem_of_dvd C (dvd_trans (dvd_trans h4m hmL) (dvd_refl L)))))
    · have h1 : ((hA_ex 1 (by simp)).choose : ℍ → ℂ) = F0 :=
        (hA_ex 1 (by simp)).choose_spec.1.trans (by rw [map_one, SlashAction.slash_one])
      change ((hA_ex A (hA4 A hA)).choose : ℍ → ℂ) =
        (((hA_ex 1 (by simp)).choose : ℍ → ℂ) ∣[(3 : ℤ)] mapGL ℝ A)
      rw [h1]; exact (hA_ex A (hA4 A hA)).choose_spec.1
    · have h1 : ((hA_ex 1 (by simp)).choose : ℍ → ℂ) = F0 :=
        (hA_ex 1 (by simp)).choose_spec.1.trans (by rw [map_one, SlashAction.slash_one])
      change (qExpansion 1 ((hA_ex 1 (by simp)).choose : ℍ → ℂ)).coeff 0 ≠ 0
      rw [h1, hF0]; exact one_ne_zero
  · have h3N : 3 ∣ N := dvd_trans h3m (dvd_mul_left m pe)
    have h3N' : 3 * 1 ∣ N := by simpa using h3N
    obtain ⟨F0, _, hF0, _, hA_ex⟩ := baseForm_p3 (pe := 3) (m := 1) (dvd_refl 3)
    let incl := Gamma1_map_le_Gamma1_map_of_dvd h3N'
    have hA3 (A : SL(2, ℤ)) (hA : (N : ℤ) ∣ A 1 0) : (3 : ℤ) ∣ A 1 0 :=
      dvd_trans (Int.natCast_dvd_natCast.mpr h3N) hA
    refine build_of_fn 5 (by decide) (by decide)
      (fun A hA ↦ _root_.ModularForm.restrict incl (hA_ex A (hA3 A hA)).choose)
      (fun A hA ↦ ?_) ?_
      (fun A hA n ↦ (hA_ex A (hA3 A hA)).choose_spec.2.1 n)
      (fun A hA L _ hmL hLp C ↦ (restrict_mem_integralAtCusps_iff incl).mpr
        ((hA_ex A (hA3 A hA)).choose_spec.2.2.2 _
          (cycRoots_mem_of_dvd C (dvd_trans (dvd_trans h3m hmL) (dvd_refl L)))))
    · have h1 : ((hA_ex 1 (by simp)).choose : ℍ → ℂ) = F0 :=
        (hA_ex 1 (by simp)).choose_spec.1.trans (by rw [map_one, SlashAction.slash_one])
      change ((hA_ex A (hA3 A hA)).choose : ℍ → ℂ) =
        (((hA_ex 1 (by simp)).choose : ℍ → ℂ) ∣[(5 : ℤ)] mapGL ℝ A)
      rw [h1]; exact (hA_ex A (hA3 A hA)).choose_spec.1
    · have h1 : ((hA_ex 1 (by simp)).choose : ℍ → ℂ) = F0 :=
        (hA_ex 1 (by simp)).choose_spec.1.trans (by rw [map_one, SlashAction.slash_one])
      change (qExpansion 1 ((hA_ex 1 (by simp)).choose : ℍ → ℂ)).coeff 0 ≠ 0
      rw [h1, hF0]; exact one_ne_zero
  · have : NeZero q := ⟨by omega⟩
    have hqp : q ≠ p := fun heq ↦ hq_prime.ne_one <| by
      have hd : q ∣ Nat.gcd m p := Nat.dvd_gcd hqm (heq ▸ dvd_refl p)
      rw [hcop.gcd_eq_one] at hd; exact Nat.dvd_one.mp hd
    obtain ⟨w0, hw0, hw3_p, a, ha1, haq, hndvd⟩ := exists_coprime_bernoulli_weight hp hq_prime hq5 hqp
    have hq_odd : Odd q := Nat.odd_iff.mpr ((hq_prime.eq_two_or_odd).resolve_left (by omega))
    have hqN : q ∣ N := dvd_trans hqm (dvd_mul_left m pe)
    have hw5 : w0 = 5 → ¬ 3 ∣ q := fun _ h3q ↦ by
      have := (Nat.Prime.dvd_iff_eq hq_prime (by decide)).mp h3q; omega
    have hw0_le : w0 ≤ 5 := by rcases hw0 with rfl | rfl <;> omega
    have hw0_odd : Odd w0 := by rcases hw0 with rfl | rfl <;> decide
    have ha_ne0 : (a : ZMod q) ≠ 0 := fun h0 ↦ by
      have hd := (ZMod.natCast_eq_zero_iff a q).mp h0
      have hle := Nat.le_of_dvd ha1 hd; omega
    have hz0_ne0 : (bernoulliIntConst w0 q (a : ZMod q).val : ℂ) ≠ 0 := by
      have : bernoulliIntConst w0 q (a : ZMod q).val ≠ 0 := fun h0 ↦
        hndvd (by rw [ZMod.val_natCast_of_lt (by omega)] at h0; exact h0 ▸ dvd_zero _)
      exact_mod_cast this
    refine build_of_fn w0 hw0_le hw0_odd
      (fun A _ ↦ coprimeRowForm q N hqN w0 hw0 ((a : ZMod q) * (A 0 0 : ZMod q)))
      (fun A hA ↦ ?_) ?_
      (fun A _ n ↦ (coprimeRowForm_qExpansion_int q N hqN hq_odd hw0 hw5 _).1 n)
      (fun A _ L _ hmL _ C ↦ coprimeRowForm_integralAtCusps q N hqN hq_prime hq_odd hw0 hw5 _
        (cycRoots_mem_of_dvd C (dvd_trans hqm hmL)))
    · have hqA : (q : ℤ) ∣ A 1 0 := dvd_trans (Int.natCast_dvd_natCast.mpr hqN) hA
      have hq0 : (A 1 0 : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hqA
      have hdet : (A 0 0 : ZMod q) * (A 1 1 : ZMod q) = 1 := by
        have h := congrArg (Int.castRingHom (ZMod q)) A.det_coe
        rw [Matrix.det_fin_two] at h; simpa [hq0] using h
      have hmul : (a : ZMod q) * (A 0 0 : ZMod q) * (A 1 1 : ZMod q) = (a : ZMod q) := by
        rw [mul_assoc, hdet, mul_one]
      have h1 : ((1 : SL(2, ℤ)) 0 0 : ZMod q) = 1 := by simp
      rw [h1, mul_one, ← coprimeRowForm_slash_gamma0 q N hqN hw0 ((a : ZMod q) * (A 0 0 : ZMod q)) A hqA,
        hmul]
    · have h1 : ((1 : SL(2, ℤ)) 0 0 : ZMod q) = 1 := by simp
      rw [h1, mul_one, (coprimeRowForm_qExpansion_int q N hqN hq_odd hw0 hw5 _).2,
        ite_eq_right_iff.mpr fun h ↦ absurd h ha_ne0]
      exact hz0_ne0

def mkBaseCuspWeightForm_all {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E)
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w) :
    BaseCuspWeightForm B pe w := by
  by_cases hp_div : p ∣ pe ∧ (p = 2 → 4 ∣ pe)
  · exact mkBaseCuspWeightForm B hp_div.1 hp_div.2 hw_odd hw13
  · exact Classical.choice
      (nonempty_baseCuspWeightForm_coprime_aux B (hcase.resolve_left hp_div) hw_odd hw13)

end CoprimeUnified

end Lib.HilbertModularForms.Silliman.DegreeOne
