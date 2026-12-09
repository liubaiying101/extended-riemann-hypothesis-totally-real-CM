module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesRatio
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartIntegrality
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSepRing
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormUnified
public import Lib.HilbertModularForms.Silliman.DegreeOne.NormCurveFin
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.HilbertModularForms.Silliman.DegreeOne.ModPCuspSep
import Mathlib.Tactic.Positivity

/-!
# Base Cusp Weight Forms and Cocycle-Twisted `(ZMod N)ˣ`-Action (`g = 1`)

Constructs:
1. `BaseCuspWeightForm` and `mkBaseCuspWeightForm` for odd weights `w ≥ 13`.
2. `baseCocycle W a := mfRatio (dvd_mul_left m pe) w (diamondOp w a W.F) W.F` and its cocycle laws.
3. `σ_act W a x := gActionLOneK hmN a x * baseCocycle W a`, preserving `root12Submodule` on all
   three charts (`finiteChart`, `infinityChart`, `overlapChart`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Matrix.SpecialLinearGroup
  NumberField Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section BaseWeightFormAndAction

/-- Base weight-`w` form on `Γ₁(pe * m)` with `12`-th powers lying in both charts over `C_L`. -/
structure BaseCuspWeightForm {p m : ℕ} [Fact p.Prime] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) (pe w : ℕ) [NeZero pe] where
  F : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)
  hF0 : F ≠ 0
  hF_q : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}
  hF_int : ∀ (L : ℕ) [NeZero L] (hmL : m ∣ L), 12 * p * (p - 1) ∣ L →
    ∀ (C : CuspLocalLiftBridge B hmL),
    F ∈ integralAtCusps C.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)
  hFa_q : ∀ (a : (ZMod (pe * m))ˣ) (n : ℕ),
    (qExpansion 1 (diamondOp (w : ℤ) a F)).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}
  hFa_int : ∀ (a : (ZMod (pe * m))ˣ) (L : ℕ) [NeZero L] (hmL : m ∣ L),
    12 * p * (p - 1) ∣ L → ∀ (C : CuspLocalLiftBridge B hmL),
    diamondOp (w : ℤ) a F ∈
      integralAtCusps C.rNToComplex.range ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ)
  aFin : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    projectiveLineNormalization.finiteChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe))
  haFin : aFin.1 = mfPow12DivDelta (N := pe * m) (dvd_mul_left m pe) w F hF_q
  aInf : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    projectiveLineNormalization.infinityChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe))
  haInf : aInf.1 = mfPow12DivE4 (N := pe * m) (dvd_mul_left m pe) w F hF_q

def mkBaseCuspWeightForm {p m : ℕ} [Fact p.Prime] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    (B : RLocCyclotomicBridge p hm hcop E) {pe : ℕ} [NeZero pe]
    (hpe_p : p ∣ pe) (hp2 : p = 2 → 4 ∣ pe)
    {w : ℕ} (hw_odd : Odd w) (hw13 : 13 ≤ w) : BaseCuspWeightForm B pe w := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  let hF_ex := exists_nonzero_ratOddForm (m := m) hpe_p hp2 hw_odd hw13
  let F := hF_ex.choose
  have hF_spec := hF_ex.choose_spec
  have hF0 : F ≠ 0 := hF_spec.1
  have hF_qz := hF_spec.2.1
  have hF_intz := hF_spec.2.2.1
  have hFA := hF_spec.2.2.2
  have hF_q : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} :=
    fun n ↦ let ⟨z, hz⟩ := hF_qz n; hz ▸ (Subfield.closure {z : ℂ | z ^ m = 1}).intCast_mem z
  have hFa_spec (a : (ZMod N)ˣ) :
      (∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a F)).coeff n ∈
        Subfield.closure {z : ℂ | z ^ m = 1}) ∧
      (∀ R : Subring ℂ, (∀ ζ : ℂ, ζ ^ (12 * p * (p - 1)) = 1 → ζ ∈ R) →
        diamondOp (w : ℤ) a F ∈ integralAtCusps R ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) := by
    obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
    obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
    have hpeγ : (pe : ℤ) ∣ γ 1 0 := dvd_trans
      (Int.natCast_dvd_natCast.mpr (dvd_mul_right pe m))
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (γ 1 0) N).mp (Gamma0_mem.mp hγ0))
    obtain ⟨Fγ, hslγ, hFqγ, hFintγ⟩ := hFA γ hpeγ
    have heq : diamondOp (w : ℤ) a F = Fγ := _root_.ModularForm.ext fun τ ↦
      congrFun (coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu F) τ |>.trans (congrFun hslγ.symm τ)
    rw [heq]
    exact ⟨fun n ↦ let ⟨z, hz⟩ := hFqγ n; hz ▸ (Subfield.closure {z : ℂ | z ^ m = 1}).intCast_mem z,
      hFintγ⟩
  have hp_pos : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  let L := 12 * pe * m * (p - 1)
  have _ : NeZero L := ⟨by
    have h1 := NeZero.ne pe; have h2 := NeZero.ne m; have h3 := hp_pos.ne'
    positivity⟩
  have hmL : m ∣ L := ⟨12 * pe * (p - 1), by dsimp only [L]; ring⟩
  have hLp : 12 * p * (p - 1) ∣ L := by
    obtain ⟨q, hq⟩ := hpe_p
    exact ⟨q * m, by dsimp only [L]; rw [hq]; ring⟩
  let C_L := mkCuspLocalLiftBridge B hmL
  have hF_int_L : F ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 N).map (mapGL ℝ)) (w : ℤ) :=
    hF_intz _ (cycRoots_mem_rNToComplex_range C_L hLp)
  have haFin_ex := mfPow12DivDelta_mem_finiteChart B hmN hmL C_L rfl F hF_q hF_int_L
  have haInf_ex := mfPow12DivE4_mem_infinityChart B hmN hmL C_L rfl F hF_q hF_int_L
  exact
    { F := F
      hF0 := hF0
      hF_q := hF_q
      hF_int := fun L' _ hmL' hL'p C' ↦ hF_intz _ (cycRoots_mem_rNToComplex_range C' hL'p)
      hFa_q := fun a ↦ (hFa_spec a).1
      hFa_int := fun a L' _ hmL' hL'p C' ↦
        (hFa_spec a).2 _ (cycRoots_mem_rNToComplex_range C' hL'p)
      aFin := haFin_ex.choose
      haFin := haFin_ex.choose_spec
      aInf := haInf_ex.choose
      haInf := haInf_ex.choose_spec }

/-- The weight-`w` cocycle `c_a := (⟨a⟩ F) / F ∈ LOneK`. -/
def baseCocycle {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) : LOneK (pe * m) m (dvd_mul_left m pe) :=
  mfRatio (N := pe * m) (dvd_mul_left m pe) w (diamondOp (w : ℤ) a W.F) W.F (W.hFa_q a) W.hF_q

theorem baseCocycle_one {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w) :
    baseCocycle W 1 = 1 := by
  have h1 : diamondOp (w : ℤ) 1 W.F = W.F := by rw [diamondOp_one, LinearMap.id_apply]
  simpa [baseCocycle, h1] using mfRatio_self (N := pe * m) (dvd_mul_left m pe) w W.F W.hF_q W.hF0

theorem baseCocycle_mul {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a b : (ZMod (pe * m))ˣ) :
    gActionLOneK (dvd_mul_left m pe) a (baseCocycle W b) * baseCocycle W a =
      baseCocycle W (a * b) := by
  have hL : gActionLOneK (dvd_mul_left m pe) a (baseCocycle W b) =
      mfRatio (N := pe * m) (dvd_mul_left m pe) w
        (diamondOp (w : ℤ) (a * b) W.F) (diamondOp (w : ℤ) a W.F)
        (W.hFa_q (a * b)) (W.hFa_q a) := by
    have hmul : diamondOp (w : ℤ) a (diamondOp (w : ℤ) b W.F) = diamondOp (w : ℤ) (a * b) W.F := by
      rw [diamondOp_mul, LinearMap.comp_apply]
    have hfa_ab : ∀ n : ℕ, (qExpansion 1 (diamondOp (w : ℤ) a (diamondOp (w : ℤ) b W.F))).coeff n ∈
        Subfield.closure {z : ℂ | z ^ m = 1} := by rw [hmul]; exact W.hFa_q (a * b)
    rw [baseCocycle, gActionLOneK_mfRatio_diamondOp (dvd_mul_left m pe) w
      (diamondOp (w : ℤ) b W.F) W.F (W.hFa_q b) W.hF_q a hfa_ab (W.hFa_q a)]
    simp [hmul]
  rw [hL, baseCocycle]
  exact mfRatio_mul_mfRatio (N := pe * m) (dvd_mul_left m pe) w _ _ _
    (W.hFa_q (a * b)) (W.hFa_q a) W.hF_q (diamondOp_ne_zero a W.hF0) W.hF0

/-- Twisted left `(ZMod (pe * m))ˣ`-action `σ_act a x := gActionLOneK a x * baseCocycle W a`. -/
def σ_act {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) (x : LOneK (pe * m) m (dvd_mul_left m pe)) :
    LOneK (pe * m) m (dvd_mul_left m pe) :=
  gActionLOneK (dvd_mul_left m pe) a x * baseCocycle W a

theorem σ_act_one {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (x : LOneK (pe * m) m (dvd_mul_left m pe)) : σ_act W 1 x = x := by
  rw [σ_act, baseCocycle_one, mul_one]
  exact (gActionLOneK (dvd_mul_left m pe) 1).injective (by
    have h := gActionLOneK_mul (dvd_mul_left m pe) 1 1 x
    rw [mul_one] at h
    exact h.symm)

theorem σ_act_mul {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a b : (ZMod (pe * m))ˣ) (x : LOneK (pe * m) m (dvd_mul_left m pe)) :
    σ_act W (a * b) x = σ_act W a (σ_act W b x) := by
  rw [σ_act, σ_act, σ_act, map_mul, mul_assoc, baseCocycle_mul, mul_comm a b,
    gActionLOneK_mul (dvd_mul_left m pe) b a x]

theorem σ_act_mem_fin {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) {x : LOneK (pe * m) m (dvd_mul_left m pe)}
    (hx : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      have _ : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
      have _ : IsIntegrallyClosed (projectiveLineNormalization.finiteChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
        (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
      x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe)) W.aFin) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    have _ : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
    have _ : IsIntegrallyClosed (projectiveLineNormalization.finiteChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
      (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
    σ_act W a x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe)) W.aFin := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  have _ : IsFractionRing (projectiveLineNormalization.finiteChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
  have _ : IsIntegrallyClosed (projectiveLineNormalization.finiteChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
    (finiteChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
  obtain ⟨r, hr⟩ := hx
  refine ⟨gActionFinChart B (dvd_mul_left m pe) a r, ?_⟩
  have h12 : baseCocycle W a ^ 12 * algebraMap
        (projectiveLineNormalization.finiteChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe)) W.aFin =
      gActionLOneK (dvd_mul_left m pe) a (algebraMap
        (projectiveLineNormalization.finiteChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe)) W.aFin) := by
    change baseCocycle W a ^ 12 * W.aFin.1 = gActionLOneK (dvd_mul_left m pe) a W.aFin.1
    rw [W.haFin, baseCocycle,
      mfRatio_pow_twelve_mul_delta (N := pe * m) (dvd_mul_left m pe) w _ W.F _ W.hF_q W.hF0,
      gActionLOneK_mfPow12DivDelta_diamondOp]
  rw [σ_act, mul_pow, mul_assoc, h12, ← map_pow, ← map_mul,
    congrArg (gActionLOneK (dvd_mul_left m pe) a) hr]
  rfl

theorem σ_act_mem_inf {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) {x : LOneK (pe * m) m (dvd_mul_left m pe)}
    (hx : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      have _ : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
      have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
        (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
      x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe)) W.aInf) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    have _ : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
    have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
      (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
    σ_act W a x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe)) W.aInf := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  have _ : IsFractionRing (projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.1
  have _ : IsIntegrallyClosed (projectiveLineNormalization.infinityChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
    (infinityChart_finite_frac_ic_aux B (dvd_mul_left m pe) rfl).2.2
  obtain ⟨r, hr⟩ := hx
  refine ⟨gActionInfChart B (dvd_mul_left m pe) a r, ?_⟩
  have h12 : baseCocycle W a ^ 12 * algebraMap
        (projectiveLineNormalization.infinityChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe)) W.aInf =
      gActionLOneK (dvd_mul_left m pe) a (algebraMap
        (projectiveLineNormalization.infinityChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe)) W.aInf) := by
    change baseCocycle W a ^ 12 * W.aInf.1 = gActionLOneK (dvd_mul_left m pe) a W.aInf.1
    rw [W.haInf, baseCocycle,
      mfRatio_pow_twelve_mul_E4 (N := pe * m) (dvd_mul_left m pe) w _ W.F _ W.hF_q W.hF0,
      gActionLOneK_mfPow12DivE4_diamondOp]
  rw [σ_act, mul_pow, mul_assoc, h12, ← map_pow, ← map_mul,
    congrArg (gActionLOneK (dvd_mul_left m pe) a) hr]
  rfl

theorem σ_act_mem_ov {p pe m : ℕ} [Fact p.Prime] [NeZero pe] [NeZero m]
    {hm : 0 < m} {hcop : Nat.Coprime m p} {E : UnramifiedCyclotomicExt p ℤ_[p] m}
    {B : RLocCyclotomicBridge p hm hcop E} {w : ℕ} (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) {x : LOneK (pe * m) m (dvd_mul_left m pe)}
    (hx : let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
      have _ : IsFractionRing (projectiveLineNormalization.overlapChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
        isFractionRing_overlapChart B (dvd_mul_left m pe) rfl
      have _ : IsIntegrallyClosed (projectiveLineNormalization.overlapChart B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
        isIntegrallyClosed_overlapChart (R := B.RLoc) (jUnit (N := pe * m) (dvd_mul_left m pe))
      x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe))
        (projectiveLineNormalization.finiteChartRestriction B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin)) :
    let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
    have _ : IsFractionRing (projectiveLineNormalization.overlapChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
      isFractionRing_overlapChart B (dvd_mul_left m pe) rfl
    have _ : IsIntegrallyClosed (projectiveLineNormalization.overlapChart B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
      isIntegrallyClosed_overlapChart (R := B.RLoc) (jUnit (N := pe * m) (dvd_mul_left m pe))
    σ_act W a x ∈ root12Submodule _ (LOneK (pe * m) m (dvd_mul_left m pe))
      (projectiveLineNormalization.finiteChartRestriction B.RLoc
        (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin) := by
  let _ : Algebra B.RLoc (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    (rLocToLOneK B (dvd_mul_left m pe)).toAlgebra
  have _ : IsFractionRing (projectiveLineNormalization.overlapChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) (LOneK (pe * m) m (dvd_mul_left m pe)) :=
    isFractionRing_overlapChart B (dvd_mul_left m pe) rfl
  have _ : IsIntegrallyClosed (projectiveLineNormalization.overlapChart B.RLoc
      (jUnit (N := pe * m) (dvd_mul_left m pe))) :=
    isIntegrallyClosed_overlapChart (R := B.RLoc) (jUnit (N := pe * m) (dvd_mul_left m pe))
  obtain ⟨r, hr⟩ := hx
  refine ⟨gActionOvChart B (dvd_mul_left m pe) a r, ?_⟩
  have h12 : baseCocycle W a ^ 12 * algebraMap
        (projectiveLineNormalization.overlapChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe))
        (projectiveLineNormalization.finiteChartRestriction B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin) =
      gActionLOneK (dvd_mul_left m pe) a (algebraMap
        (projectiveLineNormalization.overlapChart B.RLoc (jUnit (N := pe * m) (dvd_mul_left m pe)))
        (LOneK (pe * m) m (dvd_mul_left m pe))
        (projectiveLineNormalization.finiteChartRestriction B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin)) := by
    change baseCocycle W a ^ 12 *
        ((projectiveLineNormalization.finiteChartRestriction B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin :
            projectiveLineNormalization.overlapChart B.RLoc
              (jUnit (N := pe * m) (dvd_mul_left m pe))) : LOneK (pe * m) m (dvd_mul_left m pe)) =
      gActionLOneK (dvd_mul_left m pe) a
        ((projectiveLineNormalization.finiteChartRestriction B.RLoc
          (jUnit (N := pe * m) (dvd_mul_left m pe)) W.aFin :
            projectiveLineNormalization.overlapChart B.RLoc
              (jUnit (N := pe * m) (dvd_mul_left m pe))) : LOneK (pe * m) m (dvd_mul_left m pe))
    rw [projectiveLineNormalization.coe_finiteChartRestriction, W.haFin, baseCocycle,
      mfRatio_pow_twelve_mul_delta (N := pe * m) (dvd_mul_left m pe) w _ W.F _ W.hF_q W.hF0,
      gActionLOneK_mfPow12DivDelta_diamondOp]
  rw [σ_act, mul_pow, mul_assoc, h12, ← map_pow, ← map_mul,
    congrArg (gActionLOneK (dvd_mul_left m pe) a) hr]
  rfl

end BaseWeightFormAndAction

end Lib.HilbertModularForms.Silliman.DegreeOne
