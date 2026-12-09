module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesAction
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12ModularFormBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKPolyDescent
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Additive, `B.RLoc`-Linear, and Diamond-Equivariant `root12ToModularForm` (`g = 1`)

Constructs `root12ToModularForm`, `root12ToModularForm_mul_den_eq`,
`root12ToModularForm_smul`, and `root12ToModularForm_diamond`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex CongruenceSubgroup Filter Matrix.SpecialLinearGroup MulOpposite
  NumberField OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Manifold Matrix MatrixGroups ModularForm Real Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section Root12ToModularForm

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma modularForm_eq_of_mul_finiteChartFun {N : ℕ} [NeZero N] {m : ℕ} [NeZero m]
    (hmN : m ∣ N) {p : ℕ} [Fact p.Prime] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E) {w : ℕ}
    (G₁ G₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (d : let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
    (hd : d ≠ 0) (heq : ∀ τ : ℍ, G₁ τ * finiteChartFun B hmN d τ = G₂ τ * finiteChartFun B hmN d τ) :
    G₁ = G₂ := by
  have hcoe : (G₁ : ℍ → ℂ) = G₂ :=
    complex_fun_ext_of_nhdsNE G₁.holo' G₂.holo' fun τ' ↦ by
      filter_upwards [finiteChartFun_eventually_ne_zero B hmN hd τ',
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ'.im_pos)] with u hunz huU
      exact mul_right_cancel₀ hunz (by
        have h := heq ⟨u, huU⟩
        simpa only [Function.comp_apply, ofComplex_apply_of_im_pos huU] using h)
  exact DFunLike.coe_injective hcoe

/-- Classical `Γ₁(pe * m)` modular form attached to a global section of `ℱ₀` / `ℰ₀`. -/
def root12ToModularForm (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ} [NeZero pe]
    (W : BaseCuspWeightForm B pe w) :
    root12GlobalSubgroup B W →+ _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ) where
  toFun x := (exists_modularForm_of_root12 B W x).choose
  map_zero' := by
    let hmN := dvd_mul_left m pe
    refine modularForm_eq_of_mul_finiteChartFun hmN B _ 0 (1 : _) one_ne_zero fun τ ↦ ?_
    have h0 := (exists_modularForm_of_root12 B W 0).choose_spec 0 1 one_ne_zero (by simp) τ
    have hz : finiteChartFun B hmN (0 : _) τ = 0 := by simpa using finiteChartFun_algebraMap B hmN 0 τ
    change _ = (0 : ℂ) * _
    rw [h0, hz, zero_mul, zero_mul]
  map_add' x y := by
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := isFractionRing_finiteChart_aux B hmN rfl
    obtain ⟨nx, dx, hdx, hx⟩ := IsFractionRing.div_surjective
      (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) x.1
    obtain ⟨ny, dy, hdy, hy⟩ := IsFractionRing.div_surjective
      (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) y.1
    have hdx0 : dx ≠ 0 := nonZeroDivisors.ne_zero hdx
    have hdy0 : dy ≠ 0 := nonZeroDivisors.ne_zero hdy
    have hx_eq : x.1 * dx.1 = nx.1 := by
      change nx.1 / dx.1 = x.1 at hx
      rw [← hx, div_mul_cancel₀ _ (fun h ↦ hdx0 (Subtype.ext h))]
    have hy_eq : y.1 * dy.1 = ny.1 := by
      change ny.1 / dy.1 = y.1 at hy
      rw [← hy, div_mul_cancel₀ _ (fun h ↦ hdy0 (Subtype.ext h))]
    have hsum_eq : (x + y).1 * (dx * dy).1 = (nx * dy + ny * dx).1 := by
      change (x.1 + y.1) * (dx.1 * dy.1) = nx.1 * dy.1 + ny.1 * dx.1
      calc (x.1 + y.1) * (dx.1 * dy.1)
          = (x.1 * dx.1) * dy.1 + (y.1 * dy.1) * dx.1 := by ring
        _ = nx.1 * dy.1 + ny.1 * dx.1 := by rw [hx_eq, hy_eq]
    refine modularForm_eq_of_mul_finiteChartFun hmN B _ _ (dx * dy) (mul_ne_zero hdx0 hdy0) fun τ ↦ ?_
    have hxy := (exists_modularForm_of_root12 B W (x + y)).choose_spec (nx * dy + ny * dx)
      (dx * dy) (mul_ne_zero hdx0 hdy0) hsum_eq τ
    have hx_spec := (exists_modularForm_of_root12 B W x).choose_spec nx dx hdx0 hx_eq τ
    have hy_spec := (exists_modularForm_of_root12 B W y).choose_spec ny dy hdy0 hy_eq τ
    change _ * finiteChartFun B hmN (dx * dy) τ =
      ((exists_modularForm_of_root12 B W x).choose τ +
        (exists_modularForm_of_root12 B W y).choose τ) * finiteChartFun B hmN (dx * dy) τ
    rw [hxy, finiteChartFun_add, finiteChartFun_mul, finiteChartFun_mul, finiteChartFun_mul]
    linear_combination -(finiteChartFun B hmN dy τ * hx_spec) - finiteChartFun B hmN dx τ * hy_spec

lemma root12ToModularForm_mul_den_eq (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w) (x : root12GlobalSubgroup B W)
    (n d : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN))
    (hd : d ≠ 0) (hxd : x.1 * d.1 = n.1) (τ : ℍ) :
    root12ToModularForm B W x τ * finiteChartFun B (dvd_mul_left m pe) d τ =
      finiteChartFun B (dvd_mul_left m pe) n τ * W.F τ :=
  (exists_modularForm_of_root12 B W x).choose_spec n d hd hxd τ

lemma root12ToModularForm_smul (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w) (c : B.RLoc)
    (x cx : root12GlobalSubgroup B W) (hcx : cx.1 = rLocToLOneK B (dvd_mul_left m pe) c * x.1) :
    root12ToModularForm B W cx =
      (cyclotomicFieldToComplex m (B.toCyclotomicField c)) • root12ToModularForm B W x := by
  let hmN := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := isFractionRing_finiteChart_aux B hmN rfl
  obtain ⟨nx, dx, hdx, hx⟩ := IsFractionRing.div_surjective
    (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) x.1
  have hdx0 : dx ≠ 0 := nonZeroDivisors.ne_zero hdx
  have hx_eq : x.1 * dx.1 = nx.1 := by
    change nx.1 / dx.1 = x.1 at hx
    rw [← hx, div_mul_cancel₀ _ (fun h ↦ hdx0 (Subtype.ext h))]
  have hcx_eq : cx.1 * dx.1 = (algebraMap B.RLoc
      (projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) c * nx).1 := by
    rw [hcx, mul_assoc, hx_eq]; rfl
  refine modularForm_eq_of_mul_finiteChartFun hmN B _ _ dx hdx0 fun τ ↦ ?_
  have h1 := root12ToModularForm_mul_den_eq B W cx (algebraMap B.RLoc _ c * nx) dx hdx0 hcx_eq τ
  have h2 := root12ToModularForm_mul_den_eq B W x nx dx hdx0 hx_eq τ
  rw [h1, finiteChartFun_mul, finiteChartFun_algebraMap, mul_assoc, ← h2]
  change _ = (cyclotomicFieldToComplex m (B.toCyclotomicField c) * root12ToModularForm B W x τ) * _
  ring

lemma root12ToModularForm_diamond (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w) (a : (ZMod (pe * m))ˣ)
    (s : Γ(ℰ₀ B W, ⊤)) :
    root12ToModularForm B W (ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s)) =
      diamondOp (w : ℤ) a (root12ToModularForm B W (ℰ₀_globalEquiv B W s)) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := isFractionRing_finiteChart_aux B hmN rfl
  let x := ℰ₀_globalEquiv B W s
  let x' := ℰ₀_globalEquiv B W ((ρℰ₀ B W a).asHom.app ⊤ s)
  obtain ⟨nx, dx, hdx, hx⟩ := IsFractionRing.div_surjective
    (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) x.1
  have hdx0 : dx ≠ 0 := nonZeroDivisors.ne_zero hdx
  have hx_eq : x.1 * dx.1 = nx.1 := by
    change nx.1 / dx.1 = x.1 at hx
    rw [← hx, div_mul_cancel₀ _ (fun h ↦ hdx0 (Subtype.ext h))]
  let L := 12 * N * p * (p - 1)
  have hp : p.Prime := Fact.out
  have : NeZero L := ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero (NeZero.ne pe) (NeZero.ne m))) hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt)⟩
  have hmL : m ∣ L := ⟨12 * pe * p * (p - 1), by dsimp [L, N]; ring⟩
  have hL_div : 12 * p * (p - 1) ∣ L := ⟨N, by dsimp [L]; ring⟩
  let C_L := mkCuspLocalLiftBridge B hmL
  let f₁ := diamondOp (w : ℤ) a W.F
  let G12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ) :=
    _root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (W.F.pow 11))
  have hG12_int : G12 ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 N).map (mapGL ℝ))
      ((12 * w : ℕ) : ℤ) :=
    (mcast_mem_integralAtCusps_iff (by push_cast; ring) _).mpr
      (mul_mem_integralAtCusps (W.hFa_int a L hmL hL_div C_L)
        (pow_mem_integralAtCusps (by omega : 1 ≤ 11) (W.hF_int L hmL hL_div C_L)))
  have hG12_q : ∀ n : ℕ, (qExpansion 1 G12).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} :=
    mul_pow_eleven_qExpansion_mem f₁ W.F (W.hFa_q a) W.hF_q
  let numCoc := mfWeight12DivDelta hmN w G12 hG12_q
  have hnumCoc_mem : ∃ nC : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN), nC.1 = numCoc := by
    refine mem_finiteChart_of_qExpansion_mem_rN B hmN hmL C_L rfl numCoc (fun τ ↦ ?_) ?_ fun g k ↦ ?_
    · rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; simp
    · let Km := Subfield.closure {z : ℂ | z ^ m = 1}
      have hqN : UpperHalfPlane.qExpansion N G12 =
          PowerSeries.expand N (NeZero.ne N) (qExpansion 1 G12) := by
        simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
          (SlashInvariantFormClass.periodic_comp_ofComplex G12 (one_mem_strictPeriods_Gamma1_map N))
          (ModularFormClass.analyticAt_cuspFunction_zero G12 one_pos (one_mem_strictPeriods_Gamma1_map N))
      rw [coe_mfWeight12DivDelta, mem_coeffSubfield]; intro k
      have hexp := congrArg (fun S : LaurentSeries ℂ ↦ S.coeff k) (laurentQExpansion_mfWeight12DivDelta_slash w G12 1)
      have hid : unop (modularFunctionAction N 1) (mfWeight12DivDeltaFun w G12).meromorphicFunction =
          (mfWeight12DivDeltaFun w G12).meromorphicFunction := by simp
      have htr1 : (_root_.ModularForm.translate G12 (mapGL ℝ (1 : SL(2, ℤ))) : ℍ → ℂ) = G12 := by
        change ((G12 : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ (1 : SL(2, ℤ))) = G12
        rw [map_one, SlashAction.slash_one]
      rw [hid, htr1] at hexp; rw [hexp, HahnSeries.coeff_mul]
      refine Km.sum_mem fun y _ ↦ Km.mul_mem ?_ (zpow_inv_discriminant_qExpansion_mem_subring N Km.toSubring w y.2)
      cases y.1 with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff, hqN, PowerSeries.coeff_expand]
        split_ifs
        · exact hG12_q (n / N)
        · exact Km.zero_mem
      | negSucc _ => rw [coeff_ofPowerSeries_of_lt _ (by omega)]; exact Km.zero_mem
    · obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
      rw [coe_mfWeight12DivDelta, modularFunctionActionZMod_map,
        laurentQExpansion_mfWeight12DivDelta_slash, HahnSeries.coeff_mul]
      refine C_L.rNToComplex.range.sum_mem fun y _ ↦ C_L.rNToComplex.range.mul_mem ?_
        (zpow_inv_discriminant_qExpansion_mem_subring N C_L.rNToComplex.range w y.2)
      cases y.1 with
      | ofNat n =>
        rw [Int.ofNat_eq_natCast, HahnSeries.ofPowerSeries_apply_coeff]
        exact (mem_integralAtCusps_iff_qExpansion_coeff_mem (N := N)
          (Subgroup.map_mono (Gamma_le_Gamma1 N))).mp hG12_int γ n
      | negSucc _ => rw [coeff_ofPowerSeries_of_lt _ (by omega)]; exact C_L.rNToComplex.range.zero_mem
  obtain ⟨nC, hnC⟩ := hnumCoc_mem
  let n' := gActionFinChart B hmN a nx * nC
  let d' := gActionFinChart B hmN a dx * W.aFin
  have hd'0 : d' ≠ 0 := by
    intro h0; rcases mul_eq_zero.mp h0 with h1 | h2
    · refine hdx0 (Subtype.ext ((gActionLOneK hmN a).injective ?_))
      have h1' : gActionLOneK hmN a dx.1 = 0 := by
        change (gActionFinChart B hmN a dx).1 =
          (0 : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)).1
        rw [h1]
      exact (map_zero (gActionLOneK hmN a)).symm ▸ h1'
    · exact mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0 (W.haFin.symm.trans (congrArg Subtype.val h2))
  have hx'_eq : x'.1 * d'.1 = n'.1 := by
    have hρ : x'.1 = σ_act W a x.1 := ρℰ₀_global_apply B W a s
    have haFin_ne0 : W.aFin.1 ≠ 0 := by
      rw [W.haFin]; exact mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0
    calc x'.1 * d'.1
        = (gActionLOneK hmN a x.1 * baseCocycle W a) * (gActionLOneK hmN a dx.1 * W.aFin.1) := by
          rw [hρ, σ_act]; rfl
      _ = (gActionLOneK hmN a x.1 * gActionLOneK hmN a dx.1) * (baseCocycle W a * W.aFin.1) := by ring
      _ = gActionLOneK hmN a (x.1 * dx.1) * (mfRatio hmN w f₁ W.F (W.hFa_q a) W.hF_q *
            mfPow12DivDelta hmN w W.F W.hF_q) := by rw [← map_mul, ← W.haFin]; rfl
      _ = gActionLOneK hmN a nx.1 * nC.1 := by
          rw [hx_eq, mfRatio, div_mul_cancel₀ _ (mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0)]
          exact congrArg (gActionLOneK hmN a nx.1 * ·) hnC.symm
      _ = n'.1 := rfl
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  refine modularForm_eq_of_mul_finiteChartFun hmN B _ _ d' hd'0 fun τ ↦ ?_
  have h1 := root12ToModularForm_mul_den_eq B W x' n' d' hd'0 hx'_eq τ
  have hW_sl : (⇑(diamondOp (w : ℤ) a W.F) : ℍ → ℂ) = (⇑W.F ∣[(w : ℤ)] γ) := by
    rw [coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu W.F, _root_.ModularForm.SL_slash]; rfl
  have hGx_sl : (⇑(diamondOp (w : ℤ) a (root12ToModularForm B W x)) : ℍ → ℂ) =
      (⇑(root12ToModularForm B W x) ∣[(w : ℤ)] γ) := by
    rw [coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu (root12ToModularForm B W x), _root_.ModularForm.SL_slash]
    rfl
  have hnC_val : finiteChartFun B hmN nC τ * W.F τ =
      f₁ τ * finiteChartFun B hmN W.aFin τ := by
    have hm1 : finiteChartFun B hmN nC τ =
        f₁ τ * W.F τ ^ 11 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) := by
      apply OnePoint.coe_injective
      rw [finiteChartFun_coe_eq]; change nC.1.1.1 _ = _
      rw [show nC.1 = numCoc from hnC, coe_mfWeight12DivDelta,
        IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have hm2 : finiteChartFun B hmN W.aFin τ =
        W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) := by
      apply OnePoint.coe_injective
      rw [finiteChartFun_coe_eq]; change W.aFin.1.1.1 _ = _
      rw [W.haFin, coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
    rw [hm1, hm2]; ring
  have hsl_prod := congrFun (by
    calc ((⇑(root12ToModularForm B W x) ∣[(w : ℤ)] γ) *
            (finiteChartFun B hmN dx ∣[(0 : ℤ)] γ))
        = (⇑(root12ToModularForm B W x) * finiteChartFun B hmN dx) ∣[(w : ℤ)] γ := by
          rw [← _root_.ModularForm.mul_slash_SL2, add_zero]
      _ = (finiteChartFun B hmN nx * W.F) ∣[(w : ℤ)] γ := by
          congr 1; exact funext (root12ToModularForm_mul_den_eq B W x nx dx hdx0 hx_eq)
      _ = (finiteChartFun B hmN nx ∣[(0 : ℤ)] γ) * (⇑W.F ∣[(w : ℤ)] γ) := by
          rw [← _root_.ModularForm.mul_slash_SL2, zero_add]) τ
  simp only [Pi.mul_apply, finiteChartFun_slash_diagSL B hmN dx a hγ,
    finiteChartFun_slash_diagSL B hmN nx a hγ, ← hW_sl, ← hGx_sl] at hsl_prod
  rw [h1, finiteChartFun_mul, finiteChartFun_mul, mul_assoc, hnC_val]
  calc finiteChartFun B hmN (gActionFinChart B hmN a nx) τ * (f₁ τ * finiteChartFun B hmN W.aFin τ)
      = (finiteChartFun B hmN (gActionFinChart B hmN a nx) τ * f₁ τ) * finiteChartFun B hmN W.aFin τ := by ring
    _ = ((diamondOp (w : ℤ) a (root12ToModularForm B W x)) τ *
          finiteChartFun B hmN (gActionFinChart B hmN a dx) τ) * finiteChartFun B hmN W.aFin τ := by
        rw [← hsl_prod]
    _ = (diamondOp (w : ℤ) a (root12ToModularForm B W x)) τ *
          (finiteChartFun B hmN (gActionFinChart B hmN a dx) τ * finiteChartFun B hmN W.aFin τ) := by ring

end Root12ToModularForm

end Lib.HilbertModularForms.Silliman.DegreeOne
