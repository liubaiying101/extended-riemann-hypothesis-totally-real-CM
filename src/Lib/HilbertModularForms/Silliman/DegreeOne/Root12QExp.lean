module

public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12CuspEval
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12ModularForm
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKBaseFormsAllCusps
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKPolyDescent
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# `q`-Expansion Integrality and Constant-Term Match for `root12ToModularForm` (`g = 1`)

Proves:
1. `root12ToModularForm_laurentQExpansion_slash`: `laurentQExpansion (pe * m) (G ∣[w] A) =
   cuspRatioPowerSeries ... * qExpansion (pe * m) FA_tr`.
2. `root12ToModularForm_qExpansion_one_coeff`: `qExpansion 1 G` has coefficients in `B.RLoc`.
3. `root12ToModularForm_constTerm_slash`: `Tendsto (G ∣[w] A) atImInfty (nhds (U.z0 * φ_A x))`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter IsLocalRing Matrix.SpecialLinearGroup MulOpposite
  NumberField Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section QExpAndConstTerm

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

lemma root12ToModularForm_laurentQExpansion_slash (B : RLocCyclotomicBridge p hm hcop E)
    {pe w : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    (W : BaseCuspWeightForm B pe w) (U : CuspUnitFormAt B pe w A)
    (x : root12GlobalSubgroup B W) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    UpperHalfPlane.laurentQExpansion (pe * m)
        ((root12ToModularForm B W x : ℍ → ℂ) ∣[(w : ℤ)] A) =
      laurentSeriesOfRN C ((cuspRatioPowerSeries C hcop_pe A hA10 W U ⟨x.1, x.2.2⟩).map C.rLocToRN) *
        (UpperHalfPlane.qExpansion (pe * m) U.FA_tr : LaurentSeries ℂ) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := isFractionRing_finiteChart_aux B hmN rfl
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  obtain ⟨nx, dx, hdx, hx⟩ := IsFractionRing.div_surjective
    (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) x.1
  have hdx0 : dx ≠ 0 := nonZeroDivisors.ne_zero hdx
  have hx_eq : x.1 * dx.1 = nx.1 := by
    change nx.1 / dx.1 = x.1 at hx
    rw [← hx, div_mul_cancel₀ _ (fun h ↦ hdx0 (Subtype.ext h))]
  let L := 12 * N * p * (p - 1)
  have hp : p.Prime := Fact.out
  have : NeZero L := ⟨mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) (NeZero.ne N))
    hp.ne_zero) (Nat.sub_ne_zero_of_lt hp.one_lt)⟩
  have hmL : m ∣ L := ⟨12 * pe * p * (p - 1), by dsimp [L, N]; ring⟩
  have hL_div : 12 * p * (p - 1) ∣ L := ⟨N, by dsimp [L]; ring⟩
  let C_L := mkCuspLocalLiftBridge B hmL
  let G12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ) :=
    _root_.ModularForm.mcast (by push_cast; ring) (U.FA.mul (W.F.pow 11))
  have hG12_int : G12 ∈ integralAtCusps C_L.rNToComplex.range ((Gamma1 N).map (mapGL ℝ))
      ((12 * w : ℕ) : ℤ) :=
    (mcast_mem_integralAtCusps_iff (by push_cast; ring) _).mpr
      (mul_mem_integralAtCusps (U.hFA_int L hmL hL_div C_L)
        (pow_mem_integralAtCusps (by omega : 1 ≤ 11) (W.hF_int L hmL hL_div C_L)))
  have hG12_q := mul_pow_eleven_qExpansion_mem U.FA W.F U.hFA_q W.hF_q
  let numU_val := mfWeight12DivDelta hmN w G12 hG12_q
  have hnumU_mem : ∃ nU : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN),
      nU.1 = numU_val := by
    refine mem_finiteChart_of_qExpansion_mem_rN B hmN hmL C_L rfl numU_val (fun τ ↦ ?_) ?_ fun g k ↦ ?_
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
  obtain ⟨nU, hnU⟩ := hnumU_mem
  let num_y := nx * W.aFin
  let den_y := dx * nU
  have hden0 : den_y.1 ≠ 0 := by
    intro h0; rcases mul_eq_zero.mp (Subtype.ext h0 : dx * nU = 0) with h1 | h2
    · exact hdx0 h1
    · exact U.u_ne_zero W (by
        change mfRatio hmN w U.FA W.F U.hFA_q W.hF_q = 0
        rw [mfRatio]
        exact div_eq_zero_iff.mpr (Or.inl (hnU.symm.trans (congrArg Subtype.val h2))))
  have hy_rel : (x.1 / U.u W) * den_y.1 = num_y.1 := by
    have ha0 : W.aFin.1 ≠ 0 := by rw [W.haFin]; exact mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0
    have hU : U.u W * W.aFin.1 = nU.1 := by
      rw [CuspUnitFormAt.u, mfRatio, ← W.haFin]
      change (numU_val / W.aFin.1) * W.aFin.1 = nU.1
      rw [← hnU]
      exact div_mul_cancel₀ _ ha0
    calc (x.1 / U.u W) * (dx.1 * nU.1)
        = (x.1 / U.u W) * (dx.1 * (U.u W * W.aFin.1)) := by rw [hU]
      _ = (x.1 * dx.1) * (U.u W / U.u W) * W.aFin.1 := by ring
      _ = nx.1 * W.aFin.1 := by rw [hx_eq, div_self (U.u_ne_zero W), mul_one]
      _ = num_y.1 := rfl
  let G := root12ToModularForm B W x
  have hG_rel : (G : ℍ → ℂ) * finiteChartFun B hmN den_y =
      finiteChartFun B hmN num_y * (U.FA : ℍ → ℂ) := by
    ext τ
    have hGdx := root12ToModularForm_mul_den_eq B W x nx dx hdx0 hx_eq τ
    have hnU_val : finiteChartFun B hmN nU τ * W.F τ = U.FA τ * finiteChartFun B hmN W.aFin τ := by
      have hm1 : finiteChartFun B hmN nU τ =
          U.FA τ * W.F τ ^ 11 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) := by
        apply OnePoint.coe_injective
        rw [finiteChartFun_coe_eq]; change nU.1.1.1 _ = _
        rw [show nU.1 = numU_val from hnU, coe_mfWeight12DivDelta,
          IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
      have hm2 : finiteChartFun B hmN W.aFin τ =
          W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) := by
        apply OnePoint.coe_injective
        rw [finiteChartFun_coe_eq]; change W.aFin.1.1.1 _ = _
        rw [W.haFin, coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
        simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]
      rw [hm1, hm2]; ring
    dsimp only [den_y, num_y]
    calc G τ * finiteChartFun B hmN (dx * nU) τ
        = (G τ * finiteChartFun B hmN dx τ) * finiteChartFun B hmN nU τ := by
            rw [finiteChartFun_mul, mul_assoc]
      _ = finiteChartFun B hmN nx τ * (finiteChartFun B hmN nU τ * W.F τ) := by
            rw [hGdx]; ring
      _ = finiteChartFun B hmN nx τ * (U.FA τ * finiteChartFun B hmN W.aFin τ) := by
            rw [hnU_val]
      _ = finiteChartFun B hmN (nx * W.aFin) τ * U.FA τ := by
            rw [finiteChartFun_mul]; ring
  have hFA_sl' : ((U.FA : ℍ → ℂ) ∣[(w : ℤ)] A) = (U.FA_tr : ℍ → ℂ) := by
    rw [U.hFA_sl, _root_.ModularForm.SL_slash]; rfl
  have hG_sl : ((G : ℍ → ℂ) ∣[(w : ℤ)] A) * (finiteChartFun B hmN den_y ∣[(0 : ℤ)] A) =
      (finiteChartFun B hmN num_y ∣[(0 : ℤ)] A) * (U.FA_tr : ℍ → ℂ) := by
    calc ((G : ℍ → ℂ) ∣[(w : ℤ)] A) * (finiteChartFun B hmN den_y ∣[(0 : ℤ)] A)
        = ((G : ℍ → ℂ) * finiteChartFun B hmN den_y) ∣[(w : ℤ)] A := by
          rw [← _root_.ModularForm.mul_slash_SL2, add_zero]
      _ = (finiteChartFun B hmN num_y * (U.FA : ℍ → ℂ)) ∣[(w : ℤ)] A := by rw [hG_rel]
      _ = (finiteChartFun B hmN num_y ∣[(0 : ℤ)] A) * ((U.FA : ℍ → ℂ) ∣[(w : ℤ)] A) := by
          rw [← _root_.ModularForm.mul_slash_SL2, zero_add]
      _ = (finiteChartFun B hmN num_y ∣[(0 : ℤ)] A) * (U.FA_tr : ℍ → ℂ) := by
          rw [hFA_sl']
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper_Gamma := natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (Gamma_le_Gamma1 N))
  have hana_G : AnalyticAt ℂ (cuspFunction N ((G : ℍ → ℂ) ∣[(w : ℤ)] A)) 0 := by
    have hG_tr : ((G : ℍ → ℂ) ∣[(w : ℤ)] A) =
        ⇑(_root_.ModularForm.translate G (mapGL ℝ A)) := by
      rw [_root_.ModularForm.coe_translate, _root_.ModularForm.SL_slash]; rfl
    rw [hG_tr]
    exact ModularFormClass.analyticAt_cuspFunction_zero (_root_.ModularForm.translate G (mapGL ℝ A))
      hN_pos (hper_Gamma A)
  have hana_FA : AnalyticAt ℂ (cuspFunction N (U.FA_tr : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero U.FA_tr hN_pos (by
      simpa only [map_one, inv_one, one_smul] using
        natCast_mem_strictPeriods_conjAct_of_Gamma_le
          (le_refl (Subgroup.map (mapGL ℝ) (_root_.CongruenceSubgroup.Gamma N))) 1)
  have hm_den : _root_.MeromorphicAt (cuspFunction N (finiteChartFun B hmN den_y ∣[(0 : ℤ)] A)) 0 := by
    have := (finiteChartFun_isWeakForm B hmN den_y).meromorphicAt_cuspFunction_slash A
    rwa [CongruenceSubgroup.strictLevel_Gamma] at this
  have hm_num : _root_.MeromorphicAt (cuspFunction N (finiteChartFun B hmN num_y ∣[(0 : ℤ)] A)) 0 := by
    have := (finiteChartFun_isWeakForm B hmN num_y).meromorphicAt_cuspFunction_slash A
    rwa [CongruenceSubgroup.strictLevel_Gamma] at this
  have hL_eq := congrArg (UpperHalfPlane.laurentQExpansion N) hG_sl
  rw [UpperHalfPlane.laurentQExpansion_mul hana_G.meromorphicAt hm_den,
    UpperHalfPlane.laurentQExpansion_mul hm_num hana_FA.meromorphicAt] at hL_eq
  have hden_L : UpperHalfPlane.laurentQExpansion N (finiteChartFun B hmN den_y ∣[(0 : ℤ)] A) =
      (cuspLOneKFracHom C A den_y.1).1 := by
    change UpperHalfPlane.laurentQExpansion N ((fun τ' ↦ (den_y.1.1.1 :
        MeromorphicFunction _).finitePart (ofQuotient (Quotient.mk _ τ'))) ∣[(0 : ℤ)] A) =
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)) den_y.1.1 :
          modularFunctionField N) : MeromorphicFunction _)
    rw [TauCeti.finitePart_ofQuotient_slash_zero, coe_unop_modularFunctionFieldActionZMod_apply,
      modularFunctionActionZMod_map, TauCeti.laurentQExpansion_cuspDatumInftyGamma]
  have hnum_L : UpperHalfPlane.laurentQExpansion N (finiteChartFun B hmN num_y ∣[(0 : ℤ)] A) =
      (cuspLOneKFracHom C A num_y.1).1 := by
    change UpperHalfPlane.laurentQExpansion N ((fun τ' ↦ (num_y.1.1.1 :
        MeromorphicFunction _).finitePart (ofQuotient (Quotient.mk _ τ'))) ∣[(0 : ℤ)] A) =
      Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) A)) num_y.1.1 :
          modularFunctionField N) : MeromorphicFunction _)
    rw [TauCeti.finitePart_ofQuotient_slash_zero, coe_unop_modularFunctionFieldActionZMod_apply,
      modularFunctionActionZMod_map, TauCeti.laurentQExpansion_cuspDatumInftyGamma]
  have hden_L_ne0 : UpperHalfPlane.laurentQExpansion N (finiteChartFun B hmN den_y ∣[(0 : ℤ)] A) ≠ 0 := by
    rw [hden_L]
    intro h0
    have h0' : cuspLOneKFracHom C A den_y.1 = 0 := Subtype.ext h0
    exact hden0 ((map_eq_zero_iff (cuspLOneKFracHom C A) (cuspLOneKFracHom C A).injective).mp h0')
  have hFA_L : UpperHalfPlane.laurentQExpansion N (U.FA_tr : ℍ → ℂ) =
      (UpperHalfPlane.qExpansion N U.FA_tr : LaurentSeries ℂ) :=
    UpperHalfPlane.laurentQExpansion_of_analyticAt hana_FA
  rw [hden_L, hnum_L, hFA_L, ← hy_rel, map_mul, Subfield.coe_mul, mul_assoc,
    mul_comm (cuspLOneKFracHom C A den_y.1).1, ← mul_assoc] at hL_eq
  rw [cuspRatioPowerSeries_spec]
  dsimp only [N, G] at hL_eq
  push_cast at hL_eq
  exact mul_right_cancel₀ (hden_L ▸ hden_L_ne0) hL_eq

lemma root12ToModularForm_qExpansion_one_coeff (B : RLocCyclotomicBridge p hm hcop E)
    {pe w : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (W : BaseCuspWeightForm B pe w) (U₁ : CuspUnitFormAt B pe w 1)
    (hU₁_q : ∀ n : ℕ, ∃ z : ℤ, (qExpansion 1 U₁.FA).coeff n = z)
    (x : root12GlobalSubgroup B W) :
    ∃ qB : PowerSeries B.RLoc,
      qB.map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField) =
        UpperHalfPlane.qExpansion 1 (root12ToModularForm B W x) := by
  let N := pe * m
  have h10 : (pe : ℤ) ∣ (1 : SL(2, ℤ)) 1 0 := by simp
  have hL := root12ToModularForm_laurentQExpansion_slash B C hcop_pe 1 h10 W U₁ x
  have h1_sl : ((root12ToModularForm B W x : ℍ → ℂ) ∣[(w : ℤ)] (1 : SL(2, ℤ))) =
      (root12ToModularForm B W x : ℍ → ℂ) := by
    rw [_root_.ModularForm.SL_slash, map_one, map_one, SlashAction.slash_one]
  rw [h1_sl] at hL
  let Q := cuspRatioPowerSeries C hcop_pe 1 h10 W U₁ ⟨x.1, x.2.2⟩
  let P_tr : PowerSeries B.RLoc := PowerSeries.mk fun k ↦ ((hU₁_q k).choose : B.RLoc)
  have hU₁_eq : (U₁.FA_tr : ℍ → ℂ) = (U₁.FA : ℍ → ℂ) := by
    rw [U₁.hFA_sl, map_one, SlashAction.slash_one]
  have hFA_qN : (UpperHalfPlane.qExpansion N U₁.FA_tr : LaurentSeries ℂ) =
      laurentSeriesOfRN C ((PowerSeries.expand N (NeZero.ne N) P_tr).map C.rLocToRN) := by
    have hqN : UpperHalfPlane.qExpansion N U₁.FA_tr =
        PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 U₁.FA) := by
      rw [hU₁_eq]
      simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
        (SlashInvariantFormClass.periodic_comp_ofComplex U₁.FA (one_mem_strictPeriods_Gamma1_map N))
        (ModularFormClass.analyticAt_cuspFunction_zero U₁.FA one_pos (one_mem_strictPeriods_Gamma1_map N))
    rw [hqN, laurentSeriesOfRN, RingHom.comp_apply]
    congr 1; ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_expand, PowerSeries.coeff_expand]
    split_ifs
    · rw [PowerSeries.coeff_mk, map_intCast, map_intCast]
      exact (hU₁_q (n / N)).choose_spec
    · simp
  have hG_qN : UpperHalfPlane.laurentQExpansion N (root12ToModularForm B W x : ℍ → ℂ) =
      HahnSeries.ofPowerSeries ℤ ℂ
        (PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 (root12ToModularForm B W x))) := by
    have hana : AnalyticAt ℂ (cuspFunction N (root12ToModularForm B W x : ℍ → ℂ)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero (root12ToModularForm B W x)
        (Nat.cast_pos.mpr (NeZero.pos N))
        (by simpa only [map_one, inv_one, one_smul] using
          natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 N)) 1)
    rw [UpperHalfPlane.laurentQExpansion_of_analyticAt hana]
    congr 1
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex (root12ToModularForm B W x)
        (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero (root12ToModularForm B W x)
        one_pos (one_mem_strictPeriods_Gamma1_map N))
  let P_tot : PowerSeries B.RLoc := Q * PowerSeries.expand N (NeZero.ne N) P_tr
  have hL' : HahnSeries.ofPowerSeries ℤ ℂ
      (PowerSeries.expand N (NeZero.ne N) (UpperHalfPlane.qExpansion 1 (root12ToModularForm B W x))) =
      laurentSeriesOfRN C (P_tot.map C.rLocToRN) := by
    rw [show (↑N : ℝ) = ↑pe * ↑m from Nat.cast_mul pe m, hL, ← Nat.cast_mul pe m, hFA_qN,
      ← map_mul, ← map_mul] at hG_qN
    exact hG_qN.symm
  refine ⟨PowerSeries.mk fun k ↦ P_tot.coeff (N * k), ?_⟩
  ext k
  have hc := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff ((N * k : ℕ) : ℤ)) hL'
  rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul, laurentSeriesOfRN,
    RingHom.comp_apply, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
    PowerSeries.coeff_map, ← RingHom.comp_apply C.rNToComplex, C.rNToComplex_comp_rLocToRN] at hc
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  exact hc.symm

lemma root12ToModularForm_constTerm_slash (B : RLocCyclotomicBridge p hm hcop E)
    {pe w : ℕ} [NeZero pe] (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (A : SL(2, ℤ)) (hA10 : (pe : ℤ) ∣ A 1 0)
    (W : BaseCuspWeightForm B pe w) (U : CuspUnitFormAt B pe w A)
    (x : root12GlobalSubgroup B W) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
    have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
    Tendsto ((root12ToModularForm B W x : ℍ → ℂ) ∣[(w : ℤ)] A) UpperHalfPlane.atImInfty
      (nhds (cyclotomicFieldToComplex m (B.toCyclotomicField
        (U.z0 * cuspRatioEvalHom C hcop_pe A hA10 W U ⟨x.1, x.2.2⟩)))) := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let G := root12ToModularForm B W x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper := natCast_mem_strictPeriods_conjAct_of_Gamma_le
    (Subgroup.map_mono (Gamma_le_Gamma1 N)) A
  have hana : AnalyticAt ℂ (cuspFunction N ((G : ℍ → ℂ) ∣[(w : ℤ)] A)) 0 := by
    have hG_tr : ((G : ℍ → ℂ) ∣[(w : ℤ)] A) =
        ⇑(_root_.ModularForm.translate G (mapGL ℝ A)) := by
      rw [_root_.ModularForm.coe_translate, _root_.ModularForm.SL_slash]; rfl
    rw [hG_tr]
    exact ModularFormClass.analyticAt_cuspFunction_zero (_root_.ModularForm.translate G (mapGL ℝ A))
      hN_pos hper
  have hL := root12ToModularForm_laurentQExpansion_slash B C hcop_pe A hA10 W U x
  have h0 : (UpperHalfPlane.laurentQExpansion N ((G : ℍ → ℂ) ∣[(w : ℤ)] A)).coeff 0 =
      cyclotomicFieldToComplex m (B.toCyclotomicField
        (U.z0 * cuspRatioEvalHom C hcop_pe A hA10 W U ⟨x.1, x.2.2⟩)) := by
    dsimp only [N, G]
    rw [Nat.cast_mul, hL, show (0 : ℤ) = 0 + 0 from rfl]
    rw [hahn_mul_coeff_add_of_vanish_lt (fun i hi ↦ by
        rw [laurentSeriesOfRN, RingHom.comp_apply, coeff_ofPowerSeries_of_lt _ hi])
      (fun j hj ↦ coeff_ofPowerSeries_of_lt _ hj)]
    have hq1 : (laurentSeriesOfRN C ((cuspRatioPowerSeries C hcop_pe A hA10 W U
        ⟨x.1, x.2.2⟩).map C.rLocToRN)).coeff 0 =
        cyclotomicFieldToComplex m (B.toCyclotomicField
          (cuspRatioEvalHom C hcop_pe A hA10 W U ⟨x.1, x.2.2⟩)) := by
      rw [laurentSeriesOfRN, RingHom.comp_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← RingHom.comp_apply C.rNToComplex, C.rNToComplex_comp_rLocToRN]
      rfl
    have hq2 : ((UpperHalfPlane.qExpansion (pe * m) U.FA_tr : LaurentSeries ℂ)).coeff 0 = (U.z0 : ℂ) := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff]
      convert U.hz0 using 2
    rw [hq1, hq2, map_mul B.toCyclotomicField, map_mul, map_intCast, map_intCast]; ring
  rw [← h0, UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt hana]
  have hper_fun : Function.Periodic ((⇑(root12ToModularForm B W x) ∣[(w : ℤ)] A) ∘ ofComplex) (N : ℝ) := by
    have h := periodic_slash_comp_ofComplex (Γ := _root_.CongruenceSubgroup.Gamma N)
      (f := ⇑(root12ToModularForm B W x)) (k := (w : ℤ)) (fun γ hγ ↦ by
        rw [_root_.ModularForm.SL_slash]
        exact (root12ToModularForm B W x).slash_action_eq' _
          (Subgroup.mem_map_of_mem _ (Gamma_le_Gamma1 N hγ))) A
    rwa [CongruenceSubgroup.strictLevel_Gamma] at h
  exact (hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty hN_pos)).congr fun τ ↦
    eq_cuspFunction τ hN_pos.ne' hper_fun

end QExpAndConstTerm

end Lib.HilbertModularForms.Silliman.DegreeOne
