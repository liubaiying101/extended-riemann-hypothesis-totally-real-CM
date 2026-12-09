module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivActBase
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInvar
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.Nagata
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Equivariance of `cuspConstTermHom` on General Infinity-Chart Sections (`g = 1`)

Proves `cuspConstTermHom_equivariant_inf`: for ANY local infinity-chart section
`x ∈ root12Submodule A_inf K W.aInf` and `a : (ZMod (pe * m))ˣ`,
`cuspConstTermHom ... W z ⟨σ_act W a x.1, _⟩ = (cuspKappa a z : ℤ) • cuspConstTermHom ... W (a⁻¹ • z) x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfConstTermEquivariance

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem cuspConstTermHom_equivariant_inf {pe w : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hw_odd : Odd w) (hw13 : 13 ≤ w) (W : BaseCuspWeightForm B pe w)
    (a : (ZMod (pe * m))ˣ) (z : Gamma1CuspsUnram pe m)
    (x y : let hmN := dvd_mul_left m pe
      let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN))
        (LOneK (pe * m) m hmN) W.aInf)
    (hy : y.1 = σ_act W a x.1) :
    cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z y =
      (cuspKappa a z : ℤ) •
        cuspConstTermHom C hcop_pe hpe hw_odd hw13 W (a⁻¹ • z) x := by
  let N := pe * m; let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let U₁ := cuspUnitForm B hpe z w hw_odd hw13
  let U₂ := cuspUnitForm B hpe (a⁻¹ • z) w hw_odd hw13
  apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
  have hcz (P : PowerSeries B.RLoc) :
      C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff P)) =
        (laurentSeriesOfRN C (P.map C.rLocToRN)).coeff 0 := by
    rw [laurentSeriesOfRN, RingHom.comp_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_map]
  let fx : LOneK N m hmN := x.1 / U₂.u W
  let fy : LOneK N m hmN := y.1 / U₁.u W
  let B₁ := mfPow12DivDelta hmN w U₁.FA U₁.hFA_q
  let BW := mfPow12DivDelta hmN w W.F W.hF_q
  have hB1_0 : B₁ ≠ 0 := mfPow12DivDelta_ne_zero hmN w U₁.FA U₁.hFA_q U₁.hFA0
  have hBW_0 : BW ≠ 0 := mfPow12DivDelta_ne_zero hmN w W.F W.hF_q W.hF0
  let hw12 : (w : ℤ) + ((11 * w : ℕ) : ℤ) = ((12 * w : ℕ) : ℤ) := by push_cast; ring
  let hw12_pow : (12 : ℤ) * (w : ℤ) = ((12 * w : ℕ) : ℤ) := by push_cast; ring
  let A₁ := mfWeight12DivDelta hmN w (_root_.ModularForm.mcast hw12
    ((diamondOp (w : ℤ) a W.F).mul (U₁.FA.pow 11)))
    (mul_pow_eleven_qExpansion_mem _ U₁.FA (W.hFa_q a) U₁.hFA_q)
  let A₂ := mfWeight12DivDelta hmN w (_root_.ModularForm.mcast hw12 (U₂.FA.mul (W.F.pow 11)))
    (mul_pow_eleven_qExpansion_mem U₂.FA W.F U₂.hFA_q W.hF_q)
  have hLOneK_eq : fy * (gActionLOneK hmN a BW * B₁) = gActionLOneK hmN a fx * (gActionLOneK hmN a A₂ * A₁) := by
    have hx_eq : x.1 = fx * U₂.u W := (div_mul_cancel₀ x.1 (U₂.u_ne_zero W)).symm
    have hcoc_eq : baseCocycle W a * B₁ = U₁.u W * A₁ := by
      have hmul := mfRatio_mul_mfRatio hmN w (diamondOp (w : ℤ) a W.F) U₁.FA W.F
        (W.hFa_q a) U₁.hFA_q W.hF_q U₁.hFA0 W.hF0
      change _ = baseCocycle W a at hmul
      rw [← hmul]; change (A₁ / B₁ * U₁.u W) * B₁ = _
      rw [mul_right_comm, div_mul_cancel₀ _ hB1_0]; ring
    have hU2_eq : U₂.u W * BW = A₂ := by
      change (A₂ / BW) * BW = A₂; exact div_mul_cancel₀ _ hBW_0
    calc fy * (gActionLOneK hmN a BW * B₁)
        = (gActionLOneK hmN a x.1 * baseCocycle W a / U₁.u W) * (gActionLOneK hmN a BW * B₁) := by
          dsimp only [fy]; rw [hy, σ_act]
      _ = gActionLOneK hmN a fx * ((gActionLOneK hmN a (U₂.u W) * gActionLOneK hmN a BW) *
            (baseCocycle W a * B₁ / U₁.u W)) := by
          conv_lhs => rw [hx_eq, map_mul]
          ring
      _ = gActionLOneK hmN a fx * (gActionLOneK hmN a A₂ * A₁) := by
          have h_term : baseCocycle W a * B₁ / U₁.u W = A₁ := by
            rw [hcoc_eq, mul_div_cancel_left₀ _ (U₁.u_ne_zero W)]
          rw [← map_mul (gActionLOneK hmN a), hU2_eq, h_term]
  obtain ⟨γ, hγ⟩ := exists_sl2z_lift_diagSL N a
  obtain ⟨hγ0, hγu⟩ := gamma0Map_lift_diagSL a hγ
  have hγ_map : (diagSL N a : GL (Fin 2) (ZMod N)) =
      Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) := by
    rw [hγ]
  have hfrac_act (t : LOneK N m hmN) :
      (cuspLOneKFracHom C z.rep (gActionLOneK hmN a t)).1 =
        laurentQExpansion (cuspDatumInftyGamma N)
          (unop (modularFunctionAction N (γ * z.rep)) t.1.1) := by
    change laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) z.rep))
          (unop (modularFunctionFieldGLAction N (diagSL N a)) t.1) : modularFunctionField N) :
          MeromorphicFunction _) = _
    rw [hγ_map, modularFunctionFieldGLAction_toGL, ← RingAut.mul_apply, ← unop_mul, ← map_mul,
      ← map_mul, coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map]
  have hfrac_id (t : LOneK N m hmN) :
      (cuspLOneKFracHom C z.rep t).1 =
        laurentQExpansion (cuspDatumInftyGamma N)
          (unop (modularFunctionAction N z.rep) t.1.1) := by
    change laurentQExpansion (cuspDatumInftyGamma N)
        ((unop (modularFunctionFieldActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) z.rep)) t.1 :
          modularFunctionField N) : MeromorphicFunction _) = _
    rw [coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map]
  have horb : (Gamma1 N).cuspOrbitOfSL2Z (γ * z.rep) = (Gamma1 N).cuspOrbitOfSL2Z ((a⁻¹ • z).rep) := by
    have hs := smul_mk_gamma1CuspsUnram a⁻¹ ⟨z.rep, z.hrep⟩ (γ := γ) (by simpa [N] using hγ)
    rw [Gamma1CuspsUnram.mk_rep] at hs
    exact Quotient.exact (hs.symm.trans (Gamma1CuspsUnram.mk_rep _).symm)
  obtain ⟨h, j, hh, hrel⟩ := exists_gamma1_mul_T_of_cuspOrbit_eq
    (three_le_mul_of_hpe m Fact.out hpe) (γ * z.rep) ((a⁻¹ • z).rep)
    (not_irreg4_of_hpe Fact.out hpe ⟨_, (a⁻¹ • z).hrep⟩) horb
  let sA := if cuspSgn N (γ * z.rep) (a⁻¹ • z).rep = 1 then (a⁻¹ • z).rep else -(a⁻¹ • z).rep
  have hfx_shift : (cuspLOneKFracHom C z.rep (gActionLOneK hmN a fx)).1 =
      laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N (ModularGroup.T ^ j))
          (unop (modularFunctionAction N (a⁻¹ • z).rep) fx.1.1)) := by
    rw [hfrac_act fx, ← modularFunctionActionZMod_map, ← modularFunctionActionZMod_map]
    rw [show Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (γ * z.rep) =
        Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h *
          Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) sA *
          Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ j) by
      rw [hrel, map_mul, map_mul]]
    have hfix : unop (modularFunctionFieldActionZMod N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h)) fx.1 = fx.1 := by
      rw [← modularFunctionFieldGLAction_toGL]; exact fx.2 _ (gamma1_mem_hOneKSubgroup hmN hh)
    have hsgn : unop (modularFunctionActionZMod N
        (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) sA)) fx.1.1 =
        unop (modularFunctionActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (a⁻¹ • z).rep)) fx.1.1 := by
      dsimp only [sA]; split_ifs
      · rfl
      · have hn : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (-(a⁻¹ • z).rep) =
            -Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (a⁻¹ • z).rep := by ext r s; simp
        rw [hn, modularFunctionActionZMod_neg]
    have hcomb : unop (modularFunctionActionZMod N
          (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) h *
            Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) sA *
            Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) (ModularGroup.T ^ j))) fx.1.1 =
        unop (modularFunctionAction N (ModularGroup.T ^ j))
          (unop (modularFunctionAction N (a⁻¹ • z).rep) fx.1.1) := by
      rw [map_mul, map_mul, unop_mul, unop_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
        ← coe_unop_modularFunctionFieldActionZMod_apply _ fx.1, hfix,
        hsgn, modularFunctionActionZMod_map, modularFunctionActionZMod_map]
    rw [hcomb, modularFunctionActionZMod_map]
  let L_y := (cuspLOneKFracHom C z.rep fy).1
  let L_x := (cuspLOneKFracHom C z.rep (gActionLOneK hmN a fx)).1
  have hLy_neg : ∀ n : ℤ, n < 0 → L_y.coeff n = 0 := fun n hn ↦ by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W U₁ y
    change _ = (cuspLOneKFracHom C z.rep fy).1 at hps
    change (cuspLOneKFracHom C z.rep fy).1.coeff n = 0
    rw [← hps, laurentSeriesOfRN, RingHom.comp_apply, coeff_ofPowerSeries_of_lt _ hn]
  have hLx_neg_zero : (∀ n : ℤ, n < 0 → L_x.coeff n = 0) ∧
      L_x.coeff 0 = (cuspLOneKFracHom C (a⁻¹ • z).rep fx).1.coeff 0 := by
    have hps := cuspRatioPowerSeries_spec C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x
    have hneg_in : ∀ n : ℤ, n < 0 → (laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N (a⁻¹ • z).rep) fx.1.1)).coeff n = 0 := fun n hn ↦ by
      rw [← modularFunctionActionZMod_map, ← coe_unop_modularFunctionFieldActionZMod_apply]
      change (cuspLOneKFracHom C (a⁻¹ • z).rep fx).1.coeff n = 0
      rw [← hps, laurentSeriesOfRN, RingHom.comp_apply, coeff_ofPowerSeries_of_lt _ hn]
    have htz := laurentQExpansion_T_zpow_of_neg_zero j
      (unop (modularFunctionAction N (a⁻¹ • z).rep) fx.1.1) hneg_in
    change (∀ n : ℤ, n < 0 → L_x.coeff n = 0) ∧ L_x.coeff 0 = _
    rw [show L_x = laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N (ModularGroup.T ^ j))
          (unop (modularFunctionAction N (a⁻¹ • z).rep) fx.1.1)) from hfx_shift]
    refine ⟨htz.1, htz.2.trans ?_⟩
    rw [← modularFunctionActionZMod_map, ← coe_unop_modularFunctionFieldActionZMod_apply]; rfl
  let D_neg_w := (UpperHalfPlane.qExpansion (N : ℝ) _root_.ModularForm.discriminant :
    LaurentSeries ℂ) ^ (-(w : ℤ))
  let Q₁ := (UpperHalfPlane.qExpansion (N : ℝ) ((U₁.FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ z.rep) :
    LaurentSeries ℂ)
  let Q₂ := (UpperHalfPlane.qExpansion (N : ℝ) ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ (γ * z.rep)) :
    LaurentSeries ℂ)
  let Q_W := (UpperHalfPlane.qExpansion (N : ℝ) ((W.F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ (γ * z.rep)) :
    LaurentSeries ℂ)
  have hQ_W_eq : (UpperHalfPlane.qExpansion (N : ℝ)
      ((diamondOp (w : ℤ) a W.F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ z.rep) : LaurentSeries ℂ) = Q_W := by
    have hsl : ((diamondOp (w : ℤ) a W.F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ z.rep) =
        ((W.F : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ (γ * z.rep)) := by
      rw [coe_diamondOp (w : ℤ) a ⟨γ, hγ0⟩ hγu W.F, ← SlashAction.slash_mul,
        ← map_mul (mapGL ℝ)]
    rw [hsl]
  have hLB1 : (cuspLOneKFracHom C z.rep B₁).1 = Q₁ ^ 12 * D_neg_w := by
    rw [hfrac_id B₁, coe_mfPow12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w _ z.rep]
    exact congrArg (· * D_neg_w) (qExpansion_pow12_slash U₁.FA hw12_pow z.rep)
  have hLBW : (cuspLOneKFracHom C z.rep (gActionLOneK hmN a BW)).1 = Q_W ^ 12 * D_neg_w := by
    rw [hfrac_act BW, coe_mfPow12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w _ (γ * z.rep)]
    exact congrArg (· * D_neg_w) (qExpansion_pow12_slash W.F hw12_pow (γ * z.rep))
  have hLA1 : (cuspLOneKFracHom C z.rep A₁).1 = (Q_W * Q₁ ^ 11) * D_neg_w := by
    rw [hfrac_id A₁, coe_mfWeight12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w _ z.rep,
      qExpansion_mcast_mul_pow11_slash (diamondOp (w : ℤ) a W.F) U₁.FA hw12 z.rep, hQ_W_eq]
  have hLA2 : (cuspLOneKFracHom C z.rep (gActionLOneK hmN a A₂)).1 = (Q₂ * Q_W ^ 11) * D_neg_w := by
    rw [hfrac_act A₂, coe_mfWeight12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w _ (γ * z.rep),
      qExpansion_mcast_mul_pow11_slash U₂.FA W.F hw12 (γ * z.rep)]
  have hB1_ne0_L : (cuspLOneKFracHom C z.rep B₁).1 ≠ 0 := fun h0 ↦
    hB1_0 ((map_eq_zero (cuspLOneKFracHom C z.rep)).mp (Subtype.ext h0))
  have hBW_ne0_L : (cuspLOneKFracHom C z.rep (gActionLOneK hmN a BW)).1 ≠ 0 := fun h0 ↦
    hBW_0 ((map_eq_zero (gActionLOneK hmN a)).mp
      ((map_eq_zero (cuspLOneKFracHom C z.rep)).mp (Subtype.ext h0)))
  have hD_ne0 : D_neg_w ≠ 0 := right_ne_zero_of_mul (hLB1 ▸ hB1_ne0_L)
  have hQ1_ne0 : Q₁ ≠ 0 := fun h0 ↦ hB1_ne0_L (by rw [hLB1, h0, zero_pow (by decide), zero_mul])
  have hQW_ne0 : Q_W ≠ 0 := fun h0 ↦ hBW_ne0_L (by rw [hLBW, h0, zero_pow (by decide), zero_mul])
  have hmul_L := congrArg (fun u : fracRNPowerSeries C ↦ u.1) (congrArg (cuspLOneKFracHom C z.rep) hLOneK_eq)
  simp only [map_mul, Subfield.coe_mul] at hmul_L
  change L_y * ((cuspLOneKFracHom C z.rep (gActionLOneK hmN a BW)).1 * (cuspLOneKFracHom C z.rep B₁).1) =
    L_x * ((cuspLOneKFracHom C z.rep (gActionLOneK hmN a A₂)).1 * (cuspLOneKFracHom C z.rep A₁).1) at hmul_L
  rw [hLBW, hLB1, hLA2, hLA1] at hmul_L
  have hprod_eq : (L_y * Q₁) * (Q_W ^ 12 * Q₁ ^ 11 * D_neg_w ^ 2) =
      (L_x * Q₂) * (Q_W ^ 12 * Q₁ ^ 11 * D_neg_w ^ 2) := by
    calc (L_y * Q₁) * (Q_W ^ 12 * Q₁ ^ 11 * D_neg_w ^ 2)
        = L_y * ((Q_W ^ 12 * D_neg_w) * (Q₁ ^ 12 * D_neg_w)) := by ring
      _ = L_x * ((Q₂ * Q_W ^ 11 * D_neg_w) * (Q_W * Q₁ ^ 11 * D_neg_w)) := hmul_L
      _ = (L_x * Q₂) * (Q_W ^ 12 * Q₁ ^ 11 * D_neg_w ^ 2) := by ring
  have hfac_ne0 : Q_W ^ 12 * Q₁ ^ 11 * D_neg_w ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 12 hQW_ne0) (pow_ne_zero 11 hQ1_ne0)) (pow_ne_zero 2 hD_ne0)
  have hcancel : L_y * Q₁ = L_x * Q₂ := mul_right_cancel₀ hfac_ne0 hprod_eq
  have hc0 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 0) hcancel
  have hQ1_0 : Q₁.coeff 0 = (U₁.z0 : ℂ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, ← U₁.hFA_sl]
    simpa [N] using U₁.hz0
  have hQ2_0 : Q₂.coeff 0 = ((cuspKappa a z : ℤ) : ℂ) * (U₂.z0 : ℂ) := by
    have hkap : cuspKappa a z = cuspSgn N (γ * z.rep) ((a⁻¹ • z).rep) := cuspKappa_eq_cuspSgn_any z hγ
    have hU2_neg : ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (-1 : SL(2, ℤ))) = (-1 : ℂ) • (U₂.FA : ℍ → ℂ) := by
      rw [_root_.ModularForm.SL_slash]
      have hm1 : toGL ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ))) =
          (-1 : GL (Fin 2) ℝ) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp only [toGL, Matrix.neg_apply, Matrix.one_apply, Units.val_neg, Units.val_one] <;> norm_num
      rw [hm1, _root_.ModularForm.slash_neg_one]; ext τ
      change ((-1 : ℂ) ^ (w : ℤ)) * U₂.FA τ = (-1 : ℂ) * U₂.FA τ
      rw [zpow_natCast, hw_odd.neg_one_pow]
    have hU2_inv : ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] h) = U₂.FA := by
      rw [_root_.ModularForm.SL_slash]; exact U₂.FA.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hh)
    have hU2_sl : ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ (γ * z.rep)) =
        ((cuspKappa a z : ℤ) : ℂ) •
          ((U₂.FA_tr : ℍ → ℂ) ∣[(w : ℤ)] (ModularGroup.T ^ j : SL(2, ℤ))) := by
      change ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (γ * z.rep)) = _
      have htr : ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (a⁻¹ • z).rep) = U₂.FA_tr := U₂.hFA_sl.symm
      rw [hrel, SlashAction.slash_mul, SlashAction.slash_mul, hU2_inv]
      split_ifs with hsgn
      · have hk : cuspKappa a z = 1 := hkap.trans hsgn
        rw [hk, Units.val_one, Int.cast_one, one_smul, htr]
      · have hk : cuspKappa a z = -1 := by
          rcases Int.units_eq_one_or (cuspKappa a z) with h1 | h1
          · exact absurd (hkap.symm.trans h1) hsgn
          · exact h1
        have h1 : ((-1 : ℂ) • (U₂.FA : ℍ → ℂ)) ∣[(w : ℤ)] (a⁻¹ • z).rep =
            (-1 : ℂ) • ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (a⁻¹ • z).rep) := by
          rw [_root_.ModularForm.SL_slash, _root_.ModularForm.smul_slash, map_neg, map_one,
            ← _root_.ModularForm.SL_slash]
        have h2 : ((-1 : ℂ) • ((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (a⁻¹ • z).rep)) ∣[(w : ℤ)]
              (ModularGroup.T ^ j : SL(2, ℤ)) =
            (-1 : ℂ) • (((U₂.FA : ℍ → ℂ) ∣[(w : ℤ)] (a⁻¹ • z).rep) ∣[(w : ℤ)]
              (ModularGroup.T ^ j : SL(2, ℤ))) := by
          rw [_root_.ModularForm.SL_slash, _root_.ModularForm.smul_slash, map_neg, map_one,
            ← _root_.ModularForm.SL_slash]
        rw [show -((a⁻¹ • z).rep) = (-1 : SL(2, ℤ)) * (a⁻¹ • z).rep by simp only [neg_one_mul],
          SlashAction.slash_mul, hU2_neg, h1, h2, htr, hk]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, hU2_sl,
      UpperHalfPlane.qExpansion_smul, PowerSeries.coeff_smul, smul_eq_mul,
      qExpansion_coeff_zero_slash_T_zpow U₂.FA_tr j]
    · simpa [N] using congrArg (((cuspKappa a z : ℤ) : ℂ) * ·) U₂.hz0
    · exact analyticAt_cuspFunction_slash_T_zpow U₂.FA_tr j
  have hc0' : L_y.coeff 0 * Q₁.coeff 0 = L_x.coeff 0 * Q₂.coeff 0 := by
    rw [show (0 : ℤ) = 0 + 0 from (zero_add 0).symm] at hc0
    rw [hahn_mul_coeff_add_of_vanish_lt hLy_neg (fun i hi ↦ coeff_ofPowerSeries_of_lt _ hi),
      hahn_mul_coeff_add_of_vanish_lt hLx_neg_zero.1 (fun i hi ↦ coeff_ofPowerSeries_of_lt _ hi)] at hc0
    exact hc0
  rw [hQ1_0, hQ2_0] at hc0'
  have hLy_0 : L_y.coeff 0 =
      C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ y)) := by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W U₁ y
    change _ = L_y at hps
    exact (congrArg (fun S : LaurentSeries ℂ ↦ S.coeff 0) hps).symm.trans (hcz _).symm
  have hLx_0 : L_x.coeff 0 =
      C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x)) := by
    have hps := cuspRatioPowerSeries_spec C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x
    exact hLx_neg_zero.2.trans ((congrArg (fun S : LaurentSeries ℂ ↦ S.coeff 0) hps).symm.trans
      (hcz _).symm)
  rw [hLy_0, hLx_0] at hc0'
  rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply,
    ← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField,
    ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
  change C.rNToComplex (C.rLocToRN ((U₁.z0 : B.RLoc) *
      cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ y)) =
    C.rNToComplex (C.rLocToRN ((cuspKappa a z : ℤ) • ((U₂.z0 : B.RLoc) *
      cuspRatioEvalHom C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x)))
  simp only [map_mul, map_intCast, zsmul_eq_mul]
  calc (U₁.z0 : ℂ) * C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ y))
      = C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ y)) * (U₁.z0 : ℂ) := by ring
    _ = C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x)) *
          (((cuspKappa a z : ℤ) : ℂ) * (U₂.z0 : ℂ)) := hc0'
    _ = ((cuspKappa a z : ℤ) : ℂ) * ((U₂.z0 : ℂ) *
          C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe (a⁻¹ • z).rep (a⁻¹ • z).hrep W U₂ x))) := by ring

end InfConstTermEquivariance

end Lib.HilbertModularForms.Silliman.DegreeOne
