module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesModule
public import Lib.HilbertModularForms.Silliman.DegreeOne.Root12FiniteChartFun
import Lib.HilbertModularForms.Silliman.DegreeOne.Root12FiniteChart
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Speed
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Existence of Classical `Γ₁(pe * m)` Modular Forms for `root12GlobalSubgroup` (`g = 1`)

Constructs `exists_modularForm_of_root12` using analytic continuation of `x_num * W.F / x_den`
and `infinityChart` boundedness at all cusps.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Manifold Matrix MatrixGroups ModularForm Real Topology

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section Root12Existence

variable {p : ℕ} [Fact p.Prime] {m : ℕ} [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

theorem exists_modularForm_of_root12 (B : RLocCyclotomicBridge p hm hcop E) {pe w : ℕ}
    [NeZero pe] (W : BaseCuspWeightForm B pe w) (x : root12GlobalSubgroup B W) :
    let hmN := dvd_mul_left m pe
    let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
    ∃ G : _root_.ModularForm ((Gamma1 (pe * m)).map (mapGL ℝ)) (w : ℤ),
      ∀ (n d : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)),
        d ≠ 0 → x.1 * d.1 = n.1 → ∀ τ : ℍ,
          G τ * finiteChartFun B hmN d τ = finiteChartFun B hmN n τ * W.F τ := by
  let N := pe * m
  let hmN : m ∣ N := dvd_mul_left m pe
  let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have hFrac := isFractionRing_finiteChart_aux B hmN rfl
  obtain ⟨n0, d0, hdn0, hfrac0⟩ := IsFractionRing.div_surjective
    (A := projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)) x.1
  have hd0_ne0 : d0 ≠ 0 := nonZeroDivisors.ne_zero hdn0
  have hx_mul0 : x.1 * d0.1 = n0.1 := by
    change n0.1 / d0.1 = x.1 at hfrac0
    rw [← hfrac0, div_mul_cancel₀ _ (fun h ↦ hd0_ne0 (Subtype.ext h))]
  obtain ⟨rFin0, hrFin0⟩ := x.2.1
  let rFin : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN) := rFin0
  have hrFin : x.1 ^ 12 * W.aFin.1 = rFin.1 := hrFin0
  obtain ⟨rInf0, hrInf0⟩ := x.2.2
  let rInf : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN) := rInf0
  have hrInf : x.1 ^ 12 * W.aInf.1 = rInf.1 := hrInf0
  let U : Set ℂ := {z : ℂ | 0 < z.im}
  let nC : ℂ → ℂ := fun z ↦ finiteChartFun B hmN n0 (ofComplex z)
  let dC : ℂ → ℂ := fun z ↦ finiteChartFun B hmN d0 (ofComplex z)
  let FC : ℂ → ℂ := fun z ↦ W.F (ofComplex z)
  let rFC : ℂ → ℂ := fun z ↦ finiteChartFun B hmN rFin (ofComplex z)
  let ΔC : ℂ → ℂ := fun z ↦ _root_.ModularForm.discriminant (ofComplex z)
  have hn_an : AnalyticOnNhd ℂ nC U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (finiteChartFun_isWeakForm B hmN n0).mdifferentiable).congr
      fun _ _ ↦ rfl).analyticOnNhd isOpen_upperHalfPlaneSet
  have hd_an : AnalyticOnNhd ℂ dC U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (finiteChartFun_isWeakForm B hmN d0).mdifferentiable).congr
      fun _ _ ↦ rfl).analyticOnNhd isOpen_upperHalfPlaneSet
  have hF_an : AnalyticOnNhd ℂ FC U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp W.F.holo').congr fun _ _ ↦ rfl).analyticOnNhd
      isOpen_upperHalfPlaneSet
  have hrF_an : AnalyticOnNhd ℂ rFC U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp (finiteChartFun_isWeakForm B hmN rFin).mdifferentiable).congr
      fun _ _ ↦ rfl).analyticOnNhd isOpen_upperHalfPlaneSet
  have hΔ_an : AnalyticOnNhd ℂ ΔC U :=
    ((UpperHalfPlane.mdifferentiable_iff.mp _root_.CuspForm.discriminant.holo').congr
      fun _ _ ↦ rfl).analyticOnNhd isOpen_upperHalfPlaneSet
  let h : ℂ → ℂ := fun z ↦ nC z * FC z / dC z
  let G_fun : ℍ → ℂ := fun τ ↦ toMeromorphicNFAt h (τ : ℂ) (τ : ℂ)
  have hh_mero : ∀ z ∈ U, _root_.MeromorphicAt h z := fun z hz ↦
    ((hn_an z hz).mul (hF_an z hz)).meromorphicAt.div (hd_an z hz).meromorphicAt
  have hd_ev_nz : ∀ τ : ℍ, ∀ᶠ u in 𝓝[≠] (τ : ℂ), dC u ≠ 0 :=
    finiteChartFun_eventually_ne_zero B hmN hd0_ne0
  have hx12_id : ∀ τ : ℍ, (finiteChartFun B hmN n0 τ * W.F τ) ^ 12 =
      finiteChartFun B hmN d0 τ ^ 12 * finiteChartFun B hmN rFin τ *
        _root_.ModularForm.discriminant τ ^ (w : ℤ) := fun τ ↦ by
    have hL : n0.1 ^ 12 * W.aFin.1 = d0.1 ^ 12 * rFin.1 := by
      calc n0.1 ^ 12 * W.aFin.1 = (x.1 * d0.1) ^ 12 * W.aFin.1 := by rw [hx_mul0]
        _ = d0.1 ^ 12 * (x.1 ^ 12 * W.aFin.1) := by ring
        _ = d0.1 ^ 12 * rFin.1 := by rw [hrFin]
    have hL_coe := congrArg (fun u : LOneK N m hmN ↦
      (u.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ))) hL
    have hW_coe : (W.aFin.1.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        (W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) : ℂ) := by
      rw [show W.aFin.1 = mfPow12DivDelta hmN w W.F W.hF_q from W.haFin,
        coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow,
        Pi.pow_apply]
    have hlhs : ((n0.1 ^ 12 * W.aFin.1).1.1 : MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        ((finiteChartFun B hmN n0 τ ^ 12 *
          (W.F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))) : ℂ) : OnePoint ℂ) := by
      have hpow : (n0.1.1.1 ^ 12 : MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
            (ofQuotient (Quotient.mk _ τ)) =
          ((finiteChartFun B hmN n0 τ ^ 12 : ℂ) : OnePoint ℂ) :=
        MeromorphicFunction.pow_apply_of_eq_coe (finiteChartFun_coe_eq B hmN n0 τ).symm 12
      change (n0.1.1.1 ^ 12 * W.aFin.1.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) = _
      exact MeromorphicFunction.mul_apply_of_eq_coe hpow hW_coe
    have hrhs : ((d0.1 ^ 12 * rFin.1).1.1 : MeromorphicFunction
          ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)
          (ofQuotient (Quotient.mk _ τ)) =
        ((finiteChartFun B hmN d0 τ ^ 12 * finiteChartFun B hmN rFin τ : ℂ) : OnePoint ℂ) := by
      have hpow : (d0.1.1.1 ^ 12 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
          ((finiteChartFun B hmN d0 τ ^ 12 : ℂ) : OnePoint ℂ) :=
        MeromorphicFunction.pow_apply_of_eq_coe (finiteChartFun_coe_eq B hmN d0 τ).symm 12
      change (d0.1.1.1 ^ 12 * rFin.1.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) = _
      exact MeromorphicFunction.mul_apply_of_eq_coe hpow (finiteChartFun_coe_eq B hmN rFin τ).symm
    rw [hlhs, hrhs, OnePoint.coe_eq_coe] at hL_coe
    have hmul : finiteChartFun B hmN n0 τ ^ 12 * W.F τ ^ 12 =
        finiteChartFun B hmN d0 τ ^ 12 * finiteChartFun B hmN rFin τ *
          _root_.ModularForm.discriminant τ ^ (w : ℤ) := by
      have h1 := congrArg (· * _root_.ModularForm.discriminant τ ^ (w : ℤ)) hL_coe
      simp only [mul_assoc, ← zpow_add₀ (_root_.ModularForm.discriminant_ne_zero τ),
        neg_add_cancel, zpow_zero, mul_one] at h1
      simpa only [mul_assoc] using h1
    rw [mul_pow, hmul]
  have hh_ord : ∀ z ∈ U, 0 ≤ _root_.meromorphicOrderAt h z := fun z hz ↦ by
    have hpow : h ^ 12 =ᶠ[𝓝[≠] z] fun u ↦ rFC u * ΔC u ^ (w : ℤ) := by
      filter_upwards [hd_ev_nz ⟨z, hz⟩] with u hunz
      dsimp only [Pi.pow_apply, h, nC, FC, dC, rFC, ΔC]
      rw [div_pow, hx12_id (ofComplex u)]
      have hdC : finiteChartFun B hmN d0 (ofComplex u) ≠ 0 := hunz
      field_simp [hdC]
    have hΔz : ΔC z ≠ 0 := by
      simpa only [ΔC, ofComplex_apply_of_im_pos hz] using _root_.ModularForm.discriminant_ne_zero ⟨z, hz⟩
    have hge : 0 ≤ _root_.meromorphicOrderAt (fun u ↦ rFC u * ΔC u ^ (w : ℤ)) z :=
      ((hrF_an z hz).mul ((hΔ_an z hz).zpow hΔz : AnalyticAt ℂ (fun u ↦ ΔC u ^ (w : ℤ)) z)).meromorphicOrderAt_nonneg
    rw [← _root_.meromorphicOrderAt_congr hpow, meromorphicOrderAt_pow (hh_mero z hz)] at hge
    cases hord : _root_.meromorphicOrderAt h z with
    | top => simp
    | coe a =>
      rw [hord] at hge
      have h12 : (0 : ℤ) ≤ (12 : ℕ) * a := WithTop.coe_le_coe.mp (by simpa [nsmul_eq_mul] using hge)
      exact WithTop.coe_le_coe.mpr (by omega)
  have hG_mul : ∀ τ : ℍ, G_fun τ * finiteChartFun B hmN d0 τ = finiteChartFun B hmN n0 τ * W.F τ := fun τ ↦ by
    have hev : toMeromorphicNFAt h (τ : ℂ) * dC =ᶠ[𝓝[≠] (τ : ℂ)] fun u ↦ nC u * FC u := by
      filter_upwards [(hh_mero _ τ.im_pos).eq_nhdsNE_toMeromorphicNFAt, hd_ev_nz τ]
        with u huh hunz
      simp only [Pi.mul_apply, ← huh, h, div_mul_cancel₀ _ hunz]
    have hcont := ((hh_mero _ τ.im_pos).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp
      (hh_ord _ τ.im_pos) |>.mul (hd_an _ τ.im_pos)).continuousAt
    have heq := (hcont.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      ((hn_an _ τ.im_pos).mul (hF_an _ τ.im_pos)).continuousAt).mp hev |>.eq_of_nhds
    simpa only [Pi.mul_apply, G_fun, dC, nC, FC, ofComplex_apply_of_im_pos τ.im_pos] using heq
  have hG_holo : MDiff G_fun := by
    rw [UpperHalfPlane.mdifferentiable_iff]; intro z hz
    have han := (hh_mero z hz).meromorphicOrderAt_nonneg_iff_analyticAt_toMeromorphicNFAt.mp (hh_ord z hz)
    have hev : (fun u ↦ G_fun (ofComplex u)) =ᶠ[𝓝 z] toMeromorphicNFAt h z := by
      obtain ⟨V, hVS, hVo, hzV⟩ := mem_nhds_iff.mp (Filter.inter_mem
        (eventually_nhdsWithin_iff.mp (hh_mero z hz).eq_nhdsNE_toMeromorphicNFAt)
        (Filter.inter_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) han.eventually_analyticAt))
      refine Filter.eventually_of_mem (hVo.mem_nhds hzV) fun u huV ↦
        (eq_or_ne u z).elim (fun h ↦ by subst h; simp only [G_fun, ofComplex_apply_of_im_pos hz])
        fun huz ↦ ?_
      have hne : h =ᶠ[𝓝[≠] u] toMeromorphicNFAt h z := by
        filter_upwards [nhdsWithin_le_nhds ((hVo.sdiff isClosed_singleton).mem_nhds ⟨huV, huz⟩)]
          with v hv; exact (hVS hv.1).1 hv.2
      simpa only [G_fun, ofComplex_apply_of_im_pos (hVS huV).2.1] using
        ((toMeromorphicNFAt_eventuallyEq_nhds_congr hne).trans
          (toMeromorphicNFAt_eq_self.mpr (hVS huV).2.2.meromorphicNFAt).eventuallyEq).eq_of_nhds
    exact (han.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt
  have hG_pow12 : (G_fun ^ 12 : ℍ → ℂ) = fun τ ↦
      finiteChartFun B hmN rFin τ * _root_.ModularForm.discriminant τ ^ (w : ℤ) :=
    complex_fun_ext_of_nhdsNE (hG_holo.pow 12)
      ((finiteChartFun_isWeakForm B hmN rFin).mdifferentiable.mul
        ((isWeakForm_discriminant_zpow (w : ℤ)).mdifferentiable)) fun τ ↦ by
      filter_upwards [hd_ev_nz τ, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
        with u hunz huU
      have hm := congrArg (· ^ 12) (hG_mul ⟨u, huU⟩)
      have hx := hx12_id ⟨u, huU⟩
      simp only [Function.comp_apply, Pi.pow_apply, dC, ofComplex_apply_of_im_pos huU] at hunz ⊢
      exact mul_right_cancel₀ (pow_ne_zero 12 hunz)
        (by rw [← mul_pow, hm, hx]; ring)
  have hG_slash : ∀ γ ∈ Gamma1 N, G_fun ∣[(w : ℤ)] γ = G_fun := fun γ hγ ↦
    complex_fun_ext_of_nhdsNE (by rw [_root_.ModularForm.SL_slash]; exact hG_holo.slash _ _) hG_holo fun τ ↦ by
      have hprod : (G_fun ∣[(w : ℤ)] γ) * finiteChartFun B hmN d0 =
          finiteChartFun B hmN n0 * W.F := calc
        (G_fun ∣[(w : ℤ)] γ) * finiteChartFun B hmN d0
            = (G_fun ∣[(w : ℤ)] γ) * (finiteChartFun B hmN d0 ∣[(0 : ℤ)] γ) := by
              rw [finiteChartFun_slash_eq_of_mem_Gamma1 B hmN d0 hγ]
        _ = (G_fun * finiteChartFun B hmN d0) ∣[(w : ℤ) + 0] γ := by
              rw [_root_.ModularForm.mul_slash_SL2]
        _ = (finiteChartFun B hmN n0 * W.F) ∣[(0 : ℤ) + (w : ℤ)] γ := by
              rw [add_zero, zero_add]; exact congrArg (· ∣[(w : ℤ)] γ) (funext hG_mul)
        _ = (finiteChartFun B hmN n0 ∣[(0 : ℤ)] γ) * ((W.F : ℍ → ℂ) ∣[(w : ℤ)] γ) := by
              rw [_root_.ModularForm.mul_slash_SL2]
        _ = finiteChartFun B hmN n0 * W.F := by
              rw [finiteChartFun_slash_eq_of_mem_Gamma1 B hmN n0 hγ]
              have hWsl : ((W.F : ℍ → ℂ) ∣[(w : ℤ)] γ) = W.F := by
                rw [_root_.ModularForm.SL_slash]
                exact W.F.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ)
              rw [hWsl]
      filter_upwards [hd_ev_nz τ, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)]
        with u hunz _
      exact mul_right_cancel₀ hunz ((congrFun hprod (ofComplex u)).trans (hG_mul (ofComplex u)).symm)
  have hG_wf12 : IsWeakForm (_root_.CongruenceSubgroup.Gamma N) ((12 * w : ℕ) : ℤ) (G_fun ^ 12) := by
    rw [hG_pow12]
    change IsWeakForm (_root_.CongruenceSubgroup.Gamma N) (((12 * w : ℕ) : ℤ))
      (finiteChartFun B hmN rFin * fun τ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ))
    simpa [Nat.cast_mul] using
      (finiteChartFun_isWeakForm B hmN rFin).mul ((isWeakForm_discriminant_zpow (w : ℤ)).mono le_top)
  let C := mkCuspLocalLiftBridge B hmN
  have hpow_sl (n : ℕ) (g : SL(2, ℤ)) : (G_fun ∣[(w : ℤ)] g) ^ n = (G_fun ^ n) ∣[(n : ℕ) * (w : ℤ)] g := by
    induction n with
    | zero => simp [ _root_.ModularForm.SL_slash]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih,
        show ((n + 1 : ℕ) : ℤ) * (w : ℤ) = (n : ℤ) * (w : ℤ) + (w : ℤ) from by push_cast; ring,
        _root_.ModularForm.mul_slash_SL2]
  have hG_bdd : ∀ g : SL(2, ℤ), IsBoundedAtImInfty (G_fun ∣[(w : ℤ)] g) := fun g ↦ by
    apply boundedAtImInfty_of_pow_twelve
    rw [hpow_sl 12 g, show ((G_fun ^ 12) ∣[(12 : ℕ) * (w : ℤ)] g) =
      ((G_fun ^ 12) ∣[((12 * w : ℕ) : ℤ)] g) from by simp [Nat.cast_mul]]
    obtain ⟨PN, hPN⟩ := infinityChart_mem_powerSeries_rLocN B C g rInf
    have hq_nonneg : 0 ≤ (UpperHalfPlane.laurentQExpansion (_root_.CongruenceSubgroup.Gamma N).strictLevel
        ((G_fun ^ 12) ∣[((12 * w : ℕ) : ℤ)] g)).orderTop := by
      rw [CongruenceSubgroup.strictLevel_Gamma]
      have h12sl : ((G_fun ^ 12) ∣[((12 * w : ℕ) : ℤ)] g) =
          (finiteChartFun B hmN rFin ∣[(0 : ℤ)] g) *
            fun τ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ) := by
        rw [hG_pow12]
        have hDs : (fun τ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ)) ∣[(12 * (w : ℤ))] g =
            fun τ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ) :=
          (isWeakForm_discriminant_zpow (w : ℤ)).slash_eq g (Subgroup.mem_top g)
        have hm := _root_.ModularForm.mul_slash_SL2 0 (12 * (w : ℤ)) g
          (finiteChartFun B hmN rFin) (fun τ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ))
        rw [show (0 : ℤ) + 12 * (w : ℤ) = ((12 * w : ℕ) : ℤ) from by push_cast; ring, hDs] at hm
        exact hm
      have hanaD : AnalyticAt ℂ (cuspFunction N _root_.ModularForm.discriminant) 0 :=
        ModularFormClass.analyticAt_cuspFunction_zero _root_.CuspForm.discriminant
          (Nat.cast_pos.mpr (NeZero.pos N)) (by rw [Subgroup.strictPeriods_SL2Z]; exact ⟨N, by simp⟩)
      have hDw : (fun τ : ℍ ↦ _root_.ModularForm.discriminant τ ^ (w : ℤ)) =
          ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ w) := by ext τ; simp
      have hmR : _root_.MeromorphicAt (cuspFunction N (finiteChartFun B hmN rFin ∣[(0 : ℤ)] g)) 0 := by
        have := (finiteChartFun_isWeakForm B hmN rFin).meromorphicAt_cuspFunction_slash g
        rwa [CongruenceSubgroup.strictLevel_Gamma] at this
      have hmD : _root_.MeromorphicAt (cuspFunction N ((_root_.ModularForm.discriminant : ℍ → ℂ) ^ w)) 0 :=
        TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_pow hanaD.meromorphicAt w
      rw [h12sl, hDw, UpperHalfPlane.laurentQExpansion_mul hmR hmD,
        UpperHalfPlane.laurentQExpansion_pow hanaD.meromorphicAt w,
        UpperHalfPlane.laurentQExpansion_of_analyticAt hanaD]
      have hR_eq : UpperHalfPlane.laurentQExpansion N (finiteChartFun B hmN rFin ∣[(0 : ℤ)] g) =
          (cuspLOneKFracHom C g rFin.1).1 := by
        change UpperHalfPlane.laurentQExpansion N ((fun τ' ↦ (rFin.1.1.1 :
            MeromorphicFunction _).finitePart (ofQuotient (Quotient.mk _ τ'))) ∣[(0 : ℤ)] g) =
          Subgroup.CompactifiedQuotient.laurentQExpansion (cuspDatumInftyGamma N)
            ((unop (modularFunctionFieldActionZMod N
              (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) g)) rFin.1.1 :
              modularFunctionField N) : MeromorphicFunction _)
        rw [TauCeti.finitePart_ofQuotient_slash_zero, coe_unop_modularFunctionFieldActionZMod_apply,
          modularFunctionActionZMod_map, TauCeti.laurentQExpansion_cuspDatumInftyGamma]
      have hrFinInf : rFin.1 = rInf.1 * (jUnit hmN : LOneK N m hmN) ^ w := by
        have h1 : x.1 ^ 12 * W.aFin.1 = x.1 ^ 12 * (W.aInf.1 * (jUnit hmN : LOneK N m hmN) ^ w) := by
          rw [wRelFinInf W]
        have h2 : rFin.1 = x.1 ^ 12 * W.aInf.1 * (jUnit hmN : LOneK N m hmN) ^ w := by
          rw [← hrFin, h1]; ring
        rw [h2, hrInf]
      rw [hR_eq, hrFinInf, map_mul, map_pow, Subfield.coe_mul, SubmonoidClass.coe_pow,
        mul_assoc, ← mul_pow, cuspLOneKFracHom_jUnit_mul_discriminant B C g, ← hPN]
      let P_tot : PowerSeries ℂ := PN.map C.rNToComplex *
        (PowerSeries.expand N (NeZero.ne N)
          (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
            _root_.ModularForm 𝒮ℒ 12))) ^ w
      have hexp_eq : LaurentSeries.expand ℂ (⟨N, NeZero.pos N⟩ : ℕ+)
            (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
              _root_.ModularForm 𝒮ℒ 12) : LaurentSeries ℂ) =
          (PowerSeries.expand N (NeZero.ne N)
            (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
              _root_.ModularForm 𝒮ℒ 12)) : LaurentSeries ℂ) :=
        LaurentSeries.expand_coe (⟨N, NeZero.pos N⟩ : ℕ+) _
      have hP_eq : laurentSeriesOfRN C PN * (LaurentSeries.expand ℂ (⟨N, NeZero.pos N⟩ : ℕ+)
            (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
              _root_.ModularForm 𝒮ℒ 12) :
              LaurentSeries ℂ)) ^ w =
          (P_tot : LaurentSeries ℂ) := by
        erw [hexp_eq]
        change (HahnSeries.ofPowerSeries ℤ ℂ (PN.map C.rNToComplex)) *
            (HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.expand N (NeZero.ne N)
              (UpperHalfPlane.qExpansion 1 (_root_.ModularForm.E₄.pow 3 :
                _root_.ModularForm 𝒮ℒ 12)))) ^ w =
          HahnSeries.ofPowerSeries ℤ ℂ P_tot
        dsimp only [P_tot]
        rw [map_mul, map_pow]
      rw [hP_eq, PowerSeries.orderTop_coe P_tot]
      cases P_tot.order <;> simp
    rw [IsBoundedAtImInfty, Filter.BoundedAtFilter, Asymptotics.isBigO_iff]
    refine ⟨‖(UpperHalfPlane.laurentQExpansion (_root_.CongruenceSubgroup.Gamma N).strictLevel
        ((G_fun ^ 12) ∣[((12 * w : ℕ) : ℤ)] g)).coeff 0‖ + 1,
      Filter.Eventually.mono (Metric.tendsto_nhds.mp
        (hG_wf12.tendsto_slash_atImInfty g hq_nonneg).norm 1 one_pos) fun τ hτ ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hτ
    simpa only [Pi.pow_apply, Pi.one_apply, Real.norm_eq_abs, norm_one, abs_one, mul_one] using
      (by linarith : ‖((G_fun ^ 12) ∣[((12 * w : ℕ) : ℤ)] g) τ‖ ≤ _)
  refine ⟨{ toFun := G_fun
            slash_action_eq' := by rintro _ ⟨γ, hγ, rfl⟩; exact hG_slash γ hγ
            holo' := hG_holo
            bdd_at_cusps' := fun {c} hc ↦ (OnePoint.isBoundedAt_iff_forall_SL2Z
              ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)).mpr fun g _ ↦ hG_bdd g }, ?_⟩
  intro n d _ hxd τ
  have hprod : G_fun * finiteChartFun B hmN d = finiteChartFun B hmN n * W.F :=
    complex_fun_ext_of_nhdsNE (hG_holo.mul (finiteChartFun_isWeakForm B hmN d).mdifferentiable)
      ((finiteChartFun_isWeakForm B hmN n).mdifferentiable.mul W.F.holo') fun τ' ↦ by
      filter_upwards [hd_ev_nz τ', nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ'.im_pos)]
        with u hunz huU
      have hn_rel : n.1 * d0.1 = n0.1 * d.1 := by
        calc n.1 * d0.1 = (x.1 * d.1) * d0.1 := by rw [hxd]
          _ = (x.1 * d0.1) * d.1 := by ring
          _ = n0.1 * d.1 := by rw [hx_mul0]
      have hn_fun := congrArg (fun z : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN) ↦
        finiteChartFun B hmN z (ofComplex u)) (Subtype.ext hn_rel : n * d0 = n0 * d)
      rw [finiteChartFun_mul, finiteChartFun_mul] at hn_fun
      have hG0 := hG_mul ⟨u, huU⟩
      simp only [Function.comp_apply, Pi.mul_apply, dC, ofComplex_apply_of_im_pos huU] at hunz hn_fun ⊢
      apply mul_right_cancel₀ hunz
      calc G_fun ⟨u, huU⟩ * finiteChartFun B hmN d ⟨u, huU⟩ *
            finiteChartFun B hmN d0 ⟨u, huU⟩
          = (G_fun ⟨u, huU⟩ * finiteChartFun B hmN d0 ⟨u, huU⟩) *
              finiteChartFun B hmN d ⟨u, huU⟩ := by ring
        _ = (finiteChartFun B hmN n0 ⟨u, huU⟩ * W.F ⟨u, huU⟩) *
              finiteChartFun B hmN d ⟨u, huU⟩ := by rw [hG0]
        _ = (finiteChartFun B hmN n0 ⟨u, huU⟩ * finiteChartFun B hmN d ⟨u, huU⟩) *
              W.F ⟨u, huU⟩ := by ring
        _ = (finiteChartFun B hmN n ⟨u, huU⟩ * finiteChartFun B hmN d0 ⟨u, huU⟩) *
              W.F ⟨u, huU⟩ := by rw [hn_fun]
        _ = finiteChartFun B hmN n ⟨u, huU⟩ * W.F ⟨u, huU⟩ *
              finiteChartFun B hmN d0 ⟨u, huU⟩ := by ring
  exact congrFun hprod τ

end Root12Existence

end Lib.HilbertModularForms.Silliman.DegreeOne
