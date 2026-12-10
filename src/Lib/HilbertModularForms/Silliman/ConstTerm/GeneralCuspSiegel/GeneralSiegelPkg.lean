module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenNoether
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenSiegelBuild
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenAbSep
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartLift
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenTorsSep
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChartQExpInj
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.GammaCoreIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartBuildAux
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination

/-!
# General-Cusp `SiegelChartComplexData` Package with Exact Stabilizer Characterization (`GeneralSiegelPkg`)

Defines `GenFormalChartSiegelPkg U 𝔫 o D C φ` for any general `p`-unramified cusp chart `D` equipped
with `C : GenOrbitChartCompat U 𝔫 o D`, carrying the exact forward/backward characterization of
`Γ_stab` on `orbitK1Closure (muLine P 𝔫)` points, scalar-unit membership, and nonvanishing cleared
denominators, and proves `exists_genFormalChartSiegelPkg`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing MvPolynomial
  NumberField NumberField.InfinitePlace Over Topology TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge New New.PointFn
open scoped Matrix nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section GenPkg

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **Main General-Cusp Siegel Package Existence Theorem**: for any general `p`-unramified cusp
chart `D` on `yOrbUnr U 𝔫 o` with `C : GenOrbitChartCompat U 𝔫 o D`, constructs a
`GenFormalChartSiegelPkg U 𝔫 o D C φ`. -/
theorem exists_genFormalChartSiegelPkg (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    Nonempty (GenFormalChartSiegelPkg U 𝔫 o D C φ) := by
  classical
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  have hφ' : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := (extendsιO_iff U φ).mp hφ
  let c₀ := orbitBaseClass 𝔫 o
  let B := ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)
  obtain ⟨hdom, hint, hft⟩ := chartB_instances_base U hg 𝔫 o D φ
  let _ : IsDomain B := hdom
  let _ : Algebra.FiniteType ℂ B := hft
  obtain ⟨M_core, -, hcore⟩ := exists_gammaCore_ideal U 𝔫 c₀ c₀
    (fun k ↦ E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q))
    (fun k ↦ (C.cp.hγ'_pu k).1) 1
  obtain ⟨M_norm, M_sub, hsub_norm, hnorm_core⟩ :=
    exists_gammaPrincipal_sandwich P c₀ C.hg_pos M_core
  obtain ⟨mf⟩ := exists_orbitK1ModFormData hg U 𝔫 c₀ C.td.qd.ch C.cp M_core c₀ hcore
  obtain ⟨E_S0, E_Fn0, hES0_ne, hEFn0_ne, hE0_conv, hE0_mod⟩ :=
    gen_exists_pos_weight_theta_form hg U 𝔫 c₀ c₀ C.cp C.td.qd.ch M_core hcore
  obtain ⟨abc⟩ := exists_augBaseCoords hg (U.G.X c₀) M_sub
  have hqExpB_alg (c : ℂ) : chartQSeriesHomℂ D φ (algebraMap ℂ B c) = FormalQSeries.constHom c :=
    congrArg (fun x ↦ x.1.1) (chartQExpℂ_algebraMap D φ c)
  have hqExpB_inj : Function.Injective (chartQSeriesHomℂ D φ) := fun _ _ hab ↦
    chartQExpℂ_injective D φ D.genericChartHom_injective (Subtype.ext (Subtype.ext hab))
  let tb₀ := mkThetaRatioBData P D.M_hi M_core c₀ B (chartQSeriesHomℂ D φ) hqExpB_alg
    (gen_chartQExpℂ_mem_modFracSubfield U 𝔫 o D C mf φ hφ')
    1 one_pos (formalQSeriesOfLe C.hM_le ℂ E_S0) E_Fn0
    (fun h0 ↦ hES0_ne (formalQSeriesOfLe_inj C.hM_le ℂ (h0.trans (map_zero _).symm)))
    hEFn0_ne (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le hE0_conv) hE0_mod
  let ι_ab := OrbitΩ U.G (orbitClass 𝔫 c₀ 1) → OrbitT U.G (orbitClass 𝔫 c₀ 1)
  let ab_S : FormalQSeries F D.M_hi ℂ :=
    ∏ fg : ι_ab, formalQSeriesOfLe C.hM_le ℂ (mf.denS (.ab (1, 1) fg))
  let ab_Fn : HilbertHalfSpace F → ℂ := fun τ ↦ ∏ fg : ι_ab, mf.denFn (.ab (1, 1) fg) τ
  have hab_Sne : ab_S ≠ 0 := Finset.prod_ne_zero_iff.mpr fun fg _ h0 ↦
    mf.hdenS_ne (.ab (1, 1) fg) (formalQSeriesOfLe_inj C.hM_le ℂ (h0.trans (map_zero _).symm))
  have hab_ne : ab_Fn ≠ 0 :=
    (isHolomorphic_prod_ne_zero Finset.univ (fun fg : ι_ab ↦ mf.denFn (.ab (1, 1) fg))
      (fun fg _ ↦ (mf.hden_mod (.ab (1, 1) fg)).1) (fun fg _ ↦ mf.hden_ne (.ab (1, 1) fg))).2
  have hab_conv : IsConvergentQSeries ab_S ab_Fn :=
    isConvergentQSeries_prod_finset Finset.univ _ _ fun fg _ ↦
      OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv (.ab (1, 1) fg))
  have hab_mod := cmf_finset_prod M_core c₀ (Finset.univ : Finset ι_ab)
    (fun fg ↦ mf.weightMult (.ab (1, 1) fg)) (fun fg ↦ mf.denFn (.ab (1, 1) fg))
    (fun fg _ ↦ mf.hden_mod (.ab (1, 1) fg))
  let tb := tb₀.mulDen hab_Sne hab_ne hab_conv hab_mod
  have hΔ_ab (τ) (hτ : tb.Δ₀_Fn τ ≠ 0) (fg : ι_ab) : mf.denFn (.ab (1, 1) fg) τ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hτ) fg (Finset.mem_univ fg)
  choose b_num b_den hb_den_ne hcleared using
    fun idx : OrbitK1GenIdx U.G 𝔫 c₀ ↦ gen_orbitK1Gen_exists_b_num_den U 𝔫 o D C mf φ hφ' idx
  have hmf_ratio_eq (idx : OrbitK1GenIdx U.G 𝔫 c₀) {τ₁ τ₂} (h₁ : tb.Δ₀_Fn τ₁ ≠ 0)
      (h₂ : tb.Δ₀_Fn τ₂ ≠ 0) (hb₁ : tb.η₀ τ₁ h₁ (b_den idx) ≠ 0)
      (hd₁ : mf.denFn idx τ₁ ≠ 0) (hd₂ : mf.denFn idx τ₂ ≠ 0)
      (hη : tb.η₀ τ₁ h₁ = tb.η₀ τ₂ h₂) :
      mf.numFn idx τ₁ / mf.denFn idx τ₁ = mf.numFn idx τ₂ / mf.denFn idx τ₂ := by
    have he1 := cleared_ratio_eval_eq hqExpB_alg tb
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hnum_conv idx))
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv idx))
      (hcleared idx) h₁
    have he2 := cleared_ratio_eval_eq hqExpB_alg tb
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hnum_conv idx))
      (OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv idx))
      (hcleared idx) h₂
    have hb₂ : tb.η₀ τ₂ h₂ (b_den idx) ≠ 0 := by rwa [← hη]
    have hr1 : mf.numFn idx τ₁ / mf.denFn idx τ₁ =
        tb.η₀ τ₁ h₁ (b_num idx) / tb.η₀ τ₁ h₁ (b_den idx) :=
      (div_eq_div_iff hd₁ hb₁).mpr (by linear_combination -he1)
    have hr2 : mf.numFn idx τ₂ / mf.denFn idx τ₂ =
        tb.η₀ τ₂ h₂ (b_num idx) / tb.η₀ τ₂ h₂ (b_den idx) :=
      (div_eq_div_iff hd₂ hb₂).mpr (by linear_combination -he2)
    rw [hr1, hr2, hη]
  have hsep_G1 : ∀ τ₁ τ₂ (h₁ : tb.Δ₀_Fn τ₁ ≠ 0) (h₂ : tb.Δ₀_Fn τ₂ ≠ 0),
      (∀ fg : ι_ab, tb.η₀ τ₁ h₁ (b_den (.ab (1, 1) fg)) ≠ 0) →
      tb.η₀ τ₁ h₁ = tb.η₀ τ₂ h₂ →
      ∃ γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj C.g_q).toMonoidHom, γ • τ₁ = τ₂ :=
    fun τ₁ τ₂ h₁ h₂ hb₁ hη ↦
      gen_exists_conj_gammaPrincipal_one_of_ab_ratios_eq U 𝔫 c₀ C.hg_pos mf
        (hΔ_ab τ₁ h₁) (hΔ_ab τ₂ h₂) fun fg ↦
          hmf_ratio_eq (.ab (1, 1) fg) h₁ h₂ (hb₁ fg) (hΔ_ab τ₁ h₁ fg) (hΔ_ab τ₂ h₂ fg) hη
  obtain ⟨nb⟩ := exists_noetherBData_gen B (chartQSeriesHomℂ D φ) hqExpB_inj hqExpB_alg tb
    (fun fg : ι_ab ↦ b_den (.ab (1, 1) fg)) (fun fg ↦ hb_den_ne (.ab (1, 1) fg))
    fun τ₁ τ₂ h₁ h₂ hb₁ hk ↦ by
      have hη := eta0_eq_of_gen_eq tb h₁ h₂ fun k ↦ by
        rw [← tb.hη₀_gen τ₁ h₁ k, ← tb.hη₀_gen τ₂ h₂ k]; exact hk k
      obtain ⟨γ, -, hγτ⟩ := hsep_G1 τ₁ τ₂ h₁ h₂ hb₁ hη; exact ⟨γ, hγτ⟩
  obtain ⟨Γ_stab, S, hsub_stab, hstab_G1, hstab_iff, -, hS_η, hη_inv⟩ :=
    exists_siegelChartComplexData_conj hg C.hg_pos hsub_norm hnorm_core abc hqExpB_inj hqExpB_alg
      tb nb (fun fg : ι_ab ↦ b_den (.ab (1, 1) fg)) (fun fg ↦ hb_den_ne (.ab (1, 1) fg)) hsep_G1
  have hG1_pos : ∀ {γ}, γ ∈ (GammaPrincipal P 1 c₀).comap (MulAut.conj C.g_q).toMonoidHom →
      γ ∈ GL2Plus F := fun {γ} hγ ↦ by
    have h1 := mul_mem (mul_mem (Subgroup.inv_mem _ C.hg_pos) hγ.1) C.hg_pos
    change C.g_q⁻¹ * (C.g_q * γ * C.g_q⁻¹) * C.g_q ∈ GL2Plus F at h1
    rwa [show C.g_q⁻¹ * (C.g_q * γ * C.g_q⁻¹) * C.g_q = γ by group] at h1
  refine ⟨⟨hdom, hint, hft, Γ_stab, S, ⟨M_sub, hsub_stab⟩, hstab_G1,
    fun b ↦ ?_, hη_inv, fun u ↦ ?_, fun γ hγ w₀ ↦ ?_, fun γ hγ1 hfix ↦ ?_⟩⟩
  · -- `hqExp_cleared` with `fD_b z ≠ 0` when `S.Δ z ≠ 0`
    obtain ⟨Q, hQ, hQev⟩ := tb.hη₀_poly b
    refine ⟨homogEval FormalQSeries.constHom Q.totalDegree tb.Δ₀_S tb.N'_S Q,
      tb.Δ₀_S ^ Q.totalDegree,
      fun τ ↦ homogEval (RingHom.id ℂ) Q.totalDegree (tb.Δ₀_Fn τ) (fun k ↦ tb.N'_Fn k τ) Q,
      fun τ ↦ tb.Δ₀_Fn τ ^ Q.totalDegree, pow_ne_zero _ tb.hΔ₀_Sne,
      isConvergentQSeries_homogEval_constHom Q.totalDegree tb.hΔ₀_conv tb.hN'_conv Q,
      isConvergentQSeries_pow tb.hΔ₀_conv _,
      by rw [← hQ]; exact cleared_aeval_eq_homogEval hqExpB_alg tb.hqExp_gen Q,
      fun z hz ↦ pow_ne_zero _ (hS_η z hz).1,
      fun z hz ↦ by
        obtain ⟨hz₀, hηz⟩ := hS_η z hz
        dsimp only; rw [hηz, hQev z hz₀]
        exact homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hz₀ (fun k ↦ tb.N'_Fn k z) le_rfl⟩
  · -- `hscalar_unit_mem`
    refine (hstab_iff (scalarUnitGL u)).mpr ⟨?_, fun k τ ↦ by rw [scalarUnitGL, scalarGLF_smul]⟩
    change C.g_q * scalarUnitGL u * C.g_q⁻¹ ∈ GammaPrincipal P 1 c₀
    rw [scalarUnitGL, ← scalarGLF_mul_comm, mul_assoc, mul_inv_cancel, mul_one]
    exact scalarUnitGL_mem_gammaPrincipal_one P c₀ u
  · -- `hstab_fwd`
    have hγ_pos : γ ∈ GL2Plus F := hG1_pos (hstab_G1 hγ)
    have hγ_rat := ((hstab_iff γ).mp hγ).2
    let _ : Fintype (OrbitK1GenIdx U.G 𝔫 c₀) := @Fintype.ofFinite _ (finite_orbitK1GenIdx U.G 𝔫 c₀)
    choose Q_d hQ_d hQ_ev using fun idx ↦ tb.hη₀_poly (b_den idx)
    let f_idx (idx : OrbitK1GenIdx U.G 𝔫 c₀) (τ : HilbertHalfSpace F) : ℂ :=
      mf.denFn idx τ * mf.denFn idx (γ • τ) *
        homogEval (RingHom.id ℂ) (Q_d idx).totalDegree (tb.Δ₀_Fn τ) (fun k ↦ tb.N'_Fn k τ) (Q_d idx)
    have hcomp_ne {f : HilbertHalfSpace F → ℂ} (hf : f ≠ 0) : (fun τ ↦ f (γ • τ)) ≠ 0 :=
      fun h0 ↦ hf (funext fun τ ↦ by
        have := congrFun h0 (γ⁻¹ • τ); simpa [← gl2_mul_smul] using this)
    have hf_hol (idx) : IsHolomorphic (f_idx idx) :=
      ((mf.hden_mod idx).1.mul (isHolomorphic_comp_smul hγ_pos (mf.hden_mod idx).1)).mul
        (isHolomorphic_homogEval _ tb.hΔ₀_mod.1 (fun k ↦ (tb.hN'_mod k).1) (Q_d idx))
    have hf_ne (idx) : f_idx idx ≠ 0 := by
      have hh_ne : (fun τ ↦ homogEval (RingHom.id ℂ) (Q_d idx).totalDegree
          (tb.Δ₀_Fn τ) (fun k ↦ tb.N'_Fn k τ) (Q_d idx)) ≠ 0 := by
        refine fn_ne_zero_of_series_ne_zero
          (isConvergentQSeries_homogEval_constHom _ tb.hΔ₀_conv tb.hN'_conv (Q_d idx)) ?_
        rw [← cleared_aeval_eq_homogEval hqExpB_alg tb.hqExp_gen (Q_d idx), hQ_d idx]
        exact mul_ne_zero (pow_ne_zero _ tb.hΔ₀_Sne)
          ((map_ne_zero_iff _ hqExpB_inj).mpr (hb_den_ne idx))
      have h12_hol := (mf.hden_mod idx).1.mul (isHolomorphic_comp_smul hγ_pos (mf.hden_mod idx).1)
      have h12_ne : (fun τ ↦ mf.denFn idx τ * mf.denFn idx (γ • τ)) ≠ 0 := fun h0 ↦
        (mul_eq_zero_of_isHolomorphic (mf.hden_mod idx).1
          (isHolomorphic_comp_smul hγ_pos (mf.hden_mod idx).1) (congrFun h0)).elim
          (mf.hden_ne idx) (hcomp_ne (mf.hden_ne idx))
      exact fun h0 ↦ (mul_eq_zero_of_isHolomorphic h12_hol
        (isHolomorphic_homogEval _ tb.hΔ₀_mod.1 (fun k ↦ (tb.hN'_mod k).1) (Q_d idx))
        (congrFun h0)).elim h12_ne hh_ne
    obtain ⟨hP_hol, hP_ne⟩ := isHolomorphic_prod_ne_zero Finset.univ f_idx
      (fun idx _ ↦ hf_hol idx) (fun idx _ ↦ hf_ne idx)
    let F_tot (τ : HilbertHalfSpace F) : ℂ := tb.Δ₀_Fn τ * tb.Δ₀_Fn (γ • τ) * ∏ idx, f_idx idx τ
    have hF12_hol := tb.hΔ₀_mod.1.mul (isHolomorphic_comp_smul hγ_pos tb.hΔ₀_mod.1)
    have hF12_ne : (fun τ ↦ tb.Δ₀_Fn τ * tb.Δ₀_Fn (γ • τ)) ≠ 0 := fun h0 ↦
      (mul_eq_zero_of_isHolomorphic tb.hΔ₀_mod.1 (isHolomorphic_comp_smul hγ_pos tb.hΔ₀_mod.1)
        (congrFun h0)).elim tb.hΔ₀_ne (hcomp_ne tb.hΔ₀_ne)
    have hF_hol : IsHolomorphic F_tot := hF12_hol.mul hP_hol
    have hF_ne : F_tot ≠ 0 := fun h0 ↦
      (mul_eq_zero_of_isHolomorphic hF12_hol hP_hol (congrFun h0)).elim hF12_ne hP_ne
    let U_open : Set (InfinitePlace F → ℂ) :=
      halfSpaceSet F ∩ (fun z ↦ F_tot (fun w ↦ UpperHalfPlane.ofComplex (z w))) ⁻¹' {c | c ≠ 0}
    have hU_open : IsOpen U_open :=
      hF_hol.continuousOn.isOpen_inter_preimage isOpen_halfSpaceSet isOpen_ne
    have hU_ne : U_open.Nonempty := by
      obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hF_ne
      refine ⟨fun w ↦ (z₀ w : ℂ), fun w ↦ (z₀ w).im_pos, ?_⟩
      change F_tot (fun w ↦ UpperHalfPlane.ofComplex (z₀ w : ℂ)) ≠ 0
      rwa [show (fun w ↦ UpperHalfPlane.ofComplex (z₀ w : ℂ)) = z₀ from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (z₀ w).im_pos]
    obtain ⟨τ₀, ⟨-, hFτ₀⟩, hτ₀_tr⟩ := exists_transcendental_in_open w₀ hU_open (fun _ h ↦ h.1) hU_ne
    have hFτ₀' : F_tot τ₀ ≠ 0 := by
      have := hFτ₀; change F_tot (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) ≠ 0 at this
      rwa [show (fun w ↦ UpperHalfPlane.ofComplex (τ₀ w : ℂ)) = τ₀ from
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos] at this
    have hΔ1 : tb.Δ₀_Fn τ₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hFτ₀')
    have hΔ2 : tb.Δ₀_Fn (γ • τ₀) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hFτ₀')
    have hprod_ne := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hFτ₀')
    have hη_eq : tb.η₀ τ₀ hΔ1 = tb.η₀ (γ • τ₀) hΔ2 :=
      eta0_eq_of_gen_eq tb hΔ1 hΔ2 fun k ↦
        (div_eq_div_iff hΔ1 hΔ2).mpr (hγ_rat k τ₀).symm
    have hidx_eq (idx) : mf.denFn idx τ₀ ≠ 0 ∧ mf.denFn idx (γ • τ₀) ≠ 0 ∧
        mf.numFn idx (γ • τ₀) / mf.denFn idx (γ • τ₀) = mf.numFn idx τ₀ / mf.denFn idx τ₀ := by
      have hi := hprod_ne idx (Finset.mem_univ idx)
      have hd1 := left_ne_zero_of_mul (left_ne_zero_of_mul hi)
      have hd2 := right_ne_zero_of_mul (left_ne_zero_of_mul hi)
      have hh := right_ne_zero_of_mul hi
      rw [homogEval_eq_pow_mul_eval₂ (RingHom.id ℂ) hΔ1 (fun k ↦ tb.N'_Fn k τ₀) le_rfl] at hh
      have hb1 : tb.η₀ τ₀ hΔ1 (b_den idx) ≠ 0 := by
        rw [hQ_ev idx τ₀ hΔ1]; exact right_ne_zero_of_mul hh
      exact ⟨hd1, hd2, (hmf_ratio_eq idx hΔ1 hΔ2 hb1 hd1 hd2 hη_eq).symm⟩
    refine ⟨τ₀, hτ₀_tr, fun k ↦ ?_⟩
    have hηk := gen_etaU_eq_of_ab_ratios_eq U 𝔫 c₀ C.hg_pos mf k
      (fun fg ↦ (hidx_eq (.ab k fg)).2.1) (fun fg ↦ (hidx_eq (.ab k fg)).1)
      (fun fg ↦ (hidx_eq (.ab k fg)).2.2)
    exact ⟨hηk, fun t ↦ gen_tors_eq_of_tors_ratios_eq U 𝔫 c₀ C.hg_pos mf k t hηk
      (fun s ↦ (hidx_eq (.tors k t s)).2.1) (fun s ↦ (hidx_eq (.tors k t s)).1)
      (fun s ↦ (hidx_eq (.tors k t s)).2.2)⟩
  · -- `hstab_bwd`
    have hγ_pos : γ ∈ GL2Plus F := hG1_pos hγ1
    refine (hstab_iff γ).mpr ⟨hγ1, fun k τ ↦ ?_⟩
    have hmem_k : algebraMap (FormalQSeries F D.M_hi ℂ) _ (chartQExpℂ D φ (tb.x_gen k)).1.1 ∈
        invRatioSubfield D.M_hi γ :=
      gen_chartQExpℂ_mem_subfield U 𝔫 o D C mf φ hφ' (invRatioSubfield D.M_hi γ)
        (constHom_mem_invRatioSubfield D.M_hi γ)
        (fun idx ↦ ⟨formalQSeriesOfLe C.hM_le ℂ (mf.numS idx),
          formalQSeriesOfLe C.hM_le ℂ (mf.denS idx), mf.numFn idx, mf.denFn idx,
          fun h0 ↦ mf.hdenS_ne idx (formalQSeriesOfLe_inj C.hM_le ℂ (h0.trans (map_zero _).symm)),
          mf.hden_ne idx, (mf.hnum_mod idx).1, (mf.hden_mod idx).1,
          OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hnum_conv idx),
          OrbitQExp.isConvergentQSeries_formalQSeriesOfLe C.hM_le (mf.hden_conv idx),
          mf_ratio_inv_of_fixesOrbitMuAt U 𝔫 c₀ C.hg_pos mf hγ_pos hfix idx, rfl⟩)
        (tb.x_gen k)
    let FQ := FractionRing (FormalQSeries F D.M_hi ℂ)
    have hdiv_eq : algebraMap (FormalQSeries F D.M_hi ℂ) FQ (tb.N'_S k) /
        algebraMap (FormalQSeries F D.M_hi ℂ) FQ tb.Δ₀_S =
        algebraMap (FormalQSeries F D.M_hi ℂ) FQ (chartQExpℂ D φ (tb.x_gen k)).1.1 := by
      have hd : algebraMap (FormalQSeries F D.M_hi ℂ) FQ tb.Δ₀_S ≠ 0 :=
        (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr tb.hΔ₀_Sne
      exact (div_eq_iff hd).mpr (by rw [← map_mul]; exact congrArg _ (tb.hqExp_gen k).symm)
    exact ratio_inv_of_mem_invRatioSubfield hγ_pos tb.hΔ₀_Sne (tb.hN'_mod k).1 tb.hΔ₀_mod.1
      (tb.hN'_conv k) tb.hΔ₀_conv (hdiv_eq.symm ▸ hmem_k) τ

end GenPkg

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
