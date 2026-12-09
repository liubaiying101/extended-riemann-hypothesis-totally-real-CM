module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ExactStabAndBundle
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabMinorAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenAbSep
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMExactStabFwd
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithmetic
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.StabRMHodgeBwd
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Borel Stabilizer Invariance of `X.ηU` and `rmSlash1MinorFn` (`StabBorelInv`)

For a general-cusp Siegel package `pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ` and any orbit factor
`k`:
1. `stab_unit_borel_inv`: under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, every `u ∈ stabUnitGroup pkg.Γ_stab`
   admits `u_k : (𝓞 F)ˣ` with `u_k ^ 2 = u`, `Algebra.norm ℤ (u_k : 𝓞 F) = 1`, and invariance of
   `X.ηU (γ' • ·)` and `rmSlash1MinorFn γ' m` under `σ = diagGLF u_k u_k⁻¹`.
2. `stab_unip_borel_inv`: every unipotent `γ ∈ pkg.Γ_stab` yields invariance of `X.ηU (γ' • ·)` and
   `rmSlash1MinorFn γ' m` under `E12 (γ 0 1 / γ 1 1)`.
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsLocalRing NumberField NumberField.InfinitePlace TauCeti
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section BorelInv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- For `u ∈ stabUnitGroup pkg.Γ_stab` under `hsqf`, extracts `u_k : (𝓞 F)ˣ` with `u_k ^ 2 = u`,
`Algebra.norm ℤ (u_k : 𝓞 F) = 1`, and invariance of `X.ηU (γ' • ·)` and `rmSlash1MinorFn` under
`σ = diagGLF u_k u_k⁻¹`. -/
theorem stab_unit_borel_inv {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {u : (𝓞 F)ˣ} (hu_mem : u ∈ stabUnitGroup pkg.Γ_stab) :
    let c₀ := orbitBaseClass 𝔫 o; let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q)
    ∃ u_k : (𝓞 F)ˣ, u_k ^ 2 = u ∧ Algebra.norm ℤ (u_k : 𝓞 F) = 1 ∧
      let σ := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k)
        (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k⁻¹)
      σ ∈ BorelPlus F ∧
      (∀ τ, (U.G.X c_k).ηU (γ' • (σ • τ)) = (U.G.X c_k).ηU (γ' • τ)) ∧
      (∀ m τ,
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0 ≠ 0 →
        rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • (σ • τ)) 0 0 ≠ 0 →
        rmSlash1MinorFn U.G c_k γ' m (σ • τ) = rmSlash1MinorFn U.G c_k γ' m τ) := by
  intro c₀ c_k γ'
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  obtain ⟨γ_u, hγ_u, h10, hrat⟩ := hu_mem
  obtain ⟨v, hv_rat, hdiag_mem⟩ := split_upper_tri_mem_stab hsqf pkg hγ_u h10
  have huv : u = v ^ 2 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
    simpa [Units.val_pow_eq_pow_val, map_pow] using hrat.symm.trans hv_rat
  let Dv := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v)
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)
  let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q
  have hh_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) C.hg_pos
  have hβ_gp : h_k * Dv * h_k⁻¹ ∈ GammaPrincipal P 1 c_k := by
    rw [show h_k * Dv * h_k⁻¹ = orbitElem U.G 𝔫 c₀ k.1 k.2 * (C.g_q * Dv * C.g_q⁻¹) *
        (orbitElem U.G 𝔫 c₀ k.1 k.2)⁻¹ by dsimp only [h_k]; group]
    exact (orbitElem_conj_mem_gammaPrincipal_one_iff U.G 𝔫 c₀ k _).mpr (pkg.hle_one hdiag_mem)
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨τ₀, hτ₀, hfix⟩ := pkg.hstab_fwd Dv hdiag_mem w₀
  have hsm₀ : (h_k * Dv * h_k⁻¹) • (h_k • τ₀) = h_k • (Dv • τ₀) := by
    simp only [← gl2_mul_smul]; congr 1; group
  obtain ⟨r_k, hr_det, hdet_β', hgp_β', htr0, htr1, -⟩ :=
    rm_stab_congruences_of_etaU_eq P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (by have := U.G.hr3 c_k; omega) (U.G.i c_k) (U.G.X c_k) w₀ hβ_gp
      (not_isAlgebraic_smul w₀ hh_pos hτ₀) (by rw [hsm₀]; exact (hfix k).1)
  have hrk_sq : r_k ^ 2 = 1 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
    have hd : ((h_k * Dv * h_k⁻¹).det : F) = 1 := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]; simp [Dv, diagGLF]
    simpa [Units.val_pow_eq_pow_val, map_pow] using hr_det.symm.trans hd
  have hrk_inv : r_k⁻¹ = r_k := inv_eq_of_mul_eq_one_right (by simpa [sq] using hrk_sq)
  let u_k : (𝓞 F)ˣ := r_k⁻¹ * v
  have huk_sq : u_k ^ 2 = u := by
    dsimp only [u_k]; rw [mul_pow, hrk_inv, hrk_sq, one_mul, huv]
  let σ := diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k)
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom u_k⁻¹)
  have hβ'_eq : scalarUnitGL r_k⁻¹ * (h_k * Dv * h_k⁻¹) = h_k * σ * h_k⁻¹ := by
    have hsc : scalarUnitGL r_k⁻¹ * Dv = σ := Units.ext <| Matrix.ext fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [scalarUnitGL, scalarGLF_coe, Dv, σ, diagGLF, u_k, mul_inv_rev, hrk_inv,
          -algebraMap_smul, mul_comm]
    have hcomm : scalarUnitGL r_k⁻¹ * h_k = h_k * scalarUnitGL r_k⁻¹ :=
      scalarGLF_mul_comm _ h_k
    calc scalarUnitGL r_k⁻¹ * (h_k * Dv * h_k⁻¹)
        = (scalarUnitGL r_k⁻¹ * h_k) * Dv * h_k⁻¹ := by group
      _ = h_k * (scalarUnitGL r_k⁻¹ * Dv) * h_k⁻¹ := by rw [hcomm]; group
      _ = h_k * σ * h_k⁻¹ := by rw [hsc]
  have hnorm : Algebra.norm ℤ (u_k : 𝓞 F) = 1 :=
    unit_norm_eq_one_of_conj_mem_rmLevelIdeal U.G c_k h_k u_k (hβ'_eq ▸ hgp_β')
  have hσ_det : (σ.det : F) = 1 := by simp [σ, diagGLF]
  have hσ_pos : σ ∈ GL2Plus F := det_one_mem_GL2Plus hσ_det
  have hσ_bor : σ ∈ BorelPlus F := ⟨hσ_pos, by simp [σ, diagGLF]⟩
  have hβ'h : scalarUnitGL r_k⁻¹ * (h_k * Dv * h_k⁻¹) * h_k = h_k * σ := by rw [hβ'_eq]; group
  have hm_s := C.cp.hm_shift k
  have hm2 := hm_shift_mem_two_period U.G c_k hm_s
  refine ⟨u_k, huk_sq, hnorm, hσ_bor, fun τ ↦ ?_, fun m τ hθ1 hθ2 ↦ ?_⟩
  · obtain ⟨hη, -⟩ := rm_stab_etaU_and_expMap_of_trace P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (U.G.hr3 c_k) (U.G.hpad c_k) (U.G.i c_k) (U.G.isUnit_card_base c_k) (U.G.X c_k)
      hdet_β' hgp_β' htr0 htr1 (h_k • τ)
    rw [(e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos (σ • τ)).1,
      (e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos τ).1,
      ← gl2_mul_smul, ← hβ'h, gl2_mul_smul, hη]
  · have hθ1' : rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ) 0 0 ≠ 0 := by
      rwa [← e12_rmLevelThetaCoord_zero_eq U.G c_k hm2 (h_k • τ), ← gl2_mul_smul]
    have hθ2' : rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • (σ • τ)) 0 0 ≠ 0 := by
      rwa [← e12_rmLevelThetaCoord_zero_eq U.G c_k hm2 (h_k • (σ • τ)), ← gl2_mul_smul]
    rw [(e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos (σ • τ)).2 hθ2' m,
      (e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos τ).2 hθ1' m]
    let β' := scalarUnitGL r_k⁻¹ * (h_k * Dv * h_k⁻¹)
    have hβ'_pos : β' ∈ GL2Plus F := det_one_mem_GL2Plus hdet_β'
    have hsm : β' • (h_k • τ) = h_k • (σ • τ) := by rw [← gl2_mul_smul, hβ'h, gl2_mul_smul]
    obtain ⟨-, hexp⟩ := rm_stab_etaU_and_expMap_of_trace P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (U.G.hr3 c_k) (U.G.hpad c_k) (U.G.i c_k) (U.G.isUnit_card_base c_k) (U.G.X c_k)
      hdet_β' hgp_β' htr0 htr1 (h_k • τ)
    have hd := thetaRatio_det_fderiv_moebius_det_one P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (by have := U.G.hr3 c_k; omega) (U.G.i c_k) (U.G.X c_k) hdet_β' (h_k • τ) hexp
      hθ1' (hsm.symm ▸ hθ2') m
    have haut : automorphyFactor 1 h_k (σ • τ) =
        automorphyFactor 1 β' (h_k • τ) * automorphyFactor 1 h_k τ := by
      calc automorphyFactor 1 h_k (σ • τ)
          = automorphyFactor 1 h_k (σ • τ) * automorphyFactor 1 σ τ := by
            rw [automorphyFactor_one_diag_unit_inv u_k hnorm τ, mul_one]
        _ = automorphyFactor 1 (h_k * σ) τ := (automorphyFactor_one_mul hh_pos hσ_pos τ).symm
        _ = automorphyFactor 1 (β' * h_k) τ := by rw [← hβ'h]
        _ = automorphyFactor 1 β' (h_k • τ) * automorphyFactor 1 h_k τ :=
            automorphyFactor_one_mul hβ'_pos hh_pos τ
    dsimp only [rmSlash1MinorFn]; rw [haut, ← hsm]
    linear_combination automorphyFactor 1 h_k τ * (RMChartMinorCtx.rmCoordSign F : ℂ) * hd

/-- For any unipotent `γ ∈ pkg.Γ_stab` (`γ 1 0 = 0`, `γ 0 0 = γ 1 1`), `σ = E12 (γ 0 1 / γ 1 1)`
preserves `X.ηU (γ' • ·)` and `rmSlash1MinorFn` on `{θ₀ ≠ 0}`. -/
theorem stab_unip_borel_inv {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (k : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ_stab)
    (h10 : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (h00 : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 = (γ : Matrix (Fin 2) (Fin 2) F) 1 1) :
    let c₀ := orbitBaseClass 𝔫 o; let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (C.cp.m_shift k) * (orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q)
    let b := (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ : Matrix (Fin 2) (Fin 2) F) 1 1
    E12 b ∈ BorelPlus F ∧
    (∀ τ, (U.G.X c_k).ηU (γ' • (E12 b • τ)) = (U.G.X c_k).ηU (γ' • τ)) ∧
    (∀ m τ,
      rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • τ) 0 0 ≠ 0 →
      rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (γ' • (E12 b • τ)) 0 0 ≠ 0 →
      rmSlash1MinorFn U.G c_k γ' m (E12 b • τ) = rmSlash1MinorFn U.G c_k γ' m τ) := by
  intro c₀ c_k γ' b
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  have hγ_G1 := pkg.hle_one hγ
  have hpu_0 : IsPUnramCuspMat P p 𝔫 c₀ C.g_q := isPUnramCuspMat_of_cp C.hg_pos C.cp
  obtain ⟨-, d_u, -, hγ11⟩ := upper_tri_diag_units hpu_0 hγ_G1 h10
  have hd_ne : (γ : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
    rw [hγ11]; exact (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr d_u.ne_zero
  have hγ_fac : γ = scalarUnitGL d_u * E12 b := Units.ext <| Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [scalarUnitGL, scalarGLF_coe, E12_coe, h00, h10, ← hγ11, b, mul_div_cancel₀ _ hd_ne]
  let h_k := orbitElem U.G 𝔫 c₀ k.1 k.2 * C.g_q
  have hh_pos : h_k ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus U.G 𝔫 c₀ k.1 k.2) C.hg_pos
  have hβ_gp : h_k * γ * h_k⁻¹ ∈ GammaPrincipal P 1 c_k := by
    rw [show h_k * γ * h_k⁻¹ = orbitElem U.G 𝔫 c₀ k.1 k.2 * (C.g_q * γ * C.g_q⁻¹) *
        (orbitElem U.G 𝔫 c₀ k.1 k.2)⁻¹ by dsimp only [h_k]; group]
    exact (orbitElem_conj_mem_gammaPrincipal_one_iff U.G 𝔫 c₀ k _).mpr hγ_G1
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  obtain ⟨τ₀, hτ₀, hfix⟩ := pkg.hstab_fwd γ hγ w₀
  have hsm₀ : (h_k * γ * h_k⁻¹) • (h_k • τ₀) = h_k • (γ • τ₀) := by
    simp only [← gl2_mul_smul]; congr 1; group
  obtain ⟨r_k, hr_det, hdet_β', hgp_β', htr0, htr1, -⟩ :=
    rm_stab_congruences_of_etaU_eq P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (by have := U.G.hr3 c_k; omega) (U.G.i c_k) (U.G.X c_k) w₀ hβ_gp
      (not_isAlgebraic_smul w₀ hh_pos hτ₀) (by rw [hsm₀]; exact (hfix k).1)
  let ε : (𝓞 F)ˣ := r_k⁻¹ * d_u
  have hε_sq : (algebraMap (𝓞 F) F (ε : 𝓞 F)) ^ 2 = 1 := by
    have hd : ((h_k * γ * h_k⁻¹).det : F) = (algebraMap (𝓞 F) F (d_u : 𝓞 F)) ^ 2 := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
        Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, h00, h10, hγ11,
        mul_zero, sub_zero, sq]
    have hrr : algebraMap (𝓞 F) F ((r_k⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * algebraMap (𝓞 F) F (r_k : 𝓞 F) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hsq := hd.symm.trans hr_det
    rw [show (ε : 𝓞 F) = ((r_k⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (d_u : 𝓞 F) from rfl,
      map_mul, mul_pow, hsq, ← mul_pow, hrr, one_pow]
  have hε_pm : ε = 1 ∨ ε = -1 := by
    rcases sq_eq_one_iff.mp hε_sq with h | h
    · left; exact Units.ext (IsFractionRing.injective (𝓞 F) F (by simpa using h))
    · right; exact Units.ext (IsFractionRing.injective (𝓞 F) F (by simpa using h))
  let β' := scalarUnitGL r_k⁻¹ * (h_k * γ * h_k⁻¹)
  have hβ'_conj : β' = h_k * (scalarUnitGL ε * E12 b) * h_k⁻¹ := by
    have hsc : scalarUnitGL r_k⁻¹ * scalarUnitGL d_u = scalarUnitGL ε := by
      dsimp only [scalarUnitGL, scalarGLF, ε]; rw [← map_mul, ← map_mul]
    have hcomm : scalarUnitGL r_k⁻¹ * h_k = h_k * scalarUnitGL r_k⁻¹ :=
      scalarGLF_mul_comm _ h_k
    dsimp only [β']; rw [hγ_fac]
    calc scalarUnitGL r_k⁻¹ * (h_k * (scalarUnitGL d_u * E12 b) * h_k⁻¹)
        = (scalarUnitGL r_k⁻¹ * h_k) * scalarUnitGL d_u * E12 b * h_k⁻¹ := by group
      _ = h_k * (scalarUnitGL r_k⁻¹ * scalarUnitGL d_u) * E12 b * h_k⁻¹ := by rw [hcomm]; group
      _ = h_k * (scalarUnitGL ε * E12 b) * h_k⁻¹ := by rw [hsc]; group
  have hε_one : ε = 1 := by
    rcases hε_pm with h1 | hneg; · exact h1
    exfalso
    let r := U.G.r c_k; let L := r ^ U.G.i c_k * (r * r * 1)
    have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr (U.G.hr c_k).pos.ne'
    have hL : L ≠ 0 := mul_ne_zero (pow_ne_zero _ (U.G.hr c_k).pos.ne')
      (mul_ne_zero (mul_ne_zero (U.G.hr c_k).pos.ne' (U.G.hr c_k).pos.ne') one_ne_zero)
    let 𝔨 := rmLevelIdeal (P.t c_k) (U.G.he c_k).1 (ne_zero_of_isTotallyPositive (U.G.he c_k).2.1) hL
    obtain ⟨-, -, h00', -, -, -, h11', -⟩ := (mem_GammaPrincipal_iff P 𝔨 c_k).mp hgp_β'
    have htr : (β' : Matrix (Fin 2) (Fin 2) F) 0 0 + (β' : Matrix (Fin 2) (Fin 2) F) 1 1 = -2 := by
      have ht : Matrix.trace (β' : Matrix (Fin 2) (Fin 2) F) =
          Matrix.trace ((scalarUnitGL ε * E12 b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
        rw [hβ'_conj, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      simp [Matrix.trace, Fin.sum_univ_two, hneg, scalarUnitGL, scalarGLF_coe, E12_coe] at ht
      linear_combination ht
    have h𝔨_le : (𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ (r : F) := by
      rw [coe_rmLevelIdeal, map_mul, mul_assoc]
      have heP : FractionalIdeal.spanSingleton (𝓞 F)⁰ (U.G.e c_k) *
          (P.t c_k : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (spanSingleton_le_iff_mem.mpr (U.G.he c_k).1)
          (FractionalIdeal.zero_le _)).trans_eq (mul_inv_cancel₀ (P.t c_k).ne_zero)
      have hLr : FractionalIdeal.spanSingleton (𝓞 F)⁰ (L : F) ≤
          FractionalIdeal.spanSingleton (𝓞 F)⁰ (r : F) := by
        intro x hx; rw [mem_spanSingleton] at hx ⊢; obtain ⟨s, rfl⟩ := hx
        refine ⟨s * ((r ^ U.G.i c_k * r : ℕ) : 𝓞 F), ?_⟩
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_natCast,
          show (L : F) = ((r ^ U.G.i c_k * r : ℕ) : F) * (r : F) by dsimp only [L]; push_cast; ring]
        ring
      exact (mul_le_mul_of_nonneg_left heP (FractionalIdeal.zero_le _)).trans (by rw [mul_one]; exact hLr)
    have h4 : (4 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ (r : F) := by
      refine h𝔨_le ?_
      have hsub := ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h00' h11'
      have hneg4 := ((𝔨.1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).neg_mem hsub
      rwa [show -(((β' : Matrix (Fin 2) (Fin 2) F) 0 0 - 1) + ((β' : Matrix (Fin 2) (Fin 2) F) 1 1 - 1)) =
          (4 : F) by linear_combination -htr] at hneg4
    rw [mem_spanSingleton] at h4; obtain ⟨z, hz⟩ := h4
    have hqF : algebraMap ℚ F ((4 : ℚ) / (r : ℚ)) = algebraMap (𝓞 F) F z := by
      rw [map_div₀, map_ofNat, map_natCast, eq_comm, eq_div_iff hrF]
      rw [Algebra.smul_def] at hz; exact hz
    have hq_int : IsIntegral ℤ ((4 : ℚ) / (r : ℚ)) :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := F)).mp
        (hqF ▸ NumberField.RingOfIntegers.isIntegral_coe z)
    obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    have hrm : (r : ℤ) * m = 4 := by
      have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (U.G.hr c_k).pos.ne'
      exact_mod_cast (by
        have := (eq_div_iff hrQ).mp (show (m : ℚ) = 4 / r from hm)
        linarith : (r : ℚ) * m = 4)
    have hdvd : r ∣ 4 := Int.ofNat_dvd.mp ⟨m, hrm.symm⟩
    have hle : r ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
    obtain ⟨k₀, hk₀⟩ := U.G.hr c_k
    have h3 : 3 ≤ r := U.G.hr3 c_k
    have h3' : r = 3 ∨ r = 4 := by omega
    rcases h3' with h3' | h4'
    · rw [h3'] at hdvd; omega
    · dsimp only [r] at h4'; omega
  have hβ'h : β' * h_k = h_k * E12 b := by
    have h1 : scalarUnitGL ε = 1 := by simp [hε_one, scalarUnitGL, scalarGLF]
    rw [hβ'_conj, h1, one_mul]; group
  have hm_s := C.cp.hm_shift k; have hm2 := hm_shift_mem_two_period U.G c_k hm_s
  refine ⟨⟨E12_mem_GL2Plus b, by rw [E12_coe]; simp⟩, fun τ ↦ ?_, fun m τ hθ1 hθ2 ↦ ?_⟩
  · obtain ⟨hη, -⟩ := rm_stab_etaU_and_expMap_of_trace P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (U.G.hr3 c_k) (U.G.hpad c_k) (U.G.i c_k) (U.G.isUnit_card_base c_k) (U.G.X c_k)
      hdet_β' hgp_β' htr0 htr1 (h_k • τ)
    rw [(e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos (E12 b • τ)).1,
      (e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos τ).1,
      ← gl2_mul_smul, ← hβ'h, gl2_mul_smul, hη]
  · have hθ1' : rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • τ) 0 0 ≠ 0 := by
      rwa [← e12_rmLevelThetaCoord_zero_eq U.G c_k hm2 (h_k • τ), ← gl2_mul_smul]
    have hθ2' : rmLevelThetaCoord (P.t c_k) (U.G.e c_k) 1 (U.G.r c_k) (h_k • (E12 b • τ)) 0 0 ≠ 0 := by
      rwa [← e12_rmLevelThetaCoord_zero_eq U.G c_k hm2 (h_k • (E12 b • τ)), ← gl2_mul_smul]
    rw [(e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos (E12 b • τ)).2 hθ2' m,
      (e12_stab_etaU_and_slash1Minor U.G c_k hm_s hh_pos τ).2 hθ1' m]
    have hβ'_pos : β' ∈ GL2Plus F := det_one_mem_GL2Plus hdet_β'
    have hsm : β' • (h_k • τ) = h_k • (E12 b • τ) := by rw [← gl2_mul_smul, hβ'h, gl2_mul_smul]
    obtain ⟨-, hexp⟩ := rm_stab_etaU_and_expMap_of_trace P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (U.G.hr3 c_k) (U.G.hpad c_k) (U.G.i c_k) (U.G.isUnit_card_base c_k) (U.G.X c_k)
      hdet_β' hgp_β' htr0 htr1 (h_k • τ)
    have hd := thetaRatio_det_fderiv_moebius_det_one P c_k (U.G.he c_k) odd_one (U.G.hr c_k)
      (by have := U.G.hr3 c_k; omega) (U.G.i c_k) (U.G.X c_k) hdet_β' (h_k • τ) hexp
      hθ1' (hsm.symm ▸ hθ2') m
    have haut : automorphyFactor 1 h_k (E12 b • τ) =
        automorphyFactor 1 β' (h_k • τ) * automorphyFactor 1 h_k τ := by
      calc automorphyFactor 1 h_k (E12 b • τ)
          = automorphyFactor 1 h_k (E12 b • τ) * automorphyFactor 1 (E12 b) τ := by
            rw [automorphyFactor_one_E12, mul_one]
        _ = automorphyFactor 1 (h_k * E12 b) τ :=
            (automorphyFactor_one_mul hh_pos (E12_mem_GL2Plus b) τ).symm
        _ = automorphyFactor 1 (β' * h_k) τ := by rw [← hβ'h]
        _ = automorphyFactor 1 β' (h_k • τ) * automorphyFactor 1 h_k τ :=
            automorphyFactor_one_mul hβ'_pos hh_pos τ
    dsimp only [rmSlash1MinorFn]; rw [haut, ← hsm]
    linear_combination automorphyFactor 1 h_k τ * (RMChartMinorCtx.rmCoordSign F : ℂ) * hd

end BorelInv

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
