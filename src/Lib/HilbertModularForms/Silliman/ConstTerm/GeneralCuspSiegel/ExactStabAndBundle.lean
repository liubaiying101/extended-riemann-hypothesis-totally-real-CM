module

public import Lib.HilbertModularForms.Silliman.ConstTerm.Assembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkg
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.StabChartTighten
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabArithmetic
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabCusp
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ModularUnitsE0
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbDimBound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum

/-!
# General-Cusp `CompletedStalkHFracBundle` and `S7SiegelYOrbInstData`

Assembles the general-cusp completed-stalk Siegel bundles under `hg : 2 ≤ [F : ℚ]` and
`hsqf : PrimeToPSquarefreeProp F p 𝔫`:
1. `genChart_tightened_bundle`: for any general `p`-unramified cusp chart `D` on `yOrbUnr U 𝔫 o`
   equipped with `GenOrbitChartCompat U 𝔫 o D` and `CuspChartAugLocus D`, yields
   `Σ sp : ChartTightenSpec D, CompletedStalkHFracBundle sp.chart`.
2. `mkTightenedOrbitChartAndSiegelData`: tightens any `S7OrbitChartInstData U 𝔫 pkg` equipped with
   per-orbit `GenOrbitChartCompat` and returns
   `Σ I' : S7OrbitChartInstData U 𝔫 pkg, S7SiegelYOrbInstData U 𝔫 pkg I'.chartOrb`.
3. `mkTightenedOrbitChartAndSiegelInput`: specialization to `S7OrbitChartInstInput P p 𝔫` and
   `S7SiegelYOrbInstInput P p 𝔫 I'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry IsLocalRing NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.Assembly
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Bundle

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma chartQExpℂ_tighten_val
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    {D : FormalCuspChartData (F := F) O toBase} (sp : ChartTightenSpec D)
    (φ : FractionRing O →+* ℂ) :
    letI : Algebra O ℂ := (complexBaseHom O φ).toAlgebra
    letI : Algebra O Γ(Y, D.W) := openAlgebraO toBase D.W
    ∀ b : ℂ ⊗[O] Γ(Y, D.W), (chartQExpℂ sp.chart φ b).1.1 = (chartQExpℂ D φ b).1.1 := by
  let _ : Algebra O ℂ := (complexBaseHom O φ).toAlgebra
  let _ : Algebra O Γ(Y, D.W) := openAlgebraO toBase D.W
  let toQ1 : ℂ ⊗[O] Γ(Y, D.W) →+* FormalQSeries F D.M_hi ℂ :=
    ((FormalRingQ0 sp.chart.M_hi sp.chart.U sp.chart.hU ℂ).subtype.comp
      (FormalRingQ0Lat sp.chart.L sp.chart.M_hi sp.chart.hL sp.chart.U sp.chart.hU sp.chart.hUL ℂ).subtype).comp
      (chartQExpℂ sp.chart φ)
  let toQ2 : ℂ ⊗[O] Γ(Y, D.W) →+* FormalQSeries F D.M_hi ℂ :=
    ((FormalRingQ0 D.M_hi D.U D.hU ℂ).subtype.comp
      (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ).subtype).comp (chartQExpℂ D φ)
  intro b
  change toQ1 b = toQ2 b
  refine TensorProduct.inductionOn (motive := fun z ↦ toQ1 z = toQ2 z) b (fun c a ↦ ?_)
    (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy])
  have hsplit : (c ⊗ₜ[O] a : ℂ ⊗[O] Γ(Y, D.W)) = (c ⊗ₜ[O] 1) * (1 ⊗ₜ[O] a) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rw [hsplit, map_mul, map_mul]
  congr 1

lemma cuspChartAugLocus_tighten
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [CharZero O]
    {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O)}
    {D : FormalCuspChartData (F := F) O toBase} [D.U.FiniteIndex]
    (sp : ChartTightenSpec D) (haug : CuspChartAugLocus D) :
    CuspChartAugLocus sp.chart := by
  intro Q₀ hQ₀ hQ₀_comap
  have hcomap_eq :
      (FormalRingQ0Lat.augIdeal (L := sp.chart.L) (M_hi := sp.chart.M_hi)
        (hL_hi := sp.chart.hL) (U := sp.chart.U) (hU := sp.chart.hU) (hUL := sp.chart.hUL) O).comap
        (formalRingQ0LatAdicLiftHom sp.chart.ψ) =
      (FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi)
        (hL_hi := D.hL) (U := D.U) (hU := D.hU) (hUL := D.hUL) O).comap
        (formalRingQ0LatAdicLiftHom D.ψ) := by
    rw [← ker_sectionCompletedEvalHom_self sp.chart, ← ker_sectionCompletedEvalHom_self D]
    rfl
  exact tightenChart_aug_prime D sp.hL_le sp.hU_le sp.hU₀ sp.hUL₀ sp.hφ_inv sp.hφ_supp
    sp.hd_pos sp.hd_mem haug Q₀ hQ₀ (hQ₀_comap.trans hcomap_eq)

/-- `ExactCuspStabilizer` on `pkg.Γ_stab` for the tightened chart `(stabChartTightenSpec ...).chart`. -/
def stabExactCuspStabilizer (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr}
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D' := (stabChartTightenSpec hg hsqf hL_ne hU_fin pkg).chart
    ExactCuspStabilizer pkg.Γ_stab D'.L D'.M_hi D'.hL D'.U D'.hU D'.hUL := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  have hpu_0 := isPUnramCuspMat_of_cp C.hg_pos C.cp
  have hrow := exists_row_ideal_of_conj_gammaPrincipal_one hpu_0
  refine
    { hΓ_pos := pkg.S.hΓ_pos
      hdet_norm := fun γ hγ ↦ by
        obtain ⟨-, -, -, -, -, -, -, ⟨u, hu⟩⟩ :=
          (mem_GammaPrincipal_iff P 1 (orbitBaseClass 𝔫 o)).mp (pkg.hle_one hγ)
        have hdet_eq : (γ.det : F) = ((u : 𝓞 F) : F) := by
          have h1 : ((C.g_q * γ * C.g_q⁻¹).det : F) = (γ.det : F) := by
            rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
          exact h1.symm.trans (congrArg Units.val hu).symm
        have h3 : IsUnit (Algebra.norm ℤ (u : 𝓞 F)) :=
          isUnit_iff_exists_inv.mpr ⟨Algebra.norm ℤ ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by
            rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]⟩
        have h4 : Algebra.norm ℚ ((u : 𝓞 F) : F) = (Algebra.norm ℤ (u : 𝓞 F) : ℚ) :=
          Algebra.norm_localization ℤ (nonZeroDivisors ℤ) (u : 𝓞 F)
        rw [hdet_eq, h4]; rcases Int.isUnit_iff.mp h3 with h | h <;> simp [h]
      I_row := hrow.choose
      hrow_mem := fun γ hγ i j ↦ hrow.choose_spec γ (pkg.hle_one hγ) i j
      M_cong := pkg.S.M_cong
      hcong_le := pkg.S.hcong_le
      hMhi_dual_trans := fun b hb ↦ upperRightHom_mem_stab_of_dual pkg fun ν hν ↦ by
        obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) D.M_hi.ne_zero).mp hb ν (D.hL hν)
        rw [Algebra.traceForm_apply, mul_comm] at hm
        exact ⟨m, hm.symm⟩
      hΓ₀_trans := fun γ hγ h10 h00 ν hν ↦ hν.2 γ hγ h10 h00
      hΓ₀_exact := fun ν hν htr ↦ ⟨hν, htr⟩
      hΓ_inf_unit_mem := fun γ hγ h10 ↦ by
        obtain ⟨v, hv_rat, -⟩ := split_upper_tri_mem_stab hsqf pkg hγ h10
        exact ⟨v ^ 2, ⟨γ, hγ, h10, by simpa [Units.val_pow_eq_pow_val, map_pow] using hv_rat⟩,
          by simpa [Units.val_pow_eq_pow_val, map_pow] using hv_rat⟩
      hΓ_inf_unit_lift := fun u ⟨γ, hγ, h10, hrat⟩ ↦ by
        obtain ⟨v, hv_rat, hdiag⟩ := split_upper_tri_mem_stab hsqf pkg hγ h10
        have huv : u = v ^ 2 := Units.ext <| IsFractionRing.injective (𝓞 F) F <| by
          simpa [Units.val_pow_eq_pow_val, map_pow] using hrat.symm.trans hv_rat
        let viF : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹
        refine ⟨viF, ?_⟩
        have hmat : Matrix.GeneralLinearGroup.scalar (Fin 2) viF *
            diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u) 1 =
            diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom v) viF := by
          apply Units.ext; apply Matrix.ext; intro i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.GeneralLinearGroup.scalar, diagGLF, viF, huv, sq, ← mul_assoc]
        rwa [hmat] }

/-- Complete `CompletedStalkHFracBundle` on the exact-stabilizer tightening `sp.chart` of any
general `p`-unramified cusp chart `D` on `yOrbUnr U 𝔫 o` (all primes `p`, including `p = 2`). -/
def genChart_tightened_bundle (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (hL_ne : D.L ≠ ⊥) (hU_fin : D.U.FiniteIndex)
    (C : GenOrbitChartCompat U 𝔫 o D)
    (haug : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CuspChartAugLocus D) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Σ sp : ChartTightenSpec D, CompletedStalkHFracBundle sp.chart := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : D.U.FiniteIndex := hU_fin
  let _ : CharZero U.G.OGlob := U.G.charZero_OGlob
  let _ : CharZero U.S.OUnr := charZero_of_injective_ringHom U.S.toUnr_injective
  have _ : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  have hφ_ex := exists_fracHomℂ_extendsιO U
  let φ : FracHomℂ U.S.OUnr := hφ_ex.choose
  have hφ : ExtendsιO U φ := hφ_ex.choose_spec
  let pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ :=
    Classical.choice (exists_genFormalChartSiegelPkg hg U 𝔫 o D C φ hφ)
  let sp : ChartTightenSpec D := stabChartTightenSpec hg hsqf hL_ne hU_fin pkg
  let E : ExactCuspStabilizer pkg.Γ_stab sp.chart.L sp.chart.M_hi sp.chart.hL
      sp.chart.U sp.chart.hU sp.chart.hUL :=
    stabExactCuspStabilizer hg hsqf hL_ne hU_fin pkg
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  let _ : IsIntegrallyClosed (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hint
  let _ : Algebra.FiniteType ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hft
  have _ : sp.chart.U.FiniteIndex := Subgroup.finiteIndex_of_le sp.hU_le
  let algData : SiegelCuspAlgebraicityData sp.chart φ pkg.Γ_stab
      (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) :=
    { E := E
      S := pkg.S
      toB := chartToB sp.chart φ
      qExp_ℂ := chartQExpℂ sp.chart φ
      hqExp_ℂ := chartQExpℂ_algebraMap sp.chart φ
      hqExp_compat := chartQExpℂ_compat sp.chart φ
      hqExp_cleared := fun b ↦ by
        obtain ⟨N_b, D_b, fN, fD, hD0, hcN, hcD, hmul, -, hfN⟩ := pkg.hqExp_cleared b
        exact ⟨N_b, D_b, fN, fD, hD0, hcN, hcD,
          (congrArg (D_b * ·) (chartQExpℂ_tighten_val sp φ b)).trans hmul, hfN⟩
      hmax_gen := chartQExpℂ_maxGen sp.chart φ
      k₀ := 6
      hk₀_pos := by norm_num
      hk₀_even := even_six
      E₀ := eisenstein6 E
      hE₀ := classicalModularForm_eisenstein6 E
      hE₀_unit := isUnit_classicalModularFormQSeries_eisenstein6 E }
  exact ⟨sp, cuspCompletedStalkEquiv_of_exactStabilizer hg (isNormalScheme_yOrbUnr U 𝔫 o)
    sp.chart sp.hL₀_ne
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) sp.chart.c)
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) sp.chart.genericPoint)
    (ringKrullDim_stalk_yOrbUnr_le_finrank_add_one U hg 𝔫 o sp.chart.c)
    (cuspChartAugLocus_tighten sp haug) φ algData⟩

/-- Tighten any `S7OrbitChartInstData U 𝔫 pkg` with per-orbit `GenOrbitChartCompat` and produce
both the tightened `S7OrbitChartInstData` and its `S7SiegelYOrbInstData`. -/
def mkTightenedOrbitChartAndSiegelData (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {pkg : PrimeToPCuspPackage F p 𝔫}
    (I : S7OrbitChartInstData U 𝔫 pkg)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      GenOrbitChartCompat U 𝔫 (orbIdx pkg q) (I.chartOrb q)) :
    Σ I' : S7OrbitChartInstData U 𝔫 pkg, S7SiegelYOrbInstData U 𝔫 pkg I'.chartOrb :=
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let haug (q : Quotient (cuspDiaSetoid p 𝔫)) : CuspChartAugLocus (I.chartOrb q) :=
    fun Q hQ hQc ↦ I.haug_locus q (I.chartOrb q).section_ (I.chartOrb q).section_closedPoint
      (I.hsec_cusp q) Q hQ (hQc.trans (ker_sectionCompletedEvalHom_self (I.chartOrb q)).symm)
  let res (q : Quotient (cuspDiaSetoid p 𝔫)) :=
    genChart_tightened_bundle hg U hsqf (orbIdx pkg q) (I.chartOrb q)
      (I.hL_ne_orb q) (I.hU_fin_orb q) (compat q) (haug q)
  ⟨tightenS7OrbitChartInstData I (fun q ↦ (res q).1), ⟨fun q ↦ (res q).2⟩⟩

/-- Specialization of `mkTightenedOrbitChartAndSiegelData` to `S7OrbitChartInstInput` and
`S7SiegelYOrbInstInput`. -/
def mkTightenedOrbitChartAndSiegelInput (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫)
    (orbitIn : S7OrbitChartInstInput P p 𝔫)
    (compat : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal (mkTrueSetup P p 𝔫).S.OUnr) (mkTrueSetup P p 𝔫).S.OUnr :=
        (mkTrueSetup P p 𝔫).S.isAdicComplete_oUnr
      GenOrbitChartCompat (mkTrueSetup P p 𝔫) 𝔫
        (orbIdx (mkPrimeToPCuspPackage p 𝔫) q) (orbitIn.chartOrb q)) :
    Σ orbitIn' : S7OrbitChartInstInput P p 𝔫, S7SiegelYOrbInstInput P p 𝔫 orbitIn' :=
  mkTightenedOrbitChartAndSiegelData hg hsqf orbitIn compat

end Bundle

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
