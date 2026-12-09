module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ChartTightenOrbit
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.ExactStabAndBundle
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GeneralSiegelPkgAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabActTrivial
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCuspSepCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabCuspSepEis
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.Main
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabNormalize
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ComplexCompletionDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ComplexCompletionPrep
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelTraceDescent
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Cusp-Stabilizer Factorization for `yOrbUnr` Section Fixers

Proves:
1. `exists_stab_mul_borel_of_section_fix`: if `γ : diamondOrbitSubgroup P 𝔫 c₀` fixes the cusp
   section `sp.chart.section_`, then `∃ α ∈ pkg.Γ_stab, (α * (C.g_q⁻¹ * γ * C.g_q)) 1 0 = 0`.
2. `exists_norm_stab_mul_borel_of_section_fix`: combining with `normalize_mem_stab`, factors `γ` as
   `βs * γ_s` where `βs` comes from `β' ∈ Gamma P 𝔫 c₀ ∩ GammaPrincipal P 𝔨_{c₀} c₀` with `det β' = 1`,
   `C.g_q⁻¹ * β' * C.g_q ∈ pkg.Γ_stab` (hence acting trivially on `yOrbμ` and `yOrbUnr`), and
   `C.g_q⁻¹ * γ_s * C.g_q ∈ BorelPlus F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section StabCuspSep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- If `γ : diamondOrbitSubgroup P 𝔫 c₀` fixes the cusp section of a tightened chart `D'`, then
`δ := C.g_q⁻¹ * γ * C.g_q` maps the cusp `∞` into the `pkg.Γ_stab`-orbit of `∞`. -/
theorem exists_stab_mul_borel_of_section_fix (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (sp : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec D)
    (hU_fin : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      sp.chart.U.FiniteIndex)
    (haug : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CuspChartAugLocus sp.chart)
    (E : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ExactCuspStabilizer pkg.Γ_stab sp.chart.L sp.chart.M_hi sp.chart.hL
        sp.chart.U sp.chart.hU sp.chart.hUL)
    (hL_ne : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      sp.chart.L ≠ ⊥)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hfix : sp.chart.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom =
      sp.chart.section_) :
    ∃ α ∈ pkg.Γ_stab,
      ((α * (C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
        1 0 = 0 := by
  classical
  by_contra! h10
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let D' := sp.chart
  let _ : D'.U.FiniteIndex := hU_fin
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D'.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D'.W
  let B_ℂ := ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D'.W)
  let _ : IsDomain B_ℂ := pkg.hdom
  let _ : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  let _ : IsDomain (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hdom
  let _ : IsIntegrallyClosed (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hint
  let _ : Algebra.FiniteType ℂ (ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) := pkg.hft
  let _ : IsIntegrallyClosed B_ℂ := pkg.hint
  let _ : Algebra.FiniteType ℂ B_ℂ := pkg.hft
  let _ : IsDomain (FormalQSeries F D'.M_hi ℂ) := isDomain_formalQSeries
  let Tℂ := FormalRingQ0Lat D'.L D'.M_hi D'.hL D'.U D'.hU D'.hUL ℂ
  let _ : IsLocalRing Tℂ := isLocalRing_formalRingQ0Lat
  let qExp_ℂ : B_ℂ →+* Tℂ := chartQExpℂ D' φ
  let hqExp_ℂ : ∀ c : ℂ, qExp_ℂ (algebraMap ℂ B_ℂ c) = FormalRingQ0Lat.constHom ℂ c :=
    chartQExpℂ_algebraMap D' φ
  let hqExp_compat := chartQExpℂ_compat D' φ
  let δ : GL (Fin 2) F := C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q
  have hδ : δ ∈ GL2Plus F := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) γ.2.1) C.hg_pos
  have hδ_inv : δ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hδ
  have hnorm_δ : ∀ α ∈ pkg.Γ_stab, δ * α * δ⁻¹ ∈ pkg.Γ_stab :=
    fun α hα ↦ conj_mem_Γ_stab hg hφ pkg γ hα
  have hnorm_δ_inv : ∀ α ∈ pkg.Γ_stab, δ⁻¹ * α * (δ⁻¹)⁻¹ ∈ pkg.Γ_stab := fun α hα ↦ by
    have hδi : δ⁻¹ = C.g_q⁻¹ * ((γ⁻¹ : diamondOrbitSubgroup _ _ _) : GL (Fin 2) F) * C.g_q := by
      dsimp only [δ]; rw [Subgroup.coe_inv]; group
    rw [hδi]; exact conj_mem_Γ_stab hg hφ pkg γ⁻¹ hα
  -- 1. Build `E₀ = eisenstein6 E`, `E₁ = slash 6 δ⁻¹ E₀`, `E₂ = slash 6 δ E₀`.
  let E₀ := eisenstein6 E
  have hE₀ : ClassicalModularForm pkg.Γ_stab 6 E₀ := classicalModularForm_eisenstein6 E
  let E₁ := slash 6 δ⁻¹ E₀
  have hE₁ : ClassicalModularForm pkg.Γ_stab 6 E₁ :=
    classicalModularForm_slash_of_norm E hE₀ hδ_inv hnorm_δ_inv
  let E₂ := slash 6 δ E₀
  have hE₂ : ClassicalModularForm pkg.Γ_stab 6 E₂ :=
    classicalModularForm_slash_of_norm E hE₀ hδ hnorm_δ
  let qE₀ : Tℂ := classicalModularFormQSeries E even_six hE₀
  let qE₁ : Tℂ := classicalModularFormQSeries E even_six hE₁
  let qE₂ : Tℂ := classicalModularFormQSeries E even_six hE₂
  have hE₀_unit : IsUnit qE₀ := isUnit_classicalModularFormQSeries_eisenstein6 E
  have hqE₀_const : FormalQSeries.constCoeffHom qE₀.1.1 = 1 := constCoeff_eisenstein6_eq_one E
  have hqE₂_const : FormalQSeries.constCoeffHom qE₂.1.1 = 0 :=
    fourierCoeff_slash_eisenstein6_zero E hδ hnorm_δ h10
  have hE₀_ne : E₀ ≠ 0 :=
    fn_ne_zero_of_series_ne_zero (classicalModularFormQSeries_isConvergent E even_six hE₀) fun h0 ↦ by
      rw [h0, map_zero] at hqE₀_const; exact zero_ne_one hqE₀_const
  -- 2. Algebraicity: `qExp_ℂ den * (qE₁ * qE₀⁻¹) = qExp_ℂ num` for some `den ≠ 0, num ∈ B_ℂ`.
  obtain ⟨den, num, _, hden_ne, hev⟩ := exists_cleared_denom_in_coordRing pkg.S hE₁ hE₀ hE₀_ne
  obtain ⟨N_d, D_d, fN_d, fD_d, hDd_ne, hNd_c, hDd_c, hDd_eq, -, hfNd⟩ := pkg.hqExp_cleared den
  obtain ⟨N_n, D_n, fN_n, fD_n, hDn_ne, hNn_c, hDn_c, hDn_eq, -, hfNn⟩ := pkg.hqExp_cleared num
  let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let qd : FormalQSeries F D.M_hi ℂ := (qExp_ℂ den).1.1
  let qn : FormalQSeries F D.M_hi ℂ := (qExp_ℂ num).1.1
  let q0 : FormalQSeries F D.M_hi ℂ := qE₀.1.1
  let q1 : FormalQSeries F D.M_hi ℂ := qE₁.1.1
  have hDd_eq' : D_d * qd = N_d :=
    (congrArg (D_d * ·) (chartQExpℂ_tighten_val sp φ den)).trans hDd_eq
  have hDn_eq' : D_n * qn = N_n :=
    (congrArg (D_n * ·) (chartQExpℂ_tighten_val sp φ num)).trans hDn_eq
  let q_lhs : FormalQSeries F D.M_hi ℂ := N_d * D_n * q1 - D_d * N_n * q0
  have hconv_diff : IsConvergentQSeries q_lhs
      (fun z ↦ fN_d z * fD_n z * E₁ z - fD_d z * fN_n z * E₀ z) :=
    (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hNd_c hDn_c)
      (classicalModularFormQSeries_isConvergent E even_six hE₁)).sub
      (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hDd_c hNn_c)
        (classicalModularFormQSeries_isConvergent E even_six hE₀))
  have hmap_id : TateCuspData.mapFormalQSeries (RingHom.id ℂ) q_lhs = q_lhs :=
    FormalQSeries.ext (funext fun _ ↦ rfl)
  have hdiff0 : q_lhs = 0 :=
    formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ) Function.injective_id
      (hmap_id.symm ▸ hconv_diff) (hev.mono fun x ⟨hΔx, hx⟩ ↦ by
        rw [hfNd _ hΔx, hfNn _ hΔx]
        linear_combination fD_d (fun w ↦ UpperHalfPlane.ofComplex (x w)) *
          fD_n (fun w ↦ UpperHalfPlane.ofComplex (x w)) * (sub_eq_zero.mpr hx))
  have hrel_Tℂ : qExp_ℂ den * qE₁ = qExp_ℂ num * qE₀ := by
    refine sub_eq_zero.mp (Subtype.ext (Subtype.ext
      (((mul_eq_zero (a := D_d * D_n)).mp ?_).resolve_left (mul_ne_zero hDd_ne hDn_ne))))
    change (D_d * D_n) * (qd * q1 - qn * q0) = 0
    calc (D_d * D_n) * (qd * q1 - qn * q0)
        = (D_d * qd) * D_n * q1 - D_d * (D_n * qn) * q0 := by ring
      _ = q_lhs := by rw [hDd_eq', hDn_eq']
      _ = 0 := hdiff0
  let p_r : Tℂ := qE₁ * ((hE₀_unit.unit⁻¹ : Tℂˣ) : Tℂ)
  have hmul_p : qExp_ℂ den * p_r = qExp_ℂ num := by
    calc qExp_ℂ den * p_r = (qExp_ℂ den * qE₁) * ((hE₀_unit.unit⁻¹ : Tℂˣ) : Tℂ) := by dsimp [p_r]; ring
      _ = qExp_ℂ num * (qE₀ * ((hE₀_unit.unit⁻¹ : Tℂˣ) : Tℂ)) := by rw [hrel_Tℂ]; ring
      _ = qExp_ℂ num := by rw [hE₀_unit.mul_val_inv, mul_one]
  -- 3. Descent to `R_B = Localization.AtPrime 𝔪_B`: `p_r * qExp_ℂ s = qExp_ℂ a` with `const(s) ≠ 0`.
  let 𝔪_B : Ideal B_ℂ := (FormalRingQ0Lat.augIdeal ℂ).comap qExp_ℂ
  let _ : 𝔪_B.IsPrime := Ideal.IsPrime.comap qExp_ℂ
  let R_B := Localization.AtPrime 𝔪_B
  let ψ_B : R_B →+* Tℂ :=
    IsLocalization.lift (M := 𝔪_B.primeCompl) (S := R_B) (g := qExp_ℂ) fun s ↦
      (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ s.2)
  have hpow_B : ∃ N : ℕ, (FormalRingQ0Lat.augIdeal ℂ) ^ N ≤ (maximalIdeal R_B).map ψ_B := by
    let Y := yOrbUnr U 𝔫 o
    let R_η := Y.presheaf.stalk D'.genericPoint
    let φ_T : D'.TK →+* Tℂ := formalRingQ0LatMap D'.L D'.M_hi D'.hL D'.U D'.hU D'.hUL φ
    let _ : Algebra Γ(Y, D'.W) R_η :=
      (Y.presheaf.germ D'.W D'.genericPoint D'.genericPoint_mem).hom.toAlgebra
    have _ : IsLocalization (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl R_η :=
      D'.hW.isLocalization_stalk ⟨D'.genericPoint, D'.genericPoint_mem⟩
    have hmem_p (a : Γ(Y, D'.W)) :
        a ∈ (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal ↔ a ∈ RingHom.ker D'.evalHom :=
      SetLike.ext_iff.mp (congrArg PrimeSpectrum.asIdeal D'.genericPrimeIdeal_eq) a
    let φr : FractionRing U.S.OUnr →+* ℂ := φ
    have htoB_c (a : Γ(Y, D'.W)) :
        FormalRingQ0Lat.constCoeffHom ℂ (qExp_ℂ (chartToB D' φ a)) =
          φr (algebraMap U.S.OUnr (FractionRing U.S.OUnr) (D'.evalHom a)) := by
      rw [hqExp_compat a]; rfl
    have hs_compl (s : (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl) :
        chartToB D' φ s.1 ∈ 𝔪_B.primeCompl := by
      change FormalRingQ0Lat.constCoeffHom ℂ (qExp_ℂ (chartToB D' φ s.1)) ≠ 0
      rw [htoB_c]
      exact (map_ne_zero_iff φr φr.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective U.S.OUnr _)).mpr
          fun h0 ↦ s.2 ((hmem_p s.1).mpr (RingHom.mem_ker.mpr h0)))
    let g_ηB : R_η →+* R_B :=
      IsLocalization.lift (M := (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl)
        (S := R_η) (g := (algebraMap B_ℂ R_B).comp (chartToB D' φ))
        fun s ↦ IsLocalization.map_units R_B ⟨chartToB D' φ s.1, hs_compl s⟩
    have hcomp_B : ψ_B.comp g_ηB = φ_T.comp D'.genericStalkHom :=
      IsLocalization.ringHom_ext
        (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl <|
        RingHom.ext fun a ↦ by
          change ψ_B (g_ηB (algebraMap Γ(Y, D'.W) R_η a)) =
            φ_T (D'.genericStalkHom (Y.presheaf.germ D'.W D'.genericPoint D'.genericPoint_mem a))
          rw [D'.genericStalkHom_germ, IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq]
          exact hqExp_compat a
    have hg_max : (maximalIdeal R_η).map g_ηB ≤ maximalIdeal R_B := by
      refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
      rw [Ideal.mem_comap]
      obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj
        (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl x
      have ha_ker : a ∈ RingHom.ker D'.evalHom := by
        by_contra hna
        have hu := IsLocalization.map_units R_η
          (⟨a, fun hm ↦ hna ((hmem_p a).mp hm)⟩ :
            (D'.hW.primeIdealOf ⟨D'.genericPoint, D'.genericPoint_mem⟩).asIdeal.primeCompl)
        rw [← hxs] at hu
        exact (mem_maximalIdeal _).mp hx (isUnit_of_mul_isUnit_left hu)
      have ha_mB : chartToB D' φ a ∈ 𝔪_B := by
        change FormalRingQ0Lat.constCoeffHom ℂ (qExp_ℂ (chartToB D' φ a)) = 0
        rw [htoB_c, RingHom.mem_ker.mp ha_ker, map_zero, map_zero]
      have hmul_B : g_ηB x * algebraMap B_ℂ R_B (chartToB D' φ s.1) =
          algebraMap B_ℂ R_B (chartToB D' φ a) := by
        have h1 := congrArg g_ηB hxs
        rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
      have hs_u : IsUnit (algebraMap B_ℂ R_B (chartToB D' φ s.1)) :=
        IsLocalization.map_units R_B ⟨chartToB D' φ s.1, hs_compl s⟩
      have ha_RB : algebraMap B_ℂ R_B (chartToB D' φ a) ∈ maximalIdeal R_B := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_B R_B]
        exact Ideal.mem_map_of_mem _ ha_mB
      rw [← hmul_B] at ha_RB
      simpa [mul_assoc, hs_u.mul_val_inv] using Ideal.mul_mem_right (↑hs_u.unit⁻¹) _ ha_RB
    obtain ⟨N, hN⟩ := exists_augIdeal_pow_le_genericStalk_map hg
      (isNormalScheme_yOrbUnr U 𝔫 o) D' hL_ne haug φ
    refine ⟨N, hN.trans ?_⟩
    rw [← hcomp_B, ← Ideal.map_map]
    exact Ideal.map_mono hg_max
  obtain ⟨x, hx⟩ := exists_loc_of_mul_eq_in_formalRingQ0Lat hg hL_ne pkg.S.ι_poly pkg.S.hfin_poly
    qExp_ℂ hqExp_ℂ hpow_B hden_ne hmul_p
  let x' : R_B := x
  obtain ⟨⟨a, s⟩, hxs⟩ := @IsLocalization.surj B_ℂ _ 𝔪_B.primeCompl R_B _ _ _ x'
  have hmul_s : p_r * qExp_ℂ s.1 = qExp_ℂ a := by
    have h1 := congrArg ψ_B hxs
    have hx' : ψ_B x' = p_r := hx
    rwa [map_mul, hx', IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
  have hrel_as : (qExp_ℂ a).1.1 * qE₀.1.1 = (qExp_ℂ s.1).1.1 * qE₁.1.1 := by
    have hT : qExp_ℂ a * qE₀ = qExp_ℂ s.1 * qE₁ := by
      rw [← hmul_s]; dsimp only [p_r]
      calc qE₁ * ((hE₀_unit.unit⁻¹ : Tℂˣ) : Tℂ) * qExp_ℂ s.1 * qE₀
          = qExp_ℂ s.1 * qE₁ * (qE₀ * ((hE₀_unit.unit⁻¹ : Tℂˣ) : Tℂ)) := by ring
        _ = qExp_ℂ s.1 * qE₁ := by rw [hE₀_unit.mul_val_inv, mul_one]
    exact congrArg (fun z ↦ z.1.1) hT
  have hcs_ne : FormalQSeries.constCoeffHom (qExp_ℂ s.1).1.1 ≠ 0 := s.2
  -- 4. Apply `gl2SmulFracℂ hδ` via `exists_twisted_qExp_compat` and compare constant terms.
  let C' : GenOrbitChartCompat U 𝔫 o D' :=
    ⟨C.g_q, C.hg_pos, C.cp, C.td, C.hM_le, C.hφ_spec⟩
  have hφ' : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO := (extendsιO_iff U φ).mp hφ
  obtain ⟨qa, ua, -, h1a, h2a⟩ := exists_twisted_qExp_compat U 𝔫 o D' C' φ hφ' γ hfix a
  obtain ⟨qs, us, hcs, h1s, h2s⟩ := exists_twisted_qExp_compat U 𝔫 o D' C' φ hφ' γ hfix s.1
  let fE₀ : HolomorphicHalfSpaceRing F := ⟨E₀, hE₀.1⟩
  let fE₁ : HolomorphicHalfSpaceRing F := ⟨E₁, hE₁.1⟩
  let fE₂ : HolomorphicHalfSpaceRing F := ⟨E₂, hE₂.1⟩
  have hc0 : CompatQFrac D'.M_hi (algebraMap _ _ qE₀.1.1) (algebraMap _ _ fE₀) :=
    compatQFrac_of_conv (classicalModularFormQSeries_isConvergent E even_six hE₀)
  have hc1 : CompatQFrac D'.M_hi (algebraMap _ _ qE₁.1.1) (algebraMap _ _ fE₁) :=
    compatQFrac_of_conv (classicalModularFormQSeries_isConvergent E even_six hE₁)
  have hc2 : CompatQFrac D'.M_hi (algebraMap _ _ qE₂.1.1) (algebraMap _ _ fE₂) :=
    compatQFrac_of_conv (classicalModularFormQSeries_isConvergent E even_six hE₂)
  have hu_eq : ua * algebraMap _ _ fE₀ = us * algebraMap _ _ fE₁ := by
    refine sub_eq_zero.mp ((compatQFrac_eq_zero_iff
      (compatQFrac_sub' (compatQFrac_mul' h1a hc0) (compatQFrac_mul' h1s hc1))).mp ?_)
    rw [← map_mul, ← map_mul, hrel_as, sub_self]
  have hslash_rel : gl2SmulHol hδ fE₁ * fE₂ = fE₀ * gl2SmulHol hδ fE₀ := by
    apply Subtype.ext; funext τ
    have hE1_sl : automorphyFactor 6 δ τ * E₁ (δ • τ) = E₀ τ := by
      change slash 6 δ (slash 6 δ⁻¹ E₀) τ = E₀ τ
      rw [← slash_mul 6 hδ_inv hδ, inv_mul_cancel, slash_one]
    change E₁ (δ • τ) * (automorphyFactor 6 δ τ * E₀ (δ • τ)) = E₀ τ * E₀ (δ • τ)
    linear_combination E₀ (δ • τ) * hE1_sl
  have hfE₀_ne : fE₀ ≠ 0 := fun h0 ↦ hE₀_ne (congrArg Subtype.val h0)
  have hd_ne : gl2SmulFracℂ hδ (algebraMap (HolomorphicHalfSpaceRing F) _ fE₀) ≠ 0 :=
    (map_ne_zero_iff _ (gl2SmulFracℂ hδ).injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfE₀_ne)
  have hu_tw : gl2SmulFracℂ hδ ua * algebraMap _ _ fE₂ =
      gl2SmulFracℂ hδ us * algebraMap _ _ fE₀ := by
    apply mul_right_cancel₀ hd_ne
    have h1 := congrArg (fun z ↦ gl2SmulFracℂ hδ z * algebraMap _ _ fE₂) hu_eq
    simp only [map_mul] at h1
    have h2 : gl2SmulFracℂ hδ (algebraMap _ _ fE₁) * algebraMap _ _ fE₂ =
        algebraMap _ _ fE₀ * gl2SmulFracℂ hδ (algebraMap _ _ fE₀) := by
      rw [gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap, ← map_mul, ← map_mul, hslash_rel]
    linear_combination h1 + gl2SmulFracℂ hδ us * h2
  have hq_tw : qa * qE₂.1.1 = qs * qE₀.1.1 := by
    apply IsFractionRing.injective (FormalQSeries F D'.M_hi ℂ)
      (FractionRing (FormalQSeries F D'.M_hi ℂ))
    rw [map_mul, map_mul]
    exact sub_eq_zero.mp ((compatQFrac_eq_zero_iff
      (compatQFrac_sub' (compatQFrac_mul' h2a hc2) (compatQFrac_mul' h2s hc0))).mpr
      (sub_eq_zero.mpr hu_tw))
  have hc_eq := congrArg FormalQSeries.constCoeffHom hq_tw
  rw [map_mul, map_mul, hqE₂_const, mul_zero, hqE₀_const, mul_one, hcs] at hc_eq
  exact hcs_ne hc_eq.symm

/-- Normalized factorization of any `γ : diamondOrbitSubgroup P 𝔫 c₀` fixing `sp.chart.section_`:
`γ = ⟨β', _⟩ * γ_s` where `β' ∈ Gamma P 𝔫 c₀ ∩ GammaPrincipal P 𝔨_{c₀} c₀` has `det β' = 1` and
`C.g_q⁻¹ * β' * C.g_q ∈ pkg.Γ_stab` (acting trivially on `yOrbμ` and `yOrbUnr`), and
`C.g_q⁻¹ * γ_s * C.g_q ∈ BorelPlus F`. -/
theorem exists_norm_stab_mul_borel_of_section_fix (hg : 2 ≤ Module.finrank ℚ F)
    {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫}
    {D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o)}
    {C : GenOrbitChartCompat U 𝔫 o D} {φ : FracHomℂ U.S.OUnr} (hφ : ExtendsιO U φ)
    (pkg : GenFormalChartSiegelPkg U 𝔫 o D C φ)
    (sp : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ChartTightenSpec D)
    (hU_fin : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      sp.chart.U.FiniteIndex)
    (haug : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CuspChartAugLocus sp.chart)
    (E : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ExactCuspStabilizer pkg.Γ_stab sp.chart.L sp.chart.M_hi sp.chart.hL
        sp.chart.U sp.chart.hU sp.chart.hUL)
    (hL_ne : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      sp.chart.L ≠ ⊥)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hfix : sp.chart.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom =
      sp.chart.section_) :
    let c₀ := orbitBaseClass 𝔫 o
    ∃ (β' : GL (Fin 2) F) (hβ'_gam : β' ∈ Gamma P 𝔫 c₀) (γ_s : diamondOrbitSubgroup P 𝔫 c₀),
      (β'.det : F) = 1 ∧
      β' ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀ ∧
      C.g_q⁻¹ * β' * C.g_q ∈ pkg.Γ_stab ∧
      yOrbActμ U.G 𝔫 c₀ (QuotientGroup.mk ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hβ'_gam⟩) = 1 ∧
      yOrbUnrAct U 𝔫 o (QuotientGroup.mk ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hβ'_gam⟩) = 1 ∧
      γ = ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hβ'_gam⟩ * γ_s ∧
      C.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C.g_q ∈ BorelPlus F := by
  let c₀ := orbitBaseClass 𝔫 o
  obtain ⟨α, hα, h10⟩ := exists_stab_mul_borel_of_section_fix hg hφ pkg sp hU_fin haug E hL_ne γ hfix
  obtain ⟨r, hdet, hgp, hgam, hstab⟩ := normalize_mem_stab pkg (pkg.Γ_stab.inv_mem hα)
  let β' := scalarUnitGL r⁻¹ * (C.g_q * α⁻¹ * C.g_q⁻¹)
  let βs : diamondOrbitSubgroup P 𝔫 c₀ := ⟨β', Gamma_le_diamondOrbitSubgroup P 𝔫 c₀ hgam⟩
  let γ_s : diamondOrbitSubgroup P 𝔫 c₀ := βs⁻¹ * γ
  refine ⟨β', hgam, γ_s, hdet, hgp, hstab,
    yOrbActμ_eq_one_of_mem_stab hg hφ pkg βs hstab,
    yOrbUnrAct_eq_one_of_mem_stab hg hφ pkg βs hstab,
    (mul_inv_cancel_left βs γ).symm,
    mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) γ_s.2.1) C.hg_pos, ?_⟩
  have hsc_inv : (scalarUnitGL r⁻¹)⁻¹ = scalarUnitGL r := by
    simp [scalarUnitGL, scalarGLF, ← map_inv]
  have hmat : C.g_q⁻¹ * (γ_s : GL (Fin 2) F) * C.g_q =
      scalarUnitGL r * (α * (C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q)) := by
    change C.g_q⁻¹ * ((scalarUnitGL r⁻¹ * (C.g_q * α⁻¹ * C.g_q⁻¹))⁻¹ * (γ : GL (Fin 2) F)) * C.g_q = _
    rw [mul_inv_rev, hsc_inv]
    dsimp only [scalarUnitGL]
    let rF := Units.map (algebraMap (𝓞 F) F).toMonoidHom r
    have hc1 := scalarGLF_mul_comm rF (C.g_q * α⁻¹ * C.g_q⁻¹)⁻¹
    have hc2 := scalarGLF_mul_comm rF C.g_q⁻¹
    calc C.g_q⁻¹ * ((C.g_q * α⁻¹ * C.g_q⁻¹)⁻¹ * scalarGLF rF * (γ : GL (Fin 2) F)) * C.g_q
        = C.g_q⁻¹ * (scalarGLF rF * (C.g_q * α⁻¹ * C.g_q⁻¹)⁻¹ * (γ : GL (Fin 2) F)) * C.g_q := by
            rw [← hc1]
      _ = (C.g_q⁻¹ * scalarGLF rF) * ((C.g_q * α⁻¹ * C.g_q⁻¹)⁻¹ * (γ : GL (Fin 2) F) * C.g_q) := by
            group
      _ = scalarGLF rF * (α * (C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q)) := by rw [← hc2]; group
  rw [hmat, Units.val_mul]
  simp only [scalarUnitGL, scalarGLF_coe, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply,
    smul_eq_mul, h10, mul_zero]

end StabCuspSep

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
