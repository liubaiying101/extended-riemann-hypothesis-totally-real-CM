module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.GenChartCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpEquiv
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CommonAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitFracAct
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitTwistedQExpCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.BorelQExpAux
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Mathlib.Algebra.CharP.Pi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI

/-!
# Equivariant `CompatQFrac` Lifting to `ℂ ⊗[OUnr] Γ(yOrbUnr, D.W)`

For a `GenOrbitChartCompat` chart `D` and `γ : diamondOrbitSubgroup P 𝔫 c₀` fixing `D.section_`,
constructs the twisted `q`-expansion `twistedChartQExpℂ` (with identical constant coefficient to
`chartQExpℂ`) and proves that every `b ∈ ℂ ⊗[OUnr] Γ(yOrbUnr, D.W)` admits a meromorphic function
`u ∈ Frac(HolomorphicHalfSpaceRing F)` compatible with `chartQExpℂ D φ b` such that `gl2SmulFracℂ hδ u`
is compatible with `twistedChartQExpℂ b` (where `δ = C.g_q⁻¹ * γ * C.g_q`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section CompatHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma qser_zero_iff_hol_zero {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {Q : FormalQSeries F M_q ℂ} {f : HolomorphicHalfSpaceRing F}
    (hc : IsConvergentQSeries Q f.1) : Q = 0 ↔ f = 0 := by
  constructor
  · rintro rfl; apply Subtype.ext; funext τ
    exact (hc τ).2.unique (isConvergentQSeries_zero (M := M_q) τ).2
  · rintro rfl; exact formalQSeries_eq_zero_of_isConvergentQSeries_zero hc

lemma compatQFrac_of_conv {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {Q : FormalQSeries F M_q ℂ} {f : HolomorphicHalfSpaceRing F}
    (hc : IsConvergentQSeries Q f.1) :
    letI : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
    CompatQFrac M_q (algebraMap _ _ Q) (algebraMap _ _ f) :=
  ⟨Q, 1, f, 1, one_ne_zero, one_ne_zero, hc, isConvergentQSeries_one,
    by rw [map_one, div_one], by rw [map_one, div_one]⟩

lemma compatQFrac_const' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (c : ℂ) :
    CompatQFrac M_q (algebraMap (FormalQSeries F M_q ℂ) _ (FormalQSeries.constHom c))
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) c) :=
  ⟨FormalQSeries.constHom c, 1, algebraMap ℂ (HolomorphicHalfSpaceRing F) c, 1,
    one_ne_zero, one_ne_zero, isConvergentQSeries_constHom c, isConvergentQSeries_one,
    by rw [map_one, div_one], by rw [map_one, div_one]; rfl⟩

lemma compatQFrac_add' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ + q₂) (u₁ + u₂) := by
  let _ : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  have hD₁' : algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ)) D₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₁
  have hD₂' : algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ)) D₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hD₂
  have hfD₁' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD₁ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD₁
  have hfD₂' : algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) fD₂ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hfD₂
  refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, fN₁ * fD₂ + fN₂ * fD₁, fD₁ * fD₂,
    mul_ne_zero hD₁ hD₂, mul_ne_zero hfD₁ hfD₂,
    (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
    hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, ?_⟩
  · rw [hq₁, hq₂, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]; field_simp [hD₁', hD₂']
  · rw [hu₁, hu₂, RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul]; field_simp [hfD₁', hfD₂']

lemma compatQFrac_mul' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ * q₂) (u₁ * u₂) := by
  let _ : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  refine ⟨N₁ * N₂, D₁ * D₂, fN₁ * fN₂, fD₁ * fD₂,
    mul_ne_zero hD₁ hD₂, mul_ne_zero hfD₁ hfD₂,
    hasSum_formalQSeries_mul hcN₁ hcN₂, hasSum_formalQSeries_mul hcD₁ hcD₂, ?_, ?_⟩
  · rw [hq₁, hq₂, RingHom.map_mul, RingHom.map_mul, div_mul_div_comm]
  · rw [hu₁, hu₂, RingHom.map_mul, RingHom.map_mul, div_mul_div_comm]

lemma compatQFrac_sub' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ - q₂) (u₁ - u₂) := by
  have hm := compatQFrac_const' (M_q := M_q) (-1)
  have hneg : CompatQFrac M_q (-q₂) (-u₂) := by
    simpa [map_neg, map_one] using compatQFrac_mul' hm h₂
  simpa [sub_eq_add_neg] using compatQFrac_add' h₁ hneg

lemma compatQFrac_div' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {q₁ q₂ u₁ u₂}
    (h₁ : CompatQFrac M_q q₁ u₁) (h₂ : CompatQFrac M_q q₂ u₂) :
    CompatQFrac M_q (q₁ / q₂) (u₁ / u₂) := by
  let _ : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  obtain ⟨N₁, D₁, fN₁, fD₁, hD₁, hfD₁, hcN₁, hcD₁, hq₁, hu₁⟩ := h₁
  obtain ⟨N₂, D₂, fN₂, fD₂, hD₂, hfD₂, hcN₂, hcD₂, hq₂, hu₂⟩ := h₂
  by_cases hN₂ : N₂ = 0
  · have hfN₂ : fN₂ = 0 := (qser_zero_iff_hol_zero hcN₂).mp hN₂
    rw [hq₂, hu₂, hN₂, hfN₂, map_zero, map_zero, zero_div, zero_div, div_zero, div_zero]
    simpa only [map_zero] using compatQFrac_const' (M_q := M_q) 0
  · have hfN₂ : fN₂ ≠ 0 := mt (qser_zero_iff_hol_zero hcN₂).mpr hN₂
    refine ⟨N₁ * D₂, D₁ * N₂, fN₁ * fD₂, fD₁ * fN₂,
      mul_ne_zero hD₁ hN₂, mul_ne_zero hfD₁ hfN₂,
      hasSum_formalQSeries_mul hcN₁ hcD₂, hasSum_formalQSeries_mul hcD₁ hcN₂, ?_, ?_⟩
    · rw [hq₁, hq₂, div_div_div_eq, map_mul, map_mul]
    · rw [hu₁, hu₂, div_div_div_eq, map_mul, map_mul]

lemma compatQFrac_of_le {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hle : (M₁ : FractionalIdeal (𝓞 F)⁰ F) ≤ M₂) {q u} (h : CompatQFrac M₁ q u) :
    CompatQFrac M₂ (formalQSeriesFracOfLe hle ℂ q) u := by
  let _ : IsDomain (FormalQSeries F M₁ ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M₂ ℂ) := isDomain_formalQSeries
  obtain ⟨N, D, fN, fD, -, hfD, hcN, hcD, hq, hu⟩ := h
  have hcD' := OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hle hcD
  have hD' : formalQSeriesOfLe hle ℂ D ≠ 0 := mt (qser_zero_iff_hol_zero hcD').mp hfD
  refine ⟨formalQSeriesOfLe hle ℂ N, formalQSeriesOfLe hle ℂ D, fN, fD, hD', hfD,
    OrbitQExp.isConvergentQSeries_formalQSeriesOfLe hle hcN, hcD', ?_, hu⟩
  rw [hq, map_div₀, formalQSeriesFracOfLe_algebraMap, formalQSeriesFracOfLe_algebraMap]

lemma gl2SmulFracℂ_comp_eq {g₁ g₂ : GL (Fin 2) F} (h₁ : g₁ ∈ GL2Plus F) (h₂ : g₂ ∈ GL2Plus F)
    (u : FractionRing (HolomorphicHalfSpaceRing F)) :
    gl2SmulFracℂ h₂ (gl2SmulFracℂ h₁ u) = gl2SmulFracℂ (mul_mem h₁ h₂) u := by
  refine RingHom.congr_fun (IsFractionRing.ringHom_ext (A := HolomorphicHalfSpaceRing F)
    (f1 := (gl2SmulFracℂ h₂).toRingHom.comp (gl2SmulFracℂ h₁).toRingHom)
    (f2 := (gl2SmulFracℂ (mul_mem h₁ h₂)).toRingHom) fun f ↦ ?_) u
  change gl2SmulFracℂ h₂ (gl2SmulFracℂ h₁ (algebraMap _ _ f)) =
    gl2SmulFracℂ (mul_mem h₁ h₂) (algebraMap _ _ f)
  rw [gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap, gl2SmulFracℂ_algebraMap]
  congr 1; apply Subtype.ext; funext τ
  change f.1 (g₁ • (g₂ • τ)) = f.1 ((g₁ * g₂) • τ)
  rw [gl2_mul_smul]

end CompatHelpers

section TwistedQExp

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma appLE_congr' {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    {V : Y.Opens} {U : X.Opens} (hf : U ≤ f ⁻¹ᵁ V) (hg : U ≤ g ⁻¹ᵁ V) :
    f.appLE V U hf = g.appLE V U hg := by cases h; rfl

/-- For any `γ : diamondOrbitSubgroup P 𝔫 c₀` fixing `D.section_`, and any
`b ∈ ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)`, there exists a `q`-series `q_b : FormalQSeries F D.M_hi ℂ`
with the same constant term as `chartQExpℂ D φ b`, and a meromorphic function `u` compatible with
`chartQExpℂ D φ b` such that `gl2SmulFracℂ hδ u` is compatible with `q_b`
(where `δ = C.g_q⁻¹ * γ * C.g_q`). -/
theorem exists_twisted_qExp_compat (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (D : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o))
    (C : GenOrbitChartCompat U 𝔫 o D)
    (φ : FractionRing U.S.OUnr →+* ℂ) (hφ : (complexOUnrHom U φ).comp U.S.toUnr = U.G.ιO)
    (γ : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hfix : D.section_ ≫ (yOrbUnrAct U 𝔫 o (QuotientGroup.mk γ)).asIso.hom = D.section_)
    (b : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
      letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
      ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
    letI : Algebra U.S.OUnr Γ(yOrbUnr U 𝔫 o, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
    letI : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    let δ : GL (Fin 2) F := C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q
    have hδ : δ ∈ GL2Plus F := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) γ.2.1) C.hg_pos
    ∃ (q_b : FormalQSeries F D.M_hi ℂ) (u : FractionRing (HolomorphicHalfSpaceRing F)),
      FormalQSeries.constCoeffHom q_b = FormalQSeries.constCoeffHom (chartQExpℂ D φ b).1.1 ∧
      CompatQFrac D.M_hi (algebraMap _ _ (chartQExpℂ D φ b).1.1) u ∧
      CompatQFrac D.M_hi (algebraMap _ _ q_b) (gl2SmulFracℂ hδ u) := by
  classical
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsDomain U.G.OGlob := U.G.isDomain_OGlob; let _ : IsDomain (FormalQSeries F C.cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F C.cp.M_big U.S.OUnr) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F C.cp.M_big ℂ) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F D.M_hi U.S.OUnr) := isDomain_formalQSeries; let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
  let c₀ := orbitBaseClass 𝔫 o; let Y := yOrbUnr U 𝔫 o
  let _ : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀; let _ : AlgebraicGeometry.IsIntegral Y := isIntegral_yOrbUnr U 𝔫 o
  let _ : IrreducibleSpace Y := @AlgebraicGeometry.irreducibleSpace_of_isIntegral Y (isIntegral_yOrbUnr U 𝔫 o)
  let _ : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o; let _ : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
  let φO := complexOUnrHom U φ; have hφO_inj : Function.Injective φO := complexOUnrHom_injective U φ
  let h : OrbitG0 U.G 𝔫 c₀ := QuotientGroup.mk γ; let σ : Y ⟶ Y := (yOrbUnrAct U 𝔫 o h).asIso.hom
  let δ : GL (Fin 2) F := C.g_q⁻¹ * (γ : GL (Fin 2) F) * C.g_q
  have hδ : δ ∈ GL2Plus F := mul_mem (mul_mem ((GL2Plus F).inv_mem C.hg_pos) γ.2.1) C.hg_pos
  let FF_q : Y.functionField →+* FractionRing (FormalQSeries F C.cp.M_big ℂ) :=
    (mapFracFormalQSeriesRing C.cp.M_big hφO_inj).comp (yOrbUnrQExpO U 𝔫 o C.td)
  let σ_ff : Y.functionField →+* Y.functionField := (dominantFunctionFieldMap σ).hom
  let P_ff (x : Y.functionField) : Prop :=
    ∃ u : FractionRing (HolomorphicHalfSpaceRing F),
      CompatQFrac C.cp.M_big (FF_q x) u ∧ CompatQFrac C.cp.M_big (FF_q (σ_ff x)) (gl2SmulFracℂ hδ u)
  have hcomp_φ : (mapFracFormalQSeriesRing C.cp.M_big hφO_inj).comp
      (mapFracFormalQSeriesRing C.cp.M_big U.S.toUnr_injective) =
      mapFracFormalQSeriesRing C.cp.M_big U.G.hιO :=
    IsFractionRing.ringHom_ext (A := FormalQSeries F C.cp.M_big U.G.OGlob) fun f ↦ by
      simp only [RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]
      congr 1; ext ν; exact RingHom.congr_fun hφ (f.coeff ν)
  have hP_glob (z : (yOrbμ U.G 𝔫 c₀).functionField) :
      P_ff ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom z) := by
    let x_tw := yOrbμFunctionFieldEquiv U.G 𝔫 c₀ z
    refine ⟨gl2SmulFracℂ C.hg_pos (orbitTwistedToFracℂ U.G 𝔫 c₀ x_tw), ?_, ?_⟩
    · dsimp only [FF_q, RingHom.comp_apply]
      rw [yOrbUnrQExpO_toGlobal, ← RingHom.comp_apply, hcomp_φ]
      exact td_qExpO_compat U.G 𝔫 c₀ C.hg_pos C.td x_tw
    · have hact_comm : σ ≫ yOrbUnrToGlobal U 𝔫 o =
          yOrbUnrToGlobal U 𝔫 o ≫ (yOrbActμ U.G 𝔫 c₀ h).asIso.hom := pullback.lift_fst _ _ _
      have hff_act : σ_ff ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom z) =
          (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            ((dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom).hom z) := by
        change (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o) ≫ dominantFunctionFieldMap σ) z =
          (dominantFunctionFieldMap (yOrbActμ U.G 𝔫 c₀ h).asIso.hom ≫
            dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)) z
        rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
          dominantFunctionFieldMap_congr' hact_comm]
      have hsm_eq : gl2SmulFracℂ hδ (gl2SmulFracℂ C.hg_pos (orbitTwistedToFracℂ U.G 𝔫 c₀ x_tw)) =
          gl2SmulFracℂ C.hg_pos (orbitTwistedToFracℂ U.G 𝔫 c₀ (orbitTwistedFieldAct U.G 𝔫 c₀ h x_tw)) := by
        rw [orbitTwistedToFracℂ_act U.G 𝔫 c₀ γ x_tw,
          gl2SmulFracℂ_comp_eq C.hg_pos hδ, gl2SmulFracℂ_comp_eq γ.2.1 C.hg_pos]
        have hgd : C.g_q * δ = (γ : GL (Fin 2) F) * C.g_q := by dsimp only [δ]; group
        have hc : ∀ {g₁ g₂ : GL (Fin 2) F}, g₁ = g₂ → ∀ (h₁ : g₁ ∈ GL2Plus F) (h₂ : g₂ ∈ GL2Plus F),
            gl2SmulFracℂ h₁ = gl2SmulFracℂ h₂ := by intro _ _ he _ _; cases he; rfl
        exact DFunLike.congr_fun (hc hgd _ _) _
      dsimp only [FF_q, RingHom.comp_apply]
      rw [hff_act, yOrbUnrQExpO_toGlobal, ← RingHom.comp_apply, hcomp_φ,
        yOrbμFunctionFieldEquiv_act U.G 𝔫 c₀ h, hsm_eq]
      exact td_qExpO_compat U.G 𝔫 c₀ C.hg_pos C.td _
  have hP_const (r : U.S.OUnr) : P_ff (toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint Y) r) := by
    have hact_r : σ_ff (toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint Y) r) =
        toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint Y) r := by
      have htop : σ.app ⊤ ≫ Y.germToFunctionField (σ ⁻¹ᵁ ⊤) = σ.appTop ≫ Y.germToFunctionField ⊤ := by
        simp [Scheme.Hom.appTop]
      change ((yOrbUnrBase U 𝔫 o).appTop ≫ Y.germToFunctionField ⊤ ≫
        dominantFunctionFieldMap σ).hom ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom r) = _
      rw [germToFunctionField_comp_dominantFunctionFieldMap, htop, ← Category.assoc,
        ← Scheme.Hom.comp_appTop, yOrbUnrAct_over U 𝔫 o h]; rfl
    have hq_r : FF_q (toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint Y) r) =
        algebraMap (FormalQSeries F C.cp.M_big ℂ) _ (FormalQSeries.constHom (φO r)) := by
      dsimp only [FF_q, RingHom.comp_apply]
      rw [yOrbUnrQExpO_const, mapFracFormalQSeriesRing_algebraMap, OrbitQExp.mapFormalQSeries_constHom]
    refine ⟨algebraMap ℂ _ (φO r), hq_r.symm ▸ compatQFrac_const' (φO r), ?_⟩
    rw [hact_r, hq_r, gl2SmulFracℂ_complex]; exact compatQFrac_const' (φO r)
  have hP_all (x : Y.functionField) : P_ff x := by
    let W_μ := (yOrbAffineChart U 𝔫 o).1; let W_unr := yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ W_μ
    have hW_aff := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).1; have hW_mem := (yOrbUnrChart_isAffine_and_mem U 𝔫 o).2
    let _ : Nonempty W_μ := ⟨⟨genericPoint (yOrbμ U.G 𝔫 c₀), (yOrbAffineChart U 𝔫 o).2.2⟩⟩
    let _ : Nonempty W_unr := ⟨⟨genericPoint Y, hW_mem⟩⟩
    have hP_sec (s : Γ(Y, W_unr)) : P_ff ((Y.germToFunctionField W_unr).hom s) := by
      let _ : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
      let _ : Module U.G.OGlob U.S.OUnr := Algebra.toModule
      let _ := openAlgebraO (yOrbBaseμ U.G 𝔫 c₀) W_μ
      let _ := bcOpenAlgebraO (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr
      let e_w := pullbackTensorEquivOfIsAffineOpen (yOrbBaseμ U.G 𝔫 c₀) (R' := U.S.OUnr)
        (yOrbAffineChart U 𝔫 o).2.1
      obtain ⟨t, rfl⟩ := e_w.surjective s
      induction t using TensorProduct.inductionOn with
      | add v₁ v₂ hv₁ hv₂ =>
        obtain ⟨u₁, h1a, h1b⟩ := hv₁; obtain ⟨u₂, h2a, h2b⟩ := hv₂
        refine ⟨u₁ + u₂, ?_, ?_⟩
        · simpa only [map_add] using compatQFrac_add' h1a h2a
        · simpa only [map_add] using compatQFrac_add' h1b h2b
      | tmul s₀ r =>
        have hm : e_w (s₀ ⊗ₜ[U.G.OGlob] r) =
            (yOrbUnrToGlobal U 𝔫 o).app W_μ s₀ * toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r :=
          pullbackTensorHom_tmul (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_μ s₀ r
        have hg_l : (Y.germToFunctionField W_unr).hom ((yOrbUnrToGlobal U 𝔫 o).app W_μ s₀) =
            (dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
              (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀) :=
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap
            (yOrbUnrToGlobal U 𝔫 o) W_μ) s₀).symm
        have hg_r : (Y.germToFunctionField W_unr).hom
              (toOpenR' (yOrbBaseμ U.G 𝔫 c₀) U.S.OUnr W_unr r) =
            toStalkO (yOrbUnrBase U 𝔫 o) (genericPoint Y) r := by
          change (Y.presheaf.map (homOfLE le_top).op ≫ Y.presheaf.germ W_unr (genericPoint Y) hW_mem)
            (toGlobalO (yOrbUnrBase U 𝔫 o) r) = _; rw [Y.presheaf.germ_res]; rfl
        obtain ⟨u₁, h1a, h1b⟩ := hP_glob (((yOrbμ U.G 𝔫 c₀).germToFunctionField W_μ).hom s₀)
        obtain ⟨u₂, h2a, h2b⟩ := hP_const r
        refine ⟨u₁ * u₂, ?_, ?_⟩
        · rw [hm, map_mul, hg_l, hg_r, map_mul]; exact compatQFrac_mul' h1a h2a
        · rw [hm, map_mul, hg_l, hg_r, map_mul, map_mul, map_mul]; exact compatQFrac_mul' h1b h2b
    let _ : Algebra Γ(Y, W_unr) Y.functionField := (Y.germToFunctionField W_unr).hom.toAlgebra
    have _ : IsFractionRing Γ(Y, W_unr) Y.functionField :=
      functionField_isFractionRing_of_isAffineOpen _ W_unr hW_aff
    obtain ⟨s₁, s₂, -, hs⟩ := IsFractionRing.div_surjective (A := Γ(Y, W_unr)) x
    obtain ⟨u₁, h1a, h1b⟩ := hP_sec s₁; obtain ⟨u₂, h2a, h2b⟩ := hP_sec s₂
    rw [← hs]
    exact ⟨u₁ / u₂, by rw [map_div₀]; exact compatQFrac_div' h1a h2a,
      by rw [map_div₀, map_div₀, map_div₀]; exact compatQFrac_div' h1b h2b⟩
  have hσc : σ D.c = D.c := by
    have h := congrArg (fun f : Spec (.of U.S.OUnr) ⟶ Y ↦ f (closedPoint U.S.OUnr)) hfix
    change σ (D.section_ (closedPoint U.S.OUnr)) = D.section_ (closedPoint U.S.OUnr) at h
    rwa [D.section_closedPoint] at h
  have hc' : D.c ∈ σ ⁻¹ᵁ D.W := by change σ D.c ∈ D.W; rw [hσc]; exact D.hc_mem
  let _ : Nonempty (σ ⁻¹ᵁ D.W : Y.Opens) := ⟨⟨D.c, hc'⟩⟩
  let FF_D : Y.functionField →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
    (formalQSeriesFracOfLe C.hM_le ℂ).comp FF_q
  have hstalk (r : Y.presheaf.stalk D.c) :
      algebraMap (FormalQSeries F D.M_hi ℂ) _ (TateCuspData.mapFormalQSeries φO (D.ψ r).1.1) =
        FF_D ((Y.presheaf.stalkSpecializes (genericPoint_specializes D.c)).hom r) := by
    let _ := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨D.c, D.hc_mem⟩
    let _ := D.hW.isLocalization_stalk ⟨D.c, D.hc_mem⟩
    let L1 : Y.presheaf.stalk D.c →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
      (algebraMap _ _).comp ((TateCuspData.mapFormalQSeries φO).comp
        (((FormalRingQ0 D.M_hi D.U D.hU U.S.OUnr).subtype.comp
          (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL U.S.OUnr).subtype).comp D.ψ))
    let L2 : Y.presheaf.stalk D.c →+* FractionRing (FormalQSeries F D.M_hi ℂ) :=
      FF_D.comp (Y.presheaf.stalkSpecializes (genericPoint_specializes D.c)).hom
    have heq : L1 = L2 := IsLocalization.ringHom_ext (D.hW.primeIdealOf ⟨D.c, D.hc_mem⟩).asIdeal.primeCompl
      (RingHom.ext fun a ↦ by
        have hga : algebraMap Γ(Y, D.W) (Y.presheaf.stalk D.c) a =
            Y.presheaf.germ D.W D.c D.hc_mem a :=
          RingHom.congr_fun (TopCat.Presheaf.stalk_open_algebraMap Y.presheaf ⟨D.c, D.hc_mem⟩) a
        change L1 (algebraMap _ _ a) = L2 (algebraMap _ _ a); rw [hga]
        change algebraMap _ _ (TateCuspData.mapFormalQSeries φO (D.ψ (Y.presheaf.germ D.W D.c D.hc_mem a)).1.1) =
          FF_D ((Y.presheaf.stalkSpecializes (genericPoint_specializes D.c)).hom
            (Y.presheaf.germ D.W D.c D.hc_mem a))
        rw [D.hψ_germ a, TopCat.Presheaf.germ_stalkSpecializes_apply,
          ← mapFracFormalQSeriesRing_algebraMap D.M_hi hφO_inj, C.hφ_spec a]
        exact formalQSeriesFracOfLe_comm_mapFrac C.hM_le hφO_inj _)
    exact RingHom.congr_fun heq r
  let _ : Algebra U.S.OUnr ℂ := (complexBaseHom U.S.OUnr φ).toAlgebra
  let _ : Algebra U.S.OUnr Γ(Y, D.W) := openAlgebraO (yOrbUnrBase U 𝔫 o) D.W
  induction b using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨qx, ux, hcx, h1x, h2x⟩ := hx
    obtain ⟨qy, uy, hcy, h1y, h2y⟩ := hy
    refine ⟨qx + qy, ux + uy, ?_, ?_, ?_⟩
    · rw [map_add, map_add, hcx, hcy]; exact (map_add _ _ _).symm
    · have hadd : (chartQExpℂ D φ (x + y)).1.1 = (chartQExpℂ D φ x).1.1 + (chartQExpℂ D φ y).1.1 := by
        rw [map_add]; rfl
      rw [hadd, map_add]; exact compatQFrac_add' h1x h1y
    · simpa only [map_add] using compatQFrac_add' h2x h2y
  | tmul c a =>
    let qa : FormalQSeries F D.M_hi ℂ :=
      TateCuspData.mapFormalQSeries φO (D.ψ (Y.presheaf.germ (σ ⁻¹ᵁ D.W) D.c hc' (σ.app D.W a))).1.1
    obtain ⟨ua, h1a, h2a⟩ := hP_all ((Y.germToFunctionField D.W).hom a)
    have hsplit : (c ⊗ₜ[U.S.OUnr] a : ℂ ⊗[U.S.OUnr] Γ(Y, D.W)) =
        algebraMap ℂ (ℂ ⊗[U.S.OUnr] Γ(Y, D.W)) c * chartToB D φ a := by
      change c ⊗ₜ[U.S.OUnr] a = (c ⊗ₜ[U.S.OUnr] 1) * (1 ⊗ₜ[U.S.OUnr] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hq_ca : (chartQExpℂ D φ (c ⊗ₜ[U.S.OUnr] a)).1.1 =
        FormalQSeries.constHom c * (chartQExpℂ D φ (chartToB D φ a)).1.1 := by
      rw [hsplit, map_mul, chartQExpℂ_algebraMap]; rfl
    refine ⟨FormalQSeries.constHom c * qa, algebraMap ℂ _ c * ua, ?_, ?_, ?_⟩
    · rw [hq_ca, map_mul, map_mul]; congr 1
      have hsec_eq : D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ D.W) D.c hc' (σ.app D.W a)) =
          D.evalStalkHom (Y.presheaf.germ D.W D.c D.hc_mem a) := by
        rw [← section_appLE_eq_evalStalkHom D hc' (σ.app D.W a),
          ← section_appLE_eq_evalStalkHom D D.hc_mem a]
        have hcomp : σ.app D.W ≫ D.section_.appLE (σ ⁻¹ᵁ D.W) ⊤
              (spec_preimage_eq_top_of_closedPoint_mem D.section_ (D.section_closedPoint.symm ▸ hc')) =
            (D.section_ ≫ σ).appLE D.W ⊤
              (spec_preimage_eq_top_of_closedPoint_mem _ (by rw [hfix, D.section_closedPoint]; exact D.hc_mem)) := by
          simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app]; exact (Category.assoc _ _ _).symm
        rw [appLE_congr' hfix] at hcomp
        exact ConcreteCategory.congr_hom (hcomp =≫ (Scheme.ΓSpecIso (.of U.S.OUnr)).hom) a
      have h1 : FormalQSeries.constCoeffHom qa =
          φO (D.evalStalkHom (Y.presheaf.germ (σ ⁻¹ᵁ D.W) D.c hc' (σ.app D.W a))) := rfl
      have h2 : FormalQSeries.constCoeffHom (chartQExpℂ D φ (chartToB D φ a)).1.1 =
          φO (D.evalStalkHom (Y.presheaf.germ D.W D.c D.hc_mem a)) := by
        rw [chartQExpℂ_compat]
        change φO (FormalQSeries.constCoeffHom (D.φ a).1.1) =
          φO (FormalQSeries.constCoeffHom (D.ψ (Y.presheaf.germ D.W D.c D.hc_mem a)).1.1)
        rw [D.hψ_germ a]
      rw [h1, h2, hsec_eq]
    · rw [hq_ca, map_mul, chartToB_qExp_eq_yOrbUnrQExpO U 𝔫 o D C φ a]
      exact compatQFrac_mul' (compatQFrac_const' c) (compatQFrac_of_le C.hM_le h1a)
    · rw [map_mul, map_mul, gl2SmulFracℂ_complex]
      refine compatQFrac_mul' (compatQFrac_const' c) ?_
      have hqa : algebraMap (FormalQSeries F D.M_hi ℂ) _ qa =
          FF_D (σ_ff ((Y.germToFunctionField D.W).hom a)) := by
        rw [hstalk, TopCat.Presheaf.germ_stalkSpecializes_apply]
        exact congrArg FF_D
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap σ D.W) a).symm
      rw [hqa]; exact compatQFrac_of_le C.hM_le h2a

end TwistedQExp

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
