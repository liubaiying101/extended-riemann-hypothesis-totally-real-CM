module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.FiniteCoverCuspLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.CommensurableBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.FormalCuspChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChartHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQNormal
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.CongUnitBasics
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.Tactic.HaveI

/-!
# Canonical `FormalCuspChartData` on `yOrbUnr U 𝔫 o`

Combines commensurable lattice-refinement integrality (`isIntegral_formalRingQ0LatOfLeUnitLe`),
general-`γ` Galois descent (`exists_orbitTwistedQExpData`), standard-`∞` compatibility
(`yOrbUnrQExpO_comp_yOrbUnrToTame`), and `FormalCuspChartData.ofFiniteCover` to construct
`canonCuspChart_yOrbUnr` (with `canonCuspChart_yOrbUnr_φ_spec`) for all primes `p` (including `p = 2`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section YOrbUnrCuspChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

lemma yOrbUnrChartSection_exists (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j
    let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
    let D_Z := canonYTameUnrChart U hg c_q
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      ∃ t : YOrbUnrChartT U 𝔫 o j,
        algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ t.1.1 =
          formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
            (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) := by
  intro c_q ref cp td D_Z W_Y a
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  have : IsIntegrallyClosed (FormalQSeries F ref.M_hi U.S.OUnr) :=
    isIntegrallyClosed_formalQSeries_of_dvr
  have : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  let Φ := (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr).comp (yOrbUnrQExpO U 𝔫 o td)
  let ψ_Z : Γ(Y_tame_unr U c_q, D_Z.W) →+* FormalQSeries F ref.M_hi U.S.OUnr :=
    (formalQSeriesOfLe ref.hM₀_le U.S.OUnr).comp
      (((FormalRingQ0 _ _ _ U.S.OUnr).subtype.comp
        (FormalRingQ0Lat _ _ _ _ _ _ U.S.OUnr).subtype).comp D_Z.φ)
  have hInt : letI : Algebra Γ(Y_tame_unr U c_q, D_Z.W) Γ(yOrbUnr U 𝔫 o, W_Y) :=
      ((yOrbUnrToTame U 𝔫 o j).app D_Z.W).hom.toAlgebra
      IsIntegral Γ(Y_tame_unr U c_q, D_Z.W) a :=
    letI : Algebra Γ(Y_tame_unr U c_q, D_Z.W) Γ(yOrbUnr U 𝔫 o, W_Y) :=
      ((yOrbUnrToTame U 𝔫 o j).app D_Z.W).hom.toAlgebra
    ((yOrbUnrToTame U 𝔫 o j).finite_app D_Z.W D_Z.hW).to_isIntegral a
  have hcomp : (algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _).comp ψ_Z =
      (Φ.comp ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom).comp
        ((yOrbUnrToTame U 𝔫 o j).app D_Z.W).hom :=
    RingHom.ext fun b ↦ (yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j td ref.hM₁_le ref.hM₀_le b).symm
  obtain ⟨f, hf⟩ := exists_integral_lift_in_domain ((yOrbUnrToTame U 𝔫 o j).app D_Z.W).hom
    ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom Φ ψ_Z hcomp a hInt
  have hf_unit (v : yOrbUnrChartU U 𝔫 o j) :
      FormalQSeries.smulUnit v.1 (yOrbUnrChartU_le_totPos U 𝔫 o j v.2) f = f := by
    obtain ⟨u, hu, hu2⟩ := (sqCongUnitSubgroup_eq_map (F := F) cp.C_unit ▸ v.2.2 :
      v.1 ∈ (congUnitSubgroup (F := F) cp.C_unit).map (powMonoidHom 2))
    have hu2' : u ^ 2 = v.1 := hu2
    exact formalQSeries_smulUnit_eq_of_frac ref.hM₁_le f _ hf v.1 u
      (yOrbUnrChartU_le_totPos U 𝔫 o j v.2)
      (hu2'.symm ▸ yOrbUnrChartU_le_totPos U 𝔫 o j v.2)
      hu2' (yOrbUnrQExpO_unit U 𝔫 o td u hu _)
  exact ⟨⟨⟨f, hf_unit⟩, fun ν hν ↦ absurd ν.2.1 hν⟩, hf⟩

/-- Chart-level section hom `Γ(yOrbUnr, yOrbUnrToTame ⁻¹ᵁ D_Z.W) →+* YOrbUnrChartT`. -/
def yOrbUnrChartSectionHom (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Γ(yOrbUnr U 𝔫 o, yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ (canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).W) →+*
      YOrbUnrChartT U 𝔫 o j :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI := isIntegral_yOrbUnr U 𝔫 o
  let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  let ιT : YOrbUnrChartT U 𝔫 o j →+* FractionRing (FormalQSeries F ref.M_hi U.S.OUnr) :=
    (algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _).comp
      ((FormalRingQ0 _ _ _ U.S.OUnr).subtype.comp (FormalRingQ0Lat _ _ _ _ _ _ U.S.OUnr).subtype)
  let Φ : Γ(yOrbUnr U 𝔫 o, W_Y) →+* FractionRing (FormalQSeries F ref.M_hi U.S.OUnr) :=
    ((formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr).comp (yOrbUnrQExpO U 𝔫 o td)).comp
      ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom
  ringHomOfSpecLift ιT
    ((IsFractionRing.injective (FormalQSeries F ref.M_hi U.S.OUnr)
      (FractionRing (FormalQSeries F ref.M_hi U.S.OUnr))).comp
      (Subtype.val_injective.comp Subtype.val_injective))
    Φ (yOrbUnrChartSection_exists U hg 𝔫 o j hpr)

lemma yOrbUnrChartSectionHom_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o; let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
    let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (yOrbUnrChartSectionHom U hg 𝔫 o j hpr a).1.1 =
        formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a)) :=
  fun a ↦ (yOrbUnrChartSection_exists U hg 𝔫 o j hpr a).choose_spec

theorem yOrbUnrChartSectionHom_injective (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Function.Injective (yOrbUnrChartSectionHom U hg 𝔫 o j hpr) := by
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j
  let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  exact injective_of_comp_spec (yOrbUnrChartSectionHom U hg 𝔫 o j hpr)
    (fun t : YOrbUnrChartT U 𝔫 o j ↦
      algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) (FractionRing (FormalQSeries F ref.M_hi U.S.OUnr)) t.1.1)
    ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom
    (yOrbUnrQExpO U 𝔫 o td)
    (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr)
    ((yOrbUnr U 𝔫 o).germToFunctionField_injective W_Y)
    (yOrbUnrQExpO U 𝔫 o td).injective
    (formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr).injective
    (yOrbUnrChartSectionHom_spec U hg 𝔫 o j hpr)

theorem yOrbUnr_isFractionRing_W_Y (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    letI : Algebra Γ(yOrbUnr U 𝔫 o, W_Y) (yOrbUnr U 𝔫 o).functionField :=
      ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom.toAlgebra
    IsFractionRing Γ(yOrbUnr U 𝔫 o, W_Y) (yOrbUnr U 𝔫 o).functionField := by
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  have : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : Algebra Γ(yOrbUnr U 𝔫 o, W_Y) (yOrbUnr U 𝔫 o).functionField :=
    ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom.toAlgebra
  exact functionField_isFractionRing_of_isAffineOpen (yOrbUnr U 𝔫 o) W_Y (D_Z.hW.preimage _)

/-- Function-field `q`-expansion `qExpK : K(yOrbUnr U 𝔫 o) →+* Frac(YOrbUnrChartT U 𝔫 o j)`. -/
def qExpK_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
    (yOrbUnr U 𝔫 o).functionField →+* FractionRing (YOrbUnrChartT U 𝔫 o j) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI := isIntegral_yOrbUnr U 𝔫 o
  letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
  letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  liftToFrac ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom
    (yOrbUnr_isFractionRing_W_Y U hg 𝔫 o j)
    (yOrbUnrChartSectionHom U hg 𝔫 o j hpr)
    (yOrbUnrChartSectionHom_injective U hg 𝔫 o j hpr)

theorem qExpK_yOrbUnr_germ (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
    let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
    let W_Y := yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W
    letI : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    ∀ a : Γ(yOrbUnr U 𝔫 o, W_Y),
      qExpK_yOrbUnr U hg 𝔫 o j hpr (((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom a) =
        algebraMap (YOrbUnrChartT U 𝔫 o j) _ (yOrbUnrChartSectionHom U hg 𝔫 o j hpr a) := by
  intro D_Z W_Y a
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  have : Nonempty W_Y := nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  exact liftToFrac_germ ((yOrbUnr U 𝔫 o).germToFunctionField W_Y).hom
    (yOrbUnr_isFractionRing_W_Y U hg 𝔫 o j)
    (yOrbUnrChartSectionHom U hg 𝔫 o j hpr)
    (yOrbUnrChartSectionHom_injective U hg 𝔫 o j hpr) a

theorem yOrbUnrChart_iotaT_isIntegral (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let D_Z := canonYTameUnrChart U hg c_q
    let ref := yOrbUnrChartRefine U 𝔫 o j
    have hL_le : rmLevelTorsionQSubmodule (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) ≤
        yOrbUnrChartL U 𝔫 o j := fun _ hν ↦ ref.hM₀_le hν
    (formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le (U₁ := yOrbUnrChartU U 𝔫 o j) inf_le_left
      (hL₀ := D_Z.hL) (hL₁ := le_rfl) (hU₀ := D_Z.hU)
      (hUL₀ := D_Z.hUL) (hUL₁ := yOrbUnrChartL_smul U 𝔫 o j) U.S.OUnr).IsIntegral := by
  intro c_q D_Z ref hL_le
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : CharZero U.S.OUnr := U.S.charZero_oUnr
  have : (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F)
      (C := (yOrbUnrStdCuspParams U 𝔫 o j).C_unit) (yOrbUnrStdCuspParams U 𝔫 o j).hC_unit.ne'
  have : ((yOrbUnrChartU U 𝔫 o j).subgroupOf
      (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q))).FiniteIndex :=
    subgroupOf_inf_finiteIndex
      (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q))
      (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit)
  have hd_mem' : ∀ ν ∈ yOrbUnrChartL U 𝔫 o j,
      (ref.d_lat : ℤ) • ν ∈ rmLevelTorsionQSubmodule (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) :=
    fun ν hν ↦ by simpa [zsmul_eq_mul] using ref.hd_mem ν hν
  exact isIntegral_formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le ref.hd_pos hd_mem' inf_le_left U.S.OUnr

theorem canonCuspChart_yOrbUnr_hqExpK (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
    let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let D_Z := canonYTameUnrChart U hg c_q
    let ref := yOrbUnrChartRefine U 𝔫 o j
    have hL_le : D_Z.L ≤ yOrbUnrChartL U 𝔫 o j := fun _ hν ↦ ref.hM₀_le hν
    let ι_T : D_Z.T →+* YOrbUnrChartT U 𝔫 o j :=
      formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le inf_le_left U.S.OUnr
    letI : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W) :=
      nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
    ∀ b : Γ(Y_tame_unr U c_q, D_Z.W),
      qExpK_yOrbUnr U hg 𝔫 o j hpr ((yOrbUnr U 𝔫 o).germToFunctionField
        (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W) ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b)) =
        algebraMap (YOrbUnrChartT U 𝔫 o j) _ (ι_T (D_Z.φ b)) := by
  intro c_q D_Z ref hL_le ι_T b
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  have : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W) :=
    nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  rw [qExpK_yOrbUnr_germ U hg 𝔫 o j hpr ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b)]
  congr 1
  have : IsDomain (FormalQSeries F (yOrbUnrStdCuspParams U 𝔫 o j).M_big U.S.OUnr) :=
    isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  apply Subtype.ext; apply Subtype.ext
  apply IsFractionRing.injective (FormalQSeries F ref.M_hi U.S.OUnr)
    (FractionRing (FormalQSeries F ref.M_hi U.S.OUnr))
  rw [yOrbUnrChartSectionHom_spec U hg 𝔫 o j hpr ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b),
    yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j (yOrbUnrStdTwistedQExp U 𝔫 o j hpr)
      ref.hM₁_le ref.hM₀_le b]
  rfl

/-- **Unconditional `FormalCuspChartData` on `yOrbUnr U 𝔫 o`** at the standard `∞`-cusp (all primes `p`,
including `p = 2`), assembled from WP3c (`isIntegral_formalRingQ0LatOfLeUnitLe`), WP3a (`yOrbUnrQExpO`),
and `FormalCuspChartData.ofFiniteCover`. -/
def canonCuspChart_yOrbUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 o) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI := isIntegral_yOrbUnr U 𝔫 o
  letI : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  letI : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  letI : IsLocallyNoetherian (Y_tame_unr U c_q) := isLocallyNoetherian_Y_tame_unr U c_q
  letI : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  letI : CharZero U.S.OUnr := U.S.charZero_oUnr
  let D_Z := canonYTameUnrChart U hg c_q
  let ref := yOrbUnrChartRefine U 𝔫 o j
  have hL_le : D_Z.L ≤ yOrbUnrChartL U 𝔫 o j := fun _ hν ↦ ref.hM₀_le hν
  letI : (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F)
      (C := (yOrbUnrStdCuspParams U 𝔫 o j).C_unit) (yOrbUnrStdCuspParams U 𝔫 o j).hC_unit.ne'
  letI : ((yOrbUnrChartU U 𝔫 o j).subgroupOf D_Z.U).FiniteIndex :=
    subgroupOf_inf_finiteIndex D_Z.U (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit)
  letI : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  let ι_T : D_Z.T →+* YOrbUnrChartT U 𝔫 o j :=
    formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le inf_le_left U.S.OUnr
  D_Z.ofFiniteCover (ringKrullDim_stalk_le_canonYTameUnrChart U hg c_q)
    (isNormalScheme_yOrbUnr U 𝔫 o)
    (fun x ↦ isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) x)
    (yOrbUnrToTame U 𝔫 o j) (yOrbUnrToTame_base U 𝔫 o j)
    (nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩)
    ι_T
    (formalRingQ0LatOfLeUnitLe_injective hL_le ref.hM₀_le inf_le_left U.S.OUnr)
    (yOrbUnrChart_iotaT_isIntegral U hg 𝔫 o j)
    (formalRingQ0LatOfLeUnitLe_constHom hL_le ref.hM₀_le inf_le_left U.S.OUnr)
    (qExpK_yOrbUnr U hg 𝔫 o j hpr)
    (canonCuspChart_yOrbUnr_hqExpK U hg 𝔫 o j hpr)

/-- Exact compatibility of `(canonCuspChart_yOrbUnr ...).φ` with `yOrbUnrQExpO` on `W_Y`. -/
theorem canonCuspChart_yOrbUnr_φ_spec (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_yOrbUnr U 𝔫 o
    let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr; let ref := yOrbUnrChartRefine U 𝔫 o j
    let cp := yOrbUnrStdCuspParams U 𝔫 o j; let td := yOrbUnrStdTwistedQExp U 𝔫 o j hpr
    letI : Nonempty D.W := ⟨⟨D.c, D.hc_mem⟩⟩
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    ∀ a : Γ(yOrbUnr U 𝔫 o, D.W),
      algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _ (D.φ a).1.1 =
        formalQSeriesFracOfLe ref.hM₁_le U.S.OUnr
          (yOrbUnrQExpO U 𝔫 o td (((yOrbUnr U 𝔫 o).germToFunctionField D.W).hom a)) := by
  intro D ref cp td a
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  have : IsDomain (YOrbUnrChartT U 𝔫 o j) := isDomain_formalRingQ0Lat
  have : IsIntegrallyClosed (YOrbUnrChartT U 𝔫 o j) := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  have : IsFinite (yOrbUnrToTame U 𝔫 o j) := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  have : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  let D_Z := canonYTameUnrChart U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
  have : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W) :=
    nonempty_preimage_yOrbUnrToTame U 𝔫 o j ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  exact eq_of_frac_eq_and_spec
    (fun t : YOrbUnrChartT U 𝔫 o j ↦ t.1.1)
    (algebraMap (FormalQSeries F ref.M_hi U.S.OUnr) _)
    (finiteCoverSectionHom_spec (yOrbUnrToTame U 𝔫 o j) D_Z.hW _ _ (qExpK_yOrbUnr U hg 𝔫 o j hpr) _ a)
    (qExpK_yOrbUnr_germ U hg 𝔫 o j hpr a)
    (yOrbUnrChartSectionHom_spec U hg 𝔫 o j hpr a)

end YOrbUnrCuspChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
