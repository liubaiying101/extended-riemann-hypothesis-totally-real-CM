module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ModularUnitsE0
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ModularUnitsE0Aux
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SiegelChartYOrb
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.SplitExactCuspStab
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.YOrbDimBound
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum

/-!
# Concrete `SiegelCuspAlgebraicityData` and Completed-Stalk Entry Points on `yOrbUnr`

Constructs the Siegel cusp-algebraicity and completed-stalk data on the compositum-compatible chart
`D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr` and its base-changed affine coordinate ring
`ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)`:

1. `siegelChartPkg_yOrbUnr`, `yOrbUnrStabGamma`, `siegelChartComplexData_yOrbUnr`,
   `exists_gammaPrincipal_le_yOrbUnrStabGamma`, `yOrbUnrStabGamma_le_one`:
   complex uniformization chart `SiegelChartComplexData Γ_stab B_ℂ` with
   `Γ_stab = ratioStabilizer` inside `GammaPrincipal P 1 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)`,
   cleared-denominator `q`-expansion compatibility (`pkg.hqExp_cleared`), and `Γ_stab`-invariance
   (`pkg.hη_inv`).
2. `siegelCuspAlgebraicityData_yOrbUnr`: promotes `siegelChartPkg_yOrbUnr` and any
   `ExactCuspStabilizer` witness `E` on `yOrbUnrStabGamma` to `SiegelCuspAlgebraicityData`,
   using the weight-`6` Eisenstein unit `eisenstein6 E` (`ModularUnitsE0`) and `chartQExpℂ_maxGen`.
3. `hfrac_closed_yOrbUnr_of_exactStab` and `cuspCompletedStalkEquiv_yOrbUnr_of_exactStab`:
   all-`p` closed-point `hfrac` and `CompletedStalkHFracBundle D` via `SiegelAlgebraicity`,
   supplying normality, Noetherianity, G-ring stalks, `[D.U.FiniteIndex]`, `D.L ≠ ⊥`, and the
   Krull-dimension bound `ringKrullDim_stalk_yOrbUnr_le_finrank_add_one`.
4. Re-exports `exists_split_cusp_shift` (`SplitCuspShift`), `exists_split_exactCuspStabilizer`
   (`SplitExactCuspStab`), `exists_complex_embedding_extending_ιO` (`ComplexEmbedding`), and
   `exists_fracHomℂ_extendsιO` / `exists_siegelChartPkg_yOrbUnr` (`SiegelChartYOrb`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsLocalRing NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
  Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section GenericPromotion

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Augmentation-locus hypothesis for `HFracInst.Main` on a `FormalCuspChartData O' toBase`. -/
def CuspChartAugLocus {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    (D : FormalCuspChartData (F := F) O' toBase) : Prop :=
  let f := formalRingQ0LatAdicLiftHom D.ψ
  let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
    (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
  ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q

/-- Type alias for `SiegelChartComplexData pkg.Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))` carrying `pkg.hdom`. -/
def FormalChartSiegelPkg.ComplexData {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ}
    (pkg : FormalChartSiegelPkg P c_star D φ) : Type :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hdom
  SiegelChartComplexData (F := F) pkg.Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))

/-- Type alias for `SiegelCuspAlgebraicityData D φ pkg.Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))` carrying
`pkg.hdom`, `pkg.hint`, and `pkg.hft`. -/
def FormalChartSiegelPkg.AlgData {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ}
    (pkg : FormalChartSiegelPkg P c_star D φ) : Type :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hdom
  letI : IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hint
  letI : Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hft
  SiegelCuspAlgebraicityData D φ pkg.Γ_stab (ℂ ⊗[O'] Γ(Y, D.W))

/-- Extracts `pkg.S` as a term of `pkg.ComplexData`. -/
def FormalChartSiegelPkg.toComplexData {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ}
    (pkg : FormalChartSiegelPkg P c_star D φ) : pkg.ComplexData := pkg.S

/-- Promotes a `FormalChartSiegelPkg` and an `ExactCuspStabilizer` witness `E` to
`SiegelCuspAlgebraicityData`, using `eisenstein6 E` as the weight-`6` modular unit. -/
def FormalChartSiegelPkg.toAlgData {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}
    {D : FormalCuspChartData (F := F) O' toBase} {φ : FractionRing O' →+* ℂ}
    (pkg : FormalChartSiegelPkg P c_star D φ)
    (E : ExactCuspStabilizer pkg.Γ_stab D.L D.M_hi D.hL D.U D.hU D.hUL) : pkg.AlgData :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hdom
  letI : IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hint
  letI : Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hft
  { E := E
    S := pkg.S
    toB := chartToB D φ
    qExp_ℂ := chartQExpℂ D φ
    hqExp_ℂ := chartQExpℂ_algebraMap D φ
    hqExp_compat := chartQExpℂ_compat D φ
    hqExp_cleared := pkg.hqExp_cleared
    hmax_gen := chartQExpℂ_maxGen D φ
    k₀ := 6
    hk₀_pos := by norm_num
    hk₀_even := even_six
    E₀ := eisenstein6 E
    hE₀ := classicalModularForm_eisenstein6 E
    hE₀_unit := isUnit_classicalModularFormQSeries_eisenstein6 E }

/-- All-`p` closed-point `hfrac` from a `FormalChartSiegelPkg` and `ExactCuspStabilizer`. -/
theorem FormalChartSiegelPkg.hfrac_closed {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {toBase : Y ⟶ Spec (.of O')} {D : FormalCuspChartData (F := F) O' toBase}
    {φ : FractionRing O' →+* ℂ} (hg : 2 ≤ Module.finrank ℚ F) (hnorm : IsNormalScheme Y)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥) (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (haug_locus : CuspChartAugLocus D)
    (pkg : FormalChartSiegelPkg P c_star D φ)
    (E : ExactCuspStabilizer pkg.Γ_stab D.L D.M_hi D.hL D.U D.hU D.hUL) :
    ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hdom
  letI : IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hint
  letI : Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hft
  hfrac_closed_of_exactStabilizer hg hnorm D hL_ne hgring_c haug_locus φ (pkg.toAlgData E)

/-- Complete `CompletedStalkHFracBundle D` from a `FormalChartSiegelPkg` and `ExactCuspStabilizer`. -/
def FormalChartSiegelPkg.cuspCompletedStalkEquiv {P : PolarizationData F} {c_star : NarrowClassGroup F}
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    {toBase : Y ⟶ Spec (.of O')} {D : FormalCuspChartData (F := F) O' toBase}
    {φ : FractionRing O' →+* ℂ} (hg : 2 ≤ Module.finrank ℚ F) (hnorm : IsNormalScheme Y)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hdim_c : ringKrullDim (Y.presheaf.stalk D.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1)
    (haug_locus : CuspChartAugLocus D)
    (pkg : FormalChartSiegelPkg P c_star D φ)
    (E : ExactCuspStabilizer pkg.Γ_stab D.L D.M_hi D.hL D.U D.hU D.hUL) :
    CompletedStalkHFracBundle D :=
  letI : Algebra O' ℂ := (complexBaseHom O' φ).toAlgebra
  letI : Algebra O' Γ(Y, D.W) := openAlgebraO toBase D.W
  letI : IsDomain (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hdom
  letI : IsIntegrallyClosed (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hint
  letI : Algebra.FiniteType ℂ (ℂ ⊗[O'] Γ(Y, D.W)) := pkg.hft
  cuspCompletedStalkEquiv_of_exactStabilizer hg hnorm D hL_ne hgring_c hgring_η hdim_c
    haug_locus φ (pkg.toAlgData E)

end GenericPromotion

section MainAssembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Chosen `FormalChartSiegelPkg` on `canonCuspChart_yOrbUnr_comp`. -/
def siegelChartPkg_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalChartSiegelPkg P (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) φ :=
  Classical.choice (exists_siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ)

/-- Exact ratio-stabilizer congruence subgroup `Γ_stab ≤ GammaPrincipal P 1 c_star` uniformizing
`ℂ ⊗[U.S.OUnr] Γ(yOrbUnr U 𝔫 o, D.W)` on `canonCuspChart_yOrbUnr_comp`. -/
def yOrbUnrStabGamma
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    Subgroup (GL (Fin 2) F) :=
  (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).Γ_stab

/-- Complex analytic `SiegelChartComplexData` on `canonCuspChart_yOrbUnr_comp` for
`yOrbUnrStabGamma`. -/
def siegelChartComplexData_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).ComplexData :=
  (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).toComplexData

/-- `yOrbUnrStabGamma` contains a principal congruence subgroup `GammaPrincipal P M_core c_star`. -/
theorem exists_gammaPrincipal_le_yOrbUnrStabGamma
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    ∃ M_core : (Ideal (𝓞 F))⁰,
      GammaPrincipal P M_core (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) ≤
        yOrbUnrStabGamma U hg 𝔫 o j hpr φ hφ :=
  (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).hcore

/-- `yOrbUnrStabGamma` is contained in `GammaPrincipal P 1 c_star`. -/
theorem yOrbUnrStabGamma_le_one
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ) :
    yOrbUnrStabGamma U hg 𝔫 o j hpr φ hφ ≤
      GammaPrincipal P 1 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) :=
  (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).hle_one

/-- Complete `SiegelCuspAlgebraicityData` on `canonCuspChart_yOrbUnr_comp` for `yOrbUnrStabGamma`,
given an `ExactCuspStabilizer` witness `E`, using `eisenstein6 E` as the weight-`6` modular unit. -/
def siegelCuspAlgebraicityData_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ)
    (E :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
      ExactCuspStabilizer (yOrbUnrStabGamma U hg 𝔫 o j hpr φ hφ)
        D.L D.M_hi D.hL D.U D.hU D.hUL) :
    (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).AlgData :=
  (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).toAlgData E

/-- Finite index of the unit subgroup `D.U` and nontriviality of the lattice `D.L` for
`D = canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr`. -/
lemma canonCuspChart_comp_U_finiteIndex_and_L_ne
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
    D.U.FiniteIndex ∧ D.L ≠ ⊥ := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  have _ : (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q)).FiniteIndex :=
    rmLevelTorsionUnitSubgroup_finiteIndex (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
  have _ : (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F)
      (C := (yOrbUnrStdCuspParams U 𝔫 o j).C_unit) (yOrbUnrStdCuspParams U 𝔫 o j).hC_unit.ne'
  refine ⟨?_, fun hbot ↦ ?_⟩
  · change (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q) ⊓
      sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex
    infer_instance
  · apply (yOrbUnrChartRefine U 𝔫 o j).M_hi.ne_zero
    apply FractionalIdeal.ext; intro x
    have hx : x ∈ ((yOrbUnrChartRefine U 𝔫 o j).M_hi : FractionalIdeal (𝓞 F)⁰ F) ↔ x = 0 := by
      change x ∈ (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr).L ↔ x = 0
      rw [hbot]; exact Submodule.mem_bot ℤ
    simpa [FractionalIdeal.mem_zero_iff] using hx

/-- All-`p` closed-point `hfrac` on `canonCuspChart_yOrbUnr_comp` given `haug_locus` and an
`ExactCuspStabilizer` witness `E` on `yOrbUnrStabGamma`. -/
theorem hfrac_closed_yOrbUnr_of_exactStab
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (haug_locus :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CuspChartAugLocus (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr))
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ)
    (E :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
      ExactCuspStabilizer (yOrbUnrStabGamma U hg 𝔫 o j hpr φ hφ)
        D.L D.M_hi D.hL D.U D.hU D.hUL) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
    ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal ((yOrbUnr U 𝔫 o).presheaf.stalk D.c))
          ((yOrbUnr U 𝔫 o).presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
  obtain ⟨hU_fi, hL_ne⟩ := canonCuspChart_comp_U_finiteIndex_and_L_ne U hg 𝔫 o j hpr
  have _ : D.U.FiniteIndex := hU_fi
  exact (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).hfrac_closed hg
    (isNormalScheme_yOrbUnr U 𝔫 o) hL_ne
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) D.c) haug_locus E

/-- Complete `CompletedStalkHFracBundle (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr)` (all primes
`p`, including `p = 2`) given `haug_locus` and an `ExactCuspStabilizer` witness `E` on
`yOrbUnrStabGamma`. -/
def cuspCompletedStalkEquiv_yOrbUnr_of_exactStab
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (haug_locus :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      CuspChartAugLocus (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr))
    (φ : FracHomℂ U.S.OUnr) (hφ : ExtendsιO U φ)
    (E :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
      ExactCuspStabilizer (yOrbUnrStabGamma U hg 𝔫 o j hpr φ hφ)
        D.L D.M_hi D.hL D.U D.hU D.hUL) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    CompletedStalkHFracBundle (canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  have _ : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  have _ : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let D := canonCuspChart_yOrbUnr_comp U hg 𝔫 o j hpr
  obtain ⟨hU_fi, hL_ne⟩ := canonCuspChart_comp_U_finiteIndex_and_L_ne U hg 𝔫 o j hpr
  have _ : D.U.FiniteIndex := hU_fi
  exact (siegelChartPkg_yOrbUnr U hg 𝔫 o j hpr φ hφ).cuspCompletedStalkEquiv hg
    (isNormalScheme_yOrbUnr U 𝔫 o) hL_ne
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) D.c)
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) D.genericPoint)
    (ringKrullDim_stalk_yOrbUnr_le_finrank_add_one U hg 𝔫 o D.c) haug_locus E

end MainAssembly

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
