module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0NormChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CanonTameC0Compat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalChartQExpHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteStalkQuot
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.StalkDimGoingDown
import Mathlib.Tactic.HaveI

/-!
# The Transparent Standard Cusp Chart on `C0NormUnr` (`C0CanonChart`)

1. `c0ChartOf D hdim`: any chart `D` on `Y_tame_unr U c` descended along the finite surjection
   `tameUnrToC0NormUnr`, with `chartFuncFieldQExp_c0ChartOf` and `ringKrullDim_stalk_le_c0ChartOf`.
2. `c0CanonChart U hg c := c0ChartOf (canonYTameUnrChart U hg c) _`.
3. `c0CanonChart_qExp_C0`: on images of null-chart sections `t` of `U.G.C0_aug c`, the
   function-field `q`-expansion of `c0CanonChart` is the `U.G` null-chart `q`-expansion of `t`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section C0CanonChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Any chart on `Y_tame_unr U c` descended to `C0NormUnr U c`. -/
def c0ChartOf (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∀ (D : FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c)),
      ringKrullDim ((Y_tame_unr U c).presheaf.stalk D.c) ≤ ringKrullDim D.T →
      FormalCuspChartData (F := F) U.S.OUnr (C0NormUnrBase U c) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI := isIntegral_C0aug U.G c
  letI := isIntegral_C0NormUnr U c
  letI := isIntegral_Y_tame_unr U c
  letI := isLocallyNoetherian_C0NormUnr U c
  letI := isLocallyNoetherian_Y_tame_unr U c
  letI : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  letI : IsNormalScheme (C0NormUnr U c) := isNormalScheme_normUnr U (U.G.C0_aug c).scheme.hom
  letI := isFinite_tameUnrToC0NormUnr U c
  letI : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  fun D hdim ↦
    let π := tameUnrToC0NormUnr U c
    let hW := exists_isAffineOpen_mem_and_subset (U := (⊤ : (C0NormUnr U c).Opens))
      (TopologicalSpace.Opens.mem_top (π D.c))
    have hπ_over : π ≫ C0NormUnrBase U c = sY_tame_unr U c := tameUnrToC0NormUnr_base U c
    FormalCuspChartData.descendId D inferInstance (isGRing_stalk_normUnr U _) π hπ_over
      hW.choose hW.choose_spec.1 hW.choose_spec.2.1
      (moduleFinite_stalk_quotient_of_isFinite π D.c hW.choose_spec.1 hW.choose_spec.2.1
        (isMaximal_primeIdealOf_image_cusp D π hπ_over hW.choose_spec.1 hW.choose_spec.2.1))
      ((ringKrullDim_stalk_le_of_isFinite_of_isDominant π D.c).trans hdim)

theorem c0ChartOf_c (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∀ (D : FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c)) (hdim),
      (c0ChartOf U c D hdim).c = tameUnrToC0NormUnr U c D.c := fun _ _ ↦ rfl

theorem ringKrullDim_stalk_le_c0ChartOf (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ∀ (D : FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c)) (hdim),
      ringKrullDim ((C0NormUnr U c).presheaf.stalk (c0ChartOf U c D hdim).c) ≤
        ringKrullDim (c0ChartOf U c D hdim).T := by
  intro D hdim
  have := isIntegral_C0aug U.G c
  have := isIntegral_C0NormUnr U c
  have := isIntegral_Y_tame_unr U c
  have := isLocallyNoetherian_C0NormUnr U c
  have := isLocallyNoetherian_Y_tame_unr U c
  have : IsProper (U.G.C0_aug c).scheme.hom := isProper_rmAugNullClosure _
  have : IsNormalScheme (C0NormUnr U c) := isNormalScheme_normUnr U (U.G.C0_aug c).scheme.hom
  have := isFinite_tameUnrToC0NormUnr U c
  have : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  exact (ringKrullDim_stalk_le_of_isFinite_of_isDominant (tameUnrToC0NormUnr U c) D.c).trans hdim

theorem chartFuncFieldQExp_c0ChartOf (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_C0NormUnr U c
    letI := isIntegral_Y_tame_unr U c
    letI := isLocallyNoetherian_C0NormUnr U c
    letI := isLocallyNoetherian_Y_tame_unr U c
    letI : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
    ∀ (D : FormalCuspChartData (F := F) U.S.OUnr (sY_tame_unr U c)) (hdim),
      letI : IsDomain D.T := isDomain_formalRingQ0Lat
      ∀ z : (C0NormUnr U c).functionField,
        chartFuncFieldQExp (c0ChartOf U c D hdim) z =
          chartFuncFieldQExp D ((dominantFunctionFieldMap (tameUnrToC0NormUnr U c)).hom z) := by
  intro D hdim z
  have := isIntegral_C0NormUnr U c
  have := isIntegral_Y_tame_unr U c
  have := isLocallyNoetherian_C0NormUnr U c
  have := isLocallyNoetherian_Y_tame_unr U c
  have : IsDominant (tameUnrToC0NormUnr U c) := ⟨(surjective_tameUnrToC0NormUnr U c).denseRange⟩
  exact chartFuncFieldQExp_descendId D _ _ _ _ _ _ _ _ _ z

/-- **Transparent standard cusp chart on `C0NormUnr U c`.** -/
def c0CanonChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (C0NormUnrBase U c) :=
  c0ChartOf U c (canonYTameUnrChart U hg c) (ringKrullDim_stalk_le_canonYTameUnrChart U hg c)

end C0CanonChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
