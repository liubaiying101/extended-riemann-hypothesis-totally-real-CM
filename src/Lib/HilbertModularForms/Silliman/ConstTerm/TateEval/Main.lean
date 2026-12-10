module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentBuilder

/-!
# Formal Tate Evaluation and Completed-Stalk Identification

From `D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H`:
1. `mkS7TateConstTermEvalData D hpos` (`EvalBuilder`),
2. `mkTrueCuspStalkIdentOfTateEval D hpos r y hy` (`StalkIdentBuilder`), at closed and generic
   boundary points,
3. `hCharts_of_formalHodgeTriv D`: the `S7OLevelCuspChartInput` data at every boundary point
   for `mkOLevelBoundaryData_ofTateEval P OC.toS7OrbitCuspChartData H (mkS7TateConstTermEvalData D)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- **`hCharts` from the formal Tate–Hodge trivialization input.** -/
theorem hCharts_of_formalHodgeTriv (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H) :
    ∀ hpos (r : Fin H.m) (y : ↥(quotient (levelCoverTrue U 𝔫).σY')),
      y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base →
        Nonempty (S7OLevelCuspChartInput (mkOLevelBoundaryData_ofTateEval P
          OC.toS7OrbitCuspChartData H (fun hpos ↦ mkS7TateConstTermEvalData D hpos)) hpos r y) :=
  hCharts_of_trueCuspStalkIdent (E := fun hpos ↦ mkS7TateConstTermEvalData D hpos)
    fun hpos r y hy ↦ ⟨mkTrueCuspStalkIdentOfTateEval D hpos r y hy⟩

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
