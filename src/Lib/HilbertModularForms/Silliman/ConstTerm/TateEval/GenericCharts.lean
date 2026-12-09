module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspPointCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.GenericChartsAux

/-!
# Cusp-Point Chart Bundle at a Generic Char-`0` Boundary Point

`genericCharts D y hy_gen : CuspPointCharts D y` for `Q.sBase y = genericPoint`, with base ring
`A = FractionRing O'`, built from the generic-point fields of `D`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section GenericCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- Cusp-point chart bundle at a generic char-`0` boundary point. -/
def genericCharts (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_gen : Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) :
    CuspPointCharts D y where
  A := FractionRing (levelCoverTrue U 𝔫).E.O'
  hIC _ := isIntegrallyClosed_formalRingQ0Lat_of_field
  hA_frac a := by
    obtain ⟨o₁, o₂, ho₂, rfl⟩ := IsFractionRing.div_surjective (A := (levelCoverTrue U 𝔫).E.O') a
    exact ⟨o₁, o₂, IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho₂,
      div_mul_cancel₀ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors ho₂)⟩
  pt := genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))
  hpt := hy_gen
  z c := (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
  hz _ := rfl
  hzU := D.hz_gen
  e := D.e_gen
  ι := D.ι_gen
  hι := D.hι_gen
  triv := D.triv_gen
  hconst_aut _ _ g hsec x := generic_hconst_aut D g hsec x
  hstab c f := D.hstab_ring_gen c f
  hcoc_stab hpos r c h hfix :=
    D.hcocycle_stab_gen hpos r c h hfix (generic_hconst_aut D h.1 hfix)
  hcoc_dia hpos r 𝔞 c g hg hsec :=
    D.hcocycle_dia_gen hpos r 𝔞 c g hg hsec (generic_hconst_aut D g hsec)
  eA := genericPointRingEquivQ y hy_gen
  heA o := genericPointRingEquivQ_algebraMap y hy_gen o
  he_O c o := D.he_gen_O c o
  he_const c hπ hy a := generic_he_const D y hy_gen c hπ hy a
  hser r c hzW s := generic_hser D y hy_gen r c hzW s

end GenericCharts

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
