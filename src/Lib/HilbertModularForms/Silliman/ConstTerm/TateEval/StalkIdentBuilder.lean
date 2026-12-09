module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueCuspStalks
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.GenericCharts
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentComm
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentDia
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.StalkIdentRing

/-!
# `TrueCuspStalkIdentOfTateEval` Builder

`mkTrueCuspStalkIdentOfTateEval D hpos r y hy` constructs the completed-stalk identification datum
`TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData H hpos (mkS7TateConstTermEvalData D hpos) r y`
at every boundary point `y ∈ ⋃ c, Set.range (OC.toMultiCuspTateModel.sec c).base`, both closed
char-`p` (`cuspPointRing ≃+* O'`) and generic char-`0` (`cuspPointRing ≃+* FractionRing O'`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section StalkIdentBuilder

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- A cusp `c₀` through `y`. -/
def stalkIdentBaseCusp {y : quotient (levelCoverTrue U 𝔫).σY'}
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    CuspPUnramFin p 𝔫 :=
  (Set.mem_iUnion.mp hy).choose

theorem stalkIdentBaseCusp_mem {y : quotient (levelCoverTrue U 𝔫).σY'}
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    y ∈ Set.range (OC.toMultiCuspTateModel.sec (stalkIdentBaseCusp hy)).base :=
  (Set.mem_iUnion.mp hy).choose_spec

theorem cuspOrbitV_fiberIndex {y : quotient (levelCoverTrue U 𝔫).σY'}
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)
    (i : CuspFiberIndex OC.toMultiCuspTateModel.sec y) :
    cuspOrbitV U 𝔫 Q OC ⟦i.1⟧ = cuspOrbitV U 𝔫 Q OC ⟦stalkIdentBaseCusp hy⟧ :=
  congrArg (cuspOrbitV U 𝔫 Q OC) (Quotient.sound
    ((multiCusp_mem_range_sec_iff OC.toMultiCuspTateModel (fun _ _ ↦ OC.hsep)
      (stalkIdentBaseCusp_mem hy) i.1).1 i.2))

/-- Builder from a uniform cusp-point chart bundle and an explicit affine neighborhood `V ∋ y`. -/
def mkTrueCuspStalkIdentOfChartsV (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    {y : quotient (levelCoverTrue U 𝔫).σY'} (Pc : CuspPointCharts D y) (hpos : HPosProp F p 𝔫)
    (r : Fin H.m)
    {V : (quotient (levelCoverTrue U 𝔫).σY').Opens} (hV : IsAffineOpen V) (hyV : y ∈ V)
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base)
    (hVi : ∀ i : CuspFiberIndex OC.toMultiCuspTateModel.sec y, cuspOrbitV U 𝔫 Q OC ⟦i.1⟧ = V) :
    TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData H hpos
      (mkS7TateConstTermEvalData D hpos) r y where
  Lat i := D.Lat i.1
  M_hi i := (OC.chart i.1).M_hi
  hLat i := (D.hLat_le i.1).trans (OC.chart i.1).hL
  U_grp i := D.U_grp i.1
  hU i := D.hU_grp i.1
  hUL i := D.hUL_small i.1
  ρ_ring i := stalkRingHom Pc i
  hρ_ring_O i c := stalkRingHom_globalO Pc i c
  hρ_ring_const i a := stalkRingHom_constCoeff Pc i a
  ρFR := stalkRhoFR Pc hpos r hV hyV hy
  hconst_eq_rayClassMk 𝔞 x i := by
    have hL : (stalkRhoFR Pc hpos r hV hyV hy
          (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (fun j : CuspFiberIndex OC.toS7OrbitCuspChartData.toMultiCuspTateModel.sec y ↦
            formalRingQ0LatConstSplit (L := D.Lat j.1) (M_hi := (OC.chart j.1).M_hi)
              (hL := (D.hLat_le j.1).trans (OC.chart j.1).hL) (U := D.U_grp j.1)
              (hU := D.hU_grp j.1) (hUL := D.hUL_small j.1) _ (x j)) i).1.1 =
        (stalkRhoFR Pc hpos r hV hyV hy
          (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)
          (fun j : CuspFiberIndex OC.toMultiCuspTateModel.sec y ↦
            formalRingQ0LatConstSplit (L := D.Lat j.1) (M_hi := (OC.chart j.1).M_hi)
              (hL := (D.hLat_le j.1).trans (OC.chart j.1).hL) (U := D.U_grp j.1)
              (hU := D.hU_grp j.1) (hUL := D.hUL_small j.1) _ (x j)) i).1.1 := by
      apply congrArg (fun f ↦ (stalkRhoFR Pc hpos r hV hyV hy
        (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞) f i).1.1)
      funext j
      rfl
    exact hL.trans (stalkRhoFR_const Pc hpos r hV hyV hy 𝔞 x i
      ⟨cuspDiaAct p 𝔞 i.1, by
        have hsec := sec_cuspDiaAct (sec := OC.toMultiCuspTateModel.sec) OC.hsec_dia 𝔞 i.1
        change y ∈ Set.range (OC.toMultiCuspTateModel.sec (cuspDiaAct p 𝔞 i.1)).base
        rw [hsec]; exact i.2⟩ rfl)
  eℰ := stalkIdentEquiv Pc hpos r hV hyV hy
  heℰ_act a x i := stalkIdentEquiv_smul Pc hpos r hV hyV hy a x i
  heℰ_eq g x := stalkRhoFR_eq Pc hpos r hV hyV hy g x
  hcomm_eval x i := stalkIdent_hcomm Pc hpos r hV hyV hy i (hVi i) x

/-- Builder from a uniform cusp-point chart bundle. -/
def mkTrueCuspStalkIdentOfCharts (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    {y : quotient (levelCoverTrue U 𝔫).σY'} (Pc : CuspPointCharts D y) (hpos : HPosProp F p 𝔫)
    (r : Fin H.m)
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData H hpos
      (mkS7TateConstTermEvalData D hpos) r y :=
  mkTrueCuspStalkIdentOfChartsV D Pc hpos r
    (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦stalkIdentBaseCusp hy⟧)
    (range_sec_subset_cuspOrbitV U 𝔫 Q OC _ (stalkIdentBaseCusp_mem hy))
    hy (cuspOrbitV_fiberIndex hy)

theorem sBase_generic_of_not_closed {y : quotient (levelCoverTrue U 𝔫).σY'}
    (h : ¬ Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O') :
    Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')) :=
  (dvr_spec_eq_generic_or_closed _ (Q.toPow.toQuot.sBase y)).resolve_right h

/-- **`mkTrueCuspStalkIdentOfTateEval`** at every boundary point `y` (closed or generic). -/
def mkTrueCuspStalkIdentOfTateEval (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (hpos : HPosProp F p 𝔫) (r : Fin H.m) (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    TrueCuspStalkIdentOfTateEval U 𝔫 OC.toS7OrbitCuspChartData H hpos
      (mkS7TateConstTermEvalData D hpos) r y := by
  classical
  exact if h : Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O' then
    mkTrueCuspStalkIdentOfCharts D (closedCharts D y h) hpos r hy
  else
    mkTrueCuspStalkIdentOfCharts D (genericCharts D y (sBase_generic_of_not_closed h)) hpos r hy

end StalkIdentBuilder

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
