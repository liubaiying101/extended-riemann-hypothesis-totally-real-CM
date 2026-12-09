module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedChartsAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspPointCharts

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section AdicPointTransport

def adicStalkEquivOfEq {Y : Scheme.{0}} {x₁ x₂ : Y} (hx : x₁ = x₂) :
    AdicCompletion (maximalIdeal (Y.presheaf.stalk x₁)) (Y.presheaf.stalk x₁) ≃+*
      AdicCompletion (maximalIdeal (Y.presheaf.stalk x₂)) (Y.presheaf.stalk x₂) :=
  hx ▸ RingEquiv.refl _

theorem hι_of_pt_eq {Y : Scheme.{0}} {U' : Y.Opens} {T : Type} [CommRing T]
    {I : Ideal T} (ι : (formalPuncturedCusp T I).toScheme ⟶ U'.toScheme)
    {x₁ x₂ : Y} (hx : x₁ = x₂)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk x₂)) (Y.presheaf.stalk x₂) ≃+* T)
    (hι : ι ≫ U'.ι = (formalPuncturedCusp T I).ι ≫
      Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (Y.presheaf.stalk x₂) _))) ≫
      Y.fromSpecStalk x₂) :
    ι ≫ U'.ι = (formalPuncturedCusp T I).ι ≫
      Spec.map (CommRingCat.ofHom
        (((adicStalkEquivOfEq hx).trans e).toRingHom.comp (algebraMap (Y.presheaf.stalk x₁) _))) ≫
      Y.fromSpecStalk x₁ := by
  subst hx; exact hι

theorem formalCuspRingEquivOfAut_pt_eq {Y : Scheme.{0}} (f : Y ⟶ Y) [IsIso f]
    {w₁ w₂ z₁ z₂ : Y} (hw : w₁ = w₂) (hz : z₁ = z₂)
    (h₁ : f w₁ = z₁) (h₂ : f w₂ = z₂) {T₁ T₂ : Type} [CommRing T₁] [CommRing T₂]
    (e₁ : AdicCompletion (maximalIdeal (Y.presheaf.stalk w₂)) (Y.presheaf.stalk w₂) ≃+* T₁)
    (e₂ : AdicCompletion (maximalIdeal (Y.presheaf.stalk z₂)) (Y.presheaf.stalk z₂) ≃+* T₂) :
    formalCuspRingEquivOfAut f h₁ ((adicStalkEquivOfEq hw).trans e₁)
        ((adicStalkEquivOfEq hz).trans e₂) =
      formalCuspRingEquivOfAut f h₂ e₁ e₂ := by
  subst hw hz; rfl

theorem cocycle_eval_pt_eq {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫}
    {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q) (k : ℕ) (g : L.G)
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ}
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (A : Type) [CommRing A] [IsLocalRing A]
    {w₁ w₂ z₁ z₂ : L.Y'} (hw : w₁ = w₂) (hz : z₁ = z₂)
    (h₁ : (L.σY' g⁻¹).asIso.hom w₁ = z₁) (h₂ : (L.σY' g⁻¹).asIso.hom w₂ = z₂)
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk w₂)) (L.Y'.presheaf.stalk w₂) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
    (ι₁ : (formalPuncturedCusp (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (ι₂ : (formalPuncturedCusp (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ A)
        (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι₂₁ : ι₁ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₁.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk w₂) _))) ≫ L.Y'.fromSpecStalk w₂)
    (hι₂₂ : ι₂ ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e₂.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H.ω ≅ InvertibleSheaf.trivial _)
    (hc₁ : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h₁
          ((adicStalkEquivOfEq hw).trans e₁) ((adicStalkEquivOfEq hz).trans e₂) x) =
      FormalRingQ0Lat.constCoeffHom A x)
    (hc₂ : ∀ x, FormalRingQ0Lat.constCoeffHom A
        (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h₂ e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom A x) :
    evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂
      (formalPuncturedCuspIsoOfRingEquiv A (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h₁
        ((adicStalkEquivOfEq hw).trans e₁) ((adicStalkEquivOfEq hz).trans e₂)) hc₁)
      (formalPuncturedCuspIsoOfAut_comp_ι H g h₁ A
        ((adicStalkEquivOfEq hw).trans e₁) ((adicStalkEquivOfEq hz).trans e₂) hc₁
        ι₁ ι₂ (hι_of_pt_eq ι₁ hw e₁ hι₂₁) (hι_of_pt_eq ι₂ hz e₂ hι₂₂)) triv₁ triv₂) =
    evalUnitEndTop (formalCuspCocycleEnd H.linω k g ι₁ ι₂
      (formalPuncturedCuspIsoOfRingEquiv A (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom h₂
        e₁ e₂) hc₂)
      (formalPuncturedCuspIsoOfAut_comp_ι H g h₂ A e₁ e₂ hc₂ ι₁ ι₂ hι₂₁ hι₂₂) triv₁ triv₂) := by
  subst hw hz; rfl

theorem globalToCompletedStalk_pt_eq {Y : Scheme.{0}} {x₁ x₂ : Y} (hx : x₁ = x₂)
    {T : Type} [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk x₂)) (Y.presheaf.stalk x₂) ≃+* T)
    (t : Γ(Y, ⊤)) :
    ((adicStalkEquivOfEq hx).trans e) (globalToCompletedStalk Y x₁ t) =
      e (globalToCompletedStalk Y x₂ t) := by
  subst hx; rfl

theorem adicFiberMap_pt_eq {X Y : Scheme.{0}} (π : Y ⟶ X) {y : X} {x₁ x₂ : Y} (hx : x₁ = x₂)
    (h₁ : π x₁ = y) (h₂ : π x₂ = y) {T : Type} [CommRing T]
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk x₂)) (Y.presheaf.stalk x₂) ≃+* T)
    (a : AdicCompletion (maximalIdeal (X.presheaf.stalk y)) (X.presheaf.stalk y)) :
    ((adicStalkEquivOfEq hx).trans e) (adicFiberMap π h₁ a) = e (adicFiberMap π h₂ a) := by
  subst hx; rfl

theorem pullCuspFormalSeries_pt_eq {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    (hg : 2 ≤ Module.finrank ℚ F)
    {L_lat : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L_lat ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_sub : Subgroup (𝓞 F)ˣ} {hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_sub, ∀ ν ∈ L_lat, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_lat}
    (hU_fin : U_sub.FiniteIndex) (hL_ne : L_lat ≠ ⊥)
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hIC : IsIntegrallyClosed (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A))
    {W : L.Y'.Opens} {x₁ x₂ : L.Y'} (hx : x₁ = x₂) (hx₁ : x₁ ∈ W) (hx₂ : x₂ ∈ W)
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk x₂)) (L.Y'.presheaf.stalk x₂) ≃+*
      FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
    (ι : (formalPuncturedCusp (FormalRingQ0Lat L_lat M_hi hL U_sub hU hUL A)
      (FormalRingQ0Lat.augIdeal A)).toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι = (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom
      (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk x₂) _))) ≫ L.Y'.fromSpecStalk x₂)
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    pullCuspFormalSeries H hg hU_fin hL_ne A hIC hx₁ ((adicStalkEquivOfEq hx).trans e) ι
        (hι_of_pt_eq ι hx e hι) triv k s =
      pullCuspFormalSeries H hg hU_fin hL_ne A hIC hx₂ e ι hι triv k s := by
  subst hx; rfl

end AdicPointTransport

section ClosedCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- Cusp-point chart bundle at a closed char-`p` boundary point (indexed at `section_ closedPoint`,
matching `genericCharts`). -/
def closedCharts (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_cl : Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O') :
    CuspPointCharts D y where
  A := (levelCoverTrue U 𝔫).E.O'
  hIC _ := isIntegrallyClosed_formalRingQ0Lat_of_dvr
  hA_frac a := ⟨a, 1, by rw [map_one]; exact one_ne_zero, by rw [map_one, mul_one]; rfl⟩
  pt := closedPoint (levelCoverTrue U 𝔫).E.O'
  hpt := hy_cl
  z c := (OC.chart c).section_ (closedPoint (levelCoverTrue U 𝔫).E.O')
  hz _ := rfl
  hzU c := (OC.chart c).section_closedPoint.symm ▸ D.hz_cl c
  e c := (adicStalkEquivOfEq (OC.chart c).section_closedPoint).trans (D.e_cl c)
  ι := D.ι_cl
  hι c := hι_of_pt_eq (D.ι_cl c) (OC.chart c).section_closedPoint (D.e_cl c) (D.hι_cl c)
  triv := D.triv_cl
  hconst_aut c₁ c₂ g hsec x := by
    rw [formalCuspRingEquivOfAut_pt_eq ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
      (OC.chart c₁).section_closedPoint (OC.chart c₂).section_closedPoint _
      (cuspClosedPt_act_eq OC hsec) (D.e_cl c₁) (D.e_cl c₂)]
    exact chart_constCoeff_aut D g hsec x
  hstab c f := by
    refine Iff.trans (forall₂_congr fun h hfix ↦ ?_) (D.hstab_ring_cl c f)
    rw [formalCuspRingEquivOfAut_pt_eq ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
      (OC.chart c).section_closedPoint (OC.chart c).section_closedPoint _
      (cuspClosedPt_act_eq OC hfix) (D.e_cl c) (D.e_cl c)]
  hcoc_stab hpos r c h hfix :=
    (cocycle_eval_pt_eq H (2 * r.1 + 1) h.1 (levelCoverTrue U 𝔫).E.O'
      (OC.chart c).section_closedPoint (OC.chart c).section_closedPoint _
      (cuspClosedPt_act_eq OC hfix) (D.e_cl c) (D.e_cl c) (D.ι_cl c) (D.ι_cl c)
      (D.hι_cl c) (D.hι_cl c) (D.triv_cl c) (D.triv_cl c) _
      (chart_constCoeff_aut D h.1 hfix)).trans
      (D.hcocycle_stab_cl hpos r c h hfix (chart_constCoeff_aut D h.1 hfix))
  hcoc_dia hpos r 𝔞 c g hg hsec :=
    (cocycle_eval_pt_eq H (2 * r.1 + 1) g (levelCoverTrue U 𝔫).E.O'
      (OC.chart c).section_closedPoint (OC.chart (cuspDiaAct p 𝔞 c)).section_closedPoint _
      (cuspClosedPt_act_eq OC hsec) (D.e_cl c) (D.e_cl (cuspDiaAct p 𝔞 c))
      (D.ι_cl c) (D.ι_cl (cuspDiaAct p 𝔞 c)) (D.hι_cl c) (D.hι_cl (cuspDiaAct p 𝔞 c))
      (D.triv_cl c) (D.triv_cl (cuspDiaAct p 𝔞 c)) _
      (chart_constCoeff_aut D g hsec)).trans
      (D.hcocycle_dia_cl hpos r 𝔞 c g hg hsec (chart_constCoeff_aut D g hsec))
  eA := closedPointRingEquiv y hy_cl
  heA o := closedPointRingEquiv_algebraMap y hy_cl o
  he_O c o := by
    rw [globalToCompletedStalk_pt_eq (OC.chart c).section_closedPoint (D.e_cl c)]
    exact closed_he_O D c o
  he_const c hπ hy a := by
    have hπ' : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ (OC.chart c).c = y :=
      (OC.chart c).section_closedPoint ▸ hπ
    rw [adicFiberMap_pt_eq _ (OC.chart c).section_closedPoint hπ hπ' (D.e_cl c)]
    exact closed_he_const D y hy_cl c hπ' hy a
  hser r c hzW s := by
    have hzW' : (OC.chart c).c ∈ projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ
        cuspOrbitV U 𝔫 Q OC ⟦c⟧ := (OC.chart c).section_closedPoint ▸ hzW
    rw [pullCuspFormalSeries_pt_eq H D.hg (D.hU_fin c) (D.hL_ne c) (levelCoverTrue U 𝔫).E.O'
      isIntegrallyClosed_formalRingQ0Lat_of_dvr (OC.chart c).section_closedPoint hzW hzW'
      (D.e_cl c) (D.ι_cl c) (D.hι_cl c) (D.triv_cl c) (2 * r.1 + 1)]
    exact closedPointRingEquiv_algebraMap y hy_cl _

end ClosedCharts

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
