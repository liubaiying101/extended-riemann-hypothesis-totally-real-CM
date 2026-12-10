module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.HodgePull
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.Interface
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality

/-!
# `S7TateConstTermEvalData` Builder on `levelCoverTrue`

Constructs `mkS7TateConstTermEvalData D hpos : S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) H hpos`
from `D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section EvalAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

private theorem hartogs_puncturedCuspGlobalRingHom_iso
    {L_q : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hg : 2 ≤ Module.finrank ℚ F)
    {hL : L_q ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U_grp : Subgroup (𝓞 F)ˣ} [U_grp.FiniteIndex]
    {hU : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U_grp, ∀ ν ∈ L_q, ((u : (𝓞 F)ˣ) : F) * ν ∈ L_q}
    (hL_ne : L_q ≠ ⊥) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (t : FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :
    let _ : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) := isDomain_formalRingQ0Lat
    let _ : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :=
      isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O
    let _ : IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :=
      isIntegrallyClosed_formalRingQ0Lat_of_dvr
    let T := FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O
    let I_aug := FormalRingQ0Lat.augIdeal (L := L_q) (M_hi := M_hi) (hL_hi := hL)
      (U := U_grp) (hU := hU) (hUL := hUL) O
    ((puncturedCuspToSpecSections T I_aug).trans
      (formalPuncturedCusp_sectionsEquiv hg hL_ne O))
        (puncturedCuspGlobalRingHom T I_aug t) = t := by
  let _ : IsDomain (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) := isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne O
  let _ : IsIntegrallyClosed (FormalRingQ0Lat L_q M_hi hL U_grp hU hUL O) :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  exact hartogs_comp_puncturedCuspGlobalRingHom _ _
    (two_le_coheight_formalRingQ0Lat_augIdeal hg hL_ne) t

private theorem evalSmul_aux
    {L : S7LevelCoverInput p F 𝔫} [IsAdicComplete (maximalIdeal L.E.O') L.E.O']
    {Q_m : S7QuotientProjModel L} (H_m : S7HodgeSheafOData L Q_m)
    (D_c : FormalCuspChartData (F := F) L.E.O' L.sY')
    (hU_fin : D_c.U.FiniteIndex) (hg : 2 ≤ Module.finrank ℚ F) (hL_ne : D_c.L ≠ ⊥)
    (r : Fin H_m.m) (V : (quotient L.σY').Opens) (hV : IsAffineOpen V)
    (hsecV : Set.range (D_c.section_ ≫ projection L.σY' Q_m.hσ) ⊆ V)
    (hzW : D_c.c ∈ projection L.σY' Q_m.hσ ⁻¹ᵁ V)
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk D_c.c)) (L.Y'.presheaf.stalk D_c.c) ≃+*
      FormalRingQ0Lat D_c.L D_c.M_hi D_c.hL D_c.U D_c.hU D_c.hUL L.E.O')
    (he_lift : e.toRingHom = formalRingQ0LatAdicLiftHom D_c.ψ)
    (ι_z : (formalPuncturedCusp _ (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H_m.U'.toScheme)
    (hι_z : ι_z ≫ H_m.U'.ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom (e.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk D_c.c) _))) ≫ L.Y'.fromSpecStalk D_c.c)
    (triv_z : (InvertibleSheaf.pullback ι_z).obj H_m.ω ≅ InvertibleSheaf.trivial _)
    (a : Γ(quotient L.σY', V)) (s : Γ(H_m.ℰ_O r, V)) :
    let _ : IsDomain (FormalRingQ0Lat D_c.L D_c.M_hi D_c.hL D_c.U D_c.hU D_c.hUL L.E.O') :=
      isDomain_formalRingQ0Lat
    let _ := hU_fin
    FormalRingQ0Lat.constCoeffHom L.E.O'
        (pullCuspFormalSeries H_m hg hU_fin hL_ne L.E.O'
          isIntegrallyClosed_formalRingQ0Lat_of_dvr hzW e ι_z hι_z triv_z (2 * r.1 + 1)
          (pullHodgeSection H_m r V (a • s))) =
      sectionAffineRingHom (D_c.section_ ≫ projection L.σY' Q_m.hσ) hV hsecV a *
        FormalRingQ0Lat.constCoeffHom L.E.O'
          (pullCuspFormalSeries H_m hg hU_fin hL_ne L.E.O'
            isIntegrallyClosed_formalRingQ0Lat_of_dvr hzW e ι_z hι_z triv_z (2 * r.1 + 1)
            (pullHodgeSection H_m r V s)) := by
  let _ : IsDomain (FormalRingQ0Lat D_c.L D_c.M_hi D_c.hL D_c.U D_c.hU D_c.hUL L.E.O') :=
    isDomain_formalRingQ0Lat
  let _ := hU_fin
  rw [pullHodgeSection_smul]
  dsimp only [pullCuspFormalSeries]
  rw [pullCuspSection_smul, map_mul, hartogs_puncturedCuspGlobalRingHom_iso hg hL_ne L.E.O',
    map_mul]
  congr 1
  change FormalRingQ0Lat.constCoeffHom L.E.O'
      (e.toRingHom (AdicCompletion.of _ _ _)) = _
  rw [he_lift, formalRingQ0LatAdicLiftHom_of]
  exact cuspChart_evalStalkHom_pullback D_c (projection L.σY' Q_m.hσ) hV hsecV hzW a

private theorem evalDia_aux
    {L : S7LevelCoverInput p F 𝔫} {Q_m : S7QuotientProjModel L} (H_m : S7HodgeSheafOData L Q_m)
    {L₁ L₂ : Submodule ℤ F} {M₁ M₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₁ : L₁ ≤ ((M₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₂ : L₂ ≤ ((M₂ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U₁ U₂ : Subgroup (𝓞 F)ˣ} (hU_fin₁ : U₁.FiniteIndex) (hU_fin₂ : U₂.FiniteIndex)
    {hU₁ : U₁ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU₂ : U₂ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    {hUL₂ : ∀ u ∈ U₂, ∀ ν ∈ L₂, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₂}
    (hg : 2 ≤ Module.finrank ℚ F)
    (hL_ne₁ : L₁ ≠ ⊥) (hL_ne₂ : L₂ ≠ ⊥)
    (r : Fin H_m.m) (g : L.G) {z₁ z₂ : L.Y'} (hz_g : ((L.σY' g⁻¹).asIso.hom) z₁ = z₂)
    {V₁ V₂ : (quotient L.σY').Opens} (hV_eq : V₁ = V₂)
    (hzW₁ : z₁ ∈ projection L.σY' Q_m.hσ ⁻¹ᵁ V₁)
    (hzW₂ : z₂ ∈ projection L.σY' Q_m.hσ ⁻¹ᵁ V₂)
    (e₁ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₁)) (L.Y'.presheaf.stalk z₁) ≃+*
      FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ L.E.O')
    (e₂ : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z₂)) (L.Y'.presheaf.stalk z₂) ≃+*
      FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ L.E.O')
    (ι₁ : (formalPuncturedCusp _ (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H_m.U'.toScheme)
    (ι₂ : (formalPuncturedCusp _ (FormalRingQ0Lat.augIdeal L.E.O')).toScheme ⟶ H_m.U'.toScheme)
    (hι₁ : ι₁ ≫ H_m.U'.ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom (e₁.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z₁) _))) ≫ L.Y'.fromSpecStalk z₁)
    (hι₂ : ι₂ ≫ H_m.U'.ι =
      (formalPuncturedCusp _ _).ι ≫ Spec.map (CommRingCat.ofHom (e₂.toRingHom.comp
        (algebraMap (L.Y'.presheaf.stalk z₂) _))) ≫ L.Y'.fromSpecStalk z₂)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj H_m.ω ≅ InvertibleSheaf.trivial _)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj H_m.ω ≅ InvertibleSheaf.trivial _)
    (hconst : ∀ x, FormalRingQ0Lat.constCoeffHom L.E.O'
        (formalCuspRingEquivOfAut ((L.σY' g⁻¹).asIso.hom) hz_g e₁ e₂ x) =
      FormalRingQ0Lat.constCoeffHom L.E.O' x)
    (α_dia : NarrowRayClassGroup 𝔫)
    (hα : L.eDia (QuotientGroup.mk g) = α_dia)
    (c_sign : L.E.O')
    (hcocycle : evalUnitEndTop (formalCuspCocycleEnd H_m.linω (2 * r.1 + 1) g ι₁ ι₂
        (formalPuncturedCuspIsoOfRingEquiv L.E.O'
          (formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hz_g e₁ e₂) hconst)
        (formalPuncturedCuspIsoOfAut_comp_ι H_m g hz_g L.E.O' e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂)
        triv₁ triv₂) =
      puncturedCuspGlobalRingHom _ (FormalRingQ0Lat.augIdeal L.E.O')
        (FormalRingQ0Lat.constHom L.E.O' c_sign))
    (s : Γ(H_m.ℰ_O r, V₁)) :
    let _ : IsDomain (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ L.E.O') := isDomain_formalRingQ0Lat
    let _ : IsDomain (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ L.E.O') := isDomain_formalRingQ0Lat
    let _ := hU_fin₁; let _ := hU_fin₂
    FormalRingQ0Lat.constCoeffHom L.E.O'
        (pullCuspFormalSeries H_m hg hU_fin₁ hL_ne₁ L.E.O'
          isIntegrallyClosed_formalRingQ0Lat_of_dvr hzW₁ e₁ ι₁ hι₁ triv₁ (2 * r.1 + 1)
          (pullHodgeSection H_m r V₁ (((H_m.ρℰ_O r α_dia).asHom.app V₁) s))) =
      c_sign * FormalRingQ0Lat.constCoeffHom L.E.O'
        (pullCuspFormalSeries H_m hg hU_fin₂ hL_ne₂ L.E.O'
          isIntegrallyClosed_formalRingQ0Lat_of_dvr hzW₂ e₂ ι₂ hι₂ triv₂ (2 * r.1 + 1)
          (pullHodgeSection H_m r V₂ ((H_m.ℰ_O r).presheaf.map (eqToHom hV_eq.symm).op s))) := by
  intro _ _ _ _
  let π := projection L.σY' Q_m.hσ
  have hW_g : ((L.σY' g⁻¹).asIso.hom) ⁻¹ᵁ (π ⁻¹ᵁ V₂) = π ⁻¹ᵁ V₁ := by
    rw [← Scheme.Hom.comp_preimage, asIso_hom_projection, hV_eq]
  let _ : IsNoetherianRing (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ L.E.O') :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne₁ L.E.O'
  let _ : IsNoetherianRing (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ L.E.O') :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot hg hL_ne₂ L.E.O'
  let _ : IsIntegrallyClosed (FormalRingQ0Lat L₁ M₁ hL₁ U₁ hU₁ hUL₁ L.E.O') :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let _ : IsIntegrallyClosed (FormalRingQ0Lat L₂ M₂ hL₂ U₂ hU₂ hUL₂ L.E.O') :=
    isIntegrallyClosed_formalRingQ0Lat_of_dvr
  let σ_T := formalCuspRingEquivOfAut (L.σY' g⁻¹).asIso.hom hz_g e₁ e₂
  let τ := formalPuncturedCuspIsoOfRingEquiv L.E.O' σ_T hconst
  have hτ := formalPuncturedCuspIsoOfAut_comp_ι H_m g hz_g L.E.O' e₁ e₂ hconst ι₁ ι₂ hι₁ hι₂
  have hlin := pullCuspSection_linAction H_m (2 * r.1 + 1) g hz_g hzW₁ hzW₂ hW_g
    e₁ e₂ ι₁ ι₂ hι₁ hι₂ triv₁ triv₂ τ hτ
    (pullHodgeSection H_m r V₁ (((H_m.ρℰ_O r α_dia).asHom.app V₁) s))
    (pullHodgeSection H_m r V₂ ((H_m.ℰ_O r).presheaf.map (eqToHom hV_eq.symm).op s))
    (by rw [← hα]; exact pullHodgeSection_dia H_m r g hV_eq s)
  let s_pt := pullCuspSection H_m hzW₂ e₂ ι₂ hι₂ triv₂ (2 * r.1 + 1)
    (pullHodgeSection H_m r V₂ ((H_m.ℰ_O r).presheaf.map (eqToHom hV_eq.symm).op s))
  dsimp only [pullCuspFormalSeries]
  rw [hlin, map_mul, hcocycle, hartogs_puncturedCuspGlobalRingHom_iso hg hL_ne₁ L.E.O']
  have hτ_top :
      ((puncturedCuspToSpecSections _ (FormalRingQ0Lat.augIdeal L.E.O')).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne₁ L.E.O')) (τ.appTop s_pt) =
      σ_T (((puncturedCuspToSpecSections _ (FormalRingQ0Lat.augIdeal L.E.O')).trans
        (formalPuncturedCusp_sectionsEquiv hg hL_ne₂ L.E.O')) s_pt) :=
    hartogs_formalPuncturedCuspIso_appTop hg hU_fin₁ hL_ne₁ hU_fin₂ hL_ne₂ L.E.O'
      isIntegrallyClosed_formalRingQ0Lat_of_dvr isIntegrallyClosed_formalRingQ0Lat_of_dvr
      σ_T hconst s_pt
  rw [hτ_top, RingHom.map_mul, hconst]
  congr 1
  change (if PosSupport.zero _ = PosSupport.zero _ then c_sign else 0) = _
  simp

end EvalAux

section EvalBuilder

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

private lemma trueHcuspStepG_aux (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (𝔞 : GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫) :
    ∃ g : (levelCoverTrue U 𝔫).G,
      (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
        GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞 ∧
      (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_ := by
  obtain ⟨g, hg_dia, hsec_orb⟩ := OC.hcuspStepG_dia 𝔞 c
  refine ⟨g, hg_dia, ?_⟩
  change (OC.toS7OrbitCuspChartData.chart c).section_ ≫ _ =
    (OC.toS7OrbitCuspChartData.chart (cuspDiaAct p 𝔞 c)).section_
  rw [OC.toS7OrbitCuspChartData.chart_section c,
    OC.toS7OrbitCuspChartData.chart_section (cuspDiaAct p 𝔞 c)]
  exact hsec_orb

lemma range_chart_sec_subset_cuspOrbitV (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (c : CuspPUnramFin p 𝔫) :
    Set.range ((OC.chart c).section_ ≫ projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ).base ⊆
      (cuspOrbitV U 𝔫 Q OC ⟦c⟧ : Set (quotient (levelCoverTrue U 𝔫).σY')) :=
  range_sec_subset_cuspOrbitV U 𝔫 Q OC c

lemma cuspClosedPt_mem_preimage_orbitV (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    (c : CuspPUnramFin p 𝔫) :
    (OC.chart c).c ∈
      projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ cuspOrbitV U 𝔫 Q OC ⟦c⟧ := by
  have hmem := range_chart_sec_subset_cuspOrbitV OC c ⟨closedPoint (levelCoverTrue U 𝔫).E.O', rfl⟩
  change projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ
    ((OC.chart c).section_ (closedPoint (levelCoverTrue U 𝔫).E.O')) ∈ cuspOrbitV U 𝔫 Q OC ⟦c⟧ at hmem
  exact (OC.chart c).section_closedPoint ▸ hmem

def qExpTrue (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (r : Fin H.m) (c : CuspPUnramFin p 𝔫) :
    Γ(H.ℰ_O r, cuspOrbitV U 𝔫 Q OC ⟦c⟧) →+
      FormalRingQ0Lat (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
        (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O' :=
  let _ := D.hU_fin c
  let _ : IsDomain (FormalRingQ0Lat (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
      (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O') :=
    isDomain_formalRingQ0Lat
  let _ : IsNoetherianRing (FormalRingQ0Lat (OC.chart c).L (OC.chart c).M_hi
      (OC.chart c).hL (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O') :=
    isNoetherianRing_formalRingQ0Lat_of_ne_bot D.hg (D.hL_ne c) (levelCoverTrue U 𝔫).E.O'
  let _ : IsLocalRing (FormalRingQ0Lat (OC.chart c).L (OC.chart c).M_hi (OC.chart c).hL
      (OC.chart c).U (OC.chart c).hU (OC.chart c).hUL (levelCoverTrue U 𝔫).E.O') :=
    isLocalRing_formalRingQ0Lat
  { toFun := fun s ↦ pullCuspFormalSeries H D.hg (D.hU_fin c) (D.hL_ne c)
      (levelCoverTrue U 𝔫).E.O' isIntegrallyClosed_formalRingQ0Lat_of_dvr
      (cuspClosedPt_mem_preimage_orbitV OC c) (D.e_cl c) (D.ι_cl c) (D.hι_cl c)
      (D.triv_cl c) (2 * r.1 + 1) (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s)
    map_zero' := by
      change pullCuspFormalSeries _ _ _ _ _ _ _ _ _ _ _ _
        (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) 0) = 0
      dsimp only [pullCuspFormalSeries]
      rw [pullHodgeSection_zero, pullCuspSection_zero, map_zero]
    map_add' := fun s₁ s₂ ↦ by
      change pullCuspFormalSeries _ _ _ _ _ _ _ _ _ _ _ _
          (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) (s₁ + s₂)) =
        pullCuspFormalSeries _ _ _ _ _ _ _ _ _ _ _ _
            (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s₁) +
          pullCuspFormalSeries _ _ _ _ _ _ _ _ _ _ _ _
            (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s₂)
      dsimp only [pullCuspFormalSeries]
      rw [pullHodgeSection_add, pullCuspSection_add, map_add] }

theorem hqExpTrue_smul (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
    (a : Γ(quotient (levelCoverTrue U 𝔫).σY', cuspOrbitV U 𝔫 Q OC ⟦c⟧))
    (s : Γ(H.ℰ_O r, cuspOrbitV U 𝔫 Q OC ⟦c⟧)) :
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExpTrue D r c (a • s)) =
      sectionAffineRingHom (OC.toS7OrbitCuspChartData.toMultiCuspTateModel.sec c)
        (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦c⟧) (range_sec_subset_cuspOrbitV U 𝔫 Q OC c) a *
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExpTrue D r c s) := by
  have hev := evalSmul_aux H (OC.chart c) (D.hU_fin c) D.hg (D.hL_ne c) r
    (cuspOrbitV U 𝔫 Q OC ⟦c⟧) (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦c⟧)
    (range_chart_sec_subset_cuspOrbitV OC c) (cuspClosedPt_mem_preimage_orbitV OC c)
    (D.e_cl c) (D.he_cl_lift c) (D.ι_cl c) (D.hι_cl c) (D.triv_cl c) a s
  have hsecRing : ∀ {s₁ s₂ : Spec (.of (levelCoverTrue U 𝔫).E.O') ⟶ quotient (levelCoverTrue U 𝔫).σY'}
      (_hs : s₁ = s₂) (h₁ : Set.range s₁.base ⊆ cuspOrbitV U 𝔫 Q OC ⟦c⟧)
      (h₂ : Set.range s₂.base ⊆ cuspOrbitV U 𝔫 Q OC ⟦c⟧),
      sectionAffineRingHom s₁ (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦c⟧) h₁ a =
        sectionAffineRingHom s₂ (isAffineOpen_cuspOrbitV U 𝔫 Q OC ⟦c⟧) h₂ a := by
    intro s₁ s₂ hs _ _; subst hs; rfl
  change FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
      (pullCuspFormalSeries H D.hg (D.hU_fin c) (D.hL_ne c) (levelCoverTrue U 𝔫).E.O'
        isIntegrallyClosed_formalRingQ0Lat_of_dvr (cuspClosedPt_mem_preimage_orbitV OC c)
        (D.e_cl c) (D.ι_cl c) (D.hι_cl c) (D.triv_cl c) (2 * r.1 + 1)
        (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) (a • s))) = _
  erw [← hsecRing rfl (range_chart_sec_subset_cuspOrbitV OC c)
    (range_sec_subset_cuspOrbitV U 𝔫 Q OC c)]
  exact hev

theorem hqExpTrue_dia (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (hpos : HPosProp F p 𝔫) (r : Fin H.m)
    (𝔞 : GlobalNumberFields.idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
    (s : Γ(H.ℰ_O r, cuspOrbitV U 𝔫 Q OC ⟦c⟧)) :
    FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (qExpTrue D r c
          (((H.ρℰ_O r (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞)).asHom.app
            (cuspOrbitV U 𝔫 Q OC ⟦c⟧)) s)) =
      cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c *
        FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
          (qExpTrue D r (cuspDiaAct p 𝔞 c)
            ((H.ℰ_O r).presheaf.map
              (eqToHom (congrArg (cuspOrbitV U 𝔫 Q OC) (cuspDiaAct_mk p 𝔞 c))).op s)) := by
  let c' := cuspDiaAct p 𝔞 c
  obtain ⟨g, hg_dia, hsec_g⟩ := trueHcuspStepG_aux OC 𝔞 c
  have hV_eq : cuspOrbitV U 𝔫 Q OC ⟦c⟧ = cuspOrbitV U 𝔫 Q OC ⟦c'⟧ :=
    congrArg (cuspOrbitV U 𝔫 Q OC) (cuspDiaAct_mk p 𝔞 c).symm
  exact evalDia_aux H (D.hU_fin c) (D.hU_fin c') D.hg (D.hL_ne c) (D.hL_ne c')
    r g (cuspClosedPt_act_eq OC hsec_g) hV_eq
    (cuspClosedPt_mem_preimage_orbitV OC c) (cuspClosedPt_mem_preimage_orbitV OC c')
    (D.e_cl c) (D.e_cl c') (D.ι_cl c) (D.ι_cl c') (D.hι_cl c) (D.hι_cl c')
    (D.triv_cl c) (D.triv_cl c') (chart_constCoeff_aut D g hsec_g)
    (GlobalNumberFields.rayClassMk (narrowRayModulus 𝔫) 𝔞) hg_dia
    (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)
    (D.hcocycle_dia_cl hpos r 𝔞 c g hg_dia hsec_g (chart_constCoeff_aut D g hsec_g)) s

/-- Unconditional `TrueTateQExpInput` construction from `TrueCoverFormalHodgeTrivInput`. -/
def mkTrueTateQExpInput (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (hpos : HPosProp F p 𝔫) :
    TrueTateQExpInput U 𝔫 Q.toPow.toQuot OC.toS7OrbitCuspChartData H hpos where
  V := cuspOrbitV U 𝔫 Q OC
  hV := isAffineOpen_cuspOrbitV U 𝔫 Q OC
  hsecV := range_sec_subset_cuspOrbitV U 𝔫 Q OC
  Lat := fun c ↦ (OC.chart c).L
  M_hi := fun c ↦ (OC.chart c).M_hi
  hLat := fun c ↦ (OC.chart c).hL
  U_grp := fun c ↦ (OC.chart c).U
  hU := fun c ↦ (OC.chart c).hU
  hUL := fun c ↦ (OC.chart c).hUL
  qExp := qExpTrue D
  hqExp_smul := hqExpTrue_smul D
  hqExp_dia := hqExpTrue_dia D hpos

/-- Unconditional `S7TateConstTermEvalData` construction (`WP6(E)` part 1) from
`D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H`. -/
def mkS7TateConstTermEvalData (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (hpos : HPosProp F p 𝔫) :
    S7TateConstTermEvalData (trueClosedBoundary U 𝔫 OC.toS7OrbitCuspChartData) H hpos :=
  (mkTrueTateQExpInput D hpos).toRawEvalData.unitScale D.u₀ D.hu₀_dia

end EvalBuilder

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
