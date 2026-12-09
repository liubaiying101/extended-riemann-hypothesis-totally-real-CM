module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.TrivEquivariance

/-!
# Uniform Cusp-Point Chart Bundle

`CuspPointCharts D y` packages, uniformly for a closed char-`p` point and a generic char-`0`
boundary point `y` of `quotient (levelCoverTrue U 𝔫).σY'`, the formal Tate–Hodge data of
`D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H` at the points `z c = (OC.chart c).section_ pt`
over `pt = Q.sBase y`, over a base ring `A` (`O'` resp. `FractionRing O'`) with
`A ≃+* cuspPointRing O' Q.sBase y`. The stalk identification at `y` is built from such a bundle.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section CuspPointCharts

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- Points `z c = (OC.chart c).section_ pt` move along section-compatible automorphisms. -/
theorem chartPt_act_eq (OC : TrueOrbitCuspChartInput U 𝔫 Q)
    {pt : Spec (.of (levelCoverTrue U 𝔫).E.O')} {z : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).Y'}
    (hz : ∀ c, (OC.chart c).section_ pt = z c) {c₁ c₂ : CuspPUnramFin p 𝔫}
    {g : (levelCoverTrue U 𝔫).G}
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_) :
    ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom (z c₁) = z c₂ := by
  rw [← hz c₁, ← hz c₂, ← hsec]
  rfl

/-- **Uniform cusp-point chart bundle** at a boundary point `y` (closed or generic). -/
structure CuspPointCharts (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY') where
  A : Type
  [instCommRing : CommRing A]
  [instIsDomain : IsDomain A]
  [instNoeth : IsNoetherianRing A]
  [instLocal : IsLocalRing A]
  [instAlg : Algebra (levelCoverTrue U 𝔫).E.O' A]
  hIC : ∀ c, IsIntegrallyClosed (CuspFormalRing OC c A)
  hA_frac : ∀ a : A, ∃ o₁ o₂ : (levelCoverTrue U 𝔫).E.O',
    algebraMap (levelCoverTrue U 𝔫).E.O' A o₂ ≠ 0 ∧
      a * algebraMap (levelCoverTrue U 𝔫).E.O' A o₂ = algebraMap (levelCoverTrue U 𝔫).E.O' A o₁
  pt : Spec (.of (levelCoverTrue U 𝔫).E.O')
  hpt : Q.toPow.toQuot.sBase y = pt
  z : CuspPUnramFin p 𝔫 → (levelCoverTrue U 𝔫).Y'
  hz : ∀ c, (OC.chart c).section_ pt = z c
  hzU : ∀ c, z c ∉ H.U'
  e : ∀ c, AdicCompletion (maximalIdeal ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (z c)))
      ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (z c)) ≃+* CuspFormalRing OC c A
  ι : ∀ c, (formalPuncturedCusp (CuspFormalRing OC c A) (FormalRingQ0Lat.augIdeal A)).toScheme ⟶
    H.U'.toScheme
  hι : ∀ c, ι c ≫ H.U'.ι =
    (formalPuncturedCusp (CuspFormalRing OC c A) (FormalRingQ0Lat.augIdeal A)).ι ≫
      Spec.map (CommRingCat.ofHom ((e c).toRingHom.comp
        (algebraMap ((levelCoverTrue U 𝔫).Y'.presheaf.stalk (z c)) _))) ≫
      (levelCoverTrue U 𝔫).Y'.fromSpecStalk (z c)
  triv : ∀ c, (InvertibleSheaf.pullback (ι c)).obj H.ω ≅ InvertibleSheaf.trivial _
  hconst_aut : ∀ (c₁ c₂ : CuspPUnramFin p 𝔫) (g : (levelCoverTrue U 𝔫).G)
      (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart c₂).section_) (x : CuspFormalRing OC c₂ A),
    FormalRingQ0Lat.constCoeffHom A (formalCuspRingEquivOfAut
        ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom (chartPt_act_eq OC hz hsec) (e c₁) (e c₂) x) =
      FormalRingQ0Lat.constCoeffHom A x
  hstab : ∀ (c : CuspPUnramFin p 𝔫) (f : CuspFormalRing OC c A),
    (∀ (h : (levelCoverTrue U 𝔫).H₁)
        (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
          (OC.chart c).section_),
        formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom
          (chartPt_act_eq OC hz hfix) (e c) (e c) f = f) ↔
      (∀ u : D.U_grp c, FormalQSeries.smulUnit u.1 (D.hU_grp c u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport (OC.chart c).M_hi, ν.1 ∉ D.Lat c → f.1.1.coeff ν = 0)
  hcoc_stab : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫) (h : (levelCoverTrue U 𝔫).H₁)
      (hfix : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom =
        (OC.chart c).section_),
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) h.1 (ι c) (ι c)
        (formalPuncturedCuspIsoOfRingEquiv A (formalCuspRingEquivOfAut
          ((levelCoverTrue U 𝔫).σY' h.1⁻¹).asIso.hom (chartPt_act_eq OC hz hfix) (e c) (e c))
          (hconst_aut c c h.1 hfix))
        (formalPuncturedCuspIsoOfAut_comp_ι H h.1 (chartPt_act_eq OC hz hfix) A (e c) (e c)
          (hconst_aut c c h.1 hfix) (ι c) (ι c) (hι c) (hι c))
        (triv c) (triv c)) = 1
  hcoc_dia : HPosProp F p 𝔫 →
    ∀ (r : Fin H.m) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (c : CuspPUnramFin p 𝔫)
      (g : (levelCoverTrue U 𝔫).G)
      (_hg_dia : (levelCoverTrue U 𝔫).eDia (QuotientGroup.mk g) =
        rayClassMk (narrowRayModulus 𝔫) 𝔞)
      (hsec_g : (OC.chart c).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
        (OC.chart (cuspDiaAct p 𝔞 c)).section_),
      evalUnitEndTop (formalCuspCocycleEnd H.linω (2 * r.1 + 1) g (ι c) (ι (cuspDiaAct p 𝔞 c))
        (formalPuncturedCuspIsoOfRingEquiv A (formalCuspRingEquivOfAut
          ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom (chartPt_act_eq OC hz hsec_g) (e c)
            (e (cuspDiaAct p 𝔞 c))) (hconst_aut c _ g hsec_g))
        (formalPuncturedCuspIsoOfAut_comp_ι H g (chartPt_act_eq OC hz hsec_g) A (e c)
          (e (cuspDiaAct p 𝔞 c)) (hconst_aut c _ g hsec_g) (ι c) (ι (cuspDiaAct p 𝔞 c))
          (hι c) (hι (cuspDiaAct p 𝔞 c)))
        (triv c) (triv (cuspDiaAct p 𝔞 c))) =
        puncturedCuspGlobalRingHom _ _ (FormalRingQ0Lat.constHom A
          (algebraMap (levelCoverTrue U 𝔫).E.O' A (cuspDiaBorelSign p (2 * r.1 + 1 : ℤ) 𝔞 c)))
  eA : A ≃+* cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y
  heA : ∀ o : (levelCoverTrue U 𝔫).E.O', eA (algebraMap _ A o) = algebraMap _ _ o
  he_O : ∀ (c : CuspPUnramFin p 𝔫) (o : (levelCoverTrue U 𝔫).E.O'),
    (e c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' (z c)
      ((levelCoverTrue U 𝔫).sY'.appTop
        ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o)))).1.1 =
      FormalQSeries.constHom (algebraMap (levelCoverTrue U 𝔫).E.O' A o)
  he_const : ∀ (c : CuspPUnramFin p 𝔫)
      (hπ : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ (z c) = y)
      (hy : y ∈ Set.range (OC.toMultiCuspTateModel.sec c).base)
      (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)),
    eA (FormalRingQ0Lat.constCoeffHom A
        (e c (adicFiberMap (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ) hπ a))) =
      secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
        (OC.toMultiCuspTateModel.hsec_over c) hy a
  hser : ∀ (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
      (hzW : z c ∈ projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ
        cuspOrbitV U 𝔫 Q OC ⟦c⟧)
      (s : Γ(H.ℰ_O r, cuspOrbitV U 𝔫 Q OC ⟦c⟧)),
    eA (FormalRingQ0Lat.constCoeffHom A (pullCuspFormalSeries H D.hg (D.hU_fin c) (D.hL_ne c) A
        (hIC c) hzW (e c) (ι c) (hι c) (triv c) (2 * r.1 + 1)
        (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s))) =
      algebraMap _ _ (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExpTrue D r c s))

attribute [instance] CuspPointCharts.instCommRing CuspPointCharts.instIsDomain
  CuspPointCharts.instNoeth CuspPointCharts.instLocal CuspPointCharts.instAlg

end CuspPointCharts

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
