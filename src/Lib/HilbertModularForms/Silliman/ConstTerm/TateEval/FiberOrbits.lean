module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.CuspStalkIdent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CuspOrbitRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
import Mathlib.Tactic.ByContra

/-!
# Closed-Point Section Rigidity and Boundary `L.H₁`-Orbit Decomposition

1. `section_eq_of_closedPoint_eq`: two cusp sections agreeing at `closedPoint L.E.O'` are equal
   (via `OC.haug_same_orb` and `closedPoint_ne_of_section_ne`).
2. `dvr_spec_eq_generic_or_closed`: every point of `Spec (.of O)` for a DVR `O` is either
   `genericPoint` or `closedPoint O`.
3. `cuspFiberOrbitEquiv`: canonical bijection
   `CuspFiberIndex OC.toMultiCuspTateModel.sec y ≃ Quotient (MulAction.orbitRel L.H₁ { z : L.Y' // π z = y })`
   at every closed and generic boundary point `y`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

attribute [local instance] MvPolynomial.gradedAlgebra

section ClosedRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma orbitChart_haug {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫))
    (g : (levelCoverTrue U 𝔫).G)
    (hpt : ((OC.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫
        ((levelCoverTrue U 𝔫).σY' g).asIso.hom) (closedPoint (levelCoverTrue U 𝔫).E.O') =
      (OC.toS7OrbitCuspChartData.orbitChart q₂).c)
    (Q_id : Ideal (OC.toS7OrbitCuspChartData.orbitChart q₂).T) (hQp : Q_id.IsPrime)
    (hQ : Q_id.comap (formalRingQ0LatAdicLiftHom (OC.toS7OrbitCuspChartData.orbitChart q₂).ψ) =
      RingHom.ker (sectionCompletedEvalHom (OC.toS7OrbitCuspChartData.orbitChart q₂)
        ((OC.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫
          ((levelCoverTrue U 𝔫).σY' g).asIso.hom) hpt)) :
    FormalRingQ0Lat.augIdeal (levelCoverTrue U 𝔫).E.O' ≤ Q_id := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let g' : TrueCoverGroup U.G 𝔫 := g
  obtain ⟨ho, hq⟩ := chartOfYOrbUnr_eq_pair_of_closedPoint_eq U 𝔫
    (OC.chartOrb q₁) (OC.chartOrb q₂) g' hpt
  have : IsOpenImmersion (yTrueUnrι U 𝔫 (OC.orbIdx q₂) (OC.compQ q₂)) :=
    isOpenImmersion_yTrueUnrι U 𝔫 (OC.orbIdx q₂) (OC.compQ q₂)
  let h_el := yTrueActElem U.G 𝔫 g' (OC.orbIdx q₁) (OC.compQ q₁)
  let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (OC.orbIdx q₂) :=
    (OC.chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (OC.orbIdx q₁) h_el).asIso.hom ≫
      eqToHom (congrArg (yOrbUnr U 𝔫) ho)
  have hsec₁ : sec₁ ≫ yTrueUnrι U 𝔫 (OC.orbIdx q₂) (OC.compQ q₂) =
      (OC.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫
        ((levelCoverTrue U 𝔫).σY' g).asIso.hom :=
    ((Category.assoc _ _ _).trans
      ((congrArg ((OC.chartOrb q₁).section_ ≫ ·)
        ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (eqToHom_comp_yTrueUnrι U 𝔫 ho hq)))).trans
        (Category.assoc _ _ _).symm)).trans
      (chartOfYOrbUnr_section_comp_act U 𝔫 (OC.orbIdx q₁) (OC.compQ q₁) (OC.chartOrb q₁) g').symm
  exact @augIdeal_le_prime_ofOpenImmersion F _ _ _ U.S.OUnr _ _ _ _ _ _ _ _
    (OC.chartOrb q₂) (yTrueUnrι U 𝔫 (OC.orbIdx q₂) (OC.compQ q₂)) _
    (yTrueUnrι_base U 𝔫 (OC.orbIdx q₂) (OC.compQ q₂))
    ((OC.toS7OrbitCuspChartData.orbitChart q₁).section_ ≫
      ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
    hpt sec₁ hsec₁ (OC.haug_same_orb q₁ q₂ ho h_el) Q_id hQp hQ

theorem section_eq_of_closedPoint_eq {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {M_key : ℕ}
    {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) {c₁ c₂ : CuspPUnramFin p 𝔫}
    (g : (levelCoverTrue U 𝔫).G)
    (hpt : ((OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom)
        (closedPoint (levelCoverTrue U 𝔫).E.O') = (OC.chart c₂).c) :
    (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g).asIso.hom = (OC.chart c₂).section_ := by
  let L := levelCoverTrue U 𝔫
  let π := projection L.σY' Q.toPow.toQuot.hσ
  let cp : Spec (.of L.E.O') := closedPoint L.E.O'
  have hπ_pt : OC.toMultiCuspTateModel.sec c₁ cp = OC.toMultiCuspTateModel.sec c₂ cp := by
    have h1 := congrArg π.base hpt
    change (OC.toMultiCuspTateModel.sec c₁) cp = (OC.toMultiCuspTateModel.sec c₂) cp
    rw [← (OC.chart c₂).section_closedPoint] at h1
    change ((OC.chart c₁).section_ ≫ (L.σY' g).asIso.hom ≫ π) cp =
      ((OC.chart c₂).section_ ≫ π) cp at h1
    rw [asIso_hom_projection] at h1
    exact h1
  have hrel : (cuspDiaSetoid p 𝔫).r c₁ c₂ := by
    by_contra hne; exact OC.hsep hne hπ_pt
  let g' := (OC.cuspStepG c₂)⁻¹ * g * OC.cuspStepG c₁
  have hc1 : (OC.chart c₁).section_ =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫
        (L.σY' (OC.cuspStepG c₁)).asIso.hom :=
    OC.toS7OrbitCuspChartData.chart_section c₁
  have hc2 : (OC.chart c₂).section_ =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧).section_ ≫
        (L.σY' (OC.cuspStepG c₂)).asIso.hom :=
    OC.toS7OrbitCuspChartData.chart_section c₂
  have hLHS : (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫ (L.σY' g').asIso.hom =
      ((OC.chart c₁).section_ ≫ (L.σY' g).asIso.hom) ≫
        (L.σY' (OC.cuspStepG c₂)⁻¹).asIso.hom := by
    rw [hc1, Category.assoc, Category.assoc, aut_mul_asIso_hom, aut_mul_asIso_hom]
  have hpt_orb : ((OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫
      (L.σY' g').asIso.hom) cp =
      (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧).c := by
    rw [hLHS, Scheme.Hom.comp_apply, hpt, ← (OC.chart c₂).section_closedPoint,
      ← (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧).section_closedPoint]
    have hinv : ((OC.chart c₂).section_ ≫ (L.σY' (OC.cuspStepG c₂)⁻¹).asIso.hom) =
        (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧).section_ := by
      rw [hc2, Category.assoc, aut_mul_asIso_hom, inv_mul_cancel, map_one]; rfl
    exact congrArg (fun f : Spec (.of L.E.O') ⟶ L.Y' ↦ f cp) hinv
  have hsec_over : ((OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫
      (L.σY' g').asIso.hom) ≫ L.sY' = 𝟙 _ := by
    rw [Category.assoc, L.hσY'_over, (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_over]
  have heq_orb : (OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫
      (L.σY' g').asIso.hom = (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧).section_ := by
    by_contra hne
    have hnorm := isNormalScheme_levelCoverTrue U 𝔫
    have hgr := isGRing_stalk_levelCoverTrue U 𝔫
    exact closedPoint_ne_of_section_ne (OC.toS7OrbitCuspChartData.orbitChart ⟦c₂⟧)
      ((OC.toS7OrbitCuspChartData.orbitChart ⟦c₁⟧).section_ ≫ (L.σY' g').asIso.hom)
      hsec_over hne (fun h ↦ orbitChart_haug OC ⟦c₁⟧ ⟦c₂⟧ g' h) hpt_orb
  have hfin := congrArg (· ≫ (L.σY' (OC.cuspStepG c₂)).asIso.hom) heq_orb
  rw [hLHS, Category.assoc, aut_mul_asIso_hom, mul_inv_cancel, ← hc2] at hfin
  simpa [map_one] using hfin

theorem dvr_spec_eq_generic_or_closed (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] (x : Spec (.of O)) :
    x = genericPoint (Spec (.of O)) ∨ x = closedPoint O := by
  by_cases hbot : x.asIdeal = ⊥
  · left
    exact PrimeSpectrum.ext (hbot.trans (congrArg PrimeSpectrum.asIdeal
      (genericPoint_eq_bot_of_affine (.of O))).symm)
  · right
    exact PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (Ideal.IsPrime.isMaximal x.isPrime hbot))

end ClosedRigidity

section FiberOrbits

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `L.H₁`-action on a fiber `{ z : L.Y' // π z = y }` of the quotient projection. -/
@[instance_reducible]
def fiberH₁Action {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (y : quotient L.σY') :
    MulAction L.H₁ { z : L.Y' // projection L.σY' Q.hσ z = y } where
  smul h z := ⟨(L.σY' h.1).asIso.hom z.1, by
    rw [← Scheme.Hom.comp_apply, asIso_hom_projection]; exact z.2⟩
  one_smul z := Subtype.ext (by change (L.σY' 1).asIso.hom z.1 = z.1; simp)
  mul_smul h₁ h₂ z := Subtype.ext (by
    change (L.σY' (h₁.1 * h₂.1)).asIso.hom z.1 =
      (L.σY' h₁.1).asIso.hom ((L.σY' h₂.1).asIso.hom z.1)
    rw [← Scheme.Hom.comp_apply, aut_mul_asIso_hom])

/-- Canonical bijection between `CuspFiberIndex OC.toMultiCuspTateModel.sec y` and
`L.H₁`-orbits in `{ z : L.Y' // π z = y }` at every closed and generic boundary point `y`. -/
def cuspFiberOrbitEquiv {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
    (OC : TrueOrbitCuspChartInput U 𝔫 Q) (y : ↥(quotient (levelCoverTrue U 𝔫).σY'))
    (hy : y ∈ ⋃ c : CuspPUnramFin p 𝔫, Set.range (OC.toMultiCuspTateModel.sec c).base) :
    let L := levelCoverTrue U 𝔫
    let _ := fiberH₁Action (Q := Q.toPow.toQuot) y
    CuspFiberIndex OC.toMultiCuspTateModel.sec y ≃
      Quotient (MulAction.orbitRel L.H₁
        { z : L.Y' // projection L.σY' Q.toPow.toQuot.hσ z = y }) := by
  let L := levelCoverTrue U 𝔫
  let π := projection L.σY' Q.toPow.toQuot.hσ
  let _ := fiberH₁Action (Q := Q.toPow.toQuot) y
  let pt₀ : Spec (.of L.E.O') := Q.toPow.toQuot.sBase y
  have hpt_of : ∀ (c : CuspPUnramFin p 𝔫) (pt : Spec (.of L.E.O')),
      OC.toMultiCuspTateModel.sec c pt = y → pt = pt₀ := fun c pt hpt ↦ by
    have h1 : (OC.toMultiCuspTateModel.sec c ≫ Q.toPow.toQuot.sBase) pt = pt₀ :=
      congrArg Q.toPow.toQuot.sBase.base hpt
    have hsec_over : OC.toMultiCuspTateModel.sec c ≫ Q.toPow.toQuot.sBase = 𝟙 _ := by
      change ((OC.chart c).section_ ≫ π) ≫ Q.toPow.toQuot.sBase = 𝟙 _
      rw [Category.assoc, Q.hπ_over, (OC.chart c).section_over]
    rw [hsec_over] at h1
    exact h1
  let mapFn : CuspFiberIndex OC.toMultiCuspTateModel.sec y →
      Quotient (MulAction.orbitRel L.H₁ { z : L.Y' // π z = y }) := fun i ↦
    Quotient.mk _ ⟨(OC.chart i.1).section_ pt₀, by
      obtain ⟨pt, hpt⟩ := i.2
      rw [← hpt_of i.1 pt hpt]
      exact hpt⟩
  refine Equiv.ofBijective mapFn ⟨?_, ?_⟩
  · intro i₁ i₂ heq
    obtain ⟨h, hh⟩ := Quotient.exact heq
    have hh_pt : ((OC.chart i₂.1).section_ ≫ (L.σY' h.1).asIso.hom) pt₀ =
        (OC.chart i₁.1).section_ pt₀ :=
      congrArg Subtype.val hh
    have hsec_eq : (OC.chart i₂.1).section_ ≫ (L.σY' h.1).asIso.hom = (OC.chart i₁.1).section_ := by
      rcases dvr_spec_eq_generic_or_closed L.E.O' pt₀ with hgen | hcl
      · rw [hgen] at hh_pt
        refine section_eq_of_genericPoint_eq U 𝔫 ?_ (OC.chart i₁.1).section_over hh_pt
        rw [Category.assoc, L.hσY'_over, (OC.chart i₂.1).section_over]
      · rw [hcl, (OC.chart i₁.1).section_closedPoint] at hh_pt
        exact section_eq_of_closedPoint_eq OC h.1 hh_pt
    have hrel : (cuspDiaSetoid p 𝔫).r i₂.1 i₁.1 := by
      by_contra hne
      have hsec_m : OC.toMultiCuspTateModel.sec i₂.1 = OC.toMultiCuspTateModel.sec i₁.1 := by
        change (OC.chart i₂.1).section_ ≫ π = (OC.chart i₁.1).section_ ≫ π
        rw [← hsec_eq, Category.assoc, asIso_hom_projection]
      exact OC.hsep hne (congrArg (fun f : Spec (.of L.E.O') ⟶ _ ↦
        f (closedPoint L.E.O')) hsec_m)
    obtain ⟨𝔞, h𝔞⟩ := exists_cuspDiaAct_of_cuspDiaSetoid hrel
    obtain ⟨g₀, hg₀_dia, hg₀_sec⟩ := chart_cuspDiaAct_act OC 𝔞 i₂.1
    rw [← h𝔞] at hg₀_sec
    let g' := g₀ * h.1
    have hg'_dia : L.eDia (QuotientGroup.mk g') = rayClassMk (narrowRayModulus 𝔫) 𝔞 := by
      have hh1 : (QuotientGroup.mk h.1 : L.G ⧸ L.H₁) = 1 :=
        (QuotientGroup.eq_one_iff h.1).mpr h.2
      rw [show g' = g₀ * h.1 from rfl, QuotientGroup.mk_mul, hh1, mul_one]; exact hg₀_dia
    have hg'_fix : (OC.chart i₂.1).section_ ≫ (L.σY' g'⁻¹).asIso.hom = (OC.chart i₂.1).section_ := by
      rw [show g'⁻¹ = h.1⁻¹ * g₀⁻¹ from mul_inv_rev g₀ h.1, ← aut_mul_asIso_hom,
        ← Category.assoc, hg₀_sec, ← hsec_eq, Category.assoc, aut_mul_asIso_hom, inv_mul_cancel,
        map_one]
      rfl
    let s := OC.cuspStepG i₂.1
    let g'' := s⁻¹ * g' * s
    have hg''_dia : L.eDia (QuotientGroup.mk g'') = rayClassMk (narrowRayModulus 𝔫) 𝔞 := by
      have hcomm : L.eDia (QuotientGroup.mk (s⁻¹ * g' * s)) = L.eDia (QuotientGroup.mk g') := by
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, map_mul, map_inv]
        rw [mul_comm _ (L.eDia (QuotientGroup.mk g')), mul_assoc, inv_mul_cancel, mul_one]
      exact hcomm.trans hg'_dia
    have hg''_fix : (OC.toS7OrbitCuspChartData.orbitChart ⟦i₂.1⟧).section_ ≫
        (L.σY' g''⁻¹).asIso.hom =
        (OC.toS7OrbitCuspChartData.orbitChart ⟦i₂.1⟧).section_ := by
      have hc := congrArg (· ≫ (L.σY' s⁻¹).asIso.hom) hg'_fix
      have hc2 : (OC.chart i₂.1).section_ =
          (OC.toS7OrbitCuspChartData.orbitChart ⟦i₂.1⟧).section_ ≫ (L.σY' s).asIso.hom :=
        OC.toS7OrbitCuspChartData.chart_section i₂.1
      rw [hc2] at hc
      simp only [Category.assoc, aut_mul_asIso_hom] at hc
      rw [show s⁻¹ * (g'⁻¹ * s) = g''⁻¹ by simp [g'', mul_assoc],
        show s⁻¹ * s = 1 by simp, map_one] at hc
      exact hc.trans (Category.comp_id _)
    have hstab_out : cuspDiaAct p 𝔞 (Quotient.out (⟦i₂.1⟧ : Quotient (cuspDiaSetoid p 𝔫))) =
        Quotient.out (⟦i₂.1⟧ : Quotient (cuspDiaSetoid p 𝔫)) :=
      (OC.hstab_image ⟦i₂.1⟧ 𝔞).mp ⟨g'', hg''_dia, hg''_fix⟩
    have hrel_out : (cuspDiaSetoid p 𝔫).r (Quotient.out (⟦i₂.1⟧ : Quotient (cuspDiaSetoid p 𝔫)))
        i₂.1 :=
      Quotient.exact (Quotient.out_eq _)
    obtain ⟨𝔟, h𝔟⟩ := exists_cuspDiaAct_of_cuspDiaSetoid hrel_out
    apply Subtype.ext
    rw [h𝔞, h𝔟, cuspDiaAct_comm, hstab_out]
  · rintro ⟨z, hz⟩
    obtain ⟨c₀, pt, hpt⟩ := Set.mem_iUnion.mp hy
    have hpt_eq : pt = pt₀ := hpt_of c₀ pt hpt
    subst hpt_eq
    have hπ_eq : π ((OC.chart c₀).section_ pt₀) = π z := hpt.trans hz.symm
    let cov := invariantAffineCover L.σY' Q.toPow.toQuot.hσ
    let U : InvariantAffineOpens L.σY' := Scheme.Cover.idx cov z
    have hzU : z ∈ U.val := U.property.1.range_fromSpec.le (Scheme.Cover.covers cov z)
    let _ := Scheme.sectionsMulSemiringAction L.σY' U.property.2
    have hpb := isPullback_projection_fromSpec Q.toPow.toQuot.hσ U
    obtain ⟨p₂, hp₂⟩ : z ∈ Set.range U.property.1.fromSpec := U.property.1.range_fromSpec.ge hzU
    have hc₀U : (OC.chart c₀).section_ pt₀ ∈ U.val := by
      have himg : π ((OC.chart c₀).section_ pt₀) ∈ Set.range (chartι L.σY' U) := by
        rw [hπ_eq, ← hp₂, ← Scheme.Hom.comp_apply, fromSpec_projection Q.toPow.toQuot.hσ U,
          Scheme.Hom.comp_apply]
        exact ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := himg
      have heq_img := IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback hpb ⊤
      have hmem_pre : (OC.chart c₀).section_ pt₀ ∈ π ⁻¹ᵁ ((chartι L.σY' U) ''ᵁ ⊤) := by
        change π ((OC.chart c₀).section_ pt₀) ∈ (chartι L.σY' U).base '' Set.univ
        rw [Set.image_univ, ← hw]; exact ⟨w, rfl⟩
      rw [← heq_img] at hmem_pre
      rcases hmem_pre with ⟨v, _, hv⟩
      exact U.property.1.range_fromSpec.le ⟨v, hv⟩
    obtain ⟨p₁, hp₁⟩ : (OC.chart c₀).section_ pt₀ ∈ Set.range U.property.1.fromSpec :=
      U.property.1.range_fromSpec.ge hc₀U
    have hproj_eq : AffineInvariantQuotient.projection Γ(L.Y', U.val) L.G p₁ =
        AffineInvariantQuotient.projection Γ(L.Y', U.val) L.G p₂ := by
      apply (chartι L.σY' U).isOpenEmbedding.injective
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
        ← fromSpec_projection Q.toPow.toQuot.hσ U, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
        hp₁, hp₂, hπ_eq]
    obtain ⟨g_y, hg_y⟩ := (affineProjection_eq_iff_exists_fromSpec_eq U p₁ p₂).mp hproj_eq
    rw [hp₁, hp₂] at hg_y
    obtain ⟨𝔞, h𝔞⟩ :=
      rayClassMk_surjective (narrowRayModulus 𝔫) (L.eDia (QuotientGroup.mk g_y⁻¹))
    obtain ⟨g₀, hg₀_dia, hg₀_sec⟩ := chart_cuspDiaAct_act OC 𝔞 c₀
    let c₁ := cuspDiaAct p 𝔞 c₀
    let i₁ : CuspFiberIndex OC.toMultiCuspTateModel.sec y :=
      ⟨c₁, ⟨pt₀, by
        have hsec1 : OC.toMultiCuspTateModel.sec c₁ = OC.toMultiCuspTateModel.sec c₀ :=
          sec_cuspDiaAct OC.hsec_dia 𝔞 c₀
        change (OC.toMultiCuspTateModel.sec c₁) pt₀ = y
        rw [hsec1]
        exact hpt⟩⟩
    refine ⟨i₁, Quotient.sound ?_⟩
    let h_el := g₀⁻¹ * g_y⁻¹
    have hh_mem : h_el ∈ L.H₁ := by
      rw [← QuotientGroup.eq_one_iff]
      apply L.eDia.injective
      rw [map_one, show h_el = g₀⁻¹ * g_y⁻¹ from rfl, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        map_mul, map_inv, hg₀_dia, ← h𝔞, inv_mul_cancel]
    refine ⟨⟨h_el, hh_mem⟩, Subtype.ext ?_⟩
    change (L.σY' h_el).asIso.hom z = (OC.chart i₁.1).section_ pt₀
    dsimp only [i₁, c₁, h_el]
    rw [hg_y, ← Scheme.Hom.comp_apply, aut_mul_asIso_hom, mul_assoc, inv_mul_cancel, mul_one]
    change (L.σY' g₀⁻¹).asIso.hom ((OC.chart c₀).section_ pt₀) = (OC.chart (cuspDiaAct p 𝔞 c₀)).section_ pt₀
    rw [← hg₀_sec]; rfl

end FiberOrbits

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
