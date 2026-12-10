module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing

/-!
# Closed-Point Cusp Chart Auxiliaries

At a closed char-`p` boundary point `y` of `quotient (levelCoverTrue U 𝔫).σY'`:
1. `closedPointRingEquiv y hy_cl : O' ≃+* cuspPointRing O' Q.sBase y` (localization at units).
2. `closed_he_const`: constant terms of `D.e_cl c` along the completed fiber map agree with
   `secCompletedEval` of the quotient cusp section.
3. `closed_he_O`: `D.e_cl c` sends base scalars to constant series.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Opposite
  TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section ClosedChartsAuxGeneral

/-- `O ≃+* Localization.AtPrime x.asIdeal` for a local ring `O` at its closed point `x`. -/
def localRingPointEquiv (O : Type) [CommRing O] [IsLocalRing O] (x : PrimeSpectrum O)
    (hx : x = closedPoint O) : O ≃+* Localization.AtPrime x.asIdeal :=
  have hmax : x.asIdeal = maximalIdeal O := by rw [hx]; rfl
  (IsLocalization.atUnits O x.asIdeal.primeCompl (S := Localization.AtPrime x.asIdeal)
    fun u hu ↦ (IsUnit.mem_submonoid_iff u).mpr
      (notMem_maximalIdeal.mp (show u ∉ maximalIdeal O from hmax ▸ hu))).toRingEquiv

theorem localRingPointEquiv_apply (O : Type) [CommRing O] [IsLocalRing O] (x : PrimeSpectrum O)
    (hx : x = closedPoint O) (o : O) :
    localRingPointEquiv O x hx o = algebraMap O (Localization.AtPrime x.asIdeal) o :=
  rfl

private theorem closedPointStalkEval_apply_stalkIso (O : Type) [CommRing O] [IsLocalRing O]
    (o : O) :
    closedPointStalkEval O
      ((StructureSheaf.stalkIso O (closedPoint O))
        (algebraMap O (Localization.AtPrime (closedPoint O).asIdeal) o)) = o := by
  rw [(StructureSheaf.stalkIso O (closedPoint O)).commutes o]
  have h : algebraMap O ((structurePresheafInCommRingCat O).stalk (closedPoint O)) o =
      (Spec (.of O)).presheaf.germ ⊤ (closedPoint O) trivial ((Scheme.ΓSpecIso (.of O)).inv o) :=
    (StructureSheaf.algebraMap_germ_apply (R := O) ⊤ (closedPoint O) trivial o).symm
  rw [h]
  exact closedPointStalkEval_algebraMap O o

/-- `closedPointStalkEval` along a section through `y` matches `StructureSheaf.stalkIso` at any
point `x` equal to the closed point. -/
theorem closedPointStalkEval_sec (O : Type) [CommRing O] [IsLocalRing O] {X : Scheme.{0}}
    (sec : Spec (.of O) ⟶ X) {y : X} (x : PrimeSpectrum O) (hx : x = closedPoint O)
    (h₁ : sec x = y) (h₂ : sec (closedPoint O) = y) (r : X.presheaf.stalk y) :
    localRingPointEquiv O x hx (closedPointStalkEval O
        ((eqToHom (congrArg X.presheaf.stalk h₂.symm) ≫ sec.stalkMap (closedPoint O)).hom r)) =
      (StructureSheaf.stalkIso O x).symm
        ((eqToHom (congrArg X.presheaf.stalk h₁.symm) ≫ sec.stalkMap x).hom r) := by
  subst hx
  generalize
    ((eqToHom (congrArg X.presheaf.stalk h₂.symm) ≫ sec.stalkMap (closedPoint O)).hom r) = t
  obtain ⟨l, rfl⟩ := (StructureSheaf.stalkIso O (closedPoint O)).surjective t
  obtain ⟨o, rfl⟩ := (localRingPointEquiv O (closedPoint O) rfl).surjective l
  simp only [AlgEquiv.symm_apply_apply, localRingPointEquiv_apply,
    closedPointStalkEval_apply_stalkIso]

theorem stalkMap_comp_eqToHom_apply' {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) {x : X}
    {y : Y} {w : Z} (hf : f x = y) (hg : g y = w) (hfg : (f ≫ g) x = w)
    (r : Z.presheaf.stalk w) :
    (eqToHom (congrArg Y.presheaf.stalk hf.symm) ≫ f.stalkMap x).hom
        ((eqToHom (congrArg Z.presheaf.stalk hg.symm) ≫ g.stalkMap y).hom r) =
      (eqToHom (congrArg Z.presheaf.stalk hfg.symm) ≫ (f ≫ g).stalkMap x).hom r := by
  subst hf hg
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, Scheme.Hom.stalkMap_comp]
  rfl

end ClosedChartsAuxGeneral

section ClosedChartsAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- `O' ≃+* cuspPointRing O' Q.sBase y` at a closed char-`p` point `y`. -/
def closedPointRingEquiv (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_cl : Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O') :
    (levelCoverTrue U 𝔫).E.O' ≃+*
      cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y :=
  localRingPointEquiv _ (Q.toPow.toQuot.sBase y) hy_cl

theorem closedPointRingEquiv_algebraMap (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_cl : Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O')
    (o : (levelCoverTrue U 𝔫).E.O') :
    closedPointRingEquiv y hy_cl
        (algebraMap (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).E.O' o) =
      algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) o :=
  rfl

theorem closed_he_const (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_cl : Q.toPow.toQuot.sBase y = closedPoint (levelCoverTrue U 𝔫).E.O')
    (c : CuspPUnramFin p 𝔫)
    (hπ : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ (OC.chart c).c = y)
    (hy : y ∈ Set.range (OC.toMultiCuspTateModel.sec c).base)
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
      ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) :
    closedPointRingEquiv y hy_cl (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O'
        (D.e_cl c (adicFiberMap (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ) hπ a))) =
      secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
        (OC.toMultiCuspTateModel.hsec_over c) hy a := by
  let L := levelCoverTrue U 𝔫
  let π := projection L.σY' Q.toPow.toQuot.hσ
  let Ry := (quotient L.σY').presheaf.stalk y
  let S := cuspPointRing L.E.O' Q.toPow.toQuot.sBase y
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient_base L Q.toPow.toQuot
  have : IsNoetherianRing Ry := inferInstance
  have : IsAdicComplete (maximalIdeal S) S :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime L.E.O' Q.toPow.toQuot.sBase y)
  let f := secStalkEvalRingHom Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
    (OC.toMultiCuspTateModel.hsec_over c) hy
  have : IsLocalHom f :=
    instIsLocalHomSecStalkEvalRingHom Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
      (OC.toMultiCuspTateModel.hsec_over c) hy
  let φ₁ : AdicCompletion (maximalIdeal Ry) Ry →+* S :=
    (closedPointRingEquiv y hy_cl).toRingHom.comp ((FormalRingQ0Lat.constCoeffHom L.E.O').comp
      ((D.e_cl c).toRingHom.comp (adicFiberMap π hπ)))
  let φ₂ : AdicCompletion (maximalIdeal Ry) Ry →+* S :=
    secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
      (OC.toMultiCuspTateModel.hsec_over c) hy
  have h₂ : φ₂.comp (algebraMap Ry _) = f := RingHom.ext fun r ↦ completedRetractRingHom_of f r
  have hpt : ((OC.chart c).section_ ≫ π) (closedPoint L.E.O') = y := by
    change π ((OC.chart c).section_ (closedPoint L.E.O')) = y
    rw [(OC.chart c).section_closedPoint]; exact hπ
  have hlift (t : L.Y'.presheaf.stalk (OC.chart c).c) :
      D.e_cl c (AdicCompletion.of _ _ t) = (OC.chart c).ψ t := by
    change (D.e_cl c).toRingHom _ = _
    rw [D.he_cl_lift c, formalRingQ0LatAdicLiftHom_of]
  have h₁ : φ₁.comp (algebraMap Ry _) = f := RingHom.ext fun r ↦ by
    change closedPointRingEquiv y hy_cl (FormalRingQ0Lat.constCoeffHom L.E.O'
      (D.e_cl c (adicFiberMap π hπ (AdicCompletion.of _ _ r)))) = f r
    rw [adicFiberMap_of, hlift]
    change closedPointRingEquiv y hy_cl ((OC.chart c).evalStalkHom _) = f r
    rw [cuspChart_evalStalkHom_eq_sec, RingHom.comp_apply,
      stalkMap_comp_eqToHom_apply' (OC.chart c).section_ π (OC.chart c).section_closedPoint hπ hpt]
    exact closedPointStalkEval_sec L.E.O' ((OC.chart c).section_ ≫ π) _ hy_cl
      (sec_apply_s_eq Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.hsec_over c) hy) hpt r
  have : IsLocalHom (φ₁.comp (algebraMap Ry _)) := by rw [h₁]; infer_instance
  have : IsLocalHom (φ₂.comp (algebraMap Ry _)) := by rw [h₂]; infer_instance
  have heq : φ₁ = φ₂ := adicCompletion_localRingHom_ext φ₁ φ₂ fun r ↦
    (RingHom.congr_fun h₁ r).trans (RingHom.congr_fun h₂ r).symm
  exact RingHom.congr_fun heq a

theorem closed_he_O (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H) (c : CuspPUnramFin p 𝔫)
    (o : (levelCoverTrue U 𝔫).E.O') :
    (D.e_cl c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' (OC.chart c).c
      ((levelCoverTrue U 𝔫).sY'.appTop
        ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o)))).1.1 =
      FormalQSeries.constHom
        (algebraMap (levelCoverTrue U 𝔫).E.O' (levelCoverTrue U 𝔫).E.O' o) := by
  have h : D.e_cl c (globalToCompletedStalk (levelCoverTrue U 𝔫).Y' (OC.chart c).c
      ((levelCoverTrue U 𝔫).sY'.appTop
        ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o))) =
      (OC.chart c).ψ ((levelCoverTrue U 𝔫).Y'.presheaf.germ ⊤ (OC.chart c).c trivial
        ((levelCoverTrue U 𝔫).sY'.appTop
          ((Scheme.ΓSpecIso (.of (levelCoverTrue U 𝔫).E.O')).inv o))) := by
    change (D.e_cl c).toRingHom (AdicCompletion.of _ _ _) = _
    rw [D.he_cl_lift c, formalRingQ0LatAdicLiftHom_of]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, (OC.chart c).hϖ_compat o]
  rfl

end ClosedChartsAux

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
