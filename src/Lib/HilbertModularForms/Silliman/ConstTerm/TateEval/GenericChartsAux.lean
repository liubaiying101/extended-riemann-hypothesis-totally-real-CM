module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.EvalBuilder
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.FiberAutRing
import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.ClosedPointEval
import Mathlib.Tactic.Ext

/-!
# Generic-Point Formal Cusp Chart Helpers

Auxiliary lemmas at generic char-`0` boundary points `y : quotient (levelCoverTrue U 𝔫).σY'`
(`Q.toPow.toQuot.sBase y = genericPoint (Spec (.of O'))`):
1. `genericPointRingEquivQ` & `genericPointRingEquivQ_algebraMap`: canonical `O'`-ring equiv
   `FractionRing O' ≃+* cuspPointRing O' sBase y`.
2. `generic_he_const`: compatibility of `D.e_gen c ∘ adicFiberMap π hπ` with `secCompletedEval`
   on the quotient.
3. `generic_hconst_aut`: constant-coefficient invariance of `formalCuspRingEquivOfAut` along
   automorphisms intertwining generic cusp sections.
4. `generic_hser`: compatibility of the generic-point `pullCuspFormalSeries` constant term with
   `qExpTrue`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section GenericPointHelpers

private lemma cuspGenericPointRingEquiv_algebraMap (O' : Type) [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O')) (z : Y)
    (hz : s z = genericPoint (Spec (.of O'))) (o : O') :
    cuspGenericPointRingEquiv O' s z hz (algebraMap O' (cuspPointRing O' s z) o) =
      algebraMap O' (FractionRing O') o := by
  dsimp only [cuspGenericPointRingEquiv]; exact AlgEquiv.commutes _ o

private lemma stalkIso_algebraMap_eqToHom (O' : Type) [CommRing O']
    {x₁ x₂ : PrimeSpectrum O'} (hx : (x₁ : Spec (.of O')) = x₂) (o : O') :
    (eqToHom (congrArg (Spec (.of O')).presheaf.stalk hx)).hom
        ((StructureSheaf.stalkIso O' x₁) (algebraMap O' (Localization.AtPrime x₁.asIdeal) o)) =
      (StructureSheaf.stalkIso O' x₂) (algebraMap O' (Localization.AtPrime x₂.asIdeal) o) := by
  cases hx; rfl

private def genericPointStalkEval (O' : Type) [CommRing O'] [IsDomain O'] :
    (Spec (.of O')).presheaf.stalk (genericPoint (Spec (.of O'))) →+* FractionRing O' :=
  let η : PrimeSpectrum O' := genericPoint (Spec (.of O'))
  (cuspGenericPointRingEquiv O' (𝟙 (Spec (.of O'))) (genericPoint (Spec (.of O'))) rfl).toRingHom.comp
    (StructureSheaf.stalkIso O' η).symm.toRingEquiv.toRingHom

private lemma cuspGenericPointRingEquiv_comp_stalkIso_symm
    (O' : Type) [CommRing O'] [IsDomain O']
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O')) (z : Y)
    (hz : s z = genericPoint (Spec (.of O')))
    (t : (Spec (.of O')).presheaf.stalk (s z)) :
    cuspGenericPointRingEquiv O' s z hz
        ((StructureSheaf.stalkIso O' (cuspPointPrime O' s z)).symm t) =
      genericPointStalkEval O'
        ((eqToHom (congrArg (Spec (.of O')).presheaf.stalk hz)).hom t) := by
  let e := StructureSheaf.stalkIso O' (cuspPointPrime O' s z)
  obtain ⟨u, rfl⟩ := e.surjective t
  have h1 : (cuspGenericPointRingEquiv O' s z hz).toRingHom =
      (genericPointStalkEval O').comp
        ((eqToHom (congrArg (Spec (.of O')).presheaf.stalk hz)).hom.comp
          e.toRingEquiv.toRingHom) := by
    apply IsLocalization.ringHom_ext (cuspPointPrime O' s z).asIdeal.primeCompl
    ext o
    let η : PrimeSpectrum O' := genericPoint (Spec (.of O'))
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    change cuspGenericPointRingEquiv O' s z hz (algebraMap O' (cuspPointRing O' s z) o) =
      genericPointStalkEval O'
        ((eqToHom (congrArg (Spec (.of O')).presheaf.stalk hz)).hom
          ((StructureSheaf.stalkIso O' (cuspPointPrime O' s z))
            (algebraMap O' (Localization.AtPrime (cuspPointPrime O' s z).asIdeal) o)))
    rw [cuspGenericPointRingEquiv_algebraMap O' s z hz o,
      stalkIso_algebraMap_eqToHom O' (x₁ := cuspPointPrime O' s z) (x₂ := η) hz o]
    change algebraMap O' (FractionRing O') o =
      cuspGenericPointRingEquiv O' (𝟙 (Spec (.of O'))) (genericPoint (Spec (.of O'))) rfl
        ((StructureSheaf.stalkIso O' η).symm
          ((StructureSheaf.stalkIso O' η) (algebraMap O' (Localization.AtPrime η.asIdeal) o)))
    rw [(StructureSheaf.stalkIso O' η).symm_apply_apply]
    exact (cuspGenericPointRingEquiv_algebraMap O' (𝟙 (Spec (.of O')))
      (genericPoint (Spec (.of O'))) rfl o).symm
  have hu := RingHom.congr_fun h1 u
  change cuspGenericPointRingEquiv O' s z hz (e.symm (e u)) =
    genericPointStalkEval O' ((eqToHom (congrArg (Spec (.of O')).presheaf.stalk hz)).hom (e u))
  rw [e.symm_apply_apply]
  exact hu

private lemma stalkMap_eqToHom_change_pt {X Y : Scheme.{0}} (f : X ⟶ Y) {x₁ x₂ : X} {y : Y}
    (hx : x₁ = x₂) (hy₁ : f x₁ = y) (hy₂ : f x₂ = y) :
    eqToHom (congrArg Y.presheaf.stalk hy₁.symm) ≫ f.stalkMap x₁ ≫
        eqToHom (congrArg X.presheaf.stalk hx) =
      eqToHom (congrArg Y.presheaf.stalk hy₂.symm) ≫ f.stalkMap x₂ := by
  subst hx; subst hy₁; simp

private lemma stalkMap_comp_eqToHom' {X Y Z : Scheme.{0}} (s₁ : X ⟶ Y) (s₂ : X ⟶ Z) (f : Y ⟶ Z)
    (h : s₁ ≫ f = s₂) (x : X) {y : Y} {z : Z} (hy : s₁ x = y) (hz : s₂ x = z) (hf : f y = z) :
    eqToHom (congrArg Z.presheaf.stalk hz.symm) ≫ s₂.stalkMap x =
      eqToHom (congrArg Z.presheaf.stalk hf.symm) ≫ f.stalkMap y ≫
        eqToHom (congrArg Y.presheaf.stalk hy.symm) ≫ s₁.stalkMap x := by
  subst h; subst hy; subst hf
  change eqToHom (rfl : Z.presheaf.stalk ((s₁ ≫ f) x) = Z.presheaf.stalk ((s₁ ≫ f) x)) ≫
      (s₁ ≫ f).stalkMap x =
    eqToHom (rfl : Z.presheaf.stalk (f (s₁ x)) = Z.presheaf.stalk (f (s₁ x))) ≫
      f.stalkMap (s₁ x) ≫
      eqToHom (rfl : Y.presheaf.stalk (s₁ x) = Y.presheaf.stalk (s₁ x)) ≫ s₁.stalkMap x
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp,
    Category.id_comp]
  exact Scheme.Hom.stalkMap_comp s₁ f x

private lemma cuspGenericPointRingEquiv_secStalkEval
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O']
    {Y : Scheme.{0}} (s : Y ⟶ Spec (.of O'))
    (sec : Spec (.of O') ⟶ Y) (hsec : sec ≫ s = 𝟙 (Spec (.of O')))
    {y : Y} (hy_gen : s y = genericPoint (Spec (.of O')))
    (hy_mem : y ∈ Set.range sec.base)
    (hy_sec : sec (genericPoint (Spec (.of O'))) = y)
    (r : Y.presheaf.stalk y) :
    cuspGenericPointRingEquiv O' s y hy_gen (secStalkEvalRingHom s sec hsec hy_mem r) =
      genericPointStalkEval O'
        ((eqToHom (congrArg Y.presheaf.stalk hy_sec.symm) ≫
          sec.stalkMap (genericPoint (Spec (.of O')))).hom r) := by
  change cuspGenericPointRingEquiv O' s y hy_gen
      ((StructureSheaf.stalkIso O' (cuspPointPrime O' s y)).symm
        ((eqToHom (congrArg Y.presheaf.stalk (sec_apply_s_eq s hsec hy_mem).symm) ≫
          sec.stalkMap (s y)).hom r)) = _
  rw [cuspGenericPointRingEquiv_comp_stalkIso_symm O' s y hy_gen]
  have hst := stalkMap_eqToHom_change_pt sec hy_gen (sec_apply_s_eq s hsec hy_mem) hy_sec
  have happ := congrArg (fun φ : Y.presheaf.stalk y ⟶
      (Spec (.of O')).presheaf.stalk (genericPoint (Spec (.of O'))) ↦ φ.hom r) hst
  exact congrArg (genericPointStalkEval O') happ

private lemma isHausdorff_maximalIdeal_field (K : Type*) [Field K] :
    IsHausdorff (maximalIdeal K) K := by
  have hbot : maximalIdeal K = ⊥ := (eq_maximalIdeal Ideal.bot_isMaximal).symm
  rw [hbot]
  exact (isAdicComplete_bot K).toIsHausdorff

private lemma ringEquiv_isLocalHom' {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) :
    IsLocalHom e.toRingHom :=
  ⟨fun a h ↦ by simpa using h.map e.symm.toRingHom⟩

private lemma cuspGenericPointRingEquiv_secCompletedEval_comp
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [IsAdicComplete (maximalIdeal O') O']
    {Y Z : Scheme.{0}} (sY : Y ⟶ Spec (.of O')) (sZ : Z ⟶ Spec (.of O'))
    (f : Y ⟶ Z)
    (secY : Spec (.of O') ⟶ Y) (hsecY : secY ≫ sY = 𝟙 (Spec (.of O')))
    (secZ : Spec (.of O') ⟶ Z) (hsecZ : secZ ≫ sZ = 𝟙 (Spec (.of O')))
    (hsec : secY ≫ f = secZ)
    {y : Y} {z : Z} (hf : f y = z)
    (hy_gen : sY y = genericPoint (Spec (.of O')))
    (hz_gen : sZ z = genericPoint (Spec (.of O')))
    (hy_mem : y ∈ Set.range secY.base)
    (hz_mem : z ∈ Set.range secZ.base)
    [IsNoetherianRing (Z.presheaf.stalk z)]
    (ψ_hat : AdicCompletion (maximalIdeal (Z.presheaf.stalk z)) (Z.presheaf.stalk z) →+*
      AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y))
    (hψ_of : ∀ r : Z.presheaf.stalk z,
      ψ_hat (AdicCompletion.of (maximalIdeal (Z.presheaf.stalk z)) (Z.presheaf.stalk z) r) =
        AdicCompletion.of (maximalIdeal (Y.presheaf.stalk y)) (Y.presheaf.stalk y)
          ((eqToHom (congrArg Z.presheaf.stalk hf.symm) ≫ f.stalkMap y).hom r))
    (a : AdicCompletion (maximalIdeal (Z.presheaf.stalk z)) (Z.presheaf.stalk z)) :
    cuspGenericPointRingEquiv O' sY y hy_gen
        (secCompletedEval sY secY hsecY hy_mem (ψ_hat a)) =
      cuspGenericPointRingEquiv O' sZ z hz_gen
        (secCompletedEval sZ secZ hsecZ hz_mem a) := by
  have : IsHausdorff (maximalIdeal (FractionRing O')) (FractionRing O') :=
    isHausdorff_maximalIdeal_field (FractionRing O')
  have : IsAdicComplete (maximalIdeal (cuspPointRing O' sY y)) (cuspPointRing O' sY y) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O' sY y)
  have : IsAdicComplete (maximalIdeal (cuspPointRing O' sZ z)) (cuspPointRing O' sZ z) :=
    isAdicComplete_maximalIdeal_localizationAtPrime (cuspPointPrime O' sZ z)
  let φ₁ := (cuspGenericPointRingEquiv O' sY y hy_gen).toRingHom.comp
    ((secCompletedEval sY secY hsecY hy_mem).comp ψ_hat)
  let φ₂ := (cuspGenericPointRingEquiv O' sZ z hz_gen).toRingHom.comp
    (secCompletedEval sZ secZ hsecZ hz_mem)
  have hφ₁_alg : φ₁.comp (algebraMap (Z.presheaf.stalk z) _) =
      (cuspGenericPointRingEquiv O' sY y hy_gen).toRingHom.comp
        ((secStalkEvalRingHom sY secY hsecY hy_mem).comp
          (eqToHom (congrArg Z.presheaf.stalk hf.symm) ≫ f.stalkMap y).hom) := by
    ext r
    change cuspGenericPointRingEquiv O' sY y hy_gen
        (secCompletedEval sY secY hsecY hy_mem (ψ_hat (AdicCompletion.of _ _ r))) = _
    rw [hψ_of r]
    exact congrArg (cuspGenericPointRingEquiv O' sY y hy_gen)
      (completedRetractRingHom_of (secStalkEvalRingHom sY secY hsecY hy_mem) _)
  have hφ₂_alg : φ₂.comp (algebraMap (Z.presheaf.stalk z) _) =
      (cuspGenericPointRingEquiv O' sZ z hz_gen).toRingHom.comp
        (secStalkEvalRingHom sZ secZ hsecZ hz_mem) := by
    ext r
    change cuspGenericPointRingEquiv O' sZ z hz_gen
        (secCompletedEval sZ secZ hsecZ hz_mem (AdicCompletion.of _ _ r)) = _
    exact congrArg (cuspGenericPointRingEquiv O' sZ z hz_gen)
      (completedRetractRingHom_of (secStalkEvalRingHom sZ secZ hsecZ hz_mem) r)
  have : IsLocalHom (cuspGenericPointRingEquiv O' sY y hy_gen).toRingHom :=
    ringEquiv_isLocalHom' _
  have : IsLocalHom (cuspGenericPointRingEquiv O' sZ z hz_gen).toRingHom :=
    ringEquiv_isLocalHom' _
  have : IsLocalHom (φ₁.comp (algebraMap (Z.presheaf.stalk z) _)) := by
    rw [hφ₁_alg]
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance
      (@RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance (isLocalHom_eqToHom_stalkMap f hf))
  have : IsLocalHom (φ₂.comp (algebraMap (Z.presheaf.stalk z) _)) := by
    rw [hφ₂_alg]
    exact @RingHom.isLocalHom_comp _ _ _ _ _ _ _ _ inferInstance inferInstance
  have hy_sec : secY (genericPoint (Spec (.of O'))) = y := by
    rw [← hy_gen]; exact sec_apply_s_eq sY hsecY hy_mem
  have hz_sec : secZ (genericPoint (Spec (.of O'))) = z := by
    rw [← hz_gen]; exact sec_apply_s_eq sZ hsecZ hz_mem
  have heq : φ₁ = φ₂ := by
    refine adicCompletion_localRingHom_ext φ₁ φ₂ fun r ↦ ?_
    change φ₁ (algebraMap (Z.presheaf.stalk z) _ r) = φ₂ (algebraMap (Z.presheaf.stalk z) _ r)
    rw [← RingHom.comp_apply, RingHom.congr_fun hφ₁_alg r,
      ← RingHom.comp_apply, RingHom.congr_fun hφ₂_alg r]
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [cuspGenericPointRingEquiv_secStalkEval sY secY hsecY hy_gen hy_mem hy_sec,
      cuspGenericPointRingEquiv_secStalkEval sZ secZ hsecZ hz_gen hz_mem hz_sec]
    have hst := stalkMap_comp_eqToHom' secY secZ f hsec
      (genericPoint (Spec (.of O'))) hy_sec hz_sec hf
    have happ := congrArg (fun φ : Z.presheaf.stalk z ⟶
        (Spec (.of O')).presheaf.stalk (genericPoint (Spec (.of O'))) ↦ φ.hom r) hst
    exact congrArg (genericPointStalkEval O') happ.symm
  exact RingHom.congr_fun heq a

end GenericPointHelpers

section GenericChartsAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
  {M_key : ℕ} {Q : S7QuotientProjPowModelOver (levelCoverTrue U 𝔫) M_key}
  {OC : TrueOrbitCuspChartInput U 𝔫 Q}
  {H : S7HodgeSheafOData (levelCoverTrue U 𝔫) Q.toPow.toQuot}

/-- Canonical ring equivalence `FractionRing O' ≃+* cuspPointRing O' sBase y` at a generic
boundary point `y` of `quotient (levelCoverTrue U 𝔫).σY'`. -/
def genericPointRingEquivQ (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_gen : Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) :
    FractionRing (levelCoverTrue U 𝔫).E.O' ≃+*
      cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y :=
  (cuspGenericPointRingEquiv (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y hy_gen).symm

/-- `genericPointRingEquivQ` intertwines the canonical `O'`-algebra maps. -/
theorem genericPointRingEquivQ_algebraMap (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_gen : Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    (o : (levelCoverTrue U 𝔫).E.O') :
    genericPointRingEquivQ y hy_gen
        (algebraMap (levelCoverTrue U 𝔫).E.O' (FractionRing (levelCoverTrue U 𝔫).E.O') o) =
      algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y) o := by
  dsimp only [genericPointRingEquivQ]
  rw [← cuspGenericPointRingEquiv_algebraMap (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y
      hy_gen o,
    RingEquiv.symm_apply_apply]

/-- Constant-coefficient compatibility of `D.e_gen c` composed with `adicFiberMap` against
`secCompletedEval` on the quotient at a generic boundary point. -/
theorem generic_he_const (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_gen : Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    (c : CuspPUnramFin p 𝔫)
    (hπ : projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ
        ((OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))) = y)
    (hy : y ∈ Set.range (OC.toMultiCuspTateModel.sec c).base)
    (a : AdicCompletion (maximalIdeal ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y))
        ((quotient (levelCoverTrue U 𝔫).σY').presheaf.stalk y)) :
    genericPointRingEquivQ y hy_gen
        (FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (D.e_gen c (adicFiberMap (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ) hπ a))) =
      secCompletedEval Q.toPow.toQuot.sBase (OC.toMultiCuspTateModel.sec c)
        (OC.toMultiCuspTateModel.hsec_over c) hy a := by
  let L := levelCoverTrue U 𝔫
  let π := projection L.σY' Q.toPow.toQuot.hσ
  let zg := (OC.chart c).section_ (genericPoint (Spec (.of L.E.O')))
  have : IsLocallyNoetherian (quotient L.σY') :=
    isLocallyNoetherian_quotient_base L Q.toPow.toQuot
  have hz_gen : L.sY' zg = genericPoint (Spec (.of L.E.O')) := by
    change ((OC.chart c).section_ ≫ L.sY') _ = _
    rw [(OC.chart c).section_over]; rfl
  refine (cuspGenericPointRingEquiv L.E.O' Q.toPow.toQuot.sBase y hy_gen).injective ?_
  dsimp only [genericPointRingEquivQ]
  rw [RingEquiv.apply_symm_apply]
  change FormalQSeries.constCoeffHom (D.e_gen c (adicFiberMap π hπ a)).1.1 = _
  rw [D.he_gen_const c (adicFiberMap π hπ a)]
  exact cuspGenericPointRingEquiv_secCompletedEval_comp L.sY' Q.toPow.toQuot.sBase π
    (OC.chart c).section_ (OC.chart c).section_over
    (OC.toMultiCuspTateModel.sec c) (OC.toMultiCuspTateModel.hsec_over c) rfl
    hπ hz_gen hy_gen (Set.mem_range_self _) hy
    (adicFiberMap π hπ) (adicFiberMap_of π hπ) a

/-- Constant-coefficient invariance of `formalCuspRingEquivOfAut` at generic cusp points. -/
theorem generic_hconst_aut (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    {c₁ c₂ : CuspPUnramFin p 𝔫} (g : (levelCoverTrue U 𝔫).G)
    (hsec : (OC.chart c₁).section_ ≫ ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom =
      (OC.chart c₂).section_)
    (x : CuspFormalRing OC c₂ (FractionRing (levelCoverTrue U 𝔫).E.O')) :
    FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
        (formalCuspRingEquivOfAut ((levelCoverTrue U 𝔫).σY' g⁻¹).asIso.hom
          (cuspGenericPt_act_eq OC hsec) (D.e_gen c₁) (D.e_gen c₂) x) =
      FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O') x := by
  let L := levelCoverTrue U 𝔫
  let f := (L.σY' g⁻¹).asIso.hom
  let zg₁ := (OC.chart c₁).section_ (genericPoint (Spec (.of L.E.O')))
  let zg₂ := (OC.chart c₂).section_ (genericPoint (Spec (.of L.E.O')))
  have : IsLocallyNoetherian (quotient L.σY') :=
    isLocallyNoetherian_quotient_base L Q.toPow.toQuot
  have : IsFinite (projection L.σY' Q.toPow.toQuot.hσ) := Q.toPow.toQuot.instFiniteProj
  have : IsLocallyNoetherian L.Y' :=
    LocallyOfFiniteType.isLocallyNoetherian (projection L.σY' Q.toPow.toQuot.hσ)
  have hz₁ : L.sY' zg₁ = genericPoint (Spec (.of L.E.O')) := by
    change ((OC.chart c₁).section_ ≫ L.sY') _ = _
    rw [(OC.chart c₁).section_over]; rfl
  have hz₂ : L.sY' zg₂ = genericPoint (Spec (.of L.E.O')) := by
    change ((OC.chart c₂).section_ ≫ L.sY') _ = _
    rw [(OC.chart c₂).section_over]; rfl
  let a := (D.e_gen c₂).symm x
  have hx : x = D.e_gen c₂ a := ((D.e_gen c₂).apply_symm_apply x).symm
  rw [formalCuspRingEquivOfAut_eq, hx]
  change FormalQSeries.constCoeffHom (D.e_gen c₁ (stalkAutAdic f (cuspGenericPt_act_eq OC hsec)
      ((D.e_gen c₂).symm (D.e_gen c₂ a)))).1.1 =
    FormalQSeries.constCoeffHom (D.e_gen c₂ a).1.1
  rw [(D.e_gen c₂).symm_apply_apply a,
    D.he_gen_const c₁ (stalkAutAdic f (cuspGenericPt_act_eq OC hsec) a),
    D.he_gen_const c₂ a]
  exact cuspGenericPointRingEquiv_secCompletedEval_comp L.sY' L.sY' f
    (OC.chart c₁).section_ (OC.chart c₁).section_over
    (OC.chart c₂).section_ (OC.chart c₂).section_over hsec
    (cuspGenericPt_act_eq OC hsec) hz₁ hz₂ (Set.mem_range_self _) (Set.mem_range_self _)
    (stalkAutAdic f (cuspGenericPt_act_eq OC hsec)).toRingHom
    (stalkAutAdic_of f (cuspGenericPt_act_eq OC hsec)) a

/-- Generic-point constant term of `pullCuspFormalSeries` matches `qExpTrue` under
`genericPointRingEquivQ`. -/
theorem generic_hser (D : TrueCoverFormalHodgeTrivInput U 𝔫 Q OC H)
    (y : quotient (levelCoverTrue U 𝔫).σY')
    (hy_gen : Q.toPow.toQuot.sBase y = genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O')))
    (r : Fin H.m) (c : CuspPUnramFin p 𝔫)
    (hzW : (OC.chart c).section_ (genericPoint (Spec (.of (levelCoverTrue U 𝔫).E.O'))) ∈
      projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ cuspOrbitV U 𝔫 Q OC ⟦c⟧)
    (s : Γ(H.ℰ_O r, cuspOrbitV U 𝔫 Q OC ⟦c⟧)) :
    genericPointRingEquivQ y hy_gen
        (FormalRingQ0Lat.constCoeffHom (FractionRing (levelCoverTrue U 𝔫).E.O')
          (pullCuspFormalSeries H D.hg (D.hU_fin c) (D.hL_ne c)
            (FractionRing (levelCoverTrue U 𝔫).E.O')
            isIntegrallyClosed_formalRingQ0Lat_of_field hzW
            (D.e_gen c) (D.ι_gen c) (D.hι_gen c) (D.triv_gen c) (2 * r.1 + 1)
            (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s))) =
      algebraMap (levelCoverTrue U 𝔫).E.O'
        (cuspPointRing (levelCoverTrue U 𝔫).E.O' Q.toPow.toQuot.sBase y)
        (FormalRingQ0Lat.constCoeffHom (levelCoverTrue U 𝔫).E.O' (qExpTrue D r c s)) := by
  have hsecW : Set.range (OC.chart c).section_.base ⊆
      ((projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ cuspOrbitV U 𝔫 Q OC ⟦c⟧ :
        (levelCoverTrue U 𝔫).Y'.Opens) : Set (levelCoverTrue U 𝔫).Y') :=
    fun _ ⟨u, hu⟩ ↦ hu ▸ range_chart_sec_subset_cuspOrbitV OC c ⟨u, rfl⟩
  have hcl := D.hconst_cl_gen r c
    (projection (levelCoverTrue U 𝔫).σY' Q.toPow.toQuot.hσ ⁻¹ᵁ cuspOrbitV U 𝔫 Q OC ⟦c⟧)
    hsecW (pullHodgeSection H r (cuspOrbitV U 𝔫 Q OC ⟦c⟧) s)
  dsimp only at hcl
  exact (congrArg (genericPointRingEquivQ y hy_gen) hcl).trans
    (genericPointRingEquivQ_algebraMap y hy_gen _)

end GenericChartsAux

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
