module

public import Lib.HilbertModularForms.Geometry.Engine.EquivRelQuotientGlue
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.GrpObj
import Mathlib.Combinatorics.Quiver.ReflQuiver
import TauCeti.AlgebraicGeometry.GroupScheme.Torsor

/-!
# Universal Property, Rank, and Group-Scheme Torsor Quotients (SGA 3 V Thm 4.1)

Proves for the glued quotient `relQuotientπ hcov : X ⟶ relQuotient p₁ p₂`:
1. `isKernelPair_relQuotientπ`: `R ≅ X ×_{X/R} X`;
2. `isColimitRelQuotientCofork` & `isColimitFppfYonedaRelQuotientCofork`: universal coequalizer in
   `Scheme` and in fppf sheaves (`existsUnique_relQuotient_desc`);
3. `finrank_relQuotientπ_eq`: the rank of `π` at `π x` equals the rank of `p₁` at `x`;
4. Specialization to a free action of `G : FiniteFlatCommGroupScheme S` on `X : Over S`, proving
   `X ⟶ X / G` is an fppf `G`-torsor (`isTorsor_groupActionQuotient`).
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.GroupScheme

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

section GeneralEquivRel

variable {R X : Scheme.{u}} {p₁ p₂ : R ⟶ X} [IsEquivalenceRelation p₁ p₂] [IsFinite p₁]
  [Flat p₁] [LocallyOfFinitePresentation p₁]

private theorem isPullback_affine_kernelPair (U : RelStableAffineOpens p₁ p₂) :
    IsPullback (relRestrict₁ U.property.2 ≫ U.property.1.isoSpec.hom)
      (relRestrict₂ U.property.2 ≫ U.property.1.isoSpec.hom) (relAffineπ U) (relAffineπ U) := by
  have : IsAffine U.val.toScheme := U.property.1; have := isEquivalenceRelation_relRestrict U.property.2
  have := isFinite_relRestrict₁ U.property.2; have := flat_relRestrict₁ U.property.2
  have := locallyOfFinitePresentation_relRestrict₁ U.property.2
  obtain ⟨e, he⟩ := exists_relAffineπ_iso_affineCoequalizer U
  have hkp := (relRestrict₁ U.property.2).isKernelPair_affineCoequalizerπ (relRestrict₂ U.property.2)
  refine hkp.of_iso (Iso.refl _) U.property.1.isoSpec U.property.1.isoSpec e.symm
    (by simp) (by simp) ?_ ?_ <;>
    simp [← he]

theorem isKernelPair_relQuotientπ (hcov : HasRelStableAffineCover p₁ p₂) :
    IsKernelPair (relQuotientπ hcov) p₁ p₂ := by
  refine Scheme.isPullback_of_openCover p₁ p₂ (relQuotientπ hcov) (relQuotientπ hcov)
    (relStableAffineCover hcov) fun (U : RelStableAffineOpens p₁ p₂) ↦ ?_
  have hrest : IsPullback (p₁ ⁻¹ᵁ U.val).ι (relRestrict₁ U.property.2 ≫ U.property.1.isoSpec.hom)
      p₁ U.property.1.fromSpec :=
    (isPullback_morphismRestrict p₁ U.val).flip.of_iso (Iso.refl _) (Iso.refl _)
      U.property.1.isoSpec (Iso.refl _) (by simp) (by simp [relRestrict₁]) (by simp)
      (by simp [IsAffineOpen.isoSpec_hom_fromSpec])
  have hsq : IsPullback (relRestrict₁ U.property.2 ≫ U.property.1.isoSpec.hom)
      ((p₁ ⁻¹ᵁ U.val).ι ≫ p₂) (U.property.1.fromSpec ≫ relQuotientπ hcov)
      (relQuotientπ hcov) := by
    have hpaste := (isPullback_affine_kernelPair U).paste_vert
      (isPullback_relQuotientπ_chartι hcov U).flip
    refine hpaste.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) ?_ ?_ (by simp)
    · simp [IsAffineOpen.isoSpec_hom_fromSpec, relRestrict₂_ι]
    · simp [(isPullback_relQuotientπ_chartι hcov U).w]
  refine hsq.of_iso hrest.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    (by simp [relStableAffineCover]) (by simp)
  · exact hrest.isoPullback_hom_snd.symm
  · rw [Iso.refl_hom, Category.comp_id, ← Category.assoc]
    exact congrArg (· ≫ p₂) hrest.isoPullback_hom_fst.symm

/-- `relQuotientπ hcov` is the coequalizer of `p₁, p₂` in `Scheme`. -/
def isColimitRelQuotientCofork (hcov : HasRelStableAffineCover p₁ p₂) :
    IsColimit (Cofork.ofπ (relQuotientπ hcov) (relQuotientπ_condition hcov)) :=
  letI : Flat (relQuotientπ hcov) := flat_relQuotientπ hcov
  letI : Surjective (relQuotientπ hcov) := surjective_relQuotientπ hcov
  letI : LocallyOfFinitePresentation (relQuotientπ hcov) :=
    locallyOfFinitePresentation_relQuotientπ hcov
  (EffectiveEpi.getStruct (relQuotientπ hcov)).isColimitCoforkOfIsPullback
    (isKernelPair_relQuotientπ hcov)

/-- `relQuotientπ hcov` represents the fppf quotient sheaf of `X` by `R`. -/
def isColimitFppfYonedaRelQuotientCofork (hcov : HasRelStableAffineCover p₁ p₂) :
    IsColimit (Cofork.ofπ (Scheme.fppfTopology.yoneda.map (relQuotientπ hcov))
      (by rw [← Functor.map_comp, relQuotientπ_condition hcov, Functor.map_comp]) :
      Cofork (Scheme.fppfTopology.yoneda.map p₁) (Scheme.fppfTopology.yoneda.map p₂)) :=
  letI : Flat (relQuotientπ hcov) := flat_relQuotientπ hcov
  letI : Surjective (relQuotientπ hcov) := surjective_relQuotientπ hcov
  letI : LocallyOfFinitePresentation (relQuotientπ hcov) :=
    locallyOfFinitePresentation_relQuotientπ hcov
  IsKernelPair.isColimitYonedaCofork Scheme.fppfTopology (isKernelPair_relQuotientπ hcov)
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _))

theorem existsUnique_relQuotient_desc (hcov : HasRelStableAffineCover p₁ p₂) {Z : Scheme.{u}}
    (f : X ⟶ Z) (hf : p₁ ≫ f = p₂ ≫ f) :
    ∃! g : relQuotient p₁ p₂ ⟶ Z, relQuotientπ hcov ≫ g = f := by
  let s := Cofork.ofπ f hf
  refine ⟨(isColimitRelQuotientCofork hcov).desc s,
    (isColimitRelQuotientCofork hcov).fac s WalkingParallelPair.one, fun g hg ↦ ?_⟩
  refine (isColimitRelQuotientCofork hcov).uniq s g ?_
  rintro (_ | _)
  · simpa [s, ← Category.assoc, relQuotientπ_condition] using congrArg (p₁ ≫ ·) hg
  · simpa [s] using hg

theorem finrank_relQuotientπ_eq (hcov : HasRelStableAffineCover p₁ p₂) (x : X) :
    (relQuotientπ hcov).finrank (relQuotientπ hcov x) = p₁.finrank x := by
  have := flat_relQuotientπ hcov
  have := isFinite_relQuotientπ hcov
  have hrel := ‹IsEquivalenceRelation p₁ p₂›
  rw [← Scheme.Hom.finrank_of_isPullback p₁ p₂ (relQuotientπ hcov) (relQuotientπ hcov)
    (isKernelPair_relQuotientπ hcov) x, ← hrel.symmetry₁, Scheme.Hom.finrank_comp_left_of_isIso]

end GeneralEquivRel

section FreeGroupSchemeAction

open scoped MonObj

variable {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) (X : Over S) [ModObj G.toOver X]

private theorem isPullback_tensor_left (A B : Over S) :
    IsPullback (fst A B).left (snd A B).left A.hom B.hom :=
  IsPullback.of_isLimit' ⟨pullback.condition⟩ <| PullbackCone.IsLimit.mk _
    (fun c ↦ (lift (Over.homMk c.fst (by simpa using c.condition) : Over.mk (c.snd ≫ B.hom) ⟶ A)
      (Over.homMk c.snd rfl : Over.mk (c.snd ≫ B.hom) ⟶ B)).left)
    (fun c ↦ by simp) (fun c ↦ by simp) fun c m hm₁ hm₂ ↦ by
      have hm : m ≫ (A ⊗ B).hom = c.snd ≫ B.hom := by
        rw [← Over.w (snd A B), ← Category.assoc, hm₂]
      have h : (Over.homMk m hm : Over.mk (c.snd ≫ B.hom) ⟶ A ⊗ B) =
          lift (Over.homMk c.fst (by simpa using c.condition)) (Over.homMk c.snd rfl) := by
        ext1 <;> apply Over.OverMorphism.ext
        · simpa [Over.fst_left] using hm₁
        · simpa [Over.snd_left] using hm₂
      exact congrArg CommaMorphism.left h

theorem isEquivalenceRelation_groupAction [Mono (ModObj.leftSMul G.toOver X)] :
    IsEquivalenceRelation (snd G.toOver X).left (ModObj.smul (M := G.toOver) (X := X)).left := by
  refine TauCeti.CategoryTheory.isEquivalenceRelation_iff.2 ⟨⟨fun T f g h₁ h₂ ↦ ?_⟩, fun T ↦ ?_⟩
  · have hfg : f ≫ (G.toOver ⊗ X).hom = g ≫ (G.toOver ⊗ X).hom := by
      rw [← Over.w (snd G.toOver X), ← Category.assoc, h₁, Category.assoc]
    have heq : (Over.homMk f rfl : Over.mk (f ≫ (G.toOver ⊗ X).hom) ⟶ G.toOver ⊗ X) ≫
        ModObj.leftSMul G.toOver X = Over.homMk g hfg.symm ≫ ModObj.leftSMul G.toOver X := by
      ext1 <;> apply Over.OverMorphism.ext
      · simpa [Over.comp_left] using h₂
      · simpa [Over.comp_left] using h₁
    exact congrArg CommaMorphism.left ((cancel_mono (ModObj.leftSMul G.toOver X)).1 heq)
  · refine ⟨fun a ↦ ?_, fun {a b} h ↦ ?_, fun {a b c} h₁₂ h₂₃ ↦ ?_⟩
    · rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      let a' : Over.mk (a ≫ X.hom) ⟶ X := Over.homMk a rfl
      refine ⟨(lift (1 : Over.mk (a ≫ X.hom) ⟶ G.toOver) a').left,
        by rw [← Over.comp_left, lift_snd]; rfl, ?_⟩
      change (lift (1 : Over.mk (a ≫ X.hom) ⟶ G.toOver) a' ≫
        ModObj.smul (M := G.toOver) (X := X)).left = a
      rw [← Hom.smul_def, one_smul]; rfl
    · obtain ⟨r, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h
      rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      let r' : Over.mk (r ≫ (G.toOver ⊗ X).hom) ⟶ G.toOver ⊗ X := Over.homMk r rfl
      let g := r' ≫ fst G.toOver X; let x := r' ≫ snd G.toOver X
      have hgx : (g • x).left = b := by
        dsimp only [g, x]; rw [Hom.smul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]; exact h₂
      refine ⟨(lift g⁻¹ (g • x)).left, by rw [← Over.comp_left, lift_snd]; exact hgx, ?_⟩
      change (lift g⁻¹ (g • x) ≫ ModObj.smul (M := G.toOver) (X := X)).left = a
      rw [← Hom.smul_def, inv_smul_smul]; simpa [x, r'] using h₁
    · obtain ⟨r₁, h₁, h₂⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h₁₂
      obtain ⟨r₂, h₁', h₂'⟩ := TauCeti.CategoryTheory.Rel.ofPairHom_iff.1 h₂₃
      rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
      have hw : (ModObj.smul (M := G.toOver) (X := X)).left ≫ X.hom = (G.toOver ⊗ X).hom := Over.w _
      let r₁' : Over.mk (b ≫ X.hom) ⟶ G.toOver ⊗ X :=
        Over.homMk r₁ (by rw [← hw, ← Category.assoc, h₂]; rfl)
      let r₂' : Over.mk (b ≫ X.hom) ⟶ G.toOver ⊗ X :=
        Over.homMk r₂ (by rw [← Over.w (snd G.toOver X), ← Category.assoc, h₁']; rfl)
      let g₁ := r₁' ≫ fst G.toOver X; let g₂ := r₂' ≫ fst G.toOver X
      let a' := r₁' ≫ snd G.toOver X; let b' := r₂' ≫ snd G.toOver X
      have hb' : g₁ • a' = b' := Over.OverMorphism.ext <| by
        dsimp only [g₁, a']; rw [Hom.smul_def, ← comp_lift_assoc, lift_fst_snd, Category.id_comp]
        exact h₂.trans h₁'.symm
      refine ⟨(lift (g₂ * g₁) a').left, by rw [← Over.comp_left, lift_snd]; exact h₁, ?_⟩
      change (lift (g₂ * g₁) a' ≫ ModObj.smul (M := G.toOver) (X := X)).left = c
      dsimp only [g₂, b']
      rw [← Hom.smul_def, mul_smul, hb', Hom.smul_def, ← comp_lift_assoc, lift_fst_snd,
        Category.id_comp]
      exact h₂'

theorem isFinite_groupAction_snd : IsFinite (snd G.toOver X).left :=
  let _ := ‹ModObj G.toOver X›
  MorphismProperty.of_isPullback (isPullback_tensor_left G.toOver X) G.finite

theorem flat_groupAction_snd : Flat (snd G.toOver X).left :=
  let _ := ‹ModObj G.toOver X›
  MorphismProperty.of_isPullback (isPullback_tensor_left G.toOver X) G.flat

theorem locallyOfFinitePresentation_groupAction_snd :
    LocallyOfFinitePresentation (snd G.toOver X).left :=
  let _ := ‹ModObj G.toOver X›
  MorphismProperty.of_isPullback (isPullback_tensor_left G.toOver X) G.locallyOfFinitePresentation

omit [ModObj G.toOver X] in
private noncomputable def quotientTensorIso (Q : Over S) (π : X ⟶ Q) :
    (((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X ⊗ Over.mk π.left).left ≅
      (G.toOver ⊗ X).left :=
  pullbackLeftPullbackSndIso G.toOver.hom Q.hom π.left ≪≫ pullback.congrHom rfl (Over.w π)

omit [ModObj G.toOver X] in
private theorem quotientTensorIso_hom_fst (Q : Over S) (π : X ⟶ Q) :
    (quotientTensorIso G X Q π).hom ≫ pullback.fst G.toOver.hom X.hom =
      pullback.fst _ (Over.mk π.left).hom ≫ pullback.fst G.toOver.hom Q.hom := by
  change (pullbackLeftPullbackSndIso G.toOver.hom Q.hom π.left ≪≫
    pullback.congrHom rfl (Over.w π)).hom ≫ pullback.fst G.toOver.hom X.hom = _
  rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom]; simp; rfl

omit [ModObj G.toOver X] in
private theorem quotientTensorIso_hom_snd (Q : Over S) (π : X ⟶ Q) :
    (quotientTensorIso G X Q π).hom ≫ pullback.snd G.toOver.hom X.hom =
      pullback.snd _ (Over.mk π.left).hom := by
  change (pullbackLeftPullbackSndIso G.toOver.hom Q.hom π.left ≪≫
    pullback.congrHom rfl (Over.w π)).hom ≫ pullback.snd G.toOver.hom X.hom = _
  rw [Iso.trans_hom, Category.assoc, pullback.congrHom_hom]; simp; rfl

@[instance_reducible]
private noncomputable def quotientModObj
    (Q : Over S) (π : X ⟶ Q)
    (hcond : (ModObj.smul (M := G.toOver) (X := X)).left ≫ π.left = (snd G.toOver X).left ≫ π.left) :
    ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X (Over.mk π.left) :=
  let p₂ := (ModObj.smul (M := G.toOver) (X := X)).left
  let G' := ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X
  let fstG' : G'.left ⟶ G.toOver.left := pullback.fst G.toOver.hom Q.hom
  have hfstG' : fstG' ≫ G.toOver.hom = G'.hom ≫ Q.hom := pullback.condition
  let XQ := Over.mk π.left
  let e := quotientTensorIso G X Q π
  have he_fst : e.hom ≫ pullback.fst G.toOver.hom X.hom = pullback.fst G'.hom XQ.hom ≫ fstG' :=
    quotientTensorIso_hom_fst G X Q π
  have he_snd : e.hom ≫ pullback.snd G.toOver.hom X.hom = pullback.snd G'.hom XQ.hom :=
    quotientTensorIso_hom_snd G X Q π
  let smulQ : G' ⊗ XQ ⟶ XQ := Over.homMk (e.hom ≫ p₂) <| by
    change e.hom ≫ p₂ ≫ π.left = (G' ⊗ XQ).hom
    rw [hcond]
    change (e.hom ≫ pullback.snd G.toOver.hom X.hom) ≫ XQ.hom = pullback.fst G'.hom XQ.hom ≫ G'.hom
    rw [he_snd]
    exact pullback.condition.symm
  { smul := smulQ
    one_smul := Over.OverMorphism.ext <| by
      change (η[G'] ▷ XQ ≫ smulQ).left = (λ_ XQ).hom.left
      have hη : η[G'].left ≫ fstG' = Q.hom ≫ η[G.toOver].left := by
        change (Functor.LaxMonoidal.ε (Over.pullback Q.hom) ≫
          (Over.pullback Q.hom).map η[G.toOver]).left ≫ fstG' = Q.hom ≫ η[G.toOver].left
        rw [Over.comp_left, Category.assoc]
        have hm : ((Over.pullback Q.hom).map η[G.toOver]).left ≫ fstG' =
            pullback.fst (𝟙 S) Q.hom ≫ η[G.toOver].left := by
          dsimp only [Over.pullback, fstG']; exact pullback.lift_fst _ _ _
        rw [hm, Over.ε_pullback_left]
        have hε : inv (pullback.snd (𝟙 S) Q.hom) ≫ pullback.fst (𝟙 S) Q.hom = Q.hom := by
          rw [IsIso.inv_comp_eq, ← pullback.condition, Category.comp_id]
        rw [reassoc_of% hε]
      have hl : (η[G'] ▷ XQ).left ≫ e.hom =
          (λ_ XQ).hom.left ≫ (λ_ X).inv.left ≫ (η[G.toOver] ▷ X).left := by
        apply pullback.hom_ext
        · simp only [Category.assoc, he_fst, Over.whiskerRight_left_fst_assoc, hη,
            Over.leftUnitor_hom_left, Over.tensorUnit_hom, Over.leftUnitor_inv_left_fst_assoc,
            Over.whiskerRight_left_fst]
          have hc : pullback.fst (𝟙 Q.left) XQ.hom ≫ Q.hom = pullback.snd (𝟙 Q.left) XQ.hom ≫ X.hom := by
            rw [← Over.w π, ← Category.assoc]
            change (pullback.fst (𝟙 Q.left) π.left ≫ 𝟙 Q.left) ≫ Q.hom = _
            rw [pullback.condition]
            rfl
          rw [reassoc_of% hc]
        · simp only [Category.assoc, he_snd, Over.whiskerRight_left_snd, Over.leftUnitor_hom_left,
            Over.tensorUnit_hom, Over.leftUnitor_inv_left_snd]
          exact (Category.comp_id _).symm
      have hone : (η[G.toOver] ▷ X).left ≫ p₂ = (λ_ X).hom.left := by
        rw [← Over.comp_left]
        exact congrArg CommaMorphism.left (ModObj.one_smul (M := G.toOver) X)
      simp only [Over.comp_left, smulQ, Over.homMk_left]
      dsimp only [XQ]
      rw [← Category.assoc, hl, Category.assoc, Category.assoc, hone,
        ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
      exact Category.comp_id _
    mul_smul := Over.OverMorphism.ext <| by
      change (μ[G'] ▷ XQ ≫ smulQ).left = ((α_ G' G' XQ).hom ≫ G' ◁ smulQ ≫ smulQ).left
      let φ1 : ((G' ⊗ G') ⊗ XQ).left ⟶ (G.toOver ⊗ G.toOver).left :=
        pullback.lift
          (pullback.fst (G' ⊗ G').hom XQ.hom ≫ pullback.fst G'.hom G'.hom ≫ fstG')
          (pullback.fst (G' ⊗ G').hom XQ.hom ≫ pullback.snd G'.hom G'.hom ≫ fstG')
          (by
            simp only [Category.assoc, hfstG']
            rw [← Category.assoc (pullback.fst G'.hom G'.hom), pullback.condition, Category.assoc])
      have hφ1 : φ1 ≫ (G.toOver ⊗ G.toOver).hom = pullback.snd (G' ⊗ G').hom XQ.hom ≫ X.hom := by
        rw [Over.tensorObj_hom, ← Category.assoc, pullback.lift_fst, Category.assoc,
          Category.assoc, hfstG']
        change (pullback.fst (G' ⊗ G').hom XQ.hom ≫ (G' ⊗ G').hom) ≫ Q.hom = _
        rw [pullback.condition, Category.assoc]
        exact congrArg (pullback.snd (G' ⊗ G').hom XQ.hom ≫ ·) (Over.w π)
      let φ : ((G' ⊗ G') ⊗ XQ).left ⟶ ((G.toOver ⊗ G.toOver) ⊗ X).left :=
        pullback.lift φ1 (pullback.snd (G' ⊗ G').hom XQ.hom) hφ1
      have hμ : μ[G'].left ≫ fstG' =
          pullback.lift (pullback.fst G'.hom G'.hom ≫ fstG') (pullback.snd G'.hom G'.hom ≫ fstG')
            (by simp only [Category.assoc, hfstG']; rw [← Category.assoc, pullback.condition, Category.assoc]) ≫
            μ[G.toOver].left := by
        change (Functor.LaxMonoidal.μ (Over.pullback Q.hom) G.toOver G.toOver ≫
          (Over.pullback Q.hom).map μ[G.toOver]).left ≫ fstG' = _
        have hm : ((Over.pullback Q.hom).map μ[G.toOver]).left ≫ fstG' =
            pullback.fst (G.toOver ⊗ G.toOver).hom Q.hom ≫ μ[G.toOver].left := by
          dsimp only [Over.pullback, fstG']; exact pullback.lift_fst _ _ _
        rw [Over.comp_left, Category.assoc, hm, ← Category.assoc]
        dsimp only [G']; congr 1; apply pullback.hom_ext
        · rw [Category.assoc, Over.μ_pullback_left_fst_fst]; exact (pullback.lift_fst _ _ _).symm
        · rw [Category.assoc, Over.μ_pullback_left_fst_snd]; exact (pullback.lift_snd _ _ _).symm
      have hmul_l : (μ[G'] ▷ XQ).left ≫ e.hom = φ ≫ (μ[G.toOver] ▷ X).left := by
        apply pullback.hom_ext
        · simp only [Category.assoc, he_fst, Over.whiskerRight_left_fst_assoc, hμ,
            Over.whiskerRight_left_fst, φ]
          simp only [← Category.assoc]; congr 1; apply pullback.hom_ext <;> simp [φ1]
        · simp only [Category.assoc, he_snd, Over.whiskerRight_left_snd, φ, pullback.lift_snd]
      have hmul_r : ((α_ G' G' XQ).hom ≫ G' ◁ smulQ).left ≫ e.hom =
          φ ≫ ((α_ G.toOver G.toOver X).hom ≫ G.toOver ◁ ModObj.smul (M := G.toOver) (X := X)).left := by
        apply pullback.hom_ext
        · simp only [Over.comp_left, Category.assoc, he_fst, Over.whiskerLeft_left_fst_assoc,
            Over.whiskerLeft_left_fst, Over.tensorObj_hom, Over.associator_hom_left_fst_assoc,
            Over.associator_hom_left_fst, φ, pullback.lift_fst_assoc, φ1, pullback.lift_fst]
        · rw [Over.comp_left, Category.assoc, Category.assoc, he_snd, Over.whiskerLeft_left_snd,
            Category.assoc, Over.comp_left, Category.assoc, Over.whiskerLeft_left_snd,
            show smulQ.left = e.hom ≫ p₂ from rfl]
          simp only [← Category.assoc]; congr 1; apply pullback.hom_ext
          · simp only [Category.assoc, he_fst, Over.tensorObj_hom,
              Over.associator_hom_left_snd_fst_assoc, φ, pullback.lift_fst_assoc, φ1,
              pullback.lift_snd, Over.associator_hom_left_snd_fst]
          · simp only [Category.assoc, he_snd, Over.tensorObj_hom,
              Over.associator_hom_left_snd_snd, φ, pullback.lift_snd]
      have hmul : (μ[G.toOver] ▷ X).left ≫ p₂ =
          ((α_ G.toOver G.toOver X).hom ≫ G.toOver ◁ ModObj.smul (M := G.toOver) (X := X)).left ≫ p₂ := by
        rw [← Over.comp_left, ← Over.comp_left, Category.assoc]
        exact congrArg CommaMorphism.left (ModObj.mul_smul (M := G.toOver) X)
      simp only [Over.comp_left, smulQ, Over.homMk_left]
      rw [← Category.assoc, hmul_l, Category.assoc, hmul, ← Category.assoc, ← Category.assoc,
        ← hmul_r, Category.assoc]
      rfl }

/-- Quotient `X / G` of a free `FiniteFlatCommGroupScheme` action as a scheme over `S`, with
projection `X ⟶ X / G` that is an fppf `G`-torsor of rank equal to the rank of `G`. -/
theorem exists_groupActionQuotient_isTorsor [Mono (ModObj.leftSMul G.toOver X)]
    (hcov : HasRelStableAffineCover (snd G.toOver X).left
      (ModObj.smul (M := G.toOver) (X := X)).left) :
    ∃ (Q : Over S) (π : X ⟶ Q),
      IsFinite π.left ∧ Flat π.left ∧ Surjective π.left ∧ LocallyOfFinitePresentation π.left ∧
      (∀ x : X.left, π.left.finrank (π.left x) = G.structureMap.finrank (X.hom x)) ∧
      IsKernelPair π.left (snd G.toOver X).left (ModObj.smul (M := G.toOver) (X := X)).left ∧
      (∀ {Z : Scheme.{u}} (f : X.left ⟶ Z),
        (snd G.toOver X).left ≫ f = (ModObj.smul (M := G.toOver) (X := X)).left ≫ f →
        ∃! g : Q.left ⟶ Z, π.left ≫ g = f) ∧
      ∃ (_ : ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X (Over.mk π.left)),
        (Scheme.fppfTopology.over Q.left).IsTorsor
          ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)) (Over.mk π.left) := by
  have := isEquivalenceRelation_groupAction G X; have := isFinite_groupAction_snd G X
  have := flat_groupAction_snd G X; have := locallyOfFinitePresentation_groupAction_snd G X
  obtain ⟨qhom, hqhom, -⟩ := existsUnique_relQuotient_desc hcov X.hom
    ((Over.w (snd G.toOver X)).trans (Over.w (ModObj.smul (M := G.toOver) (X := X))).symm)
  let Q : Over S := Over.mk qhom; let π : X ⟶ Q := Over.homMk (relQuotientπ hcov) hqhom
  have : IsFinite π.left := isFinite_relQuotientπ hcov; have : Flat π.left := flat_relQuotientπ hcov
  have : Surjective π.left := surjective_relQuotientπ hcov
  have : LocallyOfFinitePresentation π.left := locallyOfFinitePresentation_relQuotientπ hcov
  let : ModObj ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X (Over.mk π.left) :=
    quotientModObj G X Q π (relQuotientπ_condition hcov).symm
  refine ⟨Q, π, inferInstance, inferInstance, inferInstance, inferInstance, fun x ↦ ?_,
    isKernelPair_relQuotientπ hcov, fun f hf ↦ existsUnique_relQuotient_desc hcov f hf, ⟨‹_›, ?_⟩⟩
  · have : Flat G.toOver.hom := G.flat; have : IsFinite G.toOver.hom := G.finite
    rw [show π.left = relQuotientπ hcov from rfl, finrank_relQuotientπ_eq hcov x,
      Scheme.Hom.finrank_of_isPullback _ _ _ _ (isPullback_tensor_left G.toOver X) x]; rfl
  · let G' := ((Over.pullback Q.hom).mapGrp.obj (Grp.mk G.toOver)).X; let XQ := Over.mk π.left
    have hkp : IsPullback (ModObj.smul (M := G.toOver) (X := X)).left (snd G.toOver X).left
        XQ.hom XQ.hom := (isKernelPair_relQuotientπ hcov).flip
    have hl : (ModObj.leftSMul G' XQ).left = (quotientTensorIso G X Q π).hom ≫ hkp.isoPullback.hom := by
      apply pullback.hom_ext
      · change (ModObj.leftSMul G' XQ).left ≫ (fst XQ XQ).left = _
        rw [← Over.comp_left, ModObj.leftSMul_fst, Category.assoc, hkp.isoPullback_hom_fst]; rfl
      · change (ModObj.leftSMul G' XQ).left ≫ (snd XQ XQ).left = _
        rw [← Over.comp_left, ModObj.leftSMul_snd, Category.assoc, hkp.isoPullback_hom_snd]
        exact (quotientTensorIso_hom_snd G X Q π).symm
    have : IsIso (ModObj.leftSMul G' XQ).left := by rw [hl]; exact IsIso.comp_isIso
    have : IsIso (ModObj.leftSMul G' XQ) := ⟨⟨Over.homMk (inv (ModObj.leftSMul G' XQ).left)
      (by rw [IsIso.inv_comp_eq, Over.w]), Over.OverMorphism.ext (IsIso.hom_inv_id _),
      Over.OverMorphism.ext (IsIso.inv_hom_id _)⟩⟩
    have : Flat XQ.hom := flat_relQuotientπ hcov; have : Surjective XQ.hom := surjective_relQuotientπ hcov
    have : LocallyOfFinitePresentation XQ.hom := locallyOfFinitePresentation_relQuotientπ hcov
    exact isTorsor_of_isIso_leftSMul ‹_›

end FreeGroupSchemeAction

end Lib.HilbertModularForms.Geometry.Engine
