module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupShifts
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupTransHelpers
import Mathlib.Tactic.Lemma

/-!
# Fibre Base-Change Helpers for Multiplication Charts (BLR §5.2)

Fibre pullback helpers `pbScheme`, `pbπX`, `pbπXX`, `pbOpensIso`, and density lemmas
for left/right graphs on fibres.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

section FiberBaseChange

abbrev pbScheme (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) : Over (Spec K) :=
  Over.mk (pullback.snd X.hom s)

abbrev pbπX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    (pbScheme X s).left ⟶ X.left :=
  pullback.fst X.hom s

abbrev pbπXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    (pbScheme X s ⊗ pbScheme X s).left ⟶ (X ⊗ X).left :=
  pullback.lift (prodFst (pbScheme X s) ≫ pbπX X s) (prodSnd (pbScheme X s) ≫ pbπX X s) (by
    rw [Category.assoc, Category.assoc, pullback.condition,
      show pullback.snd X.hom s = (pbScheme X s).hom from rfl, Over.w_assoc, Over.w_assoc])

lemma pbπXX_fst (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    pbπXX X s ≫ prodFst X = prodFst (pbScheme X s) ≫ pbπX X s := by
  exact pullback.lift_fst _ _ _

lemma pbπXX_snd (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    pbπXX X s ≫ prodSnd X = prodSnd (pbScheme X s) ≫ pbπX X s := by
  exact pullback.lift_snd _ _ _

lemma pbπXX_over (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    pbπXX X s ≫ (X ⊗ X).hom = (pbScheme X s ⊗ pbScheme X s).hom ≫ s := by
  rw [← Over.w (fst X X), ← Category.assoc, pbπXX_fst, Category.assoc, pullback.condition,
    show pullback.snd X.hom s = (pbScheme X s).hom from rfl, Over.w_assoc]

def pbπXXConeLift (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {P : Scheme.{u}} (f₁ : P ⟶ (X ⊗ X).left) (f₂ : P ⟶ Spec K)
    (hc : f₁ ≫ (X ⊗ X).hom = f₂ ≫ s) :
    P ⟶ (pbScheme X s ⊗ pbScheme X s).left :=
  pullback.lift
    (pullback.lift (f₁ ≫ prodFst X) f₂ (by rw [Category.assoc, Over.w, hc]))
    (pullback.lift (f₁ ≫ prodSnd X) f₂ (by rw [Category.assoc, Over.w, hc]))
    (by show _ ≫ pullback.snd _ _ = _ ≫ pullback.snd _ _; rw [pullback.lift_snd, pullback.lift_snd])

lemma pbπXXConeLift_πXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {P : Scheme.{u}} (f₁ : P ⟶ (X ⊗ X).left) (f₂ : P ⟶ Spec K)
    (hc : f₁ ≫ (X ⊗ X).hom = f₂ ≫ s) :
    pbπXXConeLift X s f₁ f₂ hc ≫ pbπXX X s = f₁ := by
  dsimp only [pbπXXConeLift]
  apply pullback.hom_ext <;>
    simp only [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl,
      show pullback.snd X.hom X.hom = prodSnd X from rfl, pbπXX_fst, pbπXX_snd]
  · rw [← Category.assoc, show pullback.lift _ _ _ ≫ prodFst (pbScheme X s) =
      pullback.lift (f₁ ≫ prodFst X) f₂ _ from pullback.lift_fst _ _ _, pullback.lift_fst]
  · rw [← Category.assoc, show pullback.lift _ _ _ ≫ prodSnd (pbScheme X s) =
      pullback.lift (f₁ ≫ prodSnd X) f₂ _ from pullback.lift_snd _ _ _, pullback.lift_fst]

lemma pbπXXConeLift_snd (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {P : Scheme.{u}} (f₁ : P ⟶ (X ⊗ X).left) (f₂ : P ⟶ Spec K)
    (hc : f₁ ≫ (X ⊗ X).hom = f₂ ≫ s) :
    pbπXXConeLift X s f₁ f₂ hc ≫ (pbScheme X s ⊗ pbScheme X s).hom = f₂ := by
  dsimp only [pbπXXConeLift]
  rw [← Over.w (fst (pbScheme X s) (pbScheme X s)), ← Category.assoc,
    show pullback.lift _ _ _ ≫ Over.Hom.left (fst (pbScheme X s) (pbScheme X s)) =
      pullback.lift (f₁ ≫ prodFst X) f₂ _ from pullback.lift_fst _ _ _,
    show pullback.lift (f₁ ≫ prodFst X) f₂ _ ≫ (pbScheme X s).hom = f₂ from pullback.lift_snd _ _ _]

lemma isPullback_pbπXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S) :
    IsPullback (pbπXX X s) (pbScheme X s ⊗ pbScheme X s).hom (X ⊗ X).hom s := by
  refine ⟨⟨pbπXX_over X s⟩, ⟨PullbackCone.IsLimit.mk _
    (fun c ↦ pbπXXConeLift X s c.fst c.snd c.condition)
    (fun c ↦ pbπXXConeLift_πXX X s c.fst c.snd c.condition)
    (fun c ↦ pbπXXConeLift_snd X s c.fst c.snd c.condition)
    (fun c m hm₁ hm₂ ↦ by
      have hm_over₁ : m ≫ prodFst (pbScheme X s) ≫ (pbScheme X s).hom = c.snd := by
        rw [Over.w, hm₂]
      have hl_over₁ : pbπXXConeLift X s c.fst c.snd c.condition ≫ prodFst (pbScheme X s) ≫ (pbScheme X s).hom = c.snd := by
        rw [Over.w, pbπXXConeLift_snd]
      have hm_over₂ : m ≫ prodSnd (pbScheme X s) ≫ (pbScheme X s).hom = c.snd := by
        rw [Over.w, hm₂]
      have hl_over₂ : pbπXXConeLift X s c.fst c.snd c.condition ≫ prodSnd (pbScheme X s) ≫ (pbScheme X s).hom = c.snd := by
        rw [Over.w, pbπXXConeLift_snd]
      apply pullback.hom_ext <;> apply pullback.hom_ext
      · change (m ≫ prodFst (pbScheme X s)) ≫ pbπX X s =
            (pbπXXConeLift X s c.fst c.snd c.condition ≫ prodFst (pbScheme X s)) ≫ pbπX X s
        rw [Category.assoc, Category.assoc, ← pbπXX_fst, ← Category.assoc m, ← Category.assoc (pbπXXConeLift _ _ _ _ _),
          hm₁, pbπXXConeLift_πXX]
      · exact hm_over₁.trans hl_over₁.symm
      · change (m ≫ prodSnd (pbScheme X s)) ≫ pbπX X s =
            (pbπXXConeLift X s c.fst c.snd c.condition ≫ prodSnd (pbScheme X s)) ≫ pbπX X s
        rw [Category.assoc, Category.assoc, ← pbπXX_snd, ← Category.assoc m, ← Category.assoc (pbπXXConeLift _ _ _ _ _),
          hm₁, pbπXXConeLift_πXX]
      · exact hm_over₂.trans hl_over₂.symm)⟩⟩

abbrev pbSec (X : Over S) {K : CommRingCat.{u}} {s : Spec K ⟶ S}
    (a : Spec K ⟶ X.left) (ha : a ≫ X.hom = s) : Spec K ⟶ (pbScheme X s).left :=
  pullback.lift a (𝟙 _) (by rw [ha, Category.id_comp])

lemma pbSec_over (X : Over S) {K : CommRingCat.{u}} {s : Spec K ⟶ S}
    (a : Spec K ⟶ X.left) (ha : a ≫ X.hom = s) :
    pbSec X a ha ≫ (pbScheme X s).hom = 𝟙 _ := pullback.lift_snd _ _ _

lemma pbSec_πX (X : Over S) {K : CommRingCat.{u}} {s : Spec K ⟶ S}
    (a : Spec K ⟶ X.left) (ha : a ≫ X.hom = s) :
    pbSec X a ha ≫ pbπX X s = a := pullback.lift_fst _ _ _

lemma preimage_range_subset {A B : Scheme.{u}} (f : A ⟶ B) (U : B.Opens) :
    Set.range ((f ⁻¹ᵁ U).ι ≫ f) ⊆ Set.range U.ι := by
  rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2

def pbOpensMapLift (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {A B : (X ⊗ X).left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ (X ⊗ X).hom = A.ι ≫ (X ⊗ X).hom) :
    (pbπXX X s ⁻¹ᵁ A).toScheme ⟶ (pbScheme X s ⊗ pbScheme X s).left :=
  let resA := IsOpenImmersion.lift A.ι ((pbπXX X s ⁻¹ᵁ A).ι ≫ pbπXX X s)
    (preimage_range_subset (pbπXX X s) A)
  (isPullback_pbπXX X s).lift (resA ≫ φ ≫ B.ι)
    ((pbπXX X s ⁻¹ᵁ A).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom) (by
      have hresA : resA ≫ A.ι = (pbπXX X s ⁻¹ᵁ A).ι ≫ pbπXX X s :=
        IsOpenImmersion.lift_fac _ _ _
      rw [Category.assoc, Category.assoc φ, hφ, reassoc_of% hresA, pbπXX_over, Category.assoc])

lemma pbOpensMap_range (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {A B : (X ⊗ X).left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ (X ⊗ X).hom = A.ι ≫ (X ⊗ X).hom) :
    Set.range (pbOpensMapLift X s φ hφ) ⊆ Set.range (pbπXX X s ⁻¹ᵁ B).ι := by
  rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
  change pbπXX X s (pbOpensMapLift X s φ hφ u) ∈ B
  rw [← Scheme.Hom.comp_apply]; dsimp only [pbOpensMapLift]
  rw [(isPullback_pbπXX X s).lift_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
  exact (φ _).2

def pbOpensMap (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {A B : (X ⊗ X).left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ (X ⊗ X).hom = A.ι ≫ (X ⊗ X).hom) :
    (pbπXX X s ⁻¹ᵁ A).toScheme ⟶ (pbπXX X s ⁻¹ᵁ B).toScheme :=
  IsOpenImmersion.lift (pbπXX X s ⁻¹ᵁ B).ι (pbOpensMapLift X s φ hφ) (pbOpensMap_range X s φ hφ)

lemma pbOpensMap_πXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {A B : (X ⊗ X).left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ (X ⊗ X).hom = A.ι ≫ (X ⊗ X).hom) :
    pbOpensMap X s φ hφ ≫ (pbπXX X s ⁻¹ᵁ B).ι ≫ pbπXX X s =
      IsOpenImmersion.lift A.ι ((pbπXX X s ⁻¹ᵁ A).ι ≫ pbπXX X s)
        (preimage_range_subset (pbπXX X s) A) ≫ φ ≫ B.ι := by
  have h1 : pbOpensMap X s φ hφ ≫ (pbπXX X s ⁻¹ᵁ B).ι = pbOpensMapLift X s φ hφ :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc, h1]; dsimp only [pbOpensMapLift]; exact (isPullback_pbπXX X s).lift_fst _ _ _

lemma pbOpensMap_over (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {A B : (X ⊗ X).left.Opens} (φ : A.toScheme ⟶ B.toScheme)
    (hφ : φ ≫ B.ι ≫ (X ⊗ X).hom = A.ι ≫ (X ⊗ X).hom) :
    pbOpensMap X s φ hφ ≫ (pbπXX X s ⁻¹ᵁ B).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom =
      (pbπXX X s ⁻¹ᵁ A).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom := by
  have h1 : pbOpensMap X s φ hφ ≫ (pbπXX X s ⁻¹ᵁ B).ι = pbOpensMapLift X s φ hφ :=
    IsOpenImmersion.lift_fac _ _ _
  rw [← Category.assoc, h1]; dsimp only [pbOpensMapLift]; exact (isPullback_pbπXX X s).lift_snd _ _ _

def pbOpensIso (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {U V : (X ⊗ X).left.Opens} (e : U.toScheme ≅ V.toScheme)
    (he : e.hom ≫ V.ι ≫ (X ⊗ X).hom = U.ι ≫ (X ⊗ X).hom) :
    (pbπXX X s ⁻¹ᵁ U).toScheme ≅ (pbπXX X s ⁻¹ᵁ V).toScheme :=
  have he' : e.inv ≫ U.ι ≫ (X ⊗ X).hom = V.ι ≫ (X ⊗ X).hom := by rw [← he, Iso.inv_hom_id_assoc]
  ⟨pbOpensMap X s e.hom he, pbOpensMap X s e.inv he',
    by rw [← cancel_mono (pbπXX X s ⁻¹ᵁ U).ι, Category.id_comp]
       apply (isPullback_pbπXX X s).hom_ext
       · have hres : pbOpensMap X s e.hom he ≫ IsOpenImmersion.lift V.ι ((pbπXX X s ⁻¹ᵁ V).ι ≫ pbπXX X s)
             (preimage_range_subset (pbπXX X s) V) =
             IsOpenImmersion.lift U.ι ((pbπXX X s ⁻¹ᵁ U).ι ≫ pbπXX X s)
               (preimage_range_subset (pbπXX X s) U) ≫ e.hom := by
           rw [← cancel_mono V.ι, Category.assoc, IsOpenImmersion.lift_fac, pbOpensMap_πXX, Category.assoc]
         rw [Category.assoc, Category.assoc, pbOpensMap_πXX, ← Category.assoc _ _ (e.inv ≫ U.ι),
           hres]; simp only [Category.assoc]; rw [Iso.hom_inv_id_assoc, IsOpenImmersion.lift_fac]
       · rw [Category.assoc, Category.assoc, pbOpensMap_over, pbOpensMap_over],
    by rw [← cancel_mono (pbπXX X s ⁻¹ᵁ V).ι, Category.id_comp]
       apply (isPullback_pbπXX X s).hom_ext
       · have hres : pbOpensMap X s e.inv he' ≫ IsOpenImmersion.lift U.ι ((pbπXX X s ⁻¹ᵁ U).ι ≫ pbπXX X s)
             (preimage_range_subset (pbπXX X s) U) =
             IsOpenImmersion.lift V.ι ((pbπXX X s ⁻¹ᵁ V).ι ≫ pbπXX X s)
               (preimage_range_subset (pbπXX X s) V) ≫ e.inv := by
           rw [← cancel_mono U.ι, Category.assoc, IsOpenImmersion.lift_fac, pbOpensMap_πXX, Category.assoc]
         rw [Category.assoc, Category.assoc, pbOpensMap_πXX, ← Category.assoc _ _ (e.hom ≫ V.ι),
           hres]; simp only [Category.assoc]; rw [Iso.inv_hom_id_assoc, IsOpenImmersion.lift_fac]
       · rw [Category.assoc, Category.assoc, pbOpensMap_over, pbOpensMap_over]⟩

lemma pbOpensIso_hom_πXX (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {U V : (X ⊗ X).left.Opens} (e : U.toScheme ≅ V.toScheme)
    (he : e.hom ≫ V.ι ≫ (X ⊗ X).hom = U.ι ≫ (X ⊗ X).hom) :
    (pbOpensIso X s e he).hom ≫ (pbπXX X s ⁻¹ᵁ V).ι ≫ pbπXX X s =
      IsOpenImmersion.lift U.ι ((pbπXX X s ⁻¹ᵁ U).ι ≫ pbπXX X s)
        (preimage_range_subset (pbπXX X s) U) ≫ e.hom ≫ V.ι :=
  pbOpensMap_πXX X s e.hom he

lemma pbOpensIso_hom_over (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {U V : (X ⊗ X).left.Opens} (e : U.toScheme ≅ V.toScheme)
    (he : e.hom ≫ V.ι ≫ (X ⊗ X).hom = U.ι ≫ (X ⊗ X).hom) :
    (pbOpensIso X s e he).hom ≫ (pbπXX X s ⁻¹ᵁ V).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom =
      (pbπXX X s ⁻¹ᵁ U).ι ≫ (pbScheme X s ⊗ pbScheme X s).hom :=
  pbOpensMap_over X s e.hom he

lemma pbOpensIso_hom_fst (X : Over S) {K : CommRingCat.{u}} (s : Spec K ⟶ S)
    {U V : (X ⊗ X).left.Opens} (e : U.toScheme ≅ V.toScheme)
    (he : e.hom ≫ V.ι ≫ (X ⊗ X).hom = U.ι ≫ (X ⊗ X).hom)
    (hfst : e.hom ≫ V.ι ≫ prodFst X = U.ι ≫ prodFst X) :
    (pbOpensIso X s e he).hom ≫ (pbπXX X s ⁻¹ᵁ V).ι ≫ prodFst (pbScheme X s) =
      (pbπXX X s ⁻¹ᵁ U).ι ≫ prodFst (pbScheme X s) := by
  apply pullback.hom_ext
  · change _ ≫ _ ≫ prodFst (pbScheme X s) ≫ pbπX X s = _ ≫ prodFst (pbScheme X s) ≫ pbπX X s
    rw [← pbπXX_fst, reassoc_of% (pbOpensIso_hom_πXX X s e he), hfst, IsOpenImmersion.lift_fac_assoc]; simp only [Category.assoc]
  · change _ ≫ _ ≫ prodFst (pbScheme X s) ≫ (pbScheme X s).hom =
      _ ≫ prodFst (pbScheme X s) ≫ (pbScheme X s).hom
    rw [Over.w (fst (pbScheme X s) (pbScheme X s)), pbOpensIso_hom_over X s e he]

lemma dense_pbXX_preimage [Smooth X.hom] {K : CommRingCat.{u}} [Field K]
    (s : Spec K ⟶ S) (s₀ : S) (φ : S.residueField s₀ ⟶ K)
    (hs : Spec.map φ ≫ S.fromSpecResidueField s₀ = s)
    {Ω : (X ⊗ X).left.Opens} (hΩ : IsSDense (X ⊗ X).hom Ω) :
    Dense (pbπXX X s ⁻¹ᵁ Ω : (pbScheme X s ⊗ pbScheme X s).left.Opens).carrier := by
  let p : (pbScheme X s ⊗ pbScheme X s).left ⟶ (X ⊗ X).hom.fiber s₀ :=
    pullback.lift (pbπXX X s) ((pbScheme X s ⊗ pbScheme X s).hom ≫ Spec.map φ)
      (by rw [Category.assoc, hs, pbπXX_over])
  have hp_fst : p ≫ (X ⊗ X).hom.fiberι s₀ = pbπXX X s := pullback.lift_fst _ _ _
  have hpb : IsPullback p (pbScheme X s ⊗ pbScheme X s).hom ((X ⊗ X).hom.fiberToSpecResidueField s₀)
      (Spec.map φ) := .of_right (h₁₂ := (X ⊗ X).hom.fiberι s₀)
    (by rw [hp_fst]; exact hs ▸ isPullback_pbπXX X s)
    (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (X ⊗ X).hom (S.fromSpecResidueField s₀))
  have : UniversallyOpen p := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heq : (pbπXX X s ⁻¹ᵁ Ω : (pbScheme X s ⊗ pbScheme X s).left.Opens).carrier =
      p ⁻¹' ((X ⊗ X).hom.fiberι s₀ ⁻¹' (Ω : Set (X ⊗ X).left)) := by
    ext z; change pbπXX X s z ∈ Ω ↔ (X ⊗ X).hom.fiberι s₀ (p z) ∈ Ω; rw [← Scheme.Hom.comp_apply, hp_fst]
  rw [heq]; exact (hΩ s₀).preimage p.isOpenMap

lemma dense_of_surjective_preimage {A B : Scheme.{u}} (g : A ⟶ B) (hg : Function.Surjective g)
    {U : Set B} (h : Dense (g ⁻¹' U)) : Dense U :=
  (hg.denseRange.dense_image g.continuous h).mono (Set.image_preimage_subset _ _)

lemma dense_leftGraph_pb [Smooth X.hom] {K : Type u} [Field K] (s : Spec (.of K) ⟶ S)
    (a : Spec (.of K) ⟶ (pbScheme X s).left) (ha : a ≫ (pbScheme X s).hom = 𝟙 _)
    {Ω : (X ⊗ X).left.Opens} (hΩ : IsLeftXDense X Ω) :
    Dense ((leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ pbπXX X s) ⁻¹ᵁ Ω : (pbScheme X s).left.Opens).carrier := by
  let a₀ := a ≫ pbπX X s
  have ha₀ : a₀ ≫ X.hom = s := by
    dsimp only [a₀]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = (pbScheme X s).hom from rfl, ← Category.assoc, ha, Category.id_comp]
  let fSpec := (Spec (.of K)).fromSpecResidueField (default : Spec (.of K))
  let T_a : Scheme.{u} := pullback X.hom (fSpec ≫ s)
  let g : T_a ⟶ (pbScheme X s).left :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ fSpec) (by rw [pullback.condition, Category.assoc])
  have hpb_g : IsPullback g (pullback.snd X.hom (fSpec ≫ s)) (pbScheme X s).hom fSpec :=
    .of_right (h₁₂ := pbπX X s) (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback X.hom (fSpec ≫ s))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom s)
  have : Surjective fSpec := ⟨fun k ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : Surjective g := MorphismProperty.of_isPullback hpb_g.flip inferInstance
  refine dense_of_surjective_preimage g g.surjective ?_
  have hcomp : g ≫ leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ pbπXX X s = fiberRightLift s default a₀ ha₀ := by
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst,
        reassoc_of% (show leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ prodFst (pbScheme X s) =
          (pbScheme X s).hom ≫ a from pullback.lift_fst _ _ _)]
      have hlhs : g ≫ (pbScheme X s).hom ≫ a ≫ pbπX X s =
          pullback.snd X.hom (fSpec ≫ s) ≫ fSpec ≫ a₀ := by
        have hgs : g ≫ (pbScheme X s).hom = pullback.snd X.hom (fSpec ≫ s) ≫ fSpec :=
          pullback.lift_snd _ _ _
        rw [← Category.assoc g, hgs, Category.assoc]
      rw [hlhs]; exact (pullback.lift_fst _ _ _).symm
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd,
        reassoc_of% (show leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ prodSnd (pbScheme X s) = 𝟙 _ from
          pullback.lift_snd _ _ _)]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm
  have heq : (g ⁻¹' ((leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ pbπXX X s) ⁻¹ᵁ Ω : (pbScheme X s).left.Opens).carrier) =
      (fiberRightLift s default a₀ ha₀ ⁻¹ᵁ Ω : T_a.Opens).carrier := by
    ext z; change (g ≫ leftGraph (X := pbScheme X s) ⟨a, ha⟩ ≫ pbπXX X s) z ∈ Ω ↔ _; rw [hcomp]; rfl
  rw [heq]; exact dense_fiberRightLift_preimage s default a₀ ha₀ hΩ

lemma dense_rightGraph_pb [Smooth X.hom] {K : Type u} [Field K] (s : Spec (.of K) ⟶ S)
    (y : Spec (.of K) ⟶ (pbScheme X s).left) (hy : y ≫ (pbScheme X s).hom = 𝟙 _)
    {Ω : (X ⊗ X).left.Opens} (hΩ : IsRightXDense X Ω) :
    Dense ((rightGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ pbπXX X s) ⁻¹ᵁ Ω : (pbScheme X s).left.Opens).carrier := by
  let y₀ := y ≫ pbπX X s
  have hy₀ : y₀ ≫ X.hom = s := by
    dsimp only [y₀]; rw [Category.assoc, pullback.condition,
      show pullback.snd X.hom s = (pbScheme X s).hom from rfl, ← Category.assoc, hy, Category.id_comp]
  let fSpec := (Spec (.of K)).fromSpecResidueField (default : Spec (.of K))
  let T_y : Scheme.{u} := pullback X.hom (fSpec ≫ s)
  let g : T_y ⟶ (pbScheme X s).left :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ fSpec) (by rw [pullback.condition, Category.assoc])
  have hpb_g : IsPullback g (pullback.snd X.hom (fSpec ≫ s)) (pbScheme X s).hom fSpec :=
    .of_right (h₁₂ := pbπX X s) (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback X.hom (fSpec ≫ s))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback X.hom s)
  have : Surjective fSpec := ⟨fun k ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have : Surjective g := MorphismProperty.of_isPullback hpb_g.flip inferInstance
  refine dense_of_surjective_preimage g g.surjective ?_
  let ypt := y₀ default; let φ := Spec.map (y₀.residueFieldMap default)
  have hφ : φ ≫ X.left.fromSpecResidueField ypt = fSpec ≫ y₀ :=
    y₀.SpecMap_residueFieldMap_fromSpecResidueField default
  let fl : T_y ⟶ (X ⊗ X).left := g ≫ rightGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ pbπXX X s
  let p : T_y ⟶ (prodSnd X).fiber ypt :=
    pullback.lift fl (pullback.snd _ _ ≫ φ) (by
      rw [Category.assoc _ φ, hφ]; dsimp only [fl]
      rw [Category.assoc, Category.assoc, pbπXX_snd,
        reassoc_of% (show rightGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ prodSnd (pbScheme X s) =
          (pbScheme X s).hom ≫ y from pullback.lift_snd _ _ _),
        reassoc_of% (show g ≫ (pbScheme X s).hom = pullback.snd _ _ ≫ fSpec from
          pullback.lift_snd _ _ _)])
  have hp_fst : p ≫ (prodSnd X).fiberι ypt = fl := pullback.lift_fst _ _ _
  have houter := (IsPullback.of_hasPullback (prodSnd X) (X.left.fromSpecResidueField ypt)).paste_horiz
    (IsPullback.of_hasPullback X.hom X.hom)
  have hpb : IsPullback p (pullback.snd _ _) ((prodSnd X).fiberToSpecResidueField ypt) φ := by
    refine .of_right (h₁₂ := (prodSnd X).fiberι ypt ≫ prodFst X) ?_ (pullback.lift_snd _ _ _) houter
    rw [← Category.assoc, hp_fst]; dsimp only [fl]
    rw [Category.assoc, Category.assoc, pbπXX_fst,
      reassoc_of% (show rightGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ prodFst (pbScheme X s) = 𝟙 _ from
        pullback.lift_fst _ _ _),
      show g ≫ pbπX X s = pullback.fst X.hom (fSpec ≫ s) from pullback.lift_fst _ _ _,
      show φ ≫ X.left.fromSpecResidueField ypt ≫ X.hom = fSpec ≫ s from by
        rw [← Category.assoc, hφ, Category.assoc, hy₀]]
    exact IsPullback.of_hasPullback X.hom (fSpec ≫ s)
  have : UniversallyOpen p := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heq : (g ⁻¹' ((rightGraph (X := pbScheme X s) ⟨y, hy⟩ ≫ pbπXX X s) ⁻¹ᵁ Ω : (pbScheme X s).left.Opens).carrier) =
      p ⁻¹' ((prodSnd X).fiberι ypt ⁻¹' (Ω : Set (X ⊗ X).left)) := by
    ext z; change fl z ∈ Ω ↔ (prodSnd X).fiberι ypt (p z) ∈ Ω; rw [← Scheme.Hom.comp_apply, hp_fst]
  rw [heq]; exact (hΩ ypt).preimage p.isOpenMap

end FiberBaseChange

lemma dense_opens_inter_three {Z : Scheme.{u}} {A B C : Z.Opens}
    (hA : Dense A.carrier) (hB : Dense B.carrier) (hC : Dense C.carrier) :
    Dense (A ⊓ B ⊓ C).carrier :=
  ((hA.inter_of_isOpen_left hB A.isOpen).inter_of_isOpen_left hC (A ⊓ B).isOpen)

lemma dense_image_opens {Z : Scheme.{u}} {U : Z.Opens} (hU : Dense U.carrier)
    {V : U.toScheme.Opens} (hV : Dense V.carrier) : Dense (U.ι ''ᵁ V).carrier := by
  rw [dense_iff_inter_open]; intro O hO ⟨x, hx⟩
  obtain ⟨y, hyO, hyU⟩ := hU.inter_open_nonempty O hO ⟨x, hx⟩
  obtain ⟨z, hzO, hzV⟩ := hV.inter_open_nonempty (U.ι ⁻¹' O) (hO.preimage U.ι.continuous) ⟨⟨y, hyU⟩, hyO⟩
  exact ⟨U.ι z, hzO, z, hzV, rfl⟩


end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
