module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMul0
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsSec
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Global Associative Multiplication on the Glued Group Scheme (BLR §5.2)

Constructs `mR : X ⊗ T.gluedOver ⟶ T.gluedOver`, `leftMulSec`, and the global associative
multiplication `gluedMul : T.gluedOver ⊗ T.gluedOver ⟶ T.gluedOver`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw.TransGlueSystem

variable {S : Scheme.{u}} {X : Over S} {L : StrictBirationalGroupLaw X}

/-! ### 0. Shared helpers -/

lemma isReduced_overTensor {A B : Over S} [Smooth A.hom] [IsReduced B.left] : IsReduced (A ⊗ B).left := (pullback.snd A.hom B.hom).isReduced_of_smooth
def isoRange {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] : A ≅ f.opensRange.toScheme := IsOpenImmersion.isoOfRangeEq f f.opensRange.ι (by rw [Scheme.Opens.range_ι]; rfl)
lemma isoRange_hom_ι {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] : (isoRange f).hom ≫ f.opensRange.ι = f := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
lemma isoRange_inv_comp {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] : (isoRange f).inv ≫ f = f.opensRange.ι := by rw [(isoRange f).inv_comp_eq]; exact (isoRange_hom_ι f).symm
lemma dense_image_of_openImmersion {A B : Scheme.{u}} (f : A ⟶ B) [IsOpenImmersion f] (hf : Dense f.opensRange.carrier) {U : A.Opens} (hU : Dense U.carrier) : Dense (f ''ᵁ U).carrier := by
  rw [dense_iff_inter_open]; intro O hO ⟨x, hx⟩; obtain ⟨_, hyO, ⟨a, rfl⟩⟩ := hf.inter_open_nonempty O hO ⟨x, hx⟩
  obtain ⟨a', ha'O, ha'U⟩ := hU.inter_open_nonempty (f ⁻¹' O) (hO.preimage f.continuous) ⟨a, hyO⟩; exact ⟨f a', ha'O, a', ha'U, rfl⟩

private lemma isSDense_tensorHom_preimage [Smooth X.hom] {V B : Over S} (f₁ : V ⟶ X) (g₂ : B ⟶ X)
    [IsOpenImmersion g₂.left] {Ω : (X ⊗ X).left.Opens} (hΩ : IsLeftXDense X Ω) : IsSDense (V ⊗ B).hom ((f₁ ⊗ₘ g₂).left ⁻¹ᵁ Ω) := by
  have hfac : (f₁ ⊗ₘ g₂) = (𝟙 V ⊗ₘ g₂) ≫ (f₁ ⊗ₘ 𝟙 X) := by rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have : IsOpenImmersion (𝟙 V ⊗ₘ g₂).left := by rw [Over.tensorHom_left]; infer_instance
  rw [show (f₁ ⊗ₘ g₂).left ⁻¹ᵁ Ω = (𝟙 V ⊗ₘ g₂).left ⁻¹ᵁ ((f₁ ⊗ₘ 𝟙 X).left ⁻¹ᵁ Ω) by rw [hfac, Over.comp_left]; rfl]
  refine IsSDense.preimage_of_universallyOpen (Over.w (𝟙 V ⊗ₘ g₂)) ?_
  have hfib : IsSDense (fst V X).left ((f₁ ⊗ₘ 𝟙 X).left ⁻¹ᵁ Ω) := fun v ↦ by
    have hsnd : (f₁ ⊗ₘ 𝟙 X).left ≫ prodSnd X = (snd V X).left := by dsimp only [prodSnd]; rw [Over.snd_left, Over.tensorHom_left_snd, Over.id_left, Category.comp_id]; rfl
    have hfst : (f₁ ⊗ₘ 𝟙 X).left ≫ prodFst X = (fst V X).left ≫ f₁.left := by dsimp only [prodFst]; rw [Over.fst_left, Over.tensorHom_left_fst]; rfl
    have hpb_fst : IsPullback (f₁ ⊗ₘ 𝟙 X).left (fst V X).left (prodFst X) f₁.left := .of_right (h₁₂ := prodSnd X)
      (by rw [hsnd, Over.snd_left, Over.fst_left, Over.w f₁]; exact (IsPullback.of_hasPullback V.hom X.hom).flip)
      hfst (by simpa only [prodFst, prodSnd, Over.fst_left, Over.snd_left] using (IsPullback.of_hasPullback X.hom X.hom).flip)
    let hs : (fst V X).left.fiber v ⟶ (prodFst X).fiber (f₁.left v) :=
      pullback.lift ((fst V X).left.fiberι v ≫ (f₁ ⊗ₘ 𝟙 X).left) ((fst V X).left.fiberToSpecResidueField v ≫ Spec.map (f₁.left.residueFieldMap v))
        (by rw [Category.assoc, hpb_fst.w, Category.assoc, f₁.left.SpecMap_residueFieldMap_fromSpecResidueField v, ← Category.assoc, Scheme.Hom.fiber_fac, Category.assoc])
    have hpb_fib : IsPullback hs ((fst V X).left.fiberToSpecResidueField v) ((prodFst X).fiberToSpecResidueField (f₁.left v)) (Spec.map (f₁.left.residueFieldMap v)) :=
      .of_right (h₁₂ := (prodFst X).fiberι (f₁.left v))
        (by rw [show hs ≫ (prodFst X).fiberι (f₁.left v) = _ from pullback.lift_fst _ _ _]; have h1 := (IsPullback.of_hasPullback (fst V X).left (V.left.fromSpecResidueField v)).paste_horiz hpb_fst; rwa [f₁.left.SpecMap_residueFieldMap_fromSpecResidueField v])
        (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback (prodFst X) (X.left.fromSpecResidueField (f₁.left v)))
    have : UniversallyOpen ((prodFst X).fiberToSpecResidueField (f₁.left v)) := inferInstanceAs (UniversallyOpen (pullback.snd (prodFst X) _))
    have : UniversallyOpen hs := MorphismProperty.of_isPullback hpb_fib.flip inferInstance
    have heq : (fst V X).left.fiberι v ⁻¹' (((f₁ ⊗ₘ 𝟙 X).left ⁻¹ᵁ Ω : (V ⊗ X).left.Opens) : Set _) = hs ⁻¹' ((prodFst X).fiberι (f₁.left v) ⁻¹' (Ω : Set (X ⊗ X).left)) := by
      ext z; change (f₁ ⊗ₘ 𝟙 X).left ((fst V X).left.fiberι v z) ∈ Ω ↔ (prodFst X).fiberι (f₁.left v) (hs z) ∈ Ω
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, show hs ≫ (prodFst X).fiberι (f₁.left v) = _ from pullback.lift_fst _ _ _]
    rw [heq]; exact (hΩ (f₁.left v)).preimage hs.isOpenMap
  rw [IsSDense.iff_dense_subspace] at hfib ⊢; intro s; rw [dense_iff_inter_open]; intro O hO ⟨⟨z, hz⟩, hzO⟩; rcases isOpen_induced_iff.mp hO with ⟨U, hU, rfl⟩
  have hpx : V.hom ((fst V X).left z) = s := by rw [← Scheme.Hom.comp_apply, Over.w (fst V X)]; exact hz
  obtain ⟨⟨w, hw⟩, hwO, hwΩ⟩ := (hfib ((fst V X).left z)).inter_open_nonempty ((Subtype.val : (fst V X).left ⁻¹' {(fst V X).left z} → _) ⁻¹' U) (hU.preimage continuous_subtypeVal) ⟨⟨z, rfl⟩, hzO⟩
  exact ⟨⟨w, show (V ⊗ X).hom w = s by rw [← Over.w (fst V X), Scheme.Hom.comp_apply, hw, hpx]⟩, hwO, hwΩ⟩

private lemma isSDense_prodOpens_preimage [Smooth X.hom] {A B : X.left.Opens}
    (f₁ : A.toScheme ⟶ X.left) (hf₁ : f₁ ≫ X.hom = A.ι ≫ X.hom) (g₂ : B.toScheme ⟶ X.left) (hg₂ : g₂ ≫ X.hom = B.ι ≫ X.hom) [IsOpenImmersion g₂]
    {Ω : (X ⊗ X).left.Opens} (hΩ : IsLeftXDense X Ω) (ψ : (prodOpens X A B).toScheme ⟶ (X ⊗ X).left)
    (h₁ : ψ ≫ prodFst X = opensLift A ((prodOpens X A B).ι ≫ prodFst X) (fun u ↦ show ((prodOpens X A B).ι ≫ prodFst X) u ∈ A from u.2.1) ≫ f₁)
    (h₂ : ψ ≫ prodSnd X = opensLift B ((prodOpens X A B).ι ≫ prodSnd X) (fun u ↦ show ((prodOpens X A B).ι ≫ prodSnd X) u ∈ B from u.2.2) ≫ g₂) :
    IsSDense ((prodOpens X A B).ι ≫ (X ⊗ X).hom) (ψ ⁻¹ᵁ Ω) := by
  let V := Over.mk (A.ι ≫ X.hom); let W := Over.mk (B.ι ≫ X.hom)
  let p₁ := opensLift A ((prodOpens X A B).ι ≫ prodFst X) (fun u ↦ show ((prodOpens X A B).ι ≫ prodFst X) u ∈ A from u.2.1)
  let p₂ := opensLift B ((prodOpens X A B).ι ≫ prodSnd X) (fun u ↦ show ((prodOpens X A B).ι ≫ prodSnd X) u ∈ B from u.2.2)
  have hp₁ : p₁ ≫ A.ι = (prodOpens X A B).ι ≫ prodFst X := opensLift_ι _ _ _; have hp₂ : p₂ ≫ B.ι = (prodOpens X A B).ι ≫ prodSnd X := opensLift_ι _ _ _
  let e : (prodOpens X A B).toScheme ⟶ (V ⊗ W).left := pullback.lift p₁ p₂ (by change p₁ ≫ A.ι ≫ X.hom = p₂ ≫ B.ι ≫ X.hom; rw [← Category.assoc p₁, hp₁, ← Category.assoc p₂, hp₂, Category.assoc, Category.assoc, Over.w, Over.w])
  let jA : V ⟶ X := Over.homMk A.ι rfl; let jB : W ⟶ X := Over.homMk B.ι rfl; let f₁' : V ⟶ X := Over.homMk f₁ hf₁; let g₂' : W ⟶ X := Over.homMk g₂ hg₂
  have he_ι : e ≫ (jA ⊗ₘ jB).left = (prodOpens X A B).ι := pullback.hom_ext
    (by rw [Category.assoc, Over.tensorHom_left_fst]; dsimp only [e, jA]; rw [pullback.lift_fst_assoc]; exact hp₁)
    (by rw [Category.assoc, Over.tensorHom_left_snd]; dsimp only [e, jB]; rw [pullback.lift_snd_assoc]; exact hp₂)
  have : IsOpenImmersion jA.left := inferInstanceAs (IsOpenImmersion A.ι); have : IsOpenImmersion jB.left := inferInstanceAs (IsOpenImmersion B.ι)
  have : IsOpenImmersion (jA ⊗ₘ jB).left := by rw [Over.tensorHom_left]; infer_instance
  have : IsOpenImmersion e := have : IsOpenImmersion (e ≫ (jA ⊗ₘ jB).left) := he_ι ▸ inferInstance; IsOpenImmersion.of_comp e (jA ⊗ₘ jB).left
  have hfac : ψ = e ≫ (f₁' ⊗ₘ g₂').left := pullback.hom_ext
    (by rw [Category.assoc, Over.tensorHom_left_fst]; dsimp only [e, f₁']; rw [pullback.lift_fst_assoc]; exact h₁)
    (by rw [Category.assoc, Over.tensorHom_left_snd]; dsimp only [e, g₂']; rw [pullback.lift_snd_assoc]; exact h₂)
  have : IsOpenImmersion g₂'.left := inferInstanceAs (IsOpenImmersion g₂)
  rw [show ψ ⁻¹ᵁ Ω = e ⁻¹ᵁ ((f₁' ⊗ₘ g₂').left ⁻¹ᵁ Ω) by rw [hfac]; rfl]
  exact (isSDense_tensorHom_preimage f₁' g₂' hΩ).preimage_of_universallyOpen (by rw [← Over.w (jA ⊗ₘ jB), ← Category.assoc, he_ι])

lemma isSDense_opensRange_tensor {A₁ A₂ B₁ B₂ : Over S} [Smooth B₁.hom] [Smooth B₂.hom] (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂)
    [IsOpenImmersion f₁.left] [IsOpenImmersion f₂.left] (h₁ : IsSDense B₁.hom f₁.left.opensRange) (h₂ : IsSDense B₂.hom f₂.left.opensRange) :
    have : IsOpenImmersion (f₁ ⊗ₘ f₂).left := by rw [Over.tensorHom_left]; infer_instance
    IsSDense (B₁ ⊗ B₂).hom (f₁ ⊗ₘ f₂).left.opensRange := by
  intro; have heq : (f₁ ⊗ₘ f₂).left.opensRange = (fst B₁ B₂).left ⁻¹ᵁ f₁.left.opensRange ⊓ (snd B₁ B₂).left ⁻¹ᵁ f₂.left.opensRange := by
    ext p; change p ∈ Set.range (f₁ ⊗ₘ f₂).left ↔ _; rw [Over.tensorHom_left, Scheme.Pullback.range_map]; rfl
  rw [heq]; exact IsSDense.pullback_inf h₁ h₂

def glueOnOpenRangeCover {Z Y A : Over S} [IsReduced Z.left] [IsSeparated Y.hom]
    (j : Option (OverSection X) → (A ⟶ Z)) [∀ α, IsOpenImmersion (j α).left] (hcov : ∀ p : Z.left, ∃ α, p ∈ Set.range (j α).left)
    (g : Option (OverSection X) → (A ⟶ Y))
    (hagree : ∀ a : OverSection X, ∃ (A₀ : Over S) (k : A₀ ⟶ A) (_ : IsOpenImmersion k.left) (_ : Dense k.left.opensRange.carrier)
      (Ω₀ : A₀.left.Opens) (_ : Dense Ω₀.carrier) (ψ : Ω₀.toScheme ⟶ A.left),
      Ω₀.ι ≫ (k ≫ j (some a)).left = ψ ≫ (j none).left ∧ Ω₀.ι ≫ (k ≫ g (some a)).left = ψ ≫ (g none).left) :
    { m : Z ⟶ Y // (∀ α, j α ≫ m = g α) ∧ j none ≫ m = g none } := by
  let U (α : Option (OverSection X)) := (j α).left.opensRange
  let data := glueOverOfDenseAgree U (eq_top_iff.2 fun p _ ↦ Opens.mem_iSup.2 (hcov p))
    (fun α ↦ (isoRange (j α).left).inv ≫ (g α).left) (fun α ↦ by rw [Category.assoc, Over.w, ← Over.w (j α), ← Category.assoc, isoRange_inv_comp])
    (U none) ((isoRange (j none).left).inv ≫ (g none).left) (by rw [Category.assoc, Over.w, ← Over.w (j none), ← Category.assoc, isoRange_inv_comp]) (fun α ↦ by
      cases α with
      | none => exact ⟨U none, le_rfl, le_rfl, by convert dense_univ; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ x.2⟩, rfl⟩
      | some a =>
        obtain ⟨A₀, k, _, hk_d, Ω₀, hΩ₀_d, ψ, hψ_j, hψ_g⟩ := hagree a; have : IsOpenImmersion (k ≫ j (some a)).left := by rw [Over.comp_left]; infer_instance
        let Ω := (k ≫ j (some a)).left ''ᵁ Ω₀; have hΩU : Ω ≤ U (some a) := fun _ ⟨u, _, h⟩ ↦ h ▸ ⟨k.left u, rfl⟩
        have hΩD : Ω ≤ U none := fun _ ⟨u, hu, h⟩ ↦ by rw [← h]; refine ⟨ψ (⟨u, hu⟩ : Ω₀.toScheme), ?_⟩; change (ψ ≫ (j none).left) (⟨u, hu⟩ : Ω₀.toScheme) = _; rw [← hψ_j]; rfl
        have hΩd : Dense ((U (some a)).ι ⁻¹ᵁ Ω : (U (some a)).toScheme.Opens).carrier := by
          have heq : ((U (some a)).ι ⁻¹ᵁ Ω : (U (some a)).toScheme.Opens).carrier = (isoRange (j (some a)).left).inv ⁻¹' (k.left ''ᵁ Ω₀).carrier := by
            ext q; change (U (some a)).ι q ∈ (k ≫ j (some a)).left '' Ω₀.carrier ↔ _
            rw [← isoRange_inv_comp (j (some a)).left, Scheme.Hom.comp_apply, show (k ≫ j (some a)).left '' Ω₀.carrier = (j (some a)).left '' (k.left '' Ω₀.carrier) by rw [Over.comp_left, ← Set.image_comp]; rfl]
            exact (j (some a)).left.isOpenEmbedding.injective.mem_set_image
          rw [heq]; exact (dense_image_of_openImmersion k.left hk_d hΩ₀_d).preimage (isoRange (j (some a)).left).inv.isOpenEmbedding.isOpenMap
        refine ⟨Ω, hΩU, hΩD, hΩd, ?_⟩; let eΩ := (k ≫ j (some a)).left.isoImage Ω₀
        have hL : eΩ.hom ≫ Z.left.homOfLE hΩU ≫ (isoRange (j (some a)).left).inv = Ω₀.ι ≫ k.left := by rw [← cancel_mono (j (some a)).left, Category.assoc, Category.assoc, isoRange_inv_comp, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, Category.assoc]; rfl
        have hR : eΩ.hom ≫ Z.left.homOfLE hΩD ≫ (isoRange (j none).left).inv = ψ := by rw [← cancel_mono (j none).left, Category.assoc, Category.assoc, isoRange_inv_comp, Scheme.homOfLE_ι, Scheme.Hom.isoImage_hom_ι, hψ_j]
        rw [← cancel_epi eΩ.hom]; calc eΩ.hom ≫ Z.left.homOfLE hΩU ≫ (isoRange (j (some a)).left).inv ≫ (g (some a)).left
          _ = Ω₀.ι ≫ k.left ≫ (g (some a)).left := by rw [reassoc_of% hL]
          _ = ψ ≫ (g none).left := hψ_g
          _ = eΩ.hom ≫ Z.left.homOfLE hΩD ≫ (isoRange (j none).left).inv ≫ (g none).left := by rw [reassoc_of% hR])
  have hα (α : Option (OverSection X)) : j α ≫ data.1 = g α := by ext1; calc (j α).left ≫ data.1.left = (isoRange (j α).left).hom ≫ (U α).ι ≫ data.1.left := by rw [← Category.assoc, isoRange_hom_ι]
    _ = (g α).left := by rw [data.2.1, Iso.hom_inv_id_assoc]
  exact ⟨data.1, hα, hα none⟩

/-! ### 1. Right-glued multiplication `mR : X ⊗ T.gluedOver ⟶ T.gluedOver` -/

def bcPair (b c : OverSection X) : S ⟶ (X ⊗ X).left := pullback.lift b.1 c.1 (by rw [b.2, c.2])
def bcDom (L : StrictBirationalGroupLaw X) (b c : OverSection X) : X.left.Opens := (X.hom ≫ bcPair b c) ⁻¹ᵁ L.mulDom
def bcMap (L : StrictBirationalGroupLaw X) (b c : OverSection X) : (bcDom L b c).toScheme ⟶ X.left := opensLift L.mulDom ((bcDom L b c).ι ≫ X.hom ≫ bcPair b c) (fun u ↦ show ((bcDom L b c).ι ≫ X.hom ≫ bcPair b c) u ∈ L.mulDom from u.2) ≫ L.mulHom
lemma bcMap_over (L : StrictBirationalGroupLaw X) (b c : OverSection X) : bcMap L b c ≫ X.hom = (bcDom L b c).ι ≫ X.hom := by
  have hbco : bcPair b c ≫ (X ⊗ X).hom = 𝟙 S := by rw [← Over.w (fst X X), ← Category.assoc, show bcPair b c ≫ (fst X X).left = b.1 from pullback.lift_fst _ _ _, b.2]
  dsimp only [bcMap]; rw [Category.assoc, L.mulOver, opensLift_ι_assoc, Category.assoc, Category.assoc, hbco, Category.comp_id]
def xbcPair (L : StrictBirationalGroupLaw X) (b c : OverSection X) : (bcDom L b c).toScheme ⟶ (X ⊗ X).left := pullback.lift (bcDom L b c).ι (bcMap L b c) (bcMap_over L b c).symm
def mRFstDom (L : StrictBirationalGroupLaw X) (b c : OverSection X) : X.left.Opens := (bcDom L b c).ι ''ᵁ (xbcPair L b c ⁻¹ᵁ L.mulDom)
lemma mRFstDom_le (L : StrictBirationalGroupLaw X) (b c : OverSection X) : mRFstDom L b c ≤ bcDom L b c := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
def xbcMap (L : StrictBirationalGroupLaw X) (b c : OverSection X) : (mRFstDom L b c).toScheme ⟶ X.left := opensLift L.mulDom (X.left.homOfLE (mRFstDom_le L b c) ≫ xbcPair L b c) (fun p ↦ by obtain ⟨u, hu, hup⟩ := p.2; have hu' : X.left.homOfLE (mRFstDom_le L b c) p = u := (bcDom L b c).ι.isOpenEmbedding.injective (by change (X.left.homOfLE (mRFstDom_le L b c) ≫ (bcDom L b c).ι) p = _; rw [Scheme.homOfLE_ι]; exact hup.symm); rw [Scheme.Hom.comp_apply, hu']; exact hu) ≫ L.mulHom
lemma xbcMap_over (L : StrictBirationalGroupLaw X) (b c : OverSection X) : xbcMap L b c ≫ X.hom = (mRFstDom L b c).ι ≫ X.hom := by dsimp only [xbcMap]; rw [Category.assoc, L.mulOver, opensLift_ι_assoc, Category.assoc, ← Over.w (fst X X), reassoc_of% (show xbcPair L b c ≫ prodFst X = (bcDom L b c).ι from pullback.lift_fst _ _ _), Scheme.homOfLE_ι_assoc]
def mRDom [Smooth X.hom] (L : StrictBirationalGroupLaw X) (b c : OverSection X) : (X ⊗ X).left.Opens := prodOpens X (mRFstDom L b c) (L.transDom none (some c))
def mRChart [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (b c : OverSection X) : (mRDom L b c).toScheme ⟶ T.gluedOver.left :=
  pullback.lift (opensLift (mRFstDom L b c) ((mRDom L b c).ι ≫ prodFst X) (fun u ↦ show ((mRDom L b c).ι ≫ prodFst X) u ∈ _ from u.2.1) ≫ xbcMap L b c)
    (opensLift (L.transDom none (some c)) ((mRDom L b c).ι ≫ prodSnd X) (fun u ↦ show ((mRDom L b c).ι ≫ prodSnd X) u ∈ _ from u.2.2) ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι) (by simp only [Category.assoc, xbcMap_over, T.iso_over, opensLift_ι_assoc, Over.w]) ≫ (T.m₀ hDense).left
def mRDiagMap [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (b : OverSection X) : (prodSnd X ⁻¹ᵁ L.transDom (some b) none).toScheme ⟶ T.gluedOver.left :=
  pullback.lift ((prodSnd X ⁻¹ᵁ L.transDom (some b) none).ι ≫ prodFst X) (opensLift (L.transDom (some b) none) ((prodSnd X ⁻¹ᵁ L.transDom (some b) none).ι ≫ prodSnd X) (fun u ↦ show ((prodSnd X ⁻¹ᵁ L.transDom (some b) none).ι ≫ prodSnd X) u ∈ _ from u.2) ≫ (T.iso (some b) none).hom ≫ (L.transDom none (some b)).ι) (by simp only [Category.assoc, T.iso_over, opensLift_ι_assoc, Over.w]) ≫ (T.m₀ hDense).left

lemma iSup_mRDom_eq_top [Smooth X.hom] (L : StrictBirationalGroupLaw X) (hDense : HasFiberwiseDenseSections X) (b : OverSection X) : (⨆ c : OverSection X, mRDom L b c) = ⊤ := by
  refine eq_top_iff.2 fun p _ ↦ Opens.mem_iSup.2 ?_
  let T₀ := (X ⊗ X).left; let t := (X ⊗ X).hom; let s := T₀.fromSpecResidueField p ≫ t; let X_K := pbScheme X s; let πX := pbπX X s; let πXX := pbπXX X s
  let x_pb := T₀.fromSpecResidueField p ≫ prodFst X; let y_pb := T₀.fromSpecResidueField p ≫ prodSnd X
  have hx_pb : x_pb ≫ X.hom = s := by dsimp only [x_pb, s]; rw [Category.assoc, Over.w]
  have hy_pb : y_pb ≫ X.hom = s := by dsimp only [y_pb, s]; rw [Category.assoc, Over.w]
  let x_K := pbSec X x_pb hx_pb; let y_K := pbSec X y_pb hy_pb; let b_K := pbSec X (s ≫ b.1) (by rw [Category.assoc, b.2, Category.comp_id])
  have hx_K : x_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _; have hy_K : y_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _; have hb_K : b_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _
  let Ub := leftMulSrc L s b_K hb_K; let Vb := leftMulTgt L s b_K hb_K; let lb := leftMulIso L s b_K hb_K; let Ux := leftGraph (X := X_K) ⟨x_K, hx_K⟩ ⁻¹ᵁ (πXX ⁻¹ᵁ L.mulDom)
  obtain ⟨v, _, hv⟩ := ((dense_leftGraph_pb s b_K hb_K L.leftXDense_leftShear_target).inter_of_isOpen_left (dense_leftGraph_pb s x_K hx_K L.leftXDense_mulDom) Vb.isOpen).inter_open_nonempty _ isOpen_univ ⟨x_K default, trivial⟩
  let V_c : X_K.left.Opens := Ub.ι ''ᵁ ((lb.hom ≫ Vb.ι) ⁻¹ᵁ Ux)
  have hVc_ne : Nonempty V_c := ⟨⟨Ub.ι (lb.inv ⟨v, hv.1⟩), lb.inv ⟨v, hv.1⟩, by change (lb.inv ≫ lb.hom ≫ Vb.ι) ⟨v, hv.1⟩ ∈ Ux; rw [Iso.inv_hom_id_assoc]; exact hv.2, rfl⟩⟩
  obtain ⟨c, z, hc_mem, hy_mem⟩ := exists_c_z_of_sections L hDense p t y_K hy_K V_c hVc_ne
  refine ⟨c, ?_, transShift_le L none (some c) z ((show (y_K ≫ πX) default = prodSnd X p by rw [pbSec_πX]; dsimp only [y_pb]; rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]) ▸ hy_mem)⟩
  let c_K := pbSec X (T₀.fromSpecResidueField p ≫ t ≫ c.1) (by rw [Category.assoc, Category.assoc, c.2, Category.comp_id])
  have hc_K : c_K ≫ X_K.hom = 𝟙 _ := pbSec_over _ _ _; obtain ⟨u₀, hu₀_Ux, hu₀_eq⟩ := hc_mem
  let c_Ub := opensLift Ub c_K (fun k ↦ by rw [Subsingleton.elim k default]; exact hu₀_eq ▸ u₀.2); have hc_Ub_ι : c_Ub ≫ Ub.ι = c_K := opensLift_ι _ _ _
  have hbc_eq : (c_Ub ≫ Ub.ι ≫ leftGraph (X := X_K) ⟨b_K, hb_K⟩) ≫ πXX = x_pb ≫ X.hom ≫ bcPair b c := by
    rw [← Category.assoc c_Ub, hc_Ub_ι]; apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show leftGraph (X := X_K) ⟨b_K, hb_K⟩ ≫ prodFst X_K = X_K.hom ≫ b_K from pullback.lift_fst _ _ _), Category.assoc, reassoc_of% hc_K, pbSec_πX, Category.assoc, Category.assoc, Category.assoc, show bcPair b c ≫ prodFst X = b.1 from pullback.lift_fst _ _ _, Over.w_assoc]
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show leftGraph (X := X_K) ⟨b_K, hb_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), pbSec_πX, Category.assoc, Category.assoc, Category.assoc, show bcPair b c ≫ prodSnd X = c.1 from pullback.lift_snd _ _ _, Over.w_assoc]
  have hx_bc_mem : x_pb default ∈ bcDom L b c := by change (x_pb ≫ X.hom ≫ bcPair b c) default ∈ L.mulDom; rw [← hbc_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact L.leftShear_le (c_Ub default).2
  let x_bc := opensLift (bcDom L b c) x_pb (fun k ↦ by rw [Subsingleton.elim k default]; exact hx_bc_mem); have hx_bc_ι : x_bc ≫ (bcDom L b c).ι = x_pb := opensLift_ι _ _ _
  have hbc_mul : c_Ub ≫ lb.hom ≫ Vb.ι ≫ πX = x_bc ≫ bcMap L b c := by
    have hr : Set.range ((c_Ub ≫ Ub.ι ≫ leftGraph (X := X_K) ⟨b_K, hb_K⟩) ≫ πXX) ⊆ Set.range L.mulDom.ι := by rintro _ ⟨k, rfl⟩; rw [Scheme.Opens.range_ι, Subsingleton.elim k default, hbc_eq]; exact hx_bc_mem
    rw [leftMulIso_mul L s b_K hb_K c_Ub hr]; dsimp only [bcMap]; rw [← Category.assoc x_bc]; congr 1
    rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, Category.assoc x_bc, opensLift_ι, ← Category.assoc x_bc, hx_bc_ι, hbc_eq]
  have hxbc_eq : (c_Ub ≫ lb.hom ≫ Vb.ι) ≫ leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ πXX = x_bc ≫ xbcPair L b c := by
    have hv_over : c_Ub ≫ lb.hom ≫ Vb.ι ≫ X_K.hom = 𝟙 _ := by rw [leftMulIso_over L s b_K hb_K, ← Category.assoc, hc_Ub_ι, hc_K]
    apply pullback.hom_ext
    · rw [show pullback.fst X.hom X.hom = prodFst X from rfl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pbπXX_fst, reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodFst X_K = X_K.hom ≫ x_K from pullback.lift_fst _ _ _), reassoc_of% hv_over, pbSec_πX, Category.assoc, show xbcPair L b c ≫ prodFst X = (bcDom L b c).ι from pullback.lift_fst _ _ _, hx_bc_ι]
    · rw [show pullback.snd X.hom X.hom = prodSnd X from rfl, Category.assoc, Category.assoc, Category.assoc, Category.assoc, pbπXX_snd, reassoc_of% (show leftGraph (X := X_K) ⟨x_K, hx_K⟩ ≫ prodSnd X_K = 𝟙 _ from pullback.lift_snd _ _ _), Category.assoc, show xbcPair L b c ≫ prodSnd X = bcMap L b c from pullback.lift_snd _ _ _, hbc_mul]
  have hc_Ub_pt : c_Ub default = u₀ := Ub.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hc_Ub_ι]; exact hu₀_eq.symm)
  refine ⟨x_bc default, ?_, by change ((x_bc ≫ (bcDom L b c).ι) default) = prodFst X p; rw [hx_bc_ι]; dsimp only [x_pb]; rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]⟩
  change (x_bc ≫ xbcPair L b c) default ∈ L.mulDom; rw [← hxbc_eq, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hc_Ub_pt]; exact hu₀_Ux

lemma mRChart_agree [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (b c : OverSection X) :
    ∃ (Ω : (X ⊗ X).left.Opens) (hΩU : Ω ≤ mRDom L b c) (hΩD : Ω ≤ prodSnd X ⁻¹ᵁ L.transDom (some b) none),
      Dense ((mRDom L b c).ι ⁻¹ᵁ Ω : (mRDom L b c).toScheme.Opens).carrier ∧ (X ⊗ X).left.homOfLE hΩU ≫ mRChart T hDense b c = (X ⊗ X).left.homOfLE hΩD ≫ mRDiagMap T hDense b := by
  obtain ⟨Wb, hWb_sd, hWb_dom, hWb_lt, hWb_eq⟩ := exists_sDense_trans_some_none T hDense b
  obtain ⟨Wc, hWc_sd, hWc_dom, hWc_lt, hWc_eq⟩ := exists_sDense_trans_none_some T hDense c
  let B₀ := Wb ⊓ Wc; let P := prodOpens X (mRFstDom L b c) B₀; have hP_le : P ≤ mRDom L b c := fun _ hp ↦ ⟨hp.1, hWc_dom hp.2.2⟩; have hP_D : P ≤ prodSnd X ⁻¹ᵁ L.transDom (some b) none := fun _ hp ↦ hWb_dom hp.2.1
  let p₁ := opensLift (mRFstDom L b c) (P.ι ≫ prodFst X) (fun u ↦ show (P.ι ≫ prodFst X) u ∈ _ from u.2.1); let p₂ := opensLift B₀ (P.ι ≫ prodSnd X) (fun u ↦ show (P.ι ≫ prodSnd X) u ∈ _ from u.2.2)
  have hp₁ : p₁ ≫ (mRFstDom L b c).ι = P.ι ≫ prodFst X := opensLift_ι _ _ _; have hp₂ : p₂ ≫ B₀.ι = P.ι ≫ prodSnd X := opensLift_ι _ _ _
  let φc := X.left.homOfLE ((inf_le_right : B₀ ≤ Wc).trans hWc_dom) ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι
  let φb := X.left.homOfLE ((inf_le_left : B₀ ≤ Wb).trans hWb_dom) ≫ (T.iso (some b) none).hom ≫ (L.transDom none (some b)).ι
  have hφc : φc ≫ X.hom = B₀.ι ≫ X.hom := by dsimp only [φc]; rw [Category.assoc, Category.assoc, T.iso_over, Scheme.homOfLE_ι_assoc]
  have hφb : φb ≫ X.hom = B₀.ι ≫ X.hom := by dsimp only [φb]; rw [Category.assoc, Category.assoc, T.iso_over, Scheme.homOfLE_ι_assoc]
  let fbc := X.left.homOfLE (mRFstDom_le L b c) ≫ bcMap L b c; have hfbc : fbc ≫ X.hom = (mRFstDom L b c).ι ≫ X.hom := by rw [Category.assoc, bcMap_over, Scheme.homOfLE_ι_assoc]
  let ψ₁ : P.toScheme ⟶ (X ⊗ X).left := pullback.lift (p₁ ≫ fbc) (p₂ ≫ φc) (by rw [Category.assoc, hfbc, Category.assoc, hφc, reassoc_of% hp₁, reassoc_of% hp₂, Over.w, Over.w])
  let ψ₂ : P.toScheme ⟶ (X ⊗ X).left := pullback.lift (p₁ ≫ xbcMap L b c) (p₂ ≫ φc) (by rw [Category.assoc, xbcMap_over, Category.assoc, hφc, reassoc_of% hp₁, reassoc_of% hp₂, Over.w, Over.w])
  let ψ₃ : P.toScheme ⟶ (X ⊗ X).left := pullback.lift (p₁ ≫ (mRFstDom L b c).ι) (p₂ ≫ φb) (by rw [Category.assoc, Category.assoc, hφb, ← Category.assoc p₁, hp₁, reassoc_of% hp₂, Category.assoc, Over.w, Over.w])
  have hΩ₁ := isSDense_prodOpens_preimage fbc hfbc φc hφc L.leftXDense_mulDom ψ₁ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hΩ₂ := isSDense_prodOpens_preimage (xbcMap L b c) (xbcMap_over L b c) φc hφc L.leftXDense_mulDom ψ₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hΩ₃ := isSDense_prodOpens_preimage (mRFstDom L b c).ι rfl φb hφb L.leftXDense_mulDom ψ₃ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  let ΩP := (ψ₁ ⁻¹ᵁ L.mulDom) ⊓ (ψ₂ ⁻¹ᵁ L.mulDom) ⊓ (ψ₃ ⁻¹ᵁ L.mulDom); let Ω := P.ι ''ᵁ ΩP; have hΩP_le : Ω ≤ P := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  have hΩ_dense : Dense ((mRDom L b c).ι ⁻¹ᵁ Ω : (mRDom L b c).toScheme.Opens).carrier := by
    have : UniversallyOpen (prodSnd X) := inferInstanceAs (UniversallyOpen (pullback.snd X.hom X.hom))
    have hP_d : Dense ((X ⊗ X).left.homOfLE hP_le).opensRange.carrier := by
      have heq : ((X ⊗ X).left.homOfLE hP_le).opensRange = (mRDom L b c).ι ⁻¹ᵁ (prodSnd X ⁻¹ᵁ B₀) := by
        ext p; refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hp ↦ ⟨⟨p.1, p.2.1, hp⟩, (mRDom L b c).ι.isOpenEmbedding.injective (by change ((X ⊗ X).left.homOfLE hP_le ≫ (mRDom L b c).ι) _ = _; rw [Scheme.homOfLE_ι]; rfl)⟩⟩
        rw [← hq]; change prodSnd X (((X ⊗ X).left.homOfLE hP_le ≫ (mRDom L b c).ι) q) ∈ B₀; rw [Scheme.homOfLE_ι]; exact q.2.2
      rw [heq]; exact dense_preimage_le ((hWb_sd.inf hWc_sd).preimage_of_universallyOpen (Over.w (snd X X))).dense
    have hΩ_eq : ((mRDom L b c).ι ⁻¹ᵁ Ω : (mRDom L b c).toScheme.Opens) = (X ⊗ X).left.homOfLE hP_le ''ᵁ ΩP := by
      ext p; refine ⟨fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, (mRDom L b c).ι.isOpenEmbedding.injective (by change ((X ⊗ X).left.homOfLE hP_le ≫ (mRDom L b c).ι) q = _; rw [Scheme.homOfLE_ι]; exact hqp)⟩,
        fun ⟨q, hq, hqp⟩ ↦ ⟨q, hq, by rw [← hqp]; change P.ι q = ((X ⊗ X).left.homOfLE hP_le ≫ (mRDom L b c).ι) q; rw [Scheme.homOfLE_ι]⟩⟩
    rw [hΩ_eq]; exact dense_image_of_openImmersion ((X ⊗ X).left.homOfLE hP_le) hP_d ((hΩ₁.inf hΩ₂).inf hΩ₃).dense
  refine ⟨Ω, hΩP_le.trans hP_le, hΩP_le.trans hP_D, hΩ_dense, ?_⟩
  let q := (X ⊗ X).left.homOfLE hΩP_le; have hq_pt (w : Ω.toScheme) : q w ∈ ΩP := by obtain ⟨u, hu, huw⟩ := w.2; exact (P.ι.isOpenEmbedding.injective (by change (q ≫ P.ι) w = _; rw [Scheme.homOfLE_ι]; exact huw.symm) ▸ hu)
  let x_s := Ω.ι ≫ prodFst X; let t := Ω.ι ≫ (X ⊗ X).hom; let b_s := t ≫ b.1; let c_s := t ≫ c.1; let bc_s := q ≫ p₁ ≫ fbc; let yc_s := q ≫ p₂ ≫ φc
  have hx : x_s ≫ X.hom = t := (by simp only [x_s, t, Category.assoc, Over.w]); have hb : b_s ≫ X.hom = t := (by simp only [b_s, Category.assoc, b.2, Category.comp_id]); have hc : c_s ≫ X.hom = t := (by simp only [c_s, Category.assoc, c.2, Category.comp_id])
  have hbc : bc_s ≫ X.hom = t := by dsimp only [bc_s, t]; rw [Category.assoc, Category.assoc, hfbc, ← Category.assoc p₁, hp₁, ← Category.assoc q, Scheme.homOfLE_ι_assoc, Category.assoc, Over.w]
  have hyc : yc_s ≫ X.hom = t := by dsimp only [yc_s, t]; rw [Category.assoc, Category.assoc, hφc, ← Category.assoc p₂, hp₂, ← Category.assoc q, Scheme.homOfLE_ι_assoc, Category.assoc, Over.w]
  let m_bc := q ≫ p₁ ≫ X.left.homOfLE (mRFstDom_le L b c) ≫ opensLift L.mulDom ((bcDom L b c).ι ≫ X.hom ≫ bcPair b c) (fun u ↦ show ((bcDom L b c).ι ≫ X.hom ≫ bcPair b c) u ∈ L.mulDom from u.2)
  have hm_bc : m_bc ≫ L.mulDom.ι = pullback.lift b_s c_s (hb.trans hc.symm) := by
    dsimp only [m_bc]; rw [Category.assoc, Category.assoc, Category.assoc, opensLift_ι, Scheme.homOfLE_ι_assoc, ← Category.assoc p₁, hp₁, ← Category.assoc q, Scheme.homOfLE_ι_assoc]
    apply pullback.hom_ext <;> simp only [Category.assoc, show bcPair b c ≫ pullback.fst X.hom X.hom = b.1 from pullback.lift_fst _ _ _, show bcPair b c ≫ pullback.snd X.hom X.hom = c.1 from pullback.lift_snd _ _ _, pullback.lift_fst, pullback.lift_snd, b_s, c_s, t, Over.w_assoc]
  let m_xbc := q ≫ p₁ ≫ opensLift L.mulDom (X.left.homOfLE (mRFstDom_le L b c) ≫ xbcPair L b c) (fun p ↦ by obtain ⟨u, hu, hup⟩ := p.2; have hu' : X.left.homOfLE (mRFstDom_le L b c) p = u := (bcDom L b c).ι.isOpenEmbedding.injective (by change (X.left.homOfLE (mRFstDom_le L b c) ≫ (bcDom L b c).ι) p = _; rw [Scheme.homOfLE_ι]; exact hup.symm); rw [Scheme.Hom.comp_apply, hu']; exact hu)
  have hm_xbc : m_xbc ≫ L.mulDom.ι = pullback.lift x_s bc_s (hx.trans hbc.symm) := by
    dsimp only [m_xbc]; rw [Category.assoc, Category.assoc, opensLift_ι]; apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Category.assoc, show xbcPair L b c ≫ pullback.fst X.hom X.hom = (bcDom L b c).ι from pullback.lift_fst _ _ _, Scheme.homOfLE_ι, hp₁, ← Category.assoc q, Scheme.homOfLE_ι, pullback.lift_fst]
    · rw [Category.assoc, Category.assoc, Category.assoc, show xbcPair L b c ≫ pullback.snd X.hom X.hom = bcMap L b c from pullback.lift_snd _ _ _, pullback.lift_snd]
  let m₁ := opensLift L.mulDom (q ≫ ψ₁) (fun w ↦ show (q ≫ ψ₁) w ∈ L.mulDom from (hq_pt w).1.1); let m₂ := opensLift L.mulDom (q ≫ ψ₂) (fun w ↦ show (q ≫ ψ₂) w ∈ L.mulDom from (hq_pt w).1.2); let m₃ := opensLift L.mulDom (q ≫ ψ₃) (fun w ↦ show (q ≫ ψ₃) w ∈ L.mulDom from (hq_pt w).2)
  have hm₁ : m₁ ≫ L.mulDom.ι = pullback.lift (m_bc ≫ L.mulHom) yc_s (by rw [Category.assoc, L.mulOver, reassoc_of% hm_bc, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, pullback.lift_fst, hb, hyc]) := by dsimp only [m₁]; rw [opensLift_ι]; apply pullback.hom_ext <;> [rw [Category.assoc, show ψ₁ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, pullback.lift_fst]; rw [Category.assoc, show ψ₁ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, pullback.lift_snd]]; simp only [m_bc, fbc, bcMap, Category.assoc]
  obtain ⟨m_cyc, hm_cyc, hm_cyc_mul⟩ := L.exists_mulDom_leftTransInv c (q ≫ p₂ ≫ X.left.homOfLE ((inf_le_right : B₀ ≤ Wc).trans hWc_lt)) t (by dsimp only [t]; rw [Category.assoc, Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc p₂, hp₂, ← Category.assoc q, Scheme.homOfLE_ι_assoc, Category.assoc, Over.w])
  obtain ⟨m_by, hm_by, hm_by_mul⟩ := L.exists_mulDom_leftTrans b (q ≫ p₂ ≫ X.left.homOfLE ((inf_le_left : B₀ ≤ Wb).trans hWb_lt)) t (by dsimp only [t]; rw [Category.assoc, Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc p₂, hp₂, ← Category.assoc q, Scheme.homOfLE_ι_assoc, Category.assoc, Over.w])
  have hm_cyc' : m_cyc ≫ L.mulDom.ι = pullback.lift c_s yc_s (hc.trans hyc.symm) := by rw [hm_cyc]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; (rw [pullback.lift_snd, pullback.lift_snd]; dsimp only [yc_s, φc]; rw [Category.assoc, Category.assoc, ← Scheme.homOfLE_homOfLE_assoc _ (inf_le_right : B₀ ≤ Wc) hWc_dom, hWc_eq, Scheme.homOfLE_homOfLE_assoc])]
  have hm_by' : m_by ≫ L.mulDom.ι = pullback.lift b_s (m_cyc ≫ L.mulHom) (by rw [hb, Category.assoc, L.mulOver, reassoc_of% hm_cyc', ← Over.w (fst X X), Over.fst_left, ← Category.assoc, pullback.lift_fst, hc]) := by rw [hm_by]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, hm_cyc_mul, Category.assoc, Category.assoc, Scheme.homOfLE_ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]]
  have h1 := L.assoc_open_mul_eq b_s c_s yc_s hb hc hyc m_bc m₁ m_cyc m_by hm_bc hm₁ hm_cyc' hm_by'
  have hm₂ : m₂ ≫ L.mulDom.ι = pullback.lift (m_xbc ≫ L.mulHom) yc_s (by rw [Category.assoc, L.mulOver, reassoc_of% hm_xbc, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, pullback.lift_fst, hx, hyc]) := by dsimp only [m₂]; rw [opensLift_ι]; apply pullback.hom_ext <;> [rw [Category.assoc, show ψ₂ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, pullback.lift_fst]; rw [Category.assoc, show ψ₂ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, pullback.lift_snd]]; simp only [m_xbc, xbcMap, Category.assoc]
  have hm₁_over : (m₁ ≫ L.mulHom) ≫ X.hom = t := calc (m₁ ≫ L.mulHom) ≫ X.hom = (m₁ ≫ L.mulDom.ι) ≫ (X ⊗ X).hom := by rw [Category.assoc, L.mulOver, ← Category.assoc]
    _ = (pullback.lift (m_bc ≫ L.mulHom) yc_s _) ≫ prodSnd X ≫ X.hom := by rw [hm₁, Over.w (snd X X)]
    _ = t := by rw [← Category.assoc, show pullback.lift (m_bc ≫ L.mulHom) yc_s _ ≫ prodSnd X = yc_s from pullback.lift_snd _ _ _, hyc]
  have hm₃ : m₃ ≫ L.mulDom.ι = pullback.lift x_s (m₁ ≫ L.mulHom) (hx.trans hm₁_over.symm) := by
    dsimp only [m₃]; rw [opensLift_ι]; apply pullback.hom_ext
    · rw [Category.assoc, show ψ₃ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, pullback.lift_fst, hp₁, ← Category.assoc, Scheme.homOfLE_ι]
    · rw [Category.assoc, show ψ₃ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, pullback.lift_snd, h1, hm_by_mul]; dsimp only [φb]; rw [Category.assoc, Category.assoc, ← Scheme.homOfLE_homOfLE_assoc _ (inf_le_left : B₀ ≤ Wb) hWb_dom, hWb_eq, Scheme.homOfLE_homOfLE_assoc]
  have h2 := L.assoc_open_mul_eq x_s bc_s yc_s hx hbc hyc m_xbc m₂ m₁ m₃ hm_xbc hm₂ (by simpa only [bc_s, m_bc, fbc, bcMap, Category.assoc] using hm₁) hm₃
  have hL : (X ⊗ X).left.homOfLE (hΩP_le.trans hP_le) ≫ mRChart T hDense b c = m₂ ≫ L.mulDom.ι ≫ (T.m₀ hDense).left := by
    dsimp only [m₂, mRChart]; rw [opensLift_ι_assoc, ← Category.assoc]; congr 1; apply pullback.hom_ext
    · rw [Category.assoc, show pullback.lift _ _ _ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, Category.assoc, show ψ₂ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, ← Category.assoc, ← Category.assoc]; congr 1; rw [← cancel_mono (mRFstDom L b c).ι, Category.assoc, opensLift_ι, Category.assoc, hp₁, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
    · rw [Category.assoc, show pullback.lift _ _ _ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, Category.assoc, show ψ₂ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _]; simp only [φc, ← Category.assoc]; congr 1; congr 1; rw [← cancel_mono (L.transDom none (some c)).ι, Category.assoc, opensLift_ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, hp₂, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  have hR : (X ⊗ X).left.homOfLE (hΩP_le.trans hP_D) ≫ mRDiagMap T hDense b = m₃ ≫ L.mulDom.ι ≫ (T.m₀ hDense).left := by
    dsimp only [m₃, mRDiagMap]; rw [opensLift_ι_assoc, ← Category.assoc]; congr 1; apply pullback.hom_ext
    · rw [Category.assoc, show pullback.lift _ _ _ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, Category.assoc, show ψ₃ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, ← Category.assoc, hp₁, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc]
    · rw [Category.assoc, show pullback.lift _ _ _ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, Category.assoc, show ψ₃ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _]; simp only [φb, ← Category.assoc]; congr 1; congr 1; rw [← cancel_mono (L.transDom (some b) none).ι, Category.assoc, opensLift_ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, hp₂, Scheme.homOfLE_ι_assoc, Scheme.homOfLE_ι_assoc]
  rw [hL, hR, T.mulDom_m₀ hDense, ← Category.assoc, ← Category.assoc, h2]

def mRChartGlued [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (b : OverSection X) :=
  have := isReduced_prod (X := X)
  glueOverOfDenseAgree (fun c ↦ mRDom L b c) (iSup_mRDom_eq_top L hDense b) (fun c ↦ mRChart T hDense b c)
    (fun c ↦ by dsimp only [mRChart]; rw [Category.assoc, Over.w, ← Over.w (fst X X), ← Category.assoc, show pullback.lift _ _ _ ≫ (fst X X).left = _ from pullback.lift_fst _ _ _, Category.assoc, xbcMap_over, opensLift_ι_assoc, Category.assoc, Over.w])
    (prodSnd X ⁻¹ᵁ L.transDom (some b) none) (mRDiagMap T hDense b)
    (by dsimp only [mRDiagMap]; rw [Category.assoc, Over.w, ← Over.w (fst X X), ← Category.assoc, show pullback.lift _ _ _ ≫ (fst X X).left = _ from pullback.lift_fst _ _ _, Category.assoc, Over.w])
    (fun c ↦ mRChart_agree T hDense b c)

def mRData [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    { m : X ⊗ T.gluedOver ⟶ T.gluedOver // (∀ β, (𝟙 X ⊗ₘ T.chartι β) ≫ m = match β with | none => T.m₀ hDense | some b => (mRChartGlued T hDense b).1) ∧ (𝟙 X ⊗ₘ T.chartι none) ≫ m = T.m₀ hDense } :=
  have : IsReduced (X ⊗ T.gluedOver).left := isReduced_overTensor; have : ∀ β, IsOpenImmersion (𝟙 X ⊗ₘ T.chartι β).left := fun _ ↦ by rw [Over.tensorHom_left]; infer_instance
  glueOnOpenRangeCover (fun β ↦ 𝟙 X ⊗ₘ T.chartι β) (fun p ↦ by obtain ⟨β, y, hy⟩ := T.glueData.ι_jointly_surjective (pullback.snd X.hom T.gluedOver.hom p); exact ⟨β, by rw [Over.tensorHom_left, Scheme.Pullback.range_map]; exact ⟨⟨_, rfl⟩, ⟨y, hy⟩⟩⟩)
    (fun | none => T.m₀ hDense | some b => (mRChartGlued T hDense b).1) (fun b ↦ by
    have : UniversallyOpen (prodSnd X) := inferInstanceAs (UniversallyOpen (pullback.snd X.hom X.hom)); let Db := prodSnd X ⁻¹ᵁ L.transDom (some b) none
    let ψ : Db.toScheme ⟶ (X ⊗ X).left := pullback.lift (Db.ι ≫ prodFst X) (opensLift (L.transDom (some b) none) (Db.ι ≫ prodSnd X) (fun u ↦ show (Db.ι ≫ prodSnd X) u ∈ _ from u.2) ≫ (T.iso (some b) none).hom ≫ (L.transDom none (some b)).ι) (by simp only [Category.assoc, T.iso_over, opensLift_ι_assoc, Over.w])
    refine ⟨X ⊗ X, 𝟙 (X ⊗ X), inferInstance, by convert dense_univ; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩, Db, ((L.isSDense_transDom hDense (some b) none).preimage_of_universallyOpen (Over.w (snd X X))).dense, ψ, ?_, ?_⟩
    · rw [Category.id_comp]; apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Over.tensorHom_left_fst, Over.tensorHom_left_fst, Over.id_left, Category.comp_id]; dsimp only [ψ]; rw [pullback.lift_fst]; rfl
      · rw [Category.assoc, Category.assoc, Over.tensorHom_left_snd, Over.tensorHom_left_snd]; dsimp only [ψ]; rw [pullback.lift_snd_assoc, Category.assoc, Category.assoc, ← T.trans_chartι (some b) none, opensLift_ι_assoc]; rfl
    · rw [Category.id_comp]; exact (mRChartGlued T hDense b).2.2)

/-- The right-glued multiplication `X ×_S G ⟶ G` over `S`. -/
def mR [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : X ⊗ T.gluedOver ⟶ T.gluedOver := (T.mRData hDense).1

@[reassoc] theorem chartι_none_mR [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    (𝟙 X ⊗ₘ T.chartι none) ≫ T.mR hDense = T.m₀ hDense := (T.mRData hDense).2.2

/-! ### 2. Global multiplication `gluedMul` and associativity -/

/-- Left translation by an `S`-section `a : OverSection X` on `T.gluedOver`. -/
def leftMulSec [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a : OverSection X) : T.gluedOver ⟶ T.gluedOver :=
  lift (Over.homMk (T.gluedOver.hom ≫ a.1) (by rw [Category.assoc, a.2, Category.comp_id])) (𝟙 T.gluedOver) ≫ T.mR hDense

@[reassoc] lemma chartι_none_leftMulSec [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a : OverSection X) :
    T.chartι none ≫ T.leftMulSec hDense a = T.chartι (some a) := by
  let secA : T.gluedOver ⟶ X := Over.homMk (T.gluedOver.hom ≫ a.1) (by rw [Category.assoc, a.2, Category.comp_id])
  let lg : X ⟶ X ⊗ X := Over.homMk (leftGraph a) (by rw [← Over.w (snd X X), reassoc_of% (show leftGraph a ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _)])
  have hlg : T.chartι none ≫ lift secA (𝟙 T.gluedOver) = lg ≫ (𝟙 X ⊗ₘ T.chartι none) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc (T.chartι none), lift_fst, Category.assoc lg, tensorHom_fst, Category.comp_id]; ext1; simp only [Over.comp_left, secA, Over.homMk_left, T.chartι_left_hom_assoc, lg, Over.fst_left, leftGraph, pullback.lift_fst]
    · rw [Category.assoc (T.chartι none), lift_snd, Category.comp_id, Category.assoc lg, tensorHom_snd]; ext1; simp only [Over.comp_left, lg, Over.homMk_left, Over.snd_left, leftGraph, pullback.lift_snd_assoc, Category.id_comp]
  rw [leftMulSec, ← Category.assoc, hlg, Category.assoc, T.chartι_none_mR hDense]; ext1; exact T.leftGraph_m₀ hDense a

def gluedMulData [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    { m : T.gluedOver ⊗ T.gluedOver ⟶ T.gluedOver // (∀ α, (T.chartι α ⊗ₘ 𝟙 T.gluedOver) ≫ m = match α with | none => T.mR hDense | some a => T.mR hDense ≫ T.leftMulSec hDense a) ∧ (T.chartι none ⊗ₘ 𝟙 T.gluedOver) ≫ m = T.mR hDense } :=
  have : IsReduced (T.gluedOver ⊗ T.gluedOver).left := isReduced_overTensor; have : ∀ α, IsOpenImmersion (T.chartι α ⊗ₘ 𝟙 T.gluedOver).left := fun _ ↦ by rw [Over.tensorHom_left]; infer_instance
  glueOnOpenRangeCover (fun α ↦ T.chartι α ⊗ₘ 𝟙 T.gluedOver) (fun p ↦ by obtain ⟨α, x, hx⟩ := T.glueData.ι_jointly_surjective (pullback.fst T.gluedOver.hom T.gluedOver.hom p); exact ⟨α, by rw [Over.tensorHom_left, Scheme.Pullback.range_map]; exact ⟨⟨x, hx⟩, ⟨_, rfl⟩⟩⟩)
    (fun | none => T.mR hDense | some a => T.mR hDense ≫ T.leftMulSec hDense a) (fun a ↦ by
    obtain ⟨Wa, hWa_sd, hWa_dom, hWa_lt, hWa_eq⟩ := exists_sDense_trans_some_none T hDense a
    let φa := X.left.homOfLE hWa_dom ≫ (T.iso (some a) none).hom ≫ (L.transDom none (some a)).ι; have hφa : φa ≫ X.hom = Wa.ι ≫ X.hom := by dsimp only [φa]; rw [Category.assoc, Category.assoc, T.iso_over, Scheme.homOfLE_ι_assoc]
    let P := prodOpens X Wa ⊤; have hP_sd := isSDense_prodOpens X hWa_sd (IsSDense.top X.hom)
    let p₁ := opensLift Wa (P.ι ≫ prodFst X) (fun u ↦ show (P.ι ≫ prodFst X) u ∈ _ from u.2.1); let p₂ := opensLift ⊤ (P.ι ≫ prodSnd X) (fun _ ↦ trivial)
    have hp₁ : p₁ ≫ Wa.ι = P.ι ≫ prodFst X := opensLift_ι _ _ _; have hp₂ : p₂ ≫ (⊤ : X.left.Opens).ι = P.ι ≫ prodSnd X := opensLift_ι _ _ _
    let ψ : P.toScheme ⟶ (X ⊗ X).left := pullback.lift (p₁ ≫ φa) (p₂ ≫ (⊤ : X.left.Opens).ι) (by rw [Category.assoc, hφa, reassoc_of% hp₁, hp₂, Category.assoc, Over.w, Over.w])
    have hψ_sd := isSDense_prodOpens_preimage φa hφa (⊤ : X.left.Opens).ι rfl L.leftXDense_mulDom ψ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    let lsWa : (X ⊗ X).left.Opens := L.leftShear.source.ι ''ᵁ ((L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X) ⁻¹ᵁ Wa)
    have hlsWa_sd : IsSDense (X ⊗ X).hom lsWa := L.leftShear.sDense_source.image_of_isSDense (by
      have : UniversallyOpen (L.leftShear.iso.hom ≫ L.leftShear.target.ι) := inferInstance; have : UniversallyOpen (prodSnd X) := inferInstanceAs (UniversallyOpen (pullback.snd X.hom X.hom))
      have : UniversallyOpen (L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X) := by rw [← Category.assoc]; infer_instance
      exact hWa_sd.preimage_of_universallyOpen (by rw [Category.assoc, Category.assoc, Over.w (snd X X), L.leftShear.over]))
    let Ω₀ := P ⊓ (P.ι ''ᵁ (ψ ⁻¹ᵁ L.mulDom)) ⊓ lsWa; have hΩ₀_P : Ω₀ ≤ P := fun _ h ↦ h.1.1; have hΩ₀_ls : Ω₀ ≤ L.leftShear.source := fun _ h ↦ let ⟨u, _, hu⟩ := h.2; hu ▸ u.2
    have : IsOpenImmersion (𝟙 X ⊗ₘ T.chartι none).left := by rw [Over.tensorHom_left]; infer_instance
    refine ⟨X ⊗ X, 𝟙 X ⊗ₘ T.chartι none, inferInstance, (isSDense_opensRange_tensor (𝟙 X) (T.chartι none) (by convert IsSDense.top X.hom; ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩) (T.isSDense_chartι_opensRange hDense none)).dense,
      Ω₀, ((hP_sd.inf (hP_sd.image_of_isSDense hψ_sd)).inf hlsWa_sd).dense, (X ⊗ X).left.homOfLE hΩ₀_P ≫ ψ ≫ (𝟙 X ⊗ₘ T.chartι none).left, ?_, ?_⟩
    · rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, Category.assoc, Category.assoc, ← Over.comp_left, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]; apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.assoc, Over.tensorHom_left_fst, Over.tensorHom_left_fst]; dsimp only [ψ, φa]; simp only [Category.assoc, pullback.lift_fst_assoc, ← T.trans_chartι (some a) none, Scheme.homOfLE_ι_assoc, reassoc_of% hp₁]; rfl
      · rw [Category.assoc, Category.assoc, Category.assoc, Over.tensorHom_left_snd, Over.tensorHom_left_snd]; dsimp only [ψ]; simp only [Category.assoc, pullback.lift_snd_assoc, reassoc_of% hp₂, Scheme.homOfLE_ι_assoc]; rfl
    · simp only [Category.assoc, ← Category.assoc (𝟙 X ⊗ₘ T.chartι none), T.chartι_none_mR hDense, Over.comp_left]
      let x_s := Ω₀.ι ≫ prodFst X; let y_s := Ω₀.ι ≫ prodSnd X; let t := Ω₀.ι ≫ (X ⊗ X).hom; let a_s := t ≫ a.1
      have hx : x_s ≫ X.hom = t := (by simp only [x_s, t, Category.assoc, Over.w]); have hy : y_s ≫ X.hom = t := (by simp only [y_s, t, Category.assoc, Over.w]); have ha : a_s ≫ X.hom = t := (by simp only [a_s, Category.assoc, a.2, Category.comp_id])
      let m_xy := (X ⊗ X).left.homOfLE (hΩ₀_ls.trans L.leftShear_le); have hm_xy : m_xy ≫ L.mulDom.ι = pullback.lift x_s y_s (hx.trans hy.symm) := by rw [Scheme.homOfLE_ι]; apply pullback.hom_ext <;> simp [x_s, y_s, prodFst, prodSnd]
      let m_ax_y := opensLift L.mulDom ((X ⊗ X).left.homOfLE hΩ₀_P ≫ ψ) (fun w ↦ by obtain ⟨u, hu, huw⟩ := w.2.1.2; have hqu : (X ⊗ X).left.homOfLE hΩ₀_P w = u := P.ι.isOpenEmbedding.injective (by change ((X ⊗ X).left.homOfLE hΩ₀_P ≫ P.ι) w = _; rw [Scheme.homOfLE_ι]; exact huw.symm); rw [Scheme.Hom.comp_apply, hqu]; exact hu)
      obtain ⟨m_ax, hm_ax, hm_ax_mul⟩ := L.exists_mulDom_leftTrans a ((X ⊗ X).left.homOfLE hΩ₀_P ≫ p₁ ≫ X.left.homOfLE hWa_lt) t (by dsimp only [t]; rw [Category.assoc, Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc p₁, hp₁, Category.assoc, Over.w, Scheme.homOfLE_ι_assoc])
      have hxy_Wa : ∀ w : Ω₀.toScheme, (m_xy ≫ L.mulHom) w ∈ Wa := fun w ↦ by obtain ⟨u, hu, huw⟩ := w.2.2; have hqu : (X ⊗ X).left.homOfLE hΩ₀_ls w = u := L.leftShear.source.ι.isOpenEmbedding.injective (by change ((X ⊗ X).left.homOfLE hΩ₀_ls ≫ L.leftShear.source.ι) w = _; rw [Scheme.homOfLE_ι]; exact huw.symm); rw [show m_xy ≫ L.mulHom = (X ⊗ X).left.homOfLE hΩ₀_ls ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X by rw [L.leftShear_snd, Scheme.homOfLE_homOfLE_assoc], Scheme.Hom.comp_apply, hqu]; exact hu
      let xy_Wa := opensLift Wa (m_xy ≫ L.mulHom) hxy_Wa; obtain ⟨m_a_xy, hm_a_xy, hm_a_xy_mul⟩ := L.exists_mulDom_leftTrans a (xy_Wa ≫ X.left.homOfLE hWa_lt) t (by rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc xy_Wa, opensLift_ι, Category.assoc, L.mulOver, Scheme.homOfLE_ι_assoc])
      have hm_ax' : m_ax ≫ L.mulDom.ι = pullback.lift a_s x_s (ha.trans hx.symm) := by rw [hm_ax]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, Category.assoc, Scheme.homOfLE_ι, hp₁, ← Category.assoc, Scheme.homOfLE_ι]]
      have hm_ax_y' : m_ax_y ≫ L.mulDom.ι = pullback.lift (m_ax ≫ L.mulHom) y_s (by rw [Category.assoc, L.mulOver, reassoc_of% hm_ax', ← Over.w (fst X X), Over.fst_left, ← Category.assoc, pullback.lift_fst, ha, hy]) := by
        dsimp only [m_ax_y]; rw [opensLift_ι]; apply pullback.hom_ext
        · rw [Category.assoc, show ψ ≫ pullback.fst X.hom X.hom = _ from pullback.lift_fst _ _ _, pullback.lift_fst, hm_ax_mul]; simp only [φa, Category.assoc, ← hWa_eq]
        · rw [Category.assoc, show ψ ≫ pullback.snd X.hom X.hom = _ from pullback.lift_snd _ _ _, pullback.lift_snd, hp₂, ← Category.assoc, Scheme.homOfLE_ι]
      have hm_a_xy' : m_a_xy ≫ L.mulDom.ι = pullback.lift a_s (m_xy ≫ L.mulHom) (by rw [ha, Category.assoc, L.mulOver, Scheme.homOfLE_ι_assoc]) := by rw [hm_a_xy]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, Scheme.homOfLE_ι, opensLift_ι]]
      have hassoc := L.assoc_open_mul_eq a_s x_s y_s ha hx hy m_ax m_ax_y m_xy m_a_xy hm_ax' hm_ax_y' hm_xy hm_a_xy'
      rw [← Scheme.homOfLE_ι (X := (X ⊗ X).left) (hΩ₀_ls.trans L.leftShear_le), Category.assoc _ L.mulDom.ι, T.mulDom_m₀_assoc hDense,
        ← Over.comp_left (f := T.chartι none) (g := T.leftMulSec hDense a), T.chartι_none_leftMulSec hDense a, show (X ⊗ X).left.homOfLE (hΩ₀_ls.trans L.leftShear_le) = m_xy from rfl,
        ← Category.assoc m_xy L.mulHom, ← opensLift_ι Wa (m_xy ≫ L.mulHom) hxy_Wa, Category.assoc xy_Wa, ← Scheme.homOfLE_ι (X := X.left) hWa_dom,
        Category.assoc _ (L.transDom (some a) none).ι, T.trans_chartι (some a) none, ← Category.assoc (X.left.homOfLE hWa_dom), ← Category.assoc _ (L.transDom none (some a)).ι, Category.assoc (X.left.homOfLE hWa_dom), hWa_eq,
        Category.assoc, Category.assoc, ← reassoc_of% hm_a_xy_mul, ← reassoc_of% hassoc, ← T.mulDom_m₀ hDense, ← Category.assoc m_ax_y,
        show m_ax_y ≫ L.mulDom.ι = (X ⊗ X).left.homOfLE hΩ₀_P ≫ ψ from opensLift_ι _ _ _, Category.assoc, ← Over.comp_left (f := 𝟙 X ⊗ₘ T.chartι none) (g := T.mR hDense), T.chartι_none_mR hDense])

/-- The global multiplication morphism `G ×_S G ⟶ G` over `S`. -/
def gluedMul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : T.gluedOver ⊗ T.gluedOver ⟶ T.gluedOver := (T.gluedMulData hDense).1
@[reassoc] theorem chartι_none_left_gluedMul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : (T.chartι none ⊗ₘ 𝟙 T.gluedOver) ≫ T.gluedMul hDense = T.mR hDense := (T.gluedMulData hDense).2.2
@[reassoc] theorem chartι_none_gluedMul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : (T.chartι none ⊗ₘ T.chartι none) ≫ T.gluedMul hDense = T.m₀ hDense := by rw [show T.chartι none ⊗ₘ T.chartι none = (𝟙 X ⊗ₘ T.chartι none) ≫ (T.chartι none ⊗ₘ 𝟙 T.gluedOver) by rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id], Category.assoc, T.chartι_none_left_gluedMul hDense, T.chartι_none_mR hDense]
@[reassoc] theorem mulDom_gluedMul [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : L.mulDom.ι ≫ (T.chartι none ⊗ₘ T.chartι none).left ≫ (T.gluedMul hDense).left = L.mulHom ≫ (T.chartι none).left := by rw [← Over.comp_left, T.chartι_none_gluedMul hDense, T.mulDom_m₀ hDense]

theorem gluedMul_assoc [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    (T.gluedMul hDense ⊗ₘ 𝟙 T.gluedOver) ≫ T.gluedMul hDense = (α_ T.gluedOver T.gluedOver T.gluedOver).hom ≫ (𝟙 T.gluedOver ⊗ₘ T.gluedMul hDense) ≫ T.gluedMul hDense := by
  let j := T.chartι none
  have : Smooth (T.gluedOver ⊗ T.gluedOver).hom := by have : Smooth (pullback.fst T.gluedOver.hom T.gluedOver.hom ≫ T.gluedOver.hom) := inferInstance; rwa [← Over.fst_left, Over.w (fst T.gluedOver T.gluedOver)] at this
  have : IsReduced (T.gluedOver ⊗ T.gluedOver).left := isReduced_overTensor; have : IsReduced ((T.gluedOver ⊗ T.gluedOver) ⊗ T.gluedOver).left := isReduced_overTensor
  have : IsOpenImmersion (j ⊗ₘ j).left := by rw [Over.tensorHom_left]; infer_instance
  let j₃ : ((X ⊗ X) ⊗ X) ⟶ ((T.gluedOver ⊗ T.gluedOver) ⊗ T.gluedOver) := (j ⊗ₘ j) ⊗ₘ j; have : IsOpenImmersion j₃.left := by dsimp only [j₃]; rw [Over.tensorHom_left]; infer_instance
  have hj₃_sd : IsSDense ((T.gluedOver ⊗ T.gluedOver) ⊗ T.gluedOver).hom j₃.left.opensRange :=
    isSDense_opensRange_tensor (j ⊗ₘ j) j (isSDense_opensRange_tensor j j (T.isSDense_chartι_opensRange hDense none) (T.isSDense_chartι_opensRange hDense none)) (T.isSDense_chartι_opensRange hDense none)
  ext1; refine ext_of_dense_of_isSeparated ((T.gluedOver ⊗ T.gluedOver) ⊗ T.gluedOver).hom (Over.w _) (Over.w _) (dense_image_of_openImmersion j₃.left hj₃_sd.dense L.sDense_assocDom.dense) ?_
  rw [← cancel_epi (j₃.left.isoImage L.assocDom).hom, Scheme.Hom.isoImage_hom_ι_assoc, Scheme.Hom.isoImage_hom_ι_assoc]
  have hL : L.assocDom.ι ≫ j₃.left ≫ ((T.gluedMul hDense ⊗ₘ 𝟙 T.gluedOver) ≫ T.gluedMul hDense).left =
      IsOpenImmersion.lift L.mulDom.ι (pullback.lift (IsOpenImmersion.lift L.mulDom.ι (L.assocDom.ι ≫ (fst (X ⊗ X) X).left) L.assocLeftIn ≫ L.mulHom) (L.assocDom.ι ≫ (snd (X ⊗ X) X).left) _) L.assocOuterLeftIn ≫ L.mulHom ≫ j.left := by
    have hf : L.assocDom.ι ≫ (j₃ ≫ (T.gluedMul hDense ⊗ₘ 𝟙 T.gluedOver)).left = IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterLeftIn ≫ L.mulDom.ι ≫ (j ⊗ₘ j).left := by
      have h1 : j₃ ≫ (T.gluedMul hDense ⊗ₘ 𝟙 T.gluedOver) = T.m₀ hDense ⊗ₘ j := by dsimp only [j₃]; rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, T.chartι_none_gluedMul hDense]
      rw [h1, IsOpenImmersion.lift_fac_assoc]; apply pullback.hom_ext
      · rw [Category.assoc, Over.tensorHom_left_fst, Category.assoc, Over.tensorHom_left_fst, pullback.lift_fst_assoc, Category.assoc, ← T.mulDom_m₀ hDense, IsOpenImmersion.lift_fac_assoc]; rfl
      · rw [Category.assoc, Over.tensorHom_left_snd, Category.assoc, Over.tensorHom_left_snd, pullback.lift_snd_assoc]; rfl
    rw [Over.comp_left, ← Category.assoc j₃.left, ← Over.comp_left, ← Category.assoc L.assocDom.ι, hf, Category.assoc, Category.assoc, T.mulDom_gluedMul hDense]
  have hR : L.assocDom.ι ≫ j₃.left ≫ ((α_ T.gluedOver T.gluedOver T.gluedOver).hom ≫ (𝟙 T.gluedOver ⊗ₘ T.gluedMul hDense) ≫ T.gluedMul hDense).left =
      IsOpenImmersion.lift L.mulDom.ι (pullback.lift (L.assocDom.ι ≫ (α_ X X X).hom.left ≫ (fst X (X ⊗ X)).left) (IsOpenImmersion.lift L.mulDom.ι (L.assocDom.ι ≫ (α_ X X X).hom.left ≫ (snd X (X ⊗ X)).left) L.assocRightIn ≫ L.mulHom) _) L.assocOuterRightIn ≫ L.mulHom ≫ j.left := by
    have hf : L.assocDom.ι ≫ (j₃ ≫ (α_ T.gluedOver T.gluedOver T.gluedOver).hom ≫ (𝟙 T.gluedOver ⊗ₘ T.gluedMul hDense)).left = IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterRightIn ≫ L.mulDom.ι ≫ (j ⊗ₘ j).left := by
      have hnat : j₃ ≫ (α_ T.gluedOver T.gluedOver T.gluedOver).hom ≫ (𝟙 T.gluedOver ⊗ₘ T.gluedMul hDense) = (α_ X X X).hom ≫ (j ⊗ₘ T.m₀ hDense) := by dsimp only [j₃]; rw [associator_naturality_assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, T.chartι_none_gluedMul hDense]
      rw [hnat, IsOpenImmersion.lift_fac_assoc]; apply pullback.hom_ext
      · rw [Over.comp_left, Category.assoc, Category.assoc, Over.tensorHom_left_fst, Category.assoc, Over.tensorHom_left_fst, pullback.lift_fst_assoc, Category.assoc, Category.assoc]; rfl
      · rw [Over.comp_left, Category.assoc, Category.assoc, Over.tensorHom_left_snd, Category.assoc, Over.tensorHom_left_snd, pullback.lift_snd_assoc, Category.assoc, ← T.mulDom_m₀ hDense, IsOpenImmersion.lift_fac_assoc, Category.assoc, Category.assoc]; rfl
    rw [Over.comp_left, Over.comp_left, ← Category.assoc (α_ T.gluedOver T.gluedOver T.gluedOver).hom.left, ← Category.assoc j₃.left, ← Over.comp_left, ← Over.comp_left, ← Category.assoc L.assocDom.ι, hf, Category.assoc, Category.assoc, T.mulDom_gluedMul hDense]
  rw [hL, hR, ← Category.assoc, ← Category.assoc, L.assoc_eq]

end TransGlueSystem
end Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
