module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupGlue
public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulCharts
import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupMulChartsLeftMul
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Global Multiplication on `X ×_S X` and Quasi-Compactness (BLR §5.2)

Constructs `m₀ : X ⊗ X ⟶ T.gluedOver`, proves `mulDom_m₀` and `leftGraph_m₀`, and deduces
`quasiCompact_gluedOver : QuasiCompact T.gluedOver.hom`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw

def opensLift {A B : Scheme.{u}} (U : B.Opens) (f : A ⟶ B) (hf : ∀ a, f a ∈ U) : A ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι f (by rintro _ ⟨a, rfl⟩; rw [Scheme.Opens.range_ι]; exact hf a)

@[reassoc (attr := simp)]
lemma opensLift_ι {A B : Scheme.{u}} (U : B.Opens) (f : A ⟶ B) (hf : ∀ a, f a ∈ U) :
    opensLift U f hf ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _

variable {S : Scheme.{u}} {X : Over S} (L : StrictBirationalGroupLaw X)

lemma exists_mulDom_leftTrans [Smooth X.hom] (a : OverSection X) {Z : Scheme.{u}}
    (u : Z ⟶ (L.leftTrans a).source.toScheme) (t : Z ⟶ S) (ht : (u ≫ (L.leftTrans a).source.ι) ≫ X.hom = t) :
    ∃ m : Z ⟶ L.mulDom.toScheme, m ≫ L.mulDom.ι = pullback.lift (t ≫ a.1) (u ≫ (L.leftTrans a).source.ι)
      (by rw [Category.assoc, a.2, Category.comp_id, ht]) ∧ m ≫ L.mulHom = u ≫ (L.leftTrans a).iso.hom ≫ (L.leftTrans a).target.ι := by
  obtain ⟨hrL, hmulL⟩ := L.leftTrans_eq_mul a
  refine ⟨u ≫ IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans a).source.ι ≫ leftGraph a) hrL, ?_, by simp only [Category.assoc, ← hmulL]⟩
  rw [Category.assoc, IsOpenImmersion.lift_fac]; apply pullback.hom_ext <;>
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, leftGraph, Category.comp_id]; rw [← Category.assoc, ← Category.assoc, ht]

lemma exists_mulDom_leftTransInv [Smooth X.hom] (a : OverSection X) {Z : Scheme.{u}}
    (v : Z ⟶ (L.leftTrans a).target.toScheme) (t : Z ⟶ S) (ht : (v ≫ (L.leftTrans a).target.ι) ≫ X.hom = t) :
    ∃ m : Z ⟶ L.mulDom.toScheme, m ≫ L.mulDom.ι = pullback.lift (t ≫ a.1) (v ≫ (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι)
      (by have hover : (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι ≫ X.hom = (L.leftTrans a).target.ι ≫ X.hom := (L.leftTrans a).symm.over
          rw [Category.assoc, a.2, Category.comp_id, Category.assoc, Category.assoc, hover, ← Category.assoc, ht]) ∧
      m ≫ L.mulHom = v ≫ (L.leftTrans a).target.ι := by
  have hover : (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι ≫ X.hom = (L.leftTrans a).target.ι ≫ X.hom := (L.leftTrans a).symm.over
  obtain ⟨m, hm₁, hm₂⟩ := L.exists_mulDom_leftTrans a (v ≫ (L.leftTrans a).iso.inv) t (by rw [Category.assoc, Category.assoc, hover, ← Category.assoc, ht])
  exact ⟨m, by simpa only [Category.assoc] using hm₁, by simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hm₂⟩

namespace TransGlueSystem

variable {L}

/-! ### 0. Shared helpers -/

lemma isReduced_prod [Smooth X.hom] [IsReduced X.left] : IsReduced (X ⊗ X).left :=
  (pullback.fst X.hom X.hom).isReduced_of_smooth

lemma ext_of_dense_of_isSeparated {Z : Scheme.{u}} {Y : Over S} [IsReduced Z] [IsSeparated Y.hom]
    (t : Z ⟶ S) {f g : Z ⟶ Y.left} (hf : f ≫ Y.hom = t) (hg : g ≫ Y.hom = t)
    {U : Z.Opens} (hU : Dense U.carrier) (hfg : U.ι ≫ f = U.ι ≫ g) : f = g :=
  have : IsDominant U.ι := ⟨by simpa [DenseRange, Scheme.Opens.range_ι] using hU⟩
  ext_of_isDominant_of_isSeparated Y.hom (hf.trans hg.symm) U.ι hfg

lemma dense_preimage_le {Z : Scheme.{u}} {U W : Z.Opens} (hW : Dense W.carrier) :
    Dense (U.ι ⁻¹ᵁ W : U.toScheme.Opens).carrier := by
  rw [dense_iff_inter_open]; intro O hO ⟨p, hpO⟩
  obtain ⟨_, ⟨q, hqO, hqeq⟩, hxW⟩ := hW.inter_open_nonempty _ (U.ι.isOpenEmbedding.isOpenMap _ hO) ⟨U.ι p, p, hpO, rfl⟩
  exact ⟨q, hqO, show U.ι q ∈ W from hqeq ▸ hxW⟩

lemma dense_inter_of_dense_in {Z : Scheme.{u}} {U₁ U₂ W₁ W₂ : Z.Opens}
    (h₁ : Dense (U₁.ι ⁻¹ᵁ W₁ : U₁.toScheme.Opens).carrier) (h₂ : Dense (U₂.ι ⁻¹ᵁ W₂ : U₂.toScheme.Opens).carrier) :
    Dense ((U₁ ⊓ U₂).ι ⁻¹ᵁ (W₁ ⊓ W₂) : (U₁ ⊓ U₂).toScheme.Opens).carrier := by
  rw [dense_iff_inter_open]; intro O hO ⟨p, hpO⟩
  obtain ⟨q₁, ⟨p₁, hp₁O, hp₁eq⟩, hq₁W⟩ := h₁.inter_open_nonempty _
    (((U₁ ⊓ U₂).ι.isOpenEmbedding.isOpenMap _ hO).preimage U₁.ι.continuous) ⟨⟨(U₁ ⊓ U₂).ι p, p.2.1⟩, ⟨p, hpO, rfl⟩⟩
  have hp₁U₂ : U₁.ι q₁ ∈ U₂ := (show (U₁ ⊓ U₂).ι p₁ = U₁.ι q₁ from hp₁eq) ▸ p₁.2.2
  obtain ⟨q₂, ⟨⟨p₂, hp₂O, hp₂eq⟩, hp₂W₁⟩, hq₂W₂⟩ := h₂.inter_open_nonempty _
    ((((U₁ ⊓ U₂).ι.isOpenEmbedding.isOpenMap _ hO).inter W₁.isOpen).preimage U₂.ι.continuous) ⟨⟨U₁.ι q₁, hp₁U₂⟩, ⟨p₁, hp₁O, hp₁eq⟩, hq₁W⟩
  let q₂' : (U₁ ⊓ U₂).toScheme := ⟨U₂.ι q₂, (show (U₁ ⊓ U₂).ι p₂ = U₂.ι q₂ from hp₂eq) ▸ p₂.2.1, q₂.2⟩
  exact ⟨q₂', (U₁ ⊓ U₂).ι.isOpenEmbedding.injective (show (U₁ ⊓ U₂).ι q₂' = _ from hp₂eq.symm) ▸ hp₂O, hp₂W₁, hq₂W₂⟩

lemma dense_preimage_of_dense_in {Z : Scheme.{u}} {U D Ω : Z.Opens} (hΩd : Dense (U.ι ⁻¹ᵁ Ω : U.toScheme.Opens).carrier) :
    Dense ((D.ι ⁻¹ᵁ U).ι ⁻¹ᵁ (D.ι ⁻¹ᵁ Ω) : (D.ι ⁻¹ᵁ U).toScheme.Opens).carrier := by
  rw [dense_iff_inter_open]; intro O hO ⟨p, hpO⟩; let ιi := (D.ι ⁻¹ᵁ U).ι ≫ D.ι
  obtain ⟨q, ⟨p', hp'O, hp'eq⟩, hqΩ⟩ := hΩd.inter_open_nonempty _ ((ιi.isOpenEmbedding.isOpenMap _ hO).preimage U.ι.continuous) ⟨⟨ιi p, p.2⟩, p, hpO, rfl⟩
  exact ⟨p', hp'O, show ιi p' ∈ Ω from hp'eq ▸ hqΩ⟩

def glueOverOfDenseAgree {Z Y : Over S} [IsReduced Z.left] [IsSeparated Y.hom]
    {ι : Type*} (U : ι → Z.left.Opens) (hU : iSup U = ⊤) (g : ∀ i, (U i).toScheme ⟶ Y.left)
    (hg : ∀ i, g i ≫ Y.hom = (U i).ι ≫ Z.hom) (D : Z.left.Opens) (g₀ : D.toScheme ⟶ Y.left)
    (hg₀ : g₀ ≫ Y.hom = D.ι ≫ Z.hom) (h_agree : ∀ i, ∃ (Ω : Z.left.Opens) (hΩU : Ω ≤ U i) (hΩD : Ω ≤ D),
      Dense ((U i).ι ⁻¹ᵁ Ω : (U i).toScheme.Opens).carrier ∧ Z.left.homOfLE hΩU ≫ g i = Z.left.homOfLE hΩD ≫ g₀) :
    { m : Z ⟶ Y // (∀ i, (U i).ι ≫ m.left = g i) ∧ D.ι ≫ m.left = g₀ } := by
  let 𝒰 : Z.left.OpenCover :=
    { I₀ := ι, X i := (U i).toScheme, f i := (U i).ι
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨fun x ↦ let ⟨i, hi⟩ := Opens.mem_iSup.mp (hU.symm ▸ Opens.mem_top x); ⟨i, ⟨x, hi⟩, rfl⟩, inferInstance⟩ }
  let hom : Z.left ⟶ Y.left := 𝒰.glueMorphisms g fun i j ↦ by
    have hpb := isPullback_opens_inf (U i) (U j)
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc, hpb.isoPullback_hom_snd_assoc]
    obtain ⟨Ω₁, h₁U, h₁D, h₁d, heq₁⟩ := h_agree i; obtain ⟨Ω₂, h₂U, h₂D, h₂d, heq₂⟩ := h_agree j
    have : IsReduced (U i ⊓ U j).toScheme := isReduced_of_isOpenImmersion (U i ⊓ U j).ι
    refine ext_of_dense_of_isSeparated ((U i ⊓ U j).ι ≫ Z.hom) (by rw [Category.assoc, hg, Scheme.homOfLE_ι_assoc])
      (by rw [Category.assoc, hg, Scheme.homOfLE_ι_assoc]) (dense_inter_of_dense_in h₁d h₂d) ?_
    let W₀ := (U i ⊓ U j).ι ⁻¹ᵁ (Ω₁ ⊓ Ω₂); let l₁ := opensLift Ω₁ (W₀.ι ≫ (U i ⊓ U j).ι) (fun u ↦ u.2.1); let l₂ := opensLift Ω₂ (W₀.ι ≫ (U i ⊓ U j).ι) (fun u ↦ u.2.2)
    have hι₁ : W₀.ι ≫ Z.left.homOfLE inf_le_left = l₁ ≫ Z.left.homOfLE h₁U := by rw [← cancel_mono (U i).ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι]; exact (opensLift_ι _ _ _).symm
    have hι₂ : W₀.ι ≫ Z.left.homOfLE inf_le_right = l₂ ≫ Z.left.homOfLE h₂U := by rw [← cancel_mono (U j).ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι]; exact (opensLift_ι _ _ _).symm
    have hD_eq : l₁ ≫ Z.left.homOfLE h₁D = l₂ ≫ Z.left.homOfLE h₂D := by rw [← cancel_mono D.ι, Category.assoc, Scheme.homOfLE_ι, Category.assoc, Scheme.homOfLE_ι]; exact (opensLift_ι _ _ _).trans (opensLift_ι _ _ _).symm
    change (W₀.ι ≫ Z.left.homOfLE inf_le_left) ≫ g i = (W₀.ι ≫ Z.left.homOfLE inf_le_right) ≫ g j
    rw [hι₁, Category.assoc, heq₁, hι₂, Category.assoc, heq₂, ← Category.assoc, hD_eq, Category.assoc]
  have hover : hom ≫ Y.hom = Z.hom := 𝒰.hom_ext _ _ fun i ↦ by dsimp only [hom]; rw [𝒰.ι_glueMorphisms_assoc, hg i]
  have hm_ι (i : ι) : (U i).ι ≫ hom = g i := 𝒰.ι_glueMorphisms _ _ i
  have hm_D : D.ι ≫ hom = g₀ := by
    let 𝒰D : D.toScheme.OpenCover :=
      { I₀ := ι, X i := (D.ι ⁻¹ᵁ U i).toScheme, f i := (D.ι ⁻¹ᵁ U i).ι
        mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨fun x ↦ let ⟨i, hi⟩ := Opens.mem_iSup.mp (show D.ι x ∈ iSup U from hU.symm ▸ Opens.mem_top _); ⟨i, ⟨x, hi⟩, rfl⟩, inferInstance⟩ }
    refine 𝒰D.hom_ext _ _ fun i ↦ ?_; obtain ⟨Ω, hΩU, hΩD, hΩd, heq⟩ := h_agree i
    have : IsReduced (D.ι ⁻¹ᵁ U i).toScheme := isReduced_of_isOpenImmersion ((D.ι ⁻¹ᵁ U i).ι ≫ D.ι)
    let W := (D.ι ⁻¹ᵁ U i).ι ⁻¹ᵁ (D.ι ⁻¹ᵁ Ω); let liftΩ := opensLift Ω (W.ι ≫ (D.ι ⁻¹ᵁ U i).ι ≫ D.ι) (fun u ↦ u.2)
    refine ext_of_dense_of_isSeparated (𝒰D.f i ≫ D.ι ≫ Z.hom) (by dsimp only [𝒰D]; rw [Category.assoc, Category.assoc, hover]) (by dsimp only [𝒰D]; rw [Category.assoc, hg₀]) (dense_preimage_of_dense_in hΩd) ?_
    have h2 : liftΩ ≫ Z.left.homOfLE hΩU ≫ (U i).ι = W.ι ≫ (D.ι ⁻¹ᵁ U i).ι ≫ D.ι := by rw [Scheme.homOfLE_ι]; exact opensLift_ι _ _ _
    have h3 : W.ι ≫ (D.ι ⁻¹ᵁ U i).ι = liftΩ ≫ Z.left.homOfLE hΩD := by rw [← cancel_mono D.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι]; exact (opensLift_ι _ _ _).symm
    dsimp only [𝒰D]; change (W.ι ≫ (D.ι ⁻¹ᵁ U i).ι ≫ D.ι) ≫ hom = W.ι ≫ (D.ι ⁻¹ᵁ U i).ι ≫ g₀
    rw [← h2, Category.assoc liftΩ, Category.assoc (Z.left.homOfLE hΩU), hm_ι, heq, ← Category.assoc liftΩ, ← h3, Category.assoc]
  exact ⟨Over.homMk hom hover, hm_ι, hm_D⟩

lemma openImmersion_prodOpens [Smooth X.hom] {A₁ A₂ : X.left.Opens}
    (f₁ : A₁.toScheme ⟶ X.left) (hf₁ : f₁ ≫ X.hom = A₁.ι ≫ X.hom) [IsOpenImmersion f₁]
    (f₂ : A₂.toScheme ⟶ X.left) (hf₂ : f₂ ≫ X.hom = A₂.ι ≫ X.hom) [IsOpenImmersion f₂]
    (g : (prodOpens X A₁ A₂).toScheme ⟶ (X ⊗ X).left)
    (h₁ : (prodOpens X A₁ A₂).toScheme ⟶ A₁.toScheme) (hh₁ : h₁ ≫ A₁.ι = (prodOpens X A₁ A₂).ι ≫ prodFst X)
    (h₂ : (prodOpens X A₁ A₂).toScheme ⟶ A₂.toScheme) (hh₂ : h₂ ≫ A₂.ι = (prodOpens X A₁ A₂).ι ≫ prodSnd X)
    (hg₁ : g ≫ prodFst X = h₁ ≫ f₁) (hg₂ : g ≫ prodSnd X = h₂ ≫ f₂) : IsOpenImmersion g := by
  let B₁ := Over.mk (A₁.ι ≫ X.hom); let B₂ := Over.mk (A₂.ι ≫ X.hom); let b₁ : B₁ ⟶ X := Over.homMk f₁ hf₁; let b₂ : B₂ ⟶ X := Over.homMk f₂ hf₂
  have hpb_c : pullback.fst B₁.hom B₂.hom ≫ A₁.ι ≫ X.hom = pullback.snd B₁.hom B₂.hom ≫ A₂.ι ≫ X.hom := pullback.condition (f := B₁.hom) (g := B₂.hom)
  let pb : (B₁ ⊗ B₂).left ⟶ (X ⊗ X).left := pullback.lift (pullback.fst B₁.hom B₂.hom ≫ A₁.ι) (pullback.snd B₁.hom B₂.hom ≫ A₂.ι) (by simpa only [Category.assoc] using hpb_c)
  let invpb := opensLift (prodOpens X A₁ A₂) pb (fun p ↦ ⟨by change prodFst X (pb p) ∈ A₁; rw [← Scheme.Hom.comp_apply, show pb ≫ prodFst X = pullback.fst B₁.hom B₂.hom ≫ A₁.ι from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]; exact (pullback.fst B₁.hom B₂.hom p).2,
    by change prodSnd X (pb p) ∈ A₂; rw [← Scheme.Hom.comp_apply, show pb ≫ prodSnd X = pullback.snd B₁.hom B₂.hom ≫ A₂.ι from pullback.lift_snd _ _ _, Scheme.Hom.comp_apply]; exact (pullback.snd B₁.hom B₂.hom p).2⟩)
  have hinvpb : invpb ≫ (prodOpens X A₁ A₂).ι = pb := opensLift_ι _ _ _
  have hw : h₁ ≫ B₁.hom = h₂ ≫ B₂.hom := by change h₁ ≫ A₁.ι ≫ X.hom = h₂ ≫ A₂.ι ≫ X.hom; rw [← Category.assoc h₁, hh₁, ← Category.assoc h₂, hh₂, Category.assoc, Category.assoc, prodFst, prodSnd, Over.w, Over.w]
  let iso : (prodOpens X A₁ A₂).toScheme ≅ (B₁ ⊗ B₂).left :=
    { hom := pullback.lift h₁ h₂ hw, inv := invpb
      hom_inv_id := by rw [← cancel_mono (prodOpens X A₁ A₂).ι, Category.id_comp, Category.assoc, hinvpb]; apply pullback.hom_ext <;> [rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, hh₁]; rw [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, hh₂]] <;> rfl
      inv_hom_id := by apply pullback.hom_ext <;> rw [Category.id_comp, Category.assoc] <;> [rw [pullback.lift_fst, ← cancel_mono A₁.ι, Category.assoc, hh₁, reassoc_of% hinvpb, show pb ≫ prodFst X = _ from pullback.lift_fst _ _ _]; rw [pullback.lift_snd, ← cancel_mono A₂.ι, Category.assoc, hh₂, reassoc_of% hinvpb, show pb ≫ prodSnd X = _ from pullback.lift_snd _ _ _]] }
  have hfac : g = iso.hom ≫ (b₁ ⊗ₘ b₂).left := by
    apply pullback.hom_ext
    · change g ≫ prodFst X = (iso.hom ≫ (b₁ ⊗ₘ b₂).left) ≫ prodFst X; rw [hg₁, Category.assoc]; dsimp only [prodFst]; rw [Over.fst_left, Over.tensorHom_left_fst, ← Category.assoc]; dsimp only [iso]; rw [pullback.lift_fst]; rfl
    · change g ≫ prodSnd X = (iso.hom ≫ (b₁ ⊗ₘ b₂).left) ≫ prodSnd X; rw [hg₂, Category.assoc]; dsimp only [prodSnd]; rw [Over.snd_left, Over.tensorHom_left_snd, ← Category.assoc]; dsimp only [iso]; rw [pullback.lift_snd]; rfl
  have : IsIso iso.hom := ⟨iso.inv, iso.hom_inv_id, iso.inv_hom_id⟩; have : IsOpenImmersion b₁.left := inferInstanceAs (IsOpenImmersion f₁); have : IsOpenImmersion b₂.left := inferInstanceAs (IsOpenImmersion f₂)
  have : IsOpenImmersion (b₁ ⊗ₘ b₂).left := by rw [Over.tensorHom_left]; infer_instance
  rw [hfac]; infer_instance

private lemma isSDense_bot_of_isEmpty (h : IsEmpty X.left) : IsSDense X.hom (⊥ : X.left.Opens) := fun s ↦ by
  have : IsEmpty (X.hom.fiber s) := Function.isEmpty (X.hom.fiberι s); rw [dense_iff_inter_open]; intro U _ ⟨x, _⟩; exact this.elim x

lemma exists_sDense_trans_some_none [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a : OverSection X) :
    ∃ (W : X.left.Opens) (_ : IsSDense X.hom W) (hW_dom : W ≤ L.transDom (some a) none) (hW_lt : W ≤ (L.leftTrans a).source),
      X.left.homOfLE hW_dom ≫ (T.iso (some a) none).hom ≫ (L.transDom none (some a)).ι =
        X.left.homOfLE hW_lt ≫ (L.leftTrans a).iso.hom ≫ (L.leftTrans a).target.ι := by
  by_cases hne : Nonempty X.left
  · obtain ⟨y, _⟩ := hDense (X.hom hne.some) ⊤ ⟨hne.some, trivial, rfl⟩
    let e₁ := compSBirationalIso (L.shiftTrans (some a) y) (L.shiftTrans none y).symm; let e₂ := compSBirationalIso (L.optLeftTrans (some a)) (L.optLeftTrans none).symm
    have he₁_le : e₁.source ≤ L.transDom (some a) none := le_iSup (fun y' ↦ (compSBirationalIso (L.shiftTrans (some a) y') (L.shiftTrans none y').symm).source) y
    have hm : X.left.homOfLE he₁_le ≫ (T.iso (some a) none).hom ≫ (L.transDom none (some a)).ι = e₁.iso.hom ≫ e₁.target.ι := T.matches_shift (some a) none y
    obtain ⟨W, hW_sd, hWe₁, hWe₂, heqW⟩ := SRationalMap.mk_eq_iff.mp (L.mk_comp_shiftTrans_symm_eq (some a) none y)
    dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap] at heqW
    change W ≤ e₁.source at hWe₁; change W ≤ e₂.source at hWe₂; change X.left.homOfLE hWe₁ ≫ e₁.iso.hom ≫ e₁.target.ι = X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι at heqW
    obtain ⟨h₂₁, h₂₂, heq₂⟩ := compSBirationalIso_spec (L.optLeftTrans (some a)) (L.optLeftTrans none).symm
    dsimp only [e₂, optLeftTrans, SBirationalIso.symm, idSBirationalIso] at h₂₁ h₂₂ heq₂ heqW hWe₂
    simp only [Iso.symm_inv, Iso.refl_hom, Category.id_comp, Scheme.homOfLE_ι] at heq₂
    refine ⟨W, hW_sd, hWe₁.trans he₁_le, hWe₂.trans h₂₁, ?_⟩
    rw [← Scheme.homOfLE_homOfLE_assoc _ hWe₁ he₁_le, hm, heqW, heq₂, Scheme.homOfLE_homOfLE_assoc]
  · rw [not_nonempty_iff] at hne; have : IsEmpty (⊥ : X.left.Opens).toScheme := ⟨fun x ↦ hne.false x.1⟩
    exact ⟨⊥, isSDense_bot_of_isEmpty hne, bot_le, bot_le, isInitialOfIsEmpty.hom_ext _ _⟩

lemma exists_sDense_trans_none_some [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a : OverSection X) :
    ∃ (W : X.left.Opens) (_ : IsSDense X.hom W) (hW_dom : W ≤ L.transDom none (some a)) (hW_lt : W ≤ (L.leftTrans a).target),
      X.left.homOfLE hW_dom ≫ (T.iso none (some a)).hom ≫ (L.transDom (some a) none).ι =
        X.left.homOfLE hW_lt ≫ (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι := by
  by_cases hne : Nonempty X.left
  · obtain ⟨y, _⟩ := hDense (X.hom hne.some) ⊤ ⟨hne.some, trivial, rfl⟩
    let e₁ := compSBirationalIso (L.shiftTrans none y) (L.shiftTrans (some a) y).symm; let e₂ := compSBirationalIso (L.optLeftTrans none) (L.optLeftTrans (some a)).symm
    have he₁_le : e₁.source ≤ L.transDom none (some a) := le_iSup (fun y' ↦ (compSBirationalIso (L.shiftTrans none y') (L.shiftTrans (some a) y').symm).source) y
    have hm : X.left.homOfLE he₁_le ≫ (T.iso none (some a)).hom ≫ (L.transDom (some a) none).ι = e₁.iso.hom ≫ e₁.target.ι := T.matches_shift none (some a) y
    obtain ⟨W, hW_sd, hWe₁, hWe₂, heqW⟩ := SRationalMap.mk_eq_iff.mp (L.mk_comp_shiftTrans_symm_eq none (some a) y)
    dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap] at heqW
    change W ≤ e₁.source at hWe₁; change W ≤ e₂.source at hWe₂; change X.left.homOfLE hWe₁ ≫ e₁.iso.hom ≫ e₁.target.ι = X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι at heqW
    have he₂_le : e₂.source ≤ (L.leftTrans a).target := fun _ hx ↦ by rw [compSBirationalIso_source] at hx; obtain ⟨⟨_, _⟩, hu, rfl⟩ := hx; exact hu
    obtain ⟨h₂₁, h₂₂, heq₂⟩ := compSBirationalIso_spec (L.optLeftTrans none) (L.optLeftTrans (some a)).symm
    dsimp only [e₂, optLeftTrans, SBirationalIso.symm, idSBirationalIso] at h₂₁ h₂₂ heq₂ heqW hWe₂ he₂_le
    simp only [Iso.symm_inv, Iso.refl_hom, Category.id_comp, Scheme.homOfLE_ι] at heq₂
    have hinv_pre : (compSBirationalIso _ _).iso.hom ≫ X.left.homOfLE h₂₂ ≫ (L.leftTrans a).iso.hom = X.left.homOfLE he₂_le := by
      rw [← cancel_mono (L.leftTrans a).target.ι, Category.assoc, Category.assoc, heq₂, Scheme.homOfLE_ι]
    have he₂_lt : (compSBirationalIso _ _).iso.hom ≫ (compSBirationalIso _ _).target.ι = X.left.homOfLE he₂_le ≫ (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι := by
      rw [← Scheme.homOfLE_ι (X := X.left) h₂₂]; simpa only [Category.assoc, Iso.hom_inv_id_assoc] using congrArg (· ≫ (L.leftTrans a).iso.inv ≫ (L.leftTrans a).source.ι) hinv_pre
    refine ⟨W, hW_sd, hWe₁.trans he₁_le, hWe₂.trans he₂_le, ?_⟩
    rw [← Scheme.homOfLE_homOfLE_assoc _ hWe₁ he₁_le, hm, heqW, he₂_lt, Scheme.homOfLE_homOfLE_assoc]
  · rw [not_nonempty_iff] at hne; have : IsEmpty (⊥ : X.left.Opens).toScheme := ⟨fun x ↦ hne.false x.1⟩
    exact ⟨⊥, isSDense_bot_of_isEmpty hne, bot_le, bot_le, isInitialOfIsEmpty.hom_ext _ _⟩

/-! ### 1. Global multiplication on `X ×_S X` -/

def mChart [Smooth X.hom] (T : L.TransGlueSystem) (c b : OverSection X) : (L.mulChartDom T c b).toScheme ⟶ T.gluedOver.left :=
  IsOpenImmersion.lift L.mulDom.ι ((X ⊗ X).left.homOfLE (L.mulChartDom_le T c b) ≫ L.mulChartMap T c b)
    (L.mulChartDom_range T c b) ≫ L.mulHom ≫ (T.chartι (some b)).left

lemma mChart_over [Smooth X.hom] (T : L.TransGlueSystem) (c b : OverSection X) :
    T.mChart c b ≫ T.gluedOver.hom = (L.mulChartDom T c b).ι ≫ (X ⊗ X).hom := by
  dsimp only [mChart]; simp only [Category.assoc, T.chartι_left_hom, L.mulOver]
  rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, L.mulChartMap_over, Scheme.homOfLE_ι_assoc]

private lemma isOpenImmersion_mulChartMap [Smooth X.hom] (T : L.TransGlueSystem) (c b : OverSection X) :
    IsOpenImmersion (L.mulChartMap T c b) := by
  let rt := (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι
  let A_pre₁ : X.left.Opens := (L.rightTrans c).source.ι ''ᵁ (rt ⁻¹ᵁ L.transDom none (some b))
  have hA_pre₁ : A_pre₁ ≤ (L.rightTrans c).source := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  let l_dom := opensLift (L.transDom none (some b)) (X.left.homOfLE hA_pre₁ ≫ rt) (fun u ↦ by
    obtain ⟨v, hv, hvu⟩ := u.2; have hv' : X.left.homOfLE hA_pre₁ u = v := (L.rightTrans c).source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hvu.symm)
    rw [Scheme.Hom.comp_apply, hv']; exact hv)
  have hl_dom : l_dom ≫ (L.transDom none (some b)).ι = X.left.homOfLE hA_pre₁ ≫ rt := opensLift_ι _ _ _
  have : IsOpenImmersion (X.left.homOfLE hA_pre₁ ≫ rt) := by dsimp only [rt]; infer_instance
  have : IsOpenImmersion l_dom := have : IsOpenImmersion (l_dom ≫ (L.transDom none (some b)).ι) := hl_dom ▸ inferInstance; IsOpenImmersion.of_comp l_dom (L.transDom none (some b)).ι
  let mPre_f₁ := l_dom ≫ (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι
  have hmPre_f₁ : mPre_f₁ ≫ X.hom = A_pre₁.ι ≫ X.hom := by
    dsimp only [mPre_f₁]; simp only [Category.assoc, T.iso_over]; rw [← Category.assoc, hl_dom]; dsimp only [rt]; simp only [Category.assoc, (L.rightTrans c).over, Scheme.homOfLE_ι_assoc]
  have heq_dom : L.mulChartPreDom c b = prodOpens X A_pre₁ (L.transDom none (some c)) := rfl
  let iPre := (X ⊗ X).left.homOfLE heq_dom.symm.le
  let p₁ := opensLift A_pre₁ ((prodOpens X A_pre₁ (L.transDom none (some c))).ι ≫ prodFst X) (fun u ↦ u.2.1)
  let p₂ := opensLift (L.transDom none (some c)) ((prodOpens X A_pre₁ (L.transDom none (some c))).ι ≫ prodSnd X) (fun u ↦ u.2.2)
  have hp₁ : p₁ ≫ A_pre₁.ι = (prodOpens X A_pre₁ (L.transDom none (some c))).ι ≫ prodFst X := opensLift_ι _ _ _
  have hp₂ : p₂ ≫ (L.transDom none (some c)).ι = (prodOpens X A_pre₁ (L.transDom none (some c))).ι ≫ prodSnd X := opensLift_ι _ _ _
  have h_src : iPre ≫ IsOpenImmersion.lift (L.rightTrans c).source.ι _ (L.mulChartPreDom_fst_mem c b) = p₁ ≫ X.left.homOfLE hA_pre₁ := by
    rw [← cancel_mono (L.rightTrans c).source.ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Scheme.homOfLE_ι, hp₁]; dsimp only [iPre]; rw [Scheme.homOfLE_ι_assoc]
  have h_dom : iPre ≫ IsOpenImmersion.lift (L.transDom none (some b)).ι _ (L.mulChartPreDom_fst_target_mem c b) = p₁ ≫ l_dom := by
    rw [← cancel_mono (L.transDom none (some b)).ι, Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hl_dom, ← Category.assoc p₁, ← Category.assoc, h_src]
  have h_snd : iPre ≫ IsOpenImmersion.lift (L.transDom none (some c)).ι _ (L.mulChartPreDom_snd_mem c b) = p₂ := by
    rw [← cancel_mono (L.transDom none (some c)).ι, Category.assoc, IsOpenImmersion.lift_fac, hp₂]; dsimp only [iPre]; rw [Scheme.homOfLE_ι_assoc]
  have : IsOpenImmersion (iPre ≫ L.mulChartMap T c b) := openImmersion_prodOpens mPre_f₁ hmPre_f₁
    ((T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι) (T.iso_over _ _) (iPre ≫ L.mulChartMap T c b) p₁ hp₁ p₂ hp₂
    (by rw [Category.assoc, L.mulChartMap_fst, ← Category.assoc, h_dom, Category.assoc]) (by rw [Category.assoc, L.mulChartMap_snd, ← Category.assoc, h_snd])
  have hinv : (X ⊗ X).left.homOfLE heq_dom.le ≫ iPre ≫ L.mulChartMap T c b = L.mulChartMap T c b := by rw [← Category.assoc, Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl, Category.id_comp]
  rw [← hinv]; infer_instance

lemma mChart_agree [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (c b : OverSection X) :
    ∃ (Ω : (X ⊗ X).left.Opens) (hΩU : Ω ≤ L.mulChartDom T c b) (hΩD : Ω ≤ L.mulDom),
      Dense ((L.mulChartDom T c b).ι ⁻¹ᵁ Ω : (L.mulChartDom T c b).toScheme.Opens).carrier ∧
      (X ⊗ X).left.homOfLE hΩU ≫ T.mChart c b = (X ⊗ X).left.homOfLE hΩD ≫ L.mulHom ≫ (T.chartι none).left := by
  obtain ⟨Wb, hWb_sd, hWb_dom, hWb_lt, hWb_eq⟩ := exists_sDense_trans_none_some T hDense b
  obtain ⟨Wc, hWc_sd, hWc_dom, hWc_lt, hWc_eq⟩ := exists_sDense_trans_none_some T hDense c
  obtain ⟨W'b, hW'b_sd, hW'b_dom, hW'b_lt, hW'b_eq⟩ := exists_sDense_trans_some_none T hDense b
  let rt := (L.rightTrans c).iso.hom ≫ (L.rightTrans c).target.ι
  let A₁ : X.left.Opens := (L.rightTrans c).source.ι ''ᵁ (rt ⁻¹ᵁ Wb)
  have hA₁_sd : IsSDense X.hom A₁ := (L.rightTrans c).sDense_source.image_of_isSDense ((L.rightTrans c).isSDominant_toPartialMap Wb hWb_sd)
  have hA₁_rt : A₁ ≤ (L.rightTrans c).source := fun _ ⟨u, _, h⟩ ↦ h ▸ u.2
  have hA₁_pre : prodOpens X A₁ Wc ≤ L.mulChartPreDom c b := fun _ ⟨⟨u, hu, hux⟩, hpc⟩ ↦ ⟨⟨u, hWb_dom hu, hux⟩, hWc_dom hpc⟩
  let f₁ := X.left.homOfLE hA₁_rt ≫ rt; let f₂ := X.left.homOfLE hWc_dom ≫ (T.iso none (some c)).hom ≫ (L.transDom (some c) none).ι
  have hf₁ : f₁ ≫ X.hom = A₁.ι ≫ X.hom := by dsimp only [f₁, rt]; simp only [Category.assoc, (L.rightTrans c).over, Scheme.homOfLE_ι_assoc]
  have hf₂ : f₂ ≫ X.hom = Wc.ι ≫ X.hom := by dsimp only [f₂]; simp only [Category.assoc, T.iso_over, Scheme.homOfLE_ι_assoc]
  let l₁ := opensLift A₁ ((prodOpens X A₁ Wc).ι ≫ prodFst X) (fun u ↦ u.2.1); let l₂ := opensLift Wc ((prodOpens X A₁ Wc).ι ≫ prodSnd X) (fun u ↦ u.2.2)
  have hl₁ : l₁ ≫ A₁.ι = (prodOpens X A₁ Wc).ι ≫ prodFst X := opensLift_ι _ _ _; have hl₂ : l₂ ≫ Wc.ι = (prodOpens X A₁ Wc).ι ≫ prodSnd X := opensLift_ι _ _ _
  let ψ_mid : (prodOpens X A₁ Wc).toScheme ⟶ (X ⊗ X).left := pullback.lift (l₁ ≫ f₁) (l₂ ≫ f₂) (by rw [Category.assoc, hf₁, Category.assoc, hf₂, reassoc_of% hl₁, reassoc_of% hl₂, Over.w, Over.w])
  have : IsOpenImmersion ψ_mid := openImmersion_prodOpens f₁ hf₁ f₂ hf₂ ψ_mid l₁ hl₁ l₂ hl₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hP_sd : IsSDense (X ⊗ X).hom (prodOpens X A₁ Wc) := isSDense_prodOpens X hA₁_sd hWc_sd
  let Ω_mid : (X ⊗ X).left.Opens := (prodOpens X A₁ Wc).ι ''ᵁ (ψ_mid ⁻¹ᵁ L.mulDom)
  have hΩ_mid_sd : IsSDense (X ⊗ X).hom Ω_mid := hP_sd.image_of_isSDense (L.sDense_mulDom.preimage_of_universallyOpen (by
    rw [← Over.w (fst X X), ← Category.assoc, show ψ_mid ≫ (fst X X).left = _ from pullback.lift_fst _ _ _, Category.assoc, hf₁, reassoc_of% hl₁, Over.w]))
  have : IsOpenImmersion (L.mulChartMap T c b) := T.isOpenImmersion_mulChartMap c b
  let lsW'b : (X ⊗ X).left.Opens := L.leftShear.source.ι ''ᵁ ((L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X) ⁻¹ᵁ W'b)
  have hlsW'b_sd : IsSDense (X ⊗ X).hom lsW'b := L.leftShear.sDense_source.image_of_isSDense (by
    have : UniversallyOpen (L.leftShear.iso.hom ≫ L.leftShear.target.ι) := inferInstance; have : UniversallyOpen (prodSnd X) := inferInstanceAs (UniversallyOpen (pullback.snd X.hom X.hom))
    have : UniversallyOpen (L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X) := by rw [← Category.assoc]; infer_instance
    exact hW'b_sd.preimage_of_universallyOpen (by rw [Category.assoc, Category.assoc, Over.w (snd X X), L.leftShear.over]))
  let Ω_W'b : (X ⊗ X).left.Opens := (L.mulChartPreDom c b).ι ''ᵁ (L.mulChartMap T c b ⁻¹ᵁ lsW'b)
  have hΩ_W'b_sd : IsSDense (X ⊗ X).hom Ω_W'b := (hP_sd.mono hA₁_pre).image_of_isSDense (hlsW'b_sd.preimage_of_universallyOpen (L.mulChartMap_over T c b))
  let Ω : (X ⊗ X).left.Opens := L.mulDom ⊓ prodOpens X A₁ Wc ⊓ Ω_mid ⊓ Ω_W'b
  have hΩ_U : Ω ≤ L.mulChartDom T c b := fun _ hp ↦ let ⟨u, ⟨v, _, hvu⟩, hup⟩ := hp.2; ⟨u, show L.mulChartMap T c b u ∈ L.mulDom from hvu ▸ L.leftShear_le v.2, hup⟩
  have hΩ_D : Ω ≤ L.mulDom := fun _ hp ↦ hp.1.1.1
  refine ⟨Ω, hΩ_U, hΩ_D, dense_preimage_le ((L.sDense_mulDom.inf hP_sd).inf hΩ_mid_sd |>.inf hΩ_W'b_sd).dense, ?_⟩
  let x_sec := Ω.ι ≫ prodFst X; let y_sec := Ω.ι ≫ prodSnd X; let t := Ω.ι ≫ (X ⊗ X).hom; let b_sec := t ≫ b.1; let c_sec := t ≫ c.1
  have hx : x_sec ≫ X.hom = t := by simp only [x_sec, t, Category.assoc, Over.w]
  have hy : y_sec ≫ X.hom = t := by simp only [y_sec, t, Category.assoc, Over.w]
  have hb : b_sec ≫ X.hom = t := by simp only [b_sec, Category.assoc, b.2, Category.comp_id]
  have hc : c_sec ≫ X.hom = t := by simp only [c_sec, Category.assoc, c.2, Category.comp_id]
  let x_A₁ := opensLift A₁ x_sec (fun p ↦ p.2.1.1.2.1); let y_Wc := opensLift Wc y_sec (fun p ↦ p.2.1.1.2.2)
  have hx_A₁ : x_A₁ ≫ A₁.ι = x_sec := opensLift_ι _ _ _; have hy_Wc : y_Wc ≫ Wc.ι = y_sec := opensLift_ι _ _ _
  let xc_sec := x_A₁ ≫ f₁; let yc_sec := y_Wc ≫ f₂
  have hxc : xc_sec ≫ X.hom = t := by dsimp only [xc_sec]; rw [Category.assoc, hf₁, ← Category.assoc, hx_A₁, hx]
  have hyc : yc_sec ≫ X.hom = t := by dsimp only [yc_sec]; rw [Category.assoc, hf₂, ← Category.assoc, hy_Wc, hy]
  let xc_Wb := opensLift Wb xc_sec (fun p ↦ by
    obtain ⟨u, hu, hux⟩ := p.2.1.1.2.1; have hu' : (x_A₁ ≫ X.left.homOfLE hA₁_rt) p = u := (L.rightTrans c).source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Category.assoc, Scheme.homOfLE_ι, hx_A₁]; exact hux.symm)
    change (x_A₁ ≫ X.left.homOfLE hA₁_rt ≫ rt) p ∈ Wb; rw [← Category.assoc x_A₁, Scheme.Hom.comp_apply, hu']; exact hu)
  have hxc_Wb : xc_Wb ≫ Wb.ι = xc_sec := opensLift_ι _ _ _
  let yb_sec := xc_Wb ≫ X.left.homOfLE hWb_dom ≫ (T.iso none (some b)).hom ≫ (L.transDom (some b) none).ι
  have hyb : yb_sec ≫ X.hom = t := by dsimp only [yb_sec]; rw [Category.assoc, Category.assoc, Category.assoc, T.iso_over, Scheme.homOfLE_ι_assoc, ← Category.assoc xc_Wb, hxc_Wb, hxc]
  obtain ⟨m_byb, hm_byb, hm_byb_mul⟩ := L.exists_mulDom_leftTransInv b (xc_Wb ≫ X.left.homOfLE hWb_lt) t (by rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc xc_Wb, hxc_Wb, hxc])
  obtain ⟨m_cyc, hm_cyc, hm_cyc_mul⟩ := L.exists_mulDom_leftTransInv c (y_Wc ≫ X.left.homOfLE hWc_lt) t (by rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc y_Wc, hy_Wc, hy])
  obtain ⟨hrRc, hmulRc⟩ := L.rightTrans_eq_mul c
  let m_xc := x_A₁ ≫ X.left.homOfLE hA₁_rt ≫ IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans c).source.ι ≫ rightGraph c) hrRc
  have hm_xc : m_xc ≫ L.mulDom.ι = pullback.lift x_sec c_sec (hx.trans hc.symm) := by
    dsimp only [m_xc]; rw [Category.assoc, Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι_assoc, ← Category.assoc x_A₁, hx_A₁]
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, rightGraph, Category.comp_id]; rw [← Category.assoc x_sec, hx]
  have hm_xc_mul : m_xc ≫ L.mulHom = xc_sec := by dsimp only [m_xc, xc_sec, f₁, rt]; rw [Category.assoc, Category.assoc, ← hmulRc]
  let Ω_to_P := opensLift (prodOpens X A₁ Wc) Ω.ι (fun q ↦ q.2.1.1.2)
  have hlift_mid : Ω_to_P ≫ ψ_mid = pullback.lift xc_sec yc_sec (hxc.trans hyc.symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, show ψ_mid ≫ pullback.fst X.hom X.hom = l₁ ≫ f₁ from pullback.lift_fst _ _ _, pullback.lift_fst, ← Category.assoc, show Ω_to_P ≫ l₁ = x_A₁ by rw [← cancel_mono A₁.ι, Category.assoc, hl₁, ← Category.assoc, show Ω_to_P ≫ (prodOpens X A₁ Wc).ι = Ω.ι from opensLift_ι _ _ _, hx_A₁]]
    · rw [Category.assoc, show ψ_mid ≫ pullback.snd X.hom X.hom = l₂ ≫ f₂ from pullback.lift_snd _ _ _, pullback.lift_snd, ← Category.assoc, show Ω_to_P ≫ l₂ = y_Wc by rw [← cancel_mono Wc.ι, Category.assoc, hl₂, ← Category.assoc, show Ω_to_P ≫ (prodOpens X A₁ Wc).ι = Ω.ι from opensLift_ι _ _ _, hy_Wc]]
  let m_mid := opensLift L.mulDom (pullback.lift xc_sec yc_sec (hxc.trans hyc.symm)) (fun p ↦ by
    obtain ⟨u, hu, hup⟩ := p.2.1.2; have hu' : Ω_to_P p = u := (prodOpens X A₁ Wc).ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, show Ω_to_P ≫ (prodOpens X A₁ Wc).ι = Ω.ι from opensLift_ι _ _ _]; exact hup.symm)
    rw [← hlift_mid, Scheme.Hom.comp_apply, hu']; exact hu)
  let m_chart := (X ⊗ X).left.homOfLE hΩ_U ≫ IsOpenImmersion.lift L.mulDom.ι ((X ⊗ X).left.homOfLE (L.mulChartDom_le T c b) ≫ L.mulChartMap T c b) (L.mulChartDom_range T c b)
  have hmc_eq : m_chart ≫ L.mulDom.ι = (X ⊗ X).left.homOfLE (hΩ_U.trans (L.mulChartDom_le T c b)) ≫ L.mulChartMap T c b := by
    dsimp only [m_chart]; rw [Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_homOfLE_assoc]
  have hm_chart : m_chart ≫ L.mulDom.ι = pullback.lift yb_sec yc_sec (hyb.trans hyc.symm) := by
    rw [hmc_eq]; apply pullback.hom_ext
    · rw [Category.assoc, show L.mulChartMap T c b ≫ pullback.fst X.hom X.hom = _ from L.mulChartMap_fst T c b, pullback.lift_fst]; simp only [yb_sec, ← Category.assoc]; congr 1; congr 1
      rw [← cancel_mono (L.transDom none (some b)).ι]; simp only [Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι, hxc_Wb]
      dsimp only [xc_sec, f₁, rt]; simp only [← Category.assoc]; congr 1; congr 1
      rw [← cancel_mono (L.rightTrans c).source.ι]; simp only [Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, hx_A₁]; rfl
    · rw [Category.assoc, show L.mulChartMap T c b ≫ pullback.snd X.hom X.hom = _ from L.mulChartMap_snd T c b, pullback.lift_snd]; simp only [yc_sec, f₂, ← Category.assoc]; congr 1; congr 1
      rw [← cancel_mono (L.transDom none (some c)).ι]; simp only [Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι, Scheme.homOfLE_ι_assoc, hy_Wc]; rfl
  let w_W'b := opensLift W'b (m_chart ≫ L.mulHom) (fun p ↦ by
    obtain ⟨u, ⟨v, hv, hvu⟩, hup⟩ := p.2.2; have hu' : (X ⊗ X).left.homOfLE (hΩ_U.trans (L.mulChartDom_le T c b)) p = u := (L.mulChartPreDom c b).ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hup.symm)
    have hm_pt : m_chart p = (X ⊗ X).left.homOfLE L.leftShear_le v := L.mulDom.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hmc_eq, Scheme.Hom.comp_apply, hu', ← hvu, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; rfl)
    rw [Scheme.Hom.comp_apply, hm_pt, ← Scheme.Hom.comp_apply, ← L.leftShear_snd]; exact hv)
  have hm_ch_over : (m_chart ≫ L.mulHom) ≫ X.hom = t := by rw [Category.assoc, L.mulOver, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, ← Category.assoc _ _ X.hom, hm_chart, pullback.lift_fst, hyb]
  obtain ⟨m_b_chart, hm_b_chart, hm_b_chart_mul⟩ := L.exists_mulDom_leftTrans b (w_W'b ≫ X.left.homOfLE hW'b_lt) t (by rw [Category.assoc, Category.assoc, Scheme.homOfLE_ι_assoc, ← Category.assoc w_W'b, opensLift_ι, hm_ch_over])
  have hm_b_chart' : m_b_chart ≫ L.mulDom.ι = pullback.lift b_sec (m_chart ≫ L.mulHom) (hb.trans hm_ch_over.symm) := by rw [hm_b_chart]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, Scheme.homOfLE_ι, opensLift_ι]]
  have hm_byb' : m_byb ≫ L.mulDom.ι = pullback.lift b_sec yb_sec (hb.trans hyb.symm) := by rw [hm_byb]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, ← hWb_eq]]
  have hm_cyc' : m_cyc ≫ L.mulDom.ι = pullback.lift c_sec yc_sec (hc.trans hyc.symm) := by rw [hm_cyc]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, Category.assoc, ← hWc_eq]]
  have hm_xy : (X ⊗ X).left.homOfLE hΩ_D ≫ L.mulDom.ι = pullback.lift x_sec y_sec (hx.trans hy.symm) := by rw [Scheme.homOfLE_ι]; apply pullback.hom_ext <;> simp [x_sec, y_sec, prodFst, prodSnd]
  have hm_mid_byb : m_mid ≫ L.mulDom.ι = pullback.lift (m_byb ≫ L.mulHom) yc_sec (by rw [Category.assoc, L.mulOver, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, ← Category.assoc _ _ X.hom, show (m_byb ≫ L.mulDom.ι) ≫ pullback.fst X.hom X.hom = b_sec by rw [hm_byb', pullback.lift_fst], hb, hyc]) := by
    rw [opensLift_ι]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst, hm_byb_mul, Category.assoc, Scheme.homOfLE_ι, hxc_Wb]; rw [pullback.lift_snd, pullback.lift_snd]]
  have hm_mid_xc : m_mid ≫ L.mulDom.ι = pullback.lift (m_xc ≫ L.mulHom) yc_sec (by rw [Category.assoc, L.mulOver, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, ← Category.assoc _ _ X.hom, show (m_xc ≫ L.mulDom.ι) ≫ pullback.fst X.hom X.hom = x_sec by rw [hm_xc, pullback.lift_fst], hx, hyc]) := by
    rw [opensLift_ι]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst, hm_xc_mul]; rw [pullback.lift_snd, pullback.lift_snd]]
  have hm_xy_cyc : (X ⊗ X).left.homOfLE hΩ_D ≫ L.mulDom.ι = pullback.lift x_sec (m_cyc ≫ L.mulHom) (by rw [hx, Category.assoc, L.mulOver, ← Over.w (fst X X), Over.fst_left, ← Category.assoc, ← Category.assoc _ _ X.hom, show (m_cyc ≫ L.mulDom.ι) ≫ pullback.fst X.hom X.hom = c_sec by rw [hm_cyc', pullback.lift_fst], hc]) := by
    rw [hm_xy]; apply pullback.hom_ext <;> [rw [pullback.lift_fst, pullback.lift_fst]; rw [pullback.lift_snd, pullback.lift_snd, hm_cyc_mul, Category.assoc, Scheme.homOfLE_ι, hy_Wc]]
  have hassoc₁ := L.assoc_open_mul_eq b_sec yb_sec yc_sec hb hyb hyc m_byb m_mid m_chart m_b_chart hm_byb' hm_mid_byb hm_chart hm_b_chart'
  have hassoc₂ := L.assoc_open_mul_eq x_sec c_sec yc_sec hx hc hyc m_xc m_mid m_cyc ((X ⊗ X).left.homOfLE hΩ_D) hm_xc hm_mid_xc hm_cyc' hm_xy_cyc
  rw [show m_b_chart ≫ L.mulHom = w_W'b ≫ X.left.homOfLE hW'b_lt ≫ (L.leftTrans b).iso.hom ≫ (L.leftTrans b).target.ι from by simpa only [Category.assoc] using hm_b_chart_mul] at hassoc₁
  have hchart_b : (w_W'b ≫ X.left.homOfLE hW'b_lt ≫ (L.leftTrans b).iso.hom ≫ (L.leftTrans b).target.ι) ≫ (T.chartι none).left = (X ⊗ X).left.homOfLE hΩ_U ≫ T.mChart c b := by
    rw [Category.assoc, Category.assoc, Category.assoc, ← reassoc_of% hW'b_eq, ← T.trans_chartι (some b) none, Scheme.homOfLE_ι_assoc, ← Category.assoc w_W'b, opensLift_ι]
    dsimp only [mChart, m_chart]; simp only [Category.assoc]
  rw [← hchart_b, ← hassoc₁, hassoc₂, Category.assoc]

def m₀Data [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :=
  have := isReduced_prod (X := X)
  glueOverOfDenseAgree (fun p : OverSection X × OverSection X ↦ L.mulChartDom T p.1 p.2)
    (by rw [iSup_prod]; exact L.iSup_mulChartDom_eq_top T hDense) (fun p ↦ T.mChart p.1 p.2) (fun p ↦ T.mChart_over p.1 p.2)
    L.mulDom (L.mulHom ≫ (T.chartι none).left) (by rw [Category.assoc, T.chartι_left_hom, L.mulOver]) (fun p ↦ T.mChart_agree hDense p.1 p.2)

/-- The global multiplication morphism `X ×_S X ⟶ T.gluedOver` over `S`. -/
def m₀ [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) : X ⊗ X ⟶ T.gluedOver := (T.m₀Data hDense).1

@[reassoc]
theorem mulDom_m₀ [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    L.mulDom.ι ≫ (T.m₀ hDense).left = L.mulHom ≫ (T.chartι none).left := (T.m₀Data hDense).2.2

@[reassoc]
theorem leftGraph_m₀ [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) (a : OverSection X) :
    leftGraph a ≫ (T.m₀ hDense).left = (T.chartι (some a)).left := by
  obtain ⟨W, hW_sd, hW_dom, hW_lt, hW_eq⟩ := exists_sDense_trans_some_none T hDense a
  refine ext_of_dense_of_isSeparated X.hom (by rw [Category.assoc, Over.w, ← Over.w (snd X X), reassoc_of% (show leftGraph a ≫ prodSnd X = 𝟙 _ from pullback.lift_snd _ _ _)])
    (T.chartι_left_hom (some a)) hW_sd.dense ?_
  obtain ⟨m, hm₁, hm₂⟩ := L.exists_mulDom_leftTrans a (X.left.homOfLE hW_lt) (W.ι ≫ X.hom) (by rw [Category.assoc, Scheme.homOfLE_ι_assoc])
  have hm₁' : m ≫ L.mulDom.ι = W.ι ≫ leftGraph a := by rw [hm₁]; apply pullback.hom_ext <;> [simp only [Category.assoc, pullback.lift_fst, leftGraph]; simp only [Category.assoc, pullback.lift_snd, Scheme.homOfLE_ι, leftGraph, Category.comp_id]]
  rw [← Category.assoc W.ι, ← hm₁', Category.assoc m, T.mulDom_m₀ hDense, ← Category.assoc m, hm₂, Category.assoc, Category.assoc, ← reassoc_of% hW_eq, ← T.trans_chartι (some a) none, Scheme.homOfLE_ι_assoc]

/-! ### 2. Quasi-compactness of the glued group scheme -/

theorem quasiCompact_gluedOver [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] [QuasiCompact X.hom] (T : L.TransGlueSystem) (hDense : HasFiberwiseDenseSections X) :
    QuasiCompact T.gluedOver.hom := by
  have hcov : ∀ p : T.gluedOver.left, p ∈ Set.range (T.chartι none).left ∪ Set.range (T.m₀ hDense).left := fun p ↦ by
    obtain ⟨α, x, rfl⟩ := T.glueData.ι_jointly_surjective p; cases α with | none => exact Or.inl ⟨x, rfl⟩ | some a => exact Or.inr ⟨leftGraph a x, congrArg (fun f : X.left ⟶ T.gluedOver.left ↦ f x) (T.leftGraph_m₀ hDense a)⟩
  have hqc_xx : QuasiCompact (X ⊗ X).hom := by have : QuasiCompact (pullback.fst X.hom X.hom ≫ X.hom) := inferInstance; rwa [← Over.fst_left, Over.w (fst X X)] at this
  refine ⟨fun U hU hUc ↦ ?_⟩
  have heq : T.gluedOver.hom ⁻¹' U = (T.chartι none).left '' (X.hom ⁻¹' U) ∪ (T.m₀ hDense).left '' ((X ⊗ X).hom ⁻¹' U) := by
    ext p; constructor
    · intro hp; rcases hcov p with ⟨x, rfl⟩ | ⟨q, rfl⟩
      · exact Or.inl ⟨x, by simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, T.chartι_left_hom] using hp, rfl⟩
      · exact Or.inr ⟨q, by simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, Over.w] using hp, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩) <;> simpa only [Set.mem_preimage, ← Scheme.Hom.comp_apply, T.chartι_left_hom, Over.w] using ‹_›
  rw [heq]; exact ((QuasiCompact.isCompact_preimage (f := X.hom) U hU hUc).image (T.chartι none).left.continuous).union ((QuasiCompact.isCompact_preimage (f := (X ⊗ X).hom) U hU hUc).image (T.m₀ hDense).left.continuous)

end TransGlueSystem
end Lib.AlgebraicGeometry.Neron.Existence.StrictBirationalGroupLaw
