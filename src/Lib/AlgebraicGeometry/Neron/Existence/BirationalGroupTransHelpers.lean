module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupShifts
import Mathlib.Tactic.Lemma

/-!
# Glued Transition Isomorphisms: Construction Helpers (BLR §5.2)

Constructs `transDom`, `TransGlueSystem`, and the glued transition isomorphisms `transIso`
for a strict `S`-birational group law `L`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

/-- The glued open domain `U_{α, β} ⊆ X` of the transition isomorphism `φ_{α, β} = β⁻¹ ∘ α`,
obtained as the union over all right-shifts `y : OverSection X` of the domains of
`h_{β, y}⁻¹ ∘ h_{α, y}`. -/
def transDom [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) : X.left.Opens :=
  ⨆ y : OverSection X, (compSBirationalIso (L.shiftTrans α y) (L.shiftTrans β y).symm).source

/-- A complete system of glued transition isomorphisms `φ_{α, β} : U_{α, β} ≅ U_{β, α}` with
closed graphs and cocycle identities, ready to feed directly into `Scheme.GlueData`. -/
structure TransGlueSystem [Smooth X.hom] (L : StrictBirationalGroupLaw X) where
  iso (α β : Option (OverSection X)) :
    (L.transDom α β).toScheme ≅ (L.transDom β α).toScheme
  iso_over (α β : Option (OverSection X)) :
    (iso α β).hom ≫ (L.transDom β α).ι ≫ X.hom = (L.transDom α β).ι ≫ X.hom
  iso_symm (α β : Option (OverSection X)) :
    (iso α β).symm = iso β α
  transDom_self (α : Option (OverSection X)) :
    L.transDom α α = ⊤
  iso_self (α : Option (OverSection X)) :
    (iso α α).hom ≫ (L.transDom α α).ι = (L.transDom α α).ι
  matches_shift (α β : Option (OverSection X)) (y : OverSection X) :
    let e := compSBirationalIso (L.shiftTrans α y) (L.shiftTrans β y).symm
    X.left.homOfLE (le_iSup
        (fun y' ↦ (compSBirationalIso (L.shiftTrans α y') (L.shiftTrans β y').symm).source) y :
        e.source ≤ L.transDom α β) ≫
        (iso α β).hom ≫ (L.transDom β α).ι =
      e.iso.hom ≫ e.target.ι
  closed_graph (α β : Option (OverSection X)) :
    IsClosedImmersion (pullback.lift (L.transDom α β).ι
      ((iso α β).hom ≫ (L.transDom β α).ι) (iso_over α β).symm)
  cocycle_preimage (α β γ : Option (OverSection X)) :
    ((iso α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ ≤
      (L.transDom α β).ι ⁻¹ᵁ L.transDom α γ
  cocycle (α β γ : Option (OverSection X)) :
    let V : (L.transDom α β).toScheme.Opens :=
      ((iso α β).hom ≫ (L.transDom β α).ι) ⁻¹ᵁ L.transDom β γ
    let f₁ : V.toScheme ⟶ (L.transDom β γ).toScheme :=
      IsOpenImmersion.lift (L.transDom β γ).ι (V.ι ≫ (iso α β).hom ≫ (L.transDom β α).ι)
        (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact v.2)
    let f₂ : V.toScheme ⟶ (L.transDom α γ).toScheme :=
      IsOpenImmersion.lift (L.transDom α γ).ι (V.ι ≫ (L.transDom α β).ι)
        (by rintro _ ⟨v, rfl⟩; rw [Scheme.Opens.range_ι]; exact cocycle_preimage α β γ v.2)
    f₁ ≫ (iso β γ).hom ≫ (L.transDom γ β).ι = f₂ ≫ (iso α γ).hom ≫ (L.transDom γ α).ι

lemma isDominant_homOfLE_of_isSDense {U W : X.left.Opens} (h : W ≤ U)
    (hW : IsSDense X.hom W) : IsDominant (X.left.homOfLE h) := ⟨by
  rw [DenseRange]; convert hW.dense.preimage U.ι.isOpenEmbedding.isOpenMap
  ext x; refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨⟨U.ι x, hx⟩, U.ι.isOpenEmbedding.injective ?_⟩⟩
  · rw [← hy]; change U.ι ((X.left.homOfLE h) y) ∈ W; rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact y.2
  · change (X.left.homOfLE h ≫ U.ι) ⟨U.ι x, hx⟩ = U.ι x; rw [Scheme.homOfLE_ι]; rfl⟩

private lemma isLeftXDense_prodSnd_preimage [Smooth X.hom] {U : X.left.Opens}
    (hU : IsSDense X.hom U) : IsLeftXDense X (prodSnd X ⁻¹ᵁ U) := fun x ↦ by
  have hcomm : (prodFst X).fiberToSpecResidueField x ≫
      Spec.map (X.hom.residueFieldMap x) ≫ S.fromSpecResidueField (X.hom x) =
      (prodFst X).fiberι x ≫ prodSnd X ≫ X.hom := by
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
      ← (prodFst X).fiber_fac, Category.assoc, Over.w (fst X X), ← Over.w (snd X X)]
  let hs : (prodFst X).fiber x ⟶ X.hom.fiber (X.hom x) :=
    pullback.lift ((prodFst X).fiberι x ≫ prodSnd X)
      ((prodFst X).fiberToSpecResidueField x ≫ Spec.map (X.hom.residueFieldMap x))
      (by rw [Category.assoc, Category.assoc, hcomm])
  have hfst : hs ≫ X.hom.fiberι (X.hom x) = (prodFst X).fiberι x ≫ prodSnd X := pullback.lift_fst _ _ _
  have houter := (IsPullback.of_hasPullback (prodFst X) (X.left.fromSpecResidueField x)).paste_horiz
    (IsPullback.of_hasPullback X.hom X.hom).flip
  rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField] at houter
  have hpb : IsPullback hs ((prodFst X).fiberToSpecResidueField x)
      (X.hom.fiberToSpecResidueField (X.hom x)) (Spec.map (X.hom.residueFieldMap x)) :=
    .of_right (h₁₂ := X.hom.fiberι (X.hom x)) (by rw [hfst]; exact houter) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback X.hom (S.fromSpecResidueField (X.hom x)))
  have : UniversallyOpen hs := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heq : (prodFst X).fiberι x ⁻¹' ((prodSnd X ⁻¹ᵁ U : (X ⊗ X).left.Opens) : Set (X ⊗ X).left) =
      hs ⁻¹' (X.hom.fiberι (X.hom x) ⁻¹' (U : Set X.left)) := by
    ext z; change prodSnd X ((prodFst X).fiberι x z) ∈ U ↔ X.hom.fiberι (X.hom x) (hs z) ∈ U
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hfst]
  rw [heq]; exact (hU (X.hom x)).preimage hs.isOpenMap

def fiberRightLift {T : Scheme.{u}} (t : T ⟶ S) (t₀ : T) (x : T ⟶ X.left) (hx : x ≫ X.hom = t) :
    (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}) ⟶ (X ⊗ X).left :=
  pullback.lift (pullback.snd _ _ ≫ T.fromSpecResidueField t₀ ≫ x) (pullback.fst _ _)
    (by rw [Category.assoc, Category.assoc, hx, pullback.condition])

private lemma fiberRightLift_apply {T : Scheme.{u}} (t : T ⟶ S) (t₀ : T)
    (x : T ⟶ X.left) (hx : x ≫ X.hom = t) (y : OverSection X) {Ω : (X ⊗ X).left.Opens} :
    (pullback.lift (f := X.hom) (g := T.fromSpecResidueField t₀ ≫ t)
      (T.fromSpecResidueField t₀ ≫ t ≫ y.1) (𝟙 _) (by simp [Category.assoc, y.2])) default ∈
        fiberRightLift t t₀ x hx ⁻¹ᵁ Ω ↔ rightGraph y (x t₀) ∈ Ω := by
  have hcomp : pullback.lift (f := X.hom) (g := T.fromSpecResidueField t₀ ≫ t)
      (T.fromSpecResidueField t₀ ≫ t ≫ y.1) (𝟙 _) (by simp [Category.assoc, y.2]) ≫
      fiberRightLift t t₀ x hx = T.fromSpecResidueField t₀ ≫ x ≫ rightGraph y := by
    apply pullback.hom_ext <;> simp [fiberRightLift, rightGraph, reassoc_of% hx]
  change (pullback.lift _ _ _ ≫ fiberRightLift t t₀ x hx) default ∈ Ω ↔ _
  rw [hcomp, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

lemma dense_fiberRightLift_preimage {T : Scheme.{u}} (t : T ⟶ S) (t₀ : T)
    (x : T ⟶ X.left) (hx : x ≫ X.hom = t) {Ω : (X ⊗ X).left.Opens} (hΩ : IsLeftXDense X Ω) :
    Dense ((fiberRightLift t t₀ x hx ⁻¹ᵁ Ω : (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}).Opens).carrier) := by
  let x₀ := x t₀; let φ := Spec.map (x.residueFieldMap t₀)
  have hφ : φ ≫ X.left.fromSpecResidueField x₀ = T.fromSpecResidueField t₀ ≫ x :=
    x.SpecMap_residueFieldMap_fromSpecResidueField t₀
  let p : (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}) ⟶ (prodFst X).fiber x₀ :=
    pullback.lift (fiberRightLift t t₀ x hx) (pullback.snd _ _ ≫ φ) (by simp [fiberRightLift, hφ])
  have hpfst : p ≫ (prodFst X).fiberι x₀ = fiberRightLift t t₀ x hx := pullback.lift_fst _ _ _
  have houter := (IsPullback.of_hasPullback (prodFst X) (X.left.fromSpecResidueField x₀)).paste_horiz
    (IsPullback.of_hasPullback X.hom X.hom).flip
  have hpb : IsPullback p (pullback.snd _ _) ((prodFst X).fiberToSpecResidueField x₀) φ := by
    refine .of_right (h₁₂ := (prodFst X).fiberι x₀ ≫ prodSnd X) ?_ (pullback.lift_snd _ _ _) houter
    rw [← Category.assoc, hpfst, show fiberRightLift t t₀ x hx ≫ prodSnd X = pullback.fst _ _ from
      pullback.lift_snd _ _ _]
    convert IsPullback.of_hasPullback X.hom (T.fromSpecResidueField t₀ ≫ t) using 1
    rw [← Category.assoc, hφ, Category.assoc, hx]
  have : UniversallyOpen p := MorphismProperty.of_isPullback hpb.flip inferInstance
  have heq : (fiberRightLift t t₀ x hx ⁻¹ᵁ Ω : (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}).Opens).carrier =
      p ⁻¹' ((prodFst X).fiberι x₀ ⁻¹' (Ω : Set _)) := by
    ext z; change fiberRightLift t t₀ x hx z ∈ Ω ↔ (prodFst X).fiberι x₀ (p z) ∈ Ω
    rw [← Scheme.Hom.comp_apply, hpfst]
  rw [heq]; exact (hΩ x₀).preimage p.isOpenMap

lemma exists_overSection_three [Smooth X.hom] (hDense : HasFiberwiseDenseSections X)
    {T : Scheme.{u}} (t : T ⟶ S) (t₀ : T) (x₁ x₂ x₃ : T ⟶ X.left)
    (hx₁ : x₁ ≫ X.hom = t) (hx₂ : x₂ ≫ X.hom = t) (hx₃ : x₃ ≫ X.hom = t)
    {Ω₁ Ω₂ Ω₃ : (X ⊗ X).left.Opens} (h₁ : IsLeftXDense X Ω₁) (h₂ : IsLeftXDense X Ω₂) (h₃ : IsLeftXDense X Ω₃) :
    ∃ y : OverSection X, rightGraph y (x₁ t₀) ∈ Ω₁ ∧ rightGraph y (x₂ t₀) ∈ Ω₂ ∧
      rightGraph y (x₃ t₀) ∈ Ω₃ := by
  let O₁ := fiberRightLift t t₀ x₁ hx₁ ⁻¹ᵁ Ω₁
  let O₂ := fiberRightLift t t₀ x₂ hx₂ ⁻¹ᵁ Ω₂
  let O₃ := fiberRightLift t t₀ x₃ hx₃ ⁻¹ᵁ Ω₃
  have : Nonempty (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}) :=
    ⟨(pullback.lift (T.fromSpecResidueField t₀ ≫ x₁) (𝟙 _) (by rw [Category.assoc, hx₁, Category.id_comp])) default⟩
  have hO : Nonempty (O₁ ⊓ O₂ ⊓ O₃ : (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}).Opens) :=
    let ⟨z, hz⟩ := (((dense_fiberRightLift_preimage _ t₀ _ hx₁ h₁).inter_of_isOpen_left
      (dense_fiberRightLift_preimage _ t₀ _ hx₂ h₂) O₁.isOpen).inter_of_isOpen_left
      (dense_fiberRightLift_preimage _ t₀ _ hx₃ h₃) (O₁ ⊓ O₂).isOpen).nonempty; ⟨⟨z, hz⟩⟩
  obtain ⟨y, hy⟩ := exists_section_of_nonempty_fiberBaseChange X hDense t t₀ (O₁ ⊓ O₂ ⊓ O₃) hO
  rw [Opens.mem_inf, Opens.mem_inf, fiberRightLift_apply, fiberRightLift_apply, fiberRightLift_apply] at hy
  exact ⟨y, hy.1.1, hy.1.2, hy.2⟩

def shiftDomOpen [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α : Option (OverSection X)) : (X ⊗ X).left.Opens :=
  match α with
  | none => L.rightShear.source
  | some a => L.rightShear.source ⊓ (L.leftShear.source.ι ''ᵁ
      ((L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X) ⁻¹ᵁ (L.leftTrans a).source))

lemma isLeftXDense_shiftDomOpen [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α : Option (OverSection X)) : IsLeftXDense X (shiftDomOpen L α) := by
  cases α with
  | none => exact L.leftXDense_rightShear_source
  | some a =>
    refine L.leftXDense_rightShear_source.inf (L.leftXDense_leftShear_source.image_of_isSDense ?_)
    exact (isLeftXDense_prodSnd_preimage (X := X) (L.leftTrans a).sDense_source).preimage_of_universallyOpen
      (h := L.leftShear.iso.hom ≫ L.leftShear.target.ι) (by rw [Category.assoc, L.leftShear_fst])

lemma mem_shiftTrans_source_of_rightGraph [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α : Option (OverSection X)) (y : OverSection X) {x : X.left}
    (hx : rightGraph y x ∈ shiftDomOpen L α) : x ∈ (L.shiftTrans α y).source := by
  rw [shiftTrans, compSBirationalIso_source]
  cases α with
  | none => exact ⟨⟨x, L.rightTrans_source y ▸ hx⟩, trivial, rfl⟩
  | some a =>
    obtain ⟨u, hu, hux⟩ := hx.2; obtain ⟨hrR, hmulR⟩ := L.rightTrans_eq_mul y
    let x₀ : (L.rightTrans y).source.toScheme := ⟨x, L.rightTrans_source y ▸ hx.1⟩
    refine ⟨x₀, ?_, rfl⟩
    change ((L.rightTrans y).iso.hom ≫ (L.rightTrans y).target.ι) x₀ ∈ (L.leftTrans a).source
    rw [congrArg (fun φ ↦ φ x₀) hmulR, Scheme.Hom.comp_apply]
    have hlift : IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans y).source.ι ≫ rightGraph y) hrR x₀ =
        (X ⊗ X).left.homOfLE L.leftShear_le u := L.mulDom.ι.isOpenEmbedding.injective
      (by rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac, ← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hux.symm)
    rw [hlift, ← Scheme.Hom.comp_apply, ← L.leftShear_snd]; exact hu

def transShift [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) : SBirationalIso X X :=
  compSBirationalIso (L.shiftTrans α y) (L.shiftTrans β y).symm

lemma transShift_source [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) :
    (transShift L α β y).source = (L.shiftTrans α y).source.ι ''ᵁ
      (((L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι) ⁻¹ᵁ (L.shiftTrans β y).target) :=
  compSBirationalIso_source _ _

private lemma transShift_target_eq [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) :
    (transShift L α β y).target = (transShift L β α y).source := by
  dsimp only [transShift]; rw [compSBirationalIso_target, compSBirationalIso_source]; rfl

lemma transShift_spec [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) :
    ∃ (h₁ : (transShift L α β y).source ≤ (L.shiftTrans α y).source)
      (h₂ : (transShift L α β y).target ≤ (L.shiftTrans β y).source),
      (transShift L α β y).iso.hom ≫ X.left.homOfLE h₂ ≫
          (L.shiftTrans β y).iso.hom ≫ (L.shiftTrans β y).target.ι =
        X.left.homOfLE h₁ ≫ (L.shiftTrans α y).iso.hom ≫ (L.shiftTrans α y).target.ι :=
  compSBirationalIso_spec (L.shiftTrans α y) (L.shiftTrans β y).symm

lemma transShift_le [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) :
    (transShift L α β y).source ≤ L.transDom α β :=
  le_iSup (fun y' ↦ (transShift L α β y').source) y

lemma transDom_hom_ext [Smooth X.hom] {L : StrictBirationalGroupLaw X}
    {α β : Option (OverSection X)} {Z : Scheme.{u}} {f g : (L.transDom α β).toScheme ⟶ Z}
    (h : ∀ y : OverSection X, X.left.homOfLE (transShift_le L α β y) ≫ f =
      X.left.homOfLE (transShift_le L α β y) ≫ g) : f = g := by
  let 𝒰 : (L.transDom α β).toScheme.OpenCover :=
    { I₀ := OverSection X, X y := (transShift L α β y).source.toScheme
      f y := X.left.homOfLE (transShift_le L α β y)
      mem₀ := by rw [Scheme.presieve₀_mem_precoverage_iff]; exact ⟨fun x ↦
        let ⟨y, hy⟩ := Opens.mem_iSup.mp x.2; ⟨y, ⟨x.1, hy⟩, Subtype.ext (by simp)⟩, inferInstance⟩ }
  exact 𝒰.hom_ext f g h

lemma transShift_agree [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) (y₁ y₂ : OverSection X) :
    X.left.homOfLE (inf_le_left : (transShift L α β y₁).source ⊓ (transShift L α β y₂).source ≤
        (transShift L α β y₁).source) ≫
      (transShift L α β y₁).iso.hom ≫ (transShift L α β y₁).target.ι =
    X.left.homOfLE (inf_le_right : (transShift L α β y₁).source ⊓ (transShift L α β y₂).source ≤
        (transShift L α β y₂).source) ≫
      (transShift L α β y₂).iso.hom ≫ (transShift L α β y₂).target.ι := by
  dsimp only [transShift]
  simpa only [SBirationalIso.toPartialMap] using SPartialMap.restrict_eq_of_equiv
    (SRationalMap.mk_eq_iff.mp
      ((L.mk_comp_shiftTrans_symm_eq α β y₁).trans (L.mk_comp_shiftTrans_symm_eq α β y₂).symm))

def transMapPair [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    { f : (L.transDom α β).toScheme ⟶ X.left // ∀ y : OverSection X,
      X.left.homOfLE (transShift_le L α β y) ≫ f =
        (transShift L α β y).iso.hom ≫ (transShift L α β y).target.ι } :=
  let 𝒰 : (L.transDom α β).toScheme.OpenCover :=
    { I₀ := OverSection X
      X y := (transShift L α β y).source.toScheme
      f y := X.left.homOfLE (transShift_le L α β y)
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]; refine ⟨fun x ↦ ?_, inferInstance⟩
        obtain ⟨y, hy⟩ := Opens.mem_iSup.mp x.2
        exact ⟨y, ⟨x.1, hy⟩, Subtype.ext (by simp)⟩ }
  ⟨𝒰.glueMorphisms
    (fun y ↦ (transShift L α β y).iso.hom ≫ (transShift L α β y).target.ι) (fun y₁ y₂ ↦ by
      have hcond : pullback.fst (𝒰.f y₁) (𝒰.f y₂) ≫ (transShift L α β y₁).source.ι =
          pullback.snd (𝒰.f y₁) (𝒰.f y₂) ≫ (transShift L α β y₂).source.ι := by
        have hc := congrArg (· ≫ (L.transDom α β).ι) (pullback.condition (f := 𝒰.f y₁) (g := 𝒰.f y₂))
        dsimp only [𝒰] at hc
        rwa [Category.assoc, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι] at hc
      have hrange : Set.range (pullback.fst (𝒰.f y₁) (𝒰.f y₂) ≫ (transShift L α β y₁).source.ι) ⊆
          Set.range ((transShift L α β y₁).source ⊓ (transShift L α β y₂).source).ι := by
        rintro _ ⟨p, rfl⟩; rw [Scheme.Opens.range_ι]
        refine ⟨(pullback.fst (𝒰.f y₁) (𝒰.f y₂) p).2, ?_⟩
        rw [congrArg (fun φ ↦ φ p) hcond]; exact (pullback.snd (𝒰.f y₁) (𝒰.f y₂) p).2
      let invW := IsOpenImmersion.lift
        ((transShift L α β y₁).source ⊓ (transShift L α β y₂).source).ι _ hrange
      have h1 : invW ≫ X.left.homOfLE inf_le_left = pullback.fst (𝒰.f y₁) (𝒰.f y₂) := by
        rw [← cancel_mono (transShift L α β y₁).source.ι, Category.assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.lift_fac]
      have h2 : invW ≫ X.left.homOfLE inf_le_right = pullback.snd (𝒰.f y₁) (𝒰.f y₂) := by
        rw [← cancel_mono (transShift L α β y₂).source.ι, Category.assoc, Scheme.homOfLE_ι,
          IsOpenImmersion.lift_fac, hcond]
      rw [← h1, ← h2, Category.assoc, Category.assoc]
      exact congrArg (invW ≫ ·) (transShift_agree L α β y₁ y₂)),
    fun y ↦ 𝒰.ι_glueMorphisms _ _ y⟩

def transMap [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    (L.transDom α β).toScheme ⟶ X.left :=
  (transMapPair L α β).1

lemma transMap_shift [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) (y : OverSection X) :
    X.left.homOfLE (transShift_le L α β y) ≫ transMap L α β =
      (transShift L α β y).iso.hom ≫ (transShift L α β y).target.ι :=
  (transMapPair L α β).2 y

def transHom [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    (L.transDom α β).toScheme ⟶ (L.transDom β α).toScheme :=
  IsOpenImmersion.lift (L.transDom β α).ι (transMap L α β) (by
    rintro _ ⟨x, rfl⟩; obtain ⟨y, hy⟩ := Opens.mem_iSup.mp x.2
    let x₀ : (transShift L α β y).source.toScheme := ⟨x.1, hy⟩
    have hx : x = X.left.homOfLE (transShift_le L α β y) x₀ := Subtype.ext (by simp [x₀])
    rw [hx, ← Scheme.Hom.comp_apply, transMap_shift, Scheme.Hom.comp_apply, Scheme.Opens.range_ι]
    exact transShift_le L β α y (transShift_target_eq L α β y ▸ ((transShift L α β y).iso.hom x₀).2))

lemma transHom_ι [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    transHom L α β ≫ (L.transDom β α).ι = transMap L α β :=
  IsOpenImmersion.lift_fac _ _ _

lemma transHom_inv [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    transHom L α β ≫ transHom L β α = 𝟙 (L.transDom α β).toScheme := by
  rw [← cancel_mono (L.transDom α β).ι, Category.id_comp]
  apply transDom_hom_ext; intro y
  let y' : OverSection X := y
  have htgt := transShift_target_eq L α β y'
  have h1 : X.left.homOfLE (transShift_le L α β y') ≫ transHom L α β =
      (transShift L α β y').iso.hom ≫ X.left.homOfLE (htgt.le.trans (transShift_le L β α y')) := by
    rw [← cancel_mono (L.transDom β α).ι, Category.assoc, transHom_ι, transMap_shift,
      Category.assoc, Scheme.homOfLE_ι]
  have h2 : X.left.homOfLE (htgt.le.trans (transShift_le L β α y')) ≫ transMap L β α =
      X.left.homOfLE htgt.le ≫ (transShift L β α y').iso.hom ≫ (transShift L β α y').target.ι := by
    rw [← Scheme.homOfLE_homOfLE_assoc _ htgt.le (transShift_le L β α y'), transMap_shift]
  rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, transHom_ι, Category.assoc, h2]
  obtain ⟨h₁, h₂, he₁⟩ := transShift_spec L α β y'
  obtain ⟨h₁', h₂', he₂⟩ := transShift_spec L β α y'
  have hle_eq : (transShift L α β y').iso.hom ≫ X.left.homOfLE htgt.le ≫
      (transShift L β α y').iso.hom ≫ X.left.homOfLE h₂' = X.left.homOfLE h₁ := by
    rw [← cancel_mono ((L.shiftTrans α y').iso.hom ≫ (L.shiftTrans α y').target.ι)]
    simp only [Category.assoc]
    rw [he₂, Scheme.homOfLE_homOfLE_assoc _ htgt.le h₁', ← he₁]
  rw [← Scheme.homOfLE_ι (X := X.left) h₂', reassoc_of% hle_eq, Scheme.homOfLE_ι, Scheme.homOfLE_ι]

def transIso [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    (L.transDom α β).toScheme ≅ (L.transDom β α).toScheme :=
  ⟨transHom L α β, transHom L β α, transHom_inv L α β, transHom_inv L β α⟩

lemma transIso_hom_ι [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    (transIso L α β).hom ≫ (L.transDom β α).ι = transMap L α β :=
  transHom_ι L α β

lemma transIso_over [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X) (α β : Option (OverSection X)) :
    (transIso L α β).hom ≫ (L.transDom β α).ι ≫ X.hom = (L.transDom α β).ι ≫ X.hom := by
  rw [← Category.assoc, transIso_hom_ι]
  apply transDom_hom_ext; intro y
  rw [reassoc_of% (transMap_shift L α β y), (transShift L α β y).over, ← Category.assoc, Scheme.homOfLE_ι]


end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
