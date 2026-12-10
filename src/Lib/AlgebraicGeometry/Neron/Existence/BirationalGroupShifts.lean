module

public import Lib.AlgebraicGeometry.Neron.Existence.BirationalGroupLaw
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Translations, Shift Open Immersions, and Slice Associativity (BLR §5.2/1–2)

Provides concrete (non-opaque) left and right translations, composite shift open immersions
`h_{α, y}(x) = α (x y)`, base-change section picking, and slice-associativity compatibility for a
strict `S`-birational group law `L` on a smooth, separated, reduced `S`-scheme `X`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. Sections and fibrewise-dense sections -/

/-- The type of global `S`-sections of `X : Over S`. -/
abbrev OverSection {S : Scheme.{u}} (X : Over S) : Type u :=
  { a : S ⟶ X.left // a ≫ X.hom = 𝟙 S }

/-- An `S`-scheme `X` has **fibrewise-dense `S`-sections** if every nonempty open of every fibre
of `X ⟶ S` contains the value of some global `S`-section. -/
def HasFiberwiseDenseSections {S : Scheme.{u}} (X : Over S) : Prop :=
  ∀ (s : S) (U : X.left.Opens), (∃ x ∈ U, X.hom x = s) → ∃ a : OverSection X, a.1 s ∈ U

/-- **Base-change section picking:** if `X` has fibrewise-dense `S`-sections and `O` is a nonempty
open of the base change `X ×_S Spec κ(t₀)` for a point `t₀ : T` over `t : T ⟶ S`, then there
exists an `S`-section `a : OverSection X` whose induced `κ(t₀)`-point lies in `O`. -/
theorem exists_section_of_nonempty_fiberBaseChange {S : Scheme.{u}} (X : Over S)
    (hSec : HasFiberwiseDenseSections X) {T : Scheme.{u}} (t : T ⟶ S) (t₀ : T)
    (O : (pullback X.hom (T.fromSpecResidueField t₀ ≫ t) : Scheme.{u}).Opens)
    (hO : Nonempty O) :
    ∃ a : OverSection X,
      (pullback.lift (f := X.hom) (g := T.fromSpecResidueField t₀ ≫ t)
        (T.fromSpecResidueField t₀ ≫ t ≫ a.1) (𝟙 (Spec (T.residueField t₀)))
        (by simp [Category.assoc, a.2])) default ∈ O := by
  let s := t t₀; let φ := Spec.map (t.residueFieldMap t₀); have hφ : φ ≫ S.fromSpecResidueField s = T.fromSpecResidueField t₀ ≫ t := t.SpecMap_residueFieldMap_fromSpecResidueField t₀
  let e : pullback (pullback.snd X.hom (S.fromSpecResidueField s)) φ ≅ pullback X.hom (T.fromSpecResidueField t₀ ≫ t) := pullbackLeftPullbackSndIso X.hom (S.fromSpecResidueField s) φ ≪≫ pullback.congrHom rfl hφ
  let p := pullback.fst (pullback.snd X.hom (S.fromSpecResidueField s)) φ; let O' := e.hom ⁻¹ᵁ O
  have hz : e.inv hO.some.1 ∈ O' := by change e.hom (e.inv hO.some.1) ∈ O; rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; exact hO.some.2
  obtain ⟨U, hU, hUeq⟩ := (X.hom.fiberι s).isEmbedding.isInducing.isOpen_iff.mp (p.isOpenMap _ O'.isOpen)
  obtain ⟨a, haU⟩ := hSec s ⟨U, hU⟩ ⟨_, show X.hom.fiberι s _ ∈ U from (Set.ext_iff.mp hUeq _).mpr ⟨_, hz, rfl⟩, (show X.hom.fiberι s (p (e.inv hO.some.1)) ∈ X.hom ⁻¹' {s} from X.hom.range_fiberι s ▸ Set.mem_range_self _)⟩
  let a_s : Spec (S.residueField s) ⟶ pullback X.hom (S.fromSpecResidueField s) := pullback.lift (S.fromSpecResidueField s ≫ a.1) (𝟙 _) (by simp [Category.assoc, a.2])
  have has_fst : a_s ≫ pullback.fst X.hom (S.fromSpecResidueField s) = S.fromSpecResidueField s ≫ a.1 := pullback.lift_fst _ _ _; have has_snd : a_s ≫ pullback.snd X.hom (S.fromSpecResidueField s) = 𝟙 _ := pullback.lift_snd _ _ _
  have has_val : X.hom.fiberι s (a_s default) = a.1 s := by change (pullback.fst X.hom (S.fromSpecResidueField s)) (a_s default) = a.1 s; rw [← Scheme.Hom.comp_apply, has_fst, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  obtain ⟨w, hwO', hpw⟩ : a_s default ∈ p '' (O' : Set _) := (Set.ext_iff.mp hUeq _).mp (show X.hom.fiberι s (a_s default) ∈ U by rw [has_val]; exact haU)
  let q : Spec (T.residueField t₀) ⟶ pullback (pullback.snd X.hom (S.fromSpecResidueField s)) φ := pullback.lift (φ ≫ a_s) (𝟙 _) (by rw [Category.assoc, has_snd, Category.comp_id, Category.id_comp])
  have hpq : p (q default) = a_s default := by rw [← Scheme.Hom.comp_apply, show q ≫ p = φ ≫ a_s from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply, Subsingleton.elim (φ default) default]
  let ep : pullback p a_s ≅ Spec (T.residueField t₀) := pullbackSymmetry p a_s ≪≫ pullbackRightPullbackFstIso (pullback.snd X.hom (S.fromSpecResidueField s)) φ a_s ≪≫ pullback.congrHom has_snd rfl ≪≫ asIso (pullback.snd (𝟙 _) φ)
  have : Subsingleton (pullback p a_s : Scheme.{u}) := ep.hom.homeomorph.injective.subsingleton
  have hsub : (p ⁻¹' {a_s default}).Subsingleton := by rw [← Set.range_unique, ← Scheme.Pullback.range_fst]; exact Set.subsingleton_range _
  have hqe : q ≫ e.hom = pullback.lift (T.fromSpecResidueField t₀ ≫ t ≫ a.1) (𝟙 _) (by simp [Category.assoc, a.2]) := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, show e.hom ≫ pullback.fst _ _ = p ≫ pullback.fst X.hom _ by dsimp [e, pullback.congrHom, p]; simp, show q ≫ p ≫ pullback.fst X.hom _ = (q ≫ p) ≫ _ from (Category.assoc _ _ _).symm, show q ≫ p = φ ≫ a_s from pullback.lift_fst _ _ _, Category.assoc, has_fst, reassoc_of% hφ]
    · rw [pullback.lift_snd, Category.assoc, show e.hom ≫ pullback.snd _ _ = pullback.snd _ _ by dsimp [e, pullback.congrHom]; simp, pullback.lift_snd]
  exact ⟨a, by rw [← hqe, Scheme.Hom.comp_apply]; exact hsub hpq hpw ▸ hwO'⟩

/-! ### 2. Concrete left/right translations and `SBirationalIso` composition -/

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

/-- Graph morphism `X ⟶ X ×_S X`, `x ↦ (a(f(x)), x)` for an `S`-section `a`. -/
def leftGraph (a : OverSection X) : X.left ⟶ (X ⊗ X).left :=
  pullback.lift (X.hom ≫ a.1) (𝟙 X.left)
    (by rw [Category.assoc, a.2, Category.comp_id, Category.id_comp])

/-- Graph morphism `X ⟶ X ×_S X`, `x ↦ (x, y(f(x)))` for an `S`-section `y`. -/
def rightGraph (y : OverSection X) : X.left ⟶ (X ⊗ X).left :=
  pullback.lift (𝟙 X.left) (X.hom ≫ y.1)
    (by rw [Category.assoc, y.2, Category.comp_id, Category.id_comp])

private theorem exists_graphTrans_pinned (L : StrictBirationalGroupLaw X) (a : OverSection X) (γ : X.left ⟶ (X ⊗ X).left) (pFix pVar : (X ⊗ X).left ⟶ X.left)
    (hγFix : γ ≫ pFix = X.hom ≫ a.1) (hγVar : γ ≫ pVar = 𝟙 X.left) (hpVar : pVar ≫ X.hom = (X ⊗ X).hom) (hpFix : pFix ≫ X.hom = (X ⊗ X).hom)
    (hext : ∀ {Z : Scheme.{u}} {f g : Z ⟶ (X ⊗ X).left}, f ≫ pFix = g ≫ pFix → f ≫ pVar = g ≫ pVar → f = g) (sh : SBirationalIso (X ⊗ X) (X ⊗ X))
    (hsh_le : sh.source ≤ L.mulDom) (hsh_fix : sh.iso.hom ≫ sh.target.ι ≫ pFix = sh.source.ι ≫ pFix) (hsh_var : sh.iso.hom ≫ sh.target.ι ≫ pVar = (X ⊗ X).left.homOfLE hsh_le ≫ L.mulHom) (hdSrc : IsSDense pFix sh.source) (hdTgt : IsSDense pFix sh.target) :
    ∃ (e : SBirationalIso X X), e.source = γ ⁻¹ᵁ sh.source ∧ e.target = γ ⁻¹ᵁ sh.target ∧ ∃ hr : Set.range (e.source.ι ≫ γ) ⊆ Set.range L.mulDom.ι, e.iso.hom ≫ e.target.ι = IsOpenImmersion.lift L.mulDom.ι (e.source.ι ≫ γ) hr ≫ L.mulHom := by
  have hpb : IsPullback γ X.hom pFix a.1 := ⟨⟨hγFix⟩, ⟨PullbackCone.IsLimit.mk _ (·.fst ≫ pVar)
    (fun s ↦ hext (by rw [Category.assoc, hγFix, Category.assoc, ← Category.assoc pVar, hpVar, ← hpFix, Category.assoc, reassoc_of% s.condition, ← Category.assoc a.1 X.hom a.1, a.2, Category.id_comp, s.condition]) (by rw [Category.assoc, hγVar, Category.comp_id]))
    (fun s ↦ by rw [Category.assoc, hpVar, ← hpFix, reassoc_of% s.condition, a.2, Category.comp_id]) (fun s m hm _ ↦ by rw [← hm, Category.assoc, hγVar, Category.comp_id])⟩⟩
  have hdense : ∀ {Ω : (X ⊗ X).left.Opens}, IsSDense pFix Ω → IsSDense X.hom (γ ⁻¹ᵁ Ω) := fun {Ω} hΩ s ↦ by
    have : IsIso (a.1.residueFieldMap s) := by
      rw [ConcreteCategory.isIso_iff_bijective]; refine ⟨(a.1.residueFieldMap s).hom.injective, fun y ↦ ?_⟩
      have hs : X.hom (a.1 s) = s := by rw [← Scheme.Hom.comp_apply, a.2]; rfl
      have hc : X.hom.residueFieldMap (a.1 s) ≫ a.1.residueFieldMap s = (S.residueFieldCongr hs).hom := by rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr a.2 s]; simp
      refine ⟨X.hom.residueFieldMap (a.1 s) ((S.residueFieldCongr hs).inv y), ?_⟩
      change (X.hom.residueFieldMap (a.1 s) ≫ a.1.residueFieldMap s) _ = _; rw [hc, ← ConcreteCategory.comp_apply, Scheme.residueFieldCongr_inv, Scheme.residueFieldCongr_trans_hom, Scheme.residueFieldCongr_refl]; rfl
    let hs : X.hom.fiber s ⟶ pFix.fiber (a.1 s) := pullback.map X.hom (S.fromSpecResidueField s) pFix (X.left.fromSpecResidueField (a.1 s)) γ (Spec.map (a.1.residueFieldMap s)) a.1 hpb.w.symm (by simp)
    have : IsIso hs := (isPullback_fiberToSpecResidueField_of_isPullback hpb s).isIso_fst_of_isIso
    have heq : X.hom.fiberι s ⁻¹' ((γ ⁻¹ᵁ Ω : X.left.Opens) : Set X.left) = hs ⁻¹' (pFix.fiberι (a.1 s) ⁻¹' (Ω : Set (X ⊗ X).left)) := by
      ext x; have hx : pFix.fiberι (a.1 s) (hs x) = γ (X.hom.fiberι s x) := by rw [← Scheme.Hom.comp_apply, show hs ≫ pFix.fiberι (a.1 s) = X.hom.fiberι s ≫ γ from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
      exact iff_of_eq (congrArg (· ∈ (Ω : Set (X ⊗ X).left)) hx.symm)
    rw [heq]; exact (hΩ (a.1 s)).preimage hs.isOpenMap
  let res : ∀ Ω : (X ⊗ X).left.Opens, (γ ⁻¹ᵁ Ω).toScheme ⟶ Ω.toScheme := fun Ω ↦ IsOpenImmersion.lift Ω.ι ((γ ⁻¹ᵁ Ω).ι ≫ γ) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
  have hres : ∀ Ω, res Ω ≫ Ω.ι = (γ ⁻¹ᵁ Ω).ι ≫ γ := fun Ω ↦ IsOpenImmersion.lift_fac _ _ _
  have hlift_eq : ∀ {Ω₁ Ω₂ : (X ⊗ X).left.Opens} (φ : Ω₁.toScheme ⟶ Ω₂.toScheme), φ ≫ Ω₂.ι ≫ (X ⊗ X).hom = Ω₁.ι ≫ (X ⊗ X).hom → φ ≫ Ω₂.ι ≫ pFix = Ω₁.ι ≫ pFix →
      (res Ω₁ ≫ φ ≫ Ω₂.ι ≫ pVar) ≫ γ = res Ω₁ ≫ φ ≫ Ω₂.ι := fun {Ω₁ Ω₂} φ hφo hφf ↦ hext (by
        have hh : (res Ω₁ ≫ φ ≫ Ω₂.ι ≫ pVar) ≫ X.hom = (γ ⁻¹ᵁ Ω₁).ι ≫ X.hom := by simp only [Category.assoc]; rw [hpVar, hφo, ← Category.assoc, hres, Category.assoc, ← hpVar, reassoc_of% hγVar]
        rw [Category.assoc, hγFix, ← Category.assoc, hh, Category.assoc, ← hγFix, ← Category.assoc, ← hres, Category.assoc, ← hφf, Category.assoc, Category.assoc]) (by simp [hγVar])
  let restr : ∀ {Ω₁ Ω₂ : (X ⊗ X).left.Opens} (φ : Ω₁.toScheme ⟶ Ω₂.toScheme), φ ≫ Ω₂.ι ≫ (X ⊗ X).hom = Ω₁.ι ≫ (X ⊗ X).hom → φ ≫ Ω₂.ι ≫ pFix = Ω₁.ι ≫ pFix → ((γ ⁻¹ᵁ Ω₁).toScheme ⟶ (γ ⁻¹ᵁ Ω₂).toScheme) := fun {Ω₁ Ω₂} φ hφo hφf ↦
    IsOpenImmersion.lift (γ ⁻¹ᵁ Ω₂).ι (res Ω₁ ≫ φ ≫ Ω₂.ι ≫ pVar) (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; change γ ((res Ω₁ ≫ φ ≫ Ω₂.ι ≫ pVar) u) ∈ Ω₂; rw [← Scheme.Hom.comp_apply, hlift_eq φ hφo hφf, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]; exact (φ (res Ω₁ u)).2)
  have hinv_fix : sh.iso.inv ≫ sh.source.ι ≫ pFix = sh.target.ι ≫ pFix := by rw [← hsh_fix, Iso.inv_hom_id_assoc]
  let homUV := restr sh.iso.hom sh.over hsh_fix; let invVU := restr sh.iso.inv sh.symm.over hinv_fix
  have hUV_ι : homUV ≫ (γ ⁻¹ᵁ sh.target).ι = res sh.source ≫ sh.iso.hom ≫ sh.target.ι ≫ pVar := IsOpenImmersion.lift_fac _ _ _; have hVU_ι : invVU ≫ (γ ⁻¹ᵁ sh.source).ι = res sh.target ≫ sh.iso.inv ≫ sh.source.ι ≫ pVar := IsOpenImmersion.lift_fac _ _ _
  have hUV_res : homUV ≫ res sh.target = res sh.source ≫ sh.iso.hom := by rw [← cancel_mono sh.target.ι, Category.assoc, hres, ← Category.assoc, hUV_ι, hlift_eq sh.iso.hom sh.over hsh_fix, Category.assoc]
  have hVU_res : invVU ≫ res sh.source = res sh.target ≫ sh.iso.inv := by rw [← cancel_mono sh.source.ι, Category.assoc, hres, ← Category.assoc, hVU_ι, hlift_eq sh.iso.inv sh.symm.over hinv_fix, Category.assoc]
  let e : SBirationalIso X X :=
    { source := γ ⁻¹ᵁ sh.source, sDense_source := hdense hdSrc, target := γ ⁻¹ᵁ sh.target, sDense_target := hdense hdTgt
      iso := ⟨homUV, invVU, by rw [← cancel_mono (γ ⁻¹ᵁ sh.source).ι, Category.assoc, hVU_ι, ← Category.assoc, hUV_res, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hres, hγVar, Category.comp_id, Category.id_comp],
        by rw [← cancel_mono (γ ⁻¹ᵁ sh.target).ι, Category.assoc, hUV_ι, ← Category.assoc, hVU_res, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hres, hγVar, Category.comp_id, Category.id_comp]⟩
      over := by dsimp only; rw [← Category.assoc, hUV_ι, Category.assoc, Category.assoc, Category.assoc, hpVar, sh.over, ← Category.assoc, hres, Category.assoc, ← hpVar, reassoc_of% hγVar] }
  have hr : Set.range (e.source.ι ≫ γ) ⊆ Set.range L.mulDom.ι := by change Set.range ((γ ⁻¹ᵁ sh.source).ι ≫ γ) ⊆ Set.range L.mulDom.ι; rw [← hres, ← Scheme.homOfLE_ι (X := (X ⊗ X).left) hsh_le]; rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  refine ⟨e, rfl, rfl, hr, ?_⟩; rw [show IsOpenImmersion.lift L.mulDom.ι (e.source.ι ≫ γ) hr = res sh.source ≫ (X ⊗ X).left.homOfLE hsh_le by rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac, Category.assoc, Scheme.homOfLE_ι, hres]]; exact hUV_ι.trans (by rw [hsh_var, Category.assoc])

/-- Pinned left translation `x ↦ m(a, x)` with exact source `leftGraph a ⁻¹ᵁ L.leftShear.source`
and target `leftGraph a ⁻¹ᵁ L.leftShear.target`. -/
theorem exists_leftTrans_pinned [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (a : OverSection X) :
    ∃ (e : SBirationalIso X X),
      e.source = leftGraph a ⁻¹ᵁ L.leftShear.source ∧
      e.target = leftGraph a ⁻¹ᵁ L.leftShear.target ∧
      ∃ hr : Set.range (e.source.ι ≫ leftGraph a) ⊆ Set.range L.mulDom.ι,
        e.iso.hom ≫ e.target.ι =
          IsOpenImmersion.lift L.mulDom.ι (e.source.ι ≫ leftGraph a) hr ≫ L.mulHom :=
  exists_graphTrans_pinned L a (leftGraph a) (prodFst X) (prodSnd X) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    (Over.w (CartesianMonoidalCategory.snd X X)) (Over.w (CartesianMonoidalCategory.fst X X)) (fun h1 h2 ↦ pullback.hom_ext h1 h2)
    L.leftShear L.leftShear_le L.leftShear_fst L.leftShear_snd L.leftXDense_leftShear_source L.leftXDense_leftShear_target

/-- Pinned right translation `x ↦ m(x, y)` with exact source `rightGraph y ⁻¹ᵁ L.rightShear.source`
and target `rightGraph y ⁻¹ᵁ L.rightShear.target`. -/
theorem exists_rightTrans_pinned [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (y : OverSection X) :
    ∃ (e : SBirationalIso X X),
      e.source = rightGraph y ⁻¹ᵁ L.rightShear.source ∧
      e.target = rightGraph y ⁻¹ᵁ L.rightShear.target ∧
      ∃ hr : Set.range (e.source.ι ≫ rightGraph y) ⊆ Set.range L.mulDom.ι,
        e.iso.hom ≫ e.target.ι =
          IsOpenImmersion.lift L.mulDom.ι (e.source.ι ≫ rightGraph y) hr ≫ L.mulHom :=
  exists_graphTrans_pinned L y (rightGraph y) (prodSnd X) (prodFst X) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
    (Over.w (CartesianMonoidalCategory.fst X X)) (Over.w (CartesianMonoidalCategory.snd X X)) (fun h1 h2 ↦ pullback.hom_ext h2 h1)
    L.rightShear L.rightShear_le L.rightShear_snd L.rightShear_fst L.rightXDense_rightShear_source L.rightXDense_rightShear_target

/-- Left translation `x ↦ m(a, x)` pinned to `leftGraph a ⁻¹ᵁ L.leftShear.{source,target}`. -/
def leftTrans [Smooth X.hom] (L : StrictBirationalGroupLaw X) (a : OverSection X) :
    SBirationalIso X X :=
  (L.exists_leftTrans_pinned a).choose

theorem leftTrans_source [Smooth X.hom] (L : StrictBirationalGroupLaw X) (a : OverSection X) :
    (L.leftTrans a).source = leftGraph a ⁻¹ᵁ L.leftShear.source :=
  (L.exists_leftTrans_pinned a).choose_spec.1

theorem leftTrans_target [Smooth X.hom] (L : StrictBirationalGroupLaw X) (a : OverSection X) :
    (L.leftTrans a).target = leftGraph a ⁻¹ᵁ L.leftShear.target :=
  (L.exists_leftTrans_pinned a).choose_spec.2.1

theorem leftTrans_eq_mul [Smooth X.hom] (L : StrictBirationalGroupLaw X) (a : OverSection X) :
    ∃ hr : Set.range ((L.leftTrans a).source.ι ≫ leftGraph a) ⊆ Set.range L.mulDom.ι,
      (L.leftTrans a).iso.hom ≫ (L.leftTrans a).target.ι =
        IsOpenImmersion.lift L.mulDom.ι ((L.leftTrans a).source.ι ≫ leftGraph a) hr ≫ L.mulHom :=
  (L.exists_leftTrans_pinned a).choose_spec.2.2

/-- Right translation `x ↦ m(x, y)` pinned to `rightGraph y ⁻¹ᵁ L.rightShear.{source,target}`. -/
def rightTrans [Smooth X.hom] (L : StrictBirationalGroupLaw X) (y : OverSection X) :
    SBirationalIso X X :=
  (L.exists_rightTrans_pinned y).choose

theorem rightTrans_source [Smooth X.hom] (L : StrictBirationalGroupLaw X) (y : OverSection X) :
    (L.rightTrans y).source = rightGraph y ⁻¹ᵁ L.rightShear.source :=
  (L.exists_rightTrans_pinned y).choose_spec.1

theorem rightTrans_target [Smooth X.hom] (L : StrictBirationalGroupLaw X) (y : OverSection X) :
    (L.rightTrans y).target = rightGraph y ⁻¹ᵁ L.rightShear.target :=
  (L.exists_rightTrans_pinned y).choose_spec.2.1

theorem rightTrans_eq_mul [Smooth X.hom] (L : StrictBirationalGroupLaw X) (y : OverSection X) :
    ∃ hr : Set.range ((L.rightTrans y).source.ι ≫ rightGraph y) ⊆ Set.range L.mulDom.ι,
      (L.rightTrans y).iso.hom ≫ (L.rightTrans y).target.ι =
        IsOpenImmersion.lift L.mulDom.ι ((L.rightTrans y).source.ι ≫ rightGraph y) hr ≫ L.mulHom :=
  (L.exists_rightTrans_pinned y).choose_spec.2.2

/-- The identity `S`-birational isomorphism `X ⤏ X` on `⊤`. -/
def idSBirationalIso (X : Over S) : SBirationalIso X X where
  source := ⊤
  sDense_source := IsSDense.top X.hom
  target := ⊤
  sDense_target := IsSDense.top X.hom
  iso := Iso.refl _
  over := by simp

/-- Left translation by `α : Option (OverSection X)`: identity for `none`, `leftTrans L a` for
`some a`. -/
def optLeftTrans [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α : Option (OverSection X)) : SBirationalIso X X :=
  match α with
  | none => idSBirationalIso X
  | some a => L.leftTrans a

/-- Composition of two `S`-birational isomorphisms `e₁ : X ⤏ X` and `e₂ : X ⤏ X` (`e₂ ∘ e₁`). -/
theorem exists_compSBirationalIso (e₁ e₂ : SBirationalIso X X) :
    ∃ e : SBirationalIso X X,
      e.source = e₁.source.ι ''ᵁ ((e₁.iso.hom ≫ e₁.target.ι) ⁻¹ᵁ e₂.source) ∧
      e.target = e₂.target.ι ''ᵁ ((e₂.iso.inv ≫ e₂.source.ι) ⁻¹ᵁ e₁.target) ∧
      ∃ (h₁ : e.source ≤ e₁.source) (h₂ : e.target ≤ e₂.target),
        e.iso.hom ≫ X.left.homOfLE h₂ ≫ e₂.iso.inv ≫ e₂.source.ι =
          X.left.homOfLE h₁ ≫ e₁.iso.hom ≫ e₁.target.ι := by
  let f₁ := e₁.iso.hom ≫ e₁.target.ι; let f₂ := e₂.iso.inv ≫ e₂.source.ι; let i₁ := (f₁ ∣_ e₂.source) ≫ e₂.source.ι; let i₂ := (f₂ ∣_ e₁.target) ≫ e₁.target.ι
  have hrange : Set.range i₁ = Set.range i₂ := by
    have hr : ∀ {U V W : X.left.Opens} (φ : U.toScheme ≅ V.toScheme), Set.range (((φ.hom ≫ V.ι) ∣_ W) ≫ W.ι) = (V : Set X.left) ∩ (W : Set X.left) := fun {U V W} φ ↦ by
      rw [morphismRestrict_ι]; ext x; simp only [Set.mem_range, Scheme.Hom.comp_apply, Set.mem_inter_iff]
      refine ⟨fun ⟨u, hu⟩ ↦ ⟨hu ▸ (φ.hom u.1).2, hu ▸ u.2⟩, fun ⟨hxV, hxW⟩ ↦ ?_⟩
      let y : V.toScheme := ⟨x, hxV⟩; have hfu : (φ.hom ≫ V.ι) (φ.inv y) = x := congrArg (fun ψ : V.toScheme ⟶ V.toScheme ↦ V.ι (ψ y)) φ.inv_hom_id
      exact ⟨⟨φ.inv y, show (φ.hom ≫ V.ι) _ ∈ W by rwa [hfu]⟩, hfu⟩
    exact (hr e₁.iso).trans ((Set.inter_comm _ _).trans (hr e₂.iso.symm).symm)
  let mid := IsOpenImmersion.isoOfRangeEq i₁ i₂ hrange
  let e : SBirationalIso X X :=
    { source := e₁.source.ι ''ᵁ (f₁ ⁻¹ᵁ e₂.source), target := e₂.target.ι ''ᵁ (f₂ ⁻¹ᵁ e₁.target), iso := (e₁.source.ι.isoImage _).symm ≪≫ mid ≪≫ e₂.target.ι.isoImage _
      sDense_source := e₁.sDense_source.image_of_isSDense (e₂.sDense_source.preimage_of_universallyOpen (by rw [Category.assoc]; exact e₁.over))
      sDense_target := e₂.sDense_target.image_of_isSDense (e₁.sDense_target.preimage_of_universallyOpen (by rw [Category.assoc]; exact e₂.symm.over))
      over := by
        have hmid : mid.hom ≫ i₂ = i₁ := IsOpenImmersion.isoOfRangeEq_hom_fac i₁ i₂ hrange
        have h2 : i₂ ≫ X.hom = (f₂ ⁻¹ᵁ e₁.target).ι ≫ e₂.target.ι ≫ X.hom := by dsimp [i₂]; rw [Category.assoc, morphismRestrict_ι_assoc, Category.assoc]; exact congrArg (_ ≫ ·) e₂.symm.over
        have h1 : i₁ ≫ X.hom = (f₁ ⁻¹ᵁ e₂.source).ι ≫ e₁.source.ι ≫ X.hom := by dsimp [i₁]; rw [Category.assoc, morphismRestrict_ι_assoc, Category.assoc, e₁.over]
        dsimp only [Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc, Category.assoc, Scheme.Hom.isoImage_hom_ι_assoc, ← h2, reassoc_of% hmid, h1, Scheme.Hom.isoImage_inv_ι_assoc] }
  have h₁ : e.source ≤ e₁.source := fun _ ⟨u, _, hx⟩ ↦ hx ▸ u.2; have h₂ : e.target ≤ e₂.target := fun _ ⟨v, _, hx⟩ ↦ hx ▸ v.2
  have hle₁ : X.left.homOfLE h₁ = (e₁.source.ι.isoImage _).inv ≫ (f₁ ⁻¹ᵁ e₂.source).ι := by rw [← cancel_mono e₁.source.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
  have hle₂ : X.left.homOfLE h₂ = (e₂.target.ι.isoImage _).inv ≫ (f₂ ⁻¹ᵁ e₁.target).ι := by rw [← cancel_mono e₂.target.ι, Scheme.homOfLE_ι, Category.assoc, Scheme.Hom.isoImage_inv_ι]
  refine ⟨e, rfl, rfl, h₁, h₂, ?_⟩
  change ((e₁.source.ι.isoImage _).inv ≫ mid.hom ≫ (e₂.target.ι.isoImage _).hom) ≫ X.left.homOfLE h₂ ≫ f₂ = X.left.homOfLE h₁ ≫ f₁
  rw [hle₁, hle₂]; simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← morphismRestrict_ι f₂ e₁.target, show mid.hom ≫ (f₂ ∣_ e₁.target) ≫ e₁.target.ι = i₁ from IsOpenImmersion.isoOfRangeEq_hom_fac i₁ i₂ hrange]; dsimp only [i₁]; rw [morphismRestrict_ι]

/-- Chosen composition `e₂ ∘ e₁` of two `S`-birational isomorphisms (with pinned source, target,
and scheme-theoretic morphism identity). -/
def compSBirationalIso (e₁ e₂ : SBirationalIso X X) : SBirationalIso X X :=
  (exists_compSBirationalIso e₁ e₂).choose

theorem compSBirationalIso_source (e₁ e₂ : SBirationalIso X X) :
    (compSBirationalIso e₁ e₂).source =
      e₁.source.ι ''ᵁ ((e₁.iso.hom ≫ e₁.target.ι) ⁻¹ᵁ e₂.source) :=
  (exists_compSBirationalIso e₁ e₂).choose_spec.1

theorem compSBirationalIso_target (e₁ e₂ : SBirationalIso X X) :
    (compSBirationalIso e₁ e₂).target =
      e₂.target.ι ''ᵁ ((e₂.iso.inv ≫ e₂.source.ι) ⁻¹ᵁ e₁.target) :=
  (exists_compSBirationalIso e₁ e₂).choose_spec.2.1

theorem compSBirationalIso_spec (e₁ e₂ : SBirationalIso X X) :
    ∃ (h₁ : (compSBirationalIso e₁ e₂).source ≤ e₁.source)
      (h₂ : (compSBirationalIso e₁ e₂).target ≤ e₂.target),
      (compSBirationalIso e₁ e₂).iso.hom ≫ X.left.homOfLE h₂ ≫ e₂.iso.inv ≫ e₂.source.ι =
        X.left.homOfLE h₁ ≫ e₁.iso.hom ≫ e₁.target.ι :=
  (exists_compSBirationalIso e₁ e₂).choose_spec.2.2

/-- Composite shift `S`-birational isomorphism `h_{α, y}(x) = α (x y)`. -/
def shiftTrans [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (α : Option (OverSection X)) (y : OverSection X) : SBirationalIso X X :=
  compSBirationalIso (L.rightTrans y) (L.optLeftTrans α)

/-! ### 3. Slice associativity (`h_{β, y}⁻¹ ∘ h_{α, y} = β⁻¹ ∘ α` as `S`-rational maps) -/

private lemma swap_none (r : SBirationalIso X X) : SRationalMap.mk (compSBirationalIso r (idSBirationalIso X)).toPartialMap = SRationalMap.mk (compSBirationalIso (idSBirationalIso X) r).toPartialMap := by
  obtain ⟨h₁₁, h₁₂, heq₁⟩ := compSBirationalIso_spec r (idSBirationalIso X); obtain ⟨h₂₁, h₂₂, heq₂⟩ := compSBirationalIso_spec (idSBirationalIso X) r
  have h1 : (compSBirationalIso r (idSBirationalIso X)).iso.hom ≫ (compSBirationalIso r (idSBirationalIso X)).target.ι = X.left.homOfLE h₁₁ ≫ r.iso.hom ≫ r.target.ι := by change _ ≫ X.left.homOfLE h₁₂ ≫ 𝟙 _ ≫ (idSBirationalIso X).target.ι = _ at heq₁; rw [Category.id_comp, Scheme.homOfLE_ι] at heq₁; exact heq₁
  have h2' : (compSBirationalIso (idSBirationalIso X) r).iso.hom ≫ X.left.homOfLE h₂₂ ≫ r.iso.inv ≫ r.source.ι = (compSBirationalIso (idSBirationalIso X) r).source.ι := by change _ = X.left.homOfLE h₂₁ ≫ 𝟙 _ ≫ (idSBirationalIso X).source.ι at heq₂; rw [Category.id_comp, Scheme.homOfLE_ι] at heq₂; exact heq₂
  rw [SRationalMap.mk_eq_iff]; refine ⟨_, (compSBirationalIso r (idSBirationalIso X)).sDense_source.inf (compSBirationalIso (idSBirationalIso X) r).sDense_source, inf_le_left, inf_le_right, ?_⟩; dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap]
  rw [h1, Scheme.homOfLE_homOfLE_assoc, show X.left.homOfLE (inf_le_left.trans h₁₁) = X.left.homOfLE (inf_le_right : _ ⊓ _ ≤ (compSBirationalIso (idSBirationalIso X) r).source) ≫ (compSBirationalIso (idSBirationalIso X) r).iso.hom ≫ X.left.homOfLE h₂₂ ≫ r.iso.inv by rw [← cancel_mono r.source.ι]; simp only [Category.assoc, Scheme.homOfLE_ι, h2']]; simp only [Category.assoc, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι]

private lemma swap_some [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (L : StrictBirationalGroupLaw X) (a y : OverSection X) (l r eLR eRL : SBirationalIso X X)
    (hrL : Set.range (l.source.ι ≫ leftGraph a) ⊆ Set.range L.mulDom.ι) (hmulL : l.iso.hom ≫ l.target.ι = IsOpenImmersion.lift L.mulDom.ι (l.source.ι ≫ leftGraph a) hrL ≫ L.mulHom)
    (hrR : Set.range (r.source.ι ≫ rightGraph y) ⊆ Set.range L.mulDom.ι) (hmulR : r.iso.hom ≫ r.target.ι = IsOpenImmersion.lift L.mulDom.ι (r.source.ι ≫ rightGraph y) hrR ≫ L.mulHom)
    (hLR₁ : eLR.source ≤ l.source) (hLR₂ : eLR.target ≤ r.target) (hLR_eq : eLR.iso.hom ≫ X.left.homOfLE hLR₂ ≫ r.iso.inv ≫ r.source.ι = X.left.homOfLE hLR₁ ≫ l.iso.hom ≫ l.target.ι)
    (hRL₁ : eRL.source ≤ r.source) (hRL₂ : eRL.target ≤ l.target) (hRL_eq : eRL.iso.hom ≫ X.left.homOfLE hRL₂ ≫ l.iso.inv ≫ l.source.ι = X.left.homOfLE hRL₁ ≫ r.iso.hom ≫ r.target.ι) : SRationalMap.mk eRL.toPartialMap = SRationalMap.mk eLR.toPartialMap := by
  let T := (X ⊗ X) ⊗ X; let p12 := (CartesianMonoidalCategory.fst (X ⊗ X) X).left; let p3 := (CartesianMonoidalCategory.snd (X ⊗ X) X).left; let p1 := (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.fst X (X ⊗ X)).left; let p23 := (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.snd X (X ⊗ X)).left
  let V₁ := p12 ⁻¹ᵁ L.mulDom; let V₂ := p23 ⁻¹ᵁ L.mulDom
  let g₁ : V₁.toScheme ⟶ (X ⊗ X).left := pullback.lift ((p12 ∣_ L.mulDom) ≫ L.mulHom) (V₁.ι ≫ p3) (by rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Over.w, Category.assoc, Over.w])
  let g₂ : V₂.toScheme ⟶ (X ⊗ X).left := pullback.lift (V₂.ι ≫ p1) ((p23 ∣_ L.mulDom) ≫ L.mulHom) (by symm; rw [Category.assoc, L.mulOver, morphismRestrict_ι_assoc, Category.assoc, Over.w, Over.w]; dsimp only [p1]; rw [Category.assoc, Category.assoc, Over.w, Over.w])
  let Ω₁ := V₁.ι ''ᵁ (g₁ ⁻¹ᵁ L.mulDom); let Ω₂ := V₂.ι ''ᵁ (g₂ ⁻¹ᵁ L.mulDom); let Ω := Ω₁ ⊓ Ω₂; let lhs : Ω₁.toScheme ⟶ X.left := (V₁.ι.isoImage _).inv ≫ (g₁ ∣_ L.mulDom) ≫ L.mulHom; let rhs : Ω₂.toScheme ⟶ X.left := (V₂.ι.isoImage _).inv ≫ (g₂ ∣_ L.mulDom) ≫ L.mulHom
  have hEval : ∀ {p : T.left ⟶ (X ⊗ X).left} {g : (p ⁻¹ᵁ L.mulDom).toScheme ⟶ (X ⊗ X).left} {Z : Scheme.{u}} (φ : Z ⟶ T.left) (m : Z ⟶ L.mulDom.toScheme) (hV : Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι), IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g = m ≫ L.mulDom.ι →
      ∃ hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι, IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫ (g ∣_ L.mulDom) ≫ L.mulHom = m ≫ L.mulHom := fun {p g Z} φ m hV hfg ↦ by
    have hΩ : Set.range φ ⊆ Set.range ((p ⁻¹ᵁ L.mulDom).ι ''ᵁ (g ⁻¹ᵁ L.mulDom)).ι := by rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; exact ⟨IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV z, show (IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV ≫ g) z ∈ L.mulDom by rw [hfg, Scheme.Hom.comp_apply]; exact (m z).2, congrArg (fun ψ : Z ⟶ T.left ↦ ψ z) (IsOpenImmersion.lift_fac (p ⁻¹ᵁ L.mulDom).ι φ hV)⟩
    refine ⟨hΩ, ?_⟩; rw [← Category.assoc, ← Category.assoc]; congr 1
    have hlift : IsOpenImmersion.lift _ φ hΩ ≫ ((p ⁻¹ᵁ L.mulDom).ι.isoImage _).inv ≫ (g ⁻¹ᵁ L.mulDom).ι = IsOpenImmersion.lift (p ⁻¹ᵁ L.mulDom).ι φ hV := by rw [← cancel_mono (p ⁻¹ᵁ L.mulDom).ι, Category.assoc, Category.assoc, Scheme.Hom.isoImage_inv_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac]
    rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, Category.assoc (IsOpenImmersion.lift _ _ _), hlift, hfg]
  have hV_of : ∀ {p : T.left ⟶ (X ⊗ X).left} {Z : Scheme.{u}} {φ : Z ⟶ T.left}, Set.range (φ ≫ p) ⊆ Set.range L.mulDom.ι → Set.range φ ⊆ Set.range (p ⁻¹ᵁ L.mulDom).ι := by intro p Z φ h; rintro _ ⟨z, rfl⟩; rw [Scheme.Opens.range_ι]; change (φ ≫ p) z ∈ (L.mulDom : Set _); rw [← Scheme.Opens.range_ι]; exact h ⟨z, rfl⟩
  obtain ⟨hA₁, heA₁⟩ := hEval (p := p12) (g := g₁) L.assocDom.ι (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterLeftIn) (hV_of L.assocLeftIn)
    (pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_fst, ← Category.assoc]; congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac])
      (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_snd]))
  obtain ⟨hA₂, heA₂⟩ := hEval (p := p23) (g := g₂) L.assocDom.ι (IsOpenImmersion.lift L.mulDom.ι _ L.assocOuterRightIn) (hV_of L.assocRightIn)
    (pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_fst])
      (by rw [Category.assoc, pullback.lift_snd, Category.assoc, IsOpenImmersion.lift_fac_assoc, pullback.lift_snd, ← Category.assoc]; congr 1; rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac]))
  have hA : L.assocDom ≤ Ω := le_inf (fun x hx ↦ by change x ∈ (Ω₁ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₁ ⟨⟨x, hx⟩, rfl⟩) (fun x hx ↦ by change x ∈ (Ω₂ : Set _); rw [← Scheme.Opens.range_ι]; exact hA₂ ⟨⟨x, hx⟩, rfl⟩)
  have : IsReduced (X ⊗ X).left := (pullback.fst X.hom X.hom).isReduced_of_smooth; have : IsReduced T.left := (pullback.fst (X ⊗ X).hom X.hom).isReduced_of_smooth
  have : IsSchemeTheoreticallyDominant (T.left.homOfLE hA) := Opens.isSchemeTheoreticallyDominant_homOfLE (L.sDense_assocDom.dense.closure_eq.symm ▸ Set.subset_univ _) hA
  have hΩeq : T.left.homOfLE (inf_le_left : Ω ≤ Ω₁) ≫ lhs = T.left.homOfLE inf_le_right ≫ rhs := by
    refine TauCeti.ext_of_isSchemeTheoreticallyDominant (T.left.homOfLE hA) X.hom ?_ ?_
    · rw [Category.assoc, show lhs ≫ X.hom = Ω₁.ι ≫ T.hom by dsimp only [lhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc, ← Over.w (snd X X), reassoc_of% (show g₁ ≫ prodSnd X = V₁.ι ≫ p3 from pullback.lift_snd _ _ _), Over.w, Scheme.Hom.isoImage_inv_ι_assoc], Scheme.homOfLE_ι_assoc, Category.assoc, show rhs ≫ X.hom = Ω₂.ι ≫ T.hom by dsimp only [rhs]; rw [Category.assoc, Category.assoc, L.mulOver, morphismRestrict_ι_assoc, ← Over.w (fst X X), reassoc_of% (show g₂ ≫ prodFst X = V₂.ι ≫ p1 from pullback.lift_fst _ _ _), Category.assoc, Over.w, Over.w, Scheme.Hom.isoImage_inv_ι_assoc], Scheme.homOfLE_ι_assoc]
    · rw [Scheme.homOfLE_homOfLE_assoc, Scheme.homOfLE_homOfLE_assoc, show T.left.homOfLE (hA.trans inf_le_left) = IsOpenImmersion.lift Ω₁.ι L.assocDom.ι hA₁ by rw [← cancel_mono Ω₁.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac], show T.left.homOfLE (hA.trans inf_le_right) = IsOpenImmersion.lift Ω₂.ι L.assocDom.ι hA₂ by rw [← cancel_mono Ω₂.ι, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac], heA₁, heA₂]; exact L.assoc_eq
  let W := eLR.source ⊓ eRL.source; let σ : X.left ⟶ T.left := pullback.lift (leftGraph a) (X.hom ≫ y.1) (by rw [← Over.w (snd X X), reassoc_of% (show leftGraph a ≫ prodSnd X = 𝟙 X.left from pullback.lift_snd _ _ _), Category.assoc, y.2, Category.comp_id])
  have hσ12 : σ ≫ p12 = leftGraph a := pullback.lift_fst _ _ _; have hσ3 : σ ≫ p3 = X.hom ≫ y.1 := pullback.lift_snd _ _ _
  have hσ1 : σ ≫ p1 = X.hom ≫ a.1 := by rw [show p1 = p12 ≫ prodFst X by simpa only [p1, p12, prodFst, ← Over.comp_left] using congrArg Over.Hom.left (associator_hom_fst X X X), ← Category.assoc, hσ12]; exact pullback.lift_fst _ _ _
  have hσ23 : σ ≫ p23 = rightGraph y := pullback.hom_ext
    (by rw [Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, show p23 ≫ prodFst X = p12 ≫ prodSnd X by simpa only [p23, p12, prodFst, prodSnd, ← Over.comp_left, Category.assoc] using congrArg Over.Hom.left (associator_hom_snd_fst X X X), ← Category.assoc, hσ12, show leftGraph a ≫ prodSnd X = 𝟙 X.left from pullback.lift_snd _ _ _, show rightGraph y ≫ prodFst X = 𝟙 X.left from pullback.lift_fst _ _ _])
    (by rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, show p23 ≫ prodSnd X = p3 by simpa only [p23, p3, prodSnd, ← Over.comp_left, Category.assoc] using congrArg Over.Hom.left (associator_hom_snd_snd X X X), hσ3, show rightGraph y ≫ prodSnd X = X.hom ≫ y.1 from pullback.lift_snd _ _ _])
  have hW12 : Set.range ((W.ι ≫ σ) ≫ p12) ⊆ Set.range L.mulDom.ι := by rw [Category.assoc, hσ12, ← Scheme.homOfLE_ι (X := X.left) (inf_le_left.trans hLR₁), Category.assoc]; rintro _ ⟨u, rfl⟩; exact hrL ⟨_, rfl⟩
  have hW23 : Set.range ((W.ι ≫ σ) ≫ p23) ⊆ Set.range L.mulDom.ι := by rw [Category.assoc, hσ23, ← Scheme.homOfLE_ι (X := X.left) (inf_le_right.trans hRL₁), Category.assoc]; rintro _ ⟨u, rfl⟩; exact hrR ⟨_, rfl⟩
  let mL := X.left.homOfLE (inf_le_left : W ≤ eLR.source) ≫ eLR.iso.hom ≫ X.left.homOfLE hLR₂ ≫ r.iso.inv ≫ IsOpenImmersion.lift L.mulDom.ι (r.source.ι ≫ rightGraph y) hrR
  let mR := X.left.homOfLE (inf_le_right : W ≤ eRL.source) ≫ eRL.iso.hom ≫ X.left.homOfLE hRL₂ ≫ l.iso.inv ≫ IsOpenImmersion.lift L.mulDom.ι (l.source.ι ≫ leftGraph a) hrL
  obtain ⟨hWΩ₁, heW₁⟩ := hEval (p := p12) (g := g₁) (W.ι ≫ σ) mL (hV_of hW12)
    (pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, Category.assoc, show rightGraph y ≫ pullback.fst X.hom X.hom = 𝟙 X.left from pullback.lift_fst _ _ _, Category.comp_id, ← Category.assoc, show IsOpenImmersion.lift V₁.ι (W.ι ≫ σ) (hV_of hW12) ≫ (p12 ∣_ L.mulDom) = X.left.homOfLE (inf_le_left.trans hLR₁) ≫ IsOpenImmersion.lift L.mulDom.ι (l.source.ι ≫ leftGraph a) hrL by rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, Category.assoc, hσ12, Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι_assoc], Category.assoc, ← hmulL, ← Scheme.homOfLE_homOfLE_assoc _ inf_le_left hLR₁, ← hLR_eq])
      (by rw [Category.assoc, pullback.lift_snd, IsOpenImmersion.lift_fac_assoc, Category.assoc, hσ3]; simp only [mL, Category.assoc, IsOpenImmersion.lift_fac_assoc, show rightGraph y ≫ pullback.snd X.hom X.hom = X.hom ≫ y.1 from pullback.lift_snd _ _ _]; rw [reassoc_of% (show r.iso.inv ≫ r.source.ι ≫ X.hom = r.target.ι ≫ X.hom from r.symm.over), Scheme.homOfLE_ι_assoc, reassoc_of% eLR.over, Scheme.homOfLE_ι_assoc]))
  obtain ⟨hWΩ₂, heW₂⟩ := hEval (p := p23) (g := g₂) (W.ι ≫ σ) mR (hV_of hW23)
    (pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, IsOpenImmersion.lift_fac_assoc, Category.assoc, hσ1]; simp only [mR, Category.assoc, IsOpenImmersion.lift_fac_assoc, show leftGraph a ≫ pullback.fst X.hom X.hom = X.hom ≫ a.1 from pullback.lift_fst _ _ _]; rw [reassoc_of% (show l.iso.inv ≫ l.source.ι ≫ X.hom = l.target.ι ≫ X.hom from l.symm.over), Scheme.homOfLE_ι_assoc, reassoc_of% eRL.over, Scheme.homOfLE_ι_assoc])
      (by rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc, Category.assoc, Category.assoc, Category.assoc, IsOpenImmersion.lift_fac_assoc, Category.assoc, show leftGraph a ≫ pullback.snd X.hom X.hom = 𝟙 X.left from pullback.lift_snd _ _ _, Category.comp_id, ← Category.assoc, show IsOpenImmersion.lift V₂.ι (W.ι ≫ σ) (hV_of hW23) ≫ (p23 ∣_ L.mulDom) = X.left.homOfLE (inf_le_right.trans hRL₁) ≫ IsOpenImmersion.lift L.mulDom.ι (r.source.ι ≫ rightGraph y) hrR by rw [← cancel_mono L.mulDom.ι, Category.assoc, morphismRestrict_ι, IsOpenImmersion.lift_fac_assoc, Category.assoc, hσ23, Category.assoc, IsOpenImmersion.lift_fac, Scheme.homOfLE_ι_assoc], Category.assoc, ← hmulR, ← Scheme.homOfLE_homOfLE_assoc _ inf_le_right hRL₁, ← hRL_eq]))
  have hWΩ : Set.range (W.ι ≫ σ) ⊆ Set.range Ω.ι := by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact ⟨by rw [← Scheme.Opens.range_ι]; exact hWΩ₁ ⟨u, rfl⟩, by rw [← Scheme.Opens.range_ι]; exact hWΩ₂ ⟨u, rfl⟩⟩
  rw [SRationalMap.mk_eq_iff]; refine ⟨W, eLR.sDense_source.inf eRL.sDense_source, inf_le_right, inf_le_left, ?_⟩; dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap]
  rw [← show mR ≫ L.mulHom = X.left.homOfLE (inf_le_right : W ≤ eRL.source) ≫ eRL.iso.hom ≫ eRL.target.ι by simp only [mR, Category.assoc, ← hmulL, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι], ← show mL ≫ L.mulHom = X.left.homOfLE (inf_le_left : W ≤ eLR.source) ≫ eLR.iso.hom ≫ eLR.target.ι by simp only [mL, Category.assoc, ← hmulR, Iso.inv_hom_id_assoc, Scheme.homOfLE_ι], ← heW₁, ← heW₂, ← show IsOpenImmersion.lift Ω.ι (W.ι ≫ σ) hWΩ ≫ T.left.homOfLE inf_le_left = IsOpenImmersion.lift Ω₁.ι (W.ι ≫ σ) hWΩ₁ by rw [← cancel_mono Ω₁.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac], ← show IsOpenImmersion.lift Ω.ι (W.ι ≫ σ) hWΩ ≫ T.left.homOfLE inf_le_right = IsOpenImmersion.lift Ω₂.ι (W.ι ≫ σ) hWΩ₂ by rw [← cancel_mono Ω₂.ι, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, IsOpenImmersion.lift_fac], Category.assoc, Category.assoc, hΩeq]

private theorem shiftTrans_equiv_swap [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left] (L : StrictBirationalGroupLaw X) (α : Option (OverSection X)) (y : OverSection X) :
    SRationalMap.mk (L.shiftTrans α y).toPartialMap = SRationalMap.mk (compSBirationalIso (L.optLeftTrans α) (L.rightTrans y)).toPartialMap := by
  cases α with
  | none => exact swap_none (L.rightTrans y)
  | some a => obtain ⟨hrL, hmulL⟩ := L.leftTrans_eq_mul a; obtain ⟨hrR, hmulR⟩ := L.rightTrans_eq_mul y; obtain ⟨hLR₁, hLR₂, hLR_eq⟩ := compSBirationalIso_spec (L.leftTrans a) (L.rightTrans y); obtain ⟨hRL₁, hRL₂, hRL_eq⟩ := compSBirationalIso_spec (L.rightTrans y) (L.leftTrans a); exact swap_some L a y (L.leftTrans a) (L.rightTrans y) _ _ hrL hmulL hrR hmulR hLR₁ hLR₂ hLR_eq hRL₁ hRL₂ hRL_eq

private lemma mk_comp_cancel [IsSeparated X.hom] [IsReduced X.left] (r lα lβ hα hβ : SBirationalIso X X)
    (hα_eq : SRationalMap.mk hα.toPartialMap = SRationalMap.mk (compSBirationalIso lα r).toPartialMap) (hβ_eq : SRationalMap.mk hβ.toPartialMap = SRationalMap.mk (compSBirationalIso lβ r).toPartialMap) :
    SRationalMap.mk (compSBirationalIso hα hβ.symm).toPartialMap = SRationalMap.mk (compSBirationalIso lα lβ.symm).toPartialMap := by
  let kα := compSBirationalIso lα r; let kβ := compSBirationalIso lβ r; let e₁ := compSBirationalIso hα hβ.symm; let e₂ := compSBirationalIso lα lβ.symm
  have heqα : X.left.homOfLE (inf_le_left : hα.source ⊓ kα.source ≤ hα.source) ≫ hα.iso.hom ≫ hα.target.ι = X.left.homOfLE inf_le_right ≫ kα.iso.hom ≫ kα.target.ι := by simpa only [SBirationalIso.toPartialMap] using SPartialMap.restrict_eq_of_equiv (SRationalMap.mk_eq_iff.mp hα_eq)
  have heqβ : X.left.homOfLE (inf_le_left : hβ.source ⊓ kβ.source ≤ hβ.source) ≫ hβ.iso.hom ≫ hβ.target.ι = X.left.homOfLE inf_le_right ≫ kβ.iso.hom ≫ kβ.target.ι := by simpa only [SBirationalIso.toPartialMap] using SPartialMap.restrict_eq_of_equiv (SRationalMap.mk_eq_iff.mp hβ_eq)
  obtain ⟨h₁₁, h₁₂, h1_eq⟩ := compSBirationalIso_spec hα hβ.symm; obtain ⟨h₂₁, h₂₂, h2_eq⟩ := compSBirationalIso_spec lα lβ.symm; obtain ⟨hkα₁, hkα₂, hkα_eq⟩ := compSBirationalIso_spec lα r; obtain ⟨hkβ₁, hkβ₂, hkβ_eq⟩ := compSBirationalIso_spec lβ r
  have h₁₂' : e₁.target ≤ hβ.source := h₁₂; have h₂₂' : e₂.target ≤ lβ.source := h₂₂; let W := e₁.source ⊓ kα.source ⊓ (e₂.source.ι ''ᵁ (e₂.toPartialMap.hom ⁻¹ᵁ (hβ.source ⊓ kβ.source)))
  have hWe₁ : W ≤ e₁.source := inf_le_left.trans inf_le_left; have hWkα : W ≤ kα.source := inf_le_left.trans inf_le_right; have hWe₂ : W ≤ e₂.source := inf_le_right.trans (fun _ ⟨u, _, hx⟩ ↦ hx ▸ u.2)
  rw [SRationalMap.mk_eq_iff]; refine ⟨W, (e₁.sDense_source.inf kα.sDense_source).inf (e₂.sDense_source.image_of_isSDense (e₂.isSDominant_toPartialMap _ (hβ.sDense_source.inf kβ.sDense_source))), hWe₁, hWe₂, ?_⟩; dsimp only [SPartialMap.restrict, SBirationalIso.toPartialMap]
  have hf₂_mem : Set.range (X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι) ⊆ Set.range (hβ.source ⊓ kβ.source).ι := by
    rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; obtain ⟨u, hu, hux⟩ := (inf_le_right : W ≤ _) x.2
    have hu' : X.left.homOfLE hWe₂ x = u := e₂.source.ι.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]; exact hux.symm)
    rw [Scheme.Hom.comp_apply, hu']; exact hu
  let u := IsOpenImmersion.lift (hβ.source ⊓ kβ.source).ι (X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι) hf₂_mem; have hu_ι : u ≫ (hβ.source ⊓ kβ.source).ι = X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι := IsOpenImmersion.lift_fac _ _ _
  have hu_eq : X.left.homOfLE hWe₁ ≫ e₁.iso.hom ≫ X.left.homOfLE h₁₂' = u ≫ X.left.homOfLE inf_le_left := by
    rw [← cancel_mono (hβ.iso.hom ≫ hβ.target.ι)]; simp only [Category.assoc]
    rw [show X.left.homOfLE hWe₁ ≫ e₁.iso.hom ≫ X.left.homOfLE h₁₂' ≫ hβ.iso.hom ≫ hβ.target.ι = X.left.homOfLE hWkα ≫ kα.iso.hom ≫ kα.target.ι by rw [show e₁.iso.hom ≫ X.left.homOfLE h₁₂' ≫ hβ.iso.hom ≫ hβ.target.ι = X.left.homOfLE h₁₁ ≫ hα.iso.hom ≫ hα.target.ι from h1_eq, Scheme.homOfLE_homOfLE_assoc _ hWe₁ h₁₁, ← Scheme.homOfLE_homOfLE_assoc _ (le_inf (hWe₁.trans h₁₁) hWkα) inf_le_left, heqα, Scheme.homOfLE_homOfLE_assoc],
      show u ≫ X.left.homOfLE inf_le_left ≫ hβ.iso.hom ≫ hβ.target.ι = u ≫ X.left.homOfLE inf_le_right ≫ kβ.iso.hom ≫ kβ.target.ι by rw [heqβ]]
    have hkr : X.left.homOfLE hWkα ≫ kα.iso.hom ≫ X.left.homOfLE hkα₂ = u ≫ X.left.homOfLE inf_le_right ≫ kβ.iso.hom ≫ X.left.homOfLE hkβ₂ := by
      rw [← cancel_mono (r.iso.inv ≫ r.source.ι)]; simp only [Category.assoc]
      rw [show kα.iso.hom ≫ X.left.homOfLE hkα₂ ≫ r.iso.inv ≫ r.source.ι = X.left.homOfLE hkα₁ ≫ lα.iso.hom ≫ lα.target.ι from hkα_eq, show kβ.iso.hom ≫ X.left.homOfLE hkβ₂ ≫ r.iso.inv ≫ r.source.ι = X.left.homOfLE hkβ₁ ≫ lβ.iso.hom ≫ lβ.target.ι from hkβ_eq, Scheme.homOfLE_homOfLE_assoc _ hWkα hkα₁, ← Scheme.homOfLE_homOfLE_assoc _ hWe₂ h₂₁, ← show e₂.iso.hom ≫ X.left.homOfLE h₂₂' ≫ lβ.iso.hom ≫ lβ.target.ι = X.left.homOfLE h₂₁ ≫ lα.iso.hom ≫ lα.target.ι from h2_eq, Scheme.homOfLE_homOfLE_assoc]
      have huv : u ≫ X.left.homOfLE (inf_le_right.trans hkβ₁) = X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ X.left.homOfLE h₂₂' := by rw [← cancel_mono lβ.source.ι]; simp only [Category.assoc, Scheme.homOfLE_ι, hu_ι]
      simpa only [Category.assoc] using congrArg (· ≫ lβ.iso.hom ≫ lβ.target.ι) huv.symm
    rw [← Scheme.homOfLE_ι (X := X.left) hkα₂, ← Scheme.homOfLE_ι (X := X.left) hkβ₂]; simpa only [Category.assoc] using congrArg (· ≫ r.target.ι) hkr
  change X.left.homOfLE hWe₁ ≫ e₁.iso.hom ≫ e₁.target.ι = X.left.homOfLE hWe₂ ≫ e₂.iso.hom ≫ e₂.target.ι; rw [← Scheme.homOfLE_ι (X := X.left) h₁₂']; simpa only [Category.assoc, Scheme.homOfLE_ι, hu_ι] using congrArg (· ≫ hβ.source.ι) hu_eq

/-- For any `α, β : Option (OverSection X)` and `y : OverSection X`, the shifted transition
`h_{β, y}⁻¹ ∘ h_{α, y}` represents the same `S`-rational map as `(optLeftTrans β)⁻¹ ∘ optLeftTrans α`. -/
theorem mk_comp_shiftTrans_symm_eq [Smooth X.hom] [IsSeparated X.hom] [IsReduced X.left]
    (L : StrictBirationalGroupLaw X)
    (α β : Option (OverSection X)) (y : OverSection X) :
    SRationalMap.mk
        (compSBirationalIso (L.shiftTrans α y) (L.shiftTrans β y).symm).toPartialMap =
      SRationalMap.mk
        (compSBirationalIso (L.optLeftTrans α) (L.optLeftTrans β).symm).toPartialMap :=
  mk_comp_cancel (L.rightTrans y) (L.optLeftTrans α) (L.optLeftTrans β)
    (L.shiftTrans α y) (L.shiftTrans β y) (shiftTrans_equiv_swap L α y) (shiftTrans_equiv_swap L β y)

end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
