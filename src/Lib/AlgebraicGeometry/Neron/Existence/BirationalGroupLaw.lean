module

public import Lib.AlgebraicGeometry.Neron.Existence.SDense
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma

/-!
# Birational Group Laws and Strict Birational Group Laws (BLR §5.1)

Formalizes `S`-birational group laws, strict `S`-birational group laws, translations, and
base-change / restriction calculus over an arbitrary base scheme `S`, following
Bosch–Lütkebohmert–Raynaud, *Néron Models*, §5.1.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-! ### 1. Projection helpers on `X ⊗ X` in `Over S` -/

section Projections

variable {S : Scheme.{u}} (X : Over S)

/-- First projection `(X ⊗ X).left ⟶ X.left` in `Scheme`. -/
abbrev prodFst : (X ⊗ X).left ⟶ X.left := (CartesianMonoidalCategory.fst X X).left

/-- Second projection `(X ⊗ X).left ⟶ X.left` in `Scheme`. -/
abbrev prodSnd : (X ⊗ X).left ⟶ X.left := (CartesianMonoidalCategory.snd X X).left

/-- An open `Ω ⊆ X ×_S X` is **left-`X`-dense** if it is `X`-dense for the first projection
`pr₁ : X ×_S X ⟶ X`. -/
def IsLeftXDense (Ω : (X ⊗ X).left.Opens) : Prop :=
  IsSDense (prodFst X) Ω

/-- An open `Ω ⊆ X ×_S X` is **right-`X`-dense** if it is `X`-dense for the second projection
`pr₂ : X ×_S X ⟶ X`. -/
def IsRightXDense (Ω : (X ⊗ X).left.Opens) : Prop :=
  IsSDense (prodSnd X) Ω

private theorem isSDense_of_isSDense_comp {X Y S : Scheme.{u}} {p : Y ⟶ X} {f : X ⟶ S}
    {g : Y ⟶ S} (hp : p ≫ f = g) {Ω : Y.Opens} (hΩ : IsSDense p Ω) : IsSDense g Ω := by
  rw [IsSDense.iff_dense_subspace] at hΩ ⊢
  intro s; rw [dense_iff_inter_open]; intro O hO ⟨⟨z, hz_fib⟩, hzO⟩
  rcases isOpen_induced_iff.mp hO with ⟨U, hU, rfl⟩
  have hpx : f (p z) = s := by rw [← Scheme.Hom.comp_apply, hp]; exact hz_fib
  obtain ⟨⟨w, hw_fib⟩, hwO, hwΩ⟩ := (hΩ (p z)).inter_open_nonempty
    ((Subtype.val : p ⁻¹' {p z} → Y) ⁻¹' U) (hU.preimage continuous_subtypeVal) ⟨⟨z, rfl⟩, hzO⟩
  exact ⟨⟨w, show g w = s by rw [← hp, Scheme.Hom.comp_apply, hw_fib, hpx]⟩, hwO, hwΩ⟩

/-- An open `Ω ⊆ X ×_S X` that is `X`-dense for `pr₁` is automatically `S`-dense in `X ×_S X`
whenever `X ⟶ S` is universally open (e.g. smooth). -/
theorem isSDense_of_isLeftXDense [UniversallyOpen X.hom] {Ω : (X ⊗ X).left.Opens}
    (hΩ : IsLeftXDense X Ω) : IsSDense (X ⊗ X).hom Ω :=
  isSDense_of_isSDense_comp (Over.w (CartesianMonoidalCategory.fst X X)) hΩ

/-- An open `Ω ⊆ X ×_S X` that is `X`-dense for `pr₂` is automatically `S`-dense in `X ×_S X`
whenever `X ⟶ S` is universally open. -/
theorem isSDense_of_isRightXDense [UniversallyOpen X.hom] {Ω : (X ⊗ X).left.Opens}
    (hΩ : IsRightXDense X Ω) : IsSDense (X ⊗ X).hom Ω :=
  isSDense_of_isSDense_comp (Over.w (CartesianMonoidalCategory.snd X X)) hΩ

/-- Intersection of two left-`X`-dense opens is left-`X`-dense. -/
theorem isLeftXDense_inf {Ω₁ Ω₂ : (X ⊗ X).left.Opens}
    (h₁ : IsLeftXDense X Ω₁) (h₂ : IsLeftXDense X Ω₂) :
    IsLeftXDense X (Ω₁ ⊓ Ω₂) :=
  IsSDense.inf h₁ h₂

/-- Intersection of two right-`X`-dense opens is right-`X`-dense. -/
theorem isRightXDense_inf {Ω₁ Ω₂ : (X ⊗ X).left.Opens}
    (h₁ : IsRightXDense X Ω₁) (h₂ : IsRightXDense X Ω₂) :
    IsRightXDense X (Ω₁ ⊓ Ω₂) :=
  IsSDense.inf h₁ h₂

/-- The open product `U ×_S V` inside `X ×_S X` for opens `U, V ⊆ X`. -/
def prodOpens (U V : X.left.Opens) : (X ⊗ X).left.Opens :=
  prodFst X ⁻¹ᵁ U ⊓ prodSnd X ⁻¹ᵁ V

/-- If `U` and `V` are `S`-dense in `X` and `X ⟶ S` is universally open, then `U ×_S V` is
`S`-dense in `X ×_S X`. -/
theorem isSDense_prodOpens [UniversallyOpen X.hom] {U V : X.left.Opens}
    (hU : IsSDense X.hom U) (hV : IsSDense X.hom V) :
    IsSDense (X ⊗ X).hom (prodOpens X U V) :=
  IsSDense.pullback_inf hU hV

end Projections

/-! ### 2. `S`-birational group laws (BLR §5.1 Def. 1 & Def. 2) -/

/-- An **`S`-birational group law** on `X : Over S` (BLR §5.1 Def. 1): an `S`-rational
multiplication `m : X ×_S X ⤏_S X` represented on an `S`-dense open `Ω ⊆ X ×_S X` such that
the shear maps `(x, y) ↦ (x, m(x, y))` and `(x, y) ↦ (m(x, y), y)` are `S`-birational
isomorphisms, and `m` is associative on an `S`-dense open of `X ×_S X ×_S X`. -/
structure BirationalGroupLaw {S : Scheme.{u}} (X : Over S) where
  /-- Domain of the multiplication partial map. -/
  mulDom : (X ⊗ X).left.Opens
  /-- `mulDom` is `S`-dense in `X ×_S X`. -/
  sDense_mulDom : IsSDense (X ⊗ X).hom mulDom
  /-- The multiplication morphism `mulDom ⟶ X` over `S`. -/
  mulHom : mulDom.toScheme ⟶ X.left
  /-- `mulHom` lies over `S`. -/
  mulOver : mulHom ≫ X.hom = mulDom.ι ≫ (X ⊗ X).hom
  /-- The left shear `(x, y) ↦ (x, m(x, y))` as an `S`-birational isomorphism of `X ×_S X`. -/
  leftShear : SBirationalIso (X ⊗ X) (X ⊗ X)
  /-- `leftShear` is defined inside `mulDom` and equals `(pr₁, m)` there. -/
  leftShear_le : leftShear.source ≤ mulDom
  leftShear_fst : leftShear.iso.hom ≫ leftShear.target.ι ≫ prodFst X =
    leftShear.source.ι ≫ prodFst X
  leftShear_snd : leftShear.iso.hom ≫ leftShear.target.ι ≫ prodSnd X =
    (X ⊗ X).left.homOfLE leftShear_le ≫ mulHom
  /-- The right shear `(x, y) ↦ (m(x, y), y)` as an `S`-birational isomorphism of `X ×_S X`. -/
  rightShear : SBirationalIso (X ⊗ X) (X ⊗ X)
  /-- `rightShear` is defined inside `mulDom` and equals `(m, pr₂)` there. -/
  rightShear_le : rightShear.source ≤ mulDom
  rightShear_fst : rightShear.iso.hom ≫ rightShear.target.ι ≫ prodFst X =
    (X ⊗ X).left.homOfLE rightShear_le ≫ mulHom
  rightShear_snd : rightShear.iso.hom ≫ rightShear.target.ι ≫ prodSnd X =
    rightShear.source.ι ≫ prodSnd X
  /-- Associativity witness: an `S`-dense open `W ⊆ (X ⊗ X) ⊗ X` on which both
  `m(m(x, y), z)` and `m(x, m(y, z))` are defined and equal. -/
  assocDom : ((X ⊗ X) ⊗ X).left.Opens
  sDense_assocDom : IsSDense ((X ⊗ X) ⊗ X).hom assocDom
  assocLeftIn : Set.range (assocDom.ι ≫ (CartesianMonoidalCategory.fst (X ⊗ X) X).left) ⊆
    Set.range mulDom.ι
  assocRightIn : Set.range (assocDom.ι ≫ (α_ X X X).hom.left ≫
      (CartesianMonoidalCategory.snd X (X ⊗ X)).left) ⊆ Set.range mulDom.ι
  assocOuterLeftIn :
    Set.range (pullback.lift
      (IsOpenImmersion.lift mulDom.ι
        (assocDom.ι ≫ (CartesianMonoidalCategory.fst (X ⊗ X) X).left) assocLeftIn ≫ mulHom)
      (assocDom.ι ≫ (CartesianMonoidalCategory.snd (X ⊗ X) X).left) (by
        rw [Category.assoc, mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc,
          Over.w, Category.assoc, Over.w])) ⊆
      Set.range mulDom.ι
  assocOuterRightIn :
    Set.range (pullback.lift
      (assocDom.ι ≫ (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.fst X (X ⊗ X)).left)
      (IsOpenImmersion.lift mulDom.ι
        (assocDom.ι ≫ (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.snd X (X ⊗ X)).left)
        assocRightIn ≫ mulHom) (by
        symm
        rw [Category.assoc, mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc,
          Category.assoc, Over.w, Category.assoc, Over.w, Category.assoc, Over.w, Over.w])) ⊆
      Set.range mulDom.ι
  assoc_eq :
    IsOpenImmersion.lift mulDom.ι
      (pullback.lift
        (IsOpenImmersion.lift mulDom.ι
          (assocDom.ι ≫ (CartesianMonoidalCategory.fst (X ⊗ X) X).left) assocLeftIn ≫ mulHom)
        (assocDom.ι ≫ (CartesianMonoidalCategory.snd (X ⊗ X) X).left) (by
          rw [Category.assoc, mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc,
            Over.w, Category.assoc, Over.w]))
      assocOuterLeftIn ≫ mulHom =
    IsOpenImmersion.lift mulDom.ι
      (pullback.lift
        (assocDom.ι ≫ (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.fst X (X ⊗ X)).left)
        (IsOpenImmersion.lift mulDom.ι
          (assocDom.ι ≫ (α_ X X X).hom.left ≫ (CartesianMonoidalCategory.snd X (X ⊗ X)).left)
          assocRightIn ≫ mulHom) (by
          symm
          rw [Category.assoc, mulOver, IsOpenImmersion.lift_fac_assoc, Category.assoc,
            Category.assoc, Over.w, Category.assoc, Over.w, Category.assoc, Over.w, Over.w]))
      assocOuterRightIn ≫ mulHom

/-- A **strict `S`-birational group law** (BLR §5.1 Def. 2): a birational group law whose
multiplication domain `mulDom` is `X`-dense for both projections `pr₁, pr₂ : X ×_S X ⟶ X`,
and whose left and right shear isomorphisms have `X`-dense source and target opens for both
projections. -/
structure StrictBirationalGroupLaw {S : Scheme.{u}} (X : Over S) extends BirationalGroupLaw X where
  leftXDense_mulDom : IsLeftXDense X mulDom
  rightXDense_mulDom : IsRightXDense X mulDom
  leftXDense_leftShear_source : IsLeftXDense X leftShear.source
  rightXDense_leftShear_source : IsRightXDense X leftShear.source
  leftXDense_leftShear_target : IsLeftXDense X leftShear.target
  rightXDense_leftShear_target : IsRightXDense X leftShear.target
  leftXDense_rightShear_source : IsLeftXDense X rightShear.source
  rightXDense_rightShear_source : IsRightXDense X rightShear.source
  leftXDense_rightShear_target : IsLeftXDense X rightShear.target
  rightXDense_rightShear_target : IsRightXDense X rightShear.target

namespace BirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

/-- The `S`-partial map of multiplication of a birational group law. -/
def mulPartialMap (L : BirationalGroupLaw X) : SPartialMap (X ⊗ X) X where
  domain := L.mulDom
  sDense_domain := L.sDense_mulDom
  hom := L.mulHom
  over := L.mulOver

/-- The `S`-rational multiplication map of a birational group law. -/
def mulRationalMap (L : BirationalGroupLaw X) : SRationalMap (X ⊗ X) X :=
  SRationalMap.mk L.mulPartialMap

private instance {Z : Scheme.{u}} : IsIso (⊤ : Z.Opens).ι :=
  isIso_of_isOpenImmersion_of_opensRange_eq_top _ (by simp)

private def sBirationalIsoOfIso {S : Scheme.{u}} {X Y : Over S} (e : X ≅ Y) : SBirationalIso X Y where
  source := ⊤; sDense_source := IsSDense.top X.hom; target := ⊤; sDense_target := IsSDense.top Y.hom
  iso := asIso (⊤ : X.left.Opens).ι ≪≫ (Over.forget S).mapIso e ≪≫ (asIso (⊤ : Y.left.Opens).ι).symm
  over := by simp [Over.w]

/-- Every `S`-group scheme `G` admits a strict `S`-birational group law with `mulDom = ⊤`. -/
theorem exists_strictBirationalGroupLaw_of_grpObj (G : Over S) [GrpObj G] :
    ∃ L : StrictBirationalGroupLaw G, L.mulDom = ⊤ := by
  let m : G ⊗ G ⟶ G := MonObj.mul; let i : G ⟶ G := GrpObj.inv
  let ls : G ⊗ G ≅ G ⊗ G :=
    { hom := lift (fst G G) m, inv := lift (fst G G) (lift (fst G G ≫ i) (snd G G) ≫ m)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext; simp; rw [Category.assoc, lift_snd, Category.id_comp, comp_lift_assoc, ← Category.assoc, lift_fst, lift_snd]; exact (GrpObj.lift_inv_left_eq _ _ _).mpr (by simp [m])
      inv_hom_id := by apply CartesianMonoidalCategory.hom_ext; simp; rw [Category.assoc, lift_snd, Category.id_comp]; exact (GrpObj.eq_lift_inv_left _ _ _).mp rfl }
  let rs : G ⊗ G ≅ G ⊗ G :=
    { hom := lift m (snd G G), inv := lift (lift (fst G G) (snd G G ≫ i) ≫ m) (snd G G)
      hom_inv_id := by apply CartesianMonoidalCategory.hom_ext; rw [Category.assoc, lift_fst, Category.id_comp, comp_lift_assoc, lift_fst, ← Category.assoc, lift_snd]; exact (GrpObj.lift_inv_right_eq _ _ _).mpr (by simp [m]); simp
      inv_hom_id := by apply CartesianMonoidalCategory.hom_ext; rw [Category.assoc, lift_fst, Category.id_comp]; exact (GrpObj.eq_lift_inv_right _ _ _).mp rfl; simp }
  refine ⟨{
    mulDom := ⊤, sDense_mulDom := IsSDense.top _, mulHom := (⊤ : (G ⊗ G).left.Opens).ι ≫ m.left
    mulOver := by rw [Category.assoc, Over.w]
    leftShear := sBirationalIsoOfIso ls, leftShear_le := le_rfl
    leftShear_fst := by simp [sBirationalIsoOfIso, ls, prodFst], leftShear_snd := by simp [sBirationalIsoOfIso, ls, prodSnd]
    rightShear := sBirationalIsoOfIso rs, rightShear_le := le_rfl
    rightShear_fst := by simp [sBirationalIsoOfIso, rs, prodFst], rightShear_snd := by simp [sBirationalIsoOfIso, rs, prodSnd]
    assocDom := ⊤, sDense_assocDom := IsSDense.top _, assocLeftIn := by simp, assocRightIn := by simp
    assocOuterLeftIn := by simp, assocOuterRightIn := by simp
    assoc_eq := by
      have hL : (m ▷ G).left ≫ m.left = (α_ G G G).hom.left ≫ (G ◁ m).left ≫ m.left := by
        have h := congrArg Over.Hom.left (MonObj.mul_assoc G); rw [Over.comp_left, Over.comp_left, Over.comp_left] at h; exact h
      have htop_mul : ∀ {Z : Scheme.{u}} (x : Z ⟶ (G ⊗ G).left) (hx),
          IsOpenImmersion.lift (⊤ : (G ⊗ G).left.Opens).ι x hx ≫ (⊤ : (G ⊗ G).left.Opens).ι ≫ m.left = x ≫ m.left :=
        fun x hx ↦ by rw [← Category.assoc, IsOpenImmersion.lift_fac]
      rw [htop_mul, htop_mul]
      calc _ ≫ m.left
        _ = ((⊤ : ((G ⊗ G) ⊗ G).left.Opens).ι ≫ (m ▷ G).left) ≫ m.left := congrArg (· ≫ m.left) (by apply pullback.hom_ext <;> simp [Over.whiskerRight_left_fst, Over.whiskerRight_left_snd])
        _ = ((⊤ : ((G ⊗ G) ⊗ G).left.Opens).ι ≫ (α_ G G G).hom.left ≫ (G ◁ m).left) ≫ m.left := by simp only [Category.assoc, hL]
        _ = _ ≫ m.left := congrArg (· ≫ m.left) (by apply pullback.hom_ext <;> simp [Over.whiskerLeft_left_fst, Over.whiskerLeft_left_snd])
    leftXDense_mulDom := IsSDense.top _, rightXDense_mulDom := IsSDense.top _, leftXDense_leftShear_source := IsSDense.top _
    rightXDense_leftShear_source := IsSDense.top _, leftXDense_leftShear_target := IsSDense.top _, rightXDense_leftShear_target := IsSDense.top _
    leftXDense_rightShear_source := IsSDense.top _, rightXDense_rightShear_source := IsSDense.top _, leftXDense_rightShear_target := IsSDense.top _
    rightXDense_rightShear_target := IsSDense.top _ }, rfl⟩

/-- Left division partial map `(x, z) ↦ x⁻¹ z`, extracted from `leftShear.symm`. -/
def leftDivPartialMap (L : BirationalGroupLaw X) : SPartialMap (X ⊗ X) X where
  domain := L.leftShear.target
  sDense_domain := L.leftShear.sDense_target
  hom := L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodSnd X
  over := by
    rw [Category.assoc, Category.assoc, Over.w]
    exact L.leftShear.symm.over

/-- Right division partial map `(z, y) ↦ z y⁻¹`, extracted from `rightShear.symm`. -/
def rightDivPartialMap (L : BirationalGroupLaw X) : SPartialMap (X ⊗ X) X where
  domain := L.rightShear.target
  sDense_domain := L.rightShear.sDense_target
  hom := L.rightShear.iso.inv ≫ L.rightShear.source.ι ≫ prodFst X
  over := by
    rw [Category.assoc, Category.assoc, Over.w]
    exact L.rightShear.symm.over

/-- `leftShear` satisfies `m(x, x⁻¹ z) = z` on `leftShear.target`. -/
theorem leftShear_inv_mul (L : BirationalGroupLaw X) :
    L.leftShear.iso.inv ≫ (X ⊗ X).left.homOfLE L.leftShear_le ≫ L.mulHom =
      L.leftShear.target.ι ≫ prodSnd X := by
  rw [← L.leftShear_snd, Iso.inv_hom_id_assoc]

/-- `rightShear` satisfies `m(z y⁻¹, y) = z` on `rightShear.target`. -/
theorem rightShear_inv_mul (L : BirationalGroupLaw X) :
    L.rightShear.iso.inv ≫ (X ⊗ X).left.homOfLE L.rightShear_le ≫ L.mulHom =
      L.rightShear.target.ι ≫ prodFst X := by
  rw [← L.rightShear_fst, Iso.inv_hom_id_assoc]

end BirationalGroupLaw

namespace StrictBirationalGroupLaw

variable {S : Scheme.{u}} {X : Over S}

section SectionGraph
variable (a : S ⟶ X.left) (ha : a ≫ X.hom = 𝟙 S)
private def sectionGraph : X.left ⟶ (X ⊗ X).left :=
  pullback.lift (X.hom ≫ a) (𝟙 X.left) (by rw [Category.assoc, ha, Category.comp_id, Category.id_comp])
private def sectionGraphRes (Ω : (X ⊗ X).left.Opens) : (sectionGraph a ha ⁻¹ᵁ Ω).toScheme ⟶ Ω.toScheme :=
  IsOpenImmersion.lift Ω.ι ((sectionGraph a ha ⁻¹ᵁ Ω).ι ≫ sectionGraph a ha)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2)
private lemma sectionGraph_lift_eq {Ω₁ Ω₂ : (X ⊗ X).left.Opens} (φ : Ω₁.toScheme ⟶ Ω₂.toScheme)
    (hφ_over : φ ≫ Ω₂.ι ≫ (X ⊗ X).hom = Ω₁.ι ≫ (X ⊗ X).hom) (hφ_fst : φ ≫ Ω₂.ι ≫ prodFst X = Ω₁.ι ≫ prodFst X) :
    (sectionGraphRes a ha Ω₁ ≫ φ ≫ Ω₂.ι ≫ prodSnd X) ≫ sectionGraph a ha = sectionGraphRes a ha Ω₁ ≫ φ ≫ Ω₂.ι := by
  have hγ₁ : sectionGraph a ha ≫ prodFst X = X.hom ≫ a := pullback.lift_fst _ _ _
  have hγ₂ : sectionGraph a ha ≫ prodSnd X = 𝟙 X.left := pullback.lift_snd _ _ _
  have hsnd : prodSnd X ≫ X.hom = (X ⊗ X).hom := Over.w (CartesianMonoidalCategory.snd X X)
  have hres : sectionGraphRes a ha Ω₁ ≫ Ω₁.ι = (sectionGraph a ha ⁻¹ᵁ Ω₁).ι ≫ sectionGraph a ha := IsOpenImmersion.lift_fac _ _ _
  have hh_hom : (sectionGraphRes a ha Ω₁ ≫ φ ≫ Ω₂.ι ≫ prodSnd X) ≫ X.hom = (sectionGraph a ha ⁻¹ᵁ Ω₁).ι ≫ X.hom := by
    simp only [Category.assoc]; rw [hsnd, hφ_over, ← Category.assoc, hres, Category.assoc, ← hsnd, reassoc_of% hγ₂]
  apply pullback.hom_ext
  · rw [Category.assoc, ← Over.fst_left, hγ₁, ← Category.assoc, hh_hom, Category.assoc, ← hγ₁, ← Category.assoc, ← hres, Category.assoc, ← hφ_fst, Category.assoc, Category.assoc]
  · simp [← Over.snd_left, hγ₂]
private def restrictSectionShift {Ω₁ Ω₂ : (X ⊗ X).left.Opens} (φ : Ω₁.toScheme ⟶ Ω₂.toScheme)
    (hφ_over : φ ≫ Ω₂.ι ≫ (X ⊗ X).hom = Ω₁.ι ≫ (X ⊗ X).hom) (hφ_fst : φ ≫ Ω₂.ι ≫ prodFst X = Ω₁.ι ≫ prodFst X) :
    (sectionGraph a ha ⁻¹ᵁ Ω₁).toScheme ⟶ (sectionGraph a ha ⁻¹ᵁ Ω₂).toScheme :=
  IsOpenImmersion.lift (sectionGraph a ha ⁻¹ᵁ Ω₂).ι (sectionGraphRes a ha Ω₁ ≫ φ ≫ Ω₂.ι ≫ prodSnd X)
    (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]
        change sectionGraph a ha ((sectionGraphRes a ha Ω₁ ≫ φ ≫ Ω₂.ι ≫ prodSnd X) u) ∈ Ω₂
        rw [← Scheme.Hom.comp_apply, sectionGraph_lift_eq a ha φ hφ_over hφ_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
        exact (φ (sectionGraphRes a ha Ω₁ u)).2)
private theorem isSDense_preimage_sectionGraph {Ω : (X ⊗ X).left.Opens} (hΩ : IsLeftXDense X Ω) :
    IsSDense X.hom (sectionGraph a ha ⁻¹ᵁ Ω) := by
  let γ := sectionGraph a ha
  have hγ₁ : γ ≫ prodFst X = X.hom ≫ a := pullback.lift_fst _ _ _
  have hγ₂ : γ ≫ prodSnd X = 𝟙 X.left := pullback.lift_snd _ _ _
  have hsnd : prodSnd X ≫ X.hom = prodFst X ≫ X.hom := (Over.w (CartesianMonoidalCategory.snd X X)).trans (Over.w (CartesianMonoidalCategory.fst X X)).symm
  have hpb : IsPullback γ X.hom (prodFst X) a :=
    ⟨⟨hγ₁⟩, ⟨PullbackCone.IsLimit.mk _ (·.fst ≫ prodSnd X)
      (fun s ↦ by apply pullback.hom_ext
                  · simp only [Category.assoc, ← Over.fst_left]; rw [hγ₁, ← Category.assoc (prodSnd X), hsnd, Category.assoc, reassoc_of% s.condition, ← Category.assoc a X.hom a, ha, Category.id_comp, s.condition]
                  · rw [Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, hγ₂, Category.comp_id])
      (fun s ↦ by rw [Category.assoc, hsnd, reassoc_of% s.condition, ha, Category.comp_id])
      (fun s m hm _ ↦ by rw [← hm, Category.assoc, hγ₂, Category.comp_id])⟩⟩
  intro s
  have : IsIso (a.residueFieldMap s) := by
    rw [ConcreteCategory.isIso_iff_bijective]; refine ⟨(a.residueFieldMap s).hom.injective, fun y ↦ ?_⟩
    have hs_eq : X.hom (a s) = s := by rw [← Scheme.Hom.comp_apply, ha]; rfl
    have hcomp : X.hom.residueFieldMap (a s) ≫ a.residueFieldMap s = (S.residueFieldCongr hs_eq).hom := by
      rw [← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr ha s]; simp
    refine ⟨X.hom.residueFieldMap (a s) ((S.residueFieldCongr hs_eq).inv y), ?_⟩
    change (X.hom.residueFieldMap (a s) ≫ a.residueFieldMap s) _ = _
    rw [hcomp, ← ConcreteCategory.comp_apply, Scheme.residueFieldCongr_inv, Scheme.residueFieldCongr_trans_hom, Scheme.residueFieldCongr_refl]; rfl
  let hs : X.hom.fiber s ⟶ (prodFst X).fiber (a s) := pullback.map X.hom (S.fromSpecResidueField s)
    (prodFst X) (X.left.fromSpecResidueField (a s)) γ (Spec.map (a.residueFieldMap s)) a hpb.w.symm (by simp)
  have : IsIso hs := (isPullback_fiberToSpecResidueField_of_isPullback hpb s).isIso_fst_of_isIso
  have heq : X.hom.fiberι s ⁻¹' ((γ ⁻¹ᵁ Ω : X.left.Opens) : Set X.left) = hs ⁻¹' ((prodFst X).fiberι (a s) ⁻¹' (Ω : Set (X ⊗ X).left)) := by
    ext x; have hx : (prodFst X).fiberι (a s) (hs x) = γ (X.hom.fiberι s x) := by rw [← Scheme.Hom.comp_apply, show hs ≫ (prodFst X).fiberι (a s) = X.hom.fiberι s ≫ γ from pullback.lift_fst _ _ _, Scheme.Hom.comp_apply]
    exact iff_of_eq (congrArg (· ∈ (Ω : Set (X ⊗ X).left)) hx.symm)
  rw [heq]; exact (hΩ (a s)).preimage hs.isOpenMap
end SectionGraph

/-- For a strict birational group law on a smooth `S`-scheme `X`, the left translation map
`y ↦ m(a, y)` by any `S`-section `a : S ⟶ X` is an `S`-birational isomorphism of `X`. -/
theorem exists_leftTranslation_sBirationalIso [Smooth X.hom] (L : StrictBirationalGroupLaw X)
    (a : S ⟶ X.left) (ha : a ≫ X.hom = 𝟙 S) :
    ∃ (e : SBirationalIso X X)
      (hr : Set.range (pullback.lift (e.source.ι ≫ X.hom ≫ a) e.source.ι (by rw [Category.assoc, Category.assoc, ha, Category.comp_id])) ⊆ Set.range L.mulDom.ι),
      e.iso.hom ≫ e.target.ι = IsOpenImmersion.lift L.mulDom.ι (pullback.lift
        (e.source.ι ≫ X.hom ≫ a) e.source.ι (by rw [Category.assoc, Category.assoc, ha, Category.comp_id])) hr ≫ L.mulHom := by
  let γ := sectionGraph a ha; let U := γ ⁻¹ᵁ L.leftShear.source; let V := γ ⁻¹ᵁ L.leftShear.target
  have hγ₁ : γ ≫ prodFst X = X.hom ≫ a := pullback.lift_fst _ _ _; have hγ₂ : γ ≫ prodSnd X = 𝟙 X.left := pullback.lift_snd _ _ _
  have hinv_fst : L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodFst X = L.leftShear.target.ι ≫ prodFst X := by rw [← L.leftShear_fst, Iso.inv_hom_id_assoc]
  let homUV := restrictSectionShift a ha L.leftShear.iso.hom L.leftShear.over L.leftShear_fst
  let invVU := restrictSectionShift a ha L.leftShear.iso.inv L.leftShear.symm.over hinv_fst
  have hresU : sectionGraphRes a ha L.leftShear.source ≫ L.leftShear.source.ι = U.ι ≫ γ := IsOpenImmersion.lift_fac _ _ _
  have hresV : sectionGraphRes a ha L.leftShear.target ≫ L.leftShear.target.ι = V.ι ≫ γ := IsOpenImmersion.lift_fac _ _ _
  have hUV_ι : homUV ≫ V.ι = sectionGraphRes a ha L.leftShear.source ≫ L.leftShear.iso.hom ≫ L.leftShear.target.ι ≫ prodSnd X := IsOpenImmersion.lift_fac _ _ _
  have hVU_ι : invVU ≫ U.ι = sectionGraphRes a ha L.leftShear.target ≫ L.leftShear.iso.inv ≫ L.leftShear.source.ι ≫ prodSnd X := IsOpenImmersion.lift_fac _ _ _
  have hUV_res : homUV ≫ sectionGraphRes a ha L.leftShear.target = sectionGraphRes a ha L.leftShear.source ≫ L.leftShear.iso.hom := by
    rw [← cancel_mono L.leftShear.target.ι, Category.assoc, hresV, ← Category.assoc, hUV_ι, sectionGraph_lift_eq a ha L.leftShear.iso.hom L.leftShear.over L.leftShear_fst, Category.assoc]
  have hVU_res : invVU ≫ sectionGraphRes a ha L.leftShear.source = sectionGraphRes a ha L.leftShear.target ≫ L.leftShear.iso.inv := by
    rw [← cancel_mono L.leftShear.source.ι, Category.assoc, hresU, ← Category.assoc, hVU_ι, sectionGraph_lift_eq a ha L.leftShear.iso.inv L.leftShear.symm.over hinv_fst, Category.assoc]
  let e : SBirationalIso X X :=
    { source := U, sDense_source := isSDense_preimage_sectionGraph a ha L.leftXDense_leftShear_source
      target := V, sDense_target := isSDense_preimage_sectionGraph a ha L.leftXDense_leftShear_target
      iso := ⟨homUV, invVU,
        by rw [← cancel_mono U.ι, Category.assoc, hVU_ι, ← Category.assoc, hUV_res, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hresU, hγ₂, Category.comp_id, Category.id_comp],
        by rw [← cancel_mono V.ι, Category.assoc, hUV_ι, ← Category.assoc, hVU_res, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hresV, hγ₂, Category.comp_id, Category.id_comp]⟩
      over := by dsimp only; rw [← Category.assoc, hUV_ι, Category.assoc, Category.assoc, Category.assoc, show prodSnd X ≫ X.hom = (X ⊗ X).hom from Over.w (CartesianMonoidalCategory.snd X X), L.leftShear.over, ← Category.assoc, hresU, Category.assoc, ← Over.w (CartesianMonoidalCategory.snd X X), reassoc_of% hγ₂] }
  have hlift : pullback.lift (U.ι ≫ X.hom ≫ a) U.ι (by rw [Category.assoc, Category.assoc, ha, Category.comp_id]) = U.ι ≫ γ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, show pullback.fst X.hom X.hom = prodFst X from rfl, hγ₁]
    · rw [pullback.lift_snd, Category.assoc, show pullback.snd X.hom X.hom = prodSnd X from rfl, hγ₂, Category.comp_id]
  have hr : Set.range (pullback.lift (e.source.ι ≫ X.hom ≫ a) e.source.ι (by rw [Category.assoc, Category.assoc, ha, Category.comp_id])) ⊆ Set.range L.mulDom.ι := by
    change Set.range (pullback.lift (U.ι ≫ X.hom ≫ a) U.ι _) ⊆ Set.range L.mulDom.ι
    rw [hlift, ← hresU, ← Scheme.homOfLE_ι (X := (X ⊗ X).left) L.leftShear_le]; rintro _ ⟨u, rfl⟩; exact ⟨_, rfl⟩
  refine ⟨e, hr, ?_⟩
  have hl : IsOpenImmersion.lift L.mulDom.ι (pullback.lift (e.source.ι ≫ X.hom ≫ a) e.source.ι _) hr =
      sectionGraphRes a ha L.leftShear.source ≫ (X ⊗ X).left.homOfLE L.leftShear_le := by
    rw [← cancel_mono L.mulDom.ι, IsOpenImmersion.lift_fac]; conv_rhs => rw [Category.assoc, Scheme.homOfLE_ι, hresU]
    exact hlift
  rw [hl]; change homUV ≫ V.ι = (sectionGraphRes a ha L.leftShear.source ≫ _) ≫ L.mulHom
  rw [hUV_ι, L.leftShear_snd, Category.assoc]

end StrictBirationalGroupLaw

end Lib.AlgebraicGeometry.Neron.Existence
