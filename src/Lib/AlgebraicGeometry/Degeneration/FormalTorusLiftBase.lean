module

public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import Lib.AlgebraicGeometry.Degeneration.ThickeningAffine
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange

/-!
# Open Subgroup Schemes and Descent along Thickenings

General open-subgroup infrastructure for group schemes over a base scheme `S`:
* `openOver`, `openOverIncl`: the open subscheme `U ⊆ G` as an object over `S`.
* `openOverGrpObj`, `isMonHom_openOverIncl`: if `U ⊆ G` is topologically closed under the group
  operations of `G`, then `U` inherits a `GrpObj` structure over `S` for which `U ⟶ G` is a
  monoid homomorphism.
* `grpIsoOfOpenImmersionRangeEq`: two open-subgroup morphisms into `G` with the same topological
  range are isomorphic as group objects over `S`, compatibly with the inclusions.
* `thickeningOpenSet`, `thickeningOpenGrpObj`, `isAffine_thickeningOpen`: an open subgroup
  `j : H₀ ⟶ G ×_S S₀` over a thickening `s : S₀ ⟶ S` descends to an open subgroup scheme
  `openOver G (thickeningOpenSet s G j)` of `G`, which is affine whenever `s` has nilpotent ideal
  sheaf and `H₀` is affine.
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Lib.AlgebraicGeometry.Degeneration

universe u

/-- The open subscheme of `G : Over S` determined by an open subset `U : G.left.Opens`. -/
abbrev openOver {S : Scheme.{u}} (G : Over S) (U : G.left.Opens) : Over S :=
  Over.mk (U.ι ≫ G.hom)

/-- The canonical open immersion `openOver G U ⟶ G` over `S`. -/
abbrev openOverIncl {S : Scheme.{u}} (G : Over S) (U : G.left.Opens) : openOver G U ⟶ G :=
  Over.homMk U.ι

lemma range_overPullback_map_of_isOpenImmersion {S' S : Scheme.{u}} (f : S' ⟶ S)
    {U G : Over S} (i : U ⟶ G) [IsOpenImmersion i.left] (y : ((Over.pullback f).obj G).left) :
    y ∈ Set.range ((Over.pullback f).map i).left ↔
      pullback.fst G.hom f y ∈ Set.range i.left := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨pullback.fst U.hom f x, ?_⟩
    have h : ((Over.pullback f).map i).left ≫ pullback.fst G.hom f =
        pullback.fst U.hom f ≫ i.left := by
      simp [Over.pullback_map_left]
    exact (congrArg (fun φ : ((Over.pullback f).obj U).left ⟶ G.left ↦ φ x) h).symm
  · intro hy
    have hmem : y ∈ Set.range (pullback.fst (pullback.fst G.hom f) i.left) := by
      rw [IsOpenImmersion.range_pullbackFst]; exact hy
    obtain ⟨t, ht⟩ := hmem
    let e : pullback (pullback.fst G.hom f) i.left ⟶ ((Over.pullback f).obj U).left :=
      pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd G.hom f)
        (by rw [← i.w, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
    have he : e ≫ ((Over.pullback f).map i).left = pullback.fst (pullback.fst G.hom f) i.left := by
      apply pullback.hom_ext
      · simp [e, pullback.condition]
      · simp [e]
    exact ⟨e t, by rw [← Scheme.Hom.comp_apply, he, ht]⟩

lemma range_tensorHom_of_isOpenImmersion {S : Scheme.{u}} {U₁ U₂ X₁ X₂ : Over S}
    (i₁ : U₁ ⟶ X₁) (i₂ : U₂ ⟶ X₂) [IsOpenImmersion i₁.left] [IsOpenImmersion i₂.left]
    (z : (X₁ ⊗ X₂).left) :
    z ∈ Set.range (i₁ ⊗ₘ i₂).left ↔
      pullback.fst X₁.hom X₂.hom z ∈ Set.range i₁.left ∧
        pullback.snd X₁.hom X₂.hom z ∈ Set.range i₂.left := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨⟨pullback.fst U₁.hom U₂.hom w, ?_⟩, ⟨pullback.snd U₁.hom U₂.hom w, ?_⟩⟩
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.tensorHom_left_fst]
    · rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Over.tensorHom_left_snd]
  · rintro ⟨h₁, h₂⟩
    have hmem : z ∈ Set.range (pullback.fst (pullback.fst X₁.hom X₂.hom) i₁.left) := by
      rw [IsOpenImmersion.range_pullbackFst]; exact h₁
    obtain ⟨t, ht⟩ := hmem
    let e : pullback (pullback.fst X₁.hom X₂.hom) i₁.left ⟶ (U₁ ⊗ X₂).left :=
      pullback.lift (pullback.snd _ _) (pullback.fst _ _ ≫ pullback.snd X₁.hom X₂.hom)
        (by rw [← i₁.w, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
    have he : e ≫ (i₁ ▷ X₂).left = pullback.fst (pullback.fst X₁.hom X₂.hom) i₁.left := by
      apply pullback.hom_ext
      · simp [e, pullback.condition]
      · simp [e]
    let z' : (U₁ ⊗ X₂).left := e t
    have hz' : (i₁ ▷ X₂).left z' = z := by rw [← Scheme.Hom.comp_apply, he, ht]
    have h2' : pullback.snd U₁.hom X₂.hom z' ∈ Set.range i₂.left := by
      rwa [← Over.whiskerRight_left_snd i₁ (R := X₂), Scheme.Hom.comp_apply, hz']
    have hmem2 : z' ∈ Set.range (pullback.fst (pullback.snd U₁.hom X₂.hom) i₂.left) := by
      rw [IsOpenImmersion.range_pullbackFst]; exact h2'
    obtain ⟨t', ht'⟩ := hmem2
    let e' : pullback (pullback.snd U₁.hom X₂.hom) i₂.left ⟶ (U₁ ⊗ U₂).left :=
      pullback.lift (pullback.fst _ _ ≫ pullback.fst U₁.hom X₂.hom) (pullback.snd _ _)
        (by rw [← i₂.w, ← Category.assoc, ← pullback.condition, Category.assoc, pullback.condition,
          Category.assoc])
    have he' : e' ≫ (i₁ ⊗ₘ i₂).left =
        pullback.fst (pullback.snd U₁.hom X₂.hom) i₂.left ≫ (i₁ ▷ X₂).left := by
      apply pullback.hom_ext
      · simp [e']
      · simp [e', pullback.condition]
    exact ⟨e' t', by rw [← Scheme.Hom.comp_apply, he', Scheme.Hom.comp_apply, ht', hz']⟩

/-- Equip an open subscheme `U ⊆ G` closed under the group operations of `G` with a `GrpObj`
structure over `S`. -/
@[instance_reducible]
noncomputable def openOverGrpObj {S : Scheme.{u}} (G : Over S) [GrpObj G] (U : G.left.Opens)
    (h1 : Set.range η[G].left ⊆ Set.range U.ι)
    (hmul : Set.range ((openOverIncl G U ⊗ₘ openOverIncl G U) ≫ μ[G]).left ⊆ Set.range U.ι)
    (hinv : Set.range (openOverIncl G U ≫ ι[G]).left ⊆ Set.range U.ι) :
    GrpObj (openOver G U) :=
  let ιU : openOver G U ⟶ G := openOverIncl G U
  let oneU : 𝟙_ (Over S) ⟶ openOver G U :=
    Over.homMk (IsOpenImmersion.lift U.ι η[G].left h1) (by
      dsimp only [openOver, Over.mk_hom]
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w η[G])
  let mulU : openOver G U ⊗ openOver G U ⟶ openOver G U :=
    Over.homMk (IsOpenImmersion.lift U.ι ((ιU ⊗ₘ ιU) ≫ μ[G]).left hmul) (by
      dsimp only [openOver, Over.mk_hom]
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w ((ιU ⊗ₘ ιU) ≫ μ[G]))
  let invU : openOver G U ⟶ openOver G U :=
    Over.homMk (IsOpenImmersion.lift U.ι (ιU ≫ ι[G]).left hinv) (by
      dsimp only [openOver, Over.mk_hom]
      rw [← Category.assoc, IsOpenImmersion.lift_fac]; exact Over.w (ιU ≫ ι[G]))
  have h1' : oneU ≫ ιU = η[G] :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι η[G].left h1)
  have hmul' : mulU ≫ ιU = (ιU ⊗ₘ ιU) ≫ μ[G] :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι ((ιU ⊗ₘ ιU) ≫ μ[G]).left hmul)
  have hinv' : invU ≫ ιU = ιU ≫ ι[G] :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac U.ι (ιU ≫ ι[G]).left hinv)
  have cancel_ι : ∀ {X : Over S} {a b : X ⟶ openOver G U}, a ≫ ιU = b ≫ ιU → a = b :=
    fun h ↦ Over.OverMorphism.ext ((cancel_mono U.ι).mp (congrArg Over.Hom.left h))
  { one := oneU
    mul := mulU
    inv := invU
    one_mul := cancel_ι (by
      rw [Category.assoc, hmul', ← Category.assoc, whiskerRight_comp_tensorHom, h1',
        ← Category.id_comp η[G], ← Category.comp_id ιU, ← tensorHom_comp_tensorHom_assoc,
        id_tensorHom, tensorHom_id, MonObj.one_mul, leftUnitor_naturality, Category.comp_id])
    mul_one := cancel_ι (by
      rw [Category.assoc, hmul', ← Category.assoc, whiskerLeft_comp_tensorHom, h1',
        ← Category.comp_id ιU, ← Category.id_comp η[G], ← tensorHom_comp_tensorHom_assoc,
        tensorHom_id, id_tensorHom, MonObj.mul_one, rightUnitor_naturality, Category.comp_id])
    mul_assoc := cancel_ι (by
      rw [Category.assoc, hmul', ← Category.assoc, whiskerRight_comp_tensorHom, hmul',
        ← Category.comp_id ιU, ← tensorHom_comp_tensorHom_assoc, tensorHom_id, MonObj.mul_assoc]
      simp only [Category.comp_id]
      rw [associator_naturality_assoc, Category.assoc, Category.assoc, hmul',
        ← Category.assoc (openOver G U ◁ mulU), whiskerLeft_comp_tensorHom, hmul',
        ← Category.comp_id ιU, ← tensorHom_comp_tensorHom_assoc, id_tensorHom, Category.comp_id])
    left_inv := cancel_ι (by
      have hl : lift invU (𝟙 (openOver G U)) ≫ (ιU ⊗ₘ ιU) = ιU ≫ lift ι[G] (𝟙 G) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [hinv']
      rw [Category.assoc, hmul', ← Category.assoc, hl, Category.assoc, GrpObj.left_inv,
        Category.assoc, h1', ← Category.assoc, toUnit_unique (ιU ≫ toUnit G) (toUnit _)])
    right_inv := cancel_ι (by
      have hr : lift (𝟙 (openOver G U)) invU ≫ (ιU ⊗ₘ ιU) = ιU ≫ lift (𝟙 G) ι[G] := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [hinv']
      rw [Category.assoc, hmul', ← Category.assoc, hr, Category.assoc, GrpObj.right_inv,
        Category.assoc, h1', ← Category.assoc, toUnit_unique (ιU ≫ toUnit G) (toUnit _)]) }

lemma isMonHom_openOverIncl {S : Scheme.{u}} (G : Over S) [GrpObj G] (U : G.left.Opens)
    (h1 : Set.range η[G].left ⊆ Set.range U.ι)
    (hmul : Set.range ((openOverIncl G U ⊗ₘ openOverIncl G U) ≫ μ[G]).left ⊆ Set.range U.ι)
    (hinv : Set.range (openOverIncl G U ≫ ι[G]).left ⊆ Set.range U.ι) :
    letI := openOverGrpObj G U h1 hmul hinv
    IsMonHom (openOverIncl G U) :=
  letI := openOverGrpObj G U h1 hmul hinv
  { one_hom := by
      apply Over.OverMorphism.ext
      exact IsOpenImmersion.lift_fac U.ι η[G].left h1
    mul_hom := by
      apply Over.OverMorphism.ext
      exact IsOpenImmersion.lift_fac U.ι ((openOverIncl G U ⊗ₘ openOverIncl G U) ≫ μ[G]).left hmul }

/-- Two open-subgroup morphisms into the same group scheme with equal range are isomorphic as
group objects over `S`, compatibly with the inclusions. -/
noncomputable def grpIsoOfOpenImmersionRangeEq {S : Scheme.{u}} {G H₁ H₂ : Over S}
    [GrpObj G] [GrpObj H₁] [GrpObj H₂]
    (i₁ : H₁ ⟶ G) (i₂ : H₂ ⟶ G) [IsOpenImmersion i₁.left] [IsOpenImmersion i₂.left]
    [IsMonHom i₁] [IsMonHom i₂] (hr : Set.range i₁.left = Set.range i₂.left) :
    Grp.mk H₁ ≅ Grp.mk H₂ := by
  let e : H₁ ≅ H₂ := Over.isoMk (IsOpenImmersion.isoOfRangeEq i₁.left i₂.left hr) (by
    rw [← Over.w i₂, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc, Over.w i₁])
  have he : e.hom ≫ i₂ = i₁ :=
    Over.OverMorphism.ext (IsOpenImmersion.isoOfRangeEq_hom_fac i₁.left i₂.left hr)
  have cancel_i₂ : ∀ {X : Over S} {a b : X ⟶ H₂}, a ≫ i₂ = b ≫ i₂ → a = b :=
    fun h ↦ Over.OverMorphism.ext ((cancel_mono i₂.left).mp (congrArg Over.Hom.left h))
  refine Grp.mkIso e (cancel_i₂ ?_) (cancel_i₂ ?_)
  · rw [Category.assoc, he, IsMonHom.one_hom, IsMonHom.one_hom]
  · rw [Category.assoc, he, IsMonHom.mul_hom, Category.assoc, IsMonHom.mul_hom,
      tensorHom_comp_tensorHom_assoc, he]

lemma grpIsoOfOpenImmersionRangeEq_hom_comp {S : Scheme.{u}} {G H₁ H₂ : Over S}
    [GrpObj G] [GrpObj H₁] [GrpObj H₂]
    (i₁ : H₁ ⟶ G) (i₂ : H₂ ⟶ G) [IsOpenImmersion i₁.left] [IsOpenImmersion i₂.left]
    [IsMonHom i₁] [IsMonHom i₂] (hr : Set.range i₁.left = Set.range i₂.left) :
    (grpIsoOfOpenImmersionRangeEq i₁ i₂ hr).hom.hom.hom ≫ i₂ = i₁ :=
  Over.OverMorphism.ext (IsOpenImmersion.isoOfRangeEq_hom_fac i₁.left i₂.left hr)

/-- The open subset of `G` corresponding to an open subgroup `j : H₀ ⟶ G ×_S S₀` over a
thickening `s : S₀ ⟶ S`. -/
noncomputable def thickeningOpenSet {S₀ S : Scheme.{u}} (s : S₀ ⟶ S) [IsThickening s]
    (G : Over S) {H₀ : Over S₀} (j : H₀ ⟶ (Over.pullback s).obj G) [IsOpenImmersion j.left] :
    G.left.Opens :=
  ⟨(pullback.fst G.hom s).base '' Set.range j.left,
    (IsUniversalHomeomorphism.isHomeomorph (pullback.fst G.hom s)).isOpenMap _
      j.left.isOpenEmbedding.isOpen_range⟩

lemma preimage_thickeningOpenSet {S₀ S : Scheme.{u}} (s : S₀ ⟶ S) [IsThickening s]
    (G : Over S) {H₀ : Over S₀} (j : H₀ ⟶ (Over.pullback s).obj G) [IsOpenImmersion j.left] :
    pullback.fst G.hom s ⁻¹ᵁ thickeningOpenSet s G j = j.left.opensRange := by
  ext x
  exact (IsUniversalHomeomorphism.isHomeomorph (pullback.fst G.hom s)).injective.mem_set_image

lemma thickeningOpenSet_closed {S₀ S : Scheme.{u}} (s : S₀ ⟶ S) [IsThickening s]
    (G : Over S) [GrpObj G] {H₀ : Over S₀} [GrpObj H₀]
    (j : H₀ ⟶ (Over.pullback s).obj G) [IsOpenImmersion j.left] [IsMonHom j] :
    let U := thickeningOpenSet s G j
    Set.range η[G].left ⊆ Set.range U.ι ∧
      Set.range ((openOverIncl G U ⊗ₘ openOverIncl G U) ≫ μ[G]).left ⊆ Set.range U.ι ∧
      Set.range (openOverIncl G U ≫ ι[G]).left ⊆ Set.range U.ι := by
  intro U
  have hs : Function.Surjective s.base := (IsUniversalHomeomorphism.isHomeomorph s).surjective
  have hp : Function.Surjective (pullback.fst G.hom s).base :=
    (IsUniversalHomeomorphism.isHomeomorph (pullback.fst G.hom s)).surjective
  have hrangeU : Set.range U.ι = (U : Set G.left) := Scheme.Opens.range_ι U
  have hpre : ∀ z, (pullback.fst G.hom s).base z ∈ (U : Set G.left) ↔ z ∈ Set.range j.left :=
    fun z ↦ by
      have := congrArg (z ∈ ·) (congrArg SetLike.coe (preimage_thickeningOpenSet s G j))
      simpa using this
  have h1_fst : η[(Over.pullback s).obj G].left ≫ pullback.fst G.hom s = s ≫ η[G].left := by
    have h := TauCeti.GroupScheme.pullback_mapGrp_one_left_fst s (Grp.mk G) (𝟙_ (Over S₀))
    simp [Hom.one_def] at h; exact h
  have hinv_fst : ι[(Over.pullback s).obj G].left ≫ pullback.fst G.hom s =
      pullback.fst G.hom s ≫ ι[G].left := by
    have h := TauCeti.GroupScheme.pullback_mapGrp_inv_left_fst s (Grp.mk G)
      ((Over.pullback s).obj G) (𝟙 _)
    simp at h; exact h
  have hmul_fst : μ[(Over.pullback s).obj G].left ≫ pullback.fst G.hom s =
      (Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫ pullback.fst (G ⊗ G).hom s ≫
        μ[G].left := by
    change ((Functor.LaxMonoidal.μ (Over.pullback s) G G).left ≫
      ((Over.pullback s).map μ[G]).left) ≫ pullback.fst G.hom s = _
    rw [Category.assoc]; congr 1; simp [Over.pullback_map_left]
  refine ⟨?_, ?_, ?_⟩
  · rintro y ⟨x, rfl⟩
    rw [hrangeU]; obtain ⟨x₀, rfl⟩ := hs x
    rw [← Scheme.Hom.comp_apply, ← h1_fst, Scheme.Hom.comp_apply, hpre]
    have h1j : η[H₀].left ≫ j.left = η[(Over.pullback s).obj G].left :=
      congrArg Over.Hom.left (IsMonHom.one_hom j)
    exact ⟨η[H₀].left x₀, by rw [← Scheme.Hom.comp_apply, h1j]⟩
  · rintro y ⟨w, rfl⟩
    rw [hrangeU]
    let w' : (G ⊗ G).left := (openOverIncl G U ⊗ₘ openOverIncl G U).left w
    have hp2 : Function.Surjective (pullback.fst (G ⊗ G).hom s).base :=
      (IsUniversalHomeomorphism.isHomeomorph (pullback.fst (G ⊗ G).hom s)).surjective
    obtain ⟨z₀, hz₀⟩ := hp2 w'
    let eμ := Functor.LaxMonoidal.μ (Over.pullback s) G G
    have : IsIso eμ.left := inferInstanceAs (IsIso ((Over.forget S₀).map eμ))
    have : IsIso eμ.left.base := inferInstanceAs (IsIso (Scheme.forgetToTop.map eμ.left))
    obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso eμ.left.base).2 z₀
    have hw' : pullback.fst (G ⊗ G).hom s (eμ.left z) = w' := by rw [hz, hz₀]
    let Gs := (Over.pullback s).obj G
    have hzfst : pullback.fst Gs.hom Gs.hom z ∈ Set.range j.left := by
      rw [← hpre, ← Scheme.Hom.comp_apply, ← Over.μ_pullback_left_fst_fst, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, hw']
      change pullback.fst G.hom G.hom ((openOverIncl G U ⊗ₘ openOverIncl G U).left w) ∈ (U : Set _)
      rw [← Scheme.Hom.comp_apply, Over.tensorHom_left_fst, Scheme.Hom.comp_apply, ← hrangeU]
      exact ⟨_, rfl⟩
    have hzsnd : pullback.snd Gs.hom Gs.hom z ∈ Set.range j.left := by
      rw [← hpre, ← Scheme.Hom.comp_apply, ← Over.μ_pullback_left_fst_snd, Scheme.Hom.comp_apply,
        Scheme.Hom.comp_apply, hw']
      change pullback.snd G.hom G.hom ((openOverIncl G U ⊗ₘ openOverIncl G U).left w) ∈ (U : Set _)
      rw [← Scheme.Hom.comp_apply, Over.tensorHom_left_snd, Scheme.Hom.comp_apply, ← hrangeU]
      exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := (range_tensorHom_of_isOpenImmersion j j z).mpr ⟨hzfst, hzsnd⟩
    have hy : ((openOverIncl G U ⊗ₘ openOverIncl G U) ≫ μ[G]).left w =
        pullback.fst G.hom s (μ[(Over.pullback s).obj G].left z) := by
      rw [← Scheme.Hom.comp_apply, hmul_fst, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hw']; rfl
    rw [hy, hpre, ← ht, ← Scheme.Hom.comp_apply]
    have hmj : μ[H₀].left ≫ j.left = (j ⊗ₘ j).left ≫ μ[(Over.pullback s).obj G].left :=
      congrArg Over.Hom.left (IsMonHom.mul_hom j)
    rw [← hmj, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  · rintro y ⟨w, rfl⟩
    rw [hrangeU]; obtain ⟨z, hz⟩ := hp (U.ι w)
    obtain ⟨t, rfl⟩ : z ∈ Set.range j.left := by rw [← hpre, hz, ← hrangeU]; exact ⟨w, rfl⟩
    have hy : (openOverIncl G U ≫ ι[G]).left w =
        pullback.fst G.hom s (ι[(Over.pullback s).obj G].left (j.left t)) := by
      rw [← Scheme.Hom.comp_apply, hinv_fst, Scheme.Hom.comp_apply, hz]; rfl
    rw [hy, hpre]
    have hij : ι[H₀].left ≫ j.left = j.left ≫ ι[(Over.pullback s).obj G].left :=
      congrArg Over.Hom.left (GrpObj.inv_hom j)
    exact ⟨ι[H₀].left t, by rw [← Scheme.Hom.comp_apply, hij, Scheme.Hom.comp_apply]⟩

/-- The `GrpObj` structure on the open subscheme `openOver G (thickeningOpenSet s G j)`. -/
@[instance_reducible]
noncomputable def thickeningOpenGrpObj {S₀ S : Scheme.{u}} (s : S₀ ⟶ S) [IsThickening s]
    (G : Over S) [GrpObj G] {H₀ : Over S₀} [GrpObj H₀]
    (j : H₀ ⟶ (Over.pullback s).obj G) [IsOpenImmersion j.left] [IsMonHom j] :
    GrpObj (openOver G (thickeningOpenSet s G j)) :=
  let h := thickeningOpenSet_closed s G j
  openOverGrpObj G (thickeningOpenSet s G j) h.1 h.2.1 h.2.2

lemma isAffine_thickeningOpen {S₀ S : Scheme.{u}} (s : S₀ ⟶ S) [IsThickening s]
    {m : ℕ} (hm : s.ker ^ m = ⊥) (G : Over S) {H₀ : Over S₀}
    (j : H₀ ⟶ (Over.pullback s).obj G) [IsOpenImmersion j.left] [IsAffine H₀.left] :
    IsAffine (openOver G (thickeningOpenSet s G j)).left := by
  have hker : (pullback.fst G.hom s).ker ^ m = ⊥ := by
    rw [Scheme.IdealSheafData.ker_fst_of_isClosedImmersion, ← Scheme.IdealSheafData.comap_pow,
      hm, Scheme.IdealSheafData.comap_bot]
  have hpre : IsAffineOpen (pullback.fst G.hom s ⁻¹ᵁ thickeningOpenSet s G j) := by
    rw [preimage_thickeningOpenSet]
    exact isAffineOpen_opensRange j.left
  exact isAffineOpen_of_isAffineOpen_preimage (pullback.fst G.hom s) hker hpre

end Lib.AlgebraicGeometry.Degeneration
