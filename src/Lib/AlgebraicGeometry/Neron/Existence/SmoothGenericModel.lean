module

public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.CategoryTheory.Monoidal.Grp.Translation
import Lib.AlgebraicGeometry.Neron.Existence.Setup
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.CategoryTheory.Comma.Over

/-!
# Smooth Generic Models of an Abelian Variety over a DVR

Defines `SmoothGenericModel R K A` (a smooth `R`-scheme `W` of relative dimension `dim_K T₀A` whose
generic fibre is identified with a nonempty open `U ⊆ A`), proves that every `SmoothGenericModel`
is automatically integral, constructs its canonical stalk-to-function-field embedding
`stalkToFunctionField : 𝒪_{W, x} ⟶ K(A)`, and defines generic-marking translation `M.translate a`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing TopologicalSpace

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

/-- A smooth `R`-scheme `W` of relative dimension `d = dim_K T₀A` whose generic fibre is marked as
a nonempty open subscheme `U ⊆ A`. -/
structure SmoothGenericModel (R K : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (A : TauCeti.AlgebraicGeometry.AbelianVariety K) where
  W : Scheme.{u}
  over : W.Over (Spec (.of R))
  smoothDim : SmoothOfRelativeDimension (Module.finrank K A.TangentSpace) (W ↘ Spec (.of R))
  U : A.toScheme.Opens
  nonempty_U : Nonempty U
  genericIso : TauCeti.genericFiber R K (W ↘ Spec (.of R)) ≅ Over.mk (U.ι ≫ A.toOver.hom)

namespace SmoothGenericModel

attribute [instance] SmoothGenericModel.over SmoothGenericModel.smoothDim
  SmoothGenericModel.nonempty_U

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}

/-- Over a DVR, the generic-fibre inclusion of any flat `R`-scheme is dominant. -/
theorem isDominant_genericFiberι_of_flat {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) [Flat f] :
    IsDominant (TauCeti.genericFiberι R K f) := by
  refine ⟨?_⟩
  have hrange : Set.range (TauCeti.genericFiberι R K f) = { x : X | f x ≠ closedPoint R } := by
    rw [TauCeti.genericFiberι, Scheme.Pullback.range_fst]
    ext x
    exact mem_opensRange_specAlgebraMap_iff R K (f x)
  rw [DenseRange, hrange, dense_iff_inter_open]
  intro O hO ⟨y, hyO⟩
  obtain ⟨z, hzsp, hzf⟩ := Flat.generalizingMap f (genericPoint_specializes (f y))
  have hgen : genericPoint (Spec (.of R)) ≠ closedPoint R := by
    rw [genericPoint_spec_eq_specAlgebraMap R K]
    intro heq
    have hm := (mem_opensRange_specAlgebraMap_iff R K (closedPoint R)).mp
      (heq ▸ ⟨closedPoint K, rfl⟩)
    exact hm rfl
  exact ⟨z, hzsp.mem_open hO hyO, by change f z ≠ closedPoint R; rwa [hzf]⟩

/-- Every `SmoothGenericModel` is integral. -/
instance isIntegral (M : SmoothGenericModel R K A) : IsIntegral M.W := by
  have : Smooth (M.W ↘ Spec (.of R)) :=
    SmoothOfRelativeDimension.smooth (Module.finrank K A.TangentSpace) (M.W ↘ Spec (.of R))
  have hdom : IsDominant (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) :=
    isDominant_genericFiberι_of_flat (M.W ↘ Spec (.of R))
  have : IsIntegral M.U.toScheme := isIntegral_of_isOpenImmersion M.U.ι
  have : IrreducibleSpace (Over.mk (M.U.ι ≫ A.toOver.hom)).left :=
    inferInstanceAs (IrreducibleSpace M.U.toScheme)
  have : IrreducibleSpace (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left :=
    M.genericIso.inv.left.homeomorph.irreducibleSpace_iff.mp inferInstance
  have : Nonempty M.W :=
    (inferInstance : Nonempty (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left).map
      (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)))
  have : PreirreducibleSpace M.W := ⟨by
    have hcl : closure (Set.range (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)))) = Set.univ :=
      hdom.denseRange.closure_eq
    rw [← hcl, ← Set.image_univ]
    exact (IsPreirreducible.image (PreirreducibleSpace.isPreirreducible_univ
      (X := (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left))
      _ (TauCeti.genericFiberι R K _).continuous.continuousOn).closure⟩
  have : IrreducibleSpace M.W := ⟨inferInstance⟩
  have : IsLocallyNoetherian M.W := LocallyOfFiniteType.isLocallyNoetherian (M.W ↘ Spec (.of R))
  have : TauCeti.AlgebraicGeometry.IsRegular M.W :=
    ⟨fun x ↦ TauCeti.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth (M.W ↘ Spec (.of R)) x⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced M.W

/-- The canonical morphism from `𝒪_{W, x}` to `K(A)` induced by `M.genericIso`. -/
def stalkToFunctionField (M : SmoothGenericModel R K A) (x : M.W) :
    M.W.presheaf.stalk x ⟶ A.toScheme.functionField :=
  haveI : Smooth (M.W ↘ Spec (.of R)) :=
    SmoothOfRelativeDimension.smooth (Module.finrank K A.TangentSpace) (M.W ↘ Spec (.of R))
  haveI : IsDominant (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) :=
    isDominant_genericFiberι_of_flat (M.W ↘ Spec (.of R))
  haveI : IsOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))) :=
    TauCeti.isOpenImmersion_genericFiberι R K (M.W ↘ Spec (.of R))
  haveI : IsIntegral M.U.toScheme := isIntegral_of_isOpenImmersion M.U.ι
  haveI : IrreducibleSpace (Over.mk (M.U.ι ≫ A.toOver.hom)).left :=
    inferInstanceAs (IrreducibleSpace M.U.toScheme)
  haveI : IrreducibleSpace (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left :=
    M.genericIso.inv.left.homeomorph.irreducibleSpace_iff.mp inferInstance
  haveI : IsIntegral (TauCeti.genericFiber R K (M.W ↘ Spec (.of R))).left :=
    isIntegral_of_isOpenImmersion (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R)))
  haveI : IsIso M.U.ι.functionFieldMap := inferInstance
  M.W.presheaf.stalkSpecializes (genericPoint_specializes x) ≫
    (TauCeti.genericFiberι R K (M.W ↘ Spec (.of R))).functionFieldMap ≫
    M.genericIso.inv.left.functionFieldMap ≫
    inv M.U.ι.functionFieldMap

/-- Translate a `SmoothGenericModel`'s generic marking by a `K`-point `a` of `A`. -/
def translate (M : SmoothGenericModel R K A)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) : SmoothGenericModel R K A where
  W := M.W
  over := M.over
  smoothDim := M.smoothDim
  U := (TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U
  nonempty_U := by
    obtain ⟨u, hu⟩ := M.nonempty_U
    refine ⟨(TauCeti.leftTranslation a).hom.left u, ?_⟩
    change (TauCeti.leftTranslation a).inv.left ((TauCeti.leftTranslation a).hom.left u) ∈ M.U
    have h : ((TauCeti.leftTranslation a).hom.left ≫ (TauCeti.leftTranslation a).inv.left) u = u := by
      rw [← Over.comp_left, (TauCeti.leftTranslation a).hom_inv_id]; rfl
    rw [Scheme.Hom.comp_apply] at h; rw [h]; exact hu
  genericIso :=
    M.genericIso ≪≫
      { hom := Over.homMk
          (IsOpenImmersion.lift ((TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U).ι
            (M.U.ι ≫ (TauCeti.leftTranslation a).hom.left) (by
              rintro _ ⟨u, rfl⟩
              rw [Scheme.Opens.range_ι]
              change (TauCeti.leftTranslation a).inv.left
                ((TauCeti.leftTranslation a).hom.left (M.U.ι u)) ∈ M.U
              have h : ((TauCeti.leftTranslation a).hom.left ≫
                  (TauCeti.leftTranslation a).inv.left) (M.U.ι u) = M.U.ι u := by
                rw [← Over.comp_left, (TauCeti.leftTranslation a).hom_inv_id]; rfl
              rw [Scheme.Hom.comp_apply] at h; rw [h]; exact u.2))
          (by
            change _ ≫ ((TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U).ι ≫ A.toOver.hom =
              M.U.ι ≫ A.toOver.hom
            rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Over.w])
        inv := Over.homMk
          (IsOpenImmersion.lift M.U.ι
            (((TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U).ι ≫
              (TauCeti.leftTranslation a).inv.left)
            (by rintro _ ⟨u, rfl⟩; rw [Scheme.Opens.range_ι]; exact u.2))
          (by
            change _ ≫ M.U.ι ≫ A.toOver.hom =
              ((TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U).ι ≫ A.toOver.hom
            rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, Over.w])
        hom_inv_id := by
          ext1; simp only [Over.comp_left, Over.id_left, Over.homMk_left]
          rw [← cancel_mono M.U.ι, Category.assoc,
            IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac,
            Category.assoc, ← Over.comp_left, (TauCeti.leftTranslation a).hom_inv_id,
            Over.id_left, Category.comp_id, Category.id_comp]
        inv_hom_id := by
          ext1; simp only [Over.comp_left, Over.id_left, Over.homMk_left]
          rw [← cancel_mono ((TauCeti.leftTranslation a).inv.left ⁻¹ᵁ M.U).ι, Category.assoc,
            IsOpenImmersion.lift_fac, ← Category.assoc, IsOpenImmersion.lift_fac,
            Category.assoc, ← Over.comp_left, (TauCeti.leftTranslation a).inv_hom_id,
            Over.id_left, Category.comp_id, Category.id_comp] }

end SmoothGenericModel

end Lib.AlgebraicGeometry.Neron.Existence
