module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueOps
public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueSep
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Group Structure on the Glued Néron Model (BLR §7.1)

Glues `mulChart` and `invChart` into `gluedMul` and `gluedInv` on `gluedN G eK`, proves the
`GrpObj (gluedN G eK)` axioms, verifies `IsMonHom (eN G eK).hom` and `IsMonHom (cosetChart G eK 1)`,
and packages the result as `GluedNeronGroupData` and `exists_gluedNeronGroupData`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing MonObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section GroupStructure

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] [IsSeparated G.hom]
  (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver)
  [IsMonHom eK.hom]

/-- Indexing wrapper around `mulChart` matching `(gluedNProdOpenCover G eK).X ij`. -/
def mulChartIdx (ij : (gluedNProdOpenCover G eK).I₀) :
    (gluedNProdOpenCover G eK).X ij ⟶ (gluedN G eK).left :=
  (mulChart G eK ij.1 ij.2).left

lemma mulChart_glue (ij₁ ij₂ : (gluedNProdOpenCover G eK).I₀) :
    pullback.fst ((gluedNProdOpenCover G eK).f ij₁) ((gluedNProdOpenCover G eK).f ij₂) ≫
      mulChartIdx G eK ij₁ =
    pullback.snd ((gluedNProdOpenCover G eK).f ij₁) ((gluedNProdOpenCover G eK).f ij₂) ≫
      mulChartIdx G eK ij₂ := by
  have : Flat (pullback.fst G.hom G.hom) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback G.hom G.hom).flip inferInstance
  have : Flat (G ⊗ G).hom := Flat.comp (pullback.fst G.hom G.hom) G.hom
  have : Flat (cosetChart G eK ij₁.1 ⊗ₘ cosetChart G eK ij₁.2).left := by
    rw [Over.tensorHom_left]; infer_instance
  have : Flat (cosetChart G eK ij₂.1 ⊗ₘ cosetChart G eK ij₂.2).left := by
    rw [Over.tensorHom_left]; infer_instance
  exact glueChart_eq_of_genericFiber_eq G eK
    (cosetChart G eK ij₁.1 ⊗ₘ cosetChart G eK ij₁.2)
    (cosetChart G eK ij₂.1 ⊗ₘ cosetChart G eK ij₂.2)
    (mulChart G eK ij₁.1 ij₁.2) (mulChart G eK ij₂.1 ij₂.2) _
    (map_mulChart_eN G eK ij₁.1 ij₁.2) (map_mulChart_eN G eK ij₂.1 ij₂.2)

/-- Multiplication morphism `gluedN G eK ⊗ gluedN G eK ⟶ gluedN G eK` over `Spec R`. -/
def gluedMul : gluedN G eK ⊗ gluedN G eK ⟶ gluedN G eK :=
  Over.homMk ((gluedNProdOpenCover G eK).glueMorphisms
      (mulChartIdx G eK) (mulChart_glue G eK))
    ((gluedNProdOpenCover G eK).hom_ext _ _ fun ij ↦ by
      rw [Scheme.Cover.ι_glueMorphisms_assoc]
      exact (Over.w (mulChart G eK ij.1 ij.2)).trans
        (Over.w (cosetChart G eK ij.1 ⊗ₘ cosetChart G eK ij.2)).symm)

private lemma map_gluedMul_eN :
    Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap R K)) (gluedN G eK) (gluedN G eK) ≫
      (Over.pullback (Spec.algebraMap R K)).map (gluedMul G eK) ≫ (eN G eK).hom =
      ((eN G eK).hom ⊗ₘ (eN G eK).hom) ≫ μ[A.toOver] := by
  let F := Over.pullback (Spec.algebraMap R K)
  have hchart : (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) ≫ gluedMul G eK = mulChart G eK 1 1 :=
    Over.OverMorphism.ext
      (Scheme.Cover.ι_glueMorphisms (gluedNProdOpenCover G eK) (mulChartIdx G eK)
        (mulChart_glue G eK) (1, 1))
  have heq : F.map (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) ≫ F.map (gluedMul G eK) ≫
      (eN G eK).hom = F.map (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) ≫
      (Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK)).inv ≫
      ((eN G eK).hom ⊗ₘ (eN G eK).hom) ≫ μ[A.toOver] := by
    rw [← Category.assoc, ← Functor.map_comp, hchart, map_mulChart_eN]
  have hiso : IsIso (F.map (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1)) := by
    rw [show F.map (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) =
        (Functor.Monoidal.μIso F G G).inv ≫
          (F.map (cosetChart G eK 1) ⊗ₘ F.map (cosetChart G eK 1)) ≫
          (Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK)).hom from by
      rw [Functor.Monoidal.μIso_hom, Functor.LaxMonoidal.μ_natural,
        ← Functor.Monoidal.μIso_hom, Iso.inv_hom_id_assoc]]
    infer_instance
  have heq' : F.map (gluedMul G eK) ≫ (eN G eK).hom =
      (Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK)).inv ≫
        ((eN G eK).hom ⊗ₘ (eN G eK).hom) ≫ μ[A.toOver] :=
    (cancel_epi (F.map (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1))).mp heq
  rw [← Functor.Monoidal.μIso_hom]
  exact (congrArg ((Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK)).hom ≫ ·) heq').trans
    (Iso.hom_inv_id_assoc _ _)

lemma invChart_glue (c₁ c₂ : ComponentQuotient G eK) :
    pullback.fst ((gluedNOpenCover G eK).f c₁) ((gluedNOpenCover G eK).f c₂) ≫
      (invChart G eK c₁).left =
    pullback.snd ((gluedNOpenCover G eK).f c₁) ((gluedNOpenCover G eK).f c₂) ≫
      (invChart G eK c₂).left :=
  glueChart_eq_of_genericFiber_eq G eK (cosetChart G eK c₁) (cosetChart G eK c₂)
    (invChart G eK c₁) (invChart G eK c₂) ((eN G eK).hom ≫ ι[A.toOver])
    (map_invChart_eN G eK c₁) (map_invChart_eN G eK c₂)

/-- Inversion morphism `gluedN G eK ⟶ gluedN G eK` over `Spec R`. -/
def gluedInv : gluedN G eK ⟶ gluedN G eK :=
  Over.homMk ((gluedNOpenCover G eK).glueMorphisms
      (fun c ↦ (invChart G eK c).left) (invChart_glue G eK))
    ((gluedNOpenCover G eK).hom_ext _ _ fun c ↦ by
      rw [Scheme.Cover.ι_glueMorphisms_assoc _ _ _ c, Over.w (invChart G eK c)]
      exact (cosetChart_left_hom G eK c).symm)

private lemma map_gluedInv_eN :
    (Over.pullback (Spec.algebraMap R K)).map (gluedInv G eK) ≫ (eN G eK).hom =
      (eN G eK).hom ≫ ι[A.toOver] := by
  let F := Over.pullback (Spec.algebraMap R K)
  have hchart : cosetChart G eK 1 ≫ gluedInv G eK = invChart G eK 1 :=
    Over.OverMorphism.ext
      (Scheme.Cover.ι_glueMorphisms (gluedNOpenCover G eK)
        (fun c ↦ (invChart G eK c).left) (invChart_glue G eK) 1)
  have heq : F.map (cosetChart G eK 1) ≫ F.map (gluedInv G eK) ≫ (eN G eK).hom =
      F.map (cosetChart G eK 1) ≫ (eN G eK).hom ≫ ι[A.toOver] := by
    rw [← Functor.map_comp_assoc, hchart, map_invChart_eN]
  exact (cancel_epi (F.map (cosetChart G eK 1))).mp heq

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma flat_tensor {X Y : Over (Spec (.of R))} [Flat X.hom] [Flat Y.hom] :
    Flat (X ⊗ Y).hom :=
  have : Flat (pullback.cone X.hom Y.hom).fst := by
    change Flat (pullback.fst X.hom Y.hom)
    exact MorphismProperty.of_isPullback (IsPullback.of_hasPullback X.hom Y.hom).flip inferInstance
  Flat.comp _ X.hom

omit [IsDomain R] [IsDiscreteValuationRing R] in
private lemma flat_unit : Flat (𝟙_ (Over (Spec (.of R)))).hom := by
  change Flat (𝟙 (Spec (.of R))); infer_instance

/-- The group object structure on `gluedN G eK` over `Spec R`. -/
@[instance_reducible]
def grpObj_gluedN : GrpObj (gluedN G eK) where
  one := gluedOne G eK; mul := gluedMul G eK; inv := gluedInv G eK
  one_mul := by
    let F := Over.pullback (Spec.algebraMap R K)
    have := flat_unit (R := R)
    have := flat_tensor (X := 𝟙_ (Over (Spec (.of R)))) (Y := gluedN G eK)
    refine overPullback_map_injective_of_flat_of_isSeparated ((cancel_mono (eN G eK).hom).mp ?_)
    rw [Functor.map_comp, Category.assoc, ← cancel_epi (Functor.LaxMonoidal.μ F _ _),
      ← Functor.LaxMonoidal.μ_natural_left_assoc, map_gluedMul_eN]
    have hl := Functor.LaxMonoidal.left_unitality F (gluedN G eK)
    rw [← Functor.Monoidal.εIso_hom] at hl
    have hl' : Functor.LaxMonoidal.μ F (𝟙_ _) (gluedN G eK) ≫ F.map (λ_ (gluedN G eK)).hom =
        Functor.OplaxMonoidal.η F ▷ F.obj (gluedN G eK) ≫ (λ_ (F.obj (gluedN G eK))).hom := by
      rw [← Functor.Monoidal.εIso_inv,
        ← cancel_epi ((Functor.Monoidal.εIso F).hom ▷ F.obj (gluedN G eK)),
        ← comp_whiskerRight_assoc, Iso.hom_inv_id, id_whiskerRight, Category.id_comp, ← hl]
    rw [reassoc_of% hl', ← leftUnitor_naturality, ← Category.assoc (Functor.OplaxMonoidal.η F ▷ _)]
    dsimp only [F]
    conv_lhs =>
      rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, map_gluedOne_eN, Category.id_comp,
        ← Category.comp_id (eN G eK).hom, ← tensorHom_comp_tensorHom_assoc,
        tensorHom_id, MonObj.one_mul A.toOver]
    conv_rhs =>
      rw [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
  mul_one := by
    let F := Over.pullback (Spec.algebraMap R K)
    have := flat_unit (R := R)
    have := flat_tensor (X := gluedN G eK) (Y := 𝟙_ (Over (Spec (.of R))))
    refine overPullback_map_injective_of_flat_of_isSeparated ((cancel_mono (eN G eK).hom).mp ?_)
    rw [Functor.map_comp, Category.assoc, ← cancel_epi (Functor.LaxMonoidal.μ F _ _),
      ← Functor.LaxMonoidal.μ_natural_right_assoc, map_gluedMul_eN]
    have hr := Functor.LaxMonoidal.right_unitality F (gluedN G eK)
    rw [← Functor.Monoidal.εIso_hom] at hr
    have hr' : Functor.LaxMonoidal.μ F (gluedN G eK) (𝟙_ _) ≫ F.map (ρ_ (gluedN G eK)).hom =
        F.obj (gluedN G eK) ◁ Functor.OplaxMonoidal.η F ≫ (ρ_ (F.obj (gluedN G eK))).hom := by
      rw [← Functor.Monoidal.εIso_inv,
        ← cancel_epi (F.obj (gluedN G eK) ◁ (Functor.Monoidal.εIso F).hom),
        ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, ← hr]
    rw [reassoc_of% hr', ← rightUnitor_naturality, ← Category.assoc (_ ◁ Functor.OplaxMonoidal.η F)]
    dsimp only [F]
    conv_lhs =>
      rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, map_gluedOne_eN, Category.id_comp,
        ← Category.comp_id (eN G eK).hom, ← tensorHom_comp_tensorHom_assoc,
        id_tensorHom, MonObj.mul_one A.toOver]
    conv_rhs =>
      rw [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id,
        Category.id_comp]
  mul_assoc := by
    let F := Over.pullback (Spec.algebraMap R K)
    have := flat_tensor (X := gluedN G eK) (Y := gluedN G eK)
    have := flat_tensor (X := gluedN G eK ⊗ gluedN G eK) (Y := gluedN G eK)
    refine overPullback_map_injective_of_flat_of_isSeparated ((cancel_mono (eN G eK).hom).mp ?_)
    rw [Functor.map_comp, Category.assoc, Functor.map_comp, Category.assoc,
      ← cancel_epi (Functor.LaxMonoidal.μ F (gluedN G eK) (gluedN G eK) ▷ F.obj (gluedN G eK) ≫
        Functor.LaxMonoidal.μ F (gluedN G eK ⊗ gluedN G eK) (gluedN G eK)),
      Category.assoc, Category.assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      map_gluedMul_eN]
    have hass := Functor.LaxMonoidal.associativity F (gluedN G eK) (gluedN G eK) (gluedN G eK)
    rw [reassoc_of% hass, Functor.map_comp]
    dsimp only [F]
    simp only [Category.assoc]
    rw [← Functor.LaxMonoidal.μ_natural_right_assoc, map_gluedMul_eN]
    have hm := MonObj.mul_assoc A.toOver
    simp only [← tensorHom_id, ← id_tensorHom] at hm ⊢
    conv_lhs =>
      rw [tensorHom_comp_tensorHom_assoc, Category.comp_id,
        ← Category.assoc _ ((eN G eK).hom ⊗ₘ (eN G eK).hom), tensorHom_comp_tensorHom,
        Category.assoc, Category.id_comp, map_gluedMul_eN,
        ← Category.comp_id (eN G eK).hom, ← tensorHom_comp_tensorHom_assoc,
        Category.comp_id, hm]
    conv_rhs =>
      rw [← Category.assoc (𝟙 _ ⊗ₘ (Over.pullback (Spec.algebraMap R K)).map (gluedMul G eK)),
        tensorHom_comp_tensorHom, Category.id_comp,
        ← Category.assoc (𝟙 _ ⊗ₘ Functor.LaxMonoidal.μ _ _ _),
        tensorHom_comp_tensorHom, Category.id_comp, map_gluedMul_eN,
        ← Category.comp_id (eN G eK).hom, ← tensorHom_comp_tensorHom_assoc,
        Category.comp_id, ← Category.assoc, ← associator_naturality, Category.assoc]
  left_inv := by
    let F := Over.pullback (Spec.algebraMap R K)
    refine overPullback_map_injective_of_flat_of_isSeparated ((cancel_mono (eN G eK).hom).mp ?_)
    rw [Functor.map_comp, Category.assoc,
      ← Iso.inv_hom_id_assoc (Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK))
        (F.map (gluedMul G eK) ≫ (eN G eK).hom),
      Functor.Monoidal.μIso_hom, map_gluedMul_eN, ← Category.assoc (F.map (lift _ _)),
      ← map_lift_eq (gluedInv G eK) (𝟙 _), ← Functor.Monoidal.μIso_hom]
    dsimp only [F]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, lift_map_assoc, map_gluedInv_eN,
      Category.id_comp,
      show lift ((eN G eK).hom ≫ ι[A.toOver]) (eN G eK).hom =
          (eN G eK).hom ≫ lift ι[A.toOver] (𝟙 A.toOver) by apply hom_ext <;> simp,
      Category.assoc, GrpObj.left_inv, Functor.map_comp, Category.assoc, map_gluedOne_eN,
      ← Category.assoc (eN G eK).hom,
      ← Category.assoc ((Over.pullback (Spec.algebraMap R K)).map (toUnit (gluedN G eK)))]
    exact congrArg (· ≫ η[A.toOver]) (toUnit_unique _ _)
  right_inv := by
    let F := Over.pullback (Spec.algebraMap R K)
    refine overPullback_map_injective_of_flat_of_isSeparated ((cancel_mono (eN G eK).hom).mp ?_)
    rw [Functor.map_comp, Category.assoc,
      ← Iso.inv_hom_id_assoc (Functor.Monoidal.μIso F (gluedN G eK) (gluedN G eK))
        (F.map (gluedMul G eK) ≫ (eN G eK).hom),
      Functor.Monoidal.μIso_hom, map_gluedMul_eN, ← Category.assoc (F.map (lift _ _)),
      ← map_lift_eq (𝟙 _) (gluedInv G eK), ← Functor.Monoidal.μIso_hom]
    dsimp only [F]
    simp only [Category.assoc]
    rw [Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_id, lift_map_assoc, map_gluedInv_eN,
      Category.id_comp,
      show lift (eN G eK).hom ((eN G eK).hom ≫ ι[A.toOver]) =
          (eN G eK).hom ≫ lift (𝟙 A.toOver) ι[A.toOver] by apply hom_ext <;> simp,
      Category.assoc, GrpObj.right_inv, Functor.map_comp, Category.assoc, map_gluedOne_eN,
      ← Category.assoc (eN G eK).hom,
      ← Category.assoc ((Over.pullback (Spec.algebraMap R K)).map (toUnit (gluedN G eK)))]
    exact congrArg (· ≫ η[A.toOver]) (toUnit_unique _ _)

lemma isMonHom_eN : let := grpObj_gluedN G eK; IsMonHom (eN G eK).hom := by
  let := grpObj_gluedN G eK; refine ⟨?_, map_gluedMul_eN G eK⟩
  change Functor.LaxMonoidal.ε _ ≫ (Over.pullback (Spec.algebraMap R K)).map (gluedOne G eK) ≫
    (eN G eK).hom = _
  rw [map_gluedOne_eN, ← Functor.Monoidal.εIso_hom, ← Functor.Monoidal.εIso_inv,
    Iso.hom_inv_id_assoc]

private lemma cosetChart_one_mul :
    μ[G] ≫ cosetChart G eK 1 = (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) ≫ gluedMul G eK := by
  have hchart : (cosetChart G eK 1 ⊗ₘ cosetChart G eK 1) ≫ gluedMul G eK = mulChart G eK 1 1 :=
    Over.OverMorphism.ext
      (Scheme.Cover.ι_glueMorphisms (gluedNProdOpenCover G eK) (mulChartIdx G eK)
        (mulChart_glue G eK) (1, 1))
  have hs : sectionOf G eK (zMul_mem G eK 1 1) = 1 :=
    (eq_sectionOf G eK (zMul_mem G eK 1 1) (by
      rw [_root_.mul_one, cosetRep_one, _root_.inv_one, _root_.mul_one, _root_.mul_one]
      simp [Functor.map_one])).symm
  rw [hchart]; dsimp only [mulChart]
  rw [hs, MonObj.comp_one, _root_.one_mul, _root_.mul_one]

lemma isMonHom_cosetChart_one : let := grpObj_gluedN G eK; IsMonHom (cosetChart G eK 1) :=
  let := grpObj_gluedN G eK; ⟨rfl, cosetChart_one_mul G eK⟩

/-- Bundled data for the full Néron group scheme glued from the identity component `G`. -/
structure GluedNeronGroupData {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
    (G : Over (Spec (.of R))) [GrpObj G] [Smooth G.hom] [IsSeparated G.hom] [QuasiCompact G.hom]
    (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver) [IsMonHom eK.hom]
    [Finite (ComponentQuotient G eK)] where
  N : Over (Spec (.of R))
  grpObj : GrpObj N
  smooth : Smooth N.hom
  isSeparated : IsSeparated N.hom
  quasiCompact : QuasiCompact N.hom
  eN : (Over.pullback (Spec.algebraMap R K)).obj N ≅ A.toOver
  isMonHom_eN : IsMonHom eN.hom
  cosetChart : ComponentQuotient G eK → (G ⟶ N)
  isOpenImmersion_cosetChart : ∀ c, IsOpenImmersion (cosetChart c).left
  cosetChart_jointly_surjective : ∀ x : N.left, ∃ c y, (cosetChart c).left y = x
  isMonHom_cosetChart_one : IsMonHom (cosetChart 1)
  map_cosetChart_eN : ∀ c, (Over.pullback (Spec.algebraMap R K)).map (cosetChart c) ≫ eN.hom =
    eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c)).hom

/-- Construction of `GluedNeronGroupData` from `G` and `eK`. -/
def gluedNeronGroupData [QuasiCompact G.hom] [Finite (ComponentQuotient G eK)] :
    GluedNeronGroupData G eK where
  N := gluedN G eK
  grpObj := grpObj_gluedN G eK
  smooth := inferInstance
  isSeparated := inferInstance
  quasiCompact := inferInstance
  eN := eN G eK
  isMonHom_eN := isMonHom_eN G eK
  cosetChart := cosetChart G eK
  isOpenImmersion_cosetChart := fun _ ↦ inferInstance
  cosetChart_jointly_surjective := fun x ↦ (shGlueData G eK).ι_jointly_surjective x
  isMonHom_cosetChart_one := isMonHom_cosetChart_one G eK
  map_cosetChart_eN := map_cosetChart_eN G eK

/-- Existence of the glued Néron group scheme from the identity component `G`. -/
theorem exists_gluedNeronGroupData [QuasiCompact G.hom] [Finite (ComponentQuotient G eK)] :
    Nonempty (GluedNeronGroupData G eK) := ⟨gluedNeronGroupData G eK⟩

end GroupStructure
end Lib.AlgebraicGeometry.Neron.Existence
