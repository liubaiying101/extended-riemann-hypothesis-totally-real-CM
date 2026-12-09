module

public import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueScheme
import Lib.AlgebraicGeometry.Neron.Existence.NeronShGlueSep
import Lib.AlgebraicGeometry.Neron.Existence.SpreadOutHelpers
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma

/-!
# Chart Operations on the Glued Néron Model (BLR §7.1)

Defines the unit section `gluedOne`, chart-level multiplication `mulChart`, and chart-level
inversion `invChart` on `gluedN G eK`, together with their generic-fibre compatibility lemmas
`map_gluedOne_eN`, `map_mulChart_eN`, `map_invChart_eN`, and `glueChart_eq_of_genericFiber_eq`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  IsLocalRing MonObj
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace Lib.AlgebraicGeometry.Neron.Existence

section GlueOps

variable {R K : Type u} [CommRing R] [Field K] [Algebra R K]
  {A : TauCeti.AlgebraicGeometry.AbelianVariety K}
  (G : Over (Spec (.of R))) [GrpObj G]
  (eK : (Over.pullback (Spec.algebraMap R K)).obj G ≅ A.toOver)
  [IsMonHom eK.hom]

lemma mul_leftTranslation_hom {X : Over (Spec (.of K))} (f : X ⟶ A.toOver)
    (a : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) :
    f ≫ (TauCeti.leftTranslation a).hom = (toUnit X ≫ a) * f := by
  rw [TauCeti.leftTranslation_hom, MonObj.comp_mul, Category.comp_id, ← Category.assoc,
    toUnit_unique (f ≫ toUnit A.toOver) (toUnit X)]

lemma zMul_mem (c c' : ComponentQuotient G eK) :
    (cosetRep G eK (c * c'))⁻¹ * (cosetRep G eK c * cosetRep G eK c') ∈ sectionSubgroup G eK := by
  rw [← QuotientGroup.eq, QuotientGroup.mk_mul, mk_cosetRep, mk_cosetRep, mk_cosetRep]

lemma zInv_mem (c : ComponentQuotient G eK) :
    (cosetRep G eK c⁻¹)⁻¹ * (cosetRep G eK c)⁻¹ ∈ sectionSubgroup G eK := by
  rw [← QuotientGroup.eq, QuotientGroup.mk_inv, mk_cosetRep, mk_cosetRep]

variable [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma map_lift_eq {X Y Z : Over (Spec (.of R))} (f : Z ⟶ X) (g : Z ⟶ Y) :
    lift ((Over.pullback (Spec.algebraMap R K)).map f)
        ((Over.pullback (Spec.algebraMap R K)).map g) ≫
      Functor.LaxMonoidal.μ (Over.pullback (Spec.algebraMap R K)) X Y =
      (Over.pullback (Spec.algebraMap R K)).map (lift f g) := by
  let F := Over.pullback (Spec.algebraMap R K)
  rw [← Functor.Monoidal.μIso_hom, ← Iso.eq_comp_inv]
  apply hom_ext
  · rw [Category.assoc, show (Functor.Monoidal.μIso F X Y).inv ≫ fst (F.obj X) (F.obj Y) =
        F.map (fst X Y) from by rw [Iso.inv_comp_eq, Functor.Monoidal.μIso_hom, Functor.Monoidal.μ_fst],
      ← Functor.map_comp, lift_fst, lift_fst]
  · rw [Category.assoc, show (Functor.Monoidal.μIso F X Y).inv ≫ snd (F.obj X) (F.obj Y) =
        F.map (snd X Y) from by rw [Iso.inv_comp_eq, Functor.Monoidal.μIso_hom, Functor.Monoidal.μ_snd],
      ← Functor.map_comp, lift_snd, lift_snd]

lemma tensor_mul_eq {X : Over (Spec (.of K))} (f g : X ⟶ A.toOver) :
    (f ⊗ₘ g) ≫ μ[A.toOver] = (fst X X ≫ f) * (snd X X ≫ g) := by
  have h : f ⊗ₘ g = lift (fst X X ≫ f) (snd X X ≫ g) := by
    apply hom_ext <;> simp only [tensorHom_fst, tensorHom_snd, lift_fst, lift_snd]
  rw [h, ← Hom.mul_def]

lemma map_cosetChart_eN_mul {c c' : ComponentQuotient G eK} :
    (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c ⊗ₘ cosetChart G eK c') ≫
      (Functor.Monoidal.μIso (Over.pullback (Spec.algebraMap R K))
        (gluedN G eK) (gluedN G eK)).inv ≫
      ((eN G eK).hom ⊗ₘ (eN G eK).hom) ≫ μ[A.toOver] =
      (Functor.Monoidal.μIso (Over.pullback (Spec.algebraMap R K)) G G).inv ≫
        ((fst ((Over.pullback (Spec.algebraMap R K)).obj G) _ ≫
          eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c)).hom) *
        (snd ((Over.pullback (Spec.algebraMap R K)).obj G) _ ≫
          eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c')).hom)) := by
  let F := Over.pullback (Spec.algebraMap R K)
  rw [← cancel_epi (Functor.Monoidal.μIso F G G).hom, Iso.hom_inv_id_assoc,
    Functor.Monoidal.μIso_hom, ← Functor.LaxMonoidal.μ_natural_assoc,
    ← Functor.Monoidal.μIso_hom, Iso.hom_inv_id_assoc,
    tensorHom_comp_tensorHom_assoc, map_cosetChart_eN, map_cosetChart_eN, tensor_mul_eq]

/-- The unit section `𝟙_ (Over (Spec R)) ⟶ gluedN G eK` through the identity chart `1`. -/
def gluedOne : 𝟙_ (Over (Spec (.of R))) ⟶ gluedN G eK := η[G] ≫ cosetChart G eK 1

lemma map_gluedOne_eN :
    (Over.pullback (Spec.algebraMap R K)).map (gluedOne G eK) ≫ (eN G eK).hom =
      Functor.OplaxMonoidal.η (Over.pullback (Spec.algebraMap R K)) ≫ η[A.toOver] := by
  rw [gluedOne, Functor.map_comp, Category.assoc, map_cosetChart_eN, cosetRep_one,
    leftTranslation_one_hom, Category.comp_id]
  have h1 : (1 : 𝟙_ (Over (Spec (.of R))) ⟶ G) = η[G] :=
    (Category.id_comp η[G]).symm.trans (congrArg (· ≫ η[G]) (toUnit_unique (𝟙 _) (toUnit _)))
  have h2 : (1 : 𝟙_ (Over (Spec (.of K))) ⟶ A.toOver) = η[A.toOver] :=
    (Category.id_comp η[A.toOver]).symm.trans
      (congrArg (· ≫ η[A.toOver]) (toUnit_unique (𝟙 _) (toUnit _)))
  rw [← h1, ← h2]; simp [Functor.map_one]

/-- Chart-level multiplication `(G ⊗ G) ⟶ gluedN G eK` on product chart `(c, c')`. -/
def mulChart (c c' : ComponentQuotient G eK) : G ⊗ G ⟶ gluedN G eK :=
  ((toUnit (G ⊗ G) ≫ sectionOf G eK (zMul_mem G eK c c')) * μ[G]) ≫
    cosetChart G eK (c * c')

lemma map_mulChart_eN (c c' : ComponentQuotient G eK) :
    (Over.pullback (Spec.algebraMap R K)).map (mulChart G eK c c') ≫ (eN G eK).hom =
      (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c ⊗ₘ cosetChart G eK c') ≫
        (Functor.Monoidal.μIso (Over.pullback (Spec.algebraMap R K))
          (gluedN G eK) (gluedN G eK)).inv ≫
        ((eN G eK).hom ⊗ₘ (eN G eK).hom) ≫ μ[A.toOver] := by
  let F := Over.pullback (Spec.algebraMap R K)
  rw [map_cosetChart_eN_mul, ← cancel_epi (Functor.Monoidal.μIso F G G).hom, Iso.hom_inv_id_assoc]
  dsimp only [mulChart]
  rw [Functor.map_comp, Category.assoc, map_cosetChart_eN, ← Category.assoc, Functor.map_mul,
    Functor.Monoidal.μIso_hom, Category.assoc (Functor.LaxMonoidal.μ F G G),
    ← Category.assoc (_ * _) eK.hom, MonObj.mul_comp]
  have hL : ((F.map (toUnit (G ⊗ G) ≫ sectionOf G eK (zMul_mem G eK c c')) ≫ eK.hom) *
        (F.map μ[G] ≫ eK.hom)) ≫ (TauCeti.leftTranslation (cosetRep G eK (c * c'))).hom =
      (toUnit (F.obj (G ⊗ G)) ≫ (cosetRep G eK c * cosetRep G eK c')) * (F.map μ[G] ≫ eK.hom) := by
    rw [mul_leftTranslation_hom, ← _root_.mul_assoc, Functor.map_comp, Category.assoc,
      sectionOf_spec, ← Category.assoc (F.map (toUnit _)),
      toUnit_unique (F.map (toUnit _) ≫ _) (toUnit _), ← MonObj.comp_mul, mul_inv_cancel_left]
  rw [hL, MonObj.comp_mul, ← Category.assoc (Functor.LaxMonoidal.μ F G G),
    ← Category.assoc (Functor.LaxMonoidal.μ F G G) (F.map μ[G]) eK.hom,
    show (Functor.LaxMonoidal.μ F G G ≫ F.map μ[G]) ≫ eK.hom = (eK.hom ⊗ₘ eK.hom) ≫ μ[A.toOver]
      from IsMonHom.mul_hom eK.hom,
    toUnit_unique (Functor.LaxMonoidal.μ F G G ≫ toUnit _) (toUnit _)]
  have h1 : (fst (F.obj G) (F.obj G) ≫ eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c)).hom) *
      (snd (F.obj G) (F.obj G) ≫ eK.hom ≫ (TauCeti.leftTranslation (cosetRep G eK c')).hom) =
      ((toUnit (F.obj G ⊗ F.obj G) ≫ cosetRep G eK c) * (fst (F.obj G) (F.obj G) ≫ eK.hom)) *
      ((toUnit (F.obj G ⊗ F.obj G) ≫ cosetRep G eK c') * (snd (F.obj G) (F.obj G) ≫ eK.hom)) := by
    simp only [mul_leftTranslation_hom, MonObj.comp_mul, ← Category.assoc]
    rw [toUnit_unique (fst _ _ ≫ _) (toUnit _), toUnit_unique (snd _ _ ≫ _) (toUnit _)]
  rw [h1, tensor_mul_eq, MonObj.comp_mul]; ac_rfl

/-- Chart-level inversion `G ⟶ gluedN G eK` on chart `c`. -/
def invChart (c : ComponentQuotient G eK) : G ⟶ gluedN G eK :=
  ((toUnit G ≫ sectionOf G eK (zInv_mem G eK c)) * (𝟙 G)⁻¹) ≫ cosetChart G eK c⁻¹

lemma map_invChart_eN (c : ComponentQuotient G eK) :
    (Over.pullback (Spec.algebraMap R K)).map (invChart G eK c) ≫ (eN G eK).hom =
      (Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c) ≫ (eN G eK).hom ≫ ι[A.toOver] := by
  let F := Over.pullback (Spec.algebraMap R K)
  dsimp only [invChart]
  rw [Functor.map_comp, Category.assoc, map_cosetChart_eN, ← Category.assoc,
    Functor.map_mul, Functor.map_inv', CategoryTheory.Functor.map_id, MonObj.mul_comp,
    GrpObj.inv_comp, ← Category.assoc, Functor.map_comp, Category.assoc, sectionOf_spec,
    ← Category.assoc (F.map (toUnit G)), toUnit_unique (F.map (toUnit G) ≫ _) (toUnit _),
    mul_leftTranslation_hom]
  have hrep : (toUnit (F.obj G) ≫ cosetRep G eK c⁻¹) *
      (toUnit (F.obj G) ≫ ((cosetRep G eK c⁻¹)⁻¹ * (cosetRep G eK c)⁻¹)) =
      toUnit (F.obj G) ≫ (cosetRep G eK c)⁻¹ := by
    simp only [← MonObj.comp_mul, mul_inv_cancel_left]
  rw [← _root_.mul_assoc, hrep, Category.id_comp]
  have hL : toUnit (F.obj G) ≫ (cosetRep G eK c)⁻¹ = (toUnit (F.obj G) ≫ cosetRep G eK c)⁻¹ := by
    rw [GrpObj.comp_inv]
  change _ = (((Over.pullback (Spec.algebraMap R K)).map (cosetChart G eK c) ≫ (eN G eK).hom)⁻¹)
  rw [hL, map_cosetChart_eN, mul_leftTranslation_hom, mul_inv]

variable [IsSeparated G.hom]

lemma glueChart_eq_of_genericFiber_eq {X Z : Over (Spec (.of R))} [Flat X.hom]
    (j₁ j₂ : X ⟶ Z) [Flat j₁.left] [Flat j₂.left] (g₁ g₂ : X ⟶ gluedN G eK)
    (target : (Over.pullback (Spec.algebraMap R K)).obj Z ⟶ A.toOver)
    (hg₁ : (Over.pullback (Spec.algebraMap R K)).map g₁ ≫ (eN G eK).hom =
      (Over.pullback (Spec.algebraMap R K)).map j₁ ≫ target)
    (hg₂ : (Over.pullback (Spec.algebraMap R K)).map g₂ ≫ (eN G eK).hom =
      (Over.pullback (Spec.algebraMap R K)).map j₂ ≫ target) :
    pullback.fst j₁.left j₂.left ≫ g₁.left = pullback.snd j₁.left j₂.left ≫ g₂.left := by
  let P : Over (Spec (.of R)) := Over.mk (pullback.fst j₁.left j₂.left ≫ X.hom)
  have : Flat (pullback.fst j₁.left j₂.left) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback j₁.left j₂.left).flip inferInstance
  have : Flat P.hom := Flat.comp _ _
  let p₁ : P ⟶ X := Over.homMk (pullback.fst _ _) rfl
  let p₂ : P ⟶ X := Over.homMk (pullback.snd _ _) (by
    change pullback.snd j₁.left j₂.left ≫ X.hom = pullback.fst j₁.left j₂.left ≫ X.hom
    conv_lhs => rw [← Over.w j₂]
    conv_rhs => rw [← Over.w j₁]
    rw [← Category.assoc, ← Category.assoc, pullback.condition])
  have hp : p₁ ≫ j₁ = p₂ ≫ j₂ := Over.OverMorphism.ext pullback.condition
  have hgen : (Over.pullback (Spec.algebraMap R K)).map (p₁ ≫ g₁) =
      (Over.pullback (Spec.algebraMap R K)).map (p₂ ≫ g₂) := by
    rw [← cancel_mono (eN G eK).hom, Functor.map_comp, Category.assoc, hg₁,
      Functor.map_comp, Category.assoc, hg₂, ← Category.assoc _ ((Over.pullback _).map j₁),
      ← Functor.map_comp, hp, Functor.map_comp, Category.assoc]
  exact congrArg Over.Hom.left (overPullback_map_injective_of_flat_of_isSeparated hgen)

end GlueOps

end Lib.AlgebraicGeometry.Neron.Existence
