module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitFunctionFieldFinite
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitTorsionClosure
public import TauCeti.AlgebraicGeometry.Normalization.Basic
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Normalization.Normal
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Per-Orbit Normal Level Cover `Y'_{c₀, glob}` Over `O_glob`

For `M : S7CommonGlobalModels P p m_aux hpm`, any nonzero ideal `𝔫 : (Ideal (𝓞 F))⁰` (even or
odd), and any narrow class `c₀ : NarrowClassGroup F`, constructs the normal integral projective
per-orbit cover `orbitNormalScheme M 𝔫 c₀` over `Spec M.OGlob` as the relative normalization of
`Z_{c₀} := orbitBaseScheme M 𝔫 c₀` in `K(U'_{c₀})`:
- `isNormalScheme_orbitNormalScheme`, `isReduced_orbitNormalScheme`, `isIntegral_orbitNormalScheme`;
- `orbitNormalToBase : Y'_{c₀} ⟶ Z_{c₀}` is finite (`IsFinite`);
- `orbitNormalBase : Y'_{c₀} ⟶ Spec M.OGlob` is proper (`IsProper`) and locally of finite type;
- `orbitNormalToProj : Y'_{c₀} ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]` is finite over `Spec M.OGlob`;
- `orbitNormalAct : OrbitG0 M 𝔫 c₀ →* Aut Y'_{c₀}` commutes with `orbitNormalToBase` and
  `orbitBaseAct`, hence lies over `Spec M.OGlob`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

section NormalizationHelpers

universe u

/-- For an integral scheme `Y`, the generic-point morphism `Spec k(Y) ⟶ Y` is affine. -/
theorem isAffineHom_fromSpecStalk_genericPoint (Y : Scheme.{u})
    [AlgebraicGeometry.IsIntegral Y] :
    IsAffineHom (Y.fromSpecStalk (genericPoint Y)) := by
  refine ⟨fun U _ ↦ ?_⟩
  by_cases hη : genericPoint Y ∈ U
  · rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecStalk_preimage_eq_top hη]
    exact isAffineOpen_top _
  · rw [TauCeti.AlgebraicGeometry.Scheme.eq_bot_of_genericPoint_notMem hη,
      Scheme.Hom.preimage_bot]
    exact isAffineOpen_bot _

/-- The spectrum of any field is a normal scheme. -/
theorem isNormalScheme_Spec_of_field (L : Type u) [Field L] :
    IsNormalScheme (Spec (.of L)) :=
  (isNormalScheme_Spec_iff (.of L)).mpr inferInstance

/-- Congruence for `dominantFunctionFieldMap` along morphism equality. -/
private lemma dominantFunctionFieldMap_congr {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

end NormalizationHelpers

section OrbitNormalCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Generic-point morphism `Spec K(U'_{c₀}) ⟶ Z_{c₀}` used to normalize `Z_{c₀}` in `K(U'_{c₀})`. -/
def orbitNormSrc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
      isIntegral_orbitTorsionScheme M 𝔫 c₀
    Spec (orbitTorsionScheme M 𝔫 c₀).functionField ⟶ orbitBaseScheme M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  Spec.map (dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left) ≫
    (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀))

theorem isAffineHom_orbitNormSrc (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
      isIntegral_orbitTorsionScheme M 𝔫 c₀
    IsAffineHom (orbitNormSrc M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : IsAffineHom ((orbitBaseScheme M 𝔫 c₀).fromSpecStalk
      (genericPoint (orbitBaseScheme M 𝔫 c₀))) :=
    isAffineHom_fromSpecStalk_genericPoint (orbitBaseScheme M 𝔫 c₀)
  change IsAffineHom (Spec.map _ ≫ _)
  infer_instance

/-- Per-orbit normal integral projective cover `Y'_{c₀, glob} := Norm_{Z_{c₀}}(K(U'_{c₀}))`. -/
abbrev orbitNormalScheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Scheme.{0} :=
  letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  (orbitNormSrc M 𝔫 c₀).normalization

/-- Canonical finite morphism `Y'_{c₀, glob} ⟶ Z_{c₀}`. -/
abbrev orbitNormalToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitNormalScheme M 𝔫 c₀ ⟶ orbitBaseScheme M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  (orbitNormSrc M 𝔫 c₀).fromNormalization

/-- Structure morphism `Y'_{c₀, glob} ⟶ Spec M.OGlob`. -/
def orbitNormalBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitNormalScheme M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  orbitNormalToBase M 𝔫 c₀ ≫ orbitBaseBase M 𝔫 c₀

theorem isNormalScheme_orbitNormalScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsNormalScheme (orbitNormalScheme M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  have : IsNormalScheme (Spec (orbitTorsionScheme M 𝔫 c₀).functionField) :=
    isNormalScheme_Spec_of_field (orbitTorsionScheme M 𝔫 c₀).functionField
  exact Scheme.Hom.isNormalScheme_normalization (orbitNormSrc M 𝔫 c₀)

theorem isReduced_orbitNormalScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsReduced (orbitNormalScheme M 𝔫 c₀) :=
  letI := isNormalScheme_orbitNormalScheme M 𝔫 c₀
  inferInstance

theorem isIntegral_orbitNormalScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (orbitNormalScheme M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  change AlgebraicGeometry.IsIntegral (orbitNormSrc M 𝔫 c₀).normalization
  infer_instance

theorem isFinite_orbitNormalToBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsFinite (orbitNormalToBase M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have : LocallyOfFiniteType (orbitBaseBase M 𝔫 c₀) := inferInstance
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (orbitTorsionScheme M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left).hom.toAlgebra
  have : FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField
      (orbitTorsionScheme M 𝔫 c₀).functionField :=
    finiteDimensional_orbitTorsion_functionField M 𝔫 c₀
  exact isFinite_fromNormalization_of_locallyOfFiniteType
    (orbitBaseBase M 𝔫 c₀) (orbitTorsionScheme M 𝔫 c₀).functionField

theorem isProper_orbitNormalBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsProper (orbitNormalBase M 𝔫 c₀) := by
  have : IsFinite (orbitNormalToBase M 𝔫 c₀) := isFinite_orbitNormalToBase M 𝔫 c₀
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

theorem locallyOfFiniteType_orbitNormalBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    LocallyOfFiniteType (orbitNormalBase M 𝔫 c₀) := by
  have : IsProper (orbitNormalBase M 𝔫 c₀) := isProper_orbitNormalBase M 𝔫 c₀
  infer_instance

/-- Finite projective morphism `Y'_{c₀, glob} ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]`. -/
def orbitNormalToProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitNormalScheme M 𝔫 c₀ ⟶
      Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  orbitNormalToBase M 𝔫 c₀ ≫ orbitBaseProjMap M 𝔫 c₀

theorem isFinite_orbitNormalToProj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsFinite (orbitNormalToProj M 𝔫 c₀) := by
  have : IsFinite (orbitNormalToBase M 𝔫 c₀) := isFinite_orbitNormalToBase M 𝔫 c₀
  have : IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := isClosedImmersion_orbitBaseProjMap M 𝔫 c₀
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

theorem orbitNormalToProj_toSpecCoeff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    orbitNormalToProj M 𝔫 c₀ ≫
        Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) =
      orbitNormalBase M 𝔫 c₀ := by
  rw [orbitNormalToProj, Category.assoc, orbitBaseProjMap_toSpecCoeff]; rfl

theorem orbitNormSrc_act_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
      isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
    orbitNormSrc M 𝔫 c₀ =
      (Spec.map (dominantFunctionFieldMap (orbitTorsionAct M 𝔫 c₀ h).asIso.hom) ≫
        (orbitNormSrc M 𝔫 c₀).toNormalization) ≫
      ((orbitNormSrc M 𝔫 c₀).fromNormalization ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  let σU := (orbitTorsionAct M 𝔫 c₀ h).asIso.hom
  let σZ := (orbitBaseAct M 𝔫 c₀ h).asIso.hom
  rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc]
  have hcomm : σU ≫ (orbitTorsionToBase M 𝔫 c₀).left = (orbitTorsionToBase M 𝔫 c₀).left ≫ σZ :=
    congrArg Over.Hom.left (orbitTorsionActOver_toBase M 𝔫 c₀ h)
  have hsrc : Spec.map (dominantFunctionFieldMap σU) ≫ orbitNormSrc M 𝔫 c₀ =
      orbitNormSrc M 𝔫 c₀ ≫ σZ := by
    dsimp only [orbitNormSrc]
    rw [← Category.assoc, ← Spec.map_comp, ← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr hcomm,
      dominantFunctionFieldMap_comp, Spec.map_comp, Category.assoc,
      specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc]
  rw [← Category.assoc, hsrc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem isIntegralHom_orbitNormalToBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsIntegralHom (orbitNormalToBase M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  change IsIntegralHom (orbitNormSrc M 𝔫 c₀).fromNormalization
  infer_instance

/-- Induced endomorphism of `Y'_{c₀, glob}` from `h : OrbitG0 M 𝔫 c₀`. -/
def orbitNormalActHom (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    orbitNormalScheme M 𝔫 c₀ ⟶ orbitNormalScheme M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  haveI : IsIntegralHom (orbitNormalToBase M 𝔫 c₀) := isIntegralHom_orbitNormalToBase M 𝔫 c₀
  haveI : IsIntegralHom (orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  (orbitNormSrc M 𝔫 c₀).normalizationDesc
    (Spec.map (dominantFunctionFieldMap (orbitTorsionAct M 𝔫 c₀ h).asIso.hom) ≫
      (orbitNormSrc M 𝔫 c₀).toNormalization)
    (orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv)
    (orbitNormSrc_act_eq M 𝔫 c₀ h)

theorem orbitNormalActHom_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    orbitNormalActHom M 𝔫 c₀ h ≫ orbitNormalToBase M 𝔫 c₀ =
      orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  have : IsIntegralHom (orbitNormalToBase M 𝔫 c₀) := isIntegralHom_orbitNormalToBase M 𝔫 c₀
  have : IsIntegralHom (orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have hdesc := Scheme.Hom.normalizationDesc_comp (orbitNormSrc M 𝔫 c₀)
    (Spec.map (dominantFunctionFieldMap (orbitTorsionAct M 𝔫 c₀ h).asIso.hom) ≫
      (orbitNormSrc M 𝔫 c₀).toNormalization)
    (orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv)
    (orbitNormSrc_act_eq M 𝔫 c₀ h)
  have h1 := congrArg (· ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom) hdesc
  simpa only [orbitNormalActHom, orbitNormalToBase, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] using h1

theorem orbitNormalActHom_one (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitNormalActHom M 𝔫 c₀ 1 = 𝟙 (orbitNormalScheme M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  have : IsIntegralHom (orbitNormalToBase M 𝔫 c₀) := isIntegralHom_orbitNormalToBase M 𝔫 c₀
  have : IsAffineHom (orbitNormalToBase M 𝔫 c₀) := inferInstance
  refine Scheme.Hom.normalization.hom_ext (orbitNormSrc M 𝔫 c₀)
    (orbitNormalActHom M 𝔫 c₀ 1) (𝟙 _) (orbitNormalToBase M 𝔫 c₀) ?_ ?_ (Category.id_comp _)
  · rw [orbitNormalActHom, Scheme.Hom.toNormalization_normalizationDesc, Category.comp_id]
    have h1 : (orbitTorsionAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
    rw [dominantFunctionFieldMap_congr h1, dominantFunctionFieldMap_id, Spec.map_id, Category.id_comp]
  · change orbitNormalActHom M 𝔫 c₀ 1 ≫ orbitNormalToBase M 𝔫 c₀ = _
    rw [orbitNormalActHom_toBase, map_one]; exact Category.comp_id _

theorem orbitNormalActHom_mul (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    orbitNormalActHom M 𝔫 c₀ (h₁ * h₂) =
      orbitNormalActHom M 𝔫 c₀ h₂ ≫ orbitNormalActHom M 𝔫 c₀ h₁ := by
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  have : IsAffineHom (orbitNormSrc M 𝔫 c₀) := isAffineHom_orbitNormSrc M 𝔫 c₀
  have : IsIntegralHom (orbitNormalToBase M 𝔫 c₀) := isIntegralHom_orbitNormalToBase M 𝔫 c₀
  let g : orbitNormalScheme M 𝔫 c₀ ⟶ orbitBaseScheme M 𝔫 c₀ :=
    orbitNormalToBase M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ (h₁ * h₂)).asIso.inv
  have : IsIntegralHom g :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have : IsAffineHom g := inferInstance
  refine Scheme.Hom.normalization.hom_ext (orbitNormSrc M 𝔫 c₀)
    (orbitNormalActHom M 𝔫 c₀ (h₁ * h₂))
    (orbitNormalActHom M 𝔫 c₀ h₂ ≫ orbitNormalActHom M 𝔫 c₀ h₁) g ?_ ?_ ?_
  · rw [orbitNormalActHom, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
      orbitNormalActHom, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
      orbitNormalActHom, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
      ← Spec.map_comp, ← dominantFunctionFieldMap_comp]
    have hmul : (orbitTorsionAct M 𝔫 c₀ h₂).asIso.hom ≫ (orbitTorsionAct M 𝔫 c₀ h₁).asIso.hom =
        (orbitTorsionAct M 𝔫 c₀ (h₁ * h₂)).asIso.hom := by rw [map_mul]; rfl
    rw [dominantFunctionFieldMap_congr hmul]
  · exact Scheme.Hom.normalizationDesc_comp _ _ _ _
  · dsimp only [g]
    rw [Category.assoc, ← Category.assoc (orbitNormalActHom M 𝔫 c₀ h₁),
      orbitNormalActHom_toBase M 𝔫 c₀ h₁, ← Category.assoc, ← Category.assoc,
      orbitNormalActHom_toBase M 𝔫 c₀ h₂, Category.assoc, Category.assoc,
      ← Category.assoc (orbitBaseAct M 𝔫 c₀ h₂).asIso.hom,
      show (orbitBaseAct M 𝔫 c₀ h₂).asIso.hom ≫ (orbitBaseAct M 𝔫 c₀ h₁).asIso.hom =
        (orbitBaseAct M 𝔫 c₀ (h₁ * h₂)).asIso.hom from by rw [map_mul]; rfl,
      Iso.hom_inv_id, Category.comp_id]

/-- Left `OrbitG0 M 𝔫 c₀`-action on the normal cover `Y'_{c₀, glob}` over `Spec M.OGlob`. -/
def orbitNormalAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitG0 M 𝔫 c₀ →* Aut (orbitNormalScheme M 𝔫 c₀) where
  toFun h :=
    ⟨{ hom := orbitNormalActHom M 𝔫 c₀ h
       inv := orbitNormalActHom M 𝔫 c₀ h⁻¹
       hom_inv_id := by rw [← orbitNormalActHom_mul, inv_mul_cancel, orbitNormalActHom_one]
       inv_hom_id := by rw [← orbitNormalActHom_mul, mul_inv_cancel, orbitNormalActHom_one] }⟩
  map_one' := Aut.ext <| Iso.ext <| orbitNormalActHom_one M 𝔫 c₀
  map_mul' h₁ h₂ := Aut.ext <| Iso.ext <| orbitNormalActHom_mul M 𝔫 c₀ h₁ h₂

theorem orbitNormalAct_over (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) :
    (orbitNormalAct M 𝔫 c₀ h).asIso.hom ≫ orbitNormalBase M 𝔫 c₀ = orbitNormalBase M 𝔫 c₀ := by
  change orbitNormalActHom M 𝔫 c₀ h ≫ orbitNormalToBase M 𝔫 c₀ ≫ orbitBaseBase M 𝔫 c₀ = _
  rw [← Category.assoc, orbitNormalActHom_toBase, Category.assoc, orbitBaseAct_over]; rfl

end OrbitNormalCover

end Lib.HilbertModularForms.Silliman.ConstTerm
