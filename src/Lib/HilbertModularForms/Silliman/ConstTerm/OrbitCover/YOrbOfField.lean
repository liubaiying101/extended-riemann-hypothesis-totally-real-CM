module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitFieldData
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitNormalCover
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Per-Orbit Normal Cover `Norm_{Z_{c₀}}(L)` for Arbitrary `OrbitFieldData` (`YOrbOfField`)

Given any `D : OrbitFieldData M 𝔫 c₀` (either untwisted `orbitFieldDataOfFam M 𝔫 c₀ T` or twisted
`μ`-model `orbitFieldDataμ M 𝔫 c₀`), builds the normal integral orbit cover
`yOrbOfField M 𝔫 c₀ D := Norm_{Z_{c₀}}(D.L)` with:
- normality (`isNormalScheme_yOrbOfField`), integrality (`isIntegral_yOrbOfField`);
- finiteness over `Z_{c₀}` (`isFinite_yOrbToBaseOfField`), properness over `Spec M.OGlob`
  (`isProper_yOrbBaseOfField`), finite projective map `yOrbToProjOfField`;
- `OrbitG0`-action `yOrbActOfField` compatible with `orbitBaseAct` and `Spec M.OGlob`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] MvPolynomial.gradedAlgebra

section YOrbOfField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
  (D : OrbitFieldData M 𝔫 c₀)

/-- Generic-point morphism `Spec D.L ⟶ Z_{c₀}`. -/
def yOrbSrcOfField : Spec (CommRingCat.of D.L) ⟶ orbitBaseScheme M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  Spec.map (CommRingCat.ofHom D.fromBase) ≫
    (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀))

theorem isAffineHom_yOrbSrcOfField : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : IsAffineHom ((orbitBaseScheme M 𝔫 c₀).fromSpecStalk
      (genericPoint (orbitBaseScheme M 𝔫 c₀))) :=
    isAffineHom_fromSpecStalk_genericPoint (orbitBaseScheme M 𝔫 c₀)
  change IsAffineHom (Spec.map _ ≫ _)
  infer_instance

/-- **The per-orbit cover** `Norm_{Z_{c₀}}(D.L)`. -/
abbrev yOrbOfField : Scheme.{0} :=
  letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  (yOrbSrcOfField M 𝔫 c₀ D).normalization

/-- Canonical finite morphism `Norm_{Z_{c₀}}(D.L) ⟶ Z_{c₀}`. -/
abbrev yOrbToBaseOfField : yOrbOfField M 𝔫 c₀ D ⟶ orbitBaseScheme M 𝔫 c₀ :=
  letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  (yOrbSrcOfField M 𝔫 c₀ D).fromNormalization

/-- Structure morphism `Norm_{Z_{c₀}}(D.L) ⟶ Spec M.OGlob`. -/
def yOrbBaseOfField : yOrbOfField M 𝔫 c₀ D ⟶ Spec (.of M.OGlob) :=
  yOrbToBaseOfField M 𝔫 c₀ D ≫ orbitBaseBase M 𝔫 c₀

theorem isNormalScheme_yOrbOfField : IsNormalScheme (yOrbOfField M 𝔫 c₀ D) := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  have : IsNormalScheme (Spec (CommRingCat.of D.L)) :=
    isNormalScheme_Spec_of_field (CommRingCat.of D.L)
  exact Scheme.Hom.isNormalScheme_normalization (yOrbSrcOfField M 𝔫 c₀ D)

theorem isReduced_yOrbOfField : IsReduced (yOrbOfField M 𝔫 c₀ D) :=
  letI := isNormalScheme_yOrbOfField M 𝔫 c₀ D
  inferInstance

theorem isIntegral_yOrbOfField : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  change AlgebraicGeometry.IsIntegral (yOrbSrcOfField M 𝔫 c₀ D).normalization
  infer_instance

theorem isFinite_yOrbToBaseOfField : IsFinite (yOrbToBaseOfField M 𝔫 c₀ D) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have : LocallyOfFiniteType (orbitBaseBase M 𝔫 c₀) := inferInstance
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField D.L := D.fromBase.toAlgebra
  have : FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField D.L := D.finiteDimensional
  exact isFinite_fromNormalization_of_locallyOfFiniteType
    (orbitBaseBase M 𝔫 c₀) (CommRingCat.of D.L)

theorem isProper_yOrbBaseOfField : IsProper (yOrbBaseOfField M 𝔫 c₀ D) := by
  have : IsFinite (yOrbToBaseOfField M 𝔫 c₀ D) := isFinite_yOrbToBaseOfField M 𝔫 c₀ D
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance

theorem locallyOfFiniteType_yOrbBaseOfField : LocallyOfFiniteType (yOrbBaseOfField M 𝔫 c₀ D) := by
  have : IsProper (yOrbBaseOfField M 𝔫 c₀ D) := isProper_yOrbBaseOfField M 𝔫 c₀ D
  infer_instance

/-- Finite projective morphism `Norm_{Z_{c₀}}(D.L) ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]`. -/
def yOrbToProjOfField :
    yOrbOfField M 𝔫 c₀ D ⟶ Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  yOrbToBaseOfField M 𝔫 c₀ D ≫ orbitBaseProjMap M 𝔫 c₀

theorem isFinite_yOrbToProjOfField : IsFinite (yOrbToProjOfField M 𝔫 c₀ D) := by
  have : IsFinite (yOrbToBaseOfField M 𝔫 c₀ D) := isFinite_yOrbToBaseOfField M 𝔫 c₀ D
  have : IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := isClosedImmersion_orbitBaseProjMap M 𝔫 c₀
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

theorem yOrbToProjOfField_toSpecCoeff :
    yOrbToProjOfField M 𝔫 c₀ D ≫
        Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) =
      yOrbBaseOfField M 𝔫 c₀ D := by
  rw [yOrbToProjOfField, Category.assoc, orbitBaseProjMap_toSpecCoeff]; rfl

theorem yOrbSrcOfField_act_eq (h : OrbitG0 M 𝔫 c₀) :
    letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
    yOrbSrcOfField M 𝔫 c₀ D =
      (Spec.map (CommRingCat.ofHom (D.act h).toRingHom) ≫
        (yOrbSrcOfField M 𝔫 c₀ D).toNormalization) ≫
      ((yOrbSrcOfField M 𝔫 c₀ D).fromNormalization ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  let σZ := (orbitBaseAct M 𝔫 c₀ h).asIso.hom
  rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc]
  let fBase : (orbitBaseScheme M 𝔫 c₀).functionField ⟶ CommRingCat.of D.L :=
    CommRingCat.ofHom D.fromBase
  have hcomm : fBase ≫ CommRingCat.ofHom (D.act h).toRingHom =
      dominantFunctionFieldMap σZ ≫ fBase := by
    ext z; exact D.act_fromBase h z
  have hsrc : Spec.map (CommRingCat.ofHom (D.act h).toRingHom) ≫ yOrbSrcOfField M 𝔫 c₀ D =
      yOrbSrcOfField M 𝔫 c₀ D ≫ σZ := by
    change Spec.map (CommRingCat.ofHom (D.act h).toRingHom) ≫ Spec.map fBase ≫
        (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀)) =
      (Spec.map fBase ≫
        (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀))) ≫ σZ
    rw [← Category.assoc, ← Spec.map_comp, hcomm, Spec.map_comp, Category.assoc,
      specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc]
  rw [← Category.assoc, hsrc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem isIntegralHom_yOrbToBaseOfField : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D) := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  change IsIntegralHom (yOrbSrcOfField M 𝔫 c₀ D).fromNormalization
  infer_instance

/-- Induced endomorphism of `yOrbOfField M 𝔫 c₀ D` from `h : OrbitG0 M 𝔫 c₀`. -/
def yOrbActHomOfField (h : OrbitG0 M 𝔫 c₀) : yOrbOfField M 𝔫 c₀ D ⟶ yOrbOfField M 𝔫 c₀ D :=
  letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  haveI : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D) := isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ D
  haveI : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  (yOrbSrcOfField M 𝔫 c₀ D).normalizationDesc
    (Spec.map (CommRingCat.ofHom (D.act h).toRingHom) ≫
      (yOrbSrcOfField M 𝔫 c₀ D).toNormalization)
    (yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv)
    (yOrbSrcOfField_act_eq M 𝔫 c₀ D h)

theorem yOrbActHomOfField_toBase (h : OrbitG0 M 𝔫 c₀) :
    yOrbActHomOfField M 𝔫 c₀ D h ≫ yOrbToBaseOfField M 𝔫 c₀ D =
      yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  have : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D) := isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ D
  have : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have hdesc := Scheme.Hom.normalizationDesc_comp (yOrbSrcOfField M 𝔫 c₀ D)
    (Spec.map (CommRingCat.ofHom (D.act h).toRingHom) ≫
      (yOrbSrcOfField M 𝔫 c₀ D).toNormalization)
    (yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.inv)
    (yOrbSrcOfField_act_eq M 𝔫 c₀ D h)
  have h1 := congrArg (· ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom) hdesc
  simpa only [yOrbActHomOfField, yOrbToBaseOfField, Category.assoc, Iso.inv_hom_id,
    Category.comp_id] using h1

theorem yOrbActHomOfField_one :
    yOrbActHomOfField M 𝔫 c₀ D 1 = 𝟙 (yOrbOfField M 𝔫 c₀ D) := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  have : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D) := isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ D
  have : IsAffineHom (yOrbToBaseOfField M 𝔫 c₀ D) := inferInstance
  refine Scheme.Hom.normalization.hom_ext (yOrbSrcOfField M 𝔫 c₀ D)
    (yOrbActHomOfField M 𝔫 c₀ D 1) (𝟙 _) (yOrbToBaseOfField M 𝔫 c₀ D) ?_ ?_ (Category.id_comp _)
  · rw [yOrbActHomOfField, Scheme.Hom.toNormalization_normalizationDesc, Category.comp_id]
    have h1 : CommRingCat.ofHom (D.act 1).toRingHom = 𝟙 (CommRingCat.of D.L) := by
      ext x; exact D.act_one x
    rw [h1, Spec.map_id, Category.id_comp]
  · change yOrbActHomOfField M 𝔫 c₀ D 1 ≫ yOrbToBaseOfField M 𝔫 c₀ D = _
    rw [yOrbActHomOfField_toBase, map_one]; exact Category.comp_id _

theorem yOrbActHomOfField_mul (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    yOrbActHomOfField M 𝔫 c₀ D (h₁ * h₂) =
      yOrbActHomOfField M 𝔫 c₀ D h₂ ≫ yOrbActHomOfField M 𝔫 c₀ D h₁ := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  have : IsIntegralHom (yOrbToBaseOfField M 𝔫 c₀ D) := isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ D
  let g : yOrbOfField M 𝔫 c₀ D ⟶ orbitBaseScheme M 𝔫 c₀ :=
    yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseAct M 𝔫 c₀ (h₁ * h₂)).asIso.inv
  have : IsIntegralHom g := MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have : IsAffineHom g := inferInstance
  refine Scheme.Hom.normalization.hom_ext (yOrbSrcOfField M 𝔫 c₀ D)
    (yOrbActHomOfField M 𝔫 c₀ D (h₁ * h₂))
    (yOrbActHomOfField M 𝔫 c₀ D h₂ ≫ yOrbActHomOfField M 𝔫 c₀ D h₁) g ?_ ?_ ?_
  · rw [yOrbActHomOfField, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
      yOrbActHomOfField, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
      yOrbActHomOfField, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
      ← Spec.map_comp]
    have hmul : CommRingCat.ofHom (D.act h₁).toRingHom ≫ CommRingCat.ofHom (D.act h₂).toRingHom =
        CommRingCat.ofHom (D.act (h₁ * h₂)).toRingHom := by
      ext x; exact (D.act_mul h₁ h₂ x).symm
    rw [hmul]
  · exact Scheme.Hom.normalizationDesc_comp _ _ _ _
  · dsimp only [g]
    rw [Category.assoc, ← Category.assoc (yOrbActHomOfField M 𝔫 c₀ D h₁),
      yOrbActHomOfField_toBase M 𝔫 c₀ D h₁, ← Category.assoc, ← Category.assoc,
      yOrbActHomOfField_toBase M 𝔫 c₀ D h₂, Category.assoc, Category.assoc,
      ← Category.assoc (orbitBaseAct M 𝔫 c₀ h₂).asIso.hom,
      show (orbitBaseAct M 𝔫 c₀ h₂).asIso.hom ≫ (orbitBaseAct M 𝔫 c₀ h₁).asIso.hom =
        (orbitBaseAct M 𝔫 c₀ (h₁ * h₂)).asIso.hom from by rw [map_mul]; rfl,
      Iso.hom_inv_id, Category.comp_id]

/-- Left `OrbitG0 M 𝔫 c₀`-action on `yOrbOfField M 𝔫 c₀ D` over `Spec M.OGlob`. -/
def yOrbActOfField : OrbitG0 M 𝔫 c₀ →* Aut (yOrbOfField M 𝔫 c₀ D) where
  toFun h :=
    ⟨{ hom := yOrbActHomOfField M 𝔫 c₀ D h
       inv := yOrbActHomOfField M 𝔫 c₀ D h⁻¹
       hom_inv_id := by rw [← yOrbActHomOfField_mul, inv_mul_cancel, yOrbActHomOfField_one]
       inv_hom_id := by rw [← yOrbActHomOfField_mul, mul_inv_cancel, yOrbActHomOfField_one] }⟩
  map_one' := Aut.ext <| Iso.ext <| yOrbActHomOfField_one M 𝔫 c₀ D
  map_mul' h₁ h₂ := Aut.ext <| Iso.ext <| yOrbActHomOfField_mul M 𝔫 c₀ D h₁ h₂

theorem yOrbActOfField_over (h : OrbitG0 M 𝔫 c₀) :
    (yOrbActOfField M 𝔫 c₀ D h).asIso.hom ≫ yOrbBaseOfField M 𝔫 c₀ D =
      yOrbBaseOfField M 𝔫 c₀ D := by
  change yOrbActHomOfField M 𝔫 c₀ D h ≫ yOrbToBaseOfField M 𝔫 c₀ D ≫ orbitBaseBase M 𝔫 c₀ = _
  rw [← Category.assoc, yOrbActHomOfField_toBase, Category.assoc, orbitBaseAct_over]; rfl

end YOrbOfField

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
