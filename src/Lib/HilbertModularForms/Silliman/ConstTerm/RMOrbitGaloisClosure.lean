module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitNormalCover
public import Mathlib.FieldTheory.Fixed
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Normal.Closure
public import TauCeti.RingTheory.UniversallyJapanese
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Regular

/-!
# Generic Finite Galois Closure Normalization `Y''` and Arithmetic-Geometric Action

For any integral scheme `Z` locally of finite type over a universally Japanese ring `O`, dominant
morphism `π : U ⟶ Z` with `FiniteDimensional K(Z) K(U)`, and compatible finite group action
`σZ : G₀ →* Aut Z`:
1. `SchemeFixedField σZ`: diamond-free fixed subfield `K_{inv} := K(Z)^{G₀}` (`Normal`,
   `FiniteDimensional` over `K_{inv}`).
2. `GaloisClosureFieldData π σZ` & `mkGaloisClosureFieldData`: finite normal closure `L` of
   `K(U) / K_{inv}` inside `AlgebraicClosure K(U)` with `Normal K_{inv} L`, `FiniteDimensional`.
3. `galoisScheme`: `Normalization(Z in L)` (`IsNormalScheme`, `IsIntegral`, `IsFinite` over `Z`).
4. `FullGaloisGroup`: finite fiber product `{(σ, h) ∈ Gal(L/K_{inv}) × G₀ | σ⁻¹|_{K(Z)} = σZ(h)^*}`
   with both projections `fst` and `snd` surjective, acting via `galoisAct` on `galoisScheme`
   over `Z` (exposing the arithmetic Galois group `Gal(L/K(Z))`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section GenericGaloisClosure

variable {Z U : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsIntegral U]
  (π : U ⟶ Z) [IsDominant π] {G₀ : Type} [Group G₀] (σZ : G₀ →* Aut Z)

lemma domFF_congr {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

/-- Contravariant `MulSemiringAction G₀ Z.functionField` given by `h • z = (σZ h⁻¹)^*(z)`. -/
@[instance_reducible]
def schemeAutFieldAction : MulSemiringAction G₀ Z.functionField where
  smul h z := dominantFunctionFieldMap (σZ h⁻¹).asIso.hom z
  one_smul z := by
    change dominantFunctionFieldMap (σZ 1⁻¹).asIso.hom z = z
    have h1 : (σZ (1 : G₀)⁻¹).asIso.hom = 𝟙 Z := by rw [inv_one, map_one]; rfl
    rw [domFF_congr h1, dominantFunctionFieldMap_id]; rfl
  mul_smul h₁ h₂ z := by
    change dominantFunctionFieldMap (σZ (h₁ * h₂)⁻¹).asIso.hom z =
      dominantFunctionFieldMap (σZ h₁⁻¹).asIso.hom (dominantFunctionFieldMap (σZ h₂⁻¹).asIso.hom z)
    have hm : (σZ (h₁ * h₂)⁻¹).asIso.hom = (σZ h₁⁻¹).asIso.hom ≫ (σZ h₂⁻¹).asIso.hom := by
      rw [mul_inv_rev, map_mul]; rfl
    rw [domFF_congr hm, dominantFunctionFieldMap_comp]; rfl
  smul_zero h := map_zero _
  smul_add h x y := map_add _ x y
  smul_one h := map_one _
  smul_mul h x y := map_mul _ x y

/-- Diamond-free fixed subfield `K_{inv} := K(Z)^{G₀}` (opaque `def` to prevent
`Subfield.instSMulSubtypeMem` diamonds against `Algebra`). -/
def SchemeFixedField : Type :=
  @FixedPoints.subfield G₀ _ Z.functionField _ (schemeAutFieldAction σZ)

instance instField_schemeFixedField : Field (SchemeFixedField σZ) :=
  @Subfield.toField Z.functionField _
    (@FixedPoints.subfield G₀ _ Z.functionField _ (schemeAutFieldAction σZ))

instance instAlg_schemeFixedField : Algebra (SchemeFixedField σZ) Z.functionField :=
  @FixedPoints.instAlgebraSubtypeMemSubfieldSubfield G₀ _ Z.functionField _ (schemeAutFieldAction σZ)

theorem schemeFixedField_fixed (x : SchemeFixedField σZ) (h : G₀) :
    dominantFunctionFieldMap (σZ h).asIso.hom (algebraMap (SchemeFixedField σZ) Z.functionField x) =
      algebraMap (SchemeFixedField σZ) Z.functionField x := by
  let : MulSemiringAction G₀ Z.functionField := schemeAutFieldAction σZ
  let y : FixedPoints.subfield G₀ Z.functionField := x
  have hx : h⁻¹ • (y : Z.functionField) = (y : Z.functionField) := y.2 h⁻¹
  have hact : h⁻¹ • (y : Z.functionField) = dominantFunctionFieldMap (σZ h).asIso.hom y.1 := by
    change dominantFunctionFieldMap (σZ h⁻¹⁻¹).asIso.hom y.1 = _
    rw [inv_inv]
  exact hact.symm.trans hx

instance instNormal_schemeFixedField [Finite G₀] : Normal (SchemeFixedField σZ) Z.functionField :=
  @FixedPoints.normal G₀ _ Z.functionField _ (schemeAutFieldAction σZ) _

instance instFinDim_schemeFixedField [Finite G₀] :
    FiniteDimensional (SchemeFixedField σZ) Z.functionField := by
  let : MulSemiringAction G₀ Z.functionField := schemeAutFieldAction σZ
  change FiniteDimensional (FixedPoints.subfield G₀ Z.functionField) Z.functionField
  infer_instance

/-- Packaged finite Galois closure `L` of `K(U)` over `K_{inv} = SchemeFixedField σZ` with all
algebra, scalar-tower, normality, and finiteness instances. -/
structure GaloisClosureFieldData : Type 1 where
  L : Type
  [instFieldL : Field L]
  [instAlgFixed : Algebra (SchemeFixedField σZ) L]
  [instAlgZ : Algebra Z.functionField L]
  [instAlgU : Algebra U.functionField L]
  [instTowerFZ : IsScalarTower (SchemeFixedField σZ) Z.functionField L]
  [instNormalL : Normal (SchemeFixedField σZ) L]
  [instFinFixedL : FiniteDimensional (SchemeFixedField σZ) L]
  [instFinZL : FiniteDimensional Z.functionField L]
  hcomp_ZU : ∀ z : Z.functionField,
    algebraMap Z.functionField L z =
      algebraMap U.functionField L (dominantFunctionFieldMap π z)

attribute [instance] GaloisClosureFieldData.instFieldL GaloisClosureFieldData.instAlgFixed
  GaloisClosureFieldData.instAlgZ GaloisClosureFieldData.instAlgU
  GaloisClosureFieldData.instTowerFZ GaloisClosureFieldData.instNormalL
  GaloisClosureFieldData.instFinFixedL GaloisClosureFieldData.instFinZL

/-- Unconditional construction of `GaloisClosureFieldData π σZ` inside `AlgebraicClosure K(U)`. -/
def mkGaloisClosureFieldData [Finite G₀]
    (hfin : letI : Algebra Z.functionField U.functionField := (dominantFunctionFieldMap π).hom.toAlgebra
      FiniteDimensional Z.functionField U.functionField) :
    GaloisClosureFieldData π σZ := by
  let K_inv := SchemeFixedField σZ
  letI : Algebra Z.functionField U.functionField := (dominantFunctionFieldMap π).hom.toAlgebra
  haveI : FiniteDimensional Z.functionField U.functionField := hfin
  letI : Algebra K_inv U.functionField :=
    ((dominantFunctionFieldMap π).hom.comp (algebraMap K_inv Z.functionField)).toAlgebra
  haveI : IsScalarTower K_inv Z.functionField U.functionField :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional K_inv U.functionField :=
    FiniteDimensional.trans K_inv Z.functionField U.functionField
  let Ω := AlgebraicClosure U.functionField
  haveI : Algebra.IsAlgebraic K_inv Ω := Algebra.IsAlgebraic.trans K_inv U.functionField Ω
  haveI : Normal K_inv Ω := { toIsAlgebraic := inferInstance, splits' := fun _ ↦ IsAlgClosed.splits _ }
  let L_int := IntermediateField.normalClosure K_inv U.functionField Ω
  letI : Algebra U.functionField L_int := normalClosure.algebra K_inv U.functionField Ω
  haveI : IsScalarTower K_inv U.functionField L_int := inferInstance
  haveI : Normal K_inv L_int := normalClosure.normal K_inv U.functionField Ω
  haveI : FiniteDimensional K_inv L_int :=
    normalClosure.is_finiteDimensional K_inv U.functionField Ω
  letI : Algebra Z.functionField L_int :=
    ((algebraMap U.functionField L_int).comp (dominantFunctionFieldMap π).hom).toAlgebra
  haveI : IsScalarTower K_inv Z.functionField L_int :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap K_inv L_int x = algebraMap U.functionField L_int (algebraMap K_inv U.functionField x)
      rw [IsScalarTower.algebraMap_apply K_inv U.functionField L_int]
  haveI : FiniteDimensional Z.functionField L_int :=
    FiniteDimensional.right K_inv Z.functionField L_int
  exact { L := L_int, hcomp_ZU := fun _ ↦ rfl }

/-- Normalization source morphism `Spec L ⟶ Z` for `D : GaloisClosureFieldData π σZ`. -/
def galoisNormSrc (D : GaloisClosureFieldData π σZ) : Spec (.of D.L) ⟶ Z :=
  Spec.map (CommRingCat.ofHom (algebraMap Z.functionField D.L)) ≫ Z.fromSpecStalk (genericPoint Z)

theorem isAffineHom_galoisNormSrc (D : GaloisClosureFieldData π σZ) :
    IsAffineHom (galoisNormSrc π σZ D) := by
  have : IsAffineHom (Z.fromSpecStalk (genericPoint Z)) :=
    isAffineHom_fromSpecStalk_genericPoint Z
  dsimp only [galoisNormSrc]
  infer_instance

/-- Normalized Galois closure scheme `Normalization(Z in D.L)`. -/
abbrev galoisScheme (D : GaloisClosureFieldData π σZ) : Scheme.{0} :=
  (galoisNormSrc π σZ D).normalization

/-- Finite normalization morphism `galoisScheme ⟶ Z`. -/
abbrev galoisToBase (D : GaloisClosureFieldData π σZ) : galoisScheme π σZ D ⟶ Z :=
  (galoisNormSrc π σZ D).fromNormalization

theorem isNormalScheme_galoisScheme (D : GaloisClosureFieldData π σZ) :
    IsNormalScheme (galoisScheme π σZ D) := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  have : IsNormalScheme (Spec (.of D.L)) := isNormalScheme_Spec_of_field D.L
  change IsNormalScheme (galoisNormSrc π σZ D).normalization
  infer_instance

theorem isIntegral_galoisScheme (D : GaloisClosureFieldData π σZ) :
    AlgebraicGeometry.IsIntegral (galoisScheme π σZ D) := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  change AlgebraicGeometry.IsIntegral (galoisNormSrc π σZ D).normalization
  infer_instance

theorem isFinite_galoisToBase {O : Type} [CommRing O] [TauCeti.Ring.IsUniversallyJapanese O]
    (sZ : Z ⟶ Spec (.of O)) [LocallyOfFiniteType sZ] (D : GaloisClosureFieldData π σZ) :
    IsFinite (galoisToBase π σZ D) :=
  isFinite_fromNormalization_of_locallyOfFiniteType sZ D.L

/-- Full arithmetic-geometric Galois fiber-product group
`{(σ, h) ∈ Gal(D.L / K_{inv}) × G₀ | σ⁻¹|_{K(Z)} = σZ(h)^*}`. -/
def FullGaloisGroup (D : GaloisClosureFieldData π σZ) :
    Subgroup ((D.L ≃ₐ[SchemeFixedField σZ] D.L) × G₀) where
  carrier := {p | ∀ z : Z.functionField,
    p.1.symm (algebraMap Z.functionField D.L z) =
      algebraMap Z.functionField D.L (dominantFunctionFieldMap (σZ p.2).asIso.hom z)}
  one_mem' z := by
    have h1 : (σZ (1 : G₀)).asIso.hom = 𝟙 Z := by rw [map_one]; rfl
    change (1 : D.L ≃ₐ[SchemeFixedField σZ] D.L).symm (algebraMap Z.functionField D.L z) =
      algebraMap Z.functionField D.L (dominantFunctionFieldMap (σZ 1).asIso.hom z)
    rw [domFF_congr h1, dominantFunctionFieldMap_id]; rfl
  mul_mem' {p₁ p₂} hp₁ hp₂ z := by
    change p₂.1.symm (p₁.1.symm (algebraMap Z.functionField D.L z)) =
      algebraMap Z.functionField D.L (dominantFunctionFieldMap (σZ (p₁.2 * p₂.2)).asIso.hom z)
    have hm : (σZ (p₁.2 * p₂.2)).asIso.hom = (σZ p₂.2).asIso.hom ≫ (σZ p₁.2).asIso.hom := by
      rw [map_mul]; rfl
    rw [hp₁ z, hp₂, domFF_congr hm, dominantFunctionFieldMap_comp]; rfl
  inv_mem' {p} hp z := by
    change p.1 (algebraMap Z.functionField D.L z) =
      algebraMap Z.functionField D.L (dominantFunctionFieldMap (σZ p.2⁻¹).asIso.hom z)
    apply p.1.symm.injective
    rw [AlgEquiv.symm_apply_apply, hp]
    have hm : (σZ p.2).asIso.hom ≫ (σZ p.2⁻¹).asIso.hom = 𝟙 Z := by
      rw [show (σZ p.2).asIso.hom ≫ (σZ p.2⁻¹).asIso.hom = (σZ (p.2⁻¹ * p.2)).asIso.hom by
        rw [map_mul]; rfl, inv_mul_cancel, map_one]; rfl
    rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp,
      domFF_congr hm, dominantFunctionFieldMap_id]; rfl

instance finite_fullGaloisGroup [Finite G₀] (D : GaloisClosureFieldData π σZ) :
    Finite (FullGaloisGroup π σZ D) := by
  let : Fintype (D.L ≃ₐ[SchemeFixedField σZ] D.L) := AlgEquiv.fintype (SchemeFixedField σZ) D.L
  infer_instance

/-- First projection `FullGaloisGroup →* Gal(D.L / K_{inv})` is **surjective** (exposing the full
arithmetic Galois group `Gal(D.L / K(Z))` inside `FullGaloisGroup`). -/
theorem fullGaloisGroup_fst_surjective [Finite G₀] (D : GaloisClosureFieldData π σZ) :
    Function.Surjective (fun p : FullGaloisGroup π σZ D ↦ p.1.1) := by
  intro σ
  let τ : Z.functionField ≃ₐ[SchemeFixedField σZ] Z.functionField :=
    σ.symm.restrictNormal Z.functionField
  let : MulSemiringAction G₀ Z.functionField := schemeAutFieldAction σZ
  let τ' : Z.functionField ≃ₐ[FixedPoints.subfield G₀ Z.functionField] Z.functionField :=
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun x ↦ τ.commutes x)
  obtain ⟨h, hh⟩ := FixedPoints.toAlgAut_surjective G₀ Z.functionField τ'
  refine ⟨⟨(σ, h⁻¹), fun z ↦ ?_⟩, rfl⟩
  have hcomm : σ.symm (algebraMap Z.functionField D.L z) =
      algebraMap Z.functionField D.L (τ z) :=
    (σ.symm.restrictNormal_commutes Z.functionField z).symm
  have hh_z : dominantFunctionFieldMap (σZ h⁻¹).asIso.hom z = τ z :=
    DFunLike.congr_fun hh z
  rw [hcomm, hh_z]

/-- Second projection `FullGaloisGroup →* G₀` is **surjective** whenever `σU` lifts `σZ` along `π`. -/
theorem fullGaloisGroup_snd_surjective (D : GaloisClosureFieldData π σZ)
    (σU : G₀ →* Aut U) (hcomm : ∀ h : G₀, (σU h).asIso.hom ≫ π = π ≫ (σZ h).asIso.hom) :
    Function.Surjective (fun p : FullGaloisGroup π σZ D ↦ p.1.2) := by
  let : Algebra (SchemeFixedField σZ) U.functionField :=
    ((dominantFunctionFieldMap π).hom.comp (algebraMap (SchemeFixedField σZ) Z.functionField)).toAlgebra
  have : IsScalarTower (SchemeFixedField σZ) U.functionField D.L :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [IsScalarTower.algebraMap_apply (SchemeFixedField σZ) Z.functionField D.L, D.hcomp_ZU]; rfl
  intro h
  have hdom_comm (g : G₀) (z : Z.functionField) :
      dominantFunctionFieldMap (σU g).asIso.hom (dominantFunctionFieldMap π z) =
        dominantFunctionFieldMap π (dominantFunctionFieldMap (σZ g).asIso.hom z) := by
    rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp,
      domFF_congr (hcomm g), dominantFunctionFieldMap_comp]; rfl
  let τU : U.functionField ≃ₐ[SchemeFixedField σZ] U.functionField :=
    { toFun := dominantFunctionFieldMap (σU h).asIso.hom
      invFun := dominantFunctionFieldMap (σU h⁻¹).asIso.hom
      left_inv := fun u ↦ by
        rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp]
        have hm : (σU h⁻¹).asIso.hom ≫ (σU h).asIso.hom = 𝟙 U := by
          rw [show (σU h⁻¹).asIso.hom ≫ (σU h).asIso.hom = (σU (h * h⁻¹)).asIso.hom by
            rw [map_mul]; rfl, mul_inv_cancel, map_one]; rfl
        rw [domFF_congr hm, dominantFunctionFieldMap_id]; rfl
      right_inv := fun u ↦ by
        rw [← ConcreteCategory.comp_apply, ← dominantFunctionFieldMap_comp]
        have hm : (σU h).asIso.hom ≫ (σU h⁻¹).asIso.hom = 𝟙 U := by
          rw [show (σU h).asIso.hom ≫ (σU h⁻¹).asIso.hom = (σU (h⁻¹ * h)).asIso.hom by
            rw [map_mul]; rfl, inv_mul_cancel, map_one]; rfl
        rw [domFF_congr hm, dominantFunctionFieldMap_id]; rfl
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := fun x ↦ by
        change dominantFunctionFieldMap (σU h).asIso.hom
            (dominantFunctionFieldMap π (algebraMap (SchemeFixedField σZ) Z.functionField x)) =
          dominantFunctionFieldMap π (algebraMap (SchemeFixedField σZ) Z.functionField x)
        rw [hdom_comm h, schemeFixedField_fixed σZ x h] }
  let σ : D.L ≃ₐ[SchemeFixedField σZ] D.L := (τU.liftNormal D.L).symm
  refine ⟨⟨(σ, h), fun z ↦ ?_⟩, rfl⟩
  change (τU.liftNormal D.L) (algebraMap Z.functionField D.L z) = _
  rw [D.hcomp_ZU z, AlgEquiv.liftNormal_commutes, D.hcomp_ZU]
  exact congrArg (algebraMap U.functionField D.L) (hdom_comm h z)

theorem galoisNormSrc_act_eq (D : GaloisClosureFieldData π σZ) (p : FullGaloisGroup π σZ D) :
    letI : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
    galoisNormSrc π σZ D =
      (Spec.map (CommRingCat.ofHom p.1.1.symm.toRingHom) ≫
        (galoisNormSrc π σZ D).toNormalization) ≫
      ((galoisNormSrc π σZ D).fromNormalization ≫ (σZ p.1.2).asIso.inv) := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  rw [Category.assoc, Scheme.Hom.toNormalization_fromNormalization_assoc]
  let fL : Z.functionField ⟶ CommRingCat.of D.L := CommRingCat.ofHom (algebraMap Z.functionField D.L)
  let fσ : CommRingCat.of D.L ⟶ CommRingCat.of D.L := CommRingCat.ofHom p.1.1.symm.toRingHom
  have hring : fL ≫ fσ = dominantFunctionFieldMap (σZ p.1.2).asIso.hom ≫ fL :=
    CommRingCat.hom_ext <| RingHom.ext fun z ↦ p.2 z
  have hsrc : Spec.map fσ ≫ galoisNormSrc π σZ D = galoisNormSrc π σZ D ≫ (σZ p.1.2).asIso.hom := by
    change Spec.map fσ ≫ (Spec.map fL ≫ Z.fromSpecStalk (genericPoint Z)) =
      (Spec.map fL ≫ Z.fromSpecStalk (genericPoint Z)) ≫ (σZ p.1.2).asIso.hom
    rw [← Category.assoc, ← Spec.map_comp, hring, Spec.map_comp, Category.assoc,
      specMap_dominantFunctionFieldMap_comp_fromSpecStalk, Category.assoc]
  rw [← Category.assoc]
  change _ = (Spec.map fσ ≫ galoisNormSrc π σZ D) ≫ (σZ p.1.2).asIso.inv
  rw [hsrc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- Induced endomorphism of `galoisScheme` from `p : FullGaloisGroup π σZ D`. -/
def galoisActHom (D : GaloisClosureFieldData π σZ) (p : FullGaloisGroup π σZ D) :
    galoisScheme π σZ D ⟶ galoisScheme π σZ D :=
  letI : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  haveI : IsIntegralHom (galoisToBase π σZ D) := inferInstance
  haveI : IsIntegralHom (galoisToBase π σZ D ≫ (σZ p.1.2).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  (galoisNormSrc π σZ D).normalizationDesc
    (Spec.map (CommRingCat.ofHom p.1.1.symm.toRingHom) ≫ (galoisNormSrc π σZ D).toNormalization)
    (galoisToBase π σZ D ≫ (σZ p.1.2).asIso.inv)
    (galoisNormSrc_act_eq π σZ D p)

theorem galoisActHom_toBase (D : GaloisClosureFieldData π σZ) (p : FullGaloisGroup π σZ D) :
    galoisActHom π σZ D p ≫ galoisToBase π σZ D =
      galoisToBase π σZ D ≫ (σZ p.1.2).asIso.hom := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  have : IsIntegralHom (galoisToBase π σZ D) := inferInstance
  have : IsIntegralHom (galoisToBase π σZ D ≫ (σZ p.1.2).asIso.inv) :=
    MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have hdesc := Scheme.Hom.normalizationDesc_comp (galoisNormSrc π σZ D)
    (Spec.map (CommRingCat.ofHom p.1.1.symm.toRingHom) ≫ (galoisNormSrc π σZ D).toNormalization)
    (galoisToBase π σZ D ≫ (σZ p.1.2).asIso.inv)
    (galoisNormSrc_act_eq π σZ D p)
  have h1 := congrArg (· ≫ (σZ p.1.2).asIso.hom) hdesc
  simpa only [galoisActHom, galoisToBase, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h1

theorem galoisActHom_one (D : GaloisClosureFieldData π σZ) :
    galoisActHom π σZ D 1 = 𝟙 (galoisScheme π σZ D) := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  have : IsIntegralHom (galoisToBase π σZ D) := inferInstance
  have : IsAffineHom (galoisToBase π σZ D) := inferInstance
  refine Scheme.Hom.normalization.hom_ext (galoisNormSrc π σZ D)
    (galoisActHom π σZ D 1) (𝟙 _) (galoisToBase π σZ D) ?_ ?_ (Category.id_comp _)
  · rw [galoisActHom, Scheme.Hom.toNormalization_normalizationDesc, Category.comp_id]
    have hid : CommRingCat.ofHom (1 : D.L ≃ₐ[SchemeFixedField σZ] D.L).symm.toRingHom = 𝟙 _ :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    change Spec.map (CommRingCat.ofHom (1 : D.L ≃ₐ[SchemeFixedField σZ] D.L).symm.toRingHom) ≫ _ = _
    rw [hid, Spec.map_id, Category.id_comp]
  · change galoisActHom π σZ D 1 ≫ galoisToBase π σZ D = _
    rw [galoisActHom_toBase, show ((1 : FullGaloisGroup π σZ D).1.2) = 1 from rfl, map_one]
    exact Category.comp_id _

theorem galoisActHom_mul (D : GaloisClosureFieldData π σZ) (p₁ p₂ : FullGaloisGroup π σZ D) :
    galoisActHom π σZ D (p₁ * p₂) = galoisActHom π σZ D p₂ ≫ galoisActHom π σZ D p₁ := by
  have : IsAffineHom (galoisNormSrc π σZ D) := isAffineHom_galoisNormSrc π σZ D
  have : IsIntegralHom (galoisToBase π σZ D) := inferInstance
  let g : galoisScheme π σZ D ⟶ Z := galoisToBase π σZ D ≫ (σZ (p₁ * p₂).1.2).asIso.inv
  have : IsIntegralHom g := MorphismProperty.comp_mem @IsIntegralHom _ _ inferInstance inferInstance
  have : IsAffineHom g := inferInstance
  refine Scheme.Hom.normalization.hom_ext (galoisNormSrc π σZ D)
    (galoisActHom π σZ D (p₁ * p₂)) (galoisActHom π σZ D p₂ ≫ galoisActHom π σZ D p₁) g ?_ ?_ ?_
  · rw [galoisActHom, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc,
      galoisActHom, Scheme.Hom.toNormalization_normalizationDesc, Category.assoc,
      galoisActHom, Scheme.Hom.toNormalization_normalizationDesc, ← Category.assoc, ← Spec.map_comp]
    have hcomp : CommRingCat.ofHom p₁.1.1.symm.toRingHom ≫ CommRingCat.ofHom p₂.1.1.symm.toRingHom =
        CommRingCat.ofHom (p₁ * p₂).1.1.symm.toRingHom :=
      CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl)
    rw [hcomp]
  · exact Scheme.Hom.normalizationDesc_comp _ _ _ _
  · dsimp only [g]
    rw [Category.assoc, ← Category.assoc (galoisActHom π σZ D p₁), galoisActHom_toBase π σZ D p₁,
      ← Category.assoc, ← Category.assoc, galoisActHom_toBase π σZ D p₂, Category.assoc, Category.assoc,
      ← Category.assoc (σZ p₂.1.2).asIso.hom,
      show (σZ p₂.1.2).asIso.hom ≫ (σZ p₁.1.2).asIso.hom = (σZ (p₁ * p₂).1.2).asIso.hom by
        change _ = (σZ (p₁.1.2 * p₂.1.2)).asIso.hom; rw [map_mul]; rfl,
      Iso.hom_inv_id, Category.comp_id]

/-- Full arithmetic-geometric `FullGaloisGroup`-action on `galoisScheme`. -/
def galoisAct (D : GaloisClosureFieldData π σZ) :
    FullGaloisGroup π σZ D →* Aut (galoisScheme π σZ D) where
  toFun p :=
    ⟨{ hom := galoisActHom π σZ D p
       inv := galoisActHom π σZ D p⁻¹
       hom_inv_id := by rw [← galoisActHom_mul, inv_mul_cancel, galoisActHom_one]
       inv_hom_id := by rw [← galoisActHom_mul, mul_inv_cancel, galoisActHom_one] }⟩
  map_one' := Aut.ext <| Iso.ext <| galoisActHom_one π σZ D
  map_mul' p₁ p₂ := Aut.ext <| Iso.ext <| galoisActHom_mul π σZ D p₁ p₂

end GenericGaloisClosure

end Lib.HilbertModularForms.Silliman.ConstTerm
