module

public import Lib.HilbertModularForms.Silliman.ConstTerm.LevelCoverUnr
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitFunctionFieldFinite
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGaloisSubgroup
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Colimits
import TauCeti.AlgebraicGeometry.Morphisms.Thickening

/-!
# Exact Arithmetic-Geometric `MuNGlobalCover` and `O_unr` Base Change

Instantiates `RMOrbitGaloisClosure` + `RMOrbitGaloisSubgroup` on `(Z_{c₀}, U'_{c₀}, OrbitG0)` over
`Spec M.OGlob` to produce:
1. `orbitGaloisScheme`, `orbitGaloisToBase`, `orbitGaloisToProj`, `orbitGaloisAct`.
2. `OrbitExactK1Data M 𝔫 c₀`: per-orbit exact `K₁`-subfield + `diamondStab 𝔫`-action inside the
   Galois closure `L_{c₀}` (whose `FixGaloisSubgroup`-fixed field is literally `K₁`, killing
   `ζ_{p^e}` when `p ∣ 𝔫`).
3. `mkExactMuNGlobalCover M 𝔫 KD : MuNGlobalCover M 𝔫`: exact global cover over `Spec M.OGlob`.
4. `mkS7LevelCoverInputOfGlobalCover U C : S7LevelCoverInput p F 𝔫`: base-changes any global
   `C : MuNGlobalCover U.G 𝔫` along `U.S.toUnr` to `Spec U.S.OUnr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Orbit Galois Cover Over `Spec M.OGlob` -/

section OrbitGaloisInst

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Concrete Galois closure field data for `(Z_{c₀}, U'_{c₀}, OrbitG0)` over `Spec M.OGlob`. -/
def orbitGaloisFieldData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    GaloisClosureFieldData (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  mkGaloisClosureFieldData (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (finiteDimensional_orbitTorsion_functionField M 𝔫 c₀)

/-- Normalized Galois closure scheme `Y''_{c₀, glob} := Normalization(Z_{c₀} in L_{c₀})`. -/
abbrev orbitGaloisScheme (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Scheme.{0} :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  galoisScheme (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀)

/-- Finite normalization morphism `Y''_{c₀, glob} ⟶ Z_{c₀}`. -/
abbrev orbitGaloisToBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitGaloisScheme M 𝔫 c₀ ⟶ orbitBaseScheme M 𝔫 c₀ :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  galoisToBase (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀)

/-- Structure morphism `Y''_{c₀, glob} ⟶ Spec M.OGlob`. -/
def orbitGaloisBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : orbitGaloisScheme M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  orbitGaloisToBase M 𝔫 c₀ ≫ orbitBaseBase M 𝔫 c₀

/-- Finite projective morphism `Y''_{c₀, glob} ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]`. -/
def orbitGaloisToProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    orbitGaloisScheme M 𝔫 c₀ ⟶
      Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  orbitGaloisToBase M 𝔫 c₀ ≫ orbitBaseProjMap M 𝔫 c₀

theorem isNormalScheme_orbitGaloisScheme (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsNormalScheme (orbitGaloisScheme M 𝔫 c₀) := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  exact isNormalScheme_galoisScheme _ _ _

theorem isFinite_orbitGaloisToBase (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsFinite (orbitGaloisToBase M 𝔫 c₀) := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have : IsProper (orbitBaseBase M 𝔫 c₀) := isProper_orbitBaseBase M 𝔫 c₀
  have : LocallyOfFiniteType (orbitBaseBase M 𝔫 c₀) := inferInstance
  exact isFinite_galoisToBase _ _ (orbitBaseBase M 𝔫 c₀) _

theorem isFinite_orbitGaloisToProj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsFinite (orbitGaloisToProj M 𝔫 c₀) := by
  have : IsFinite (orbitGaloisToBase M 𝔫 c₀) := isFinite_orbitGaloisToBase M 𝔫 c₀
  have : IsClosedImmersion (orbitBaseProjMap M 𝔫 c₀) := isClosedImmersion_orbitBaseProjMap M 𝔫 c₀
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

/-- Full arithmetic-geometric Galois group acting on `Y''_{c₀, glob}` over `Spec M.OGlob`. -/
abbrev OrbitFullGaloisGroup (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  FullGaloisGroup (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀)

/-- Full arithmetic-geometric `OrbitFullGaloisGroup`-action on `Y''_{c₀, glob}` over `Spec M.OGlob`. -/
def orbitGaloisAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitFullGaloisGroup M 𝔫 c₀ →* Aut (orbitGaloisScheme M 𝔫 c₀) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  galoisAct (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀) (orbitGaloisFieldData M 𝔫 c₀)

theorem orbitGaloisAct_over (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (p : OrbitFullGaloisGroup M 𝔫 c₀) :
    (orbitGaloisAct M 𝔫 c₀ p).asIso.hom ≫ orbitGaloisBase M 𝔫 c₀ = orbitGaloisBase M 𝔫 c₀ := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  change galoisActHom _ _ _ p ≫ orbitGaloisToBase M 𝔫 c₀ ≫ orbitBaseBase M 𝔫 c₀ = _
  rw [← Category.assoc, galoisActHom_toBase, Category.assoc, orbitBaseAct_over]; rfl

end OrbitGaloisInst

/-! ### 2. Exact `MuNGlobalCover` Assembly & `O_unr` Base Change -/

section ExactMuNGlobalCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Per-orbit exact `K₁`-subfield + `diamondStab 𝔫`-action data inside the Galois closure `L_{c₀}`. -/
structure OrbitExactK1Data (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Type 1 where
  K₁ :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    IntermediateField (SchemeFixedField (orbitBaseAct M 𝔫 c₀)) (orbitGaloisFieldData M 𝔫 c₀).L
  ρK₁ :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
    letI := isDominant_orbitTorsionToBase M 𝔫 c₀
    diamondStab 𝔫 →* (K₁ ≃ₐ[SchemeFixedField (orbitBaseAct M 𝔫 c₀)] K₁)

/-- Per-orbit equal-weight finite projective map `orbitGaloisScheme ⟶ Proj M.OGlob[X_σ]`. -/
def orbitGaloisToGlobalProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) :
    orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o) ⟶
      Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) :=
  letI : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  orbitGaloisToProj M 𝔫 (orbitBaseClass 𝔫 o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o

theorem isFinite_orbitGaloisToGlobalProj (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    IsFinite (orbitGaloisToGlobalProj M 𝔫 o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  have : IsFinite (orbitGaloisToProj M 𝔫 (orbitBaseClass 𝔫 o)) :=
    isFinite_orbitGaloisToProj M 𝔫 (orbitBaseClass 𝔫 o)
  have : IsClosedImmersion (segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o))
      (orbitSegreMult M 𝔫 o)) :=
    isClosedImmersion_segreDiagPow M.OGlob _ (orbitSegreMult_pos M 𝔫 o)
  have : IsClosedImmersion (projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o) :=
    isClosedImmersion_projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o
  change IsFinite (orbitGaloisToProj M 𝔫 (orbitBaseClass 𝔫 o) ≫
    segreDiagPow M.OGlob (OrbitBaseSegreCoord M 𝔫 (orbitBaseClass 𝔫 o)) (orbitSegreMult M 𝔫 o) ≫
    projSigmaCoordIncl M.OGlob (OrbitGlobalFactorCoord M 𝔫) o)
  infer_instance

theorem orbitGaloisToGlobalProj_toSpecCoeff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    orbitGaloisToGlobalProj M 𝔫 o ≫
        Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) =
      orbitGaloisBase M 𝔫 (orbitBaseClass 𝔫 o) := by
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  dsimp only [orbitGaloisToGlobalProj]
  rw [Category.assoc, Category.assoc, projSigmaCoordIncl_toSpecCoeff, segreDiagPow_toSpecCoeff]
  dsimp only [orbitGaloisToProj, orbitGaloisBase]
  rw [Category.assoc, orbitBaseProjMap_toSpecCoeff]

/-- Per-orbit Borel Galois group over `Spec M.OGlob` (top-level `def` for diamond-free `Fintype`). -/
def OrbitBorelGroup (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) : Type :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  BorelGaloisGroup (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀) K.K₁ K.ρK₁

instance instGroup_orbitBorelGroup (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) :
    Group (OrbitBorelGroup M 𝔫 c₀ K) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  inferInstanceAs (Group (BorelGaloisGroup (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀) K.K₁ K.ρK₁))

instance instFinite_orbitBorelGroup (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) :
    Finite (OrbitBorelGroup M 𝔫 c₀ K) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  inferInstanceAs (Finite (BorelGaloisGroup (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀) K.K₁ K.ρK₁))

/-- Per-orbit projection `OrbitBorelGroup ↠ diamondStab 𝔫`. -/
def orbitBorelProj (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) :
    OrbitBorelGroup M 𝔫 c₀ K →* diamondStab 𝔫 :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  borelGaloisProj (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀) K.K₁ K.ρK₁

theorem orbitBorelProj_surjective (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) :
    Function.Surjective (orbitBorelProj M 𝔫 c₀ K) := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  exact borelGaloisProj_surjective _ _ _ _ _

/-- Per-orbit scheme automorphism action of `OrbitBorelGroup` on `orbitGaloisScheme`. -/
def orbitBorelAct (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) :
    OrbitBorelGroup M 𝔫 c₀ K →* Aut (orbitGaloisScheme M 𝔫 c₀) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitTorsionScheme M 𝔫 c₀
  letI := isDominant_orbitTorsionToBase M 𝔫 c₀
  borelGaloisAct (orbitTorsionToBase M 𝔫 c₀).left (orbitBaseAct M 𝔫 c₀)
    (orbitGaloisFieldData M 𝔫 c₀) K.K₁ K.ρK₁

theorem orbitBorelAct_over (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (K : OrbitExactK1Data M 𝔫 c₀) (g : OrbitBorelGroup M 𝔫 c₀ K) :
    (orbitBorelAct M 𝔫 c₀ K g).asIso.hom ≫ orbitGaloisBase M 𝔫 c₀ = orbitGaloisBase M 𝔫 c₀ := by
  let := isIntegral_orbitBaseScheme M 𝔫 c₀
  let := isIntegral_orbitTorsionScheme M 𝔫 c₀
  let := isDominant_orbitTorsionToBase M 𝔫 c₀
  exact orbitGaloisAct_over M 𝔫 c₀ (borelGaloisToFull _ _ _ _ _ g)

/-- Exact `MuNGlobalCover M 𝔫` over `Spec M.OGlob` assembled from per-orbit `OrbitExactK1Data`
(whose `H₁`-fixed field on every component `(o, q)` is literally `(KD o).K₁`, eliminating `ζ_{p^e}`!). -/
def mkExactMuNGlobalCover (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (KD : ∀ o : OrbitIndex 𝔫, OrbitExactK1Data M 𝔫 (orbitBaseClass 𝔫 o)) :
    MuNGlobalCover M 𝔫 := by
  classical
  letI : Fintype (OrbitIndex 𝔫) := Fintype.ofFinite _
  letI : Fintype (NarrowRayClassGroup 𝔫) := Fintype.ofFinite _
  letI : ∀ o : OrbitIndex 𝔫, Fintype (OrbitBorelGroup M 𝔫 (orbitBaseClass 𝔫 o) (KD o)) :=
    fun _ ↦ Fintype.ofFinite _
  letI : Fintype (MuNGlobalCoord M 𝔫) := Fintype.ofFinite _
  let proj_o : ∀ o : OrbitIndex 𝔫,
      TwistedWreathExt (orbitBorelProj M 𝔫 (orbitBaseClass 𝔫 o) (KD o)) →*
        NarrowRayClassGroup 𝔫 :=
    fun o ↦ TwistedWreathExt.proj (orbitBorelProj M 𝔫 (orbitBaseClass 𝔫 o) (KD o))
  let G := OrbitFiberProd proj_o
  let o₀ : OrbitIndex 𝔫 := QuotientGroup.mk 1
  let H₁ : Subgroup G := (OrbitFiberProd.proj proj_o o₀).ker
  let eDia : G ⧸ H₁ ≃* NarrowRayClassGroup 𝔫 :=
    OrbitFiberProd.quotKerEquiv proj_o o₀ fun o ↦
      TwistedWreathExt.proj_surjective (orbitBorelProj_surjective M 𝔫 (orbitBaseClass 𝔫 o) (KD o))
  let Y_o : OrbitIndex 𝔫 → Scheme.{0} := fun o ↦
    ∐ fun _ : OrbitQ 𝔫 ↦ orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)
  haveI hnorm_o : ∀ o, IsNormalScheme (Y_o o) := fun o ↦
    @isNormalScheme_sigma _ _ fun _ ↦ isNormalScheme_orbitGaloisScheme M 𝔫 (orbitBaseClass 𝔫 o)
  let Y' : Scheme.{0} := ∐ Y_o
  haveI hnorm : IsNormalScheme Y' := isNormalScheme_sigma Y_o
  haveI hred : IsReduced Y' := inferInstance
  let s_o : ∀ o, Y_o o ⟶ Spec (.of M.OGlob) := fun o ↦
    Sigma.desc fun _ ↦ orbitGaloisBase M 𝔫 (orbitBaseClass 𝔫 o)
  let sY' : Y' ⟶ Spec (.of M.OGlob) := Sigma.desc s_o
  let f_o : ∀ o, Y_o o ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) := fun o ↦
    Sigma.desc fun _ ↦ orbitGaloisToGlobalProj M 𝔫 o
  have hfin_o : ∀ o, IsFinite (f_o o) := fun o ↦
    TauCeti.IsFinite.sigmaDesc fun _ ↦ isFinite_orbitGaloisToGlobalProj M 𝔫 o
  let f_theta : Y' ⟶ Proj (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) := Sigma.desc f_o
  haveI hfin : IsFinite f_theta := TauCeti.IsFinite.sigmaDesc hfin_o
  have hf_over : f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob) = sY' := by
    apply Sigma.hom_ext; intro o
    dsimp only [f_theta, sY', f_o, s_o]
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app]
    apply Sigma.hom_ext; intro q
    rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, colimit.ι_desc, Cofan.mk_ι_app,
      orbitGaloisToGlobalProj_toSpecCoeff]
  haveI hprop_proj : IsProper (Proj.toSpecCoeff (homogeneousSubmodule (MuNGlobalCoord M 𝔫) M.OGlob)) :=
    isProper_proj_toSpecCoeff M.OGlob (MuNGlobalCoord M 𝔫)
  haveI hprop_sY' : IsProper sY' := by
    rw [← hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  haveI hlft_sY' : LocallyOfFiniteType sY' := inferInstance
  let twAct : ∀ o : OrbitIndex 𝔫,
      TwistedWreathExt (orbitBorelProj M 𝔫 (orbitBaseClass 𝔫 o) (KD o)) →* Aut (Y_o o) :=
    fun o ↦ twistedWreathCoprodAction (orbitBorelAct M 𝔫 (orbitBaseClass 𝔫 o) (KD o))
  let σY' : G →* Aut Y' := orbitFiberProdCoprodAction (p := proj_o) twAct
  have hσY'_over : ∀ g : G, (σY' g).asIso.hom ≫ sY' = sY' :=
    orbitFiberProdCoprodAction_over s_o twAct fun o x ↦
      twistedWreathCoprodAction_over _ _ (orbitBorelAct_over M 𝔫 (orbitBaseClass 𝔫 o) (KD o)) x
  exact
    { G := G
      H₁ := H₁
      eDia := eDia
      σ := MuNGlobalCoord M 𝔫
      Y' := Y'
      sY' := sY'
      σY' := σY'
      hσY'_over := hσY'_over
      f_theta := f_theta
      hf_over := hf_over }

/-- Base-changes ANY global cover `C : MuNGlobalCover U.G 𝔫` along `U.S.toUnr` to produce an
`S7LevelCoverInput p F 𝔫` over `U.S.OUnr`. -/
def mkS7LevelCoverInputOfGlobalCover (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (C : MuNGlobalCover U.G 𝔫) : S7LevelCoverInput p F 𝔫 := by
  let M := U.G
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsDedekindDomain M.OGlob := M.isDedekindDomain_OGlob
  letI : CharZero M.OGlob := M.charZero_OGlob
  letI : Algebra M.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  haveI : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  let gUnr : Spec (.of U.S.OUnr) ⟶ Spec (.of M.OGlob) :=
    Spec.map (CommRingCat.ofHom (algebraMap M.OGlob U.S.OUnr))
  let Y'_unr : Scheme.{0} := pullback C.sY' gUnr
  haveI hnorm : IsNormalScheme Y'_unr :=
    isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot C.sY'
  haveI hred : IsReduced Y'_unr := inferInstance
  let sY'_unr : Y'_unr ⟶ Spec (.of U.S.OUnr) := pullback.snd C.sY' gUnr
  let σY'_unr : C.G →* Aut Y'_unr := pullbackAutAction (sX := C.sY') gUnr C.σY' C.hσY'_over
  have hσY'_unr_over : ∀ g : C.G, (σY'_unr g).asIso.hom ≫ sY'_unr = sY'_unr :=
    pullbackAutAction_over (sX := C.sY') gUnr C.σY' C.hσY'_over
  let m : Y'_unr ⟶ pullback (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr :=
    pullback.map C.sY' gUnr (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr
      C.f_theta (𝟙 _) (𝟙 _) (by rw [Category.comp_id, C.hf_over]) (by simp)
  have hpb : IsPullback (pullback.fst C.sY' gUnr) m C.f_theta
      (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr) := by
    have hcomm : pullback.fst C.sY' gUnr ≫ C.f_theta =
        m ≫ pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr := by
      dsimp only [m]; rw [pullback.lift_fst]
    have houter : IsPullback (pullback.fst C.sY' gUnr)
        (m ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr)
        (C.f_theta ≫ Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr := by
      have hm_snd : m ≫ pullback.snd (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr =
          pullback.snd C.sY' gUnr := by
        dsimp only [m]; rw [pullback.lift_snd, Category.comp_id]
      rw [hm_snd, C.hf_over]
      exact IsPullback.of_hasPullback C.sY' gUnr
    exact IsPullback.of_bot houter hcomm
      (IsPullback.of_hasPullback (Proj.toSpecCoeff (homogeneousSubmodule C.σ M.OGlob)) gUnr)
  haveI hm_fin : IsFinite m := MorphismProperty.of_isPullback hpb inferInstance
  let eP := projMvPolyBaseChangeIso M.OGlob U.S.OUnr C.σ
  let f_theta_unr : Y'_unr ⟶ Proj (homogeneousSubmodule C.σ U.S.OUnr) := m ≫ eP.hom
  haveI hf_fin : IsFinite f_theta_unr :=
    MorphismProperty.comp_mem @IsFinite _ _ hm_fin inferInstance
  have hf_over : f_theta_unr ≫ Proj.toSpecCoeff (homogeneousSubmodule C.σ U.S.OUnr) = sY'_unr := by
    dsimp only [f_theta_unr, eP, m, sY'_unr]
    rw [Category.assoc, projMvPolyBaseChangeIso_hom_toSpecCoeff, pullback.lift_snd, Category.comp_id]
  exact
    { E := U.E
      G := C.G
      H₁ := C.H₁
      eDia := C.eDia
      σ := C.σ
      Y' := Y'_unr
      sY' := sY'_unr
      σY' := σY'_unr
      hσY'_over := hσY'_unr_over
      f_theta := f_theta_unr
      instFiniteF := hf_fin
      hf_over := hf_over }

end ExactMuNGlobalCover

end Lib.HilbertModularForms.Silliman.ConstTerm
