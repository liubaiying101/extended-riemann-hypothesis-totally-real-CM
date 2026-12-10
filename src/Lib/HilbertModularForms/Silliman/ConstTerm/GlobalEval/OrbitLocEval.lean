module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TwistedFieldDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Local `K(V) ⊗ OrbitEcyc` Evaluation Rings (`GlobalEval/OrbitLocEval`)

For any affine open `U_V ⊆ orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)` and `τ : HilbertHalfSpace F` landing
in `U_V`, defines the localization `OrbitK1LocRing` at `{r | ofSection r (ptV τ) ≠ 0}`, its
injective `M.KGlob`-algebra inclusion `orbitK1LocTensorIncl` into `OrbitCompositumRing`, and its
complex evaluation `orbitK1LocTensorEval →ₐ[M.KGlob] ℂ`, with clear-denominator extraction and
matching with `orbitCompositumEvalC` at `orbitTwistedTau`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section LocalCompositumEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-- Shorthand for `orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)`. -/
abbrev orbitK1μ : Scheme.{0} := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)

/-- Shorthand for the complex point `Spec ℂ ⟶ orbitK1μ M 𝔫 c₀` at `τ`. -/
abbrev orbitK1Pt (τ : HilbertHalfSpace F) : Spec (.of ℂ) ⟶ orbitK1μ M 𝔫 c₀ :=
  ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ).left

/-- Multiplicative submonoid of sections on `U_V` nonvanishing at `orbitK1Pt M 𝔫 c₀ τ`. -/
def orbitK1NonzeroSubmonoid (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    Submonoid Γ(orbitK1μ M 𝔫 c₀, U_V) where
  carrier := {r | PointFn.ofSection r (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0}
  one_mem' := by simp [ofSection_eq hτV]
  mul_mem' {a b} ha hb := by
    change PointFn.ofSection (a * b) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0
    rw [ofSection_eq hτV, map_mul, ← ofSection_eq hτV, ← ofSection_eq hτV]
    exact mul_ne_zero ha hb

lemma orbitK1NonzeroSubmonoid_le_nonZeroDivisors (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV ≤ nonZeroDivisors Γ(orbitK1μ M 𝔫 c₀, U_V) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  intro r hr
  refine mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hr ?_
  rw [h0, ofSection_eq hτV, map_zero]

/-- Localization of `Γ(V, U_V)` at sections nonvanishing at `τ`. -/
abbrev OrbitK1LocRing (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) : Type :=
  Localization (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV)

/-- Ring map `M.OGlob →+* Γ(V, U_V)` via `orbitK1Base`. -/
def orbitK1BaseSecHom (U_V : (orbitK1μ M 𝔫 c₀).Opens) :
    M.OGlob →+* Γ(orbitK1μ M 𝔫 c₀, U_V) :=
  ((Scheme.ΓSpecIso (.of M.OGlob)).inv ≫
    (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top).hom

lemma ofSection_orbitK1BaseSecHom (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) (r : M.OGlob) :
    PointFn.ofSection (orbitK1BaseSecHom M 𝔫 c₀ U_V r) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) = M.ιO r := by
  have h1 := PointFn.ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ)
    (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)) (W := U_V) (U := ⊤) le_top
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv r) hτV
  dsimp only [orbitK1BaseSecHom]
  change PointFn.ofSection ((orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top
    ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)) (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) = M.ιO r
  rw [h1]
  have hw : orbitK1Pt M 𝔫 c₀ τ ≫ orbitK1Base M 𝔫 c₀ (muLine P 𝔫) =
      Spec.map (CommRingCat.ofHom M.ιO) :=
    Over.w ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ)
  rw [hw]
  exact PointFn.ofSection_ΓSpecIso_inv (CommRingCat.ofHom M.ιO) r

lemma germToFunctionField_orbitK1BaseSecHom (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    [Nonempty U_V] (r : M.OGlob) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    (orbitK1μ M 𝔫 c₀).germToFunctionField U_V (orbitK1BaseSecHom M 𝔫 c₀ U_V r) =
      orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) (algebraMap M.OGlob M.KGlob r) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  rw [orbitK1ConstHom, schemeConstFieldHom_algebraMap]
  dsimp only [orbitK1BaseSecHom, schemeConstRingHom]
  have hη : genericPoint (orbitK1μ M 𝔫 c₀) ∈ U_V :=
    TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V
  have htop : (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appLE ⊤ U_V le_top ≫
      (orbitK1μ M 𝔫 c₀).germToFunctionField U_V =
      (orbitK1Base M 𝔫 c₀ (muLine P 𝔫)).appTop ≫ (orbitK1μ M 𝔫 c₀).germToFunctionField ⊤ := by
    dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]
    rw [Category.assoc, Scheme.germToFunctionField, Scheme.germToFunctionField,
      (orbitK1μ M 𝔫 c₀).presheaf.germ_res]
    rfl
  exact ConcreteCategory.congr_hom htop ((Scheme.ΓSpecIso (.of M.OGlob)).inv r)

/-- Canonical `M.KGlob`-algebra structure on `OrbitK1LocRing`. -/
@[instance_reducible]
def orbitK1LocKGlobAlg (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  let f : M.OGlob →+* OrbitK1LocRing M 𝔫 c₀ U_V τ hτV :=
    (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV)).comp
      (orbitK1BaseSecHom M 𝔫 c₀ U_V)
  (IsLocalization.lift (M := nonZeroDivisors M.OGlob) (g := f) fun y ↦ by
    have hmem : orbitK1BaseSecHom M 𝔫 c₀ U_V y.1 ∈ orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV := by
      change PointFn.ofSection _ (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0
      rw [ofSection_orbitK1BaseSecHom M 𝔫 c₀ U_V τ hτV y.1]
      exact (map_ne_zero_iff M.ιO M.hιO).mpr (nonZeroDivisors.ne_zero y.2)
    exact IsLocalization.map_units (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) ⟨_, hmem⟩).toAlgebra

/-- Injective `M.KGlob`-algebra hom `OrbitK1LocRing →ₐ[M.KGlob] K(V)`. -/
def orbitK1LocToFuncField (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
    letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
      orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    OrbitK1LocRing M 𝔫 c₀ U_V τ hτV →ₐ[M.KGlob] (orbitK1μ M 𝔫 c₀).functionField :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
  haveI : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U_V hU_V
  let g : OrbitK1LocRing M 𝔫 c₀ U_V τ hτV →+* (orbitK1μ M 𝔫 c₀).functionField :=
    IsLocalization.lift (M := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV)
      (g := ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom) fun y ↦
      IsLocalization.map_units (orbitK1μ M 𝔫 c₀).functionField
        ⟨y.1, orbitK1NonzeroSubmonoid_le_nonZeroDivisors M 𝔫 c₀ U_V τ hτV y.2⟩
  { toRingHom := g
    commutes' := fun k ↦ by
      have heq : g.comp (algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV)) =
          orbitK1ConstHom M 𝔫 c₀ (muLine P 𝔫) := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors M.OGlob) ?_
        ext r
        change g (IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)) = _
        rw [IsLocalization.lift_eq]
        change g (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV)
          (orbitK1BaseSecHom M 𝔫 c₀ U_V r)) = _
        rw [IsLocalization.lift_eq]
        exact germToFunctionField_orbitK1BaseSecHom M 𝔫 c₀ U_V r
      exact RingHom.congr_fun heq k }

lemma orbitK1LocToFuncField_algebraMap (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V)
    (a : Γ(orbitK1μ M 𝔫 c₀, U_V)) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV
        (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) a) =
      ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom a :=
  IsLocalization.lift_eq _ a

lemma orbitK1LocToFuncField_injective (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    Function.Injective (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField :=
    functionField_isFractionRing_of_isAffineOpen _ U_V hU_V
  have hinj : Function.Injective ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom :=
    IsFractionRing.injective Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField
  let Ff := orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV
  intro x y hxy
  obtain ⟨⟨a₁, s₁⟩, rfl⟩ := IsLocalization.mk'_surjective
    (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV) x
  obtain ⟨⟨a₂, s₂⟩, rfl⟩ := IsLocalization.mk'_surjective
    (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV) y
  have h1 : ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom s₁.1 *
      Ff (IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) a₁ s₁) =
      ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom a₁ := by
    rw [← orbitK1LocToFuncField_algebraMap M 𝔫 c₀ U_V hU_V τ hτV s₁.1, ← map_mul,
      IsLocalization.mk'_spec', orbitK1LocToFuncField_algebraMap]
  have h2 : ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom s₂.1 *
      Ff (IsLocalization.mk' (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) a₂ s₂) =
      ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom a₂ := by
    rw [← orbitK1LocToFuncField_algebraMap M 𝔫 c₀ U_V hU_V τ hτV s₂.1, ← map_mul,
      IsLocalization.mk'_spec', orbitK1LocToFuncField_algebraMap]
  have heq : ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom (s₂.1 * a₁) =
      ((orbitK1μ M 𝔫 c₀).germToFunctionField U_V).hom (s₁.1 * a₂) := by
    rw [map_mul, map_mul, ← h1, ← h2]
    change _ * (_ * Ff _) = _ * (_ * Ff _)
    rw [hxy]; ring
  exact IsLocalization.mk'_eq_iff_eq.mpr (congrArg (algebraMap _ _) (hinj heq))

/-- Injective `M.KGlob`-algebra hom `OrbitK1LocRing ⊗[M.KGlob] OrbitEcyc →ₐ OrbitCompositumRing`. -/
def orbitK1LocTensorIncl (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
      orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    OrbitK1LocRing M 𝔫 c₀ U_V τ hτV ⊗[M.KGlob] OrbitEcyc M 𝔫 →ₐ[M.KGlob]
      OrbitCompositumRing M 𝔫 c₀ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
  Algebra.TensorProduct.map (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV) (AlgHom.id M.KGlob _)

lemma orbitK1LocTensorIncl_injective (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    Function.Injective (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ hτV) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
  exact Module.Flat.rTensor_preserves_injective_linearMap
    (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ hτV).toLinearMap
    (orbitK1LocToFuncField_injective M 𝔫 c₀ U_V hU_V τ hτV)

/-- Complex evaluation `OrbitK1LocRing →ₐ[M.KGlob] ℂ` at `τ`. -/
def orbitK1LocEval (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
      orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    letI : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
    OrbitK1LocRing M 𝔫 c₀ U_V τ hτV →ₐ[M.KGlob] ℂ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
  letI : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let ev : OrbitK1LocRing M 𝔫 c₀ U_V τ hτV →+* ℂ :=
    IsLocalization.lift (M := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ hτV)
      (g := evalAtComplexPoint (orbitK1Pt M 𝔫 c₀ τ) hτV) fun y ↦ Ne.isUnit y.2
  { toRingHom := ev
    commutes' := fun k ↦ by
      have heq : ev.comp (algebraMap M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV)) =
          orbitKGlobToComplex M := by
        refine IsLocalization.ringHom_ext (nonZeroDivisors M.OGlob) ?_
        ext r
        change ev (IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)) =
          IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)
        rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
        change ev (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV)
          (orbitK1BaseSecHom M 𝔫 c₀ U_V r)) = M.ιO r
        rw [IsLocalization.lift_eq]
        exact ofSection_orbitK1BaseSecHom M 𝔫 c₀ U_V τ hτV r
      exact RingHom.congr_fun heq k }

lemma orbitK1LocEval_algebraMap (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V)
    (a : Γ(orbitK1μ M 𝔫 c₀, U_V)) :
    orbitK1LocEval M 𝔫 c₀ U_V τ hτV
        (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) a) =
      PointFn.ofSection a (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) :=
  IsLocalization.lift_eq _ a

/-- Complex evaluation `OrbitK1LocRing ⊗[M.KGlob] OrbitEcyc →ₐ[M.KGlob] ℂ` at `τ`. -/
def orbitK1LocTensorEval (U_V : (orbitK1μ M 𝔫 c₀).Opens)
    (τ : HilbertHalfSpace F) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V) :
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
    letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) :=
      orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
    letI : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
    OrbitK1LocRing M 𝔫 c₀ U_V τ hτV ⊗[M.KGlob] OrbitEcyc M 𝔫 →ₐ[M.KGlob] ℂ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ hτV) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ hτV
  letI : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let fR : OrbitEcyc M 𝔫 →ₐ[M.KGlob] ℂ :=
    { toRingHom := orbitEcycToComplex M 𝔫
      commutes' := fun k ↦ RingHom.congr_fun (orbitEcycToComplex_comp_kGlobToOrbitEcyc M 𝔫) k }
  Algebra.TensorProduct.lift (orbitK1LocEval M 𝔫 c₀ U_V τ hτV) fR fun _ _ ↦ Commute.all _ _

lemma orbitK1LocTensorEval_at_tau (U_V : (orbitK1μ M 𝔫 c₀).Opens) [Nonempty U_V]
    (hU_V : IsAffineOpen U_V) (hτV : LandsIn (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) U_V)
    (x : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV
      OrbitK1LocRing M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV ⊗[M.KGlob] OrbitEcyc M 𝔫) :
    orbitK1LocTensorEval M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV x =
      orbitCompositumEvalC M 𝔫 c₀
        (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V (orbitTwistedTau M 𝔫 c₀) hτV x) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV) :=
    orbitK1LocKGlobAlg M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  induction x using TensorProduct.inductionOn with
  | add a b iha ihb => rw [map_add, map_add, map_add, iha, ihb]
  | tmul a e =>
    rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul, orbitK1LocTensorIncl,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, orbitCompositumEvalC_tmul]
    congr 1
    have hev : (orbitK1LocEval M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV).toRingHom =
        (genericPtFieldMap (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
          (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)).hom.comp
          (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V (orbitTwistedTau M 𝔫 c₀) hτV).toRingHom := by
      refine IsLocalization.ringHom_ext
        (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV) ?_
      ext s
      change orbitK1LocEval M 𝔫 c₀ U_V (orbitTwistedTau M 𝔫 c₀) hτV
          (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) _ s) =
        genericPtFieldMap (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
          (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)
          (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V (orbitTwistedTau M 𝔫 c₀) hτV
            (algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) _ s))
      rw [orbitK1LocEval_algebraMap, orbitK1LocToFuncField_algebraMap]
      exact ofSection_eq_genericPtFieldMap (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀) hτV s
    exact RingHom.congr_fun hev a

end LocalCompositumEval

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
