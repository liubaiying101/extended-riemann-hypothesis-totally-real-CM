module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ComplexFunctionFieldEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1Act
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitFunctionFieldFinite
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Finite-Dimensionality of `K(U'_{c₀, T}) / K(Z_{c₀})`

1. `orbitK1Restrict : U'_{c₀} ⟶ U'_{c₀, T}`: the dominant forgetful map from the full torsion closure
   (projection onto the factors indexed by `T`), with `orbitK1Restrict_toBase`:
   `orbitK1Restrict ≫ orbitK1ToBase = orbitTorsionToBase`.
2. `finiteDimensional_orbitK1_functionField`: `K(U'_{c₀, T})` is finite-dimensional over `K(Z_{c₀})`,
   deduced from `finiteDimensional_orbitTorsion_functionField` (full torsion) through the
   `K(Z_{c₀})`-linear field embedding `K(U'_{c₀, T}) ↪ K(U'_{c₀})`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField NumberField.InfinitePlace Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  New New.PointFn New.Variety
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

universe u

/-- Congruence for `dominantFunctionFieldMap` along morphism equality. -/
lemma dominantFunctionFieldMap_congr' {X Y : Scheme.{u}} [IrreducibleSpace X]
    [IrreducibleSpace Y] {f g : X ⟶ Y} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

section OrbitK1FunctionField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem exists_orbitK1Restrict (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    ∃ r : (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitK1Closure M 𝔫 c₀ T).scheme,
      (∀ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, r ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j) =
        (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)) ∧
      (∀ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : ↥(T (orbitClass 𝔫 c₀ j.2))),
        r ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨j, t⟩) =
          (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t.1⟩)) ∧
      ∀ τ : HilbertHalfSpace F,
        (orbitTorsionClosure M 𝔫 c₀).point τ ≫ r = (orbitK1Closure M 𝔫 c₀ T).point τ := by
  let f : (k : OrbitK1Idx M 𝔫 c₀ T) →
      ((orbitTorsionClosure M 𝔫 c₀).scheme ⟶ orbitK1Target M 𝔫 c₀ T k)
    | Sum.inl j => (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j)
    | Sum.inr ⟨j, t⟩ => (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t.1⟩)
  obtain ⟨r, hr, hpt⟩ := (orbitK1Closure M 𝔫 c₀ T).exists_lift id f fun τ k ↦ by
    rcases k with j | ⟨j, t⟩
    · change (orbitTorsionClosure M 𝔫 c₀).point τ ≫
        (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j) = _
      rw [ReducedClosure.point_comp_proj]; rfl
    · change (orbitTorsionClosure M 𝔫 c₀).point τ ≫
        (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t.1⟩) = _
      rw [ReducedClosure.point_comp_proj]; rfl
  exact ⟨r, fun j ↦ hr (Sum.inl j), fun j t ↦ hr (Sum.inr ⟨j, t⟩), hpt⟩

/-- Forgetful map `U'_{c₀} ⟶ U'_{c₀, T}` over `Spec M.OGlob`. -/
def orbitK1Restrict (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    (orbitTorsionClosure M 𝔫 c₀).scheme ⟶ (orbitK1Closure M 𝔫 c₀ T).scheme :=
  (exists_orbitK1Restrict M 𝔫 c₀ T).choose

theorem orbitK1Restrict_proj_inl (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitK1Restrict M 𝔫 c₀ T ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inl j) =
      (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inl j) :=
  (exists_orbitK1Restrict M 𝔫 c₀ T).choose_spec.1 j

theorem orbitK1Restrict_proj_inr (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (t : ↥(T (orbitClass 𝔫 c₀ j.2))) :
    orbitK1Restrict M 𝔫 c₀ T ≫ (orbitK1Closure M 𝔫 c₀ T).proj (Sum.inr ⟨j, t⟩) =
      (orbitTorsionClosure M 𝔫 c₀).proj (Sum.inr ⟨j, t.1⟩) :=
  (exists_orbitK1Restrict M 𝔫 c₀ T).choose_spec.2.1 j t

theorem orbitK1Restrict_point (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) (τ : HilbertHalfSpace F) :
    (orbitTorsionClosure M 𝔫 c₀).point τ ≫ orbitK1Restrict M 𝔫 c₀ T =
      (orbitK1Closure M 𝔫 c₀ T).point τ :=
  (exists_orbitK1Restrict M 𝔫 c₀ T).choose_spec.2.2 τ

theorem isDominant_orbitK1Restrict (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    IsDominant (orbitK1Restrict M 𝔫 c₀ T).left := by
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (orbitK1Closure M 𝔫 c₀ T).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let pt : Spec (.of ℂ) := IsLocalRing.closedPoint ℂ
  exact ⟨((orbitTorsionClosure M 𝔫 c₀).point τ).left pt, by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, orbitK1Restrict_point]⟩

theorem orbitK1Restrict_toBase (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (T : TorsFam P 𝔫) :
    orbitK1Restrict M 𝔫 c₀ T ≫ orbitK1ToBase M 𝔫 c₀ T = orbitTorsionToBase M 𝔫 c₀ := by
  refine (orbitBaseClosure M 𝔫 c₀).hom_ext fun j ↦ Over.OverMorphism.ext ?_
  rw [Category.assoc, Over.comp_left, orbitK1ToBase_proj, orbitTorsionToBase_proj,
    ← Category.assoc, ← Over.comp_left, orbitK1Restrict_proj_inl]

/-- **`K(U'_{c₀, T}) / K(Z_{c₀})` is finite-dimensional** for every torsion family `T`. -/
theorem finiteDimensional_orbitK1_functionField
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (T : TorsFam P 𝔫) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) :=
      isIntegral_orbitBaseScheme M 𝔫 c₀
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) :=
      isIntegral_orbitK1Scheme M 𝔫 c₀ T
    letI : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := isDominant_orbitK1ToBase M 𝔫 c₀ T
    letI : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (orbitK1Scheme M 𝔫 c₀ T).functionField :=
      (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom.toAlgebra
    FiniteDimensional (orbitBaseScheme M 𝔫 c₀).functionField
      (orbitK1Scheme M 𝔫 c₀ T).functionField := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  let : AlgebraicGeometry.IsIntegral (orbitTorsionScheme M 𝔫 c₀) :=
    isIntegral_orbitTorsionScheme M 𝔫 c₀
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ T).left := isDominant_orbitK1ToBase M 𝔫 c₀ T
  let : IsDominant (orbitTorsionToBase M 𝔫 c₀).left := isDominant_orbitTorsionToBase M 𝔫 c₀
  let : IsDominant (orbitK1Restrict M 𝔫 c₀ T).left := isDominant_orbitK1Restrict M 𝔫 c₀ T
  let KZ := (orbitBaseScheme M 𝔫 c₀).functionField
  let KT := (orbitK1Scheme M 𝔫 c₀ T).functionField
  let KU := (orbitTorsionScheme M 𝔫 c₀).functionField
  let : Algebra KZ KT := (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom.toAlgebra
  let : Algebra KZ KU := (dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left).hom.toAlgebra
  have : FiniteDimensional KZ KU := finiteDimensional_orbitTorsion_functionField M 𝔫 c₀
  let ρ : KT →+* KU := (dominantFunctionFieldMap (orbitK1Restrict M 𝔫 c₀ T).left).hom
  have hcomp : ρ.comp (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ T).left).hom =
      (dominantFunctionFieldMap (orbitTorsionToBase M 𝔫 c₀).left).hom := by
    rw [← CommRingCat.hom_comp, ← dominantFunctionFieldMap_comp]
    exact congrArg CommRingCat.Hom.hom (dominantFunctionFieldMap_congr'
      (by rw [← Over.comp_left, orbitK1Restrict_toBase]))
  let L : KT →ₗ[KZ] KU :=
    { toFun := ρ
      map_add' := map_add ρ
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        exact RingHom.congr_fun hcomp c }
  exact FiniteDimensional.of_injective L ρ.injective

end OrbitK1FunctionField

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
