module

public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGaloisClosure
import Mathlib.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Borel-Stabilizer Galois Subgroup and Fixed-Field Theorem

Given `D : GaloisClosureFieldData π σZ` over `K_{inv} = SchemeFixedField σZ` (in char `0`) and any
intermediate field `K₁ : IntermediateField (SchemeFixedField σZ) D.L` equipped with an action
`ρK₁ : D₀ →* (K₁ ≃ₐ[SchemeFixedField σZ] K₁)` of a finite group `D₀`:
1. `BorelGaloisGroup π σZ D K₁ ρK₁`: finite subgroup of `FullGaloisGroup × D₀` consisting of
   pairs `(p, δ)` with `p.1.1|_{K₁} = ρK₁ δ`.
2. `borelGaloisProj_surjective`: the projection `BorelGaloisGroup →* D₀` is surjective with normal
   kernel `FixGaloisSubgroup`.
3. `fixGaloisSubgroup_fixedField_iff`: in characteristic `0`, the fixed field of
   `FixGaloisSubgroup` acting on `D.L` is `K₁` (eliminating `ζ_{p^e}` and any spurious constant
   field extensions).
4. `borelGaloisAct`: scheme automorphism action `BorelGaloisGroup →* Aut (galoisScheme π σZ D)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section BorelGaloisSubgroup

variable {Z U : Scheme.{0}} [AlgebraicGeometry.IsIntegral Z] [AlgebraicGeometry.IsIntegral U]
  (π : U ⟶ Z) [IsDominant π] {G₀ : Type} [Group G₀] [Finite G₀] (σZ : G₀ →* Aut Z)
  (D : GaloisClosureFieldData π σZ)
  (K₁ : IntermediateField (SchemeFixedField σZ) D.L)
  {D₀ : Type} [Group D₀] (ρK₁ : D₀ →* (K₁ ≃ₐ[SchemeFixedField σZ] K₁))

/-- Borel-type stabilizer subgroup `{(p, δ) ∈ FullGaloisGroup × D₀ | p.1.1|_{K₁} = ρK₁ δ}`. -/
def BorelGaloisGroup : Subgroup (FullGaloisGroup π σZ D × D₀) where
  carrier := {q | ∀ x : K₁, q.1.1.1 x.1 = (ρK₁ q.2 x).1}
  one_mem' x := by
    change (1 : D.L ≃ₐ[SchemeFixedField σZ] D.L) x.1 = (ρK₁ 1 x).1
    rw [map_one]; rfl
  mul_mem' {q₁ q₂} h₁ h₂ x := by
    change q₁.1.1.1 (q₂.1.1.1 x.1) = (ρK₁ (q₁.2 * q₂.2) x).1
    rw [h₂ x, h₁ (ρK₁ q₂.2 x), map_mul]; rfl
  inv_mem' {q} hq x := by
    change q.1.1.1.symm x.1 = (ρK₁ q.2⁻¹ x).1
    apply q.1.1.1.injective
    rw [AlgEquiv.apply_symm_apply, hq (ρK₁ q.2⁻¹ x)]
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl

instance finite_borelGaloisGroup [Finite D₀] :
    Finite (BorelGaloisGroup π σZ D K₁ ρK₁) :=
  inferInstance

/-- Projection `BorelGaloisGroup →* D₀`. -/
def borelGaloisProj : BorelGaloisGroup π σZ D K₁ ρK₁ →* D₀ :=
  (MonoidHom.snd (FullGaloisGroup π σZ D) D₀).comp (BorelGaloisGroup π σZ D K₁ ρK₁).subtype

/-- Scheme-action homomorphism `BorelGaloisGroup →* FullGaloisGroup`. -/
def borelGaloisToFull :
    BorelGaloisGroup π σZ D K₁ ρK₁ →* FullGaloisGroup π σZ D :=
  (MonoidHom.fst (FullGaloisGroup π σZ D) D₀).comp (BorelGaloisGroup π σZ D K₁ ρK₁).subtype

/-- Normal subgroup `FixGaloisSubgroup := ker (borelGaloisProj)` fixing `K₁` pointwise. -/
def FixGaloisSubgroup : Subgroup (BorelGaloisGroup π σZ D K₁ ρK₁) :=
  (borelGaloisProj π σZ D K₁ ρK₁).ker

instance normal_fixGaloisSubgroup : (FixGaloisSubgroup π σZ D K₁ ρK₁).Normal :=
  MonoidHom.normal_ker _

/-- `borelGaloisProj : BorelGaloisGroup →* D₀` is **surjective** (via `AlgEquiv.liftNormal` +
`fullGaloisGroup_fst_surjective`). -/
theorem borelGaloisProj_surjective :
    Function.Surjective (borelGaloisProj π σZ D K₁ ρK₁) := fun δ ↦ by
  let σ : D.L ≃ₐ[SchemeFixedField σZ] D.L := (ρK₁ δ).liftNormal D.L
  obtain ⟨p, hp⟩ := fullGaloisGroup_fst_surjective π σZ D σ
  refine ⟨⟨(p, δ), fun x ↦ ?_⟩, rfl⟩
  change p.1.1 x.1 = (ρK₁ δ x).1
  rw [show p.1.1 = σ from hp]
  exact AlgEquiv.liftNormal_commutes (ρK₁ δ) D.L x

/-- Exact fixed-field theorem in characteristic `0`: an element `y : D.L` is fixed by
`FixGaloisSubgroup` iff `y ∈ K₁`. -/
theorem fixGaloisSubgroup_fixedField_iff [CharZero D.L] (y : D.L) :
    (∀ q : FixGaloisSubgroup π σZ D K₁ ρK₁, (borelGaloisToFull π σZ D K₁ ρK₁ q.1).1.1 y = y) ↔
      y ∈ K₁ := by
  constructor
  · intro hy
    have : CharZero (SchemeFixedField σZ) :=
      ⟨fun m n h ↦ Nat.cast_injective (R := D.L) (by
        simpa [map_natCast] using congrArg (algebraMap (SchemeFixedField σZ) D.L) h)⟩
    have : IsGalois (SchemeFixedField σZ) D.L := ⟨⟩
    rw [← IsGalois.fixedField_fixingSubgroup (K := K₁)]
    intro ⟨σ, hσ⟩
    obtain ⟨p, hp⟩ := fullGaloisGroup_fst_surjective π σZ D σ
    have hmem : (p, (1 : D₀)) ∈ BorelGaloisGroup π σZ D K₁ ρK₁ := fun x ↦ by
      change p.1.1 x.1 = (ρK₁ 1 x).1
      rw [show p.1.1 = σ from hp, map_one]
      exact hσ x
    let q : FixGaloisSubgroup π σZ D K₁ ρK₁ := ⟨⟨(p, 1), hmem⟩, rfl⟩
    simpa [q, borelGaloisToFull, hp] using hy q
  · intro hy q
    have h1 : q.1.1.2 = 1 := q.2
    have hq : q.1.1.1.1.1 y = (ρK₁ q.1.1.2 ⟨y, hy⟩).1 := q.1.2 ⟨y, hy⟩
    rw [h1, map_one] at hq
    exact hq

/-- Action of `BorelGaloisGroup` on `galoisScheme π σZ D`. -/
def borelGaloisAct :
    BorelGaloisGroup π σZ D K₁ ρK₁ →* Aut (galoisScheme π σZ D) :=
  (galoisAct π σZ D).comp (borelGaloisToFull π σZ D K₁ ρK₁)

end BorelGaloisSubgroup

end Lib.HilbertModularForms.Silliman.ConstTerm
