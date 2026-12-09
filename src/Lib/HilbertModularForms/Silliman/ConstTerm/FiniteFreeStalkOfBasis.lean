module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CompletedSplitPullback
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.Tactic.TypeStar

/-!
# Constructors for `FiniteFreeStalkData`

Reduces the stalkwise finite free data of `p : Y' ⟶ Y` at `y'` to a basis with the global-section
matrix property, and further to a tensor model of the stalk:

1. `map_maximalIdeal_le_of_finite`, `exists_maximalIdeal_pow_le_map_of_finite`: for a finite
   algebra `A'` over a local ring `A` with `A'` local, the structure map is local and the closed
   fibre is Artinian, so `𝔪_A A' ≤ 𝔪_{A'}` and `𝔪_{A'} ^ d ≤ 𝔪_A A'` for some `d`.
2. `FiniteFreeStalkData.ofBasis`: the fields `hle`, `d`, `hpow` are automatic from a basis.
3. `coord_mul_mem_range_of_tensorModel`: if `A' ≃ₐ[A] A ⊗[Λ] B` with `B` finite free over `Λ` with
   basis `β`, then every element of `A'` which is a sum of pure tensors `γ a ⊗ₜ r` (`γ : Γ₀ →+* A`)
   with `β`-matrix entries of `r` landing in `γ.range` has a matrix with entries in `γ.range`.
4. `FiniteFreeStalkData.ofTensorModel`: the resulting constructor from a tensor model of
   `𝒪_{Y',y'}` over `𝒪_{Y,p(y')}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti IsLocalRing
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section LocalAlgebra

variable {A A' : Type*} [CommRing A] [CommRing A'] [IsLocalRing A] [IsLocalRing A'] [Algebra A A']
  [Module.Finite A A']

/-- A finite algebra map between local rings is local: `𝔪_A A' ≤ 𝔪_{A'}`. -/
theorem map_maximalIdeal_le_of_finite :
    (maximalIdeal A).map (algebraMap A A') ≤ maximalIdeal A' := by
  have hmax : ((maximalIdeal A').comap (algebraMap A A')).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A A')
      (fun x ↦ Algebra.IsIntegral.isIntegral x) (maximalIdeal A')
  exact Ideal.map_le_iff_le_comap.mpr (IsLocalRing.eq_maximalIdeal hmax).ge

attribute [local instance] Ideal.Quotient.field in
/-- The closed fibre of a finite algebra over a local ring is Artinian: a power of `𝔪_{A'}` lies
in `𝔪_A A'`. -/
theorem exists_maximalIdeal_pow_le_map_of_finite :
    ∃ d : ℕ, maximalIdeal A' ^ d ≤ (maximalIdeal A).map (algebraMap A A') := by
  have : Module.Finite (A ⧸ maximalIdeal A) (A' ⧸ (maximalIdeal A).map (algebraMap A A')) :=
    Module.Finite.of_restrictScalars_finite A _ _
  have : IsArtinianRing (A' ⧸ (maximalIdeal A).map (algebraMap A A')) :=
    IsArtinianRing.of_finite (A ⧸ maximalIdeal A) _
  exact IsLocalRing.exists_maximalIdeal_pow_le_of_isArtinianRing_quotient _

end LocalAlgebra

section OfBasis

/-- `FiniteFreeStalkData` from a basis of `𝒪_{Y',y'}` over `𝒪_{Y,p(y')}` with the global-section
matrix property: locality of the stalk map and the nilpotency exponent are automatic. -/
def FiniteFreeStalkData.ofBasis {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) (y' : Y') {ι : Type}
    [Fintype ι]
    (b : letI := stalkMapAlgebra p y'
      Module.Basis ι (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y'))
    (hΓ : letI := stalkMapAlgebra p y'
      ∀ (a' : Γ(Y', ⊤)) (j k : ι),
        b.coord j ((Y'.presheaf.germ ⊤ y' (TopologicalSpace.Opens.mem_top y')).hom a' * b k) ∈
          Set.range (Y.presheaf.germ ⊤ (p.base y') (TopologicalSpace.Opens.mem_top _)).hom) :
    FiniteFreeStalkData p y' :=
  letI := stalkMapAlgebra p y'
  haveI : Module.Finite (Y.presheaf.stalk (p.base y')) (Y'.presheaf.stalk y') :=
    Module.Finite.of_basis b
  { ι := ι
    b := b
    hle := map_maximalIdeal_le_of_finite
    d := (exists_maximalIdeal_pow_le_map_of_finite
      (A := Y.presheaf.stalk (p.base y')) (A' := Y'.presheaf.stalk y')).choose
    hpow := (exists_maximalIdeal_pow_le_map_of_finite
      (A := Y.presheaf.stalk (p.base y')) (A' := Y'.presheaf.stalk y')).choose_spec
    hΓ := hΓ }

end OfBasis

section TensorModel

variable {Λ A B A' Γ₀ : Type*} [CommRing Λ] [CommRing A] [CommRing B] [CommRing A'] [CommRing Γ₀]
  [Algebra Λ A] [Algebra Λ B] [Algebra A A'] {ι : Type*}

/-- Pure tensors `γ a ⊗ₜ r` whose `B`-factor has all `β`-matrix entries in the range of `γ`. -/
def tensorModelGenerators (β : Module.Basis ι Λ B) (γ : Γ₀ →+* A) : Set (A ⊗[Λ] B) :=
  {x | ∃ (a : Γ₀) (r : B), x = γ a ⊗ₜ[Λ] r ∧
    ∀ j k, algebraMap Λ A (β.coord j (r * β k)) ∈ γ.range}

/-- Matrix entries, in the basis `1 ⊗ₜ β`, of a sum of generators lie in the range of `γ`. -/
theorem coord_mul_mem_range_of_mem_closure (β : Module.Basis ι Λ B) (γ : Γ₀ →+* A)
    {u : A ⊗[Λ] B} (hu : u ∈ AddSubmonoid.closure (tensorModelGenerators β γ)) (j k : ι) :
    (Algebra.TensorProduct.basis A β).coord j (u * (1 ⊗ₜ[Λ] β k)) ∈ γ.range := by
  induction hu using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨a, r, rfl, hr⟩ := hx
    obtain ⟨c, hc⟩ := hr j k
    refine ⟨a * c, ?_⟩
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Module.Basis.coord_apply,
      Algebra.TensorProduct.basis_repr_tmul, Finsupp.smul_apply, Finsupp.mapRange_apply,
      smul_eq_mul, map_mul, hc, Module.Basis.coord_apply]
  | zero => exact ⟨0, by rw [zero_mul, map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    rw [add_mul, map_add]
    exact γ.range.add_mem hx hy

/-- **Matrix entries from a tensor model.** If `e : A ⊗[Λ] B ≃ₐ[A] A'` and `t : A'` corresponds to
a sum of generators, then the matrix of `t` in the transported basis has entries in `γ.range`. -/
theorem coord_mul_mem_range_of_tensorModel (β : Module.Basis ι Λ B) (γ : Γ₀ →+* A)
    (e : A ⊗[Λ] B ≃ₐ[A] A') {t : A'}
    (ht : e.symm t ∈ AddSubmonoid.closure (tensorModelGenerators β γ)) (j k : ι) :
    ((Algebra.TensorProduct.basis A β).map e.toLinearEquiv).coord j
      (t * (Algebra.TensorProduct.basis A β).map e.toLinearEquiv k) ∈ γ.range := by
  have h := coord_mul_mem_range_of_mem_closure β γ ht j k
  have hk : (Algebra.TensorProduct.basis A β).map e.toLinearEquiv k = e (1 ⊗ₜ[Λ] β k) := by
    rw [Module.Basis.map_apply, Algebra.TensorProduct.basis_apply]
    rfl
  have hsymm : e.symm (t * e (1 ⊗ₜ[Λ] β k)) = e.symm t * (1 ⊗ₜ[Λ] β k) := by
    rw [map_mul, e.symm_apply_apply]
  rw [hk, Module.Basis.coord_apply, Module.Basis.map_repr, LinearEquiv.trans_apply]
  rw [Module.Basis.coord_apply] at h
  have h2 : e.toLinearEquiv.symm (t * e (1 ⊗ₜ[Λ] β k)) = e.symm t * (1 ⊗ₜ[Λ] β k) := hsymm
  rw [h2]
  exact h

end TensorModel

section OfTensorModel

/-- `FiniteFreeStalkData` from a tensor model `𝒪_{Y,p(y')} ⊗[Λ] B ≃ₐ 𝒪_{Y',y'}` (`B` finite free
over `Λ` with basis `β`) in which every germ of a global function of `Y'` is a sum of pure tensors
`(germ of a global function of Y) ⊗ₜ r` with the `β`-matrix entries of `r` germs of global
functions of `Y`. -/
def FiniteFreeStalkData.ofTensorModel {Y' Y : Scheme.{0}} (p : Y' ⟶ Y) (y' : Y')
    {Λ B : Type} [CommRing Λ] [CommRing B] [Algebra Λ (Y.presheaf.stalk (p.base y'))]
    [Algebra Λ B] {ι : Type} [Fintype ι] (β : Module.Basis ι Λ B)
    (e : letI := stalkMapAlgebra p y'
      (Y.presheaf.stalk (p.base y')) ⊗[Λ] B ≃ₐ[Y.presheaf.stalk (p.base y')]
        (Y'.presheaf.stalk y'))
    (he : letI := stalkMapAlgebra p y'
      ∀ a' : Γ(Y', ⊤),
        e.symm ((Y'.presheaf.germ ⊤ y' (TopologicalSpace.Opens.mem_top y')).hom a') ∈
          AddSubmonoid.closure (tensorModelGenerators β
            (Y.presheaf.germ ⊤ (p.base y') (TopologicalSpace.Opens.mem_top _)).hom)) :
    FiniteFreeStalkData p y' :=
  letI := stalkMapAlgebra p y'
  FiniteFreeStalkData.ofBasis p y'
    ((Algebra.TensorProduct.basis (Y.presheaf.stalk (p.base y')) β).map e.toLinearEquiv)
    (fun a' j k ↦ RingHom.mem_range.mp
      (coord_mul_mem_range_of_tensorModel β _ e (he a') j k))

end OfTensorModel

end Lib.HilbertModularForms.Silliman.ConstTerm
