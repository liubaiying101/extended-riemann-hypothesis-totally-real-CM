module

public import Lib.BrumerStark.AxiomDefs
public import TauCeti.RingTheory.FittingIdeal.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.FittingIdeal.BaseChange

/-!
# Bridge between `MemFittingIdealZero` and `TauCeti.fittingIdeal`

Connects the Mathlib-only predicate `Lib.BrumerStark.MemFittingIdealZero R M x`
(from `Lib.BrumerStark.Defs`) to `TauCeti.fittingIdeal R M 0`, together with invariance under
linear equivalences, surjections, ideal closure, and base change.

Matches `Lib.BrumerStark.OddFittingBound` lines 78–128 so `OddFittingBound` can later deduplicate
directly onto this module.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.BrumerStark

/-- `MemFittingIdealZero` is invariant under `R`-linear equivalences. -/
theorem memFittingIdealZero_congr {R M M' : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') {x : R} (hx : MemFittingIdealZero R M x) :
    MemFittingIdealZero R M' x := by
  obtain ⟨n, f, hf, hx⟩ := hx
  refine ⟨n, e.toLinearMap.comp f, e.surjective.comp hf, ?_⟩
  have hker : LinearMap.ker (e.toLinearMap.comp f) = LinearMap.ker f := by
    ext v
    simp
  rwa [hker]

/-- Pure-Mathlib `MemFittingIdealZero R M x` is equivalent in both directions to membership in
`TauCeti.fittingIdeal R M 0` for any finitely generated `R`-module `M`. -/
theorem memFittingIdealZero_iff {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (x : R) :
    MemFittingIdealZero R M x ↔ x ∈ TauCeti.fittingIdeal R M 0 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · constructor
    · intro _; exact Subsingleton.elim x 0 ▸ zero_mem _
    · intro _
      obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
      exact ⟨n, f, hf, Subsingleton.elim (0 : R) x ▸ zero_mem _⟩
  constructor
  · rintro ⟨n, f, hf, hx⟩
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf, Module.finrank_fin_fun, Nat.sub_zero]
    refine Ideal.span_le.mpr ?_ hx
    rintro _ ⟨A, hA, rfl⟩
    exact Submodule.det_mem_minorsIdeal (N := LinearMap.ker f)
      (fun j : Fin n ↦ LinearMap.proj (R := R) j) (v := fun i : Fin n ↦ A i) hA
  · intro hx
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    refine ⟨n, f, hf, ?_⟩
    rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf, Module.finrank_fin_fun, Nat.sub_zero] at hx
    refine (Submodule.minorsIdeal_le_iff.mpr ?_) hx
    intro g v hv
    have hfac : (Matrix.of fun i j ↦ g j (v i)) =
        (Matrix.of fun i k ↦ v i k) * (Matrix.of fun k j ↦ g j (Pi.single k 1)) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mul_apply]
      conv_lhs => rw [show v i = ∑ k, v i k • Pi.single k (1 : R) by
        ext l; simp [Finset.sum_apply, Pi.single_apply]]
      simp [map_sum, map_smul]
    rw [hfac, Matrix.det_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨Matrix.of fun i k ↦ v i k, hv, rfl⟩)

/-- Pure-Mathlib `MemFittingIdealZero R M x` implies membership in `TauCeti.fittingIdeal R M 0`. -/
theorem mem_fittingIdeal_of_memFittingIdealZero {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : MemFittingIdealZero R M x) :
    x ∈ TauCeti.fittingIdeal R M 0 :=
  (memFittingIdealZero_iff x).mp hx

/-- Membership in `TauCeti.fittingIdeal R M 0` implies `MemFittingIdealZero R M x`. -/
theorem memFittingIdealZero_of_mem_fittingIdeal {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : x ∈ TauCeti.fittingIdeal R M 0) :
    MemFittingIdealZero R M x :=
  (memFittingIdealZero_iff x).mpr hx

/-- `MemFittingIdealZero` is closed under multiplication by ring elements. -/
theorem memFittingIdealZero_mul_left {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] (r : R) {x : R} (hx : MemFittingIdealZero R M x) :
    MemFittingIdealZero R M (r * x) := by
  obtain ⟨n, f, hf, hx⟩ := hx
  exact ⟨n, f, hf, Ideal.mul_mem_left _ r hx⟩

/-- `MemFittingIdealZero` is closed under right multiplication by ring elements. -/
theorem memFittingIdealZero_mul_right {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] {x : R} (hx : MemFittingIdealZero R M x) (r : R) :
    MemFittingIdealZero R M (x * r) := by
  obtain ⟨n, f, hf, hx⟩ := hx
  exact ⟨n, f, hf, Ideal.mul_mem_right r _ hx⟩

/-- `MemFittingIdealZero` transfers along surjective `R`-linear maps. -/
theorem memFittingIdealZero_of_surjective {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {q : M →ₗ[R] N} (hq : Function.Surjective q) {x : R}
    (hx : MemFittingIdealZero R M x) :
    MemFittingIdealZero R N x := by
  obtain ⟨n, f, hf, hx⟩ := hx
  refine ⟨n, q.comp f, hq.comp hf, Ideal.span_mono ?_ hx⟩
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨A, fun i ↦ by rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mem_ker.mp (hA i),
    map_zero], rfl⟩

/-- `MemFittingIdealZero` transfers along base change `R → S`. -/
theorem memFittingIdealZero_baseChange {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {x : R}
    (hx : MemFittingIdealZero R M x) :
    MemFittingIdealZero S (S ⊗[R] M) (algebraMap R S x) := by
  rw [memFittingIdealZero_iff, TauCeti.fittingIdeal_baseChange]
  exact Ideal.mem_map_of_mem (algebraMap R S) ((memFittingIdealZero_iff x).mp hx)

end Lib.BrumerStark
