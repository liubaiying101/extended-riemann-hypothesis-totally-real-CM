module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Lemma

/-!
# Bounded Cochain Complexes of Modules (Link 6)

Defines `BoundedComplex R N` (`0 → obj 0 → obj 1 → ... → obj (N - 1) → 0`), its cocycles `Z`,
coboundaries `B`, cohomology `H`, short exact maps `BToZ` / `dToB`, and scalar extension
`baseChange`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- A bounded cochain complex `0 → obj 0 → obj 1 → ... → obj (N - 1) → 0` of `R`-modules. -/
structure BoundedComplex (R : Type) [CommRing R] (N : ℕ) where
  obj : ℕ → Type
  [addCommGroup : ∀ k, AddCommGroup (obj k)]
  [module : ∀ k, Module R (obj k)]
  d : ∀ k, obj k →ₗ[R] obj (k + 1)
  d_comp_d : ∀ k, (d (k + 1)).comp (d k) = 0
  subsingleton_ge : ∀ k, N ≤ k → Subsingleton (obj k)

attribute [instance] BoundedComplex.addCommGroup BoundedComplex.module

namespace BoundedComplex

variable {R : Type} [CommRing R] {N : ℕ} (C : BoundedComplex R N)

/-- Cocycle submodule `Z^k = ker(d^k) ≤ C^k`. -/
def Z (k : ℕ) : Submodule R (C.obj k) := LinearMap.ker (C.d k)

/-- Coboundary submodule `B^k ≤ C^k` (`⊥` for `k = 0`, `range(d^{k-1})` for `k > 0`). -/
def B (k : ℕ) : Submodule R (C.obj k) :=
  match k with
  | 0 => ⊥
  | k + 1 => LinearMap.range (C.d k)

lemma B_le_Z (k : ℕ) : C.B k ≤ C.Z k := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    rintro _ ⟨x, rfl⟩
    change C.d (k + 1) (C.d k x) = 0
    exact LinearMap.congr_fun (C.d_comp_d k) x

/-- Coboundaries viewed as a submodule of cocycles `Z^k`. -/
abbrev BInZ (k : ℕ) : Submodule R (C.Z k) := (C.B k).comap (C.Z k).subtype

/-- Degree-`k` cohomology `H^k(C) = Z^k ⧸ B^k`. -/
abbrev H (k : ℕ) : Type := C.Z k ⧸ C.BInZ k

/-- Inclusion `B^k →ₗ[R] Z^k`. -/
def BToZ (k : ℕ) : C.B k →ₗ[R] C.Z k :=
  (C.B k).subtype.codRestrict (C.Z k) fun x ↦ C.B_le_Z k x.2

lemma BToZ_injective (k : ℕ) : Function.Injective (C.BToZ k) :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun z : C.Z k ↦ z.1) h)

lemma exact_BToZ_mkQ (k : ℕ) : Function.Exact (C.BToZ k) (C.BInZ k).mkQ := by
  intro x
  simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.coe_subtype, Set.mem_range]
  constructor
  · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
  · rintro ⟨⟨y, hy⟩, hxy⟩; simpa [BToZ, ← congrArg Subtype.val hxy] using hy

/-- Surjection `C^k →ₗ[R] B^{k+1}` induced by `d^k`. -/
def dToB (k : ℕ) : C.obj k →ₗ[R] C.B (k + 1) := (C.d k).rangeRestrict

lemma dToB_surjective (k : ℕ) : Function.Surjective (C.dToB k) :=
  (C.d k).surjective_rangeRestrict

lemma exact_Z_dToB (k : ℕ) : Function.Exact (C.Z k).subtype (C.dToB k) := by
  intro x
  rw [dToB, Subtype.ext_iff]
  change C.d k x = 0 ↔ x ∈ Set.range (C.Z k).subtype
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, h⟩ ↦ h ▸ hy⟩

/-- Base change of a bounded complex along `Algebra R S`. -/
def baseChange (S : Type) [CommRing S] [Algebra R S] : BoundedComplex S N where
  obj k := S ⊗[R] C.obj k
  d k := (C.d k).baseChange S
  d_comp_d k := by rw [← LinearMap.baseChange_comp, C.d_comp_d k, LinearMap.baseChange_zero]
  subsingleton_ge k hk := by
    have := C.subsingleton_ge k hk
    refine subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul s m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]

end BoundedComplex

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
