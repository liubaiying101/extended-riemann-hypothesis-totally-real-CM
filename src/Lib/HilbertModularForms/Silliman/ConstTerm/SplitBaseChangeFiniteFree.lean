module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.Extended

/-!
# Finite Free Base Change of Completed Splittings

Let `S` be an `R`-algebra which is finite free as an `R`-module with basis `b`, `I` an ideal of
`R`, and `s : Q^ →+ E^` an additive section of the `I`-adic completion of an `R`-linear map
`f : E → Q`. Then `s` extends coordinatewise (in the basis `b`) to an additive section
`s' : (S ⊗ Q)^ →+ (S ⊗ E)^` of the `I S`-adic completion of `f.baseChange S`, and:

* `s'` commutes with the base change of every pair of `R`-endomorphisms with which `s` commutes
  (group actions);
* `s'` commutes with multiplication by every `t : S` such that `s` commutes with all the matrix
  entries `b.coord j (t * b k) : R` of `t`.

No Noetherian, finiteness or linearity hypothesis on `E`, `Q` or `s` is needed.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section Coord

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R S) (M : Type*) [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]

/-- `j`-th coordinate `S ⊗[R] M →ₗ[R] M` with respect to an `R`-basis `b` of `S`. -/
def tensorCoord (j : ι) : S ⊗[R] M →ₗ[R] M :=
  (TensorProduct.lid R M).toLinearMap ∘ₗ (b.coord j).rTensor M

/-- `j`-th inclusion `M →ₗ[R] S ⊗[R] M`, `m ↦ b j ⊗ₜ m`. -/
def tensorIncl (j : ι) : M →ₗ[R] S ⊗[R] M :=
  TensorProduct.mk R S M (b j)

omit [Fintype ι] in
@[simp]
theorem tensorCoord_tmul (j : ι) (x : S) (m : M) :
    tensorCoord b M j (x ⊗ₜ[R] m) = b.coord j x • m := by
  simp [tensorCoord]

omit [Fintype ι] in
@[simp]
theorem tensorIncl_apply (j : ι) (m : M) : tensorIncl b M j m = b j ⊗ₜ[R] m := rfl

theorem sum_tensorIncl_comp_tensorCoord :
    ∑ j, tensorIncl b M j ∘ₗ tensorCoord b M j = LinearMap.id := by
  apply TensorProduct.ext'
  intro x m
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, tensorCoord_tmul, tensorIncl_apply,
    LinearMap.id_apply, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [← TensorProduct.sum_tmul]
  simp only [Module.Basis.coord_apply, b.sum_repr]

omit [Fintype ι] in
variable {M} in
theorem tensorCoord_comp_baseChange (g : M →ₗ[R] N) (j : ι) :
    tensorCoord b N j ∘ₗ (g.baseChange S).restrictScalars R = g ∘ₗ tensorCoord b M j := by
  apply TensorProduct.ext'
  intro x m
  simp

omit [Fintype ι] in
variable {M} in
theorem baseChange_comp_tensorIncl (g : M →ₗ[R] N) (j : ι) :
    (g.baseChange S).restrictScalars R ∘ₗ tensorIncl b M j = tensorIncl b N j ∘ₗ g := by
  ext m
  simp

theorem smul_comp_tensorIncl (t : S) (k : ι) :
    (t • (LinearMap.id : S ⊗[R] M →ₗ[S] S ⊗[R] M)).restrictScalars R ∘ₗ tensorIncl b M k =
      ∑ j, b.coord j (t * b k) • tensorIncl b M j := by
  ext m
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    LinearMap.id_apply, tensorIncl_apply, LinearMap.sum_apply, TensorProduct.smul_tmul',
    smul_eq_mul]
  rw [← TensorProduct.sum_tmul]
  simp only [Module.Basis.coord_apply, b.sum_repr]

theorem tensorCoord_comp_smul (t : S) (j : ι) :
    tensorCoord b M j ∘ₗ (t • (LinearMap.id : S ⊗[R] M →ₗ[S] S ⊗[R] M)).restrictScalars R =
      ∑ k, b.coord j (t * b k) • tensorCoord b M k := by
  apply TensorProduct.ext'
  intro x m
  have key : b.coord j (t * x) = ∑ k, b.coord j (t * b k) * b.coord k x := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm, ← Module.Basis.coord_apply]
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply, LinearMap.smul_apply,
    LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul, tensorCoord_tmul,
    LinearMap.sum_apply, smul_smul]
  rw [key, Finset.sum_smul]

end Coord

section Split

open AdicCompletion

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R S) (I : Ideal R)
  {E Q : Type*} [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

/-- Coordinatewise extension (in the basis `b`) of an additive map `s : Q^ →+ E^` between `I`-adic
completions to `(S ⊗ Q)^ →+ (S ⊗ E)^`. -/
def splitBaseChange (s : AdicCompletion I Q →+ AdicCompletion I E) :
    AdicCompletion I (S ⊗[R] Q) →+ AdicCompletion I (S ⊗[R] E) :=
  ∑ j, ((map I (tensorIncl b E j)).toAddMonoidHom.comp s).comp
    (map I (tensorCoord b Q j)).toAddMonoidHom

theorem splitBaseChange_apply (s : AdicCompletion I Q →+ AdicCompletion I E)
    (x : AdicCompletion I (S ⊗[R] Q)) :
    splitBaseChange b I s x =
      ∑ j, map I (tensorIncl b E j) (s (map I (tensorCoord b Q j) x)) := by
  rw [splitBaseChange, AddMonoidHom.finsetSum_apply]
  rfl

/-- The coordinatewise extension of a section of `f^` is a section of `(f.baseChange S)^`. -/
theorem map_baseChange_splitBaseChange (f : E →ₗ[R] Q)
    (s : AdicCompletion I Q →+ AdicCompletion I E) (hs : ∀ x, map I f (s x) = x)
    (x : AdicCompletion I (S ⊗[R] Q)) :
    map I ((f.baseChange S).restrictScalars R) (splitBaseChange b I s x) = x := by
  have hterm (j : ι) : map I ((f.baseChange S).restrictScalars R)
      (map I (tensorIncl b E j) (s (map I (tensorCoord b Q j) x))) =
      map I (tensorIncl b Q j ∘ₗ tensorCoord b Q j) x := by
    rw [map_comp_apply, baseChange_comp_tensorIncl, ← map_comp_apply, hs, map_comp_apply]
  have hsum : ∑ j, map I (tensorIncl b Q j ∘ₗ tensorCoord b Q j) x =
      map I (∑ j, tensorIncl b Q j ∘ₗ tensorCoord b Q j) x := by
    rw [map_sum, LinearMap.sum_apply]
  rw [splitBaseChange_apply, map_sum]
  simp only [hterm]
  rw [hsum, sum_tensorIncl_comp_tensorCoord, map_id, LinearMap.id_apply]

/-- The coordinatewise extension commutes with base-changed endomorphisms commuting with `s`. -/
theorem splitBaseChange_map_baseChange (s : AdicCompletion I Q →+ AdicCompletion I E)
    (gQ : Q →ₗ[R] Q) (gE : E →ₗ[R] E) (hg : ∀ x, s (map I gQ x) = map I gE (s x))
    (x : AdicCompletion I (S ⊗[R] Q)) :
    splitBaseChange b I s (map I ((gQ.baseChange S).restrictScalars R) x) =
      map I ((gE.baseChange S).restrictScalars R) (splitBaseChange b I s x) := by
  rw [splitBaseChange_apply, splitBaseChange_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : map I (tensorCoord b Q j) (map I ((gQ.baseChange S).restrictScalars R) x) =
      map I gQ (map I (tensorCoord b Q j) x) := by
    rw [map_comp_apply, map_comp_apply, tensorCoord_comp_baseChange]
  have h2 (y : AdicCompletion I E) : map I ((gE.baseChange S).restrictScalars R)
      (map I (tensorIncl b E j) y) = map I (tensorIncl b E j) (map I gE y) := by
    rw [map_comp_apply, map_comp_apply, baseChange_comp_tensorIncl]
  rw [h1, hg, h2]

/-- The coordinatewise extension commutes with multiplication by `t : S` as soon as `s` commutes
with all matrix entries of `t` in the basis `b`. -/
theorem splitBaseChange_map_smul (s : AdicCompletion I Q →+ AdicCompletion I E) (t : S)
    (ht : ∀ j k x, s (b.coord j (t * b k) • x) = b.coord j (t * b k) • s x)
    (x : AdicCompletion I (S ⊗[R] Q)) :
    splitBaseChange b I s
        (map I ((t • (LinearMap.id : S ⊗[R] Q →ₗ[S] S ⊗[R] Q)).restrictScalars R) x) =
      map I ((t • (LinearMap.id : S ⊗[R] E →ₗ[S] S ⊗[R] E)).restrictScalars R)
        (splitBaseChange b I s x) := by
  have hL (j : ι) : map I (tensorCoord b Q j)
      (map I ((t • (LinearMap.id : S ⊗[R] Q →ₗ[S] S ⊗[R] Q)).restrictScalars R) x) =
      ∑ k, b.coord j (t * b k) • map I (tensorCoord b Q k) x := by
    rw [map_comp_apply, tensorCoord_comp_smul, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  have hR (k : ι) (y : AdicCompletion I E) :
      map I ((t • (LinearMap.id : S ⊗[R] E →ₗ[S] S ⊗[R] E)).restrictScalars R)
        (map I (tensorIncl b E k) y) = ∑ j, b.coord j (t * b k) • map I (tensorIncl b E j) y := by
    rw [map_comp_apply, smul_comp_tensorIncl, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply]
  rw [splitBaseChange_apply, splitBaseChange_apply, map_sum]
  simp only [hL, hR, map_sum, ht, LinearMap.map_smul_of_tower]
  exact Finset.sum_comm

end Split

section Extended

open AdicCompletion

/-- Completing multiplication by a scalar gives multiplication by that scalar. -/
theorem map_smul_id_apply {S : Type*} [CommRing S] (J : Ideal S) {M : Type*} [AddCommGroup M]
    [Module S M] (t : S) (x : AdicCompletion J M) :
    map J (t • (LinearMap.id : M →ₗ[S] M)) x = t • x := by
  rw [map_smul, map_id, LinearMap.smul_apply, LinearMap.id_apply]

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R S) (I : Ideal R)
  {E Q : Type*} [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

/-- **Finite free base change of a completed splitting.** An additive section `s` of the `I`-adic
completion of `f : E →ₗ[R] Q` induces an additive section `s'` of the `I S`-adic completion of
`f.baseChange S`, commuting with base-changed endomorphisms commuting with `s`, and with every
scalar `t : S` whose matrix entries in the basis `b` commute with `s`. -/
theorem exists_split_baseChange_of_basis (f : E →ₗ[R] Q)
    (s : AdicCompletion I Q →+ AdicCompletion I E) (hs : ∀ x, map I f (s x) = x) :
    ∃ s' : AdicCompletion (I.map (algebraMap R S)) (S ⊗[R] Q) →+
        AdicCompletion (I.map (algebraMap R S)) (S ⊗[R] E),
      (∀ x, map (I.map (algebraMap R S)) (f.baseChange S) (s' x) = x) ∧
      (∀ (gQ : Q →ₗ[R] Q) (gE : E →ₗ[R] E), (∀ x, s (map I gQ x) = map I gE (s x)) →
        ∀ x, s' (map (I.map (algebraMap R S)) (gQ.baseChange S) x) =
          map (I.map (algebraMap R S)) (gE.baseChange S) (s' x)) ∧
      (∀ t : S, (∀ j k x, s (b.coord j (t * b k) • x) = b.coord j (t * b k) • s x) →
        ∀ x, s' (t • x) = t • s' x) := by
  let eE := mapAlgebraMapLinearEquiv I S (S ⊗[R] E)
  let eQ := mapAlgebraMapLinearEquiv I S (S ⊗[R] Q)
  let σ := splitBaseChange b I s
  have hcomm (hQ : S ⊗[R] Q →ₗ[S] S ⊗[R] Q) (hE : S ⊗[R] E →ₗ[S] S ⊗[R] E)
      (h : ∀ y, σ (map I (hQ.restrictScalars R) y) = map I (hE.restrictScalars R) (σ y))
      (x : AdicCompletion (I.map (algebraMap R S)) (S ⊗[R] Q)) :
      eE (σ (eQ.symm (map (I.map (algebraMap R S)) hQ x))) =
        map (I.map (algebraMap R S)) hE (eE (σ (eQ.symm x))) := by
    obtain ⟨y, rfl⟩ := eQ.surjective x
    rw [← mapAlgebraMapLinearEquiv_map_restrictScalars, eQ.symm_apply_apply,
      eQ.symm_apply_apply, h, mapAlgebraMapLinearEquiv_map_restrictScalars]
  refine ⟨eE.toAddEquiv.toAddMonoidHom.comp (σ.comp eQ.symm.toAddEquiv.toAddMonoidHom),
    fun x ↦ ?_, fun gQ gE hg x ↦ ?_, fun t ht x ↦ ?_⟩
  · change map (I.map (algebraMap R S)) (f.baseChange S) (eE (σ (eQ.symm x))) = x
    rw [← mapAlgebraMapLinearEquiv_map_restrictScalars, map_baseChange_splitBaseChange b I f s hs]
    exact eQ.apply_symm_apply x
  · exact hcomm (gQ.baseChange S) (gE.baseChange S)
      (splitBaseChange_map_baseChange b I s gQ gE hg) x
  · change eE (σ (eQ.symm (t • x))) = t • eE (σ (eQ.symm x))
    rw [← map_smul_id_apply _ t x, ← map_smul_id_apply _ t (eE (σ (eQ.symm x)))]
    exact hcomm _ _ (splitBaseChange_map_smul b I s t ht) x

end Extended

end Lib.HilbertModularForms.Silliman.ConstTerm
