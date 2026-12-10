module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Lib.HilbertModularForms.Silliman.ConstTerm.SplitBaseChangeFiniteFree
import Mathlib.Tactic.TypeStar

/-!
# Completions of Modules Along Cofinal Ideals and Split Transport

For ideals `J ≤ K` of a commutative ring `S` with `K ^ d ≤ J`, the `J`-adic and `K`-adic
completions of every `S`-module `M` are canonically `S`-linearly isomorphic
(`adicCofinalEquiv`), naturally in `M` (`adicCofinalEquiv_map`), with no finiteness hypotheses.

Consequently additive sections of completed maps transport between the two completions
(`exists_split_of_cofinal`), and combined with `exists_split_baseChange_of_basis` this gives the
finite free base change of a completed splitting at any ideal `K` of `S` cofinal with the extended
ideal `I S` (`exists_split_baseChange_of_basis_cofinal`), e.g. the maximal ideal of a local
`R`-algebra `S` whose closed fibre is Artinian.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct
open AdicCompletion

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section Cofinal

variable {S : Type*} [CommRing S] {J K : Ideal S} (hJK : J ≤ K) {d : ℕ} (hKJ : K ^ d ≤ J)
  (M : Type*) [AddCommGroup M] [Module S M] {N : Type*} [AddCommGroup N] [Module S N]

include hJK in
theorem pow_smul_top_le_of_le (n : ℕ) :
    (J ^ n • ⊤ : Submodule S M) ≤ K ^ n • ⊤ :=
  Submodule.smul_mono_left (Ideal.pow_right_mono hJK n)

include hKJ in
theorem pow_smul_top_le_of_pow_le (n : ℕ) :
    (K ^ (d * n + n) • ⊤ : Submodule S M) ≤ J ^ n • ⊤ := by
  refine Submodule.smul_mono_left ((Ideal.pow_le_pow_right (Nat.le_add_right (d * n) n)).trans ?_)
  rw [pow_mul]
  exact Ideal.pow_right_mono hKJ n

/-- Canonical map from the completion along the smaller ideal to the completion along the larger
ideal. -/
def adicToLarger : AdicCompletion J M →ₗ[S] AdicCompletion K M :=
  AdicCompletion.lift K
    (fun n ↦ Submodule.factor (pow_smul_top_le_of_le hJK M n) ∘ₗ AdicCompletion.eval J M n)
    (by
      intro m n hle
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, AdicCompletion.eval_apply]
      rw [← AdicCompletion.transitionMap_comp_eval_apply J M hle x]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
      rw [← hy]
      rfl)

/-- Canonical map from the completion along `K` to the completion along `J` when `K ^ d ≤ J`. -/
def adicToSmaller : AdicCompletion K M →ₗ[S] AdicCompletion J M :=
  AdicCompletion.lift J
    (fun n ↦ Submodule.factor (pow_smul_top_le_of_pow_le hKJ M n) ∘ₗ
      AdicCompletion.eval K M (d * n + n))
    (by
      intro m n hle
      refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.comp_apply, AdicCompletion.eval_apply]
      rw [← AdicCompletion.transitionMap_comp_eval_apply K M
        (Nat.add_le_add (Nat.mul_le_mul_left d hle) hle) x]
      obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (d * n + n))
      rw [← hy]
      rfl)

theorem adicToLarger_adicToSmaller (x : AdicCompletion K M) :
    adicToLarger hJK M (adicToSmaller hKJ M x) = x := by
  refine AdicCompletion.ext fun n ↦ ?_
  change Submodule.factor (pow_smul_top_le_of_le hJK M n)
    (Submodule.factor (pow_smul_top_le_of_pow_le hKJ M n) (x.val (d * n + n))) = x.val n
  rw [← AdicCompletion.transitionMap_comp_eval_apply K M (Nat.le_add_left n (d * n)) x]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (d * n + n))
  rw [← hy]
  rfl

theorem adicToSmaller_adicToLarger (x : AdicCompletion J M) :
    adicToSmaller hKJ M (adicToLarger hJK M x) = x := by
  refine AdicCompletion.ext fun n ↦ ?_
  change Submodule.factor (pow_smul_top_le_of_pow_le hKJ M n)
    (Submodule.factor (pow_smul_top_le_of_le hJK M (d * n + n)) (x.val (d * n + n))) = x.val n
  rw [← AdicCompletion.transitionMap_comp_eval_apply J M (Nat.le_add_left n (d * n)) x]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val (d * n + n))
  rw [← hy]
  rfl

/-- **Completions along cofinal ideals agree:** for `J ≤ K` and `K ^ d ≤ J`, the `J`-adic and
`K`-adic completions of any `S`-module are `S`-linearly isomorphic. -/
def adicCofinalEquiv : AdicCompletion J M ≃ₗ[S] AdicCompletion K M :=
  LinearEquiv.ofLinearMap (adicToLarger hJK M) (adicToSmaller hKJ M)
    (LinearMap.ext (adicToLarger_adicToSmaller hJK hKJ M))
    (LinearMap.ext (adicToSmaller_adicToLarger hJK hKJ M))

variable {M}

/-- Naturality of `adicCofinalEquiv` in the module. -/
theorem adicCofinalEquiv_map (h : M →ₗ[S] N) (x : AdicCompletion J M) :
    adicCofinalEquiv hJK hKJ N (map J h x) = map K h (adicCofinalEquiv hJK hKJ M x) := by
  refine AdicCompletion.ext fun n ↦ ?_
  change Submodule.factor (pow_smul_top_le_of_le hJK N n) ((map J h x).val n) =
    (map K h (adicToLarger hJK M x)).val n
  rw [map_val_apply, map_val_apply]
  change Submodule.factor (pow_smul_top_le_of_le hJK N n) (h.reduceModIdeal (J ^ n) (x.val n)) =
    h.reduceModIdeal (K ^ n) (Submodule.factor (pow_smul_top_le_of_le hJK M n) (x.val n))
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  rw [← hy]
  rfl

include hJK hKJ in
/-- Additive sections of completed maps transport along cofinal ideals, together with their
commutation with completed endomorphisms and with scalars. -/
theorem exists_split_of_cofinal {E Q : Type*} [AddCommGroup E] [Module S E] [AddCommGroup Q]
    [Module S Q] (f : E →ₗ[S] Q) (sJ : AdicCompletion J Q →+ AdicCompletion J E)
    (hsJ : ∀ x, map J f (sJ x) = x) :
    ∃ sK : AdicCompletion K Q →+ AdicCompletion K E,
      (∀ x, map K f (sK x) = x) ∧
      (∀ (gQ : Q →ₗ[S] Q) (gE : E →ₗ[S] E), (∀ x, sJ (map J gQ x) = map J gE (sJ x)) →
        ∀ x, sK (map K gQ x) = map K gE (sK x)) ∧
      (∀ t : S, (∀ x, sJ (t • x) = t • sJ x) → ∀ x, sK (t • x) = t • sK x) := by
  let eE := adicCofinalEquiv hJK hKJ E
  let eQ := adicCofinalEquiv hJK hKJ Q
  refine ⟨eE.toAddEquiv.toAddMonoidHom.comp (sJ.comp eQ.symm.toAddEquiv.toAddMonoidHom),
    fun x ↦ ?_, fun gQ gE hg x ↦ ?_, fun t ht x ↦ ?_⟩
  · change map K f (eE (sJ (eQ.symm x))) = x
    rw [← adicCofinalEquiv_map, hsJ]
    exact eQ.apply_symm_apply x
  · change eE (sJ (eQ.symm (map K gQ x))) = map K gE (eE (sJ (eQ.symm x)))
    obtain ⟨y, rfl⟩ := eQ.surjective x
    rw [← adicCofinalEquiv_map, eQ.symm_apply_apply, eQ.symm_apply_apply, hg,
      adicCofinalEquiv_map]
  · change eE (sJ (eQ.symm (t • x))) = t • eE (sJ (eQ.symm x))
    rw [map_smul, ht, map_smul]

end Cofinal

section Combined

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι : Type*} [Fintype ι]
  (b : Module.Basis ι R S) (I : Ideal R) {K : Ideal S} (hIK : I.map (algebraMap R S) ≤ K)
  {d : ℕ} (hKI : K ^ d ≤ I.map (algebraMap R S))
  {E Q : Type*} [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

include hIK hKI in
/-- **Finite free base change of a completed splitting at a cofinal ideal.** Let `S` be finite
free over `R` with basis `b`, and `K` an ideal of `S` with `I S ≤ K` and `K ^ d ≤ I S`. An additive
section `s` of the `I`-adic completion of `f : E →ₗ[R] Q` induces an additive section `s'` of the
`K`-adic completion of `f.baseChange S`, commuting with base-changed endomorphisms commuting with
`s`, and with every scalar `t : S` whose matrix entries in the basis `b` commute with `s`. -/
theorem exists_split_baseChange_of_basis_cofinal (f : E →ₗ[R] Q)
    (s : AdicCompletion I Q →+ AdicCompletion I E) (hs : ∀ x, map I f (s x) = x) :
    ∃ s' : AdicCompletion K (S ⊗[R] Q) →+ AdicCompletion K (S ⊗[R] E),
      (∀ x, map K (f.baseChange S) (s' x) = x) ∧
      (∀ (gQ : Q →ₗ[R] Q) (gE : E →ₗ[R] E), (∀ x, s (map I gQ x) = map I gE (s x)) →
        ∀ x, s' (map K (gQ.baseChange S) x) = map K (gE.baseChange S) (s' x)) ∧
      (∀ t : S, (∀ j k x, s (b.coord j (t * b k) • x) = b.coord j (t * b k) • s x) →
        ∀ x, s' (t • x) = t • s' x) := by
  obtain ⟨sJ, hsJ, hgJ, htJ⟩ := exists_split_baseChange_of_basis b I f s hs
  obtain ⟨sK, hsK, hgK, htK⟩ := exists_split_of_cofinal hIK hKI (f.baseChange S) sJ hsJ
  exact ⟨sK, hsK, fun gQ gE hg ↦ hgK _ _ (hgJ gQ gE hg), fun t ht ↦ htK t (htJ t ht)⟩

end Combined

end Lib.HilbertModularForms.Silliman.ConstTerm
