module

public import Lib.HilbertGalois.Quaternion.QuadBaseChangeLocalDefs
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted
import Mathlib.Tactic.TypeStar

/-!
# Restricted-product factorization with `commensIndex` local weights

* `commensIndex_of_le`: for `B ≤ A`, `commensIndex A B = [A : B]`.
* `restricted_doubleCoset_sum_factor_commens`: variant of `restricted_doubleCoset_sum_factor` whose
  local weights are `commensIndex (ML i) (TL i ⊓ KL i^q)`, valid when every local stabilizer
  `TL i ⊓ KL i^g` (`i ∈ S`) lies in `ML i`.
-/

@[expose] public section
noncomputable section

open scoped Classical

namespace Lib.HilbertGalois

/-- For `B ≤ A`, the commensurability index `commensIndex A B` is the index `[A : B]`. -/
theorem commensIndex_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : B ≤ A) :
    commensIndex A B = (Nat.card (A ⧸ B.subgroupOf A) : ℂ) := by
  have h1 : Nat.card (↥B ⧸ (⊤ : Subgroup ↥B)) = 1 := Subgroup.index_top
  unfold commensIndex
  rw [inf_eq_right.mpr h, Subgroup.subgroupOf_self, h1, Nat.cast_one, div_one]

/-- `restricted_doubleCoset_sum_factor` with local weights `commensIndex (ML i) (TL i ⊓ KL i^q)`,
assuming every local stabilizer `TL i ⊓ KL i^g` for `i ∈ S` lies in `ML i`. -/
theorem restricted_doubleCoset_sum_factor_commens {A : Type*} [Group A] {ι : Type*}
    {G : ι → Type*} [∀ i, Group (G i)] (π : ∀ i, A →* G i) (TL KL ML : ∀ i, Subgroup (G i))
    (T K M : Subgroup A) (hT : ∀ a, a ∈ T ↔ ∀ i, π i a ∈ TL i)
    (hK : ∀ a, a ∈ K ↔ ∀ i, π i a ∈ KL i) (hM : ∀ a, a ∈ M ↔ ∀ i, π i a ∈ ML i)
    (hreal : ∀ (s : Finset ι) (g : ∀ i, G i), ∃ a : A, ∀ i, π i a = if i ∈ s then g i else 1)
    (hfinK : ∀ a : A, {i | π i a ∉ KL i}.Finite)
    (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (S : Finset ι) (hMoff : ∀ i ∉ S, ML i ≤ TL i ⊓ KL i)
    (hUM : ∀ i ∈ S, ∀ g : G i, TL i ⊓ (KL i).map (MulAut.conj g).toMonoidHom ≤ ML i)
    (fL : ∀ i, G i → ℂ) (f : A → ℂ)
    (hf_T : ∀ t ∈ T, ∀ x : A, f (t * x) = f x) (hf_K : ∀ k ∈ K, ∀ x : A, f (x * k) = f x)
    (hf_supp : ∀ a, f a ≠ 0 → ∀ i ∉ S, ∃ t ∈ TL i, ∃ k ∈ KL i, π i a = t * k)
    (hf_eval : ∀ a, (∀ i ∉ S, π i a ∈ KL i) → f a = ∏ i ∈ S, fL i (π i a))
    (hsuppL : ∀ i ∈ S,
      {q : DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i)) | fL i q.out ≠ 0}.Finite) :
    ∑' q : DoubleCoset.Quotient (T : Set A) (K : Set A),
        (Nat.card (M ⧸ (T ⊓ K.map (MulAut.conj q.out).toMonoidHom).subgroupOf M) : ℂ) *
          f q.out =
      ∏ i ∈ S, ∑' q : DoubleCoset.Quotient (TL i : Set (G i)) (KL i : Set (G i)),
        commensIndex (ML i) (TL i ⊓ (KL i).map (MulAut.conj q.out).toMonoidHom) * fL i q.out := by
  rw [restricted_doubleCoset_sum_factor π TL KL ML T K M hT hK hM hreal hfinK hT_comm S hMoff fL f
    hf_T hf_K hf_supp hf_eval hsuppL]
  refine Finset.prod_congr rfl fun i hi ↦ tsum_congr fun q ↦ ?_
  rw [commensIndex_of_le (hUM i hi q.out)]

end Lib.HilbertGalois
