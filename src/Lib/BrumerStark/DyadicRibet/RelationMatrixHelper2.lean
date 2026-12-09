module

public import Lib.BrumerStark.AxiomDefs
import Lib.BrumerStark.Core.FittingBridge
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 2 for `RelationMatrix`: Fitting Multilinearity and Augmented Block Determinants
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.RelationMatrixHelper

section FittingAndBlocks

lemma det_mem_ideal_of_rows_in_span {R : Type*} [CommRing R] {n : Type*} [Fintype n]
    [DecidableEq n] (I : Ideal R) (E : Set (n → R))
    (hE : ∀ M : Matrix n n R, (∀ i, M i ∈ E) → M.det ∈ I)
    (M : Matrix n n R) (hM : ∀ i, M i ∈ Submodule.span R E) :
    M.det ∈ I := by
  classical
  suffices ∀ (s : Finset n) (M : Matrix n n R),
      (∀ i ∈ s, M i ∈ Submodule.span R E) → (∀ i ∉ s, M i ∈ E) → M.det ∈ I by
    exact this Finset.univ M (fun i _ ↦ hM i) (fun i hi ↦ (hi (Finset.mem_univ i)).elim)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ hnot
    exact hE M fun i ↦ hnot i (Finset.notMem_empty i)
  | @insert a s ha ih =>
    intro M hspan hnot
    have ha_span : M a ∈ Submodule.span R E := hspan a (Finset.mem_insert_self a s)
    have hrest_span : ∀ i ∈ s, M i ∈ Submodule.span R E :=
      fun i hi ↦ hspan i (Finset.mem_insert_of_mem hi)
    have hrest_not : ∀ i, i ≠ a → i ∉ s → M i ∈ E :=
      fun i hia his ↦ hnot i (by simp [hia, his])
    have hind : ∀ v ∈ Submodule.span R E, (M.updateRow a v).det ∈ I := by
      intro v hv
      refine Submodule.span_induction (p := fun v _ ↦ (M.updateRow a v).det ∈ I)
        (fun x hx ↦ ?_)
        (by
          rw [Matrix.det_eq_zero_of_row_eq_zero a (by simp)]
          exact Ideal.zero_mem I)
        (fun x y _ _ hx hy ↦ by
          rw [Matrix.det_updateRow_add]
          exact Ideal.add_mem I hx hy)
        (fun c x _ hx ↦ by
          rw [Matrix.det_updateRow_smul]
          exact Ideal.mul_mem_left I c hx) hv
      exact ih (M.updateRow a x)
        (fun i hi ↦ by
          have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
          rw [Matrix.updateRow_ne hia]; exact hrest_span i hi)
        (fun i hi ↦ by
          by_cases hia : i = a
          · subst hia; rw [Matrix.updateRow_self]; exact hx
          · rw [Matrix.updateRow_ne hia]; exact hrest_not i hia hi)
    have hupd : M.updateRow a (M a) = M := Matrix.updateRow_eq_self M a
    rw [← hupd]
    exact hind (M a) ha_span

lemma mem_I_of_surj_span_det {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] {n : Type*} [Fintype n] [DecidableEq n]
    (I : Ideal R) (f : (n → R) →ₗ[R] N) (hf : Function.Surjective f) (E : Set (n → R))
    (hker : LinearMap.ker f = Submodule.span R E)
    (hE : ∀ M : Matrix n n R, (∀ i, M i ∈ E) → M.det ∈ I) :
    ∀ x : R, MemFittingIdealZero R N x → x ∈ I := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · intro x _
    exact Subsingleton.elim x 0 ▸ Ideal.zero_mem I
  let e : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let eLin : (Fin (Fintype.card n) → R) ≃ₗ[R] (n → R) := LinearEquiv.funCongrLeft R R e
  let f' : (Fin (Fintype.card n) → R) →ₗ[R] N := f.comp eLin.toLinearMap
  have hf' : Function.Surjective f' := hf.comp eLin.surjective
  intro x hx
  have hx' : x ∈ TauCeti.fittingIdeal R N 0 := mem_fittingIdeal_of_memFittingIdealZero hx
  rw [TauCeti.fittingIdeal_eq_minorsIdeal_ker hf', Module.finrank_fin_fun, Nat.sub_zero] at hx'
  refine (Submodule.minorsIdeal_le_iff.mpr ?_) hx'
  intro g v hv
  have hfac : (Matrix.of fun i j ↦ g j (v i)) =
      (Matrix.of fun i k ↦ v i k) * (Matrix.of fun k j ↦ g j (Pi.single k 1)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply]
    conv_lhs => rw [show v i = ∑ k, v i k • Pi.single k (1 : R) by
      ext l; simp [Finset.sum_apply, Pi.single_apply]]
    simp [map_sum, map_smul]
  rw [hfac, Matrix.det_mul]
  refine Ideal.mul_mem_right _ _ ?_
  let M : Matrix n n R := Matrix.of fun i j ↦ v (e i) (e j)
  have hdet_eq : (Matrix.of fun i k ↦ v i k).det = M.det := by
    have hsub : M = (Matrix.of fun i k ↦ v i k).submatrix e e := rfl
    rw [hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  refine det_mem_ideal_of_rows_in_span I E hE M fun i ↦ ?_
  have hvi : eLin (v (e i)) ∈ LinearMap.ker f := by
    have := hv (e i)
    simpa [f', LinearMap.mem_ker] using this
  rw [hker] at hvi
  exact hvi

lemma mem_I_of_aug_block_det {R : Type*} [CommRing R] {ι α β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (I : Ideal R) (D : Matrix ι ι R) (M₀ : Matrix α α R)
    (eRow eCol : ι ≃ α ⊕ β) (rowAdd : α → β → R)
    (hBR : ∀ b₁ b₂ : β,
      D (eRow.symm (Sum.inr b₁)) (eCol.symm (Sum.inr b₂)) = if b₁ = b₂ then 1 else 0)
    (hTR : ∀ (a : α) (b : β),
      D (eRow.symm (Sum.inl a)) (eCol.symm (Sum.inr b)) + rowAdd a b = 0)
    (hTL : ∀ a₁ a₂ : α,
      D (eRow.symm (Sum.inl a₁)) (eCol.symm (Sum.inl a₂)) +
        ∑ b : β, rowAdd a₁ b * D (eRow.symm (Sum.inr b)) (eCol.symm (Sum.inl a₂)) = M₀ a₁ a₂)
    (hD : D.det ∈ I) :
    M₀.det ∈ I := by
  let D' : Matrix (α ⊕ β) (α ⊕ β) R := D.submatrix eRow.symm eCol.symm
  let U : Matrix (α ⊕ β) (α ⊕ β) R :=
    Matrix.fromBlocks (1 : Matrix α α R) (Matrix.of rowAdd) (0 : Matrix β α R) (1 : Matrix β β R)
  have hU : U.det = 1 := by
    simp [U]
  have hUD : U * D' =
      Matrix.fromBlocks M₀ 0
        (Matrix.of fun b a ↦ D (eRow.symm (Sum.inr b)) (eCol.symm (Sum.inl a))) 1 := by
    ext r c
    rcases r with a₁ | b₁ <;> rcases c with a₂ | b₂
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, D', Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact hTL a₁ a₂
    · simp only [Matrix.mul_apply, Fintype.sum_sum_type, U, D', Matrix.submatrix_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.one_apply,
        Matrix.zero_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hsum : ∑ b : β, rowAdd a₁ b * D (eRow.symm (Sum.inr b)) (eCol.symm (Sum.inr b₂)) =
          rowAdd a₁ b₂ := by
        simp [hBR]
      rw [hsum]
      exact hTR a₁ b₂
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, U, D', Matrix.one_apply]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, U, D', Matrix.one_apply, hBR]
  have hM0_eq : M₀.det = D'.det := by
    have h1 : (U * D').det = M₀.det := by
      rw [hUD, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    rw [Matrix.det_mul, hU, one_mul] at h1
    exact h1.symm
  let σ : Equiv.Perm ι := eCol.trans eRow.symm
  have hD'_eq : D'.det = (Equiv.Perm.sign σ : R) * D.det := by
    have hsub : D' = (D.submatrix σ id).submatrix eCol.symm eCol.symm := by
      ext r c; simp [D', σ]
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute]
  rw [hM0_eq, hD'_eq]
  exact Ideal.mul_mem_left I _ hD

end FittingAndBlocks

end Lib.BrumerStark.DyadicRibet.RelationMatrixHelper
