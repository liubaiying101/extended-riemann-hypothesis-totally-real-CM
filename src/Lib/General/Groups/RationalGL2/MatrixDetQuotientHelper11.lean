module

public import Lib.General.Groups.RationalGL2.MatrixDetQuotientHelper10
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 11 for `MatrixDetQuotient`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixDetQuotientHelper

universe u

section

variable (k : Type u) [Field k]

lemma pathEdges_countP {r : ℕ} (a : Fin r) (l : List (Fin r)) (v : Fin r) :
    (pathEdges a l).countP (fun e ↦ e.1 = v) + (if l.getLastD a = v then 1 else 0) =
      (pathEdges a l).countP (fun e ↦ e.2 = v) + (if a = v then 1 else 0) := by
  induction l generalizing a with
  | nil => simp [pathEdges]
  | cons b t ih =>
    have h := ih b
    cases t with
    | nil =>
      simp only [pathEdges, List.countP_cons, List.countP_nil, List.getLastD]
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb]
    | cons c t' =>
      have hlast : (b :: c :: t').getLastD a = (c :: t').getLastD b := rfl
      simp only [pathEdges, List.countP_cons] at h ⊢
      rw [hlast]
      by_cases ha : a = v <;> by_cases hb : b = v <;> simp [ha, hb] at h ⊢
      all_goals omega

lemma getLastD_append_cons {α : Type*} (pre suf : List α) (a x : α) :
    (pre ++ x :: suf).getLastD a = suf.getLastD x := by
  induction pre generalizing a with
  | nil => exact List.getLastD_cons
  | cons y pre' ih => rw [List.cons_append, List.getLastD_cons, ih y]

lemma exists_cycle_in_eulerian {r : ℕ} (E : Multiset (Fin r × Fin r))
    (hne : E ≠ 0)
    (hbal : ∀ v : Fin r, E.countP (fun e ↦ e.1 = v) = E.countP (fun e ↦ e.2 = v)) :
    ∃ (i : Fin r) (t : List (Fin r)),
      (wordCycleEdges i t : Multiset (Fin r × Fin r)) ≤ E := by
  obtain ⟨⟨u₀, u₁⟩, hu_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hwalk : ∀ (rem : ℕ) (l : List (Fin r)),
      u₀ ∉ l → l.Nodup → r ≤ rem + l.length →
      (pathEdges u₀ l : Multiset (Fin r × Fin r)) ≤ E →
      ∃ (i : Fin r) (t : List (Fin r)),
        (wordCycleEdges i t : Multiset (Fin r × Fin r)) ≤ E := by
    intro rem
    induction rem with
    | zero =>
      intro l hu_nmem hl_nodup hlen _
      exfalso
      have hcard : (insert u₀ l.toFinset).card ≤ r := by
        simpa using Finset.card_le_univ (insert u₀ l.toFinset)
      rw [Finset.card_insert_of_notMem (by simpa using hu_nmem),
        List.toFinset_card_of_nodup hl_nodup] at hcard
      omega
    | succ rem ih =>
      intro l hu_nmem hl_nodup hlen hle
      let cur := l.getLastD u₀
      let P : Multiset (Fin r × Fin r) := ↑(pathEdges u₀ l)
      have hcur_out : (E - P).countP (fun e ↦ e.1 = cur) > 0 := by
        by_cases hcur0 : cur = u₀
        · have hl_nil : l = [] := by
            cases l with
            | nil => rfl
            | cons a t =>
              exfalso
              apply hu_nmem
              have hmem : (a :: t).getLastD u₀ ∈ a :: t := List.getLast_mem (List.cons_ne_nil a t)
              rw [show (a :: t).getLastD u₀ = cur from rfl, hcur0] at hmem
              exact hmem
          have hP_zero : P = 0 := by simp [P, hl_nil, pathEdges]
          rw [hP_zero, tsub_zero]
          exact Multiset.countP_pos.mpr ⟨(u₀, u₁), hu_mem, hcur0.symm⟩
        · have h1 : E.countP (fun e ↦ e.1 = cur) = (E - P).countP (fun e ↦ e.1 = cur) +
              P.countP (fun e ↦ e.1 = cur) := by
            rw [← Multiset.countP_add, tsub_add_cancel_of_le hle]
          have h2 : E.countP (fun e ↦ e.2 = cur) = (E - P).countP (fun e ↦ e.2 = cur) +
              P.countP (fun e ↦ e.2 = cur) := by
            rw [← Multiset.countP_add, tsub_add_cancel_of_le hle]
          have hdeg : P.countP (fun e ↦ e.1 = cur) + 1 = P.countP (fun e ↦ e.2 = cur) := by
            have hpc := pathEdges_countP u₀ l cur
            have hP1 : P.countP (fun e ↦ e.1 = cur) = (pathEdges u₀ l).countP (fun e ↦ e.1 = cur) := by
              simp only [P, Multiset.coe_countP]
            have hP2 : P.countP (fun e ↦ e.2 = cur) = (pathEdges u₀ l).countP (fun e ↦ e.2 = cur) := by
              simp only [P, Multiset.coe_countP]
            rw [hP1, hP2]
            change (List.countP (fun e ↦ decide (e.1 = cur)) (pathEdges u₀ l) +
                if cur = cur then 1 else 0) =
              List.countP (fun e ↦ decide (e.2 = cur)) (pathEdges u₀ l) +
                if u₀ = cur then 1 else 0 at hpc
            have hne : ¬ (u₀ = cur) := Ne.symm hcur0
            simp only [ite_true, hne, ite_false, add_zero] at hpc
            exact hpc
          have hbal_cur := hbal cur
          omega
      obtain ⟨e, hmem_rem, he_eq⟩ := Multiset.countP_pos.mp hcur_out
      have h1 : e.1 = cur := by simpa using he_eq
      let nxt := e.2
      have he : e = (cur, nxt) := Prod.ext h1 rfl
      rw [he] at hmem_rem
      have hstep : P + {(cur, nxt)} ≤ E :=
        add_le_of_le_tsub_left_of_le hle (Multiset.singleton_le.mpr hmem_rem)
      by_cases h_in : nxt = u₀ ∨ nxt ∈ l
      · rcases h_in with hnxt0 | hnxt_l
        · refine ⟨u₀, l.reverse, ?_⟩
          rw [wordCycleEdges_reverse]
          simpa [P, cur, hnxt0] using hstep
        · obtain ⟨pre, suf, rfl⟩ := List.append_of_mem hnxt_l
          have hlast_eq : (pre ++ nxt :: suf).getLastD u₀ = suf.getLastD nxt :=
            getLastD_append_cons pre suf u₀ nxt
          have hcyc : (pathEdges nxt suf : Multiset (Fin r × Fin r)) +
                ({(suf.getLastD nxt, nxt)} : Multiset (Fin r × Fin r)) ≤
              P + {(cur, nxt)} := by
            simp only [P, pathEdges_append_cons, cur, hlast_eq]
            have hsub : (pathEdges nxt suf : Multiset (Fin r × Fin r)) +
                  ({(suf.getLastD nxt, nxt)} : Multiset (Fin r × Fin r)) ≤
                ((pathEdges u₀ pre : Multiset (Fin r × Fin r)) + {(pre.getLastD u₀, nxt)}) +
                  ((pathEdges nxt suf : Multiset (Fin r × Fin r)) + {(suf.getLastD nxt, nxt)}) :=
              le_add_of_nonneg_left (Multiset.zero_le _)
            simp
          refine ⟨nxt, suf.reverse, ?_⟩
          rw [wordCycleEdges_reverse]
          exact hcyc.trans hstep
      · push Not at h_in
        have hlen' : r ≤ rem + (l ++ [nxt]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hnodup' : (l ++ [nxt]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hl_nodup, List.nodup_singleton nxt, ?_⟩
          intro x hx y hy hxy
          rw [List.mem_singleton] at hy
          subst hy; exact h_in.2 (hxy ▸ hx)
        exact ih (l ++ [nxt]) (by simp [Ne.symm h_in.1, hu_nmem]) hnodup' hlen'
          ((pathEdges_append_singleton u₀ nxt l).symm ▸ hstep)
  exact hwalk r [] (by simp) List.nodup_nil (by simp) (by simp [pathEdges])

lemma eulerian_multiset_lift {r : ℕ} (E : Multiset (Fin r × Fin r))
    (hbal : ∀ v : Fin r, E.countP (fun e ↦ e.1 = v) = E.countP (fun e ↦ e.2 = v)) :
    ∃ g : matrixCoordRing k r,
      g.IsHomogeneous E.card ∧ g ∈ traceDetSubalgebra k r ∧
        segreMultiAlgHom k r g = (E.map fun e ↦ vecCovecPairing k e.1 e.2).prod := by
  suffices h : ∀ (n : ℕ) (E : Multiset (Fin r × Fin r)), E.card ≤ n →
      (∀ v : Fin r, E.countP (fun e ↦ e.1 = v) = E.countP (fun e ↦ e.2 = v)) →
      ∃ g : matrixCoordRing k r,
        g.IsHomogeneous E.card ∧ g ∈ traceDetSubalgebra k r ∧
          segreMultiAlgHom k r g = (E.map fun e ↦ vecCovecPairing k e.1 e.2).prod from
    h E.card E le_rfl hbal
  intro n
  induction n with
  | zero =>
    intro E hn _
    have hE : E = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hn)
    subst hE
    exact ⟨1, MvPolynomial.isHomogeneous_one _ _, Subalgebra.one_mem _, by simp⟩
  | succ n ih =>
    intro E hn hbal
    by_cases hE0 : E = 0
    · subst hE0
      exact ⟨1, MvPolynomial.isHomogeneous_one _ _, Subalgebra.one_mem _, by simp⟩
    · obtain ⟨i, t, hle⟩ := exists_cycle_in_eulerian E hE0 hbal
      let C : Multiset (Fin r × Fin r) := ↑(wordCycleEdges i t)
      have hC_bal : ∀ v : Fin r, C.countP (fun e ↦ e.1 = v) = C.countP (fun e ↦ e.2 = v) := by
        intro v
        have heq' : C = ↑(pathEdges i t.reverse) + {(t.reverse.getLastD i, i)} := by
          dsimp [C]; simpa using wordCycleEdges_reverse i t.reverse
        rw [heq', Multiset.countP_add, Multiset.countP_add]
        simp_rw [← Multiset.coe_singleton, Multiset.coe_countP]
        simp only [List.countP_cons, List.countP_nil, zero_add, decide_eq_true_eq]
        exact pathEdges_countP i t.reverse v
      let E' := E - C
      have hE_eq : E = C + E' := (add_tsub_cancel_of_le hle).symm
      have hcard_pos : 0 < C.card := by
        simp [C, wordCycleEdges_length]
      have hE'_card : E'.card ≤ n := by
        have h := congrArg Multiset.card hE_eq
        rw [Multiset.card_add] at h
        omega
      have hE'_bal : ∀ v : Fin r, E'.countP (fun e ↦ e.1 = v) = E'.countP (fun e ↦ e.2 = v) := by
        intro v
        have h1 := hbal v
        have h2 := hC_bal v
        rw [hE_eq, Multiset.countP_add, Multiset.countP_add] at h1
        omega
      obtain ⟨g', hg'_deg, hg'_mem, hg'_seg⟩ := ih E' hE'_card hE'_bal
      refine ⟨matTrWord k (i :: t) * g', ?_, ?_, ?_⟩
      · have hdeg1 := matTrWord_isHomogeneous k (i :: t) (List.cons_ne_nil i t)
        have hlen : (i :: t).length = C.card := by
          simp [C, wordCycleEdges_length]
        rw [hE_eq, Multiset.card_add, ← hlen]
        exact hdeg1.mul hg'_deg
      · exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inr ⟨i :: t, rfl⟩)) hg'_mem
      · rw [map_mul, segreMultiAlgHom_matTrWord, hg'_seg, hE_eq, Multiset.map_add,
          Multiset.prod_add]
        rfl

noncomputable def vecCovecXDeg {r : ℕ}
    (s : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2)) →₀ ℕ) (i : Fin r) : ℕ :=
  s (Sum.inl (i, 0)) + s (Sum.inl (i, 1))

noncomputable def vecCovecYDeg {r : ℕ}
    (s : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2)) →₀ ℕ) (i : Fin r) : ℕ :=
  s (Sum.inr (i, 0)) + s (Sum.inr (i, 1))

lemma vecCovecDeg_pairing_prod {r : ℕ} (E : Multiset (Fin r × Fin r))
    {s : ((Fin r × Fin 2) ⊕ (Fin r × Fin 2)) →₀ ℕ}
    (hs : s ∈ (E.map fun e ↦ vecCovecPairing k e.1 e.2).prod.support) :
    (∀ i : Fin r, vecCovecXDeg s i = E.countP (fun e ↦ e.1 = i)) ∧
      (∀ i : Fin r, vecCovecYDeg s i = E.countP (fun e ↦ e.2 = i)) := by
  induction E using Multiset.induction generalizing s with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, MvPolynomial.support_one,
      Finset.mem_singleton] at hs
    subst hs
    simp [vecCovecXDeg, vecCovecYDeg]
  | @cons e E ih =>
    rw [Multiset.map_cons, Multiset.prod_cons] at hs
    obtain ⟨s₁, hs₁, s₂, hs₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hs)
    obtain ⟨hx₂, hy₂⟩ := ih hs₂
    have hp : s₁ = Finsupp.single (Sum.inl (e.1, 0)) 1 + Finsupp.single (Sum.inr (e.2, 0)) 1 ∨
        s₁ = Finsupp.single (Sum.inl (e.1, 1)) 1 + Finsupp.single (Sum.inr (e.2, 1)) 1 := by
      rw [vecCovecPairing] at hs₁
      rcases Finset.mem_union.mp (MvPolynomial.support_add hs₁) with h0 | h1
      · left
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at h0
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h0)
      · right
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul] at h1
        exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h1)
    rcases hp with rfl | rfl <;> constructor <;> intro i
    · rw [Multiset.countP_cons]
      have h := hx₂ i
      by_cases he : e.1 = i <;>
        simp [vecCovecXDeg, he, Finsupp.add_apply] at h ⊢ <;> omega
    · rw [Multiset.countP_cons]
      have h := hy₂ i
      by_cases he : e.2 = i <;>
        simp [vecCovecYDeg, he, Finsupp.add_apply] at h ⊢ <;> omega
    · rw [Multiset.countP_cons]
      have h := hx₂ i
      by_cases he : e.1 = i <;>
        simp [vecCovecXDeg, he, Finsupp.add_apply] at h ⊢ <;> omega
    · rw [Multiset.countP_cons]
      have h := hy₂ i
      by_cases he : e.2 = i <;>
        simp [vecCovecYDeg, he, Finsupp.add_apply] at h ⊢ <;> omega

end

end MatrixDetQuotientHelper

end RationalGL2
