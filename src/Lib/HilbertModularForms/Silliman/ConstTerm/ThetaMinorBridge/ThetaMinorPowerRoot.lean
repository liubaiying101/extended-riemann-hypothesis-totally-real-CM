module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Henselian.Basic

/-!
# Subfield Descent of Formal `q`-Series `N`-th Roots

Proves `exists_coeff_mem_subfield_of_pow` by lexicographic trace-embedding minimal-support
induction (following `isDomain_formalQSeries`): if `f ≠ 0` in `FormalQSeries F M ℂ` and
`f ^ N = constHom c₁ * F₀` (`N > 0`) with all coefficients of `F₀` in a subfield `S ⊆ ℂ`, then
`constHom (f.coeff ν₀)⁻¹ * f` has all coefficients in `S`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section SubfieldRoot

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma coeff_constHom_mul_q {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (c : R) (f : FormalQSeries F M R) (ν : PosSupport M) :
    (FormalQSeries.constHom c * f).coeff ν = c * f.coeff ν := by
  classical
  change ∑ p ∈ posPairs M ν, (FormalQSeries.constHom c).coeff p.1 * f.coeff p.2 = c * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M, ν)]
  · change (if PosSupport.zero M = PosSupport.zero M then c else 0) * f.coeff ν = c * f.coeff ν
    simp
  · intro p hp hne
    have hp1 : p.1 ≠ PosSupport.zero M := fun h0 ↦ hne (Prod.ext h0 (Subtype.ext (by
      have hsum := FormalQSeries.mem_posPairs.mp hp
      rw [h0] at hsum; simpa [PosSupport.zero] using hsum)))
    change (if p.1 = PosSupport.zero M then c else 0) * f.coeff p.2 = 0; simp [hp1]
  · intro hmt
    exact absurd (FormalQSeries.mem_posPairs (ν := ν).mpr (by
      change (PosSupport.zero M).1 + ν.1 = ν.1; simp [PosSupport.zero])) hmt

private def trPosQ {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M) : ℝ :=
  ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) ν.1

private lemma trPosQ_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M) :
    trPosQ (PosSupport.add a b) = trPosQ a + trPosQ b := by
  simp [trPosQ, PosSupport.add, map_add, Finset.sum_add_distrib]

private lemma finite_posSupport_trPosQ_le (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (B : ℝ) :
    {ν : PosSupport M | trPosQ ν ≤ B}.Finite := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := M.val.2
  have hd : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  let emb (w : InfinitePlace F) := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦
    |emb w (d : F)| * max B 0
  refine ((Embeddings.finite_of_norm_le F ℂ C).preimage
    (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel₀ hd h))).subset ?_
  rintro ν (hν : trPosQ ν ≤ B)
  refine ⟨?_, fun φ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hdmem ν.1 ν.2.1
    change IsIntegral ℤ ((d : F) * ν.1)
    rw [← Algebra.smul_def, ← ha]
    exact NumberField.RingOfIntegers.isIntegral_coe a
  · let w : InfinitePlace F := InfinitePlace.mk φ
    have hnn : 0 ≤ emb w ν.1 := ν.2.2.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    have hle : emb w ν.1 ≤ trPosQ ν := Finset.single_le_sum
      (fun w' _ ↦ ν.2.2.elim (fun h ↦ by simp [h])
        fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w' (IsTotallyReal.isReal w')).le)
      (Finset.mem_univ w)
    have hnorm (x : F) : ‖φ x‖ = |emb w x| := by
      change w x = _
      rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]
    change ‖φ ((d : F) * ν.1)‖ ≤ C
    rw [map_mul, norm_mul, hnorm, hnorm, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (hle.trans (hν.trans (le_max_left _ _))) (abs_nonneg _)).trans
      (Finset.le_sup' (fun w : InfinitePlace F ↦ |emb w (d : F)| * max B 0) (Finset.mem_univ w))

private def nsmulPos {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} : ℕ → PosSupport M → PosSupport M
  | 0, _ => PosSupport.zero M
  | k + 1, ν => PosSupport.add (nsmulPos k ν) ν

/-- Subfield descent of `N`-th roots in `FormalQSeries F M ℂ` via lexicographic trace-embedding
minimal-support induction. -/
theorem exists_coeff_mem_subfield_of_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (S : Subfield ℂ) {f F₀ : FormalQSeries F M ℂ} (hf : f ≠ 0) {N : ℕ} (hN : 0 < N)
    {c₁ : ℂ} (hpow : f ^ N = FormalQSeries.constHom c₁ * F₀)
    (hF₀ : ∀ μ, F₀.coeff μ ∈ S) :
    ∃ (ν₀ μ₀ : PosSupport M), f.coeff ν₀ ≠ 0 ∧ F₀.coeff μ₀ ≠ 0 ∧
      (∀ ν, (f.coeff ν₀)⁻¹ * f.coeff ν ∈ S) ∧
      (FormalQSeries.constHom (f.coeff ν₀)⁻¹ * f) ^ N =
        FormalQSeries.constHom (F₀.coeff μ₀)⁻¹ * F₀ := by
  classical
  let e := Fintype.equivFin (InfinitePlace F)
  let vec (ν : PosSupport M) : Fin (Fintype.card (InfinitePlace F) + 1) → ℝ :=
    Fin.cons (trPosQ ν) fun i ↦
      InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm i)) ν.1
  let key (ν : PosSupport M) : Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ) := toLex (vec ν)
  have vec_inj : Function.Injective vec := fun a b hab ↦ by
    have h0 := congrFun hab (Fin.succ 0); simp only [vec, Fin.cons_succ] at h0
    exact Subtype.ext
      ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm 0))).injective h0)
  have key_add_lt {a₁ a₂ b₁ b₂ : PosSupport M} (h1 : key a₁ ≤ key a₂) (h2 : key b₁ ≤ key b₂)
      (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
      key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂) := by
    let T := Finset.univ.filter fun i ↦ vec a₁ i ≠ vec a₂ i ∨ vec b₁ i ≠ vec b₂ i
    have hTne : T.Nonempty := by
      by_contra hmt; rw [Finset.not_nonempty_iff_eq_empty] at hmt
      have hm (i) : vec a₁ i = vec a₂ i ∧ vec b₁ i = vec b₂ i := by
        simpa [T] using Finset.eq_empty_iff_forall_notMem.mp hmt i
      exact hne.elim (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).1)))
        (fun h ↦ h (vec_inj (funext fun i ↦ (hm i).2)))
    let i₀ := T.min' hTne; have hi₀ := Finset.mem_filter.mp (T.min'_mem hTne)
    have hlt_eq : ∀ j < i₀, vec a₁ j = vec a₂ j ∧ vec b₁ j = vec b₂ j := fun j hj ↦ by
      by_contra! hnot
      exact (Finset.min'_le T j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, by tauto⟩)).not_gt hj
    have hle_at {x y : PosSupport M} (hxy : key x ≤ key y) (heq : ∀ j < i₀, vec x j = vec y j) :
        vec x i₀ ≤ vec y i₀ := by
      rcases eq_or_lt_of_le hxy with h | ⟨j, hj1, hj2⟩
      · exact (congrFun (congrArg ofLex h) i₀).le
      · rcases lt_trichotomy j i₀ with hj | rfl | hj
        · exact absurd (heq j hj) hj2.ne
        · exact hj2.le
        · exact (hj1 i₀ hj).le
    have hadd (x y : PosSupport M) (i) : vec (PosSupport.add x y) i = vec x i + vec y i :=
      Fin.cases (trPosQ_add x y) (fun j ↦ by simp [vec, PosSupport.add, map_add]) i
    refine show ∃ i, (∀ j < i, vec (PosSupport.add a₁ b₁) j = vec (PosSupport.add a₂ b₂) j) ∧
        vec (PosSupport.add a₁ b₁) i < vec (PosSupport.add a₂ b₂) i from
      ⟨i₀, fun j hj ↦ by rw [hadd, hadd, (hlt_eq j hj).1, (hlt_eq j hj).2], by
        rw [hadd, hadd]; rcases hi₀.2 with h | h
        · exact add_lt_add_of_lt_of_le
            (lt_of_le_of_ne (hle_at h1 fun j hj ↦ (hlt_eq j hj).1) h)
            (hle_at h2 fun j hj ↦ (hlt_eq j hj).2)
        · exact add_lt_add_of_le_of_lt
            (hle_at h1 fun j hj ↦ (hlt_eq j hj).1)
            (lt_of_le_of_ne (hle_at h2 fun j hj ↦ (hlt_eq j hj).2) h)⟩
  have exists_min_key (P : PosSupport M → Prop) (hP : ∃ ν, P ν) :
      ∃ ν₀, P ν₀ ∧ ∀ ν, P ν → key ν₀ ≤ key ν := by
    obtain ⟨ν₁, hν₁⟩ := hP
    let T : Set (PosSupport M) := {ν | P ν ∧ trPosQ ν ≤ trPosQ ν₁}
    have hT : T.Finite := (finite_posSupport_trPosQ_le M (trPosQ ν₁)).subset fun _ h ↦ h.2
    obtain ⟨ν₀, hν₀mem, hν₀min⟩ :=
      hT.toFinset.exists_min_image key ⟨ν₁, hT.mem_toFinset.mpr ⟨hν₁, le_rfl⟩⟩
    refine ⟨ν₀, (hT.mem_toFinset.mp hν₀mem).1, fun ν hν ↦
      if hle : trPosQ ν ≤ trPosQ ν₁ then hν₀min ν (hT.mem_toFinset.mpr ⟨hν, hle⟩)
      else le_of_lt (show ∃ j, (∀ k < j, vec ν₀ k = vec ν k) ∧ vec ν₀ j < vec ν j from
        ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
          (hT.mem_toFinset.mp hν₀mem).2.trans_lt (not_le.mp hle)⟩)⟩
  have hne_coeff : ∃ ν, f.coeff ν ≠ 0 := by
    by_contra! h; exact hf (FormalQSeries.ext (funext h))
  obtain ⟨ν₀, hfν₀, hf_min⟩ := exists_min_key (fun ν ↦ f.coeff ν ≠ 0) hne_coeff
  let g : FormalQSeries F M ℂ := FormalQSeries.constHom (f.coeff ν₀)⁻¹ * f
  have hg_coeff (ν) : g.coeff ν = (f.coeff ν₀)⁻¹ * f.coeff ν := coeff_constHom_mul_q _ _ _
  have hg_ν₀ : g.coeff ν₀ = 1 := by rw [hg_coeff, inv_mul_cancel₀ hfν₀]
  have hg_min (ν) (h : g.coeff ν ≠ 0) : key ν₀ ≤ key ν :=
    hf_min ν fun h0 ↦ h (by rw [hg_coeff, h0, mul_zero])
  have hg_pow_lead (k : ℕ) :
      (g ^ k).coeff (nsmulPos k ν₀) = 1 ∧
        ∀ μ, (g ^ k).coeff μ ≠ 0 → key (nsmulPos k ν₀) ≤ key μ := by
    induction k with
    | zero =>
      refine ⟨by change (if PosSupport.zero M = PosSupport.zero M then (1 : ℂ) else 0) = 1; simp,
        fun μ hμ ↦ ?_⟩
      change (if μ = PosSupport.zero M then (1 : ℂ) else 0) ≠ 0 at hμ
      by_cases h0 : μ = PosSupport.zero M
      · rw [h0]; exact le_rfl
      · exact absurd (ite_eq_right h0) hμ
    | succ k ih =>
      rw [pow_succ]
      constructor
      · change ∑ p ∈ posPairs M (PosSupport.add (nsmulPos k ν₀) ν₀),
          (g ^ k).coeff p.1 * g.coeff p.2 = 1
        rw [Finset.sum_eq_single (nsmulPos k ν₀, ν₀)]
        · rw [ih.1, hg_ν₀, one_mul]
        · intro p hp hne
          by_cases h1 : (g ^ k).coeff p.1 = 0; · simp [h1]
          by_cases h2 : g.coeff p.2 = 0; · simp [h2]
          have hlt := key_add_lt (ih.2 p.1 h1) (hg_min p.2 h2)
            (by by_contra! h; exact hne (Prod.ext h.1.symm h.2.symm))
          have hpeq : PosSupport.add p.1 p.2 = PosSupport.add (nsmulPos k ν₀) ν₀ :=
            Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
          exact absurd (hpeq ▸ hlt) (lt_irrefl _)
        · intro hmt; exact absurd (FormalQSeries.mem_posPairs.mpr rfl) hmt
      · intro μ hμ
        obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
        have h1 : (g ^ k).coeff p.1 ≠ 0 := left_ne_zero_of_mul hne
        have h2 : g.coeff p.2 ≠ 0 := right_ne_zero_of_mul hne
        have hpeq : PosSupport.add p.1 p.2 = μ := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
        rw [← hpeq]
        by_cases heq : nsmulPos k ν₀ = p.1 ∧ ν₀ = p.2
        · change key (PosSupport.add (nsmulPos k ν₀) ν₀) ≤ _; rw [heq.1, heq.2]
        · exact (key_add_lt (ih.2 p.1 h1) (hg_min p.2 h2) (by tauto)).le
  let μ₀ := nsmulPos N ν₀
  have hgN : g ^ N = FormalQSeries.constHom ((f.coeff ν₀)⁻¹ ^ N * c₁) * F₀ := by
    dsimp only [g]; rw [mul_pow, ← map_pow, hpow, ← mul_assoc, ← map_mul]
  have hlead_eq : ((f.coeff ν₀)⁻¹ ^ N * c₁) * F₀.coeff μ₀ = 1 := by
    have h1 := congrArg (fun q : FormalQSeries F M ℂ ↦ q.coeff μ₀) hgN
    rw [(hg_pow_lead N).1, coeff_constHom_mul_q] at h1; exact h1.symm
  have hF₀_μ₀ : F₀.coeff μ₀ ≠ 0 := right_ne_zero_of_mul (hlead_eq.symm ▸ one_ne_zero)
  have hc_eq : (f.coeff ν₀)⁻¹ ^ N * c₁ = (F₀.coeff μ₀)⁻¹ := eq_inv_of_mul_eq_one_left hlead_eq
  have hgN' : g ^ N = FormalQSeries.constHom (F₀.coeff μ₀)⁻¹ * F₀ := hc_eq ▸ hgN
  have hgN_S (μ) : (g ^ N).coeff μ ∈ S := by
    rw [hgN', coeff_constHom_mul_q]; exact S.mul_mem (S.inv_mem (hF₀ μ₀)) (hF₀ μ)
  have hg_S (ν) : g.coeff ν ∈ S := by
    by_contra hnot
    obtain ⟨ν_m, hν_m, hmin_m⟩ := exists_min_key (fun ν ↦ g.coeff ν ∉ S) ⟨ν, hnot⟩
    have hνm_ne_ν₀ : ν_m ≠ ν₀ := fun h0 ↦ hν_m (by rw [h0, hg_ν₀]; exact S.one_mem)
    have hlt_mem (α) (hα : key α < key ν_m) : g.coeff α ∈ S := by
      by_contra h; exact hα.not_ge (hmin_m α h)
    have hstep (k : ℕ) :
        (∀ α, key α < key (PosSupport.add (nsmulPos k ν₀) ν_m) → (g ^ (k + 1)).coeff α ∈ S) ∧
        (g ^ (k + 1)).coeff (PosSupport.add (nsmulPos k ν₀) ν_m) -
          ((k + 1 : ℕ) : ℂ) * g.coeff ν_m ∈ S := by
      induction k with
      | zero =>
        have hadd0 : PosSupport.add (nsmulPos 0 ν₀) ν_m = ν_m :=
          Subtype.ext (by simp [nsmulPos, PosSupport.zero, PosSupport.add])
        rw [hadd0, pow_one, Nat.zero_add, Nat.cast_one, one_mul, sub_self]
        exact ⟨hlt_mem, S.zero_mem⟩
      | succ k ih =>
        let μ_k := PosSupport.add (nsmulPos k ν₀) ν_m
        let μ_s := PosSupport.add (nsmulPos (k + 1) ν₀) ν_m
        have hμs_eq : μ_s = PosSupport.add μ_k ν₀ := Subtype.ext (by
          change ((nsmulPos k ν₀).1 + ν₀.1) + ν_m.1 = ((nsmulPos k ν₀).1 + ν_m.1) + ν₀.1; ring)
        constructor
        · intro α hα
          rw [pow_succ]
          refine S.sum_mem fun p hp ↦ ?_
          by_cases h1 : (g ^ (k + 1)).coeff p.1 = 0; · simp [h1, S.zero_mem]
          by_cases h2 : g.coeff p.2 = 0; · simp [h2, S.zero_mem]
          have hpeq : PosSupport.add p.1 p.2 = α := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
          have hp2_lt : key p.2 < key ν_m := by
            by_contra hge; replace hge := le_of_not_gt hge
            by_cases he : nsmulPos (k + 1) ν₀ = p.1 ∧ ν_m = p.2
            · exact hα.ne (by rw [← hpeq, ← he.1, ← he.2])
            · exact (key_add_lt ((hg_pow_lead (k + 1)).2 p.1 h1) hge (by tauto)).not_gt
                (hpeq.symm ▸ hα)
          have hp1_lt : key p.1 < key μ_k := by
            by_contra hge; replace hge := le_of_not_gt hge
            by_cases he : μ_k = p.1 ∧ ν₀ = p.2
            · exact hα.ne (by rw [← hpeq, ← he.1, ← he.2, ← hμs_eq])
            · exact (key_add_lt hge (hg_min p.2 h2) (by tauto)).not_gt
                (by rw [← hμs_eq, hpeq]; exact hα)
          exact S.mul_mem (ih.1 p.1 hp1_lt) (hlt_mem p.2 hp2_lt)
        · rw [pow_succ]
          let q₁ : PosSupport M × PosSupport M := (nsmulPos (k + 1) ν₀, ν_m)
          let q₂ : PosSupport M × PosSupport M := (μ_k, ν₀)
          have hq₁ : q₁ ∈ posPairs M μ_s := FormalQSeries.mem_posPairs.mpr rfl
          have hq₂ : q₂ ∈ posPairs M μ_s :=
            FormalQSeries.mem_posPairs.mpr (congrArg Subtype.val hμs_eq.symm)
          have hq_ne : q₂ ≠ q₁ := fun h ↦ hνm_ne_ν₀ (congrArg Prod.snd h).symm
          have hsum_split : (g ^ (k + 1) * g).coeff μ_s =
              (g ^ (k + 1)).coeff q₁.1 * g.coeff q₁.2 +
              (g ^ (k + 1)).coeff q₂.1 * g.coeff q₂.2 +
              ∑ p ∈ (posPairs M μ_s \ {q₁}) \ {q₂}, (g ^ (k + 1)).coeff p.1 * g.coeff p.2 := by
            change ∑ p ∈ posPairs M μ_s, _ = _
            rw [← Finset.add_sum_erase _ _ hq₁,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hq_ne, hq₂⟩),
              add_assoc, Finset.sdiff_singleton_eq_erase, Finset.sdiff_singleton_eq_erase]
          have hrest : ∑ p ∈ (posPairs M μ_s \ {q₁}) \ {q₂},
              (g ^ (k + 1)).coeff p.1 * g.coeff p.2 ∈ S := by
            refine S.sum_mem fun p hp ↦ ?_
            have hp0 : p ∈ posPairs M μ_s := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1
            have hp_q1 : p ≠ q₁ := by simpa using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).2
            have hp_q2 : p ≠ q₂ := by simpa using (Finset.mem_sdiff.mp hp).2
            by_cases h1 : (g ^ (k + 1)).coeff p.1 = 0; · simp [h1, S.zero_mem]
            by_cases h2 : g.coeff p.2 = 0; · simp [h2, S.zero_mem]
            have hpeq : PosSupport.add p.1 p.2 = μ_s := Subtype.ext (FormalQSeries.mem_posPairs.mp hp0)
            have hp2_lt : key p.2 < key ν_m := by
              by_contra hge; replace hge := le_of_not_gt hge
              have hne : nsmulPos (k + 1) ν₀ ≠ p.1 ∨ ν_m ≠ p.2 := by
                by_contra! h; exact hp_q1 (Prod.ext h.1.symm h.2.symm)
              exact (key_add_lt ((hg_pow_lead (k + 1)).2 p.1 h1) hge hne).ne (congrArg key hpeq.symm)
            have hp1_lt : key p.1 < key μ_k := by
              by_contra hge; replace hge := le_of_not_gt hge
              have hne : μ_k ≠ p.1 ∨ ν₀ ≠ p.2 := by
                by_contra! h; exact hp_q2 (Prod.ext h.1.symm h.2.symm)
              exact (key_add_lt hge (hg_min p.2 h2) hne).ne
                (congrArg key (hμs_eq.symm.trans hpeq.symm))
            exact S.mul_mem (ih.1 p.1 hp1_lt) (hlt_mem p.2 hp2_lt)
          rw [hsum_split, (hg_pow_lead (k + 1)).1, one_mul, hg_ν₀, mul_one]
          have hrew : g.coeff ν_m + (g ^ (k + 1)).coeff μ_k +
              ∑ p ∈ (posPairs M μ_s \ {q₁}) \ {q₂}, (g ^ (k + 1)).coeff p.1 * g.coeff p.2 -
              ((k + 1 + 1 : ℕ) : ℂ) * g.coeff ν_m =
              ((g ^ (k + 1)).coeff μ_k - ((k + 1 : ℕ) : ℂ) * g.coeff ν_m) +
              ∑ p ∈ (posPairs M μ_s \ {q₁}) \ {q₂}, (g ^ (k + 1)).coeff p.1 * g.coeff p.2 := by
            push_cast; ring
          rw [hrew]; exact S.add_mem ih.2 hrest
    have hsub := (hstep (N - 1)).2
    rw [Nat.sub_add_cancel hN] at hsub
    have hNmul : (N : ℂ) * g.coeff ν_m ∈ S := by
      have := S.sub_mem (hgN_S (PosSupport.add (nsmulPos (N - 1) ν₀) ν_m)) hsub
      simpa only [sub_sub_cancel] using this
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hgmem : g.coeff ν_m ∈ S := by
      simpa only [inv_mul_cancel_left₀ hNne] using S.mul_mem (S.inv_mem (natCast_mem S N)) hNmul
    exact hν_m hgmem
  exact ⟨ν₀, μ₀, hfν₀, hF₀_μ₀, fun ν ↦ by simpa only [hg_coeff] using hg_S ν, hgN'⟩

end SubfieldRoot

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
