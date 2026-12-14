module

public import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Closedness of `K` inside `FractionRing (FormalQSeries F M K)`

Proves `isAlgClosedIn_fractionRing_formalQSeries`: for any totally real number field `F`,
fractional ideal `M`, and field `K`, every element of `FractionRing (FormalQSeries F M K)`
integral over `K` lies in `Set.range (algebraMap K _)`.
-/

@[expose] public section

noncomputable section

open NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section FormalQSeriesAlgClosed

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private def trPos' {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (ν : PosSupport M) : ℝ :=
  ∑ w : InfinitePlace F, InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w) ν.1

private lemma trPos'_add {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (a b : PosSupport M) :
    trPos' (PosSupport.add a b) = trPos' a + trPos' b := by
  simp [trPos', PosSupport.add, map_add, Finset.sum_add_distrib]

private lemma finite_posSupport_trace_le' (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (B : ℝ) :
    {ν : PosSupport M | trPos' ν ≤ B}.Finite := by
  classical
  obtain ⟨d, hd0, hdmem⟩ := M.val.2
  have hd : (d : F) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hd0
  let emb (w : InfinitePlace F) := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal w)
  let C : ℝ := Finset.univ.sup' Finset.univ_nonempty fun w : InfinitePlace F ↦
    |emb w (d : F)| * max B 0
  refine ((Embeddings.finite_of_norm_le F ℂ C).preimage
    (fun _ _ _ _ h ↦ Subtype.ext (mul_left_cancel₀ hd h))).subset ?_
  rintro ν (hν : trPos' ν ≤ B); refine ⟨?_, fun φ ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hdmem ν.1 ν.2.1; change IsIntegral ℤ ((d : F) * ν.1)
    rw [← Algebra.smul_def, ← ha]; exact NumberField.RingOfIntegers.isIntegral_coe a
  · let w : InfinitePlace F := InfinitePlace.mk φ
    have hnn : 0 ≤ emb w ν.1 := ν.2.2.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (IsTotallyReal.isReal w)).le
    have hle : emb w ν.1 ≤ trPos' ν := Finset.single_le_sum (fun w' _ ↦ ν.2.2.elim
      (fun h ↦ by simp [h]) fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w'
        (IsTotallyReal.isReal w')).le) (Finset.mem_univ w)
    have hnorm (x : F) : ‖φ x‖ = |emb w x| := by
      change w x = _
      rw [← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal w), Real.norm_eq_abs]
    change ‖φ ((d : F) * ν.1)‖ ≤ C; rw [map_mul, norm_mul, hnorm, hnorm, abs_of_nonneg hnn]
    exact (mul_le_mul_of_nonneg_left (hle.trans (hν.trans (le_max_left _ _))) (abs_nonneg _)).trans
      (Finset.le_sup' (fun w : InfinitePlace F ↦ |emb w (d : F)| * max B 0) (Finset.mem_univ w))

private lemma formalQSeries_lex_order (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ key : PosSupport M → Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ),
      Function.Injective key ∧
      (∀ x y : PosSupport M, key (PosSupport.add x y) = key x + key y) ∧
      (∀ (a₁ a₂ b₁ b₂ : PosSupport M), key a₁ ≤ key a₂ → key b₁ ≤ key b₂ →
        (a₁ ≠ a₂ ∨ b₁ ≠ b₂) → key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂)) ∧
      (∀ {R : Type*} [CommRing R] (s : FormalQSeries F M R), s ≠ 0 →
        ∃ ν₀ : PosSupport M, s.coeff ν₀ ≠ 0 ∧ ∀ ν, s.coeff ν ≠ 0 → key ν₀ ≤ key ν) := by
  classical
  let e := Fintype.equivFin (InfinitePlace F)
  let vec (ν : PosSupport M) : Fin (Fintype.card (InfinitePlace F) + 1) → ℝ :=
    Fin.cons (trPos' ν) fun i ↦
      InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm i)) ν.1
  let key (ν : PosSupport M) : Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ) := toLex (vec ν)
  have vec_inj : Function.Injective vec := fun a b hab ↦ by
    have h0 := congrFun hab (Fin.succ 0)
    simp only [vec, Fin.cons_succ] at h0
    exact Subtype.ext
      ((InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (e.symm 0))).injective h0)
  have key_inj : Function.Injective key := toLex.injective.comp vec_inj
  have hadd (x y : PosSupport M) : key (PosSupport.add x y) = key x + key y := by
    apply ofLex.injective
    ext i
    change vec (PosSupport.add x y) i = vec x i + vec y i
    exact Fin.cases (trPos'_add x y) (fun j ↦ by simp [vec, PosSupport.add, map_add]) i
  have hadd_lt (a₁ a₂ b₁ b₂ : PosSupport M) (h1 : key a₁ ≤ key a₂) (h2 : key b₁ ≤ key b₂)
      (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) : key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂) := by
    rw [hadd, hadd]
    rcases hne with h | h
    · exact add_lt_add_of_lt_of_le (lt_of_le_of_ne h1 fun heq ↦ h (key_inj heq)) h2
    · exact add_lt_add_of_le_of_lt h1 (lt_of_le_of_ne h2 fun heq ↦ h (key_inj heq))
  refine ⟨key, key_inj, hadd, hadd_lt, ?_⟩
  intro R _ s hs
  obtain ⟨ν₁, hν₁⟩ : ∃ ν, s.coeff ν ≠ 0 := by
    by_contra! h; exact hs (FormalQSeries.ext (funext h))
  let T : Set (PosSupport M) := {ν | s.coeff ν ≠ 0 ∧ trPos' ν ≤ trPos' ν₁}
  have hT : T.Finite := (finite_posSupport_trace_le' M (trPos' ν₁)).subset fun _ h ↦ h.2
  obtain ⟨ν₀, hν₀mem, hν₀min⟩ := hT.toFinset.exists_min_image key
    ⟨ν₁, hT.mem_toFinset.mpr ⟨hν₁, le_rfl⟩⟩
  refine ⟨ν₀, (hT.mem_toFinset.mp hν₀mem).1, fun ν hν ↦ ?_⟩
  by_cases hle : trPos' ν ≤ trPos' ν₁
  · exact hν₀min ν (hT.mem_toFinset.mpr ⟨hν, hle⟩)
  · exact le_of_lt (show ∃ j, (∀ k < j, vec ν₀ k = vec ν k) ∧ vec ν₀ j < vec ν j from
      ⟨0, fun j hj ↦ absurd hj (Fin.not_lt_zero j),
        (hT.mem_toFinset.mp hν₀mem).2.trans_lt (not_le.mp hle)⟩)

private lemma formalQSeries_min_mul {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type*} [Field K]
    {key : PosSupport M → Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ)}
    (hadd_lt : ∀ a₁ a₂ b₁ b₂, key a₁ ≤ key a₂ → key b₁ ≤ key b₂ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂))
    {f g : FormalQSeries F M K} {ν₁ ν₂ : PosSupport M}
    (hfmin : ∀ ν, f.coeff ν ≠ 0 → key ν₁ ≤ key ν)
    (hgmin : ∀ ν, g.coeff ν ≠ 0 → key ν₂ ≤ key ν) :
    (f * g).coeff (PosSupport.add ν₁ ν₂) = f.coeff ν₁ * g.coeff ν₂ ∧
      ∀ ν, (f * g).coeff ν ≠ 0 → key (PosSupport.add ν₁ ν₂) ≤ key ν := by
  classical
  refine ⟨?_, ?_⟩
  · refine Finset.sum_eq_single (ν₁, ν₂) (fun p hp hne ↦ ?_)
      (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr rfl) h)
    by_cases hf0 : f.coeff p.1 = 0
    · simp [hf0]
    by_cases hg0 : g.coeff p.2 = 0
    · simp [hg0]
    have hlt := hadd_lt _ _ _ _ (hfmin p.1 hf0) (hgmin p.2 hg0)
      (by by_contra! h; exact hne (Prod.ext h.1.symm h.2.symm))
    exact absurd hlt (by
      rw [show PosSupport.add p.1 p.2 = PosSupport.add ν₁ ν₂ from
        Subtype.ext (FormalQSeries.mem_posPairs.mp hp)]
      exact lt_irrefl _)
  · intro ν hν
    by_contra! hlt
    apply hν
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    by_cases hf0 : f.coeff p.1 = 0
    · simp [hf0]
    by_cases hg0 : g.coeff p.2 = 0
    · simp [hg0]
    have hp_eq : PosSupport.add p.1 p.2 = ν := Subtype.ext (FormalQSeries.mem_posPairs.mp hp)
    have hle : key (PosSupport.add ν₁ ν₂) ≤ key ν := by
      rw [← hp_eq]
      by_cases heq : ν₁ = p.1 ∧ ν₂ = p.2
      · rw [heq.1, heq.2]
      · exact le_of_lt (hadd_lt _ _ _ _ (hfmin p.1 hf0) (hgmin p.2 hg0) (by tauto))
    exact absurd (hle.trans_lt hlt) (lt_irrefl _)

private lemma formalQSeries_min_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type*} [Field K]
    {key : PosSupport M → Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ)}
    (hadd : ∀ x y, key (PosSupport.add x y) = key x + key y)
    (hadd_lt : ∀ a₁ a₂ b₁ b₂, key a₁ ≤ key a₂ → key b₁ ≤ key b₂ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂))
    {f : FormalQSeries F M K} {ν : PosSupport M}
    (hf1 : f.coeff ν ≠ 0) (hfmin : ∀ μ, f.coeff μ ≠ 0 → key ν ≤ key μ) :
    ∀ k : ℕ, ∃ νk : PosSupport M, key νk = k • key ν ∧ (f ^ k).coeff νk ≠ 0 ∧
      ∀ μ, (f ^ k).coeff μ ≠ 0 → key νk ≤ key μ
  | 0 => ⟨PosSupport.zero M, by
      have h0 : key (PosSupport.zero M) + key (PosSupport.zero M) = key (PosSupport.zero M) := by
        rw [← hadd]; congr 1; ext; simp [PosSupport.add, PosSupport.zero]
      simpa using add_right_cancel (by simpa using h0 : key (PosSupport.zero M) +
        key (PosSupport.zero M) = 0 + key (PosSupport.zero M)),
      by classical change (if PosSupport.zero M = PosSupport.zero M then (1 : K) else 0) ≠ 0; simp,
      fun μ hμ ↦ by
        classical
        have hμ0 : μ = PosSupport.zero M := by
          by_contra hne
          exact hμ (by change (if μ = PosSupport.zero M then (1 : K) else 0) = 0; simp [hne])
        rw [hμ0]⟩
  | k + 1 => by
      obtain ⟨νk, hkeyk, hfk, hmink⟩ := formalQSeries_min_pow hadd hadd_lt hf1 hfmin k
      obtain ⟨hc, hmin⟩ := formalQSeries_min_mul hadd_lt hmink hfmin
      refine ⟨PosSupport.add νk ν, ?_, ?_, ?_⟩
      · rw [hadd, hkeyk, succ_nsmul]
      · rw [pow_succ, hc]; exact mul_ne_zero hfk hf1
      · intro μ hμ; rw [pow_succ] at hμ; exact hmin μ hμ

private lemma constHom_mul_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {K : Type*} [Field K]
    (c : K) (s : FormalQSeries F M K) (μ : PosSupport M) :
    (FormalQSeries.constHom c * s).coeff μ = c * s.coeff μ := by
  classical
  change ∑ p ∈ posPairs M μ, (if p.1 = PosSupport.zero M then c else 0) * s.coeff p.2 = _
  rw [Finset.sum_eq_single (PosSupport.zero M, μ)]
  · simp
  · intro p hp hne
    by_cases hp1 : p.1 = PosSupport.zero M
    · exfalso; apply hne; refine Prod.ext hp1 (Subtype.ext ?_)
      have := FormalQSeries.mem_posPairs.mp hp; rw [hp1] at this; simpa [PosSupport.zero] using this
    · simp [hp1]
  · intro h; exact absurd (FormalQSeries.mem_posPairs.mpr (by simp [PosSupport.zero])) h

private lemma formalQSeries_key_eq_of_isIntegral {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {K : Type*} [Field K]
    {key : PosSupport M → Lex (Fin (Fintype.card (InfinitePlace F) + 1) → ℝ)}
    (hinj : Function.Injective key)
    (hadd : ∀ x y, key (PosSupport.add x y) = key x + key y)
    (hadd_lt : ∀ a₁ a₂ b₁ b₂, key a₁ ≤ key a₂ → key b₁ ≤ key b₂ → (a₁ ≠ a₂ ∨ b₁ ≠ b₂) →
      key (PosSupport.add a₁ b₁) < key (PosSupport.add a₂ b₂))
    {a b : FormalQSeries F M K} {νa νb : PosSupport M}
    (ha1 : a.coeff νa ≠ 0) (hamin : ∀ ν, a.coeff ν ≠ 0 → key νa ≤ key ν)
    (hb1 : b.coeff νb ≠ 0) (hbmin : ∀ ν, b.coeff ν ≠ 0 → key νb ≤ key ν)
    (hint : letI : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
      letI : Algebra K (FractionRing (FormalQSeries F M K)) :=
        ((algebraMap (FormalQSeries F M K) _).comp FormalQSeries.constHom).toAlgebra
      IsIntegral K (algebraMap (FormalQSeries F M K) (FractionRing (FormalQSeries F M K)) a /
        algebraMap (FormalQSeries F M K) (FractionRing (FormalQSeries F M K)) b)) :
    νa = νb := by
  classical
  let : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
  let Q := FormalQSeries F M K
  let L := FractionRing Q
  let : Algebra K L := ((algebraMap Q L).comp FormalQSeries.constHom).toAlgebra
  let x : L := algebraMap Q L a / algebraMap Q L b
  have ha0 : a ≠ 0 := fun h ↦ ha1 (by rw [h]; rfl)
  have hb0 : b ≠ 0 := fun h ↦ hb1 (by rw [h]; rfl)
  have haL : algebraMap Q L a ≠ 0 :=
    fun h ↦ ha0 (IsFractionRing.injective Q L (h.trans (map_zero _).symm))
  have hbL : algebraMap Q L b ≠ 0 :=
    fun h ↦ hb0 (IsFractionRing.injective Q L (h.trans (map_zero _).symm))
  obtain ⟨P, hP_mon, hPx⟩ := hint
  let k := P.natTrailingDegree
  have hP0 : P ≠ 0 := hP_mon.ne_zero
  have hk_ne : P.coeff k ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP0
  let d := P.natDegree
  have hsum_L : ∑ j ∈ P.support, algebraMap K L (P.coeff j) * x ^ j = 0 := by
    simpa [Polynomial.eval₂_eq_sum, Polynomial.sum_def] using hPx
  have hsum_Q :
      ∑ j ∈ P.support, FormalQSeries.constHom (P.coeff j) * (a ^ j * b ^ (d - j)) = 0 := by
    apply IsFractionRing.injective Q L
    rw [map_zero, map_sum]
    have hmul := congrArg (· * (algebraMap Q L b) ^ d) hsum_L
    rw [zero_mul, Finset.sum_mul] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Polynomial.le_natDegree_of_mem_supp j hj
    rw [map_mul, map_mul, map_pow, map_pow]
    change algebraMap K L (P.coeff j) * ((algebraMap Q L a) ^ j * (algebraMap Q L b) ^ (d - j)) =
      algebraMap K L (P.coeff j) * (algebraMap Q L a / algebraMap Q L b) ^ j *
        (algebraMap Q L b) ^ d
    rw [div_pow, mul_assoc, div_mul_eq_mul_div,
      show (algebraMap Q L b) ^ d = (algebraMap Q L b) ^ j * (algebraMap Q L b) ^ (d - j) by
        rw [← pow_add, Nat.add_sub_of_le hjd],
      mul_left_comm ((algebraMap Q L a) ^ j), mul_div_cancel_left₀ _ (pow_ne_zero j hbL)]
  have hterm_min (j : ℕ) (hj : j ∈ P.support) :
      ∃ νj : PosSupport M, key νj = j • key νa + (d - j) • key νb ∧
        (FormalQSeries.constHom (P.coeff j) * (a ^ j * b ^ (d - j))).coeff νj ≠ 0 ∧
        ∀ μ, (FormalQSeries.constHom (P.coeff j) * (a ^ j * b ^ (d - j))).coeff μ ≠ 0 →
          key νj ≤ key μ := by
    obtain ⟨ν1, hk1, h1, hm1⟩ := formalQSeries_min_pow hadd hadd_lt ha1 hamin j
    obtain ⟨ν2, hk2, h2, hm2⟩ := formalQSeries_min_pow hadd hadd_lt hb1 hbmin (d - j)
    obtain ⟨hcm, hmm⟩ := formalQSeries_min_mul hadd_lt hm1 hm2
    have hc_ne : P.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
    refine ⟨PosSupport.add ν1 ν2, by rw [hadd, hk1, hk2], ?_, ?_⟩
    · rw [constHom_mul_coeff, hcm]; exact mul_ne_zero hc_ne (mul_ne_zero h1 h2)
    · intro μ hμ; rw [constHom_mul_coeff] at hμ; exact hmm μ (right_ne_zero_of_mul hμ)
  have hno_unique (j₀ : ℕ) (hj₀ : j₀ ∈ P.support)
      (hstrict : ∀ j ∈ P.support, j ≠ j₀ →
        j₀ • key νa + (d - j₀) • key νb < j • key νa + (d - j) • key νb) : False := by
    obtain ⟨ν₀, hkey₀, hne₀, _⟩ := hterm_min j₀ hj₀
    have hzero_coeff : (∑ j ∈ P.support, FormalQSeries.constHom (P.coeff j) *
        (a ^ j * b ^ (d - j))).coeff ν₀ = 0 := by rw [hsum_Q]; rfl
    have hsum_coeff : (∑ j ∈ P.support, FormalQSeries.constHom (P.coeff j) *
        (a ^ j * b ^ (d - j))).coeff ν₀ =
        ∑ j ∈ P.support, (FormalQSeries.constHom (P.coeff j) * (a ^ j * b ^ (d - j))).coeff ν₀ := by
      induction P.support using Finset.induction_on with
      | empty => simp; rfl
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact congrArg (_ + ·) ih
    rw [hsum_coeff, Finset.sum_eq_single j₀] at hzero_coeff
    · exact hne₀ hzero_coeff
    · intro j hj hne
      by_contra hcj
      obtain ⟨νj, hkeyj, _, hminj⟩ := hterm_min j hj
      exact absurd ((hstrict j hj hne).trans_le (hkeyj ▸ hminj ν₀ hcj))
        (by rw [hkey₀]; exact lt_irrefl _)
    · intro h; exact absurd hj₀ h
  rcases lt_trichotomy (key νa) (key νb) with hlt | heq | hgt
  · exfalso
    have hd_mem : d ∈ P.support := Polynomial.mem_support_iff.mpr
      (by rw [Polynomial.coeff_natDegree]; exact hP_mon.leadingCoeff ▸ one_ne_zero)
    refine hno_unique d hd_mem fun j hj hne ↦ ?_
    have hjd : j < d := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp j hj) hne
    have hsub : d = j + (d - j) := (Nat.add_sub_of_le hjd.le).symm
    conv_lhs => rw [Nat.sub_self, zero_nsmul, add_zero, hsub, add_nsmul]
    exact add_lt_add_right (nsmul_lt_nsmul_right (Nat.sub_ne_zero_of_lt hjd) hlt) _
  · exact hinj heq
  · exfalso
    have hk_mem : k ∈ P.support := Polynomial.mem_support_iff.mpr hk_ne
    refine hno_unique k hk_mem fun j hj hne ↦ ?_
    have hkj : k < j := lt_of_le_of_ne
      (Polynomial.natTrailingDegree_le_of_ne_zero (Polynomial.mem_support_iff.mp hj)) hne.symm
    have hjd : j ≤ d := Polynomial.le_natDegree_of_mem_supp j hj
    have h1 : j = k + (j - k) := (Nat.add_sub_of_le hkj.le).symm
    have h2 : d - k = (j - k) + (d - j) := by omega
    conv_lhs => rw [h2, add_nsmul, ← add_assoc]
    conv_rhs => arg 1; rw [h1, add_nsmul]
    exact add_lt_add_left
      (add_lt_add_right (nsmul_lt_nsmul_right (Nat.sub_ne_zero_of_lt hkj) hgt) _) _

/-- `K` is algebraically closed inside `FractionRing (FormalQSeries F M K)`. -/
theorem isAlgClosedIn_fractionRing_formalQSeries (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (K : Type*) [Field K] :
    letI : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
    letI : Algebra K (FractionRing (FormalQSeries F M K)) :=
      ((algebraMap (FormalQSeries F M K) _).comp FormalQSeries.constHom).toAlgebra
    ∀ x : FractionRing (FormalQSeries F M K), IsIntegral K x →
      x ∈ Set.range (algebraMap K (FractionRing (FormalQSeries F M K))) := by
  classical
  let : IsDomain (FormalQSeries F M K) := isDomain_formalQSeries
  let Q := FormalQSeries F M K
  let L := FractionRing Q
  let : Algebra K L := ((algebraMap Q L).comp FormalQSeries.constHom).toAlgebra
  intro x hint
  by_cases hx0 : x = 0
  · exact ⟨0, by rw [map_zero, hx0]⟩
  obtain ⟨key, hinj, hadd, hadd_lt, hmin_ex⟩ := formalQSeries_lex_order M
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := Q) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have ha0 : a ≠ 0 := fun h ↦ hx0 (by simp [h])
  obtain ⟨νa, ha1, hamin⟩ := hmin_ex a ha0
  obtain ⟨νb, hb1, hbmin⟩ := hmin_ex b hb0
  have hν : νa = νb :=
    formalQSeries_key_eq_of_isIntegral hinj hadd hadd_lt ha1 hamin hb1 hbmin hint
  subst hν
  let c : K := a.coeff νa / b.coeff νa
  let a' : Q := a - FormalQSeries.constHom c * b
  have ha'_zero : a' = 0 := by
    by_contra ha'0
    obtain ⟨ν', ha'1, ha'min⟩ := hmin_ex a' ha'0
    have ha'_at_νa : a'.coeff νa = 0 := by
      change a.coeff νa - (FormalQSeries.constHom c * b).coeff νa = 0
      rw [constHom_mul_coeff, div_mul_cancel₀ _ hb1, sub_self]
    have hν'_ne : ν' ≠ νa := fun h ↦ ha'1 (h ▸ ha'_at_νa)
    have hint' : IsIntegral K (algebraMap Q L a' / algebraMap Q L b) := by
      have heq : algebraMap Q L a' / algebraMap Q L b =
          algebraMap Q L a / algebraMap Q L b - algebraMap K L c := by
        have hbL : algebraMap Q L b ≠ 0 :=
          fun h ↦ hb0 (IsFractionRing.injective Q L (h.trans (map_zero _).symm))
        dsimp only [a']
        rw [map_sub, map_mul, sub_div, mul_div_cancel_right₀ _ hbL]; rfl
      rw [heq]; exact hint.sub isIntegral_algebraMap
    exact hν'_ne (formalQSeries_key_eq_of_isIntegral hinj hadd hadd_lt ha'1 ha'min hb1 hbmin hint')
  refine ⟨c, ?_⟩
  have ha_eq : a = FormalQSeries.constHom c * b := sub_eq_zero.mp ha'_zero
  have hbL : algebraMap Q L b ≠ 0 :=
    fun h ↦ hb0 (IsFractionRing.injective Q L (h.trans (map_zero _).symm))
  rw [ha_eq, map_mul, mul_div_cancel_right₀ _ hbL]; rfl

end FormalQSeriesAlgClosed

end Lib.HilbertModularForms.Silliman.ConstTerm
