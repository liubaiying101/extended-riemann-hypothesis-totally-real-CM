module

public import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasis
import Lib.DeligneRibet.GlobalProofs.TotallyRealFieldDenseEmbeddings
import Lib.HilbertModularForms.Analytic.FourierTorus
import Mathlib.Tactic.Lemma

/-!
# Existence and Widening Refinement of Simplicial Totally Positive Dual Bases

Uses `TotallyRealFieldDenseEmbeddings.denseRange_real_places` to construct diagonally dominant
totally positive `ℚ`-bases in `M^∨` (`exists_dualPosBasis`) and arbitrarily wide simplicial cones
containing any given `B₀ : DualPosBasis M` while separating any non-totally-positive `ν₀ ≠ 0`
(`exists_dualPosBasis_refining`).
-/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma exists_dualPosBasis_of_vec (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (v : Fin (Fintype.card (InfinitePlace F)) → F)
    (hv_pos : ∀ i, NumberField.IsTotallyPositive (v i)) (hv_li : LinearIndependent ℚ v) :
    ∃ (D : ℕ) (B : DualPosBasis M), 0 < D ∧ ∀ i, B.vec i = (D : F) * v i := by
  classical
  obtain ⟨y, hy0, hyJ⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero M))
  have hyF : (y : F) ≠ 0 := by exact_mod_cast hy0
  have h1 : ∀ i, ∃ n : ℕ, 0 < n ∧
      (n : F) * v i ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F) := fun i ↦ by
    obtain ⟨d, r, hdr⟩ := IsLocalization.exists_integer_multiple (𝓞 F)⁰ (v i * (y : F)⁻¹)
    let I : Ideal (𝓞 F) := Ideal.span {(d : 𝓞 F)}
    have hI0 : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (nonZeroDivisors.ne_zero d.2)
    have hIpos : 0 < Ideal.absNorm I :=
      Ideal.absNorm_pos_of_nonZeroDivisors ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI0⟩
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
    refine ⟨Ideal.absNorm I, hIpos, ?_⟩
    have hdr' : ((d : 𝓞 F) : F) * (v i * (y : F)⁻¹) = (r : F) := by simpa [Algebra.smul_def] using hdr.symm
    have hmul : ((Ideal.absNorm I : ℕ) : F) * v i = ((q * r : 𝓞 F) : F) * (y : F) := by
      have hqF : ((Ideal.absNorm I : ℕ) : F) = ((d : 𝓞 F) : F) * (q : F) := by exact_mod_cast hq
      rw [hqF]; push_cast
      calc (((d : 𝓞 F) : F) * (q : F)) * v i
          = (q : F) * (((d : 𝓞 F) : F) * (v i * (y : F)⁻¹)) * (y : F) := by field_simp [hyF]
        _ = (q : F) * (r : F) * (y : F) := by rw [hdr']
    rw [hmul, ← Algebra.smul_def]; exact Submodule.smul_mem _ (q * r) hyJ
  choose n hnpos hnmem using h1
  let D : ℕ := ∏ i, n i
  have hDpos : 0 < D := Finset.prod_pos fun i _ ↦ hnpos i
  have hDF : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
  refine ⟨D, ⟨fun i ↦ (D : F) * v i, fun i ↦ ?_, fun i ↦ ?_, ?_⟩, hDpos, fun _ ↦ rfl⟩
  · have hprod : (D : F) * v i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : 𝓞 F) • ((n i : F) * v i) := by
      dsimp [D]; rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i), Algebra.smul_def]
      push_cast; ring
    rw [hprod]; exact Submodule.smul_mem _ _ (hnmem i)
  · exact NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      rw [map_mul, map_natCast]
      exact mul_pos (Nat.cast_pos.mpr hDpos) (NumberField.isTotallyPositive_iff.mp (hv_pos i) w (IsTotallyReal.isReal w))
  · rw [Fintype.linearIndependent_iff] at hv_li ⊢; intro c hc i
    have hq : ∑ j, (c j * (D : ℚ)) • v j = 0 := by
      rw [← hc]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Rat.smul_def, Rat.smul_def, Rat.cast_mul, Rat.cast_natCast]; ring
    exact (mul_eq_zero.mp (hv_li (fun j ↦ c j * (D : ℚ)) hq i)).resolve_right hDF

private lemma exists_diagDom_totPos (ε : ℝ) (hε : 0 < ε)
    (hε_half : (Fintype.card (InfinitePlace F) : ℝ) * ε ≤ 1 / 2) :
    let e := (Fintype.equivFin (InfinitePlace F)).symm
    ∃ v : Fin (Fintype.card (InfinitePlace F)) → F,
      (∀ j, NumberField.IsTotallyPositive (v j)) ∧
      (∀ i j, |realEmb (e i) (v j) - (if i = j then 1 else 0)| < ε) ∧
      (∀ j, 1 < realEmb (e j) (v j)) ∧ LinearIndependent ℚ v ∧
      (∀ (x : F) (m Mx : ℝ), 0 < m → (∀ w, m ≤ realEmb w x ∧ realEmb w x ≤ Mx) →
        2 * (Fintype.card (InfinitePlace F) : ℝ) * ε * Mx < m →
        ∃ q : Fin (Fintype.card (InfinitePlace F)) → ℚ, (∀ j, 0 < q j) ∧ x = ∑ j, q j • v j) := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let e := (Fintype.equivFin (InfinitePlace F)).symm
  have hg_pos : 0 < g := Fintype.card_pos_iff.mpr
    (Fintype.card_pos_iff.mp (by rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos))
  have hv_ex : ∀ j : Fin g, ∃ u : F, ∀ w : InfinitePlace F,
      |realEmb w u - ((if w = e j then (1 : ℝ) else 0) + ε / 2)| < ε / 2 := fun j ↦ by
    obtain ⟨u, hu⟩ := Metric.denseRange_iff.mp
      (GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Density.denseRange_real_places F)
      (fun w ↦ (if w = e j then (1 : ℝ) else 0) + ε / 2) (ε / 2) (half_pos hε)
    refine ⟨u, fun w ↦ ?_⟩
    have hw := (dist_pi_lt_iff (half_pos hε)).mp hu w
    rwa [Real.dist_eq, abs_sub_comm] at hw
  choose v hv using hv_ex
  have hpos : ∀ j, NumberField.IsTotallyPositive (v j) := fun j ↦
    NumberField.isTotallyPositive_iff.mpr fun w _ ↦ by
      have h := (abs_lt.mp (hv j w)).1; change 0 < realEmb w (v j)
      split_ifs at h <;> linarith
  have hclose : ∀ i j, |realEmb (e i) (v j) - (if i = j then 1 else 0)| < ε := fun i j ↦ by
    have h := abs_lt.mp (hv j (e i)); rw [e.injective.eq_iff] at h
    exact abs_lt.mpr (by split_ifs at h ⊢ <;> constructor <;> linarith)
  have hdiag : ∀ j, 1 < realEmb (e j) (v j) := fun j ↦ by
    have h := (abs_lt.mp (hv j (e j))).1; simp only [↓reduceIte] at h; linarith
  have hbound : ∀ (q : Fin g → ℚ) (x : F), x = ∑ j, q j • v j →
      ∃ k : Fin g, (∀ j, |(q j : ℝ)| ≤ |(q k : ℝ)|) ∧
        ∀ i, |realEmb (e i) x - (q i : ℝ)| ≤ (g : ℝ) * ε * |(q k : ℝ)| := fun q x hx ↦ by
    have hne : (Finset.univ : Finset (Fin g)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hg_pos)
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |(q j : ℝ)|) hne
    refine ⟨k, fun j ↦ hk j (Finset.mem_univ j), fun i ↦ ?_⟩
    have hrep : realEmb (e i) x = ∑ j, realEmb (e i) (v j) * (q j : ℝ) := by
      rw [hx, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Rat.smul_def, map_mul, map_ratCast, mul_comm]
    have hdiff : realEmb (e i) x - (q i : ℝ) =
        ∑ j, (realEmb (e i) (v j) - (if i = j then 1 else 0)) * (q j : ℝ) := by
      rw [hrep]; simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
    rw [hdiff]
    calc |∑ j, (realEmb (e i) (v j) - (if i = j then 1 else 0)) * (q j : ℝ)|
        ≤ ∑ j, |(realEmb (e i) (v j) - (if i = j then 1 else 0)) * (q j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin g, ε * |(q k : ℝ)| := Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hclose i j).le (hk j (Finset.mem_univ j)) (abs_nonneg _) hε.le
      _ = (g : ℝ) * ε * |(q k : ℝ)| := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
  have hli : LinearIndependent ℚ v := by
    rw [Fintype.linearIndependent_iff]; intro q hq j
    obtain ⟨k, hk_max, hk_bd⟩ := hbound q 0 hq.symm
    have h0 := hk_bd k; simp only [map_zero, zero_sub, abs_neg] at h0
    have hk0 : |(q k : ℝ)| = 0 := by nlinarith [abs_nonneg (q k : ℝ)]
    exact_mod_cast abs_eq_zero.mp (le_antisymm ((hk_max j).trans hk0.le) (abs_nonneg _))
  let b : Module.Basis (Fin g) ℚ F :=
    Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin]; exact card_infinitePlace_eq_finrank)).ge
  refine ⟨v, hpos, hclose, hdiag, hli, fun x m Mx hm hxmm hcond ↦ ?_⟩
  let q : Fin g → ℚ := fun j ↦ b.repr x j
  have hxq : x = ∑ j, q j • v j := by
    have hs := (b.sum_repr x).symm
    exact hs.trans (Finset.sum_congr rfl fun j _ ↦ by simp [q, b])
  obtain ⟨k, _, hk_bd⟩ := hbound q x hxq
  have hk_tri : |(q k : ℝ)| - |realEmb (e k) x| ≤ |realEmb (e k) x - (q k : ℝ)| := by
    have := abs_sub_abs_le_abs_sub (q k : ℝ) (realEmb (e k) x); rw [abs_sub_comm] at this; exact this
  have hk_le : |(q k : ℝ)| ≤ 2 * Mx := by
    have hMk : |realEmb (e k) x| ≤ Mx := by
      rw [abs_of_nonneg (hm.le.trans (hxmm (e k)).1)]; exact (hxmm (e k)).2
    nlinarith [hk_bd k, abs_nonneg (q k : ℝ)]
  refine ⟨q, fun j ↦ ?_, hxq⟩
  have hj_diff : |realEmb (e j) x - (q j : ℝ)| ≤ 2 * (g : ℝ) * ε * Mx := by
    have h1 := mul_le_mul_of_nonneg_left hk_le (mul_nonneg (Nat.cast_nonneg g) hε.le)
    linarith [hk_bd j]
  have hj_pos : (0 : ℝ) < (q j : ℝ) := by linarith [(abs_le.mp hj_diff).2, (hxmm (e j)).1]
  exact_mod_cast hj_pos

/-- Every fractional ideal `M` admits a totally positive `ℚ`-basis `B` inside `M^∨`. -/
theorem exists_dualPosBasis (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Nonempty (DualPosBasis M) := by
  let g := Fintype.card (InfinitePlace F)
  let ε : ℝ := 1 / (2 * ((g : ℝ) + 1))
  have hε : 0 < ε := by positivity
  have hε_half : (g : ℝ) * ε ≤ 1 / 2 := by
    dsimp [ε]; rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨v, hv_pos, _, _, hv_li, _⟩ := exists_diagDom_totPos (F := F) ε hε hε_half
  exact ⟨(exists_dualPosBasis_of_vec M v hv_pos hv_li).choose_spec.choose⟩

/-- Given any `B₀ : DualPosBasis M` and any `ν₀ ≠ 0` that is not totally positive, there exists
a wider simplicial cone `B : DualPosBasis M` containing `B₀` (`B₀.vec i ∈ cone_{ℚ≥0}(B)`) such
that `Tr_{F/ℚ}(ν₀ · B.vec j) < 0` for some `j`. -/
theorem exists_dualPosBasis_refining {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (B₀ : DualPosBasis M)
    {ν₀ : F} (hν₀_ne : ν₀ ≠ 0) (hν₀_not : ¬ NumberField.IsTotallyPositive ν₀) :
    ∃ B : DualPosBasis M,
      (∀ i, ∃ c : Fin (Fintype.card (InfinitePlace F)) → ℚ,
        (∀ j, 0 ≤ c j) ∧ B₀.vec i = ∑ j, c j • B.vec j) ∧
      ∃ j, Algebra.trace ℚ F (ν₀ * B.vec j) < 0 := by
  classical
  let g := Fintype.card (InfinitePlace F)
  let e := (Fintype.equivFin (InfinitePlace F)).symm
  have hw₀_ex : ∃ w₀ : InfinitePlace F, realEmb w₀ ν₀ < 0 := by
    by_contra! hle
    exact hν₀_not <| NumberField.isTotallyPositive_iff.mpr fun w _ ↦
      lt_of_le_of_ne (hle w) (Ne.symm ((map_ne_zero_iff (realEmb w) (RingHom.injective _)).mpr hν₀_ne))
  obtain ⟨w₀, hw₀⟩ := hw₀_ex
  have hg_pos : 0 < g := by dsimp [g]; rw [card_infinitePlace_eq_finrank]; exact Module.finrank_pos
  have hne_g : (Finset.univ : Finset (Fin g)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hg_pos)
  have hne_gg : (Finset.univ : Finset (Fin g × Fin g)).Nonempty := hne_g.product hne_g
  let m : ℝ := Finset.univ.inf' hne_gg fun p ↦ realEmb (e p.1) (B₀.vec p.2)
  let Mx : ℝ := Finset.univ.sup' hne_gg fun p ↦ realEmb (e p.1) (B₀.vec p.2)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne_gg).mpr fun p _ ↦
    NumberField.isTotallyPositive_iff.mp (B₀.totPos p.2) (e p.1) (IsTotallyReal.isReal _)
  have hMx_pos : 0 < Mx := hm_pos.trans_le
    ((Finset.inf'_le (fun p : Fin g × Fin g ↦ realEmb (e p.1) (B₀.vec p.2))
        (Finset.mem_univ ((⟨0, hg_pos⟩ : Fin g), (⟨0, hg_pos⟩ : Fin g)))).trans
      (Finset.le_sup' (fun p : Fin g × Fin g ↦ realEmb (e p.1) (B₀.vec p.2))
        (Finset.mem_univ ((⟨0, hg_pos⟩ : Fin g), (⟨0, hg_pos⟩ : Fin g)))))
  let Sν : ℝ := ∑ w : InfinitePlace F, |realEmb w ν₀|
  let denom : ℝ := 2 * ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) * Mx / m + 1) + Sν / (-realEmb w₀ ν₀) + 1
  let ε : ℝ := 1 / denom
  have h1w : 0 < -realEmb w₀ ν₀ := neg_pos.mpr hw₀
  have hSν : 0 ≤ Sν := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdenom_pos : 0 < denom := by positivity
  have hε : 0 < ε := one_div_pos.mpr hdenom_pos
  have hε_half : (g : ℝ) * ε ≤ 1 / 2 := by
    have hd : 2 * ((g : ℝ) + 1) ≤ denom := by
      have h3 : 0 ≤ 2 * ((g : ℝ) + 1) * Mx / m := by positivity
      have h4 : 0 ≤ Sν / (-realEmb w₀ ν₀) := div_nonneg hSν h1w.le
      dsimp [denom]; nlinarith
    have hle : (g : ℝ) * ε ≤ (g : ℝ) / (2 * ((g : ℝ) + 1)) := by
      dsimp [ε]; rw [mul_one_div]; exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd
    refine hle.trans ?_; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hε_m : 2 * (g : ℝ) * ε * Mx < m := by
    have hd : 2 * ((g : ℝ) + 1) * Mx / m < denom := by
      have h3 : 0 ≤ 2 * ((g : ℝ) + 1) * Mx / m := by positivity
      have h4 : 0 ≤ Sν / (-realEmb w₀ ν₀) := div_nonneg hSν h1w.le
      have hg1 : (1 : ℝ) ≤ 2 * ((g : ℝ) + 1) := by linarith [show (0 : ℝ) ≤ g from Nat.cast_nonneg _]
      dsimp [denom]; nlinarith
    have hlt : 2 * ((g : ℝ) + 1) * Mx / m * ε < 1 := by
      dsimp [ε]; rw [mul_one_div, div_lt_one hdenom_pos]; exact hd
    have hle1 : 2 * (g : ℝ) * ε * Mx ≤ (2 * ((g : ℝ) + 1) * Mx / m * ε) * m := by
      rw [show (2 * ((g : ℝ) + 1) * Mx / m * ε) * m = 2 * ((g : ℝ) + 1) * Mx * ε by
        field_simp [hm_pos.ne']]
      nlinarith [hε.le]
    nlinarith
  obtain ⟨v, hv_pos, hv_close, hv_diag, hv_li, hv_cone⟩ := exists_diagDom_totPos (F := F) ε hε hε_half
  obtain ⟨D, B, hDpos, hBvec⟩ := exists_dualPosBasis_of_vec M v hv_pos hv_li
  refine ⟨B, fun i ↦ ?_, ⟨e.symm w₀, ?_⟩⟩
  · have hxmm : ∀ w : InfinitePlace F, m ≤ realEmb w (B₀.vec i) ∧ realEmb w (B₀.vec i) ≤ Mx := fun w ↦ by
      rw [← e.apply_symm_apply w]
      exact ⟨Finset.inf'_le (fun p : Fin g × Fin g ↦ realEmb (e p.1) (B₀.vec p.2)) (Finset.mem_univ (e.symm w, i)),
        Finset.le_sup' (fun p : Fin g × Fin g ↦ realEmb (e p.1) (B₀.vec p.2)) (Finset.mem_univ (e.symm w, i))⟩
    obtain ⟨q, hqpos, hxq⟩ := hv_cone (B₀.vec i) m Mx hm_pos hxmm hε_m
    refine ⟨fun j ↦ q j / (D : ℚ), fun j ↦ (div_pos (hqpos j) (Nat.cast_pos.mpr hDpos)).le, ?_⟩
    rw [hxq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hBvec, Rat.smul_def, Rat.smul_def, Rat.cast_div, Rat.cast_natCast]
    field_simp [Nat.cast_ne_zero.mpr hDpos.ne']
  · have htr_eq : ((Algebra.trace ℚ F (ν₀ * B.vec (e.symm w₀)) : ℚ) : ℝ) =
        (D : ℝ) * ∑ w : InfinitePlace F, realEmb w ν₀ * realEmb w (v (e.symm w₀)) := by
      have h1 : ((Algebra.trace ℚ F (ν₀ * B.vec (e.symm w₀)) : ℚ) : ℝ) =
          ∑ w : InfinitePlace F, realEmb w (ν₀ * B.vec (e.symm w₀)) := by
        exact_mod_cast trace_eq_sum_realEmb (ν₀ * B.vec (e.symm w₀))
      rw [h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [hBvec, map_mul, map_mul, map_natCast]; ring
    have hv_tr : ∑ w : InfinitePlace F, realEmb w ν₀ * realEmb w (v (e.symm w₀)) < 0 := by
      have hterm0 : realEmb w₀ ν₀ * realEmb w₀ (v (e.symm w₀)) < realEmb w₀ ν₀ := by
        have hdiag0 := hv_diag (e.symm w₀); rw [e.apply_symm_apply] at hdiag0; nlinarith [hw₀]
      have herase : ∑ w ∈ Finset.univ.erase w₀, realEmb w ν₀ * realEmb w (v (e.symm w₀)) ≤ ε * Sν := by
        calc ∑ w ∈ Finset.univ.erase w₀, realEmb w ν₀ * realEmb w (v (e.symm w₀))
            ≤ ∑ w ∈ Finset.univ.erase w₀, |realEmb w ν₀| * ε := Finset.sum_le_sum fun w hw ↦ by
              have hne : e.symm w ≠ e.symm w₀ := fun heq ↦ (Finset.mem_erase.mp hw).1 (e.symm.injective heq)
              have hc : |realEmb (e (e.symm w)) (v (e.symm w₀)) - if e.symm w = e.symm w₀ then 1 else 0| < ε :=
                hv_close (e.symm w) (e.symm w₀)
              have hvp : 0 < realEmb w (v (e.symm w₀)) :=
                NumberField.isTotallyPositive_iff.mp (hv_pos (e.symm w₀)) w (IsTotallyReal.isReal w)
              rw [e.apply_symm_apply] at hc
              simp only [hne, ↓reduceIte, sub_zero, abs_of_pos hvp] at hc
              exact (le_abs_self _).trans (by rw [abs_mul, abs_of_pos hvp]; exact mul_le_mul_of_nonneg_left hc.le (abs_nonneg _))
          _ ≤ ∑ w : InfinitePlace F, |realEmb w ν₀| * ε :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ mul_nonneg (abs_nonneg _) hε.le
          _ = ε * Sν := by rw [← Finset.sum_mul, mul_comm]
      have hεS : ε * Sν ≤ -realEmb w₀ ν₀ := by
        have h3 : Sν / (-realEmb w₀ ν₀) ≤ denom := by
          have ha : 0 ≤ 2 * ((g : ℝ) + 1) * (2 * ((g : ℝ) + 1) * Mx / m + 1) := by positivity
          dsimp [denom]; linarith
        have h4 : ε * (Sν / (-realEmb w₀ ν₀)) ≤ 1 := by
          dsimp [ε]; rw [one_div_mul_eq_div, div_le_one hdenom_pos]; exact h3
        calc ε * Sν = (ε * (Sν / (-realEmb w₀ ν₀))) * (-realEmb w₀ ν₀) := by field_simp [hw₀.ne]
          _ ≤ 1 * (-realEmb w₀ ν₀) := mul_le_mul_of_nonneg_right h4 h1w.le
          _ = -realEmb w₀ ν₀ := one_mul _
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ w₀)]; linarith
    have hltR : ((Algebra.trace ℚ F (ν₀ * B.vec (e.symm w₀)) : ℚ) : ℝ) < 0 := by
      rw [htr_eq]; exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hDpos) hv_tr
    exact_mod_cast hltR

end Lib.HilbertModularForms.Geometry.Compactification
