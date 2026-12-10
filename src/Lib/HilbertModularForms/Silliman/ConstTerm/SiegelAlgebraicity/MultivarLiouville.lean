module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Multivariable Polynomial Liouville Theorem Off a Hypersurface (`MultivarLiouville`)

Holomorphic functions with polynomial growth off `{t | MvPolynomial.eval t G = 0}` are polynomials.
-/
@[expose] public section
noncomputable section
open Complex Filter Metric Set
open scoped Topology
namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
section MultivarLiouville
/-- 1D removable singularity + polynomial Liouville off a finite set `F_fin : Finset ℂ`. -/
private theorem exists_poly_of_holo_compl_finset {F_fin : Finset ℂ} {f : ℂ → ℂ} {C : ℝ} {N : ℕ}
    (hC : 0 ≤ C)
    (hdiff : DifferentiableOn ℂ f ((F_fin : Set ℂ)ᶜ))
    (hbd : ∀ z, z ∉ F_fin → ‖f z‖ ≤ C * (1 + ‖z‖) ^ N) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ N ∧ ∀ z, z ∉ F_fin → f z = P.eval z := by
  classical
  have hext : ∀ (S : Finset ℂ) (g : ℂ → ℂ),
      DifferentiableOn ℂ g ((S : Set ℂ)ᶜ) →
      (∀ z, z ∉ S → ‖g z‖ ≤ C * (1 + ‖z‖) ^ N) →
      ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ (∀ z, z ∉ S → h z = g z) ∧
        (∀ z, ‖h z‖ ≤ C * (1 + ‖z‖) ^ N) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro g hg hgb
      exact ⟨g, differentiableOn_univ.mp (by simpa using hg), fun _ _ ↦ rfl,
        fun z ↦ hgb z (Finset.notMem_empty z)⟩
    | @insert c s hcs ih =>
      intro g hg hgb
      let g' : ℂ → ℂ := Function.update g c (limUnder (𝓝[≠] c) g)
      have hopen : IsOpen ((s : Set ℂ)ᶜ) := s.finite_toSet.isClosed.isOpen_compl
      have hcs_mem : ((s : Set ℂ)ᶜ) ∈ 𝓝 c := hopen.mem_nhds (by simpa using hcs)
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hcs_mem
      have hdiff_ball : DifferentiableOn ℂ g (ball c r \ {c}) :=
        hg.mono fun z ⟨hz1, hz2⟩ ↦ by
          have hz_not_s : z ∉ s := by simpa using hr_sub hz1
          simpa [Finset.coe_insert] using ⟨hz2, hz_not_s⟩
      have hbdd_ball : BddAbove (norm ∘ g '' (ball c r \ {c})) := by
        refine ⟨C * (1 + (‖c‖ + r)) ^ N, ?_⟩
        rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        have hz_not_ins : z ∉ insert c s := by
          have hz_not_s : z ∉ s := by simpa using hr_sub hz1
          have hz_ne : z ≠ c := Set.mem_singleton_iff.not.mp hz2
          simp [hz_ne, hz_not_s]
        have hnz : ‖z‖ ≤ ‖c‖ + r := by
          have hdist : ‖z - c‖ < r := by simpa [dist_eq_norm] using mem_ball.mp hz1
          have htri := norm_le_norm_add_norm_sub' z c
          linarith
        exact (hgb z hz_not_ins).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) N) hC)
      have hg'_ball : DifferentiableOn ℂ g' (ball c r) :=
        Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds c hr_pos)
          hdiff_ball hbdd_ball
      have hg'_diff : DifferentiableOn ℂ g' ((s : Set ℂ)ᶜ) := by
        intro z hz
        by_cases hzc : z = c
        · subst hzc
          exact (hg'_ball.differentiableAt (ball_mem_nhds z hr_pos)).differentiableWithinAt
        · have hz_mem : ((insert c s : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 z :=
            (insert c s).finite_toSet.isClosed.isOpen_compl.mem_nhds
              (by simpa [Finset.coe_insert] using ⟨hzc, by simpa using hz⟩)
          have hda : DifferentiableAt ℂ g z := hg.differentiableAt hz_mem
          have heq : g' =ᶠ[𝓝 z] g := by
            filter_upwards [isOpen_ne.mem_nhds hzc] with w hw
            exact Function.update_of_ne hw _ _
          exact (hda.congr_of_eventuallyEq heq).differentiableWithinAt
      have hg'_bd : ∀ z, z ∉ s → ‖g' z‖ ≤ C * (1 + ‖z‖) ^ N := fun z hz ↦ by
        by_cases hzc : z = c
        · subst hzc
          have hcont : ContinuousAt g' z :=
            (hg'_ball.differentiableAt (ball_mem_nhds z hr_pos)).continuousAt
          have htend1 : Tendsto (fun w ↦ ‖g' w‖) (𝓝[≠] z) (𝓝 ‖g' z‖) :=
            hcont.continuousWithinAt.norm
          have htend2 : Tendsto (fun w ↦ C * (1 + ‖w‖) ^ N) (𝓝[≠] z) (𝓝 (C * (1 + ‖z‖) ^ N)) :=
            ((continuous_const.mul ((continuous_const.add continuous_norm).pow N)).continuousAt).continuousWithinAt
          have hev : ∀ᶠ w in 𝓝[≠] z, ‖g' w‖ ≤ C * (1 + ‖w‖) ^ N := by
            have hmem : (ball z r \ {z}) ∈ 𝓝[≠] z :=
              Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr_pos))
                self_mem_nhdsWithin
            filter_upwards [hmem] with w ⟨hw1, hw2⟩
            have hwnot : w ∉ insert z s := by
              have hw_s : w ∉ s := by simpa using hr_sub hw1
              have hw_ne : w ≠ z := Set.mem_singleton_iff.not.mp hw2
              simp [hw_ne, hw_s]
            dsimp only [g']
            rw [Function.update_of_ne hw2]
            exact hgb w hwnot
          exact le_of_tendsto_of_tendsto htend1 htend2 hev
        · dsimp only [g']
          rw [Function.update_of_ne hzc]
          exact hgb z (by simp [hzc, hz])
      obtain ⟨h, hh_diff, hh_eq, hh_bd⟩ := ih g' hg'_diff hg'_bd
      refine ⟨h, hh_diff, fun z hz ↦ ?_, hh_bd⟩
      have hzc : z ≠ c := by simpa using fun h ↦ hz (by simp [h])
      have hzs : z ∉ s := fun h ↦ hz (Finset.mem_insert_of_mem h)
      rw [hh_eq z hzs]
      dsimp only [g']
      rw [Function.update_of_ne hzc]
  obtain ⟨h, hh_diff, hh_eq, hh_bd⟩ := hext F_fin f hdiff hbd
  have hbigO : h =O[Bornology.cobounded ℂ] (· ^ N) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨C * 2 ^ N, ?_⟩
    have hmem_cob : (closedBall (0 : ℂ) 1)ᶜ ∈ Bornology.cobounded ℂ :=
      Bornology.isBounded_def.mp Metric.isBounded_closedBall
    filter_upwards [hmem_cob] with z hz
    have hz1 : (1 : ℝ) ≤ ‖z‖ := le_of_not_ge fun hle ↦ hz (by simpa using hle)
    calc ‖h z‖ ≤ C * (1 + ‖z‖) ^ N := hh_bd z
      _ ≤ C * (2 * ‖z‖) ^ N := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) N) hC
      _ = C * 2 ^ N * ‖z ^ N‖ := by rw [mul_pow, norm_pow]; ring
  obtain ⟨P, hdeg, hP⟩ := hh_diff.exists_eq_polynomial_eval_of_isBigO_pow hbigO
  exact ⟨P, hdeg, fun z hz ↦ by rw [← hh_eq z hz, hP]⟩

/-- The nonvanishing locus of any nonzero `G : MvPolynomial (Fin n) ℂ` is dense in `Fin n → ℂ`. -/
theorem dense_mvPolynomial_eval_ne_zero :
    ∀ {n : ℕ} (G : MvPolynomial (Fin n) ℂ), G ≠ 0 →
      Dense {t : Fin n → ℂ | MvPolynomial.eval t G ≠ 0}
  | 0, G, hG => by
    have hconst : G = MvPolynomial.C (G.coeff 0) :=
      ((MvPolynomial.isEmptyAlgEquiv ℂ (Fin 0)).symm_apply_apply G).symm
    have hc0 : G.coeff 0 ≠ 0 := fun h0 ↦ hG (by rw [hconst, h0, map_zero])
    have huniv : {t : Fin 0 → ℂ | MvPolynomial.eval t G ≠ 0} = Set.univ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      rw [hconst, MvPolynomial.eval_C]; exact hc0
    rw [huniv]; exact dense_univ
  | n + 1, G, hG => by
    classical
    let p : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n G
    have hp0 : p ≠ 0 := fun h ↦ hG ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [p] using h))
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    have hdense_tail := dense_mvPolynomial_eval_ne_zero p.leadingCoeff hlc0
    rw [Metric.dense_iff]
    intro t r hr
    obtain ⟨t', ht'_ball, ht'_ne⟩ := Metric.dense_iff.mp hdense_tail (Fin.tail t) r hr
    let q : Polynomial ℂ := p.map (MvPolynomial.eval t')
    have hq0 : q ≠ 0 := fun h ↦ ht'_ne <| by
      have h1 := congrArg (fun f : Polynomial ℂ ↦ f.coeff p.natDegree) h
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at h1
      exact h1
    have hfin : (q.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have hinf : (ball (t 0) r).Infinite := by
      refine Set.Infinite.mono (s := (fun x : ℝ ↦ t 0 + (x : ℂ)) '' Ioo 0 r) ?_ ?_
      · rintro _ ⟨x, ⟨hx0, hxr⟩, rfl⟩
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hx0]
        exact hxr
      · exact (Set.Ioo_infinite hr).image fun x _ y _ h ↦
          Complex.ofReal_injective (add_left_cancel h)
    obtain ⟨w, hw_ball, hw_notroot⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.cons w t', ?_, ?_⟩
    · rw [mem_ball, dist_pi_lt_iff hr]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using mem_ball.mp hw_ball
      · simpa [Fin.tail] using (dist_le_pi_dist t' (Fin.tail t) j).trans_lt (mem_ball.mp ht'_ball)
    · have heval : MvPolynomial.eval (Fin.cons w t') G = q.eval w := by
        simpa [p, q] using MvPolynomial.eval_eq_eval_mv_eval' t' w G
      rw [Set.mem_ofPred_eq, heval]
      intro h0
      exact hw_notroot (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq0).mpr h0))

/-- **Multivariable polynomial Liouville theorem off a hypersurface**: if `G ≠ 0`, `S` is
holomorphic on `{t | eval t G ≠ 0}`, and `‖S t‖ ≤ C * (1 + ‖t‖) ^ N` there, then `S` agrees on
`{t | eval t G ≠ 0}` with a polynomial `P : MvPolynomial (Fin n) ℂ`. -/
theorem exists_mvPolynomial_of_holo_compl_zeroLocus :
    ∀ {n : ℕ} {G : MvPolynomial (Fin n) ℂ} (_hG : G ≠ 0) {S : (Fin n → ℂ) → ℂ} {C : ℝ} {N : ℕ},
      0 ≤ C →
      DifferentiableOn ℂ S {t | MvPolynomial.eval t G ≠ 0} →
      (∀ t, MvPolynomial.eval t G ≠ 0 → ‖S t‖ ≤ C * (1 + ‖t‖) ^ N) →
      ∃ P : MvPolynomial (Fin n) ℂ,
        ∀ t, MvPolynomial.eval t G ≠ 0 → S t = MvPolynomial.eval t P
  | 0, G, _, S, _, _, _, _, _ =>
    ⟨MvPolynomial.C (S 0), fun t _ ↦ by simp [Subsingleton.elim t 0]⟩
  | n + 1, G, hG, S, C, N, hC, hdiff, hbd => by
    classical
    let p : Polynomial (MvPolynomial (Fin n) ℂ) := MvPolynomial.finSuccEquiv ℂ n G
    have hp0 : p ≠ 0 := fun h ↦ hG ((MvPolynomial.finSuccEquiv ℂ n).injective (by simpa [p] using h))
    have hlc0 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
    -- Pick `t₀` with `eval t₀ p.leadingCoeff ≠ 0` to find `N + 1` points `a_k ∈ ℂ` where `G(a_k, ·) ≠ 0`.
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin n → ℂ, MvPolynomial.eval t₀ p.leadingCoeff ≠ 0 :=
      (dense_mvPolynomial_eval_ne_zero p.leadingCoeff hlc0).nonempty
    let h_uni : Polynomial ℂ := p.map (MvPolynomial.eval t₀)
    have hh_uni0 : h_uni ≠ 0 := fun h ↦ ht₀ <| by
      have h1 := congrArg (fun f : Polynomial ℂ ↦ f.coeff p.natDegree) h
      simpa [h_uni] using h1
    have hex_pts : ∃ a : Fin (N + 1) → ℂ, Function.Injective a ∧
        ∀ k, h_uni.eval (a k) ≠ 0 := by
      have hinf : (Set.univ \ (h_uni.roots.toFinset : Set ℂ)).Infinite :=
        Set.infinite_univ.sdiff (Finset.finite_toSet _)
      obtain ⟨T, hT_sub, hT_card⟩ := hinf.exists_subset_card_eq (N + 1)
      let e : Fin (N + 1) ≃ T := (Fintype.equivFinOfCardEq (by simpa using hT_card)).symm
      refine ⟨fun k ↦ (e k).1, fun i j hij ↦ e.injective (Subtype.ext hij), fun k h0 ↦ ?_⟩
      exact (hT_sub (e k).2).2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hh_uni0).mpr h0))
    obtain ⟨a, ha_inj, ha_spec⟩ := hex_pts
    let G_k (k : Fin (N + 1)) : MvPolynomial (Fin n) ℂ :=
      p.eval (MvPolynomial.C (a k))
    have hGk_eval (k : Fin (N + 1)) (t' : Fin n → ℂ) :
        MvPolynomial.eval t' (G_k k) = MvPolynomial.eval (Fin.cons (a k) t') G := by
      rw [MvPolynomial.eval_eq_eval_mv_eval' t' (a k) G]
      change MvPolynomial.eval t' (p.eval (MvPolynomial.C (a k))) =
        (p.map (MvPolynomial.eval t')).eval (a k)
      rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
        map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, map_pow, MvPolynomial.eval_C]
    have hGk_ne (k : Fin (N + 1)) : G_k k ≠ 0 := fun h0 ↦ ha_spec k <| by
      have h1 : MvPolynomial.eval t₀ (G_k k) = h_uni.eval (a k) := by
        rw [hGk_eval k t₀, MvPolynomial.eval_eq_eval_mv_eval' t₀ (a k) G]
      rw [← h1, h0, map_zero]
    let G_good : MvPolynomial (Fin n) ℂ := p.leadingCoeff * ∏ k : Fin (N + 1), G_k k
    have hGgood_ne : G_good ≠ 0 :=
      mul_ne_zero hlc0 (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hGk_ne k)
    let V : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := Matrix.vandermonde a
    have hV_det : V.det ≠ 0 := by
      rw [Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      exact sub_ne_zero.mpr fun h ↦ ne_of_gt (Finset.mem_Ioi.mp hj) (ha_inj h)
    let Vinv : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ := V⁻¹
    have hVinv_mul : Vinv * V = 1 := Matrix.nonsing_inv_mul V (isUnit_iff_ne_zero.mpr hV_det)
    let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ ‖a k‖
    have hA_nn : 0 ≤ A_max := (norm_nonneg (a 0)).trans
      (Finset.le_sup' (fun k : Fin (N + 1) ↦ ‖a k‖) (Finset.mem_univ 0))
    let c_fn (j : Fin (N + 1)) (t' : Fin n → ℂ) : ℂ :=
      ∑ k : Fin (N + 1), Vinv j k * S (Fin.cons (a k) t')
    have hc_poly (j : Fin (N + 1)) : ∃ Q : MvPolynomial (Fin n) ℂ,
        ∀ t', MvPolynomial.eval t' G_good ≠ 0 → c_fn j t' = MvPolynomial.eval t' Q := by
      let C_j : ℝ := (∑ k : Fin (N + 1), ‖Vinv j k‖) * C * (1 + A_max) ^ N
      have hCj_nn : 0 ≤ C_j := by positivity
      have hcons_diff (k : Fin (N + 1)) :
          Differentiable ℂ (fun t' : Fin n → ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) (a k) t') :=
        differentiable_pi.mpr fun i ↦ by
          refine Fin.cases ?_ (fun m ↦ ?_) i
          · exact differentiable_const (a k)
          · exact differentiable_apply m
      have hdiff_j : DifferentiableOn ℂ (c_fn j) {t' | MvPolynomial.eval t' G_good ≠ 0} := by
        refine DifferentiableOn.fun_sum fun k _ ↦ (differentiableOn_const _).mul ?_
        refine hdiff.comp (hcons_diff k).differentiableOn fun t' ht' ↦ ?_
        rw [Set.mem_ofPred_eq, ← hGk_eval k t']
        intro h0
        apply ht'
        simp only [G_good, map_mul, map_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
      have hbd_j : ∀ t', MvPolynomial.eval t' G_good ≠ 0 → ‖c_fn j t'‖ ≤ C_j * (1 + ‖t'‖) ^ N := by
        intro t' ht'
        have hGk0 (k : Fin (N + 1)) : MvPolynomial.eval (Fin.cons (a k) t') G ≠ 0 := by
          rw [← hGk_eval k t']
          intro h0; apply ht'; simp only [G_good, map_mul, map_prod]
          rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
        have hnorm_cons (k : Fin (N + 1)) :
            1 + ‖Fin.cons (α := fun _ ↦ ℂ) (a k) t'‖ ≤ (1 + A_max) * (1 + ‖t'‖) := by
          have hle : ‖Fin.cons (α := fun _ ↦ ℂ) (a k) t'‖ ≤ max A_max ‖t'‖ := by
            rw [pi_norm_le_iff_of_nonneg (le_trans hA_nn (le_max_left _ _))]
            intro i
            refine Fin.cases ?_ (fun m ↦ ?_) i
            · exact (Finset.le_sup' (fun m : Fin (N + 1) ↦ ‖a m‖) (Finset.mem_univ k)).trans
                (le_max_left _ _)
            · exact (norm_le_pi_norm t' m).trans (le_max_right _ _)
          have hle2 : max A_max ‖t'‖ ≤ A_max + ‖t'‖ :=
            max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left hA_nn)
          nlinarith [norm_nonneg t']
        calc ‖c_fn j t'‖
            ≤ ∑ k : Fin (N + 1), ‖Vinv j k * S (Fin.cons (a k) t')‖ := norm_sum_le _ _
          _ ≤ ∑ k : Fin (N + 1), ‖Vinv j k‖ * (C * ((1 + A_max) * (1 + ‖t'‖)) ^ N) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left ((hbd _ (hGk0 k)).trans
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hnorm_cons k) N) hC))
                (norm_nonneg _)
          _ = C_j * (1 + ‖t'‖) ^ N := by
              rw [← Finset.sum_mul, mul_pow]; dsimp only [C_j]; ring
      exact exists_mvPolynomial_of_holo_compl_zeroLocus hGgood_ne hCj_nn hdiff_j hbd_j
    choose Q hQ using hc_poly
    let P : MvPolynomial (Fin (n + 1)) ℂ :=
      ∑ j : Fin (N + 1), MvPolynomial.X 0 ^ j.1 * MvPolynomial.rename Fin.succ (Q j)
    refine ⟨P, fun t ht ↦ ?_⟩
    have hagree_open : ∀ t₁ : Fin (n + 1) → ℂ,
        MvPolynomial.eval t₁ G ≠ 0 → MvPolynomial.eval (Fin.tail t₁) G_good ≠ 0 →
        S t₁ = MvPolynomial.eval t₁ P := fun t₁ ht₁ hgood ↦ by
      let t' : Fin n → ℂ := Fin.tail t₁
      let q : Polynomial ℂ := p.map (MvPolynomial.eval t')
      have hq0 : q ≠ 0 := fun h ↦ hgood <| by
        have hlc : MvPolynomial.eval t' p.leadingCoeff = 0 := by
          have h1 := congrArg (fun f : Polynomial ℂ ↦ f.coeff p.natDegree) h
          simpa [q] using h1
        simp only [G_good, map_mul]
        rw [show MvPolynomial.eval (Fin.tail t₁) p.leadingCoeff = 0 from hlc, zero_mul]
      let F_fin : Finset ℂ := q.roots.toFinset
      have hmemF (w : ℂ) : w ∉ F_fin ↔ MvPolynomial.eval (Fin.cons w t') G ≠ 0 := by
        rw [MvPolynomial.eval_eq_eval_mv_eval' t' w G]
        change w ∉ q.roots.toFinset ↔ q.eval w ≠ 0
        simp [Polynomial.mem_roots hq0]
      let f1 : ℂ → ℂ := fun w ↦ S (Fin.cons w t')
      have hf1_diff : DifferentiableOn ℂ f1 ((F_fin : Set ℂ)ᶜ) := by
        have hcons : Differentiable ℂ (fun w : ℂ ↦ Fin.cons (α := fun _ ↦ ℂ) w t') :=
          differentiable_pi.mpr fun i ↦ by
            refine Fin.cases ?_ (fun m ↦ ?_) i
            · exact differentiable_id
            · exact differentiable_const (t' m)
        exact hdiff.comp hcons.differentiableOn fun w hw ↦ (hmemF w).mp (by simpa using hw)
      have hf1_bd : ∀ w, w ∉ F_fin → ‖f1 w‖ ≤ (C * (1 + ‖t'‖) ^ N) * (1 + ‖w‖) ^ N := fun w hw ↦ by
        let v : Fin (n + 1) → ℂ := Fin.cons w t'
        have hnc : 1 + ‖v‖ ≤ (1 + ‖t'‖) * (1 + ‖w‖) := by
          have hle : ‖v‖ ≤ max ‖w‖ ‖t'‖ := by
            rw [pi_norm_le_iff_of_nonneg (le_trans (norm_nonneg w) (le_max_left _ _))]
            intro i
            refine Fin.cases (le_max_left _ _) (fun m ↦ (norm_le_pi_norm t' m).trans (le_max_right _ _)) i
          have hle2 : max ‖w‖ ‖t'‖ ≤ ‖w‖ + ‖t'‖ :=
            max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg w))
          nlinarith [norm_nonneg w, norm_nonneg t']
        calc ‖f1 w‖ ≤ C * (1 + ‖v‖) ^ N := hbd v ((hmemF w).mp hw)
          _ ≤ C * ((1 + ‖t'‖) * (1 + ‖w‖)) ^ N :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnc N) hC
          _ = (C * (1 + ‖t'‖) ^ N) * (1 + ‖w‖) ^ N := by rw [mul_pow]; ring
      obtain ⟨P₁, hP₁_deg, hP₁_eq⟩ := exists_poly_of_holo_compl_finset (by positivity) hf1_diff hf1_bd
      have hcoeff_eq (j : Fin (N + 1)) : P₁.coeff j.1 = c_fn j t' := by
        have hvec : (fun k : Fin (N + 1) ↦ S (Fin.cons (a k) t')) =
            V.mulVec (fun m : Fin (N + 1) ↦ P₁.coeff m.1) := by
          ext k
          have hak_notF : a k ∉ F_fin := (hmemF (a k)).mpr <| by
            rw [← hGk_eval k t']
            intro h0; apply hgood; simp only [G_good, map_mul, map_prod]
            rw [Finset.prod_eq_zero (Finset.mem_univ k) h0, mul_zero]
          change f1 (a k) = _
          rw [hP₁_eq (a k) hak_notF, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP₁_deg),
            ← Fin.sum_univ_eq_sum_range]
          simp [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, mul_comm]
        have hinv := congrFun (congrArg Vinv.mulVec hvec) j
        rw [Matrix.mulVec_mulVec, hVinv_mul, Matrix.one_mulVec] at hinv
        simpa [c_fn, Matrix.mulVec, dotProduct] using hinv.symm
      have ht₁_eq : Fin.cons (t₁ 0) t' = t₁ := Fin.cons_self_tail t₁
      have ht₁_notF : t₁ 0 ∉ F_fin := (hmemF (t₁ 0)).mpr (by rwa [ht₁_eq])
      calc S t₁ = f1 (t₁ 0) := by simp [f1, ht₁_eq]
        _ = P₁.eval (t₁ 0) := hP₁_eq (t₁ 0) ht₁_notF
        _ = ∑ j : Fin (N + 1), P₁.coeff j.1 * (t₁ 0) ^ j.1 := by
            rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP₁_deg),
              ← Fin.sum_univ_eq_sum_range]
        _ = ∑ j : Fin (N + 1), (t₁ 0) ^ j.1 * MvPolynomial.eval t' (Q j) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff_eq j, hQ j t' hgood, mul_comm]
        _ = MvPolynomial.eval t₁ P := by
            simp only [P, map_sum, map_mul, map_pow, MvPolynomial.eval_X,
              MvPolynomial.eval_rename]
            rfl
    -- Extend from `{eval G ≠ 0 ∧ eval (tail ·) G_good ≠ 0}` to `{eval G ≠ 0}` by continuity & density.
    let G_ext : MvPolynomial (Fin (n + 1)) ℂ := MvPolynomial.rename Fin.succ G_good
    have hGext_ne : G_ext ≠ 0 := fun h ↦ hGgood_ne <|
      MvPolynomial.rename_injective Fin.succ (Fin.succ_injective n) (by simpa [G_ext] using h)
    have hcont_mv : ∀ Q₀ : MvPolynomial (Fin (n + 1)) ℂ,
        Continuous fun x : Fin (n + 1) → ℂ ↦ MvPolynomial.eval x Q₀ := fun Q₀ ↦ by
      have heq : (fun x : Fin (n + 1) → ℂ ↦ MvPolynomial.eval x Q₀) =
          fun x ↦ ∑ d ∈ Q₀.support, Q₀.coeff d * ∏ i : Fin (n + 1), x i ^ d i :=
        funext fun x ↦ Q₀.eval_eq' x
      rw [heq]; fun_prop
    have hopenG : IsOpen {x : Fin (n + 1) → ℂ | MvPolynomial.eval x G ≠ 0} :=
      isOpen_ne.preimage (hcont_mv G)
    have hdense : Dense {x : Fin (n + 1) → ℂ | MvPolynomial.eval x G_ext ≠ 0} :=
      dense_mvPolynomial_eval_ne_zero G_ext hGext_ne
    have ht_cl : t ∈ closure ({x : Fin (n + 1) → ℂ | MvPolynomial.eval x G ≠ 0} ∩
        {x : Fin (n + 1) → ℂ | MvPolynomial.eval x G_ext ≠ 0}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopenG t ht
      obtain ⟨x, hx_ball, hx_ext⟩ := Metric.dense_iff.mp hdense t (min ε δ) (lt_min hε hδ_pos)
      exact ⟨x, ⟨hδ_sub (ball_subset_ball (min_le_right _ _) hx_ball), hx_ext⟩,
        dist_comm x t ▸ (mem_ball.mp hx_ball).trans_le (min_le_left _ _)⟩
    have hcontS : ContinuousAt S t := (hdiff.differentiableAt (hopenG.mem_nhds ht)).continuousAt
    have hcontP : ContinuousAt (fun x ↦ MvPolynomial.eval x P) t := (hcont_mv P).continuousAt
    by_contra hne
    have hopen_ne : {x : Fin (n + 1) → ℂ | S x ≠ MvPolynomial.eval x P} ∈ 𝓝 t :=
      Filter.mem_of_superset
        ((hcontS.sub hcontP).preimage_mem_nhds
          ((isOpen_ne (x := (0 : ℂ))).mem_nhds (sub_ne_zero.mpr hne)))
        fun _ hx ↦ sub_ne_zero.mp hx
    obtain ⟨x, hx_ne, hxG, hxext⟩ := mem_closure_iff_nhds.mp ht_cl _ hopen_ne
    have hx_good : MvPolynomial.eval (Fin.tail x) G_good ≠ 0 := by
      change MvPolynomial.eval (x ∘ Fin.succ) G_good ≠ 0
      simpa [G_ext, MvPolynomial.eval_rename] using hxext
    exact hx_ne (hagree_open x hxG hx_good)

end MultivarLiouville

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
