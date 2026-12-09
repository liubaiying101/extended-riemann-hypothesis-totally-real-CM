module

public import Lib.HilbertModularForms.Analytic.FourierExpansion
import Mathlib.Tactic.TypeStar

/-!
# Torus Orthogonality and Fourier Completeness Helpers

Provides the Haar-integral orthogonality and Stone–Weierstrass completeness lemmas on
`ι → UnitAddCircle` together with the dual-basis exponential summability estimates used by
`RMKoecherFourier`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem sum_abs_dualEquiv_le_of_pos (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
        (b.1 = 0 ∨ NumberField.IsTotallyPositive b.1) →
          ∑ j, |(dualEquiv I b j : ℝ)| ≤ K * ∑ w : InfinitePlace F, realEmb w b.1 := by
  let e := basisOfFractionalIdeal F I
  let K : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty
    fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun b hb ↦ ?_⟩
  have hnn (w) : 0 ≤ realEmb w b.1 :=
    hb.elim (fun h ↦ by simp [h])
      fun hp ↦ (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
  have htr (j) : ((dualEquiv I b j : ℤ) : ℝ) =
      ∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) := by
    exact_mod_cast (show ((dualEquiv I b j : ℤ) : ℂ) =
        ((∑ w : InfinitePlace F, realEmb w b.1 * realEmb w (e j) : ℝ) : ℂ) by
      rw [← Rat.cast_intCast, dualEquiv_apply I b j, trace_eq_sum_realEmb, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun w _ ↦ by simp [e])
  calc ∑ j, |(dualEquiv I b j : ℝ)|
      = ∑ j, |∑ w, realEmb w b.1 * realEmb w (e j)| :=
          Finset.sum_congr rfl fun j _ ↦ by rw [htr]
    _ ≤ ∑ j, ∑ w, realEmb w b.1 * |realEmb w (e j)| :=
          Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
            Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul, abs_of_nonneg (hnn w)]
    _ = ∑ w, (∑ j, |realEmb w (e j)|) * realEmb w b.1 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    _ ≤ K * ∑ w, realEmb w b.1 := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right
            ((Finset.le_sup' (fun w : InfinitePlace F ↦ ∑ j, |realEmb w (e j)|)
              (Finset.mem_univ w)).trans (le_max_right _ _)) (hnn w)

theorem summable_exp_neg_abs_pi_pos {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ι → ℤ ↦ Real.exp (-c * ∑ j, |(n j : ℝ)|)) := by
  classical
  let f : ℤ → ℝ := fun m ↦ Real.exp (-c * |(m : ℝ)|)
  have hfn : Summable (fun k : ℕ ↦ (Real.exp (-c)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have hf : Summable f := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm],
     hfn.congr fun k ↦ by simp [f, ← Real.exp_natCast_mul, mul_comm]⟩
  simp_rw [Finset.mul_sum, Real.exp_sum]
  refine summable_of_sum_le (c := (∑' m, f m) ^ Fintype.card ι)
    (fun n ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) fun u ↦ ?_
  let s : Finset ℤ := Finset.univ.biUnion fun j ↦ u.image (· j)
  exact ((Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hn ↦ Fintype.mem_piFinset.mpr fun j ↦
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hn⟩)
    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans_eq
    (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ f m), Finset.prod_const,
      Finset.card_univ])).trans
    (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      (hf.sum_le_tsum s fun _ _ ↦ (Real.exp_pos _).le) _)

theorem integral_pi_haarAddCircle_prod_fourier_eq {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    ∫ x : ι → UnitAddCircle, (∏ j, fourier (k j) (x j))
      ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = if k = 0 then 1 else 0 := by
  classical
  have h1d (m : ℤ) : ∫ u : UnitAddCircle, fourier m u ∂AddCircle.haarAddCircle =
      if m = 0 then 1 else 0 := by
    simpa [_root_.fourierCoeff, Pi.single_apply, eq_comm] using
      congr_fun (fourierCoeff_fourier (T := 1) 0) (-m)
  let e := (Fintype.equivFin ι).symm
  have hfin : ∀ (n : ℕ) (g : Fin n → ℤ),
      ∫ x : Fin n → UnitAddCircle, (∏ i, fourier (g i) (x i))
        ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) =
        ∏ i, ∫ u : UnitAddCircle, fourier (g i) u ∂AddCircle.haarAddCircle := fun n g ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← (measurePreserving_piFinSuccAbove
        (fun _ : Fin (n + 1) ↦ AddCircle.haarAddCircle) 0).symm.integral_comp']
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
        Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      rw [← ih (fun i ↦ g i.succ),
        integral_prod_mul (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
          (ν := Measure.pi fun _ : Fin n ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
          (fun u ↦ (fourier (g 0) u : ℂ)) (fun y ↦ ∏ i, (fourier (g i.succ) (y i) : ℂ))]
  rw [← (measurePreserving_piCongrLeft (fun _ ↦ AddCircle.haarAddCircle) e).integral_comp']
  have hp (x : Fin (Fintype.card ι) → UnitAddCircle) :
      (∏ j, fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j)) =
        ∏ i, fourier (k (e i)) (x i) :=
    (Fintype.prod_equiv e (fun i ↦ fourier (k (e i)) (x i))
      (fun j ↦ fourier (k j) (MeasurableEquiv.piCongrLeft (fun _ ↦ UnitAddCircle) e x j))
      fun i ↦ by simp [MeasurableEquiv.coe_piCongrLeft]).symm
  simp_rw [hp, hfin, h1d, e.prod_comp (fun j ↦ if k j = 0 then (1 : ℂ) else 0)]
  split_ifs with hk
  · simp [hk]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ absurd h hj)

theorem eq_zero_of_integral_prod_fourier_eq_zero_torus {ι : Type*} [Fintype ι]
    (h : C(ι → UnitAddCircle, ℂ))
    (hh : ∀ m : ι → ℤ, ∫ x, (∏ j, fourier (m j) (x j)) * h x
      ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 0) : h = 0 := by
  classical
  let μ : Measure (ι → UnitAddCircle) := Measure.pi fun _ ↦ AddCircle.haarAddCircle
  have hprob : IsProbabilityMeasure μ := ⟨by simp [μ]⟩
  have hi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (f : (ι → UnitAddCircle) → E) (hf : Continuous f) : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let χ (m : ι → ℤ) : C(ι → UnitAddCircle, ℂ) := ⟨fun x ↦ ∏ j, fourier (m j) (x j), by fun_prop⟩
  let A : StarSubalgebra ℂ C(ι → UnitAddCircle, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (Set.range χ)
      star_mem' := by
        change Algebra.adjoin ℂ (Set.range χ) ≤ star (Algebra.adjoin ℂ (Set.range χ))
        refine Algebra.adjoin_le ?_
        rintro _ ⟨m, rfl⟩
        exact Algebra.subset_adjoin ⟨-m, by ext x; simp [χ]⟩ }
  have hsep : A.SeparatesPoints := fun x y hxy ↦ by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
    refine ⟨_, ⟨χ (Pi.single j₀ 1), Algebra.subset_adjoin ⟨_, rfl⟩, rfl⟩, fun heq ↦ hj₀ ?_⟩
    have hpt (u : ι → UnitAddCircle) : χ (Pi.single j₀ 1) u = AddCircle.toCircle (u j₀) := by
      simp only [χ, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single j₀ (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)]
      simp
    dsimp only at heq; rw [hpt x, hpt y, Circle.coe_inj] at heq
    exact AddCircle.injective_toCircle one_ne_zero heq
  have hspan : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range χ) := by
    apply Algebra.adjoin_eq_span_of_subset
    refine Set.Subset.trans ?_ Submodule.subset_span
    intro _ hx
    refine Submonoid.closure_induction (fun _ ↦ id) ⟨0, by ext x; simp [χ]⟩
      (fun _ _ _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦
        ⟨m₁ + m₂, by subst hm₁ hm₂; ext x; simp [χ, Finset.prod_mul_distrib]⟩) hx
  have hA : ∀ g ∈ A, ∫ x, g x * h x ∂μ = 0 := fun g hg ↦ by
    have hg' : g ∈ Submodule.span ℂ (Set.range χ) := hspan ▸ hg
    clear hg
    induction hg' using Submodule.span_induction with
    | mem _ hm => obtain ⟨m, rfl⟩ := hm; exact hh m
    | zero => simp
    | add f₁ f₂ _ _ ih1 ih2 =>
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hi (fun x ↦ f₁ x * h x) ((map_continuous f₁).mul (map_continuous h)))
        (hi (fun x ↦ f₂ x * h x) ((map_continuous f₂).mul (map_continuous h))), ih1, ih2, add_zero]
    | smul c _ _ ih =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, ih, mul_zero]
  have hstar : ∫ x, (‖h x‖ ^ 2 : ℂ) ∂μ = 0 := by
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    have hmem : star h ∈ closure (A : Set C(ι → UnitAddCircle, ℂ)) :=
      StarSubalgebra.topologicalClosure_coe A ▸
        (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep ▸
          trivial : star h ∈ A.topologicalClosure)
    obtain ⟨g, hgA, hgd⟩ := Metric.mem_closure_iff.mp hmem (ε / (‖h‖ + 1)) (by positivity)
    have hsub : ∫ x, (star h) x * h x ∂μ = ∫ x, (star h - g) x * h x ∂μ := by
      simp_rw [ContinuousMap.sub_apply, sub_mul]
      rw [integral_sub
        (hi (fun x ↦ (star h) x * h x) ((map_continuous (star h)).mul (map_continuous h)))
        (hi (fun x ↦ g x * h x) ((map_continuous g).mul (map_continuous h))), hA g hgA, sub_zero]
    simp_rw [← (fun x ↦ by rw [ContinuousMap.star_apply, RCLike.star_def, Complex.conj_mul'] :
      ∀ x, ((star h) x * h x : ℂ) = (‖h x‖ ^ 2 : ℂ)), hsub, zero_add]
    exact ((norm_integral_le_integral_norm _).trans (integral_mono
      (hi (fun x ↦ ‖(star h - g) x * h x‖) ((map_continuous (star h - g)).mul (map_continuous h)).norm)
      (integrable_const ((ε / (‖h‖ + 1)) * ‖h‖)) fun x ↦ by
        change ‖(star h - g) x * h x‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul ((ContinuousMap.norm_coe_le_norm (star h - g) x).trans
          (by rw [← dist_eq_norm]; exact hgd.le)) (ContinuousMap.norm_coe_le_norm h x)
          (norm_nonneg _) (by positivity))).trans (by
      rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
      exact (mul_le_mul_of_nonneg_left (by linarith : ‖h‖ ≤ ‖h‖ + 1) (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  have hre : ∫ x, ‖h x‖ ^ 2 ∂μ = 0 := by
    have h1 := congrArg RCLike.re hstar
    rw [← integral_re (hi _ (by fun_prop : Continuous fun x ↦ (‖h x‖ ^ 2 : ℂ)))] at h1
    simpa [← Complex.ofReal_pow] using h1
  ext x₀; by_contra hx₀
  have hpos : 0 < ‖h x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx₀)
  have hn2 : Continuous (fun x ↦ ‖h x‖ ^ 2) := (map_continuous h).norm.pow 2
  have hnhds := hn2.continuousAt.eventually (le_mem_nhds (half_lt_self hpos))
  rw [nhds_pi] at hnhds; obtain ⟨_, U, hU, hsub⟩ := Filter.mem_pi'.mp hnhds
  let V j := interior (U j)
  have hμV : 0 < μ.real (Set.pi Set.univ V) := by
    rw [measureReal_def, Measure.pi_pi]
    exact ENNReal.toReal_pos (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      (isOpen_interior.measure_pos AddCircle.haarAddCircle
        ⟨x₀ j, mem_interior_iff_mem_nhds.mpr (hU j)⟩).ne')
      (ENNReal.prod_lt_top (fun _ _ ↦ measure_lt_top _ _)).ne
  have hle : ‖h x₀‖ ^ 2 / 2 * μ.real (Set.pi Set.univ V) ≤ ∫ x, ‖h x‖ ^ 2 ∂μ :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm] :
      ‖h x₀‖ ^ 2 / 2 * μ.real (Set.pi Set.univ V) =
        ∫ _x in Set.pi Set.univ V, ‖h x₀‖ ^ 2 / 2 ∂μ).trans_le
      ((setIntegral_mono_on (integrable_const _).integrableOn (hi _ hn2).integrableOn
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_interior) fun x hx ↦
        hsub fun j _ ↦ interior_subset (hx j (Set.mem_univ j))).trans
        (setIntegral_le_integral (hi _ hn2) (ae_of_all _ fun _ ↦ sq_nonneg _)))
  linarith [mul_pos (half_pos hpos) hμV]

end Lib.HilbertModularForms.Geometry.Engine
