module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
import Lib.HilbertModularForms.Analytic.FourierShift
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.TypeStar

/-!
# Absolute convergence of the inner lattice sum `innerLatticeSum`

Proves `summable_prod_inv_one_add_abs_rpow` for fractional ideals embedded in `F ⊗ ℝ` and
deduces absolute convergence `summable_innerLatticeSum` for `Re(2s + k) > 1`.
-/

@[expose] public section
noncomputable section

open Complex IsDedekindDomain NumberField UpperHalfPlane
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem summable_prod_inv_one_add_abs_rpow (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable fun v : (I : FractionalIdeal (𝓞 F)⁰ F) ↦
      ∏ w : InfinitePlace F, (1 + |realEmb w v.1|) ^ (-σ) := by
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F)
  let b := basisOfFractionalIdeal F I
  let e : (InfinitePlace F → ℝ) →L[ℝ] (ι → ℝ) := (basisEmbRealEquiv I).symm.toContinuousLinearEquiv
  let N : ℤ := ⌈‖e‖⌉ + 1
  let B : Finset (ι → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-N) N
  let n (v : (I : FractionalIdeal (𝓞 F)⁰ F)) (w : InfinitePlace F) : ℤ := ⌊realEmb w v.1⌋
  have h1d : Summable fun m : ℤ ↦ (1 + |(m : ℝ)|) ^ (-σ) := by
    have hnat : Summable fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-σ) :=
      ((Real.summable_nat_rpow_inv.mpr hσ).comp_injective Nat.succ_injective).congr fun k ↦ by
        simp only [Function.comp_apply, Nat.cast_succ, add_comm]
        rw [← Real.rpow_neg (by positivity)]
    exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat.congr fun k ↦ by simp,
      hnat.congr fun k ↦ by simp⟩
  let h (m : InfinitePlace F → ℤ) : ℝ := ∏ w : InfinitePlace F, (1 + |(m w : ℝ)|) ^ (-σ)
  have hh : Summable h := by
    refine summable_of_sum_le (c := (∑' m : ℤ, (1 + |(m : ℝ)|) ^ (-σ)) ^ Fintype.card (InfinitePlace F))
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun u ↦ ?_
    let s : Finset ℤ := Finset.univ.biUnion fun w ↦ u.image (· w)
    exact ((Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hm ↦ Fintype.mem_piFinset.mpr fun w ↦ Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w,
        Finset.mem_image_of_mem _ hm⟩)
      fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity).trans_eq
      (by rw [← Finset.prod_univ_sum (fun _ ↦ s) (fun _ m ↦ (1 + |(m : ℝ)|) ^ (-σ)),
        Finset.prod_const, Finset.card_univ])).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (h1d.sum_le_tsum s fun _ _ ↦ by positivity) _)
  have hfib (u : Finset (I : FractionalIdeal (𝓞 F)⁰ F)) (m : InfinitePlace F → ℤ) :
      (u.filter fun v ↦ n v = m).card ≤ B.card := by
    by_cases he : (u.filter fun v ↦ n v = m).Nonempty
    · obtain ⟨v₀, hv₀⟩ := he
      have hm₀ : n v₀ = m := (Finset.mem_filter.mp hv₀).2
      have hex (v : ↥(I : FractionalIdeal (𝓞 F)⁰ F)) :
          ∃ c : ι → ℤ, ∑ j, c j • b j = v.1 :=
        (Submodule.mem_span_range_iff_exists_fun ℤ).mp
          ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mpr v.2)
      let repr (v : ↥(I : FractionalIdeal (𝓞 F)⁰ F)) : ι → ℤ := (hex v).choose
      have hrepr (v : ↥(I : FractionalIdeal (𝓞 F)⁰ F)) : ∑ j, repr v j • b j = v.1 :=
        (hex v).choose_spec
      let subI (v₁ v₂ : ↥(I : FractionalIdeal (𝓞 F)⁰ F)) : ↥(I : FractionalIdeal (𝓞 F)⁰ F) :=
        ⟨v₁.1 - v₂.1, Submodule.sub_mem _ v₁.2 v₂.2⟩
      refine Finset.card_le_card_of_injOn (fun v ↦ repr (subI v v₀)) (fun v hv ↦ ?_)
        (fun v₁ _ v₂ _ heq ↦ ?_)
      · have hnv : n v = m := (Finset.mem_filter.mp hv).2
        have hdiff : ∀ w, |realEmb w (v.1 - v₀.1)| ≤ 1 := fun w ↦ by
          have h1 := Int.floor_le (realEmb w v.1)
          have h2 := Int.lt_floor_add_one (realEmb w v.1)
          have h3 := Int.floor_le (realEmb w v₀.1)
          have h4 := Int.lt_floor_add_one (realEmb w v₀.1)
          have heq_w : ⌊realEmb w v.1⌋ = ⌊realEmb w v₀.1⌋ := by
            simpa [n] using congr_fun (hnv.trans hm₀.symm) w
          have heq_r : (⌊realEmb w v.1⌋ : ℝ) = (⌊realEmb w v₀.1⌋ : ℝ) := by exact_mod_cast heq_w
          rw [map_sub]; exact abs_le.mpr ⟨by linarith, by linarith⟩
        have he_eq : basisEmbRealEquiv I (fun j ↦ (repr (subI v v₀) j : ℝ)) =
            fun w ↦ realEmb w (v.1 - v₀.1) := by
          ext w
          have hsum : ∑ j, repr (subI v v₀) j • b j = v.1 - v₀.1 := hrepr (subI v v₀)
          rw [basisEmbRealEquiv_apply, ← hsum, map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_zsmul, zsmul_eq_mul]
        have hnorm : ‖fun j ↦ (repr (subI v v₀) j : ℝ)‖ ≤ ‖e‖ * 1 := by
          rw [← ContinuousLinearEquiv.symm_apply_apply (basisEmbRealEquiv I).toContinuousLinearEquiv
            (fun j ↦ (repr (subI v v₀) j : ℝ)), ← show e = _ from rfl]
          refine (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro w
          rw [Real.norm_eq_abs]
          change |basisEmbRealEquiv I (fun j ↦ (repr (subI v v₀) j : ℝ)) w| ≤ 1
          rw [he_eq]; exact hdiff w
        refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_
        have hN : ‖e‖ ≤ (N : ℝ) := by
          have := Int.le_ceil ‖e‖
          dsimp only [N]; push_cast; linarith
        have hj : |(repr (subI v v₀) j : ℝ)| ≤ (N : ℝ) :=
          (norm_le_pi_norm (fun j ↦ (repr (subI v v₀) j : ℝ)) j).trans
            (hnorm.trans (by linarith))
        exact_mod_cast abs_le.mp hj
      · have : v₁.1 - v₀.1 = v₂.1 - v₀.1 := by
          have h1 : ∑ j, repr (subI v₁ v₀) j • b j = v₁.1 - v₀.1 := hrepr (subI v₁ v₀)
          have h2 : ∑ j, repr (subI v₂ v₀) j • b j = v₂.1 - v₀.1 := hrepr (subI v₂ v₀)
          have heq' : ∀ j, repr (subI v₁ v₀) j = repr (subI v₂ v₀) j := congr_fun heq
          simp only [← h1, ← h2, heq']
        exact Subtype.ext (sub_left_injective this)
    · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty]; exact Nat.zero_le _
  have hsum_n : Summable fun v : (I : FractionalIdeal (𝓞 F)⁰ F) ↦ h (n v) := by
    refine summable_of_sum_le (c := (B.card : ℝ) * ∑' m, h m)
      (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun u ↦ ?_
    calc ∑ v ∈ u, h (n v) = ∑ m ∈ u.image n, ∑ _v ∈ u.filter (fun v ↦ n v = m), h m := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := u.image n)
            (fun x hx ↦ Finset.mem_image_of_mem n hx) (fun v ↦ h (n v))]
          exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun v hv ↦ by
            rw [(Finset.mem_filter.mp hv).2]
      _ ≤ ∑ m ∈ u.image n, (B.card : ℝ) * h m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hfib u m)
            (Finset.prod_nonneg fun _ _ ↦ by positivity)
      _ ≤ (B.card : ℝ) * ∑' m, h m := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hh.sum_le_tsum (u.image n) fun _ _ ↦
            Finset.prod_nonneg fun _ _ ↦ by positivity) (Nat.cast_nonneg _)
  refine (hsum_n.mul_left ((2 : ℝ) ^ (Fintype.card (InfinitePlace F) * σ))).of_nonneg_of_le
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun v ↦ ?_
  calc ∏ w, (1 + |realEmb w v.1|) ^ (-σ)
      ≤ ∏ w, ((2 : ℝ) ^ σ * (1 + |(n v w : ℝ)|) ^ (-σ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ by
          have hle : 1 + |(n v w : ℝ)| ≤ 2 * (1 + |realEmb w v.1|) := by
            have h1 := Int.floor_le (realEmb w v.1)
            have h2 := Int.lt_floor_add_one (realEmb w v.1)
            rcases abs_cases (realEmb w v.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
              rcases abs_cases (n v w : ℝ) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
          have hr := Real.rpow_le_rpow_of_nonpos (by positivity)
            (show 2⁻¹ * (1 + |(n v w : ℝ)|) ≤ 1 + |realEmb w v.1| by linarith) (by linarith : -σ ≤ 0)
          rwa [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
            ← Real.rpow_neg (by positivity), neg_neg] at hr
    _ = (2 : ℝ) ^ (Fintype.card (InfinitePlace F) * σ) * h (n v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast,
          ← Real.rpow_mul (by positivity)]
        simp [h, mul_comm]

theorem summable_innerLatticeSum {k : ℤ} (L₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {u : F} (hu : u ≠ 0) (v₀ : F) (z : HilbertHalfSpace F) {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    Summable fun v : (L₂ : FractionalIdeal (𝓞 F)⁰ F) ↦ ‖eisTerm k s u (v₀ + v.1) z‖ := by
  let σ : ℝ := 2 * s.re + (k : ℝ)
  have hσ : 1 < σ := hs
  let a : InfinitePlace F → ℝ := fun w ↦ realEmb w u * (z w).re + realEmb w v₀
  let b : InfinitePlace F → ℝ := fun w ↦ realEmb w u * (z w).im
  have hb : ∀ w, b w ≠ 0 := fun w ↦ mul_ne_zero ((map_ne_zero _).mpr hu) (z w).im_pos.ne'
  let M : ℝ := ∏ w : InfinitePlace F, (1 + (1 + |a w|) / |b w|) ^ σ
  refine ((summable_prod_inv_one_add_abs_rpow L₂ hσ).mul_left M).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun v ↦ ?_
  have hne : ¬(u = 0 ∧ v₀ + v.1 = 0) := fun h ↦ hu h.1
  have heis : eisTerm k s u (v₀ + v.1) z = ∏ w : InfinitePlace F,
      ((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)) ^ (-k) *
        ((‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) := by
    classical
    dsimp only [eisTerm]; simp [hne]
  rw [heis, norm_prod]
  have hterm : ∀ w : InfinitePlace F,
      ‖((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)) ^ (-k) *
        ((‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ ≤
      (1 + (1 + |a w|) / |b w|) ^ σ * (1 + |realEmb w v.1|) ^ (-σ) := fun w ↦ by
    set ζ : ℂ := (realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)
    have hζre : ζ.re = realEmb w v.1 + a w := by
      simp [ζ, a, map_add]; ring
    have hζim : ζ.im = b w := by simp [ζ, b]
    have hζne : ζ ≠ 0 := fun h ↦ hb w (by rw [← hζim, h, Complex.zero_im])
    rw [norm_eisTerm_factor_eq hζne]
    have h1 : |b w| ≤ ‖ζ‖ := by rw [← hζim]; exact Complex.abs_im_le_norm ζ
    have h2 : |realEmb w v.1 + a w| ≤ ‖ζ‖ := by rw [← hζre]; exact Complex.abs_re_le_norm ζ
    have h3 : 1 + |realEmb w v.1| ≤ (1 + (1 + |a w|) / |b w|) * ‖ζ‖ := by
      have hbw : 0 < |b w| := abs_pos.mpr (hb w)
      have h1a : 1 + |realEmb w v.1| ≤ |realEmb w v.1 + a w| + (1 + |a w|) := by
        have := abs_sub_abs_le_abs_sub (realEmb w v.1) (-a w); simp at this; linarith
      calc 1 + |realEmb w v.1| ≤ |realEmb w v.1 + a w| + (1 + |a w|) := h1a
        _ = |realEmb w v.1 + a w| + (1 + |a w|) / |b w| * |b w| := by
            rw [div_mul_cancel₀ _ hbw.ne']
        _ ≤ ‖ζ‖ + (1 + |a w|) / |b w| * ‖ζ‖ := by gcongr
        _ = (1 + (1 + |a w|) / |b w|) * ‖ζ‖ := by ring
    have hr := Real.rpow_le_rpow_of_nonpos (by positivity) h3 (by linarith : -σ ≤ 0)
    rw [Real.mul_rpow (by positivity) (norm_nonneg _)] at hr
    calc ‖ζ‖ ^ (-σ) = ((1 + (1 + |a w|) / |b w|) ^ σ *
          (1 + (1 + |a w|) / |b w|) ^ (-σ)) * ‖ζ‖ ^ (-σ) := by
          rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_mul]
      _ = (1 + (1 + |a w|) / |b w|) ^ σ *
          ((1 + (1 + |a w|) / |b w|) ^ (-σ) * ‖ζ‖ ^ (-σ)) := mul_assoc _ _ _
      _ ≤ (1 + (1 + |a w|) / |b w|) ^ σ * (1 + |realEmb w v.1|) ^ (-σ) := by gcongr
  calc ∏ w : InfinitePlace F, ‖((realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)) ^ (-k) *
          ((‖(realEmb w u : ℂ) * (z w : ℂ) + (realEmb w (v₀ + v.1) : ℂ)‖ ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      ≤ ∏ w : InfinitePlace F, ((1 + (1 + |a w|) / |b w|) ^ σ * (1 + |realEmb w v.1|) ^ (-σ)) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ hterm w
    _ = M * ∏ w : InfinitePlace F, (1 + |realEmb w v.1|) ^ (-σ) := by rw [Finset.prod_mul_distrib]

end Lib.HilbertModularForms
