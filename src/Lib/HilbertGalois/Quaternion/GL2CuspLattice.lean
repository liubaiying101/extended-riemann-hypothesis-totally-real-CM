module

public import Lib.Adelic.Adeles.Basic
import Lib.General.Groups.CongruenceSubgroups
import Lib.Speed
import Mathlib.Order.CompletePartialOrder

/-!
# Pure analytic and lattice bounds for Shimizu (1963) Lemma 5

Round-6 shared helper skeleton:
* `shimizu_denom_sq_lower`: exact sum-of-squares lower bound on the off-diagonal Bergman
  denominator `4 * ((c (x'² + y²) - (t² - 4d)/(4c))² + t² y²) ≥ y² (c² y² + t² + c² x'² + d)`.
* `lintegral_rpow_denom_x_le`: 1D `x'`-integral `∫⁻ (A + c² x'²)^{-k/2} dx' ≤ C_k / (|c| A^{(k-1)/2})`.
* `tsum_lattice_rpow_le`: full-lattice sum bound `∑_m ∏ (B_τ² + (α_τ + (b m)_τ)²)^{-p}`.
* `lintegral_cosh_hyperplane_le`: `s`-hyperplane integral bound `C * W^{-(2p - ε)}` (`W ≥ 1`).
* `tsum_balanced_norm_rpow_lt_top`: dyadic box-counting summability of `|N(c)|^{-s}` (`s > 1`)
  over balanced nonzero elements of `(1/N₀) 𝓞_F`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Extension of `s : {τ // τ ≠ τ₀} → ℝ` to a zero-sum vector on `InfinitePlace F`. -/
def extZeroSum (τ₀ : InfinitePlace F) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
    InfinitePlace F → ℝ :=
  fun τ ↦ if h : τ = τ₀ then -∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, s σ else s ⟨τ, h⟩

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- Exact polynomial sum-of-squares lower bound for the off-diagonal (`c ≠ 0`) Bergman denominator
in Shimizu (1963) Lemma 5. -/
theorem shimizu_denom_sq_lower {c d x' y t : ℝ} (hc : c ≠ 0) (hd : 0 < d) (hy : 0 < y) :
    y ^ 2 * (c ^ 2 * y ^ 2 + t ^ 2 + c ^ 2 * x' ^ 2 + d) ≤
      4 * ((c * (x' ^ 2 + y ^ 2) - (t ^ 2 - 4 * d) / (4 * c)) ^ 2 + (t * y) ^ 2) := by
  have h1 : 0 ≤ (4 * (c ^ 2 * x' ^ 2 + d) - t ^ 2) ^ 2 + 12 * (c ^ 2 * y ^ 2) ^ 2 +
      28 * (c ^ 2 * y ^ 2) * (c ^ 2 * x' ^ 2 + d) + 4 * (c ^ 2 * y ^ 2) * t ^ 2 := by positivity
  have h2 : 4 * c ^ 2 * (4 * ((c * (x' ^ 2 + y ^ 2) - (t ^ 2 - 4 * d) / (4 * c)) ^ 2 + (t * y) ^ 2) -
      y ^ 2 * (c ^ 2 * y ^ 2 + t ^ 2 + c ^ 2 * x' ^ 2 + d)) =
      (4 * (c ^ 2 * x' ^ 2 + d) - t ^ 2) ^ 2 + 12 * (c ^ 2 * y ^ 2) ^ 2 +
      28 * (c ^ 2 * y ^ 2) * (c ^ 2 * x' ^ 2 + d) + 4 * (c ^ 2 * y ^ 2) * t ^ 2 := by field_simp; ring
  rw [← sub_nonneg]; exact nonneg_of_mul_nonneg_right (h2 ▸ h1) (by positivity)

lemma lintegral_Ioc_bound {f : ℝ → ℝ≥0∞} {M : ℝ≥0∞} (hf : Measurable f)
    (hM : ∀ N : ℕ, ∫⁻ x in Set.Ioc (-(N : ℝ)) N, f x ≤ M) : ∫⁻ x, f x ≤ M := by
  have hmono : Monotone (fun N : ℕ ↦ (Set.Ioc (-(N : ℝ)) N).indicator f) := fun m n hmn x ↦ by
    dsimp only; by_cases hx : x ∈ Set.Ioc (-(m : ℝ)) m
    · have hx' : x ∈ Set.Ioc (-(n : ℝ)) n :=
        ⟨by linarith [hx.1, show (m : ℝ) ≤ n by exact_mod_cast hmn],
         by linarith [hx.2, show (m : ℝ) ≤ n by exact_mod_cast hmn]⟩
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
    · simp [Set.indicator_of_notMem hx]
  have hsup : ∀ x : ℝ, (⨆ N : ℕ, (Set.Ioc (-(N : ℝ)) N).indicator f x) = f x := fun x ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    have hx : x ∈ Set.Ioc (-(N : ℝ)) N := ⟨(abs_lt.mp hN).1, (abs_lt.mp hN).2.le⟩
    exact le_antisymm (iSup_le fun _ ↦ Set.indicator_le_self _ _ _)
      (le_iSup_of_le N (by rw [Set.indicator_of_mem hx]))
  calc ∫⁻ x, f x = ∫⁻ x, ⨆ N : ℕ, (Set.Ioc (-(N : ℝ)) N).indicator f x := by simp_rw [hsup]
    _ = ⨆ N : ℕ, ∫⁻ x, (Set.Ioc (-(N : ℝ)) N).indicator f x :=
        MeasureTheory.lintegral_iSup (fun _ ↦ hf.indicator measurableSet_Ioc) hmono
    _ ≤ M := iSup_le fun N ↦ by simpa [MeasureTheory.lintegral_indicator measurableSet_Ioc] using hM N

private lemma lintegral_inv_one_add_mul_sq_le {b : ℝ} (hb : b ≠ 0) :
    ∫⁻ x : ℝ, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) ≤ ENNReal.ofReal (Real.pi / |b|) := by
  refine lintegral_Ioc_bound (Measurable.ennreal_ofReal (Measurable.inv (by fun_prop))) fun N ↦ ?_
  rw [show ∫⁻ x in Set.Ioc (-(N : ℝ)) N, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) =
      ENNReal.ofReal (∫ x in (-(N : ℝ))..(N : ℝ), (1 + (b * x) ^ 2)⁻¹) by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (ofReal_integral_eq_lintegral_ofReal (((Continuous.inv₀ (by fun_prop)
      (fun x ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ inv_nonneg.mpr (add_nonneg zero_le_one (sq_nonneg _)))).symm]
  apply ENNReal.ofReal_le_ofReal
  have hsub : ∫ x in (-(N : ℝ))..(N : ℝ), (1 + (b * x) ^ 2)⁻¹ =
      (∫ u in (b * -(N : ℝ))..(b * (N : ℝ)), (1 + u ^ 2)⁻¹) / b := by
    rw [← intervalIntegral.mul_integral_comp_mul_left b (f := fun u ↦ (1 + u ^ 2)⁻¹)]; field_simp
  rw [hsub, integral_inv_one_add_sq]
  have h1 : Real.arctan (b * (N : ℝ)) - Real.arctan (b * -(N : ℝ)) ≤ Real.pi := by
    linarith [Real.arctan_lt_pi_div_two (b * (N : ℝ)), Real.neg_pi_div_two_lt_arctan (b * -(N : ℝ))]
  have h2 : -(Real.pi) ≤ Real.arctan (b * (N : ℝ)) - Real.arctan (b * -(N : ℝ)) := by
    linarith [Real.neg_pi_div_two_lt_arctan (b * (N : ℝ)), Real.arctan_lt_pi_div_two (b * -(N : ℝ))]
  rcases lt_or_gt_of_ne hb with hb_neg | hb_pos
  · rw [abs_of_neg hb_neg, ← neg_div_neg_eq _ b]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  · rw [abs_of_pos hb_pos]; exact div_le_div_of_nonneg_right h1 (by positivity)

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- 1D `x'`-integral bound `∫⁻ (A + c² x²)^{-k/2} ≤ C_k / (|c| A^{(k-1)/2})` for `k ≥ 3`. -/
theorem lintegral_rpow_denom_x_le {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A c : ℝ}, 0 < A → c ≠ 0 →
      ∫⁻ x : ℝ, ENNReal.ofReal ((A + c ^ 2 * x ^ 2) ^ (-(k : ℝ) / 2)) ≤
        ENNReal.ofReal (C / (|c| * A ^ (((k : ℝ) - 1) / 2))) := by
  refine ⟨Real.pi, Real.pi_pos, fun {A c} hA hc ↦ ?_⟩
  let b : ℝ := c / Real.sqrt A
  have hb : b ≠ 0 := div_ne_zero hc (Real.sqrt_pos.mpr hA).ne'
  have hpt : ∀ x : ℝ, (A + c ^ 2 * x ^ 2) ^ (-(k : ℝ) / 2) ≤
      A ^ (-(k : ℝ) / 2) * (1 + (b * x) ^ 2)⁻¹ := fun x ↦ by
    have heq : A + c ^ 2 * x ^ 2 = A * (1 + (b * x) ^ 2) := by
      simp only [b, div_pow, mul_pow, Real.sq_sqrt hA.le]; field_simp
    rw [heq, Real.mul_rpow hA.le (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.rpow_neg_one (1 + (b * x) ^ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
      (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk])
  calc ∫⁻ x : ℝ, ENNReal.ofReal ((A + c ^ 2 * x ^ 2) ^ (-(k : ℝ) / 2))
      ≤ ∫⁻ x : ℝ, ENNReal.ofReal (A ^ (-(k : ℝ) / 2)) * ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) :=
        lintegral_mono fun x ↦ by rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt x)
    _ = ENNReal.ofReal (A ^ (-(k : ℝ) / 2)) * ∫⁻ x : ℝ, ENNReal.ofReal ((1 + (b * x) ^ 2)⁻¹) :=
        lintegral_const_mul _ (Measurable.ennreal_ofReal (Measurable.inv (by fun_prop)))
    _ ≤ ENNReal.ofReal (A ^ (-(k : ℝ) / 2)) * ENNReal.ofReal (Real.pi / |b|) := by
        gcongr; exact lintegral_inv_one_add_mul_sq_le hb
    _ = ENNReal.ofReal (Real.pi / (|c| * A ^ (((k : ℝ) - 1) / 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
        have habs : |b| = |c| / A ^ ((1 : ℝ) / 2) := by
          rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hA), Real.sqrt_eq_rpow]
        rw [habs, div_div_eq_mul_div, mul_div_assoc', div_eq_mul_inv]
        calc A ^ (-(k : ℝ) / 2) * (Real.pi * A ^ ((1 : ℝ) / 2)) * |c|⁻¹
            = Real.pi * |c|⁻¹ * (A ^ (-(k : ℝ) / 2) * A ^ ((1 : ℝ) / 2)) := by ring
          _ = Real.pi * |c|⁻¹ * A ^ (-(((k : ℝ) - 1) / 2)) := by rw [← Real.rpow_add hA]; congr 2; ring
          _ = Real.pi / (|c| * A ^ (((k : ℝ) - 1) / 2)) := by
              rw [Real.rpow_neg hA.le, ← div_eq_mul_inv, ← div_eq_mul_inv, div_div, mul_comm]

lemma lintegral_pi_prod {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : ι → ℝ, ∏ i, f i (x i) = ∏ i, ∫⁻ x : ℝ, f i x := by
  have hnat : ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin n → ℝ, ∏ i, g i (x i) = ∏ i, ∫⁻ x : ℝ, g i x := by
    intro n; induction n with
    | zero => intro _ _; simp only [Finset.univ_eq_empty, Finset.prod_empty, MeasureTheory.lintegral_const,
        MeasureTheory.volume_pi, MeasureTheory.Measure.pi_empty_univ, one_mul]
    | succ n ih =>
      intro g hg
      have mp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      rw [← mp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
      simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.insertNth_zero, Fin.cons_zero, Fin.cons_succ, cast_eq]
      have hmeas2 : Measurable fun y : Fin n → ℝ ↦ ∏ i : Fin n, g i.succ (y i) :=
        Finset.measurable_prod _ fun i _ ↦ (hg i.succ).comp (measurable_pi_apply i)
      rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.lintegral_prod
        (f := fun a : ℝ × (Fin n → ℝ) ↦ g 0 a.1 * ∏ i : Fin n, g i.succ (a.2 i))
        (((hg 0).comp measurable_fst).mul (hmeas2.comp measurable_snd)).aemeasurable]
      trans ∫⁻ x : ℝ, g 0 x * ∏ i : Fin n, ∫⁻ y : ℝ, g i.succ y
      · refine lintegral_congr fun x ↦ ?_; dsimp only
        rw [MeasureTheory.lintegral_const_mul (g 0 x) hmeas2, ih _ (fun i ↦ hg i.succ)]
      · exact MeasureTheory.lintegral_mul_const _ (hg 0)
  let e := (Fintype.equivFin ι).symm
  have hmp := (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).lintegral_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e).measurableEmbedding (fun x : ι → ℝ ↦ ∏ i, f i (x i))
  rw [← hmp]
  simp_rw [← e.prod_comp, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  exact hnat _ (fun j ↦ f (e j)) (fun j ↦ hf (e j))

/-- Lattice-sum comparison bound for `∏_τ (B_τ² + (α_τ + (b m)_τ)²)^{-p}` (`p ≥ 1`). -/
theorem tsum_lattice_rpow_le (b : Module.Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ))
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : InfinitePlace F → ℝ), (∀ τ, 0 < B τ) →
      ∀ α : InfinitePlace F → ℝ,
        ∑' m : InfinitePlace F → ℤ,
          ENNReal.ofReal (∏ τ : InfinitePlace F,
            (B τ ^ 2 + (α τ + (∑ i : InfinitePlace F, (m i : ℝ) • b i) τ) ^ 2) ^ (-p)) ≤
          ENNReal.ofReal (C * ∏ τ : InfinitePlace F, (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let D := ZSpan.fundamentalDomain b
  obtain ⟨R₀, hR₀⟩ := (ZSpan.fundamentalDomain_isBounded b).exists_norm_le
  let R : ℝ := max R₀ 1; have hR_pos : 0 < R := lt_max_of_lt_right one_pos
  have hD_meas : MeasurableSet D := ZSpan.fundamentalDomain_measurableSet b
  have hD_lt_top : volume D < ⊤ := (ZSpan.fundamentalDomain_isBounded b).measure_lt_top
  let V : ℝ := (volume D).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b) hD_lt_top.ne
  have hV_eq : volume D = ENNReal.ofReal V := (ENNReal.ofReal_toReal hD_lt_top.ne).symm
  let K₁ : ℝ := max (4 * R) (4 ^ p * Real.pi); have hK₁_pos : 0 < K₁ := lt_max_of_lt_left (by positivity)
  refine ⟨V⁻¹ * K₁ ^ Fintype.card (InfinitePlace F), by positivity, fun B hB α ↦ ?_⟩
  let v (m : InfinitePlace F → ℤ) : InfinitePlace F → ℝ := ∑ i, (m i : ℝ) • b i
  let f (τ : InfinitePlace F) (u : ℝ) : ℝ := if |u| ≤ 2 * R then B τ ^ (-2 * p) else 4 ^ p * (B τ ^ 2 + u ^ 2) ^ (-p)
  have hf_meas : ∀ τ, Measurable fun u ↦ ENNReal.ofReal (f τ u) := fun τ ↦
    Measurable.ennreal_ofReal (Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const (by fun_prop))
  let Dm (m : InfinitePlace F → ℤ) : Set (InfinitePlace F → ℝ) := (α + v m) +ᵥ D
  have hDm_disj : Pairwise (fun m₁ m₂ ↦ Disjoint (Dm m₁) (Dm m₂)) := fun m₁ m₂ hne ↦
    Set.disjoint_left.mpr fun x ⟨d₁, hd₁, hdx₁⟩ ⟨d₂, hd₂, hdx₂⟩ ↦ by
      have hv_eq : (v m₁ - v m₂) +ᵥ d₁ = d₂ := by
        have h1 : α + v m₁ + d₁ = α + v m₂ + d₂ := by simpa [vadd_eq_add] using hdx₁.trans hdx₂.symm
        ext τ; have := congrFun h1 τ; dsimp at this ⊢; linarith
      have hmem : v m₁ - v m₂ ∈ Submodule.span ℤ (Set.range b) := by
        have heq' : v m₁ - v m₂ = ∑ i, (m₁ i - m₂ i : ℤ) • b i := by
          simp only [v, ← Finset.sum_sub_distrib, ← sub_smul, Int.cast_smul_eq_zsmul ℝ]
        rw [heq']; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨_, _, huniq⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b d₁
      have h0 : (0 : Submodule.span ℤ (Set.range b)) +ᵥ d₁ ∈ D := by change (0 : InfinitePlace F → ℝ) + d₁ ∈ D; rwa [zero_add]
      have hsub0 : v m₁ - v m₂ = 0 := (congrArg Subtype.val
        ((huniq 0 h0).trans (huniq ⟨v m₁ - v m₂, hmem⟩ (show (v m₁ - v m₂) +ᵥ d₁ ∈ D from hv_eq ▸ hd₂)).symm)).symm
      apply hne; ext i
      have hi := Fintype.linearIndependent_iff.mp b.linearIndependent
        (fun j ↦ ((m₁ j : ℝ) - (m₂ j : ℝ)))
        (by simpa [v, sub_smul, Finset.sum_sub_distrib] using hsub0) i
      exact Int.cast_injective (sub_eq_zero.mp hi)
  have hm_le : ∀ m : InfinitePlace F → ℤ,
      volume D * ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p)) ≤
        ∫⁻ x in Dm m, ∏ τ, ENNReal.ofReal (f τ (x τ)) := fun m ↦ by
    rw [← MeasureTheory.measure_vadd volume (α + v m) D, mul_comm, ← MeasureTheory.setLIntegral_const]
    refine MeasureTheory.setLIntegral_mono' (MeasurableSet.const_vadd hD_meas _) fun x ⟨d, hd, hdx⟩ ↦ ?_
    subst hdx; rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity)]
    refine Finset.prod_le_prod fun τ _ ↦ ENNReal.ofReal_le_ofReal ?_
    change (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p) ≤ f τ (((α + v m) +ᵥ d) τ)
    have hd_le : |d τ| ≤ R := (norm_le_pi_norm d τ).trans ((hR₀ d hd).trans (le_max_left R₀ 1))
    rw [show ((α + v m) +ᵥ d) τ = α τ + (v m) τ + d τ by simp [vadd_eq_add, add_assoc]]; dsimp only [f]
    split_ifs with hle
    · calc (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p) ≤ (B τ ^ 2) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos (hB τ)) (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
        _ = B τ ^ (-2 * p) := by rw [← Real.rpow_natCast (B τ) 2, ← Real.rpow_mul (hB τ).le]; ring_nf
    · push Not at hle
      have hhalf : |α τ + (v m) τ| ≥ |α τ + (v m) τ + d τ| / 2 := by
        have := abs_sub_abs_le_abs_sub (α τ + (v m) τ + d τ) (d τ); simp only [add_sub_cancel_right] at this; linarith
      have hsq : (1 / 4 : ℝ) * (α τ + (v m) τ + d τ) ^ 2 ≤ (α τ + (v m) τ) ^ 2 := by
        nlinarith [sq_abs (α τ + (v m) τ), sq_abs (α τ + (v m) τ + d τ)]
      calc (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p)
          ≤ ((1 / 4 : ℝ) * (B τ ^ 2 + (α τ + (v m) τ + d τ) ^ 2)) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num)
              (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hB τ)) (sq_nonneg _))) (by linarith [sq_pos_of_pos (hB τ)]) (by linarith)
        _ = 4 ^ p * (B τ ^ 2 + (α τ + (v m) τ + d τ) ^ 2) ^ (-p) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
  have hf_int : ∀ τ : InfinitePlace F, ∫⁻ u : ℝ, ENNReal.ofReal (f τ u) ≤
      ENNReal.ofReal (K₁ * (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := fun τ ↦ by
    have hB2p : 0 ≤ B τ ^ (-2 * p) := Real.rpow_nonneg (hB τ).le _
    have h4p : 0 ≤ (4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) _
    have hpt : ∀ u : ℝ, ENNReal.ofReal (f τ u) ≤
        (Set.Icc (-2 * R) (2 * R)).indicator (fun _ ↦ ENNReal.ofReal (B τ ^ (-2 * p))) u +
        ENNReal.ofReal (4 ^ p * B τ ^ (-2 * p)) * ENNReal.ofReal ((1 + ((B τ)⁻¹ * u) ^ 2)⁻¹) := fun u ↦ by
      dsimp only [f]; split_ifs with hu
      · rw [Set.indicator_of_mem (Set.mem_Icc.mpr (by simpa [neg_mul] using abs_le.mp hu))]; exact le_self_add
      · rw [Set.indicator_of_notMem (by simpa [abs_le] using hu), zero_add, ← ENNReal.ofReal_mul (mul_nonneg h4p hB2p)]
        apply ENNReal.ofReal_le_ofReal
        have heq : B τ ^ 2 + u ^ 2 = B τ ^ 2 * (1 + ((B τ)⁻¹ * u) ^ 2) := by field_simp [(hB τ).ne']
        rw [heq, Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (B τ) 2, ← Real.rpow_mul (hB τ).le, Nat.cast_ofNat]
        have hpow : (1 + ((B τ)⁻¹ * u) ^ 2) ^ (-p) ≤ (1 + ((B τ)⁻¹ * u) ^ 2)⁻¹ := by
          rw [← Real.rpow_neg_one (1 + ((B τ)⁻¹ * u) ^ 2)]
          exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _)) (by linarith)
        rw [show (2 : ℝ) * -p = -2 * p by ring]
        exact le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hB2p) h4p) (by ring_nf; rfl)
    calc ∫⁻ u : ℝ, ENNReal.ofReal (f τ u)
        ≤ (∫⁻ u : ℝ, (Set.Icc (-2 * R) (2 * R)).indicator (fun _ ↦ ENNReal.ofReal (B τ ^ (-2 * p))) u) +
            ENNReal.ofReal (4 ^ p * B τ ^ (-2 * p)) * ∫⁻ u : ℝ, ENNReal.ofReal ((1 + ((B τ)⁻¹ * u) ^ 2)⁻¹) := by
          refine (lintegral_mono hpt).trans_eq ?_
          have hmeas : Measurable fun u : ℝ ↦ ENNReal.ofReal ((1 + ((B τ)⁻¹ * u) ^ 2)⁻¹) := by fun_prop
          rw [lintegral_add_left (Measurable.indicator measurable_const measurableSet_Icc),
            lintegral_const_mul _ hmeas]
      _ ≤ ENNReal.ofReal (4 * R * B τ ^ (-2 * p)) +
            ENNReal.ofReal (4 ^ p * B τ ^ (-2 * p)) * ENNReal.ofReal (Real.pi / |(B τ)⁻¹|) := by
          gcongr
          · rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
              show 2 * R - -2 * R = 4 * R by ring, ← ENNReal.ofReal_mul (by positivity), mul_comm]
          · exact lintegral_inv_one_add_mul_sq_le (inv_ne_zero (hB τ).ne')
      _ ≤ ENNReal.ofReal (K₁ * (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have heq : 4 ^ p * B τ ^ (-2 * p) * (Real.pi / |(B τ)⁻¹|) = 4 ^ p * Real.pi * B τ ^ (-(2 * p - 1)) := by
            rw [abs_inv, abs_of_pos (hB τ), div_inv_eq_mul]
            calc 4 ^ p * B τ ^ (-2 * p) * (Real.pi * B τ) = 4 ^ p * Real.pi * (B τ ^ (-2 * p) * B τ ^ (1 : ℝ)) := by
                  rw [Real.rpow_one]; ring
              _ = 4 ^ p * Real.pi * B τ ^ (-(2 * p - 1)) := by rw [← Real.rpow_add (hB τ)]; congr 2; ring
          rw [heq]; have hB2p1 : 0 ≤ B τ ^ (-(2 * p - 1)) := Real.rpow_nonneg (hB τ).le _
          nlinarith [le_max_left (4 * R) (4 ^ p * Real.pi), le_max_right (4 * R) (4 ^ p * Real.pi)]
  have hsum : volume D * ∑' m : InfinitePlace F → ℤ, ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p)) ≤
      ENNReal.ofReal (K₁ ^ Fintype.card (InfinitePlace F) * ∏ τ, (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by
    calc volume D * ∑' m, ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p))
        = ∑' m, (volume D * ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p))) := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' m, ∫⁻ x in Dm m, ∏ τ, ENNReal.ofReal (f τ (x τ)) := tsum_le_tsum hm_le
      _ = ∫⁻ x in ⋃ m, Dm m, ∏ τ, ENNReal.ofReal (f τ (x τ)) :=
          (MeasureTheory.lintegral_iUnion (fun m ↦ MeasurableSet.const_vadd hD_meas _) hDm_disj _).symm
      _ ≤ ∫⁻ x : InfinitePlace F → ℝ, ∏ τ, ENNReal.ofReal (f τ (x τ)) := MeasureTheory.setLIntegral_le_lintegral _ _
      _ = ∏ τ : InfinitePlace F, ∫⁻ u : ℝ, ENNReal.ofReal (f τ u) := lintegral_pi_prod _ hf_meas
      _ ≤ ∏ τ : InfinitePlace F, ENNReal.ofReal (K₁ * (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) :=
          Finset.prod_le_prod fun τ _ ↦ hf_int τ
      _ = ENNReal.ofReal (K₁ ^ Fintype.card (InfinitePlace F) * ∏ τ, (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by
          rw [← ENNReal.ofReal_prod_of_nonneg (fun τ _ ↦ mul_nonneg hK₁_pos.le
            (add_nonneg (Real.rpow_nonneg (hB τ).le _) (Real.rpow_nonneg (hB τ).le _))),
            Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  calc ∑' m, ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p))
      = ENNReal.ofReal V⁻¹ * (volume D * ∑' m, ENNReal.ofReal (∏ τ, (B τ ^ 2 + (α τ + (v m) τ) ^ 2) ^ (-p))) := by
        rw [hV_eq, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hV_pos.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal V⁻¹ * ENNReal.ofReal (K₁ ^ Fintype.card (InfinitePlace F) * ∏ τ, (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by gcongr
    _ = ENNReal.ofReal (V⁻¹ * K₁ ^ Fintype.card (InfinitePlace F) * ∏ τ, (B τ ^ (-2 * p) + B τ ^ (-(2 * p - 1)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_assoc]


end Lib.HilbertGalois
