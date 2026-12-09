module

public import Lib.HilbertModularForms.Analytic.FourierTorus
import Mathlib.Tactic.TypeStar

/-!
# Vertical-shift invariance and scaling of Hilbert Fourier coefficients

Defines horizontal slices `realLinCombAt` at arbitrary positive imaginary height
`y : InfinitePlace F → ℝ` (`∀ w, 0 < y w`), the real basis-embedding equivalence
`basisEmbRealEquiv`, Cauchy vertical-shift invariance `fourierCoeff_eq_integral_shift`, positive
scaling covariance `fourierCoeff_scale_pos`, and unit-multiplication invariance
`fourierCoeff_unit_mul`.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Module NumberField UpperHalfPlane
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane

namespace Lib.HilbertModularForms

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The horizontal slice `t ↦ ∑_j t_j e_j + i · y ∈ ℍ^F` at arbitrary positive imaginary height
`y : InfinitePlace F → ℝ` (`∀ w, 0 < y w`). -/
def realLinCombAt (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :
    HilbertHalfSpace F :=
  fun w ↦
    ⟨(∑ j, t j * realEmb w (basisOfFractionalIdeal F I j) : ℝ) + (y w : ℂ) * Complex.I, by
      simpa using hy w⟩

@[simp]
theorem realLinCombAt_coe (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) (w : InfinitePlace F) :
    ((realLinCombAt I y hy t w : UpperHalfPlane) : ℂ) =
      (∑ j, t j * realEmb w (basisOfFractionalIdeal F I j) : ℝ) + (y w : ℂ) * Complex.I :=
  rfl

@[simp]
theorem realLinCombAt_im (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) (w : InfinitePlace F) :
    (realLinCombAt I y hy t w).im = y w := by
  simp [realLinCombAt]

theorem realLinCombAt_one (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :
    realLinCombAt I (fun _ ↦ 1) (fun _ ↦ zero_lt_one) t = realLinComb I t := by
  ext w; simp [realLinCombAt, realLinComb]

/-- The real basis-embedding isomorphism `(ι → ℝ) ≃ₗ[ℝ] (InfinitePlace F → ℝ)`. -/
def basisEmbRealEquiv (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) ≃ₗ[ℝ]
      (InfinitePlace F → ℝ) := by
  let L : (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) →ₗ[ℝ]
      (InfinitePlace F → ℝ) :=
    { toFun := fun t w ↦ ∑ j, t j * realEmb w (basisOfFractionalIdeal F I j)
      map_add' := fun _ _ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by ext w; simp [Finset.mul_sum, mul_assoc] }
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro t ht
    have hC : basisEmbEquiv I (fun j ↦ (t j : ℂ)) = 0 := by
      ext w
      change ∑ j, (t j : ℂ) * (realEmb w (basisOfFractionalIdeal F I j) : ℂ) = 0
      simpa [L, Complex.ofReal_sum, Complex.ofReal_mul] using
        congrArg Complex.ofReal (congr_fun (LinearMap.mem_ker.mp ht) w)
    exact funext fun j ↦ Complex.ofReal_eq_zero.mp (congr_fun ((basisEmbEquiv I).map_eq_zero_iff.mp hC) j)
  exact LinearEquiv.ofBijective L ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [card_chooseBasis_eq_card_infinitePlace I])).mp hinj⟩

@[simp]
theorem basisEmbRealEquiv_apply (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) (w : InfinitePlace F) :
    basisEmbRealEquiv I t w = ∑ j, t j * realEmb w (basisOfFractionalIdeal F I j) :=
  rfl

theorem continuous_comp_realLinCombAt {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    Continuous (fun t ↦ φ (realLinCombAt I y hy t)) := by
  have hcoe : Continuous (fun t w ↦ (realLinCombAt I y hy t w : ℂ)) :=
    continuous_pi fun w ↦ by simp_rw [realLinCombAt_coe]; fun_prop
  have heq : (fun t ↦ φ (realLinCombAt I y hy t)) =
      (fun z : InfinitePlace F → ℂ ↦ φ fun w ↦ UpperHalfPlane.ofComplex (z w)) ∘
        (fun t w ↦ (realLinCombAt I y hy t w : ℂ)) :=
    funext fun t ↦ congrArg φ (funext fun w ↦ (UpperHalfPlane.ofComplex_apply _).symm)
  rw [heq]
  exact hhol.continuousOn.comp_continuous hcoe fun t w ↦ (realLinCombAt I y hy t w).im_pos

theorem integrableOn_fourierIntegrandAt (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) (b : F) :
    IntegrableOn (fun t ↦ φ (realLinCombAt I y hy t) * (eF b (realLinCombAt I y hy t))⁻¹)
      (unitCube I) :=
  ((continuous_comp_realLinCombAt hhol y hy).mul <|
    Continuous.inv₀ (by simp_rw [realLinCombAt_coe]; fun_prop)
      (fun _ ↦ Complex.exp_ne_zero _)).continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem realLinCombAt_add_int (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w)
    (n : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℤ)
    (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) :
    realLinCombAt I y hy (t + fun j ↦ (n j : ℝ)) =
      addReal (∑ j, n j • basisOfFractionalIdeal F I j) (realLinCombAt I y hy t) := by
  ext w
  simp only [realLinCombAt_coe, addReal, UpperHalfPlane.coe_vadd, map_sum, zsmul_eq_mul, map_mul,
    map_intCast, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast, add_mul, Finset.sum_add_distrib]
  ring

/-! ### Cauchy vertical-shift invariance, positive scaling, and unit invariance -/

omit [NumberField.IsTotallyReal F] in
private theorem directional_fderiv_bound {α : Type*} {g : (InfinitePlace F → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (halfSpaceSet F)) {K : Set α} [TopologicalSpace α] (hK : IsCompact K)
    {H : α → InfinitePlace F → ℂ} (hH : ContinuousOn H K) (d : InfinitePlace F → ℂ) {m : ℝ} (hm : 0 < m)
    (him : ∀ a ∈ K, ∀ w, m ≤ (H a w).im) :
    ∃ r > 0, ∃ B ≥ 0, (∀ a ∈ K, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, H a + ζ • d ∈ halfSpaceSet F) ∧
      ∀ a ∈ K, ‖fderiv ℂ g (H a) d‖ ≤ B := by
  let R : ℝ := ∑ w : InfinitePlace F, ‖d w‖ + 1; have hR : 0 < R := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  let r : ℝ := m / (2 * R); have hr : 0 < r := div_pos hm (by positivity)
  have hmem : ∀ a ∈ K, ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, H a + ζ • d ∈ halfSpaceSet F := fun a ha ζ hζ w ↦ by
    have h2 : ‖ζ * d w‖ ≤ r * R := by rw [norm_mul]; exact mul_le_mul (mem_closedBall_zero_iff.mp hζ) ((Finset.single_le_sum (fun v _ ↦ norm_nonneg (d v)) (Finset.mem_univ w)).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hr.le
    have hm2 : r * R = m / 2 := by dsimp [r]; field_simp [hR.ne']
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im]; linarith [him a ha w, (abs_le.mp ((Complex.abs_im_le_norm _).trans h2)).1]
  obtain ⟨C₀, hC₀⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) r)).exists_bound_of_continuousOn <|
    hg.continuousOn.comp ((hH.comp continuousOn_fst fun p (hp : p ∈ K ×ˢ _) ↦ hp.1).add (continuousOn_snd.smul continuousOn_const)) fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
  refine ⟨r, hr, max C₀ 0 / r, div_nonneg (le_max_right _ _) hr.le, hmem, fun a ha ↦ ?_⟩
  let h : ℂ → ℂ := fun ζ ↦ g (H a + ζ • d); let C := max C₀ 0
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall 0 r) :=
    hg.comp (differentiable_const (H a) |>.add (differentiable_id.smul_const d)).differentiableOn (hmem a ha)
  have hz0 : H a ∈ halfSpaceSet F := by simpa using hmem a ha 0 (Metric.mem_closedBall_self hr.le)
  have hderiv : deriv h 0 = fderiv ℂ g (H a) d := ((by simpa using (hg.differentiableAt (isOpen_halfSpaceSet.mem_nhds hz0)).hasFDerivAt :
    HasFDerivAt g (fderiv ℂ g (H a)) (H a + (0 : ℂ) • d)).comp_hasDerivAt 0 (by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add (H a))).deriv
  have hmul : 2 * Real.pi * ‖deriv h 0‖ ≤ 2 * Real.pi * (C / r) := calc
    2 * Real.pi * ‖deriv h 0‖ = ‖(2 * (Real.pi : ℂ) * Complex.I) • deriv h 0‖ := by simp [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    _ = ‖∮ ζ in C(0, r), (1 / (ζ - 0) ^ 2) • h ζ‖ := by rw [hdiff.deriv_eq_smul_circleIntegral hr]
    _ ≤ 2 * Real.pi * r * (C / r ^ 2) := circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ζ hζ ↦ by
      rw [show ‖(1 / (ζ - 0) ^ 2) • h ζ‖ = ‖h ζ‖ / r ^ 2 by simp [norm_pow, mem_sphere_zero_iff_norm.mp hζ, div_eq_mul_inv, mul_comm]]
      exact div_le_div_of_nonneg_right ((hC₀ (a, ζ) ⟨ha, Metric.sphere_subset_closedBall hζ⟩).trans (le_max_left _ _)) (sq_nonneg r)
    _ = 2 * Real.pi * (C / r) := by field_simp [hr.ne']
  exact hderiv ▸ le_of_mul_le_mul_left hmul (by positivity : 0 < 2 * Real.pi)

omit [NumberField.IsTotallyReal F] in
private theorem directional_fderiv_integrableOn {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} {g : (InfinitePlace F → ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (halfSpaceSet F)) {K : Set α} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hKfin : μ K < ⊤) {H : α → InfinitePlace F → ℂ} (hH : ContinuousOn H K) (d : InfinitePlace F → ℂ)
    {m : ℝ} (hm : 0 < m) (him : ∀ a ∈ K, ∀ w, m ≤ (H a w).im) :
    Integrable (fun a ↦ fderiv ℂ g (H a) d) (μ.restrict K) := by
  obtain ⟨r, hr, B, _, hmem, hbound⟩ := directional_fderiv_bound hg hK hH d hm him
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr; let s : ℕ → ℝ := fun n ↦ 1 / ((n + N + 1 : ℕ) : ℝ)
  have hs_cb : ∀ n, ((s n : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) r := fun n ↦ by
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.le_add_left (N + 1) n :
      (N : ℝ) + 1 ≤ ((n + N + 1 : ℕ) : ℝ))).trans hN.le
  have hmeas_n : ∀ n, AEStronglyMeasurable
      (fun a ↦ ((s n : ℂ)⁻¹) * (g (H a + (s n : ℂ) • d) - g (H a))) (μ.restrict K) := fun n ↦
    (continuousOn_const.mul ((hg.continuousOn.comp (hH.add continuousOn_const) fun a ha ↦ hmem a ha _ (hs_cb n)).sub
      (hg.continuousOn.comp hH fun a ha ↦ by simpa using hmem a ha 0 (Metric.mem_closedBall_self hr.le)))).aestronglyMeasurable hKm
  have hmeas : AEStronglyMeasurable (fun a ↦ fderiv ℂ g (H a) d) (μ.restrict K) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hmeas_n ?_
    filter_upwards [ae_restrict_mem hKm] with a ha
    have hz0 : H a ∈ halfSpaceSet F := by simpa using hmem a ha 0 (Metric.mem_closedBall_self hr.le)
    have hfd : HasFDerivAt g (fderiv ℂ g (H a)) (H a + (0 : ℂ) • d) := by
      simpa using (hg.differentiableAt (isOpen_halfSpaceSet.mem_nhds hz0)).hasFDerivAt
    have hline : HasDerivAt (fun x : ℝ ↦ H a + (x : ℂ) • d) d (0 : ℝ) := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).smul_const d).const_add (H a)
    have hd := (hfd.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hline
    have ht0 : Tendsto s atTop (𝓝 0) := by
      convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat N) using 1; ext n; simp [s, Nat.cast_add, add_assoc]
    exact ((hasDerivAt_iff_tendsto_slope_zero.mp hd).comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall fun n ↦ (by positivity : 0 < s n).ne'⟩)).congr fun n ↦ by simp [Complex.real_smul]
  have : IsFiniteMeasure (μ.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKfin⟩
  exact Integrable.of_bound hmeas B ((ae_restrict_iff' hKm).mpr (ae_of_all _ hbound))

omit [NumberField.IsTotallyReal F] in
private theorem integral_unitCube_partial_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (InfinitePlace F → ℂ) → ℂ} (hg : DifferentiableOn ℂ g (halfSpaceSet F))
    {H : (ι → ℝ) → InfinitePlace F → ℂ} (hH : Continuous H) (eC : ι → InfinitePlace F → ℂ)
    (hH_upd : ∀ t j (s : ℝ), H (Function.update t j s) = H (Function.update t j 0) + (s : ℂ) • eC j)
    (hper_unit : ∀ t j, g (H (Function.update t j 1)) = g (H (Function.update t j 0)))
    {m : ℝ} (hm : 0 < m) (him : ∀ t w, m ≤ (H t w).im) (j : ι) :
    (∫ t in Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1, fderiv ℂ g (H t) (eC j)) = 0 := by
  let K : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1
  have hKvol : (volume : Measure (ι → ℝ)) K < ⊤ := by rw [show K = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 from rfl, volume_pi, Measure.pi_pi]; exact lt_of_le_of_lt (by simp [Real.volume_Icc]) ENNReal.one_lt_top
  let μ : ι → Measure ℝ := fun _ ↦ volume.restrict (Set.Icc (0 : ℝ) 1)
  have hμ_fin : ∀ i, IsFiniteMeasure (μ i) := fun _ ↦ ⟨by simp [μ, Real.volume_Icc]⟩
  have hvol : (volume : Measure (ι → ℝ)).restrict K = Measure.pi μ := by dsimp only [K]; rw [← Measure.restrict_pi_pi]; rfl
  have hint := directional_fderiv_integrableOn hg (isCompact_univ_pi fun _ ↦ isCompact_Icc) (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) hKvol hH.continuousOn (eC j) hm fun t _ w ↦ him t w
  rw [hvol] at hint; let p : ι → Prop := fun i ↦ i = j
  have hmp1 := (measurePreserving_piEquivPiSubtypeProd μ p).symm; have hmp2 := (measurePreserving_funUnique (volume.restrict (Set.Icc (0 : ℝ) 1)) {i // p i}).symm
  have hint' := (hmp1.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hint; dsimp only [Function.comp_def] at hint'
  rw [hvol, ← hmp1.integral_comp' (g := fun t ↦ fderiv ℂ g (H t) (eC j)), integral_prod_symm _ hint']
  refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_); dsimp only [Pi.zero_apply, μ]
  suffices h : ∫ s in Set.Icc (0 : ℝ) 1, fderiv ℂ g (H ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm ((MeasurableEquiv.funUnique {i // p i} ℝ).symm s, y))) (eC j) = 0 by
    convert (hmp2.integral_comp' (g := fun x ↦ fderiv ℂ g (H ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm (x, y))) (eC j))).symm.trans h
  let t₀ : ι → ℝ := fun i ↦ if h : i = j then 0 else y ⟨i, h⟩
  simp_rw [show ∀ s : ℝ, (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p).symm ((MeasurableEquiv.funUnique {i // p i} ℝ).symm s, y) = Function.update t₀ j s from fun s ↦ funext fun i ↦ by by_cases hi : i = j <;> simp [p, t₀, hi]]
  rw [show (∫ s in Set.Icc (0 : ℝ) 1, fderiv ℂ g (H (Function.update t₀ j s)) (eC j)) = ∫ s in (0 : ℝ)..1, fderiv ℂ g (H (Function.update t₀ j s)) (eC j) from by rw [intervalIntegral.integral_of_le zero_le_one]; exact setIntegral_congr_set Ioc_ae_eq_Icc.symm]
  let H₁ : ℝ → InfinitePlace F → ℂ := fun s ↦ H (Function.update t₀ j s)
  have hH₁ : Continuous H₁ := by rw [show H₁ = fun s : ℝ ↦ H (Function.update t₀ j 0) + (s : ℂ) • eC j from funext (hH_upd t₀ j)]; fun_prop
  have hderiv₁ : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s' ↦ g (H₁ s')) (fderiv ℂ g (H₁ s) (eC j)) s := fun s _ ↦ by
    have hg_at := hg.differentiableAt (isOpen_halfSpaceSet.mem_nhds (x := H₁ s) fun w ↦ lt_of_lt_of_le hm (him _ w))
    have hline : HasDerivAt H₁ (eC j) s := by rw [show H₁ = fun s' : ℝ ↦ H (Function.update t₀ j 0) + (s' : ℂ) • eC j from funext (hH_upd t₀ j)]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const (eC j)).const_add (H (Function.update t₀ j 0))
    exact (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s hline
  have hint₁ : IntervalIntegrable (fun s ↦ fderiv ℂ g (H₁ s) (eC j)) volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    ((directional_fderiv_integrableOn (μ := volume) hg isCompact_Icc measurableSet_Icc (by simp [Real.volume_Icc]) hH₁.continuousOn (eC j) hm fun s _ w ↦ him _ w).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv₁ hint₁).trans (sub_eq_zero.mpr (hper_unit t₀ j))

/-- Vertical-shift invariance (Cauchy's integral theorem on rectangles): for an `I`-periodic
holomorphic function `φ` and `b ∈ I^∨`, the Fourier integral over `[0, 1]^n` is independent of the
positive imaginary height `y : InfinitePlace F → ℝ`. -/
theorem fourierCoeff_eq_integral_shift {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {b : F} (hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F))
    (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    fourierCoeff I φ b =
      ∫ t in unitCube I, φ (realLinCombAt I y hy t) * (eF b (realLinCombAt I y hy t))⁻¹ := by
  classical
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    φ (fun w ↦ UpperHalfPlane.ofComplex (z w)) * (eF b (fun w ↦ UpperHalfPlane.ofComplex (z w)))⁻¹
  have hg : DifferentiableOn ℂ g (halfSpaceSet F) :=
    DifferentiableOn.mul hhol ((isHolomorphic_eF b).inv fun _ _ ↦ Complex.exp_ne_zero _)
  let v : InfinitePlace F → ℝ := fun w ↦ y w - 1; let c := (basisEmbRealEquiv I).symm v
  let eC : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → InfinitePlace F → ℂ := fun j w ↦ (realEmb w (basisOfFractionalIdeal F I j) : ℂ)
  let vC : InfinitePlace F → ℂ := fun w ↦ Complex.I * (v w : ℂ)
  have hvC : vC = Complex.I • ∑ j, (c j : ℂ) • eC j := by
    ext w; have hcw : ∑ j, c j * realEmb w (basisOfFractionalIdeal F I j) = v w := by simpa [basisEmbRealEquiv_apply] using congr_fun ((basisEmbRealEquiv I).apply_symm_apply v) w
    simp [vC, eC, ← hcw, Complex.ofReal_sum, Complex.ofReal_mul]
  let y_u : ℝ → InfinitePlace F → ℝ := fun u w ↦ (1 - u) + u * y w
  let H : ℝ → (Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) → InfinitePlace F → ℂ :=
    fun u t w ↦ (∑ j, t j * realEmb w (basisOfFractionalIdeal F I j) : ℝ) + (y_u u w : ℂ) * Complex.I
  have hH_im : ∀ u t w, (H u t w).im = y_u u w := fun u t w ↦ by simp [H, Complex.add_im, Complex.mul_im]
  obtain ⟨m₀, hm₀, hy_m₀⟩ : ∃ m₀ > 0, ∀ w, m₀ ≤ min 1 (y w) := by
    by_cases hne : Nonempty (InfinitePlace F)
    · exact ⟨_, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ lt_min zero_lt_one (hy w), fun w ↦ Finset.inf'_le _ (Finset.mem_univ w)⟩
    · exact ⟨1, zero_lt_one, fun w ↦ (hne ⟨w⟩).elim⟩
  let M₀ : ℝ := ∑ w : InfinitePlace F, |v w| + 1; have hM₀ : 0 < M₀ := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_lt_one
  let δ : ℝ := m₀ / (2 * M₀); have hδ : 0 < δ := div_pos hm₀ (by positivity); let S : Set ℝ := Set.Icc (-δ) (1 + δ)
  have hym : ∀ u ∈ S, ∀ w, m₀ / 2 ≤ y_u u w := fun u hu w ↦ by
    have hm2 : δ * M₀ = m₀ / 2 := by dsimp [δ]; field_simp [hM₀.ne']
    let u₀ := max 0 (min 1 u)
    have hdiff : |u - u₀| ≤ δ := abs_le.mpr ⟨by simp only [u₀, max_def, min_def]; split_ifs <;> linarith [hu.1, hu.2], by simp only [u₀, max_def, min_def]; split_ifs <;> linarith [hu.1, hu.2]⟩
    have hy0 : m₀ ≤ y_u u₀ w := by rw [show y_u u₀ w = (1 - u₀) * 1 + u₀ * y w from by dsimp [y_u]; ring]; nlinarith [le_max_left 0 (min 1 u), max_le zero_le_one (min_le_left 1 u), (hy_m₀ w).trans (min_le_left _ _), (hy_m₀ w).trans (min_le_right _ _)]
    have hgap : |y_u u w - y_u u₀ w| ≤ δ * M₀ := by rw [show y_u u w - y_u u₀ w = (u - u₀) * v w from by dsimp [y_u, v]; ring, abs_mul]; exact mul_le_mul hdiff ((Finset.single_le_sum (fun v' _ ↦ abs_nonneg (v v')) (Finset.mem_univ w)).trans (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _) hδ.le
    linarith [(abs_le.mp hgap).1]
  let K := unitCube I; have hKc : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc; have hKm : MeasurableSet K := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hKvol : (volume : Measure _) K < ⊤ := by rw [show K = Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 from rfl, volume_pi, Measure.pi_pi]; exact lt_of_le_of_lt (by simp [Real.volume_Icc]) ENNReal.one_lt_top
  obtain ⟨_, _, B, _, _, hbound⟩ := directional_fderiv_bound hg (hKc.prod isCompact_Icc)
    (H := fun p : (_ → ℝ) × ℝ ↦ H p.2 p.1) (continuous_pi fun w ↦ by dsimp [H]; fun_prop).continuousOn vC (half_pos hm₀) fun p hp w ↦ by simpa [hH_im] using hym p.2 hp.2 w
  have hHu_cont : ∀ u, Continuous (fun t ↦ H u t) := fun u ↦ continuous_pi fun w ↦ by dsimp [H]; fun_prop
  let Ffun : ℝ → ℂ := fun u ↦ ∫ t in unitCube I, g (H u t)
  have hF_deriv : ∀ u ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Ffun 0 u := fun u hu ↦ by
    have hS_nhds : S ∈ 𝓝 u := Icc_mem_nhds (by linarith [hu.1, hδ]) (by linarith [hu.2, hδ])
    have huS : u ∈ S := ⟨by linarith [hu.1, hδ], by linarith [hu.2, hδ]⟩
    have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hKvol⟩
    have hF_meas : ∀ᶠ u' in 𝓝 u, AEStronglyMeasurable (fun t ↦ g (H u' t)) (volume.restrict K) := by
      filter_upwards [hS_nhds] with u' hu'
      exact (hg.continuousOn.comp_continuous (hHu_cont u') fun t w ↦ by simpa [hH_im] using lt_of_lt_of_le (half_pos hm₀) (hym u' hu' w)).aestronglyMeasurable
    have hdiff' : ∀ᵐ t ∂(volume.restrict K), ∀ u' ∈ S, HasDerivAt (fun u'' ↦ g (H u'' t)) (fderiv ℂ g (H u' t) vC) u' := ae_of_all _ fun t u' hu' ↦ by
      have hz_mem : H u' t ∈ halfSpaceSet F := fun w ↦ by simpa [hH_im] using lt_of_lt_of_le (half_pos hm₀) (hym u' hu' w)
      have hline : HasDerivAt (fun u'' : ℝ ↦ H u'' t) vC u' := by
        rw [show (fun u'' : ℝ ↦ H u'' t) = fun u'' : ℝ ↦ H 0 t + (u'' : ℂ) • vC from funext fun u'' ↦ by ext w; simp [H, y_u, vC, v]; ring]
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := u')).smul_const vC).const_add (H 0 t)
      exact ((hg.differentiableAt (isOpen_halfSpaceSet.mem_nhds hz_mem)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt u' hline
    have hpara := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun u' t ↦ fderiv ℂ g (H u' t) vC) hS_nhds hF_meas
      ((hg.continuousOn.comp_continuous (hHu_cont u) fun t w ↦ by simpa [hH_im] using lt_of_lt_of_le (half_pos hm₀) (hym u huS w)).continuousOn.integrableOn_compact hKc)
      (directional_fderiv_integrableOn hg hKc hKm hKvol (hHu_cont u).continuousOn vC (half_pos hm₀) fun t _ w ↦ by simpa [hH_im] using hym u huS w).aestronglyMeasurable
      ((ae_restrict_iff' hKm).mpr (ae_of_all _ fun t ht u' hu' ↦ hbound (t, u') ⟨ht, hu'⟩)) (integrable_const B) hdiff').2
    have hcr : ∀ t, fderiv ℂ g (H u t) vC = Complex.I * ∑ j, (c j : ℂ) * fderiv ℂ g (H u t) (eC j) := fun t ↦ by
      rw [hvC, map_smul, map_sum, smul_eq_mul]; exact congrArg (Complex.I * ·) (Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul])
    have hlin_int : ∀ j, Integrable (fun t ↦ (c j : ℂ) * fderiv ℂ g (H u t) (eC j)) (volume.restrict K) :=
      fun j ↦ (directional_fderiv_integrableOn hg hKc hKm hKvol (hHu_cont u).continuousOn (eC j) (half_pos hm₀) fun t _ w ↦ by simpa [hH_im] using hym u huS w).const_mul _
    have hpart : ∀ j, (∫ t in K, fderiv ℂ g (H u t) (eC j)) = 0 := fun j ↦ by
      refine integral_unitCube_partial_eq_zero hg (hHu_cont u) eC (fun t j' s ↦ by
        ext w; simp only [H, eC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]
        rw [add_right_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ j'), ← Finset.add_sum_erase _ _ (Finset.mem_univ j')]
        simp only [Function.update_self, Complex.ofReal_zero, zero_mul, zero_add]; rw [add_comm ((s : ℂ) * _)]; congr 2
        exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1])
        (fun t j' ↦ ?_) (half_pos hm₀) (fun t w ↦ by simpa [hH_im] using hym u huS w) j
      have hyu : ∀ w, 0 < y_u u w := fun w ↦ lt_of_lt_of_le (half_pos hm₀) (hym u huS w)
      have hupd : Function.update t j' (1 : ℝ) = Function.update t j' 0 + fun i ↦ ((Pi.single (M := fun _ ↦ ℤ) j' 1 i : ℤ) : ℝ) := by ext i; by_cases hi : i = j' <;> simp [hi]
      have hper_t : H u (Function.update t j' 1) = fun w ↦ (addReal (basisOfFractionalIdeal F I j') (realLinCombAt I (y_u u) hyu (Function.update t j' 0)) w : ℂ) := by
        rw [hupd]; have hsum_single : ∑ i, Pi.single (M := fun _ ↦ ℤ) j' 1 i • basisOfFractionalIdeal F I i = basisOfFractionalIdeal F I j' := by rw [Finset.sum_eq_single j' (fun i _ hi ↦ by simp [hi]) (by simp)]; simp
        have h1 := congrArg (fun z : HilbertHalfSpace F ↦ fun w ↦ (z w : ℂ)) (realLinCombAt_add_int I (y_u u) hyu (Pi.single (M := fun _ ↦ ℤ) j' 1) (Function.update t j' 0))
        rw [hsum_single] at h1; simpa [H, realLinCombAt_coe] using h1
      have hbI := (mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j', rfl⟩)
      simp only [g, hper_t, show H u (Function.update t j' 0) = fun w ↦ (realLinCombAt I (y_u u) hyu (Function.update t j' 0) w : ℂ) from rfl, UpperHalfPlane.ofComplex_apply, hper _ hbI, eF_addReal_eq hb hbI]
    rwa [show (∫ t in K, fderiv ℂ g (H u t) vC) = 0 from by
      simp_rw [hcr, integral_const_mul, MeasureTheory.integral_finsetSum _ fun j _ ↦ hlin_int j, integral_const_mul, hpart, mul_zero, Finset.sum_const_zero, mul_zero]] at hpara
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hconst : Ffun 1 = Ffun 0 := sub_eq_zero.mp <| (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ hF_deriv u (huIcc ▸ hu))
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ (0 : ℂ)) volume 0 1)).symm.trans intervalIntegral.integral_zero
  have h0_eq : ∀ t, H 0 t = fun w ↦ (realLinComb I t w : ℂ) := fun t ↦ by ext w; simp [H, y_u, ← realLinCombAt_one, realLinCombAt_coe]
  have h1_eq : ∀ t, H 1 t = fun w ↦ (realLinCombAt I y hy t w : ℂ) := fun t ↦ by ext w; simp [H, y_u, realLinCombAt_coe]
  have hF0 : Ffun 0 = fourierCoeff I φ b := by rw [fourierCoeff_of_mem_dual _ hb]; exact setIntegral_congr_fun hKm fun t _ ↦ by dsimp only [g]; simp_rw [h0_eq t, UpperHalfPlane.ofComplex_apply]
  have hF1 : Ffun 1 = ∫ t in unitCube I, φ (realLinCombAt I y hy t) * (eF b (realLinCombAt I y hy t))⁻¹ :=
    setIntegral_congr_fun hKm fun t _ ↦ by dsimp only [g]; simp_rw [h1_eq t, UpperHalfPlane.ofComplex_apply]
  rw [← hF0, ← hF1, hconst]

theorem fourierCoeff_scale_pos {I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {α : Fˣ} (hα : NumberField.IsTotallyPositive (α : F))
    (hIJ : (J : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) * (I : FractionalIdeal (𝓞 F)⁰ F))
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic J φ) (b : F) :
    fourierCoeff I (fun z ↦ φ (diagGLF α 1 • z)) b = fourierCoeff J φ ((α : F)⁻¹ * b) := by
  have hmul_mem : ∀ β ∈ (I : FractionalIdeal (𝓞 F)⁰ F), (α : F) * β ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := fun β hβ ↦ by rw [hIJ]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hβ
  have hinv_mem : ∀ γ ∈ (J : FractionalIdeal (𝓞 F)⁰ F), (α : F)⁻¹ * γ ∈ (I : FractionalIdeal (𝓞 F)⁰ F) := fun γ hγ ↦ by
    rw [show (I : FractionalIdeal (𝓞 F)⁰ F) = FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F)⁻¹ * (J : _) from by rw [hIJ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ α.ne_zero, map_one, one_mul]]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hγ
  have hdual_iff : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F) ↔ (α : F)⁻¹ * b ∈ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.mem_dual (Units.ne_zero I), FractionalIdeal.mem_dual (Units.ne_zero J)]
    exact ⟨fun h γ hγ ↦ by simpa [mul_assoc, mul_left_comm] using h _ (hinv_mem γ hγ), fun h β hβ ↦ by simpa [mul_assoc, mul_left_comm, mul_inv_cancel₀ α.ne_zero] using h _ (hmul_mem β hβ)⟩
  by_cases hb : b ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)
  · have hb' := hdual_iff.mp hb; rw [fourierCoeff_of_mem_dual _ hb]
    let y : InfinitePlace F → ℝ := fun w ↦ realEmb w (α : F); have hy : ∀ w, 0 < y w := fun w ↦ NumberField.isTotallyPositive_iff.mp hα w (NumberField.IsTotallyReal.isReal w)
    rw [fourierCoeff_eq_integral_shift hhol hper hb' y hy]
    have hsmul : ∀ (z : HilbertHalfSpace F) (w : InfinitePlace F), ((diagGLF α 1 • z) w : ℂ) = (realEmb w (α : F) : ℂ) * (z w : ℂ) := fun z w ↦ by
      have hdiag : toGLReal w (diagGLF α 1) = TauCeti.diagGL ![Units.map (realEmb w).toMonoidHom α, 1] := by ext i j; fin_cases i <;> fin_cases j <;> simp [toGLReal, diagGLF]
      have hdet : 0 < ((toGLReal w (diagGLF α 1)).det : ℝ) := by rw [hdiag]; simp; exact hy w
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet, hdiag]; simp [UpperHalfPlane.num, UpperHalfPlane.denom]
    have heF_eq : ∀ z : HilbertHalfSpace F, eF ((α : F)⁻¹ * b) (diagGLF α 1 • z) = eF b z := fun z ↦ by
      simp only [eF, hsmul]; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hne : (realEmb w (α : F) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hy w).ne'; simp only [map_mul, map_inv₀, Complex.ofReal_mul, Complex.ofReal_inv]; field_simp [hne]
    let bI := basisOfFractionalIdeal F I; let bJ := basisOfFractionalIdeal F J
    have hA_int : ∀ j i, ∃ z : ℤ, bJ.repr ((α : F) * bI j) i = (z : ℚ) := fun j i ↦ by
      have hj : (α : F) * bI j ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := hmul_mem _ ((mem_span_basisOfFractionalIdeal (K := F) (I := I)).mp (Submodule.subset_span ⟨j, rfl⟩))
      change (α : F) * bI j ∈ (J : Set F) at hj; rw [← mem_span_basisOfFractionalIdeal (K := F) (I := J)] at hj
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hj
      exact ⟨c i, by rw [← hc, Finsupp.sum, map_sum]; simp [← Int.cast_smul_eq_zsmul ℚ, map_smul, show basisOfFractionalIdeal F J = bJ from rfl, bJ.repr_self, Finsupp.single_apply]; intro h; simp [h]⟩
    choose A hA using hA_int
    have hsurj : Function.Surjective (fun (t : Free.ChooseBasisIndex ℤ (I : FractionalIdeal (𝓞 F)⁰ F) → ℝ) i ↦ ∑ j, (A j i : ℝ) * t j) := fun s ↦
      ⟨fun j ↦ ∑ i, (bI.repr ((α : F)⁻¹ * bJ i) j : ℝ) * s i, funext fun i ↦ by
        simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        have hcoord : ∀ i', ∑ j, (A j i : ℝ) * (bI.repr ((α : F)⁻¹ * bJ i') j : ℝ) = if i' = i then 1 else 0 := fun i' ↦ by
          have h := congrArg (fun x : F ↦ (↑(Finsupp.lapply (R := ℚ) i (bJ.repr ((α : F) * x))) : ℝ)) (bI.sum_repr ((α : F)⁻¹ * bJ i'))
          rw [Finset.mul_sum] at h; simp_rw [mul_smul_comm] at h
          simp only [map_sum, map_smul, Finsupp.lapply_apply, smul_eq_mul, mul_inv_cancel_left₀ α.ne_zero, bJ.repr_self, Finsupp.single_apply, Rat.cast_sum, Rat.cast_mul] at h
          simp_rw [hA, Rat.cast_intCast, mul_comm] at h; rw [h]; split_ifs <;> simp
        simp_rw [← mul_assoc, ← Finset.sum_mul, hcoord]; simp⟩
    have hrl_eq : ∀ t, diagGLF α 1 • realLinComb I t = realLinCombAt J y hy (fun i ↦ ∑ j, (A j i : ℝ) * t j) := fun t ↦ by
      ext w; rw [hsmul]; simp only [realLinComb, realLinCombAt_coe, UpperHalfPlane.coe_vadd, UpperHalfPlane.coe_I, Complex.ofReal_sum, Complex.ofReal_mul, mul_add, Finset.mul_sum, y]; congr 1
      simp_rw [Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; simp_rw [mul_left_comm _ ((t j : ℝ) : ℂ), ← Finset.mul_sum]; congr 1
      have hrep : (α : F) * bI j = ∑ i, (A j i : ℤ) • bJ i := calc
        (α : F) * bI j = ∑ i, bJ.repr ((α : F) * bI j) i • bJ i := (bJ.sum_repr ((α : F) * bI j)).symm
        _ = ∑ i, (A j i : ℤ) • bJ i := Finset.sum_congr rfl fun i _ ↦ by rw [hA j i, ← Int.cast_smul_eq_zsmul ℚ]
      simpa [map_mul, map_sum, map_zsmul, zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast] using congrArg (fun x : F ↦ (realEmb w x : ℂ)) hrep
    let f := fun s ↦ φ (realLinCombAt J y hy s) * (eF ((α : F)⁻¹ * b) (realLinCombAt J y hy s))⁻¹
    rw [show (fun t ↦ φ (diagGLF α 1 • realLinComb I t) * (eF b (realLinComb I t))⁻¹) = fun t ↦ f (fun i ↦ ∑ j, (A j i : ℝ) * t j) from funext fun t ↦ by dsimp [f]; rw [← hrl_eq t, heF_eq]]
    exact integral_piIcc_linearEquiv_int (fun i j ↦ A j i) hsurj ((continuous_comp_realLinCombAt hhol y hy).mul
      (Continuous.inv₀ (by simp_rw [eF, realLinCombAt_coe]; fun_prop) fun _ ↦ Complex.exp_ne_zero _)) fun n s ↦ by
        let β : F := ∑ i, n i • bJ i
        have hβJ : β ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by change β ∈ (J : Set F); rw [← mem_span_basisOfFractionalIdeal (K := F) (I := J)]; exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (n i) (Submodule.subset_span ⟨i, rfl⟩)
        dsimp only [f]; rw [realLinCombAt_add_int J y hy n s, hper β hβJ, eF_addReal_eq hb' hβJ]
  · have hb' : (α : F)⁻¹ * b ∉ FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F) := fun h ↦ hb (hdual_iff.mpr h)
    simp [fourierCoeff, hb, hb']

theorem fourierCoeff_unit_mul {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {φ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic φ) (hper : IsPeriodic I φ)
    {ε : (𝓞 F)ˣ} (hε : ε ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (hinv : ∀ z, φ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom ε) 1 • z) = φ z)
    (b : F) :
    fourierCoeff I φ (((ε : 𝓞 F) : F) * b) = fourierCoeff I φ b := by
  let α : Fˣ := Units.map (algebraMap (𝓞 F) F).toMonoidHom ε
  have hspan : FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F) = 1 := le_antisymm
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr <| (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨ε, rfl⟩)
    (by
      have hmem_inv : (α : F)⁻¹ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F), by simp [α]⟩
      have h1 := mul_le_mul_left (FractionalIdeal.spanSingleton_le_iff_mem.mpr hmem_inv)
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (α : F))
      simpa [← map_mul, mul_inv_cancel₀ α.ne_zero] using h1)
  have h := fourierCoeff_scale_pos (NumberField.mem_totallyPositiveIntegerUnits.mp hε)
    (by rw [hspan, one_mul]) hhol hper ((α : F) * b)
  rwa [show (fun z ↦ φ (diagGLF α 1 • z)) = φ from funext hinv,
    inv_mul_cancel_left₀ α.ne_zero] at h

end Lib.HilbertModularForms
