module

public import Lib.AlgebraicGeometry.Degeneration.SubmersiveHenselLift
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
import Lib.AlgebraicGeometry.Degeneration.SubmersiveHensel
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Units

/-!
# Polydisc Rescaling and Localization-to-Polydisc Bridge for Smooth Group Charts

* `isRestricted_of_le`, `norm_rescaled_le_of_constantCoeff_zero`: rescaling restricted power series
  and linear Gauss-norm contraction for series with zero constant term.
* `exists_polydiscMul_of_localizationAway`: restricts an algebraic group multiplication
  `S →ₐ[K] Localization.Away h` near `(e, e)` to a polydisc algebra homomorphism `μ_poly`.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration

open MvPowerSeries TauCeti.MvPowerSeries

section Rescale

theorem isRestricted_of_le {σ K : Type*} [NormedCommRing K] {r r₀ : ℝ}
    (hr : 0 ≤ r) (hrr₀ : r ≤ r₀) {f : MvPowerSeries σ K}
    (hf : IsRestricted (fun _ : σ ↦ r₀) f) : IsRestricted (fun _ : σ ↦ r) f := by
  refine squeeze_zero_norm (fun t ↦ ?_) hf
  dsimp only [Finsupp.prod]
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr _))]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg hr _)
    fun i _ ↦ pow_le_pow_left₀ hr hrr₀ _) (norm_nonneg _)

theorem norm_rescaled_le_of_constantCoeff_zero {σ K : Type*} [Fintype σ] [NormedCommRing K]
    [IsUltrametricDist K] {r r₀ : ℝ} [Fact (0 < r)] [Fact (0 < r₀)] (hrr₀ : r ≤ r₀)
    (f : IsRestricted.subring (R := K) (fun _ : σ ↦ r₀))
    (hcc : constantCoeff (f : MvPowerSeries σ K) = 0) :
    let hf_r : IsRestricted (fun _ : σ ↦ r) (f : MvPowerSeries σ K) :=
      isRestricted_of_le (Fact.out : (0 : ℝ) < r).le hrr₀ f.property
    ‖(⟨(f : MvPowerSeries σ K), hf_r⟩ : IsRestricted.subring (R := K) (fun _ : σ ↦ r))‖ ≤
      (r / r₀) * ‖f‖ := by
  intro hf_r
  have hr_pos : (0 : ℝ) < r := Fact.out
  have hr₀_pos : (0 : ℝ) < r₀ := Fact.out
  refine norm_le_iff.mpr fun t ↦ ?_
  rcases eq_or_ne t 0 with rfl | ht
  · rw [coeff_zero_eq_constantCoeff_apply, hcc, norm_zero, zero_mul]
    exact mul_nonneg (div_nonneg hr_pos.le hr₀_pos.le) (norm_nonneg f)
  · obtain ⟨i₀, hi₀⟩ := Finsupp.ne_iff.mp ht
    let d : ℕ := ∑ i : σ, t i
    have hd : 1 ≤ d := (Nat.pos_of_ne_zero hi₀).trans_le
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
    have hprod_r : t.prod (fun _ n ↦ r ^ n) = r ^ d := by
      rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      exact Finset.prod_pow_eq_pow_sum Finset.univ t r
    have hprod_r₀ : t.prod (fun _ n ↦ r₀ ^ n) = r₀ ^ d := by
      rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
      exact Finset.prod_pow_eq_pow_sum Finset.univ t r₀
    have hdiv : (r / r₀) ^ d ≤ r / r₀ := by
      have hle1 : r / r₀ ≤ 1 := (div_le_one hr₀_pos).mpr hrr₀
      calc (r / r₀) ^ d = (r / r₀) * (r / r₀) ^ (d - 1) := by
            rw [← pow_succ']; congr 1; omega
        _ ≤ (r / r₀) * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) hle1) (by positivity)
        _ = r / r₀ := mul_one _
    have hpow : t.prod (fun _ n ↦ r ^ n) ≤ (r / r₀) * t.prod (fun _ n ↦ r₀ ^ n) := by
      rw [hprod_r, hprod_r₀]
      calc r ^ d = (r / r₀) ^ d * r₀ ^ d := by rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero d hr₀_pos.ne')]
        _ ≤ (r / r₀) * r₀ ^ d := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hr₀_pos.le _)
    calc ‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n ↦ r ^ n)
        ≤ ‖coeff t (f : MvPowerSeries σ K)‖ * ((r / r₀) * t.prod (fun _ n ↦ r₀ ^ n)) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (r / r₀) * (‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (fun _ n ↦ r₀ ^ n)) := by ring
      _ ≤ (r / r₀) * ‖f‖ := mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_le f t) (by positivity)

end Rescale

section LocalizationBridge

/-- Restrict an algebraic group multiplication `μ : S →ₐ[K] Localization.Away h` (with `h`
nonvanishing at `(e, e)`) to a polydisc algebra homomorphism `μ_poly` over `Fin (g + g)`. -/
theorem exists_polydiscMul_of_localizationAway
    {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {S : Type*} [CommRing S] [Algebra K S] {g m : ℕ} (C : StandardSmoothChart K S g m)
    (e : S →ₐ[K] K) (h : TensorProduct K S S)
    (he_h : (Algebra.TensorProduct.lift e e (fun _ _ ↦ Commute.all _ _)) h ≠ 0)
    (μ : S →ₐ[K] Localization.Away h) :
    ∃ (r₁ : ℝ) (_ : 0 < r₁) (_ : ∀ [Fact (0 < r₁)],
      ∃ μ_poly : S →ₐ[K] IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁),
        (∀ s : S, ∃ s_num : TensorProduct K S S, ∃ n : ℕ,
          μ s * algebraMap (TensorProduct K S S) (Localization.Away h) (h ^ n) = algebraMap _ _ s_num ∧
            constantCoeff ((μ_poly s : MvPowerSeries (Fin (g + g)) K)) *
              (Algebra.TensorProduct.lift e e (fun _ _ ↦ Commute.all _ _)) (h ^ n) =
              (Algebra.TensorProduct.lift e e (fun _ _ ↦ Commute.all _ _)) s_num)), True := by
  obtain ⟨r₀, δ_rad, hr₀, hδ_rad, Z, _, hParam⟩ := exists_polydisc_param C e
  have hr₀_fact : Fact (0 < r₀) := ⟨hr₀⟩
  let B₀ := IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₀)
  let tL : Fin g → B₀ := fun j ↦ ⟨X (Fin.castAdd g j), isRestricted_monomial _ (Finsupp.single _ 1) 1⟩
  let tR : Fin g → B₀ := fun j ↦ ⟨X (Fin.natAdd g j), isRestricted_monomial _ (Finsupp.single _ 1) 1⟩
  have htL : ∀ j, ‖tL j‖ ≤ r₀ := fun j ↦ by dsimp only [tL, B₀]; rw [MvPowerSeries.norm_X]
  have htR : ∀ j, ‖tR j‖ ≤ r₀ := fun j ↦ by dsimp only [tR, B₀]; rw [MvPowerSeries.norm_X]
  obtain ⟨ΦL, hΦLx, -, hΦLrad, -⟩ := hParam tL htL
  obtain ⟨ΦR, hΦRx, -, hΦRrad, -⟩ := hParam tR htR
  let ΦLR : TensorProduct K S S →ₐ[K] B₀ := Algebra.TensorProduct.lift ΦL ΦR (fun _ _ ↦ Commute.all _ _)
  let e_pair : TensorProduct K S S →ₐ[K] K := Algebra.TensorProduct.lift e e (fun _ _ ↦ Commute.all _ _)
  let a₀ : K := e_pair h
  have ha₀ : a₀ ≠ 0 := he_h
  have hcc_eq : ∀ u : TensorProduct K S S, constantCoeff (ΦLR u : MvPowerSeries (Fin (g + g)) K) = e_pair u := by
    have h0_le : ∀ _ : Fin (g + g), ‖(0 : K)‖ ≤ r₀ := fun _ ↦ by simpa using hr₀.le
    let eval_0 : B₀ →+* K := restrictedEval₂ (RingHom.id K) (0 : Fin (g + g) → K) (fun _ ↦ le_rfl) h0_le
    let φL0 : S →ₐ[K] K :=
      { eval_0.comp ΦL.toRingHom with
        commutes' := fun a ↦ by
          change eval_0 (ΦL (algebraMap K S a)) = a
          rw [ΦL.commutes]; dsimp only [eval_0, B₀]; simp }
    let φR0 : S →ₐ[K] K :=
      { eval_0.comp ΦR.toRingHom with
        commutes' := fun a ↦ by
          change eval_0 (ΦR (algebraMap K S a)) = a
          rw [ΦR.commutes]; dsimp only [eval_0, B₀]; simp }
    have h0g : ∀ _ : Fin g, ‖(0 : K)‖ ≤ r₀ := fun _ ↦ by simpa using hr₀.le
    obtain ⟨φ0, -, -, -, hφ0uniq⟩ := hParam (0 : Fin g → K) h0g
    have hφL0 : φL0 = φ0 := hφ0uniq φL0
      (fun j ↦ by
        change eval_0 (ΦL (C.evalHom (.X (.inl j)))) = e (C.evalHom (.X (.inl j))) + 0
        rw [hΦLx j, map_add]; dsimp only [eval_0, tL, B₀]; simp)
      (fun i ↦ by
        have h1 : φL0 (C.evalHom (.X (.inr i))) - algebraMap K K (e (C.evalHom (.X (.inr i)))) =
            eval_0 (ΦL (C.evalHom (.X (.inr i))) - algebraMap K B₀ (e (C.evalHom (.X (.inr i))))) := by
          change eval_0 (ΦL (C.evalHom (.X (.inr i)))) - e (C.evalHom (.X (.inr i))) = _
          rw [map_sub]; dsimp only [eval_0, B₀]; simp
        rw [h1]; exact (norm_restrictedEval₂_le _ _ _ _ _).trans (hΦLrad i))
    have hφR0 : φR0 = φ0 := hφ0uniq φR0
      (fun j ↦ by
        change eval_0 (ΦR (C.evalHom (.X (.inl j)))) = e (C.evalHom (.X (.inl j))) + 0
        rw [hΦRx j, map_add]; dsimp only [eval_0, tR, B₀]; simp)
      (fun i ↦ by
        have h1 : φR0 (C.evalHom (.X (.inr i))) - algebraMap K K (e (C.evalHom (.X (.inr i)))) =
            eval_0 (ΦR (C.evalHom (.X (.inr i))) - algebraMap K B₀ (e (C.evalHom (.X (.inr i))))) := by
          change eval_0 (ΦR (C.evalHom (.X (.inr i)))) - e (C.evalHom (.X (.inr i))) = _
          rw [map_sub]; dsimp only [eval_0, B₀]; simp
        rw [h1]; exact (norm_restrictedEval₂_le _ _ _ _ _).trans (hΦRrad i))
    have he0 : e = φ0 := hφ0uniq e (fun j ↦ by simp) (fun i ↦ by simp; exact hδ_rad.le)
    have hcc0 (f : B₀) : eval_0 f = constantCoeff (f : MvPowerSeries (Fin (g + g)) K) := by
      have hsum := hasSum_restrictedEval₂ (RingHom.id K) (0 : Fin (g + g) → K) (fun _ ↦ le_rfl) h0_le f
      have h0 : ∀ t : Fin (g + g) →₀ ℕ, t ≠ 0 →
          TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin (g + g) → K) f t = 0 := by
        intro t ht; obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp ht
        rw [TauCeti.Huber.weightedEvalTerm_def, Finset.prod_eq_zero (Finset.mem_univ j) (by simp [zero_pow hj]), mul_zero]
      have heq : TauCeti.Huber.weightedEvalTerm (RingHom.id K) (0 : Fin (g + g) → K) f 0 =
          constantCoeff (f : MvPowerSeries (Fin (g + g)) K) := by
        rw [TauCeti.Huber.weightedEvalTerm_def]; simp [coeff_zero_eq_constantCoeff_apply]
      exact hsum.unique (heq ▸ hasSum_single 0 fun t ht ↦ h0 t ht)
    have hcompLR : ({ eval_0.comp ΦLR.toRingHom with
        commutes' := fun a ↦ by
          change eval_0 (ΦLR (algebraMap K _ a)) = a
          rw [ΦLR.commutes]; dsimp only [eval_0, B₀]; simp } :
        TensorProduct K S S →ₐ[K] K) = e_pair := by
      apply Algebra.TensorProduct.ext'
      · intro s₁ s₂; simp only [AlgHom.coe_mk, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, Algebra.TensorProduct.lift_tmul, ΦLR, e_pair]
        change eval_0 (ΦL s₁) * eval_0 (ΦR s₂) = e s₁ * e s₂
        have h1 : eval_0 (ΦL s₁) = φL0 s₁ := rfl
        have h2 : eval_0 (ΦR s₂) = φR0 s₂ := rfl
        rw [h1, h2, hφL0, hφR0, he0]
    intro u; rw [← hcc0 (ΦLR u)]; exact congrArg (fun f : TensorProduct K S S →ₐ[K] K ↦ f u) hcompLR
  let diff₀ : B₀ := ΦLR h - algebraMap K B₀ a₀
  have hdiff_cc : constantCoeff (diff₀ : MvPowerSeries (Fin (g + g)) K) = 0 := by
    dsimp only [diff₀, B₀]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring, map_sub, hcc_eq h, constantCoeff_C, sub_self]
  let r₁ : ℝ := min r₀ (r₀ * (‖a₀‖ / 2) / (‖diff₀‖ + 1))
  have ha₀_pos : 0 < ‖a₀‖ := norm_pos_iff.mpr ha₀
  have hr₁ : 0 < r₁ := by positivity
  have hr₁_le : r₁ ≤ r₀ := min_le_left _ _
  refine ⟨r₁, hr₁, fun {hr₁_fact} ↦ ?_, trivial⟩
  let B₁ := IsRestricted.subring (R := K) (fun _ : Fin (g + g) ↦ r₁)
  let res : B₀ →ₐ[K] B₁ :=
    { toFun := fun f ↦ ⟨(f : MvPowerSeries (Fin (g + g)) K), isRestricted_of_le hr₁.le hr₁_le f.property⟩
      map_one' := Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      commutes' := fun _ ↦ Subtype.ext rfl }
  let ΦLR₁ : TensorProduct K S S →ₐ[K] B₁ := res.comp ΦLR
  have hdiff_lt : ‖ΦLR₁ h - ⟨MvPowerSeries.C a₀, isRestricted_C _ a₀⟩‖ < ‖a₀‖ := by
    have hsub : ΦLR₁ h - ⟨MvPowerSeries.C a₀, isRestricted_C _ a₀⟩ = res diff₀ :=
      Subtype.ext (by
        change (ΦLR h : MvPowerSeries (Fin (g + g)) K) - MvPowerSeries.C a₀ = (diff₀ : MvPowerSeries (Fin (g + g)) K)
        dsimp only [diff₀, B₀]; rw [AddSubgroupClass.coe_sub, coe_algebraMap_isRestrictedSubring])
    rw [hsub]
    have hbd := norm_rescaled_le_of_constantCoeff_zero hr₁_le diff₀ hdiff_cc
    have h1 : r₁ / r₀ * ‖diff₀‖ ≤ (‖a₀‖ / 2) * (‖diff₀‖ / (‖diff₀‖ + 1)) := by
      have hr₁_div : r₁ ≤ r₀ * (‖a₀‖ / 2) / (‖diff₀‖ + 1) := min_le_right _ _
      calc r₁ / r₀ * ‖diff₀‖ ≤ ((r₀ * (‖a₀‖ / 2) / (‖diff₀‖ + 1)) / r₀) * ‖diff₀‖ := by gcongr
        _ = (‖a₀‖ / 2) * (‖diff₀‖ / (‖diff₀‖ + 1)) := by field_simp [hr₀.ne']
    have h2 : ‖diff₀‖ / (‖diff₀‖ + 1) ≤ 1 := (div_le_one (by linarith [norm_nonneg diff₀])).mpr (by linarith)
    calc ‖res diff₀‖ ≤ r₁ / r₀ * ‖diff₀‖ := hbd
      _ ≤ (‖a₀‖ / 2) * 1 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      _ = ‖a₀‖ / 2 := mul_one _
      _ < ‖a₀‖ := half_lt_self ha₀_pos
  have hu : IsUnit (ΦLR₁ h) := isUnit_of_norm_sub_C_lt hdiff_lt
  let Φ_loc_ring : Localization.Away h →+* B₁ := IsLocalization.Away.lift h hu
  let Φ_loc : Localization.Away h →ₐ[K] B₁ :=
    { Φ_loc_ring with
      commutes' := fun a ↦ by
        change Φ_loc_ring (algebraMap K (Localization.Away h) a) = algebraMap K B₁ a
        rw [IsScalarTower.algebraMap_apply K (TensorProduct K S S) (Localization.Away h),
          IsLocalization.Away.lift_eq]
        exact ΦLR₁.commutes a }
  let μ_poly : S →ₐ[K] B₁ := Φ_loc.comp μ
  refine ⟨μ_poly, fun s ↦ ?_⟩
  obtain ⟨n, s_num, hsec⟩ := IsLocalization.Away.surj h (μ s)
  refine ⟨s_num, n, by simpa [map_pow] using hsec, ?_⟩
  have heq := congrArg (fun x : Localization.Away h ↦
    constantCoeff ((Φ_loc x : B₁) : MvPowerSeries (Fin (g + g)) K)) hsec
  simp only [map_mul, map_pow, Φ_loc, AlgHom.coe_mk, Φ_loc_ring, IsLocalization.Away.lift_eq] at heq
  have hcc_res (u : TensorProduct K S S) :
      constantCoeff ((ΦLR₁ u : B₁) : MvPowerSeries (Fin (g + g)) K) = e_pair u := hcc_eq u
  change constantCoeff (((μ_poly s * ΦLR₁ h ^ n : B₁) : MvPowerSeries (Fin (g + g)) K)) =
      constantCoeff ((ΦLR₁ s_num : B₁) : MvPowerSeries (Fin (g + g)) K) at heq
  rw [Subring.coe_mul, map_mul, ← map_pow ΦLR₁, hcc_res (h ^ n), hcc_res s_num] at heq
  exact heq

end LocalizationBridge

end Lib.AlgebraicGeometry.Degeneration
