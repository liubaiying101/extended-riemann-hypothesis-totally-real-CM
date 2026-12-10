module

public import Lib.HilbertGalois.Rational.KernelAnalyticDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelMajorant
import Lib.HilbertGalois.Rational.TsumHolomorphic

/-!
# Holomorphy and uniform Fréchet-derivative bounds for `ω_m(z)`

* `hasFDerivAt_kernelTermOnC`: `HasFDerivAt (kernelTermOnC d k 𝔫 ψ X) (kernelTermDeriv ... X z) z`.
* `hasFDerivAt_kernelOmegaMOnC`: term-by-term Fréchet derivative of `kernelOmegaMOnC` on
  `halfSpaceSet (realQuadField d)` for `3 ≤ k`, `1 ≤ m`.
* `isHolomorphic_kernelOmegaM`: `IsHolomorphic (kernelOmegaM d k 𝔫 ψ m)` for `3 ≤ k`, `1 ≤ m`.
* `norm_fderiv_kernelOmegaMOnC_le`: uniform polynomial bound `‖fderiv ℂ (ω_m) z‖ ≤ C * m^{1/4}` on
  every compact box `kernelBox d R δ` (`0 < δ`).
-/

@[expose] public section

noncomputable section

open Complex NumberField Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Pointwise Fréchet derivative of `z ↦ kernelTermOnC d k 𝔫 ψ X z` on `halfSpaceSet K_d`. -/
theorem hasFDerivAt_kernelTermOnC {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    {X : KernelVec d} (hpos : 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X)
    {z : InfinitePlace (realQuadField d) → ℂ} (hz : z ∈ halfSpaceSet (realQuadField d)) :
    HasFDerivAt (kernelTermOnC d k 𝔫 ψ X) (kernelTermDeriv d k 𝔫 ψ X z) z := by
  let w₁ := realQuadPosPlace d
  let w₂ := realQuadNegPlace d
  let N := Ideal.absNorm 𝔫.1
  let f' := kernelModulus 𝔫 ψ
  let M := kernelMatrix d N f' X
  let A : ℂ := (realEmb w₁ (M 0 0) : ℂ)
  let B₁ : ℂ := (realEmb w₁ (M 0 1) : ℂ)
  let B₂ : ℂ := (realEmb w₁ (M 1 0) : ℂ)
  let C : ℂ := (realEmb w₁ (M 1 1) : ℂ)
  let L₁ : (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) w₁
  let L₂ : (InfinitePlace (realQuadField d) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) w₂
  have hQ : HasFDerivAt (kernelPolyOnC d N f' X)
      ((A * z w₂ + B₁) • L₁ + (A * z w₁ + B₂) • L₂) z := by
    have h12 : HasFDerivAt (fun z' ↦ A * z' w₁ * z' w₂)
        ((A * z w₁) • L₂ + z w₂ • (A • L₁)) z :=
      (L₁.hasFDerivAt.const_mul A).mul L₂.hasFDerivAt
    have hraw := ((h12.add (L₁.hasFDerivAt.const_mul B₁)).add
      (L₂.hasFDerivAt.const_mul B₂)).add (hasFDerivAt_const C z)
    refine hraw.congr_fderiv ?_
    ext v
    simp only [add_apply, _root_.smul_apply, zero_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, L₁, L₂]
    ring
  have hmul := kernelModulus_mul_cofactor 𝔫 ψ
  have hQ_ne : kernelPolyOnC d N f' X z ≠ 0 :=
    kernelPolyOnC_ne_zero Fact.out hd8 hmul.1 hmul.2.1 hpos hz
  have hzpow : HasDerivAt (fun w : ℂ ↦ w ^ (-(k : ℤ)))
      (((-(k : ℤ) : ℤ) : ℂ) * (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1))
      (kernelPolyOnC d N f' X z) :=
    hasDerivAt_zpow (-(k : ℤ)) (kernelPolyOnC d N f' X z) (Or.inl hQ_ne)
  have hterm : HasFDerivAt (kernelTermOnC d k 𝔫 ψ X)
      (kernelWeight d 𝔫 ψ X •
        ((((-(k : ℤ) : ℤ) : ℂ) * (kernelPolyOnC d N f' X z) ^ (-(k : ℤ) - 1)) •
          ((A * z w₂ + B₁) • L₁ + (A * z w₁ + B₂) • L₂))) z :=
    (hzpow.comp_hasFDerivAt z hQ).const_mul (kernelWeight d 𝔫 ψ X)
  refine hterm.congr_fderiv ?_
  ext v
  simp only [kernelTermDeriv, _root_.smul_apply, smul_eq_mul, Int.cast_neg,
    Int.cast_natCast, L₁, L₂, w₁, w₂, N, f', M, A, B₁, B₂]
  ring

/-- Term-by-term Fréchet derivative of `kernelOmegaMOnC` on `halfSpaceSet K_d` (`3 ≤ k`, `1 ≤ m`). -/
theorem hasFDerivAt_kernelOmegaMOnC {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m)
    {z : InfinitePlace (realQuadField d) → ℂ} (hz : z ∈ halfSpaceSet (realQuadField d)) :
    HasFDerivAt (kernelOmegaMOnC d k 𝔫 ψ m)
      (∑' X : kernelFiber d 𝔫 ψ m, kernelTermDeriv d k 𝔫 ψ X.1 z) z ∧
    Summable (fun X : kernelFiber d 𝔫 ψ m ↦ ‖kernelTermDeriv d k 𝔫 ψ X.1 z‖) := by
  have hne : (Finset.univ : Finset (InfinitePlace (realQuadField d))).Nonempty :=
    ⟨realQuadPosPlace d, Finset.mem_univ _⟩
  let δ₀ : ℝ := Finset.univ.inf' hne (fun w ↦ (z w).im)
  have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff hne).mpr fun w _ ↦ hz w
  let δ : ℝ := δ₀ / 2
  let r : ℝ := δ₀ / 2
  let R : ℝ := ‖z‖ + r
  have hδ : 0 < δ := half_pos hδ₀
  have hr : 0 < r := half_pos hδ₀
  have hball : ∀ z' ∈ Metric.ball z r, z' ∈ kernelBox d R δ := by
    intro z' hz' w
    have hdist : ‖z' w - z w‖ < r := by
      have h1 : ‖z' w - z w‖ ≤ ‖z' - z‖ := norm_le_pi_norm (z' - z) w
      have h2 : ‖z' - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz'
      exact lt_of_le_of_lt h1 h2
    have him_diff : |(z' w - z w).im| < r :=
      lt_of_le_of_lt (Complex.abs_im_le_norm (z' w - z w)) hdist
    have hzw_im : δ₀ ≤ (z w).im := Finset.inf'_le _ (Finset.mem_univ w)
    have hlo : δ ≤ (z' w).im := by
      have h1 : (z w).im - (z' w).im ≤ |(z' w - z w).im| := by
        rw [← neg_sub (z' w).im (z w).im, ← Complex.sub_im]
        exact neg_le_abs _
      dsimp only [δ, r] at *
      linarith
    have hnorm_z' : ‖z' w‖ ≤ R := by
      calc ‖z' w‖ = ‖(z' w - z w) + z w‖ := by ring_nf
        _ ≤ ‖z' w - z w‖ + ‖z w‖ := norm_add_le _ _
        _ ≤ r + ‖z‖ := add_le_add hdist.le (norm_le_pi_norm z w)
        _ = R := add_comm r ‖z‖
    have hre : |(z' w).re| ≤ R := (Complex.abs_re_le_norm (z' w)).trans hnorm_z'
    have him_hi : (z' w).im ≤ R := (le_abs_self (z' w).im).trans
      ((Complex.abs_im_le_norm (z' w)).trans hnorm_z')
    exact ⟨hre, hlo, him_hi⟩
  have hbox_hs : ∀ z' ∈ kernelBox d R δ, z' ∈ halfSpaceSet (realQuadField d) :=
    fun z' hz' w ↦ lt_of_lt_of_le hδ (hz' w).2.1
  obtain ⟨C, _, hC⟩ := exists_box_majorant_kernelTermOnC (d := d) (k := k) hd8 hk3 𝔫 ψ hδ
  obtain ⟨u₀, hu₀, _, _, hu₀_bd⟩ := hC hm
  let K : ℝ := 2 * Real.sqrt 2 * (k : ℝ) / δ
  have hK_nonneg : 0 ≤ K := by positivity
  let u₁ : kernelFiber d 𝔫 ψ m → ℝ := fun X ↦ K * u₀ X
  have hu₁ : Summable u₁ := hu₀.mul_left K
  have hpos : ∀ X : kernelFiber d 𝔫 ψ m, 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 := by
    intro X
    rw [X.2]
    have hd_pos : 0 < (d : ℤ) := Int.natCast_pos.mpr (Fact.out : d.Prime).pos
    have hm_pos : 0 < (m : ℤ) := Int.natCast_pos.mpr hm
    exact mul_pos hd_pos hm_pos
  have hfd : ∀ X : kernelFiber d 𝔫 ψ m, ∀ z' ∈ Metric.ball z r,
      HasFDerivAt (kernelTermOnC d k 𝔫 ψ X.1) (kernelTermDeriv d k 𝔫 ψ X.1 z') z' :=
    fun X z' hz' ↦ hasFDerivAt_kernelTermOnC hd8 𝔫 ψ (hpos X) (hbox_hs z' (hball z' hz'))
  have hf_bd : ∀ X : kernelFiber d 𝔫 ψ m, ∀ z' ∈ Metric.ball z r,
      ‖kernelTermOnC d k 𝔫 ψ X.1 z'‖ ≤ u₀ X :=
    fun X z' hz' ↦ hu₀_bd X z' (hball z' hz')
  have hf'_bd : ∀ X : kernelFiber d 𝔫 ψ m, ∀ z' ∈ Metric.ball z r,
      ‖kernelTermDeriv d k 𝔫 ψ X.1 z'‖ ≤ u₁ X := fun X z' hz' ↦
    (norm_kernelTermDeriv_le hd8 𝔫 ψ (hpos X) hδ (fun w ↦ (hball z' hz' w).2.1)).trans
      (mul_le_mul_of_nonneg_left (hf_bd X z' hz') hK_nonneg)
  refine ⟨(hasFDerivAt_tsum_of_ball_bound hr hu₀ hu₁ hfd hf_bd hf'_bd).1, ?_⟩
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun X ↦ hf'_bd X z (Metric.mem_ball_self hr)) hu₁

/-- Holomorphy of `kernelOmegaM d k 𝔫 ψ m` on `HilbertHalfSpace (realQuadField d)` (`3 ≤ k`, `1 ≤ m`). -/
theorem isHolomorphic_kernelOmegaM {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {m : ℕ} (hm : 1 ≤ m) :
    IsHolomorphic (kernelOmegaM d k 𝔫 ψ m) := by
  have hdiff : DifferentiableOn ℂ (kernelOmegaMOnC d k 𝔫 ψ m) (halfSpaceSet (realQuadField d)) :=
    fun z hz ↦ (hasFDerivAt_kernelOmegaMOnC hd8 hk3 𝔫 ψ hm hz).1.differentiableAt.differentiableWithinAt
  refine hdiff.congr fun z hz ↦ ?_
  have hofC : ∀ w, (UpperHalfPlane.ofComplex (z w) : ℂ) = z w := fun w ↦ by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (hz w), UpperHalfPlane.coe_mk]
  simp only [kernelOmegaM, kernelOmegaMOnC, kernelTerm, kernelTermOnC, kernelPoly,
    kernelPolyMatrix, kernelPolyOnC, hofC]

/-- Uniform polynomial `m^{1/4}` bound on `‖fderiv ℂ (kernelOmegaMOnC d k 𝔫 ψ m) z‖` over every
compact box `kernelBox d R δ` (`0 < δ`). -/
theorem norm_fderiv_kernelOmegaMOnC_le {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1) (hk3 : 3 ≤ k)
    [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ) {R δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {m : ℕ}, 1 ≤ m →
      ∀ z ∈ kernelBox d R δ,
        ‖fderiv ℂ (kernelOmegaMOnC d k 𝔫 ψ m) z‖ ≤ C * (m : ℝ) ^ (1 / 4 : ℝ) := by
  obtain ⟨C₀, hC₀, hmaj⟩ := exists_box_majorant_kernelTermOnC (d := d) (k := k) hd8 hk3 𝔫 ψ hδ
  let K : ℝ := 2 * Real.sqrt 2 * (k : ℝ) / δ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 0 < K := by positivity
  refine ⟨K * C₀, mul_pos hK hC₀, ?_⟩
  intro m hm z hz_box
  have hz : z ∈ halfSpaceSet (realQuadField d) := fun w ↦ lt_of_lt_of_le hδ (hz_box w).2.1
  obtain ⟨hfd, hsum_norm⟩ := hasFDerivAt_kernelOmegaMOnC hd8 hk3 𝔫 ψ hm hz
  rw [hfd.fderiv]
  obtain ⟨u, hu_sum, _, hu_tsum, hu_bd⟩ := hmaj hm
  have hpos : ∀ X : kernelFiber d 𝔫 ψ m, 0 < kernelQuadLat d (kernelCofactor 𝔫 ψ) X.1 := by
    intro X
    rw [X.2]
    exact mul_pos (Int.natCast_pos.mpr (Fact.out : d.Prime).pos) (Int.natCast_pos.mpr hm)
  have h1 : ‖∑' X : kernelFiber d 𝔫 ψ m, kernelTermDeriv d k 𝔫 ψ X.1 z‖ ≤
      ∑' X : kernelFiber d 𝔫 ψ m, ‖kernelTermDeriv d k 𝔫 ψ X.1 z‖ :=
    norm_tsum_le_tsum_norm hsum_norm
  have h2 : (∑' X : kernelFiber d 𝔫 ψ m, ‖kernelTermDeriv d k 𝔫 ψ X.1 z‖) ≤
      ∑' X : kernelFiber d 𝔫 ψ m, K * u X :=
    Summable.tsum_le_tsum
      (fun X ↦ (norm_kernelTermDeriv_le hd8 𝔫 ψ (hpos X) hδ (fun w ↦ (hz_box w).2.1)).trans
        (mul_le_mul_of_nonneg_left (hu_bd X z hz_box) hK.le))
      hsum_norm (hu_sum.mul_left K)
  have h3 : (∑' X : kernelFiber d 𝔫 ψ m, K * u X) ≤ (K * C₀) * (m : ℝ) ^ (1 / 4 : ℝ) := by
    rw [tsum_mul_left, mul_assoc]
    exact mul_le_mul_of_nonneg_left hu_tsum hK.le
  exact h1.trans (h2.trans h3)

end Lib.HilbertGalois.Rational
