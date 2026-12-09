module

public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Lib.HilbertModularForms.Analytic.Forms
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Lib.HilbertGalois.Quaternion.BergmanKernel1D
import Lib.HilbertModularForms.Analytic.FourierShift
import Lib.HilbertModularForms.FiniteDim.Sturm
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.TypeStar

/-!
# `g`-dimensional Bergman `L¹`-integrability and reproducing formula on `HilbertHalfSpace F`

Round-2 skeleton (`BergmanKernel.lean`):
* Preserves proved `integrable_bergmanKernel_norm` and `integral_bergmanKernel_norm`.
* Remaining 2 `sorry`s: `bergman_reproducing_bounded` (iterated Fubini from `bergman_reproducing_1D`)
  and `bergman_reproducing_cuspForms` (via `Sturm.exists_global_weightedNorm_bound`).
-/

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain.FiniteAdeleRing
open scoped ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Godement `L¹`-integrability** of `K_k(z, w) (Im w)^{k/2}` on `ℍ^F` for `k ≥ 3`. -/
theorem integrable_bergmanKernel_norm (k : ℕ) (hk : 3 ≤ k) (z : HilbertHalfSpace F) :
    Integrable (fun w : HilbertHalfSpace F ↦
      ‖bergmanKernel F k z w‖ * (prodIm w) ^ ((k : ℝ) / 2)) volume := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hprod : Integrable (fun w : HilbertHalfSpace F ↦
      ∏ τ : InfinitePlace F, ‖bergmanFactor1D k (z τ) (w τ)‖ * (w τ).im ^ ((k : ℝ) / 2))
      volume :=
    Integrable.fintype_prod fun τ ↦ integrable_bergmanFactor1D_norm k hk (z τ)
  refine (hprod.const_mul (‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card (InfinitePlace F))).congr
    (ae_of_all _ fun w ↦ ?_)
  have hrpow : (prodIm w) ^ ((k : ℝ) / 2) = ∏ τ : InfinitePlace F, (w τ).im ^ ((k : ℝ) / 2) :=
    prod_rpow_eq _ _ (fun τ _ ↦ (w τ).im_pos.le) _
  simp only [bergmanKernel, norm_mul, norm_pow, norm_prod, hrpow, Finset.prod_mul_distrib]
  ring

theorem integral_bergmanKernel_norm (k : ℕ) (hk : 3 ≤ k) (z : HilbertHalfSpace F) :
    (prodIm z) ^ ((k : ℝ) / 2) *
      ∫ w : HilbertHalfSpace F, ‖bergmanKernel F k z w‖ * (prodIm w) ^ ((k : ℝ) / 2) =
      (2 * ((k : ℝ) - 1) / ((k : ℝ) - 2)) ^ Fintype.card (InfinitePlace F) := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hrpow : ∀ x : HilbertHalfSpace F,
      (prodIm x) ^ ((k : ℝ) / 2) = ∏ τ : InfinitePlace F, (x τ).im ^ ((k : ℝ) / 2) := fun x ↦
    prod_rpow_eq _ _ (fun τ _ ↦ (x τ).im_pos.le) _
  have hfn : (fun w : HilbertHalfSpace F ↦ ‖bergmanKernel F k z w‖ * (prodIm w) ^ ((k : ℝ) / 2)) =
      fun w ↦ ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card (InfinitePlace F) *
        ∏ τ : InfinitePlace F, (‖bergmanFactor1D k (z τ) (w τ)‖ * (w τ).im ^ ((k : ℝ) / 2)) := by
    ext w; simp only [bergmanKernel, norm_mul, norm_pow, norm_prod, hrpow w, Finset.prod_mul_distrib]
    ring
  rw [hfn, integral_const_mul,
    integral_fintype_prod_volume_eq_prod (f := fun τ w ↦ ‖bergmanFactor1D k (z τ) w‖ * w.im ^ ((k : ℝ) / 2)),
    hrpow z]
  have hk3 : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk
  have hc_pos : 0 ≤ ((k : ℝ) - 1) / (4 * Real.pi) := div_nonneg (by linarith) (by positivity)
  have hnorm_c : ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ = ((k : ℝ) - 1) / (4 * Real.pi) := by
    rw [show (((k : ℝ) - 1) / (4 * Real.pi) : ℂ) = (((((k : ℝ) - 1) / (4 * Real.pi) : ℝ) : ℂ)) by
      push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hc_pos]
  rw [hnorm_c, mul_left_comm, ← Finset.prod_mul_distrib]
  simp_rw [integral_bergmanFactor1D_norm k hk, Finset.prod_const, Finset.card_univ, ← mul_pow]
  congr 1
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hk2 : (k : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ k := Nat.cast_le.mpr hk; linarith
  field_simp [hpi, hk2]
  ring

private theorem continuous_of_isHolomorphic_pi {ι : Type*} [Fintype ι]
    {φ : (ι → UpperHalfPlane) → ℂ}
    (hhol : DifferentiableOn ℂ (fun x : ι → ℂ ↦ φ fun i ↦ UpperHalfPlane.ofComplex (x i))
      {x : ι → ℂ | ∀ i, 0 < (x i).im}) :
    Continuous φ := by
  have hcoe : Continuous (fun w : ι → UpperHalfPlane ↦ fun i ↦ (w i : ℂ)) :=
    continuous_pi fun i ↦ UpperHalfPlane.continuous_coe.comp (continuous_apply i)
  have hmaps : ∀ w : ι → UpperHalfPlane, (fun i ↦ (w i : ℂ)) ∈ {x : ι → ℂ | ∀ i, 0 < (x i).im} :=
    fun w i ↦ (w i).im_pos
  have hcomp := hhol.continuousOn.comp_continuous hcoe hmaps
  refine hcomp.congr fun w ↦ ?_
  dsimp only [Function.comp_def]
  congr 1; funext i
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (w i).im_pos]

private theorem integrable_bergman_pi {ι : Type*} [Fintype ι] (k : ℕ) (hk : 3 ≤ k)
    {φ : (ι → UpperHalfPlane) → ℂ}
    (hhol : DifferentiableOn ℂ (fun x : ι → ℂ ↦ φ fun i ↦ UpperHalfPlane.ofComplex (x i))
      {x : ι → ℂ | ∀ i, 0 < (x i).im})
    {M : ℝ} (hbdd : ∀ w : ι → UpperHalfPlane,
      (∏ i : ι, (w i).im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M)
    (z : ι → UpperHalfPlane) :
    Integrable (fun w : ι → UpperHalfPlane ↦
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card ι) *
        (∏ i : ι, bergmanFactor1D k (z i) (w i)) *
        φ w * ((∏ i : ι, (w i).im) ^ k : ℂ)) volume := by
  have hprod : Integrable (fun w : ι → UpperHalfPlane ↦
      ∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖ * (w i).im ^ ((k : ℝ) / 2)) volume :=
    Integrable.fintype_prod fun i ↦ integrable_bergmanFactor1D_norm k hk (z i)
  have hcont_bf : ∀ i : ι, Continuous (fun w : ι → UpperHalfPlane ↦ bergmanFactor1D k (z i) (w i)) :=
    fun i ↦ Continuous.zpow₀
      (((continuous_const.sub (Complex.continuous_conj.comp
        (UpperHalfPlane.continuous_coe.comp (continuous_apply i)))).div_const _)) _
      (fun w ↦ Or.inl <| by
        simpa using div_ne_zero (sub_conj_ne_zero (z i) (w i))
          (mul_ne_zero two_ne_zero Complex.I_ne_zero))
  have hcont_φ : Continuous φ := continuous_of_isHolomorphic_pi hhol
  have hcont_im : ∀ i : ι, Continuous (fun w : ι → UpperHalfPlane ↦ (w i).im) :=
    fun i ↦ UpperHalfPlane.continuous_im.comp (continuous_apply i)
  have hcont : Continuous (fun w : ι → UpperHalfPlane ↦
      ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card ι) *
        (∏ i : ι, bergmanFactor1D k (z i) (w i)) *
        φ w * ((∏ i : ι, (w i).im) ^ k : ℂ)) := by
    fun_prop
  refine (hprod.const_mul
      (M * ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  set P : ℝ := ∏ i : ι, (w i).im
  have hP_pos : 0 < P := Finset.prod_pos fun i _ ↦ (w i).im_pos
  have hPk : P ^ k = P ^ ((k : ℝ) / 2) * P ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_add hP_pos, add_halves, Real.rpow_natCast]
  have hrpow : P ^ ((k : ℝ) / 2) = ∏ i : ι, (w i).im ^ ((k : ℝ) / 2) :=
    prod_rpow_eq _ _ (fun i _ ↦ (w i).im_pos.le) _
  have hφ_bd : ‖φ w‖ * P ^ k ≤ M * P ^ ((k : ℝ) / 2) := by
    rw [hPk, ← mul_assoc, mul_comm ‖φ w‖]
    exact mul_le_mul_of_nonneg_right (hbdd w) (Real.rpow_nonneg hP_pos.le _)
  have hc_nn : 0 ≤ ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι := by positivity
  have hbf_nn : 0 ≤ ∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖ :=
    Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
  simp only [norm_mul, norm_pow, norm_prod, Complex.norm_real,
    Real.norm_of_nonneg hP_pos.le]
  calc ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι *
        (∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖) * ‖φ w‖ * P ^ k
      = ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι *
          (∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖) * (‖φ w‖ * P ^ k) := by ring
    _ ≤ ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι *
          (∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖) * (M * P ^ ((k : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hφ_bd (mul_nonneg hc_nn hbf_nn)
    _ = M * ‖(((k : ℝ) - 1) / (4 * Real.pi) : ℂ)‖ ^ Fintype.card ι *
          ∏ i : ι, ‖bergmanFactor1D k (z i) (w i)‖ * (w i).im ^ ((k : ℝ) / 2) := by
        rw [hrpow, Finset.prod_mul_distrib]; ring

private theorem integral_bergman_fin (k : ℕ) (hk : 3 ≤ k) :
    ∀ (n : ℕ) (φ : (Fin n → UpperHalfPlane) → ℂ)
      (_hhol : DifferentiableOn ℂ (fun x : Fin n → ℂ ↦ φ fun i ↦ UpperHalfPlane.ofComplex (x i))
        {x : Fin n → ℂ | ∀ i, 0 < (x i).im})
      {M : ℝ} (_hbdd : ∀ w : Fin n → UpperHalfPlane,
        (∏ i : Fin n, (w i).im) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M)
      (z : Fin n → UpperHalfPlane),
      ∫ w : Fin n → UpperHalfPlane,
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ n) *
          (∏ i : Fin n, bergmanFactor1D k (z i) (w i)) *
          φ w * ((∏ i : Fin n, (w i).im) ^ k : ℂ) = φ z
  | 0, φ, _, _, _, z => by
    have hcongr : (fun w : Fin 0 → UpperHalfPlane ↦
        ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ 0) *
          (∏ i : Fin 0, bergmanFactor1D k (z i) (w i)) *
          φ w * ((∏ i : Fin 0, (w i).im) ^ k : ℂ)) = fun _ ↦ φ z := by
      ext w; simp [Subsingleton.elim w z]
    rw [hcongr, integral_const, measureReal_def]
    change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure UpperHalfPlane)) Set.univ).toReal • φ z = φ z
    simp
  | n + 1, φ, hhol, M, hbdd, z => by
    let c : ℂ := ((k : ℝ) - 1) / (4 * Real.pi)
    let F : (Fin (n + 1) → UpperHalfPlane) → ℂ := fun w ↦
      c ^ (n + 1) * (∏ i : Fin (n + 1), bergmanFactor1D k (z i) (w i)) *
        φ w * ((∏ i : Fin (n + 1), (w i).im) ^ k : ℂ)
    have hInt : Integrable F volume := by
      simpa [F, c] using integrable_bergman_pi k hk hhol hbdd z
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ (volume : Measure UpperHalfPlane)) 0).symm
    have hInt_prod : Integrable (fun p : UpperHalfPlane × (Fin n → UpperHalfPlane) ↦
        F (Fin.cons p.1 p.2)) (volume.prod volume) := by
      have h1 := (hmp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hInt
      refine h1.congr (ae_of_all _ fun p ↦ ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    change ∫ w, F w ∂(Measure.pi fun _ ↦ volume) = φ z
    rw [← hmp.integral_comp']
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.insertNth_zero, Equiv.coe_fn_mk, cast_eq]
    change ∫ p : UpperHalfPlane × (Fin n → UpperHalfPlane), F (Fin.cons p.1 p.2) ∂(volume.prod volume) = φ z
    rw [integral_prod_symm _ hInt_prod]
    have hinner : ∀ w' : Fin n → UpperHalfPlane,
        (∫ w₀ : UpperHalfPlane, F (Fin.cons w₀ w')) =
          c ^ n * (∏ i : Fin n, bergmanFactor1D k (z i.succ) (w' i)) *
            φ (Fin.cons (z 0) w') * ((∏ i : Fin n, (w' i).im) ^ k : ℂ) := fun w' ↦ by
      have hfac : (fun w₀ : UpperHalfPlane ↦ F (Fin.cons w₀ w')) = fun w₀ ↦
          (c ^ n * (∏ i : Fin n, bergmanFactor1D k (z i.succ) (w' i)) *
            ((∏ i : Fin n, (w' i).im) ^ k : ℂ)) *
          (c * (bergmanFactor1D k (z 0) w₀ * φ (Fin.cons w₀ w') * ((w₀.im : ℝ) ^ k : ℂ))) := by
        ext w₀
        simp only [F, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, pow_succ', mul_pow,
          Complex.ofReal_mul]
        ring
      rw [hfac, integral_const_mul, integral_const_mul]
      have hhol1 : DifferentiableOn ℂ
          (fun ζ : ℂ ↦ φ (Fin.cons (UpperHalfPlane.ofComplex ζ) w')) {ζ : ℂ | 0 < ζ.im} := by
        let g : ℂ → (Fin (n + 1) → ℂ) := fun ζ ↦ Fin.cons ζ (fun i ↦ (w' i : ℂ))
        have hg_diff : Differentiable ℂ g := differentiable_pi.mpr
          (Fin.cases differentiable_id (fun _ ↦ differentiable_const _))
        have hg_maps : Set.MapsTo g {ζ : ℂ | 0 < ζ.im} {x : Fin (n + 1) → ℂ | ∀ j, 0 < (x j).im} :=
          fun ζ hζ ↦ Fin.cases hζ (fun i ↦ (w' i).im_pos)
        refine (hhol.comp hg_diff.differentiableOn hg_maps).congr fun ζ _ ↦ ?_
        congr 1; ext j
        refine Fin.cases rfl (fun i ↦ ?_) j
        simp [g, UpperHalfPlane.ofComplex_apply_of_im_pos (w' i).im_pos]
      have hP'_pos : 0 < ∏ i : Fin n, (w' i).im := Finset.prod_pos fun i _ ↦ (w' i).im_pos
      have hbdd1 : ∀ w₀ : UpperHalfPlane,
          w₀.im ^ ((k : ℝ) / 2) * ‖φ (Fin.cons w₀ w')‖ ≤
            M * (∏ i : Fin n, (w' i).im) ^ (-(k : ℝ) / 2) := fun w₀ ↦ by
        have h := hbdd (Fin.cons w₀ w')
        simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
        rw [Real.mul_rpow w₀.im_pos.le hP'_pos.le, mul_assoc, mul_left_comm] at h
        have hpos : 0 < (∏ i : Fin n, (w' i).im) ^ ((k : ℝ) / 2) :=
          Real.rpow_pos_of_pos hP'_pos _
        rw [← le_inv_mul_iff₀ hpos] at h
        simpa [mul_comm, ← Real.rpow_neg hP'_pos.le, neg_div] using h
      have h1d := bergman_reproducing_1D k hk hhol1 hbdd1 (z 0)
      dsimp only [c]
      rw [h1d]
      ring
    simp_rw [hinner]
    have hhol' : DifferentiableOn ℂ
        (fun x' : Fin n → ℂ ↦ φ (Fin.cons (z 0) fun i ↦ UpperHalfPlane.ofComplex (x' i)))
        {x' : Fin n → ℂ | ∀ i, 0 < (x' i).im} := by
      let g' : (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun x' ↦ Fin.cons (z 0 : ℂ) x'
      have hg'_diff : Differentiable ℂ g' := differentiable_pi.mpr
        (Fin.cases (differentiable_const _) (fun i ↦ differentiable_apply i))
      have hg'_maps : Set.MapsTo g' {x' : Fin n → ℂ | ∀ i, 0 < (x' i).im}
          {x : Fin (n + 1) → ℂ | ∀ j, 0 < (x j).im} :=
        fun x' hx' ↦ Fin.cases (z 0).im_pos hx'
      refine (hhol.comp hg'_diff.differentiableOn hg'_maps).congr fun x' _ ↦ ?_
      congr 1; ext j
      refine Fin.cases ?_ (fun _ ↦ rfl) j
      simp [g', UpperHalfPlane.ofComplex_apply_of_im_pos (z 0).im_pos]
    have hz0_pos : 0 < (z 0).im := (z 0).im_pos
    have hbdd' : ∀ w' : Fin n → UpperHalfPlane,
        (∏ i : Fin n, (w' i).im) ^ ((k : ℝ) / 2) * ‖φ (Fin.cons (z 0) w')‖ ≤
          M * (z 0).im ^ (-(k : ℝ) / 2) := fun w' ↦ by
      have h := hbdd (Fin.cons (z 0) w')
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at h
      have hP'_nn : 0 ≤ ∏ i : Fin n, (w' i).im := Finset.prod_nonneg fun i _ ↦ (w' i).im_pos.le
      rw [Real.mul_rpow hz0_pos.le hP'_nn, mul_assoc] at h
      have hpos : 0 < (z 0).im ^ ((k : ℝ) / 2) := Real.rpow_pos_of_pos hz0_pos _
      rw [← le_inv_mul_iff₀ hpos] at h
      simpa [mul_comm, ← Real.rpow_neg hz0_pos.le, neg_div] using h
    have hrec := integral_bergman_fin k hk n (fun w' ↦ φ (Fin.cons (z 0) w'))
      hhol' hbdd' (fun i ↦ z i.succ)
    have hz_eq : Fin.cons (z 0) (fun i ↦ z i.succ) = z := Fin.cons_self_tail z
    rw [hz_eq] at hrec
    simpa [c, Complex.ofReal_prod] using hrec

/-- `g`-dimensional Bergman reproducing formula on `ℍ^F` for bounded-weighted-norm holomorphic
functions. -/
theorem bergman_reproducing_bounded (k : ℕ) (hk : 3 ≤ k) {φ : HilbertHalfSpace F → ℂ}
    (hhol : IsHolomorphic φ)
    {M : ℝ} (hbdd : ∀ w : HilbertHalfSpace F, (prodIm w) ^ ((k : ℝ) / 2) * ‖φ w‖ ≤ M)
    (z : HilbertHalfSpace F) :
    Integrable (fun w : HilbertHalfSpace F ↦
        bergmanKernel F k z w * φ w * ((prodIm w : ℝ) ^ k : ℂ)) volume ∧
      ∫ w : HilbertHalfSpace F, bergmanKernel F k z w * φ w * ((prodIm w : ℝ) ^ k : ℂ) = φ z := by
  let _ := ‹NumberField.IsTotallyReal F›
  have hInt : Integrable (fun w : HilbertHalfSpace F ↦
      bergmanKernel F k z w * φ w * ((prodIm w : ℝ) ^ k : ℂ)) volume := by
    simpa only [bergmanKernel, prodIm] using integrable_bergman_pi k hk hhol hbdd z
  refine ⟨hInt, ?_⟩
  let e : Fin (Fintype.card (InfinitePlace F)) ≃ InfinitePlace F :=
    (Fintype.equivFin (InfinitePlace F)).symm
  let E : (Fin (Fintype.card (InfinitePlace F)) → UpperHalfPlane) ≃ᵐ HilbertHalfSpace F :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ UpperHalfPlane) e
  have hmp := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : InfinitePlace F ↦ (volume : Measure UpperHalfPlane)) e
  change ∫ w, bergmanKernel F k z w * φ w * ((prodIm w : ℝ) ^ k : ℂ) ∂(Measure.pi fun _ ↦ volume) = φ z
  rw [← hmp.integral_comp']
  have hhol_fin : DifferentiableOn ℂ
      (fun x : Fin (Fintype.card (InfinitePlace F)) → ℂ ↦
        φ (E fun i ↦ UpperHalfPlane.ofComplex (x i)))
      {x : Fin (Fintype.card (InfinitePlace F)) → ℂ | ∀ i, 0 < (x i).im} := by
    let g : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → (InfinitePlace F → ℂ) :=
      fun x τ ↦ x (e.symm τ)
    have hg_diff : Differentiable ℂ g :=
      differentiable_pi.mpr fun τ ↦ differentiable_apply (e.symm τ)
    have hg_maps : Set.MapsTo g {x | ∀ i, 0 < (x i).im} (halfSpaceSet F) :=
      fun x hx τ ↦ hx (e.symm τ)
    refine (hhol.comp hg_diff.differentiableOn hg_maps).congr fun x _ ↦ ?_
    congr 1; ext τ
    simp [E, g, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hE : ∀ w i, E w (e i) = w i := fun w i ↦ by
    simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  have hbdd_fin : ∀ w : Fin (Fintype.card (InfinitePlace F)) → UpperHalfPlane,
      (∏ i, (w i).im) ^ ((k : ℝ) / 2) * ‖φ (E w)‖ ≤ M := fun w ↦ by
    have h := hbdd (E w)
    have him : prodIm (E w) = ∏ i, (w i).im := by
      simp only [prodIm]
      exact (e.prod_comp fun τ ↦ (E w τ).im).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by rw [hE])
    rwa [← him]
  have hfin := integral_bergman_fin k hk (Fintype.card (InfinitePlace F))
    (fun w ↦ φ (E w)) hhol_fin hbdd_fin (fun i ↦ z (e i))
  have heq : (fun w : Fin (Fintype.card (InfinitePlace F)) → UpperHalfPlane ↦
      bergmanKernel F k z (E w) * φ (E w) * ((prodIm (E w) : ℝ) ^ k : ℂ)) =
      fun w ↦ ((((k : ℝ) - 1) / (4 * Real.pi) : ℂ) ^ Fintype.card (InfinitePlace F)) *
        (∏ i, bergmanFactor1D k (z (e i)) (w i)) *
        φ (E w) * ((∏ i, (w i).im) ^ k : ℂ) := by
    ext w
    have hbf : ∏ τ : InfinitePlace F, bergmanFactor1D k (z τ) (E w τ) =
        ∏ i, bergmanFactor1D k (z (e i)) (w i) :=
      (e.prod_comp fun τ ↦ bergmanFactor1D k (z τ) (E w τ)).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by rw [hE])
    have him : prodIm (E w) = ∏ i, (w i).im :=
      (e.prod_comp fun τ ↦ (E w τ).im).symm.trans
        (Finset.prod_congr rfl fun i _ ↦ by rw [hE])
    simp only [bergmanKernel, hbf, him]
  change ∫ w, bergmanKernel F k z (E w) * φ (E w) * ((prodIm (E w) : ℝ) ^ k : ℂ) = φ z
  rw [heq, hfin]
  congr 1; ext τ
  simp [E, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]

/-- **Bergman reproducing property for Hilbert cusp forms**: for every `k ≥ 3` and
`f ∈ CuspForms k (K1 𝔫)`, `K_k` reproduces every slice `z ↦ f z g`. -/
theorem bergman_reproducing_cuspForms (k : ℕ) (hk : 3 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    {f : AdelicFn F} (hf : f ∈ CuspForms (k : ℤ) (K1 𝔫))
    (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (z : HilbertHalfSpace F) :
    Integrable (fun w : HilbertHalfSpace F ↦
        bergmanKernel F k z w * f w g * ((prodIm w : ℝ) ^ k : ℂ)) volume ∧
      ∫ w : HilbertHalfSpace F, bergmanKernel F k z w * f w g * ((prodIm w : ℝ) ^ k : ℂ) =
        f z g := by
  let _ := ‹NumberField.IsTotallyReal F›
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨y₀, H, hy₀, hcov⟩ := exists_finite_siegel_cover P 𝔫
  have hzero : ∀ h ∈ H, fourierCoeff (cuspPeriodIdeal 𝔫 h) (fun w ↦ f w h) 0 = 0 := fun h _ ↦ by
    have hhol : IsHolomorphic (fun w ↦ f w h) := hf.1.1.2 h
    have hper : IsPeriodic (cuspPeriodIdeal 𝔫 h) (fun w ↦ f w h) := isPeriodic_at_cusp hf.1 h
    have ht : Filter.Tendsto (fun w ↦ f w h) atImInfty (nhds 0) := hf.2 h
    refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    obtain ⟨S, hS, hSε⟩ := Filter.mem_comap.mp (Metric.tendsto_nhds.mp ht ε hε)
    obtain ⟨_, T, hT, hTS⟩ := Filter.mem_pi'.mp hS
    choose m hm using fun τ ↦ Filter.mem_atTop_sets.mp (hT τ)
    let y : InfinitePlace F → ℝ := fun _ ↦ max 1 (Finset.univ.sup' Finset.univ_nonempty m)
    have hy : ∀ τ, 0 < y τ := fun _ ↦ lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [fourierCoeff_eq_integral_shift hhol hper (Submodule.zero_mem _) y hy]
    simp_rw [show ∀ t, eF (0 : F) (realLinCombAt (cuspPeriodIdeal 𝔫 h) y hy t) = 1 from
      fun t ↦ by simp [eF], inv_one, mul_one]
    have hle := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
      fun t _ ↦ (by
        simpa using hSε (hTS fun τ _ ↦ hm τ _ (by
          simp only [realLinCombAt_im, y]
          exact (Finset.le_sup' m (Finset.mem_univ τ)).trans (le_max_right _ _))) :
        ‖f (realLinCombAt (cuspPeriodIdeal 𝔫 h) y hy t) h‖ < ε).le
    rw [Measure.real_def, volume_unitCube, ENNReal.toReal_one, mul_one] at hle
    linarith
  obtain ⟨M, _, hM⟩ := exists_global_weightedNorm_bound hy₀ hcov hf.1 (Or.inr hzero)
  have hbdd : ∀ w : HilbertHalfSpace F, (prodIm w) ^ ((k : ℝ) / 2) * ‖f w g‖ ≤ M := fun w ↦ by
    simpa [weightedNorm, prodIm] using hM w g
  exact bergman_reproducing_bounded k hk (hf.1.1.2 g) hbdd z

end Lib.HilbertGalois
