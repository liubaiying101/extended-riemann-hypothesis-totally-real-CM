module

public import Lib.HilbertGalois.Carayol.CarayolGPrimeDefs
public import Lib.HilbertGalois.Carayol.CarayolGPrimePoincareAux
import Lib.HilbertGalois.Carayol.CarayolGPrimeEmb
import Lib.HilbertGalois.Carayol.CarayolPoincareConv
import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.Topology.Separation.CompletelyRegular
import TauCeti.MeasureTheory.Constructions.Polish.Units
import TauCeti.Topology.MetricSpace.Polish.Matrix

/-!
# Native `G'` Poincaré–Bergman Series: Summability and Holomorphicity

Defines `gPrimePoincareSeries`, proves right `K`-invariance, `gPrimeGammaStab` unfolding,
locally uniform convergence, summability, and holomorphicity on `ℍ`.
-/

@[expose] public section

noncomputable section

open Complex MeasureTheory Filter Set Metric UpperHalfPlane NumberField Lib.HilbertModularForms
open scoped ComplexConjugate UpperHalfPlane MatrixGroups InnerProductSpace NNReal ENNReal

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section PoincareSeriesGPrime

open Classical in
/-- Poincaré–Bergman series `P_{z, c, v₀}` on `G'(𝔸_f)`. -/
def gPrimePoincareSeries (D : QuatAlg F) (τ₀ : InfinitePlace F) (hsplit : D.IsSplitAtInfPlace τ₀)
    {d : ℕ} [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (K : Subgroup (carayolSimilAdelic D d))
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (y : UpperHalfPlane) (g : carayolSimilAdelic D d) : IndefWeightSpace F τ₀ w :=
  ∑' γ : carayolSimilRatPos D d,
    if c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K then
      gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀
    else 0

lemma gPrimePoincareSeries_right_inv (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (K : Subgroup (carayolSimilAdelic D d))
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {u : carayolSimilAdelic D d} (hu : u ∈ K) (y : UpperHalfPlane) (g : carayolSimilAdelic D d) :
    gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y (g * u) =
      gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y g := by
  classical
  refine tsum_congr fun γ ↦ ?_
  have hiff : c.out⁻¹ * carayolSimilRatPosToAdelic γ * (g * u) ∈ K ↔
      c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K := by
    rw [← mul_assoc]; exact K.mul_mem_cancel_right hu
  simp only [hiff]

lemma gPrimePoincareSeries_eq_tsum_gammaStab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (w : QuatWeight F)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ) (K : Subgroup (carayolSimilAdelic D d))
    (c : G'CurveComponents D d K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : carayolSimilAdelic D d} {γ₀ : carayolSimilRatPos D d}
    (hγ₀ : c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g ∈ K) :
    gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y g =
      ∑' η : gPrimeGammaStab D d K c.out,
        gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ := by
  classical
  let S : Set (carayolSimilRatPos D d) := {γ | c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K}
  have htsum_sub : gPrimePoincareSeries D τ₀ hsplit w χ K c z v₀ y g =
      ∑' γ : S, gPrimePoincareSlashRep D τ₀ hsplit w χ γ.1 z y v₀ := by
    rw [gPrimePoincareSeries]
    refine (tsum_congr fun γ ↦ ?_).trans
      (tsum_subtype S fun γ ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀).symm
    change (if γ ∈ S then gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀ else 0) =
      S.indicator (fun γ ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀) γ
    simp [Set.indicator]
  rw [htsum_sub]
  let eS : gPrimeGammaStab D d K c.out ≃ S :=
    { toFun := fun η ↦ ⟨η.1 * γ₀, by
        change c.out⁻¹ * carayolSimilRatPosToAdelic (η.1 * γ₀) * g ∈ K
        have hmul : c.out⁻¹ * carayolSimilRatPosToAdelic (η.1 * γ₀) * g =
            (c.out⁻¹ * carayolSimilRatPosToAdelic η.1 * c.out) *
              (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g) := by
          rw [map_mul]; group
        rw [hmul]; exact K.mul_mem η.2 hγ₀⟩
      invFun := fun γ ↦ ⟨γ.1 * γ₀⁻¹, by
        change c.out⁻¹ * carayolSimilRatPosToAdelic (γ.1 * γ₀⁻¹) * c.out ∈ K
        have hmul : c.out⁻¹ * carayolSimilRatPosToAdelic (γ.1 * γ₀⁻¹) * c.out =
            (c.out⁻¹ * carayolSimilRatPosToAdelic γ.1 * g) *
              (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g)⁻¹ := by
          rw [map_mul, map_inv]; group
        rw [hmul]; exact K.mul_mem γ.2 (K.inv_mem hγ₀)⟩
      left_inv := fun η ↦ Subtype.ext (by simp)
      right_inv := fun γ ↦ Subtype.ext (by simp) }
  exact (eS.tsum_eq fun γ : S ↦ gPrimePoincareSlashRep D τ₀ hsplit w χ γ.1 z y v₀).symm

lemma gPrimePoincareSeries_locallyUniform_bound (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (z : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : carayolSimilAdelic D d} (γ₀ : carayolSimilRatPos D d)
    (_ : c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g ∈ K)
    (j : ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1))
    {u₀ : ℂ} (hu₀ : 0 < u₀.im) :
    ∃ (ub : gPrimeGammaStab D d K c.out → ℝ), Summable ub ∧
      ∀ (η : gPrimeGammaStab D d K c.out) (u : ℂ), u ∈ Metric.ball u₀ (u₀.im / 4) →
        ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z (UpperHalfPlane.ofComplex u) v₀ j‖ ≤ ub η := by
  let E := cmCompositum F d
  let K_D := D.adelicOrderUnits 𝒪
  let q_c := gPrimeQuatFactor c
  let e := indefWeightUnitaryEquiv D τ₀ hindef w
  let esym := e.symm.toContinuousLinearMap
  obtain ⟨d₀, e₀, hd₀_pos, hγ₀_eq⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ₀.2
  let d₀' : D.plusGroup τ₀ := ⟨d₀, hd₀_pos⟩
  let r : ℝ := u₀.im / 4
  have hr_pos : 0 < r := by positivity
  let K₀_c : Set ℂ := Metric.closedBall u₀ (2 * r)
  have hK₀_sub : K₀_c ⊆ {u : ℂ | 0 < u.im} := fun u hu ↦ by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    change 0 < u.im
    have : 2 * r = u₀.im / 2 := by dsimp [r]; ring
    linarith [neg_abs_le (u.im - u₀.im), Metric.mem_closedBall.mp hu]
  let K₀ : Set UpperHalfPlane := UpperHalfPlane.coe ⁻¹' K₀_c
  have hK₀_cpt : IsCompact K₀ := by
    have himg : UpperHalfPlane.coe '' K₀ = K₀_c := by
      ext u; simp only [Set.mem_image, Set.mem_preimage, K₀]
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hu; exact ⟨⟨u, hK₀_sub hu⟩, hu, rfl⟩
    exact UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.isCompact_iff.mpr (himg ▸ isCompact_closedBall _ _)
  let M₀ := D.toGL2Real τ₀ hsplit d₀'.1
  let K₁ : Set UpperHalfPlane := (M₀ • ·) '' K₀
  have hK₁_cpt : IsCompact K₁ := hK₀_cpt.image (continuous_const_smul M₀)
  have hsum_K₁ := summable_compact_bergman_barSmul D τ₀ hF hindef hsplit 𝒪
    (isOpen_adelicOrderUnits D 𝒪) le_rfl q_c hk₀ z hK₁_cpt
  let P_δ₀ : ℝ := (realEmb τ₀ (D.nrd d₀'.1.val)) ^ (2 - c_w) *
    ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, (realEmb τ.1 (D.nrd d₀'.1.val)) ^ (2 - c_w)
  let c₀ : ℝ := ‖(χ (New.principalIdele e₀) : ℂ)⁻¹‖
  let C_im : ℝ := (u₀.im + 2 * r) ^ 2 * r ^ (-((w.k τ₀ : ℝ) / 2))
  let C_tot : ℝ := c₀ * ((Real.pi * r ^ 2)⁻¹ * (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im))
  have hsum_K₁_stab : Summable fun η : gPrimeGammaStab D d K c.out ↦
      ∫ y in K₁, ‖carayolBergman1D (w.k τ₀)
        (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η) y) z‖ *
        (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η) y).im ^ ((w.k τ₀ : ℝ) / 2) :=
    hsum_K₁.comp_injective (injective_gPrimeToGammaBar τ₀ 𝒪 hNeat c)
  refine ⟨fun η ↦ C_tot * ∫ y in K₁, ‖carayolBergman1D (w.k τ₀)
      (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η) y) z‖ *
      (barSmul D τ₀ hsplit K_D q_c (gPrimeToGammaBar τ₀ 𝒪 hNeat c η) y).im ^ ((w.k τ₀ : ℝ) / 2),
    hsum_K₁_stab.mul_left C_tot, fun η u hu ↦ ?_⟩
  obtain ⟨d_η, hd_η_stab, hnrd, hη_d, hη_bar⟩ := gPrimeToGammaBar_apply_spec τ₀ 𝒪 hNeat c η
  have hηγ₀ : (η.1 * γ₀).1.val = e₀ • quatMap (algebraMap F E) (d_η * d₀').1.val := by
    change η.1.1.val * γ₀.1.val = _
    rw [hη_d, hγ₀_eq, mul_smul_comm, ← map_mul]; rfl
  have hrep_eq (y : UpperHalfPlane) :
      gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ =
        (χ (New.principalIdele e₀) : ℂ)⁻¹ • poincareSlashRep D τ₀ hsplit w (d_η * d₀') z y v₀ := by
    rw [gPrimePoincareSlashRep_eq D τ₀ hsplit hw_ge hw_par χ hχ_cen (d_η * d₀') e₀ hηγ₀ z y]; rfl
  have hu_pos : 0 < u.im := by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
  let uH : UpperHalfPlane := ⟨u, hu_pos⟩
  have hru : r < uH.im := by
    have him : |u.im - u₀.im| ≤ dist u u₀ :=
      (Complex.abs_im_le_norm (u - u₀)).trans_eq (dist_eq_norm u u₀).symm
    change r < u.im; dsimp [r] at *; linarith [neg_abs_le (u.im - u₀.im), Metric.mem_ball.mp hu]
  have hmv := holomorphic_uhp_ball_norm_mean_value
    (gPrimePoincareSlashRep_differentiableOn D τ₀ hsplit w χ (η.1 * γ₀) z v₀ j) uH hr_pos hru
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos hu_pos]
  let B_u : Set UpperHalfPlane := {y : UpperHalfPlane | dist (y : ℂ) u < r}
  have hBu_sub : B_u ⊆ K₀ := fun y hy ↦ by
    change dist (y : ℂ) u₀ ≤ 2 * r
    calc dist (y : ℂ) u₀ ≤ dist (y : ℂ) u + dist u u₀ := dist_triangle _ _ _
      _ ≤ r + r := add_le_add (le_of_lt hy) (le_of_lt hu)
      _ = 2 * r := by ring
  let d_bar := gPrimeToGammaBar τ₀ 𝒪 hNeat c η
  let G : UpperHalfPlane → ℝ := fun y ↦
    ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • y)) z‖ *
      (barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2)
  let c₁ : QuatCurveComponents D τ₀ K_D := Quotient.mk (quatDoubleCosetSetoid D τ₀ K_D) 1
  have hpt (y : UpperHalfPlane) (hy : y ∈ K₀) :
      ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ j‖ * y.im ^ 2 ≤
        (c₀ * (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im)) * G y := by
    rw [hrep_eq y]
    let v := poincareSlashRep D τ₀ hsplit w (d_η * d₀') z y v₀
    have hj : ‖v j‖ ≤ ‖esym‖ * ‖e v‖ :=
      (norm_le_pi_norm v j).trans (by
        have hle := esym.le_opNorm (e v); simpa [esym, e.symm_apply_apply] using hle)
    have hnorm0 := norm_indefWeightUnitaryEquiv_poincareSlashRep D τ₀ hindef hsplit hw_ge hw_par
      le_rfl c₁ (d_η * d₀') 1 z y v₀
    have hnrd_eq : D.nrd (d_η * d₀').1.val = D.nrd d₀'.1.val := by
      change D.nrd (d_η.1.val * d₀'.1.val) = _; rw [map_mul, hnrd, one_mul]
    have hact_eq : D.toGL2Real τ₀ hsplit (1 : D.plusGroup τ₀).1 •
          (D.toGL2Real τ₀ hsplit (d_η * d₀').1 • y) =
        D.toGL2Real τ₀ hsplit d_η.1 • (M₀ • y) := by
      change D.toGL2Real τ₀ hsplit (1 : D.Carrierˣ) • (D.toGL2Real τ₀ hsplit (d_η.1 * d₀'.1) • y) = _
      rw [map_one, one_smul, map_mul, mul_smul]
    have hnorm : ‖e v‖ = Real.sqrt P_δ₀ * ‖e v₀‖ * y.im ^ (-((w.k τ₀ : ℝ) / 2)) *
        (D.toGL2Real τ₀ hsplit d_η.1 • (M₀ • y)).im ^ ((w.k τ₀ : ℝ) / 2) *
        ‖carayolBergman1D (w.k τ₀) (D.toGL2Real τ₀ hsplit d_η.1 • (M₀ • y)) z‖ := by
      rw [Subgroup.coe_one, one_mul, hnrd_eq] at hnorm0
      rw [← hact_eq]
      exact hnorm0
    have hy_lo : r ≤ y.im := by
      have him : |y.im - u₀.im| ≤ dist (y : ℂ) u₀ := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm ((y : ℂ) - u₀)).trans_eq (dist_eq_norm _ _).symm
      have : 2 * r = u₀.im / 2 := by dsimp [r]; ring
      change r ≤ y.im; linarith [neg_abs_le (y.im - u₀.im), show dist (y : ℂ) u₀ ≤ 2 * r from hy]
    have hy_hi : y.im ≤ u₀.im + 2 * r := by
      have him : |y.im - u₀.im| ≤ dist (y : ℂ) u₀ := by
        simpa [Complex.sub_im, UpperHalfPlane.coe_im] using
          (Complex.abs_im_le_norm ((y : ℂ) - u₀)).trans_eq (dist_eq_norm _ _).symm
      linarith [le_abs_self (y.im - u₀.im), show dist (y : ℂ) u₀ ≤ 2 * r from hy]
    have hy_im_bd : y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2 ≤ C_im := by
      rw [show C_im = r ^ (-((w.k τ₀ : ℝ) / 2)) * (u₀.im + 2 * r) ^ 2 from mul_comm _ _]
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hr_pos hy_lo (neg_nonpos.mpr (by positivity)))
        (pow_le_pow_left₀ y.im_pos.le hy_hi 2) (sq_nonneg _) (Real.rpow_nonneg hr_pos.le _)
    have hd_bar_eq : barSmul D τ₀ hsplit K_D q_c d_bar (M₀ • y) =
        D.toGL2Real τ₀ hsplit d_η.1 • (M₀ • y) := by
      dsimp only [d_bar]; rw [hη_bar, barSmul_mk]
    calc ‖((χ (New.principalIdele e₀) : ℂ)⁻¹ • v) j‖ * y.im ^ 2
        = c₀ * (‖v j‖ * y.im ^ 2) := by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul, c₀]; ring
      _ ≤ c₀ * ((‖esym‖ * ‖e v‖) * y.im ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (sq_nonneg _)) (norm_nonneg _)
      _ = c₀ * (‖esym‖ * (Real.sqrt P_δ₀ * ‖e v₀‖ * (y.im ^ (-((w.k τ₀ : ℝ) / 2)) * y.im ^ 2) *
            G y)) := by
            dsimp [v, G]; rw [hnorm, hd_bar_eq]; ring
      _ ≤ c₀ * (‖esym‖ * (Real.sqrt P_δ₀ * ‖e v₀‖ * C_im * G y)) := by
            gcongr
      _ = (c₀ * (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im)) * G y := by ring
  have hint_G : IntegrableOn G K₀ := by
    have hc1 : Continuous fun u : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) u z :=
      continuous_const.mul (Continuous.pow (continuous_const.div
        (UpperHalfPlane.continuous_coe.sub continuous_const) (fun u ↦ sub_conj_ne_zero u z)) _)
    exact ((hc1.norm.mul (UpperHalfPlane.continuous_im.rpow_const fun u ↦ Or.inl u.im_ne_zero)).comp
      ((barSmulHomeo D τ₀ hsplit K_D q_c d_bar).continuous.comp
        (continuous_const_smul M₀))).continuousOn.integrableOn_compact hK₀_cpt
  have hint_L : IntegrableOn (fun y : UpperHalfPlane ↦
        ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z (UpperHalfPlane.ofComplex (y : ℂ)) v₀ j‖ *
          y.im ^ 2) B_u := by
    let Mδ := D.toGL2Real τ₀ hsplit (d_η * d₀').1
    have hc1 : Continuous fun y : UpperHalfPlane ↦ carayolBergman1D (w.k τ₀) (Mδ • y) z :=
      (continuous_const.mul (Continuous.pow (continuous_const.div
        (UpperHalfPlane.continuous_coe.sub continuous_const) (fun u ↦ sub_conj_ne_zero u z)) _)).comp
        (continuous_const_smul Mδ)
    have hc2 : Continuous fun y : UpperHalfPlane ↦ (UpperHalfPlane.denom Mδ y) ^ (-(w.k τ₀ : ℤ)) := by
      simp_rw [zpow_neg, zpow_natCast]
      exact (((continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const).pow _).inv₀
        fun y ↦ pow_ne_zero _ (UpperHalfPlane.denom_ne_zero Mδ y)
    have hcont : Continuous fun y : UpperHalfPlane ↦
        ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ j‖ * y.im ^ 2 := by
      have hfn : (fun y : UpperHalfPlane ↦
          ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ j‖ * y.im ^ 2) =
          fun y ↦ ‖(χ (New.principalIdele e₀) : ℂ)⁻¹ *
            (carayolBergman1D (w.k τ₀) (Mδ • y) z *
              (realEmb τ₀ (D.nrd (d_η * d₀').1.val) : ℂ) ^ (1 - w.detPow τ₀) *
              UpperHalfPlane.denom Mδ y ^ (-(w.k τ₀ : ℤ)) *
              D.indefWeightRep τ₀ w (d_η * d₀').1⁻¹ v₀ j)‖ * y.im ^ 2 := by
        funext y; rw [hrep_eq y]; rfl
      rw [hfn]
      exact (continuous_const.mul (((hc1.mul continuous_const).mul hc2).mul
        continuous_const)).norm.mul (UpperHalfPlane.continuous_im.pow 2)
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos] using
      (hcont.continuousOn.integrableOn_compact hK₀_cpt).mono_set hBu_sub
  have hK₀_eq_K₁ : ∫ y in K₀, G y =
      ∫ y in K₁, ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar y) z‖ *
        (barSmul D τ₀ hsplit K_D q_c d_bar y).im ^ ((w.k τ₀ : ℝ) / 2) := by
    let he := (Homeomorph.smul M₀ : UpperHalfPlane ≃ₜ UpperHalfPlane).toMeasurableEquiv.measurableEmbedding
    have hpre : (M₀ • ·) ⁻¹' K₁ = K₀ := (Homeomorph.smul M₀).injective.preimage_image K₀
    have hmp := (MeasureTheory.measurePreserving_smul M₀ (volume : Measure UpperHalfPlane)).setIntegral_preimage_emb
      he (fun y ↦ ‖carayolBergman1D (w.k τ₀) (barSmul D τ₀ hsplit K_D q_c d_bar y) z‖ *
        (barSmul D τ₀ hsplit K_D q_c d_bar y).im ^ ((w.k τ₀ : ℝ) / 2)) K₁
    simpa [hpre, G] using hmp
  have hhof (y : UpperHalfPlane) : UpperHalfPlane.ofComplex (y : ℂ) = y :=
    UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos
  simp_rw [hhof] at hmv hint_L
  calc ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z uH v₀ j‖
      ≤ (Real.pi * r ^ 2)⁻¹ * ∫ y in B_u,
          ‖gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ j‖ * y.im ^ 2 := hmv
    _ ≤ (Real.pi * r ^ 2)⁻¹ * ∫ y in B_u,
          (c₀ * (‖esym‖ * Real.sqrt P_δ₀ * ‖e v₀‖ * C_im)) * G y := by
          refine mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict hint_L
            ((hint_G.mono_set hBu_sub).const_mul _) ((ae_restrict_mem (isOpen_lt (continuous_dist.comp
              (UpperHalfPlane.continuous_coe.prodMk continuous_const)) continuous_const).measurableSet).mono
              fun y hy ↦ hpt y (hBu_sub hy))) (by positivity)
    _ = C_tot * ∫ y in B_u, G y := by rw [integral_const_mul]; dsimp [C_tot]; ring
    _ ≤ C_tot * ∫ y in K₀, G y :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_G
            (ae_of_all _ fun _ ↦ by positivity) (ae_of_all _ fun _ h ↦ hBu_sub h)) (by positivity)
    _ = _ := by rw [hK₀_eq_K₁]

lemma gPrimePoincareSeries_summable_gammaStab (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    {g : carayolSimilAdelic D d} {γ₀ : carayolSimilRatPos D d}
    (hγ₀ : c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g ∈ K) :
    Summable fun η : gPrimeGammaStab D d K c.out ↦
      gPrimePoincareSlashRep D τ₀ hsplit w χ (η.1 * γ₀) z y v₀ := by
  refine Pi.summable.mpr fun j ↦ ?_
  obtain ⟨ub, hub_sum, hub_le⟩ := gPrimePoincareSeries_locallyUniform_bound D τ₀ hF hindef hsplit
    𝒪 hk₀ hw_ge hw_par χ hχ_cen hNeat c z v₀ γ₀ hγ₀ j y.im_pos
  exact hub_sum.of_norm_bounded fun η ↦ by
    simpa [UpperHalfPlane.ofComplex_apply_of_im_pos y.im_pos] using
      hub_le η (y : ℂ) (Metric.mem_ball_self (div_pos y.im_pos (by norm_num)))

open Classical in
lemma gPrimePoincareSeries_summable (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hF : 2 ≤ Module.finrank ℚ F) (hindef : D.IsIndefiniteCurveQuat τ₀)
    (hsplit : D.IsSplitAtInfPlace τ₀) (𝒪 : D.QuatOrder) {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {w : QuatWeight F} {c_w : ℤ}
    (hk₀ : 3 ≤ w.k τ₀) (hw_ge : ∀ τ : InfinitePlace F, 2 ≤ w.k τ)
    (hw_par : ∀ τ : InfinitePlace F, 2 * w.detPow τ + (w.k τ : ℤ) = c_w)
    (χ : (New.𝔸f (cmCompositum F d))ˣ →* ℂˣ)
    (hχ_cen : ∀ u : Fˣ,
      (χ (New.principalIdele (Units.map (algebraMap F (cmCompositum F d)).toMonoidHom u)) : ℂ) =
        centralSign c_w u)
    {K : Subgroup (carayolSimilAdelic D d)} (hNeat : CarayolGPrimeNeatLevel D 𝒪 d K)
    (c : G'CurveComponents D d K) (z y : UpperHalfPlane) (v₀ : IndefWeightSpace F τ₀ w)
    (g : carayolSimilAdelic D d) :
    Summable fun γ : carayolSimilRatPos D d ↦
      if c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K then
        gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀
      else 0 := by
  by_cases hwit : ∃ γ₀ : carayolSimilRatPos D d, c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g ∈ K
  · rcases hwit with ⟨γ₀, hγ₀⟩
    let S : Set (carayolSimilRatPos D d) := {γ | c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K}
    let eS : gPrimeGammaStab D d K c.out ≃ S :=
      { toFun := fun η ↦ ⟨η.1 * γ₀, by
          change c.out⁻¹ * carayolSimilRatPosToAdelic (η.1 * γ₀) * g ∈ K
          have hmul : c.out⁻¹ * carayolSimilRatPosToAdelic (η.1 * γ₀) * g =
              (c.out⁻¹ * carayolSimilRatPosToAdelic η.1 * c.out) *
                (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g) := by rw [map_mul]; group
          rw [hmul]; exact K.mul_mem η.2 hγ₀⟩
        invFun := fun γ ↦ ⟨γ.1 * γ₀⁻¹, by
          change c.out⁻¹ * carayolSimilRatPosToAdelic (γ.1 * γ₀⁻¹) * c.out ∈ K
          have hmul : c.out⁻¹ * carayolSimilRatPosToAdelic (γ.1 * γ₀⁻¹) * c.out =
              (c.out⁻¹ * carayolSimilRatPosToAdelic γ.1 * g) *
                (c.out⁻¹ * carayolSimilRatPosToAdelic γ₀ * g)⁻¹ := by rw [map_mul, map_inv]; group
          rw [hmul]; exact K.mul_mem γ.2 (K.inv_mem hγ₀)⟩
        left_inv := fun η ↦ Subtype.ext (by simp)
        right_inv := fun γ ↦ Subtype.ext (by simp) }
    have hsub : Summable fun γ : S ↦
        gPrimePoincareSlashRep D τ₀ hsplit w χ γ.1 z y v₀ :=
      (eS.summable_iff (f := fun γ : S ↦
        gPrimePoincareSlashRep D τ₀ hsplit w χ γ.1 z y v₀)).mp
        (gPrimePoincareSeries_summable_gammaStab D τ₀ hF hindef hsplit 𝒪 hk₀ hw_ge hw_par
          χ hχ_cen hNeat c z y v₀ hγ₀)
    have hind : Summable (S.indicator fun γ : carayolSimilRatPos D d ↦
        gPrimePoincareSlashRep D τ₀ hsplit w χ γ z y v₀) :=
      summable_subtype_iff_indicator.mp hsub
    exact hind.congr fun γ ↦ by simp [Set.indicator, S]
  · refine summable_zero.congr fun γ ↦ ?_
    simp [show ¬ (c.out⁻¹ * carayolSimilRatPosToAdelic γ * g ∈ K) from fun h ↦ hwit ⟨γ, h⟩]

end PoincareSeriesGPrime

end Lib.HilbertGalois.Carayol
