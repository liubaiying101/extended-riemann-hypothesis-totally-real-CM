module

public import Lib.HilbertGalois.Quaternion.GL2CuspCoords
public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuDiag
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma lintegral_shimizu_m_sum_le (k N₁ : ℕ) (hk : 3 ≤ k) (hN₁ : 0 < N₁)
    {T Cσ : ℝ} (hT : 0 < T) (hCσ : 0 < Cσ) {D : F} (hD_pos : NumberField.IsTotallyPositive D)
    (b : Module.Basis (InfinitePlace F) ℝ (InfinitePlace F → ℝ))
    (toZ : 𝓞 F → InfinitePlace F → ℤ) (htoZ_inj : Function.Injective toZ)
    (htoZ_eq : ∀ m : 𝓞 F, (fun τ ↦ realEmb τ ((N₁ : F) * (m : F))) = ∑ i : InfinitePlace F, (toZ m i : ℝ) • b i)
    {C_x C_lat : ℝ} (hC_x0 : 0 < C_x) (hC_lat0 : 0 < C_lat)
    (hC_x : ∀ {A c : ℝ}, 0 < A → c ≠ 0 →
      ∫⁻ x : ℝ, ENNReal.ofReal ((A + c ^ 2 * x ^ 2) ^ (-(k : ℝ) / 2)) ≤
        ENNReal.ofReal (C_x / (|c| * A ^ (((k : ℝ) - 1) / 2))))
    (hC_lat : ∀ (B : InfinitePlace F → ℝ), (∀ τ, 0 < B τ) → ∀ α : InfinitePlace F → ℝ,
      ∑' m : InfinitePlace F → ℤ,
        ENNReal.ofReal (∏ τ : InfinitePlace F, (B τ ^ 2 + (α τ + (∑ i, (m i : ℝ) • b i) τ) ^ 2) ^ (-(((k : ℝ) - 1) / 2))) ≤
        ENNReal.ofReal (C_lat * ∏ τ : InfinitePlace F, (B τ ^ (-2 * (((k : ℝ) - 1) / 2)) + B τ ^ (-(2 * (((k : ℝ) - 1) / 2) - 1)))))
    (c_val : F) (hc0 : c_val ≠ 0) (a₀_val d₀_val : F) (M₂ : 𝓞 F → GL (Fin 2) F)
    (hM₂_pos : ∀ m, M₂ m ∈ GL2Plus F) (hM₂_det : ∀ m, ((M₂ m).det : F) = D)
    (hM₂_10 : ∀ m, (M₂ m).1 1 0 = c_val) (hM₂_00 : ∀ m, (M₂ m).1 0 0 = a₀_val)
    (hM₂_11 : ∀ m, (M₂ m).1 1 1 = d₀_val + c_val * ((N₁ : F) * (m : F))) :
    let g := Fintype.card (InfinitePlace F)
    let p : ℝ := ((k : ℝ) - 1) / 2
    let C_arch : ℝ := (((k : ℝ) - 1) / (4 * Real.pi)) ^ g * 4 ^ (k * g)
    let C_pre : ℝ := C_lat * C_arch * C_x ^ g
    let S_l : Set (InfinitePlace F → ℝ) := {l | Real.log (T * Cσ) < ∑ τ, l τ}
    let f₀ (τ : InfinitePlace F) (l : InfinitePlace F → ℝ) : ℝ :=
      (realEmb τ D) ^ ((1 : ℝ) / 2) * (((|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2)) * Real.exp (l τ)) ^ 2 + 1) ^ (-p)
    let f₁ (τ : InfinitePlace F) (l : InfinitePlace F → ℝ) : ℝ :=
      |realEmb τ c_val| ^ (-1 : ℝ) * realEmb τ D * (((|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2)) * Real.exp (l τ)) ^ 2 + 1) ^ (-(p - 1 / 2))
    ∑' m : 𝓞 F, ∫⁻ w : HilbertHalfSpace F, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
        (fun w ↦ ‖bergmanDiagArch k (M₂ m) w‖ₑ) w ∂volume ≤
      ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
        ∫⁻ l in S_l, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l)) ∂volume := by
  intro g p C_arch C_pre S_l f₀ f₁
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  have hC_arch0 : 0 < C_arch := by dsimp [C_arch]; positivity
  have hD_emb (τ : InfinitePlace F) : 0 < realEmb τ D := NumberField.isTotallyPositive_iff.mp hD_pos τ (NumberField.IsTotallyReal.isReal τ)
  let _ := hN₁
  have hc_emb (τ : InfinitePlace F) : realEmb τ c_val ≠ 0 := (map_ne_zero (realEmb τ)).mpr hc0
  have hc_prod : ∏ τ : InfinitePlace F, |realEmb τ c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  let B (l : InfinitePlace F → ℝ) (τ : InfinitePlace F) : ℝ := Real.sqrt ((Real.exp (l τ)) ^ 2 + realEmb τ D / (realEmb τ c_val) ^ 2)
  have hB_pos (l : InfinitePlace F → ℝ) (τ : InfinitePlace F) : 0 < B l τ := by have := hD_emb τ; exact Real.sqrt_pos.mpr (by positivity)
  let α (τ : InfinitePlace F) : ℝ := realEmb τ (a₀_val + d₀_val) / realEmb τ c_val
  let Tlog : ℝ := Real.log (T * Cσ)
  have hS_l : MeasurableSet S_l := measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ)
  have hxt_cont : Continuous fun q : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦ hilbertXT q.1 q.2 :=
    continuous_pi fun τ ↦ UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr <| by
      rw [show (UpperHalfPlane.coe ∘ fun q : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦ hilbertXT q.1 q.2 τ) =
          fun q ↦ (q.1 τ : ℂ) + Complex.I * (Real.exp (q.2 τ) : ℂ) from
        funext fun q ↦ Complex.ext (by simp [hilbertXT]) (by simp [hilbertXT, -Complex.ofReal_exp])]
      fun_prop
  have hm_xt (m : 𝓞 F) :
      ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator (fun w ↦ ‖bergmanDiagArch k (M₂ m) w‖ₑ) w ∂volume ≤
        ∫⁻ l in S_l, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g *
          (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
          ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) ∂volume := by
    let Hw : Set (HilbertHalfSpace F) := {w | T * Cσ < prodIm w}
    have hHw : MeasurableSet Hw := measurableSet_lt measurable_const (by unfold prodIm; fun_prop)
    have hprod_meas : AEMeasurable
        (fun p : (InfinitePlace F → ℝ) × (InfinitePlace F → ℝ) ↦
          ENNReal.ofReal (Real.exp (-∑ τ, p.2 τ)) * Hw.indicator (fun x ↦ ‖bergmanDiagArch k (M₂ m) x‖ₑ) (hilbertXT p.1 p.2))
        (volume.prod volume) :=
      ((Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (Finset.measurable_sum _ fun τ _ ↦ (measurable_pi_apply τ).comp measurable_snd).neg)).mul
        (((continuous_bergmanDiagArch_cusp k (M₂ m)).measurable.eNorm.indicator hHw).comp hxt_cont.measurable)).aemeasurable
    rw [lintegral_hilbertHalfSpace_xt ((continuous_bergmanDiagArch_cusp k (M₂ m)).measurable.eNorm.indicator hHw),
      lintegral_prod_symm _ hprod_meas, ← lintegral_indicator hS_l]
    refine lintegral_mono fun l ↦ ?_
    by_cases hl : l ∈ S_l
    · rw [Set.indicator_of_mem hl]
      have hl' (x : InfinitePlace F → ℝ) : hilbertXT x l ∈ Hw := by
        simpa [Hw, prodIm, hilbertXT, ← Real.exp_sum, ← Real.log_lt_iff_lt_exp (mul_pos hT hCσ), Tlog, S_l] using hl
      simp_rw [Set.indicator_of_mem (hl' _)]
      have hxt_x : Continuous fun x : InfinitePlace F → ℝ ↦ hilbertXT x l := hxt_cont.comp (continuous_id.prodMk continuous_const)
      have hm_arch : Measurable fun x : InfinitePlace F → ℝ ↦ ‖bergmanDiagArch k (M₂ m) (hilbertXT x l)‖ₑ :=
        ((continuous_bergmanDiagArch_cusp k (M₂ m)).comp hxt_x).measurable.eNorm
      rw [lintegral_const_mul _ hm_arch]
      let A (τ : InfinitePlace F) : ℝ := (realEmb τ c_val) ^ 2 * (Real.exp (l τ)) ^ 2 +
        (realEmb τ (a₀_val + (d₀_val + c_val * ((N₁ : F) * (m : F))))) ^ 2 + realEmb τ D
      have hA_pos (τ : InfinitePlace F) : 0 < A τ := by have := hD_emb τ; dsimp [A]; positivity
      let sh (τ : InfinitePlace F) : ℝ := realEmb τ (d₀_val + c_val * ((N₁ : F) * (m : F)) - a₀_val) / (2 * realEmb τ c_val)
      have h_shimizu (x : InfinitePlace F → ℝ) : ‖bergmanDiagArch k (M₂ m) (hilbertXT x l)‖ₑ ≤
          ENNReal.ofReal (C_arch * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2)) *
            ∏ τ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (x τ + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) := by
        have hle := bergmanDiagArch_shimizu_le hk (hM₂_pos m) (by rw [hM₂_10]; exact hc0) x l
        rw [hM₂_det, hM₂_10, hM₂_00, hM₂_11] at hle
        refine hle.trans_eq ?_
        rw [← ENNReal.ofReal_prod_of_nonneg (fun τ _ ↦ Real.rpow_nonneg (by have := hA_pos τ; positivity) _),
          ← ENNReal.ofReal_mul (mul_nonneg hC_arch0.le (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hD_emb τ).le _))]
        congr 1; simp only [Finset.prod_mul_distrib]; rw [← mul_assoc]; congr 1
        refine Finset.prod_congr rfl fun τ _ ↦ congrArg (· ^ (-(k : ℝ) / 2)) ?_
        dsimp only [A, sh]; field_simp [hc_emb τ]; ring
      have hm_px : ∀ τ, Measurable fun u : ℝ ↦ ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (u + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) :=
        fun τ ↦ by fun_prop
      have hx_int : ∫⁻ x, ‖bergmanDiagArch k (M₂ m) (hilbertXT x l)‖ₑ ∂volume ≤
          ENNReal.ofReal (C_arch * C_x ^ g * (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
            ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) := by
        calc ∫⁻ x, ‖bergmanDiagArch k (M₂ m) (hilbertXT x l)‖ₑ ∂volume
            ≤ ∫⁻ x, ENNReal.ofReal (C_arch * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2)) *
                ∏ τ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (x τ + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) ∂volume := lintegral_mono h_shimizu
          _ = ENNReal.ofReal (C_arch * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2)) *
                ∏ τ, ∫⁻ u : ℝ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (u + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) ∂volume := by
              have hm_prod_x : Measurable fun x : InfinitePlace F → ℝ ↦
                  ∏ τ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (x τ + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) :=
                Finset.measurable_prod _ fun τ _ ↦ (hm_px τ).comp (measurable_pi_apply τ)
              rw [lintegral_const_mul _ hm_prod_x,
                lintegral_pi_prod (fun τ u ↦ ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (u + sh τ) ^ 2) ^ (-(k : ℝ) / 2))) hm_px]
          _ ≤ ENNReal.ofReal (C_arch * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2)) * ∏ τ, ENNReal.ofReal (C_x / (|realEmb τ c_val| * A τ ^ p)) := by
              gcongr with τ _
              have hshift := (MeasureTheory.measurePreserving_add_right (volume : Measure ℝ) (sh τ)).lintegral_comp_emb
                (MeasurableEquiv.addRight (sh τ)).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * u ^ 2) ^ (-(k : ℝ) / 2)))
              have hshift' : (∫⁻ u : ℝ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * (u + sh τ) ^ 2) ^ (-(k : ℝ) / 2)) ∂volume) =
                  ∫⁻ u : ℝ, ENNReal.ofReal ((A τ + (realEmb τ c_val) ^ 2 * u ^ 2) ^ (-(k : ℝ) / 2)) ∂volume := by
                simpa using hshift
              exact hshift'.le.trans (hC_x (hA_pos τ) (hc_emb τ))
          _ = _ := by
              rw [← ENNReal.ofReal_prod_of_nonneg (fun τ _ ↦ div_nonneg hC_x0.le (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (hA_pos τ).le _))),
                ← ENNReal.ofReal_mul (mul_nonneg hC_arch0.le (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hD_emb τ).le _))]; congr 1
              have hfac (τ : InfinitePlace F) : C_x / (|realEmb τ c_val| * A τ ^ p) =
                  C_x * |realEmb τ c_val| ^ (-(k : ℝ)) * (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p) := by
                have hm_eq := congrFun (htoZ_eq m) τ
                have hA_eq : A τ = (realEmb τ c_val) ^ 2 * (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) := by
                  have hsum_eq : realEmb τ (a₀_val + (d₀_val + c_val * ((N₁ : F) * (m : F)))) = realEmb τ c_val * (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) := by
                    simp only [α, map_add, map_mul, hm_eq]; field_simp [hc_emb τ]; ring
                  dsimp only [A]
                  rw [show B l τ ^ 2 = (Real.exp (l τ)) ^ 2 + realEmb τ D / (realEmb τ c_val) ^ 2 from Real.sq_sqrt (by have := hD_emb τ; positivity), hsum_eq]
                  field_simp [hc_emb τ]; ring
                rw [hA_eq, Real.mul_rpow (sq_nonneg _) (by positivity), ← sq_abs (realEmb τ c_val),
                  ← Real.rpow_natCast |realEmb τ c_val| 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat]
                have hpow : |realEmb τ c_val| * |realEmb τ c_val| ^ (2 * p) = |realEmb τ c_val| ^ (k : ℝ) := by
                  calc |realEmb τ c_val| * |realEmb τ c_val| ^ (2 * p)
                      = |realEmb τ c_val| ^ (1 : ℝ) * |realEmb τ c_val| ^ (2 * p) := by rw [Real.rpow_one]
                    _ = |realEmb τ c_val| ^ (k : ℝ) := by
                        rw [← Real.rpow_add (abs_pos.mpr (hc_emb τ))]; congr 1; dsimp [p]; ring
                rw [div_eq_mul_inv, mul_inv, mul_inv,
                  show |realEmb τ c_val|⁻¹ * ((|realEmb τ c_val| ^ (2 * p))⁻¹ *
                      ((B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ p)⁻¹) =
                    (|realEmb τ c_val| * |realEmb τ c_val| ^ (2 * p))⁻¹ *
                      ((B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ p)⁻¹ by ring,
                  hpow, ← Real.rpow_neg (abs_nonneg _), ← Real.rpow_neg (by positivity)]; ring
              simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; ring
      refine (mul_le_mul_of_nonneg_left hx_int bot_le).trans_eq ?_; rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; ring
    · rw [Set.indicator_of_notMem hl]
      simp [Set.indicator_of_notMem (by simpa [Hw, prodIm, hilbertXT, ← Real.exp_sum, ← Real.log_lt_iff_lt_exp (mul_pos hT hCσ), Tlog, S_l] using hl : hilbertXT _ l ∉ Hw)]
  have hCountO : Countable (𝓞 F) := by
    have : Countable F := Function.Injective.countable (Module.Free.chooseBasis ℚ F).equivFun.injective
    exact Function.Injective.countable Subtype.coe_injective
  have hf_meas_l : Measurable fun l : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l)) := by
    have h1 (τ : InfinitePlace F) : Measurable fun l : InfinitePlace F → ℝ ↦ f₀ τ l + f₁ τ l := by dsimp [f₀, f₁]; fun_prop
    exact Measurable.ennreal_ofReal ((Real.measurable_exp.comp (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ).neg).mul
      (Finset.measurable_prod _ fun τ _ ↦ h1 τ))
  have hsum_l : ∑' m : 𝓞 F, ∫⁻ w, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator (fun w ↦ ‖bergmanDiagArch k (M₂ m) w‖ₑ) w ∂volume ≤
      ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) * ∫⁻ l in S_l, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l)) ∂volume := by
    have hmeas_m (m : 𝓞 F) : Measurable fun l : InfinitePlace F → ℝ ↦
        S_l.indicator (fun l ↦ ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g *
          (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
          ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p))) l := by
      have _ (τ : InfinitePlace F) : Measurable fun l : InfinitePlace F → ℝ ↦ (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p) := by
        dsimp [B]; fun_prop
      exact (Measurable.ennreal_ofReal (by fun_prop)).indicator hS_l
    calc ∑' m, _ ≤ ∑' m : 𝓞 F, ∫⁻ l in S_l, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g *
            (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
            ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) ∂volume := tsum_le_tsum hm_xt
      _ = ∫⁻ l in S_l, ∑' m : 𝓞 F, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g *
            (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
            ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) ∂volume := by
          simp_rw [← lintegral_indicator hS_l]; rw [← lintegral_tsum (fun m ↦ (hmeas_m m).aemeasurable)]
          exact lintegral_congr fun l ↦ by by_cases hl : l ∈ S_l <;> simp [hl]
      _ ≤ ∫⁻ l in S_l, ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
            ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l)) ∂volume := by
          refine setLIntegral_mono' hS_l fun l _ ↦ ?_
          have hlat : ∑' m : 𝓞 F, ENNReal.ofReal (∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) ≤
              ENNReal.ofReal (C_lat * ∏ τ, (B l τ ^ (-2 * p) + B l τ ^ (-(2 * p - 1)))) :=
            (tsum_comp_le_tsum_of_injective htoZ_inj _).trans (hC_lat (B l) (hB_pos l) α)
          have hpre_nn : 0 ≤ Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ)) :=
            mul_nonneg (by positivity) (Finset.prod_nonneg fun τ _ ↦ mul_nonneg (Real.rpow_nonneg (hD_emb τ).le _) (Real.rpow_nonneg (abs_nonneg _) _))
          have hsplit (m : 𝓞 F) : ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g *
                (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
                ∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) =
              ENNReal.ofReal (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g * (∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ)))) *
                ENNReal.ofReal (∏ τ, (B l τ ^ 2 + (α τ + (∑ i, (toZ m i : ℝ) • b i) τ) ^ 2) ^ (-p)) := by
            rw [← ENNReal.ofReal_mul hpre_nn]
          simp_rw [hsplit, ENNReal.tsum_mul_left]
          refine (mul_le_mul_of_nonneg_left hlat bot_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul hpre_nn, ← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hB_simp (τ : InfinitePlace F) : (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ)) *
              (B l τ ^ (-2 * p) + B l τ ^ (-(2 * p - 1))) = |realEmb τ c_val| ^ (-1 : ℝ) * (f₀ τ l + f₁ τ l) := by
            let Dτ := realEmb τ D; let cτ := |realEmb τ c_val|; let Xτ := (cτ / Dτ ^ ((1 : ℝ) / 2)) * Real.exp (l τ)
            have hDτ : 0 < Dτ := hD_emb τ; have hcτ : 0 < cτ := abs_pos.mpr (hc_emb τ)
            have hB_eq : B l τ = ((Dτ / cτ ^ 2) * (Xτ ^ 2 + 1)) ^ ((1 : ℝ) / 2) := by
              have hsq : (Dτ ^ ((1 : ℝ) / 2)) ^ 2 = Dτ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hDτ.le]; norm_num
              dsimp [B, Dτ, cτ, Xτ]; rw [← Real.sqrt_eq_rpow]; congr 1
              rw [mul_pow, div_pow, hsq, sq_abs]; field_simp [hDτ.ne', hc_emb τ]; ring
            have hB_pow (r : ℝ) : B l τ ^ (-r) = Dτ ^ (-r / 2) * cτ ^ r * (Xτ ^ 2 + 1) ^ (-r / 2) := by
              rw [hB_eq, ← Real.rpow_mul (by positivity), Real.mul_rpow (by positivity) (by positivity),
                Real.div_rpow hDτ.le (sq_nonneg cτ), ← Real.rpow_natCast cτ 2, ← Real.rpow_mul hcτ.le,
                div_eq_mul_inv, ← Real.rpow_neg hcτ.le, Nat.cast_ofNat,
                show (1 : ℝ) / 2 * -r = -r / 2 by ring, show -(2 * (-r / 2)) = r by ring]
            rw [show (-2 : ℝ) * p = -(2 * p) by ring, hB_pow (2 * p), hB_pow (2 * p - 1)]
            have ht1 : Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-p) * cτ ^ (2 * p)) = cτ ^ (-1 : ℝ) * Dτ ^ ((1 : ℝ) / 2) := by
              calc Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-p) * cτ ^ (2 * p))
                  = (cτ ^ (-(k : ℝ)) * cτ ^ (2 * p)) * (Dτ ^ ((k : ℝ) / 2) * Dτ ^ (-p)) := by ring
                _ = cτ ^ (-1 : ℝ) * Dτ ^ ((1 : ℝ) / 2) := by
                    rw [← Real.rpow_add hcτ, ← Real.rpow_add hDτ,
                      show -(k : ℝ) + 2 * p = -1 by dsimp [p]; ring,
                      show (k : ℝ) / 2 + -p = (1 : ℝ) / 2 by dsimp [p]; ring]
            have ht2 : Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-(p - 1 / 2)) * cτ ^ (2 * p - 1)) = cτ ^ (-1 : ℝ) * (cτ ^ (-1 : ℝ) * Dτ) := by
              calc Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-(p - 1 / 2)) * cτ ^ (2 * p - 1))
                  = (Dτ ^ ((k : ℝ) / 2) * Dτ ^ (-(p - 1 / 2))) * (cτ ^ (-(k : ℝ)) * cτ ^ (2 * p - 1)) := by ring
                _ = Dτ ^ (1 : ℝ) * cτ ^ (-2 : ℝ) := by
                    rw [← Real.rpow_add hDτ, ← Real.rpow_add hcτ]
                    rw [show (k : ℝ) / 2 + -(p - 1 / 2) = 1 by dsimp [p]; ring,
                      show -(k : ℝ) + (2 * p - 1) = -2 by dsimp [p]; ring]
                _ = cτ ^ (-1 : ℝ) * (cτ ^ (-1 : ℝ) * Dτ) := by
                    rw [Real.rpow_one, show (-2 : ℝ) = (-1) + (-1) by norm_num, Real.rpow_add hcτ]; ring
            have h1 : -(2 * p) / 2 = -p := by ring
            have h2 : -(2 * p - 1) / 2 = -(p - 1 / 2) := by ring
            rw [h1, h2]; dsimp [f₀, f₁]; rw [mul_add]
            calc Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-p) * cτ ^ (2 * p) * (Xτ ^ 2 + 1) ^ (-p)) +
                  Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-(p - 1 / 2)) * cτ ^ (2 * p - 1) * (Xτ ^ 2 + 1) ^ (-(p - 1 / 2)))
                = (Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-p) * cτ ^ (2 * p))) * (Xτ ^ 2 + 1) ^ (-p) +
                    (Dτ ^ ((k : ℝ) / 2) * cτ ^ (-(k : ℝ)) * (Dτ ^ (-(p - 1 / 2)) * cτ ^ (2 * p - 1))) * (Xτ ^ 2 + 1) ^ (-(p - 1 / 2)) := by ring
              _ = _ := by rw [ht1, ht2]; ring
          calc (Real.exp (-∑ τ, l τ) * C_arch * C_x ^ g * ∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
                (C_lat * ∏ τ, (B l τ ^ (-2 * p) + B l τ ^ (-(2 * p - 1))))
              = C_pre * Real.exp (-∑ τ, l τ) * ((∏ τ, (realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ))) *
                  ∏ τ, (B l τ ^ (-2 * p) + B l τ ^ (-(2 * p - 1)))) := by dsimp [C_pre]; ring
            _ = C_pre * Real.exp (-∑ τ, l τ) * ∏ τ, ((realEmb τ D) ^ ((k : ℝ) / 2) * |realEmb τ c_val| ^ (-(k : ℝ)) * (B l τ ^ (-2 * p) + B l τ ^ (-(2 * p - 1)))) := by
                rw [← Finset.prod_mul_distrib]
            _ = C_pre * Real.exp (-∑ τ, l τ) * (∏ τ, |realEmb τ c_val| ^ (-1 : ℝ)) * ∏ τ, (f₀ τ l + f₁ τ l) := by
                simp_rw [hB_simp, Finset.prod_mul_distrib]; ring
            _ = _ := by rw [← prod_rpow_eq Finset.univ (fun τ ↦ |realEmb τ c_val|) (fun _ _ ↦ abs_nonneg _) (-1 : ℝ), hc_prod]; ring
      _ = _ := lintegral_const_mul _ hf_meas_l
  exact hsum_l

end Lib.HilbertGalois
