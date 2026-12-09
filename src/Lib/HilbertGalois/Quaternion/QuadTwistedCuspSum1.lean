module

public import Lib.HilbertGalois.Quaternion.GL2CuspCoords
public import Lib.HilbertGalois.Quaternion.QuadTwistedCuspSumAux
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.QuadTwistedCuspDiag
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Twisted Shimizu Lemma 5: `m`-sum, `x`-integral, and `r`-box integral

Reindexes the `m : 𝓞 F₀` sum by a balancing unit `η ∈ (𝓞 F₀)ˣ_+`, sums over `m` via
`qtc_m_sum_at_l_le`, and changes variables `(l_{s τ}, l_{σ s τ}) ↦ (s_τ, y_τ)`
via `measurePreserving_pairSRToInfPlace` to integrate out `y_τ ∈ [-2 Mρ, 2 Mρ]`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)] [NumberField.IsTotallyReal F]

/-- **Twisted Shimizu Lemma 5 (Part 1)**: `m`-sum (unit-balanced via `η ∈ (𝓞 F₀)ˣ_+`),
`x`-integral, and `r`-box integral, reducing to the `s`-integral over `{log(T Cσ)/2 < ∑ s_τ}`. -/
lemma lintegral_quadTwisted_shimizu_m_sum_le
    (h2 : Module.finrank F (quadExtField F d) = 2)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (k N₁ : ℕ) (hk : 3 ≤ k) (hN₁ : 0 < N₁)
    {T Cσ Mρ : ℝ} (hT : 0 < T) (hCσ : 0 < Cσ) (hMρ : 0 ≤ Mρ)
    {D : quadExtField F d} (hD_pos : NumberField.IsTotallyPositive D) :
    ∃ C_pre : ℝ, 0 < C_pre ∧
      ∀ (c_val : quadExtField F d) (_hc0 : c_val ≠ 0) (a₀_val d₀_val : quadExtField F d)
        (M₂ : 𝓞 (quadExtField F d) → GL (Fin 2) (quadExtField F d))
        (_hM₂_pos : ∀ m, M₂ m ∈ GL2Plus (quadExtField F d))
        (_hM₂_det : ∀ m, ((M₂ m).det : quadExtField F d) = D)
        (_hM₂_10 : ∀ m, (M₂ m).1 1 0 = c_val) (_hM₂_11 : ∀ m, (M₂ m).1 1 1 = d₀_val)
        (_hM₂_00 : ∀ m, (M₂ m).1 0 0 = a₀_val + c_val * ((N₁ : quadExtField F d) * (m : quadExtField F d))),
        let F₀ := quadExtField F d
        let g₀ := Fintype.card (InfinitePlace F₀)
        let p : ℝ := ((k : ℝ) - 1) / 2
        let R : ℝ := |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g₀ : ℝ))
        let f₀ (w : InfinitePlace F₀) (s : InfinitePlace F → ℝ) : ℝ :=
          (realEmb w D) ^ ((1 : ℝ) / 2) *
            (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) *
              Real.exp (s (w.comap (algebraMap F F₀)))) ^ 2 + 1) ^ (-p)
        let f₁ (w : InfinitePlace F₀) (s : InfinitePlace F → ℝ) : ℝ :=
          R⁻¹ * realEmb w D *
            (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) *
              Real.exp (s (w.comap (algebraMap F F₀)))) ^ 2 + 1) ^ (-(p - 1 / 2))
        ∑' m : 𝓞 F₀,
          ∫⁻ w : HilbertHalfSpace F₀,
            {w : HilbertHalfSpace F₀ |
              T * Cσ < prodIm w ∧
              ∀ τ : InfinitePlace F,
                |(Real.log (w (quadSigmaInfPlace F d (quadPlaceSection F d τ))).im -
                  Real.log (w (quadPlaceSection F d τ)).im) / 2| ≤ Mρ}.indicator
              (fun w ↦ ‖quadTwistedArch F k (M₂ m) w‖ₑ) w ∂volume ≤
          ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
            ∫⁻ s in {s : InfinitePlace F → ℝ | Real.log (T * Cσ) / 2 < ∑ τ, s τ},
              ENNReal.ofReal (Real.exp (-2 * ∑ τ, s τ) * ∏ w : InfinitePlace F₀, (f₀ w s + f₁ w s)) ∂volume := by
  let F₀ := quadExtField F d; let σ_inf := quadSigmaInfPlace F d; let s_sec := quadPlaceSection F d
  let ePair := quadPlacePairEquiv F h2 hσ; let g := Fintype.card (InfinitePlace F); let g₀ := Fintype.card (InfinitePlace F₀)
  obtain ⟨b, toZ, htoZ_inj, htoZ_eq⟩ := exists_intBasisReal (F := F₀) N₁ hN₁
  obtain ⟨C_lat, hC_lat0, hC_lat⟩ := tsum_lattice_rpow_le b (p := (k : ℝ) / 2) (by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk])
  obtain ⟨c_bal₀, hc_bal₀_pos, _, hfund₀⟩ := exists_totallyPositiveUnit_compact_fundDomain (F := F₀)
  let δ_ρ : ℝ := Real.exp (-2 * Mρ); have hδ_ρ : 0 < δ_ρ := Real.exp_pos _
  let C_arch : ℝ := (((k : ℝ) - 1) / (4 * Real.pi)) ^ g₀ * 2 ^ (k * g₀)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  have hC_arch0 : 0 < C_arch := by dsimp [C_arch]; positivity
  let C_x' : ℝ := Real.pi * max (δ_ρ ^ (-(1 / 2 : ℝ))) (δ_ρ⁻¹ * c_bal₀⁻¹)
  let C_pre : ℝ := C_arch * C_lat * C_x' ^ g₀ * (4 * Mρ + 1) ^ g
  refine ⟨C_pre, by positivity, fun c_val hc0 a₀_val d₀_val M₂ hM₂_pos hM₂_det hM₂_10 hM₂_11 hM₂_00 ↦ ?_⟩
  intro F₀' g₀' p R f₀ f₁
  change _ ≤ ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
    ∫⁻ s in {s : InfinitePlace F → ℝ | Real.log (T * Cσ) / 2 < ∑ τ, s τ},
      ENNReal.ofReal (Real.exp (-2 * ∑ τ, s τ) * ∏ w : InfinitePlace F₀, (f₀ w s + f₁ w s)) ∂volume
  have hD_emb (w : InfinitePlace F₀) : 0 < realEmb w D := NumberField.isTotallyPositive_iff.mp hD_pos w (NumberField.IsTotallyReal.isReal w)
  have hc_emb (w : InfinitePlace F₀) : realEmb w c_val ≠ 0 := (map_ne_zero (realEmb w)).mpr hc0
  have hc_prod : ∏ w : InfinitePlace F₀, |realEmb w c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  have hc_norm_pos : 0 < |(Algebra.norm ℚ c_val : ℝ)| := by rw [← hc_prod]; exact Finset.prod_pos fun w _ ↦ abs_pos.mpr (hc_emb w)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hc_norm_pos _
  have hy_prod : ∏ w : InfinitePlace F₀, (|realEmb w c_val| / R) = 1 := by
    rw [Finset.prod_div_distrib, hc_prod, Finset.prod_const, Finset.card_univ, ← Real.rpow_natCast R g₀,
      ← Real.rpow_mul hc_norm_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), Real.rpow_one, div_self hc_norm_pos.ne']
  obtain ⟨η, hη_tp, hη_box⟩ := hfund₀ (fun w ↦ |realEmb w c_val| / R) (fun w ↦ div_pos (abs_pos.mpr (hc_emb w)) hR_pos) hy_prod
  let c_bal_val : F₀ := ((η : 𝓞 F₀) : F₀) * c_val
  have hη_pos (w : InfinitePlace F₀) : 0 < realEmb w ((η : 𝓞 F₀) : F₀) :=
    NumberField.isTotallyPositive_iff.mp (NumberField.mem_totallyPositiveIntegerUnits.mp hη_tp) w (NumberField.IsTotallyReal.isReal w)
  have hc_bal_inv (w : InfinitePlace F₀) : |realEmb w c_bal_val|⁻¹ ≤ c_bal₀⁻¹ * R⁻¹ := by
    have h1 := (hη_box w).1; rw [mul_div_assoc', le_div_iff₀ hR_pos] at h1
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc_bal₀_pos hR_pos) (by simpa [c_bal_val, map_mul, abs_mul, abs_of_pos (hη_pos w)] using h1)
  have hc_bal_emb (w : InfinitePlace F₀) : realEmb w c_bal_val ≠ 0 := by have := (hη_pos w).ne'; simp [c_bal_val, map_mul, this, hc_emb w]
  let eMul : 𝓞 F₀ ≃ 𝓞 F₀ :=
    { toFun := fun m ↦ (η : 𝓞 F₀) * m, invFun := fun m ↦ ((η⁻¹ : (𝓞 F₀)ˣ) : 𝓞 F₀) * m
      left_inv := fun m ↦ by dsimp; rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun m ↦ by dsimp; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  let Hw : Set (HilbertHalfSpace F₀) := {w | T * Cσ < prodIm w ∧
    ∀ τ : InfinitePlace F, |(Real.log (w (σ_inf (s_sec τ))).im - Real.log (w (s_sec τ)).im) / 2| ≤ Mρ}
  have hHw : MeasurableSet Hw := by
    rw [show Hw = {w : HilbertHalfSpace F₀ | T * Cσ < prodIm w} ∩
        ⋂ τ : InfinitePlace F, {w | |(Real.log (w (σ_inf (s_sec τ))).im - Real.log (w (s_sec τ)).im) / 2| ≤ Mρ} by ext w; simp [Hw]]
    refine (measurableSet_lt measurable_const (by unfold prodIm; fun_prop)).inter (MeasurableSet.iInter fun τ ↦ ?_)
    have _ (u : InfinitePlace F₀) : Continuous fun w : HilbertHalfSpace F₀ ↦ (w u).im := UpperHalfPlane.continuous_im.comp (continuous_apply u)
    exact measurableSet_le (by fun_prop) measurable_const
  let S_l : Set (InfinitePlace F₀ → ℝ) := {l | Real.log (T * Cσ) < ∑ w, l w ∧ ∀ τ : InfinitePlace F, |(l (σ_inf (s_sec τ)) - l (s_sec τ)) / 2| ≤ Mρ}
  have hS_l : MeasurableSet S_l := by
    rw [show S_l = {l : InfinitePlace F₀ → ℝ | Real.log (T * Cσ) < ∑ w, l w} ∩
        ⋂ τ : InfinitePlace F, {l | |(l (σ_inf (s_sec τ)) - l (s_sec τ)) / 2| ≤ Mρ} by ext l; simp [S_l]]
    exact (measurableSet_lt measurable_const (Finset.measurable_sum _ fun w _ ↦ measurable_pi_apply w)).inter
      (MeasurableSet.iInter fun τ ↦ measurableSet_le (by fun_prop) measurable_const)
  have hxt_cont : Continuous fun q : (InfinitePlace F₀ → ℝ) × (InfinitePlace F₀ → ℝ) ↦ hilbertXT q.1 q.2 :=
    continuous_pi fun w ↦ UpperHalfPlane.isOpenEmbedding_coe.continuous_iff.mpr <| by
      rw [show (UpperHalfPlane.coe ∘ fun q : (InfinitePlace F₀ → ℝ) × (InfinitePlace F₀ → ℝ) ↦ hilbertXT q.1 q.2 w) =
          fun q ↦ (q.1 w : ℂ) + Complex.I * (Real.exp (q.2 w) : ℂ) from funext fun q ↦ Complex.ext (by simp [hilbertXT]) (by simp [hilbertXT, -Complex.ofReal_exp])]
      fun_prop
  have hmem_iff (x l : InfinitePlace F₀ → ℝ) : hilbertXT x l ∈ Hw ↔ l ∈ S_l := by
    simp [Hw, S_l, prodIm, hilbertXT, ← Real.exp_sum, ← Real.log_lt_iff_lt_exp (mul_pos hT hCσ)]
  let g_mxl (m : 𝓞 F₀) (q : (InfinitePlace F₀ → ℝ) × (InfinitePlace F₀ → ℝ)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-∑ w, q.2 w) * C_arch *
    ∏ w, (realEmb w D) ^ ((k : ℝ) / 2) * (δ_ρ * (realEmb w c_bal_val) ^ 2) ^ (-(k : ℝ) / 2) *
      (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ q.2 w (q.1 w) ^ 2 +
        (-(realEmb w c_val / realEmb w c_bal_val) * (q.1 (σ_inf w) - realEmb w a₀_val / realEmb w c_val) + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ^ (-(k : ℝ) / 2))
  have hm_xt (m : 𝓞 F₀) : ∫⁻ w, Hw.indicator (fun w ↦ ‖quadTwistedArch F k (M₂ (eMul m)) w‖ₑ) w ∂volume ≤
      ∫⁻ l in S_l, ∫⁻ x : InfinitePlace F₀ → ℝ, g_mxl m (x, l) ∂volume ∂volume := by
    have hprod_meas : AEMeasurable (fun q : (InfinitePlace F₀ → ℝ) × (InfinitePlace F₀ → ℝ) ↦ ENNReal.ofReal (Real.exp (-∑ w, q.2 w)) *
          Hw.indicator (fun z ↦ ‖quadTwistedArch F k (M₂ (eMul m)) z‖ₑ) (hilbertXT q.1 q.2)) (volume.prod volume) :=
      ((Measurable.ennreal_ofReal (Real.measurable_exp.comp (Finset.measurable_sum _ fun w _ ↦ (measurable_pi_apply w).comp measurable_snd).neg)).mul
        (((continuous_quadTwistedArch F k (M₂ (eMul m))).measurable.eNorm.indicator hHw).comp hxt_cont.measurable)).aemeasurable
    rw [lintegral_hilbertHalfSpace_xt ((continuous_quadTwistedArch F k (M₂ (eMul m))).measurable.eNorm.indicator hHw),
      lintegral_prod_symm _ hprod_meas, ← lintegral_indicator hS_l]
    refine lintegral_mono fun l ↦ ?_
    by_cases hl : l ∈ S_l
    · rw [Set.indicator_of_mem hl]
      have hl_exp (w : InfinitePlace F₀) : δ_ρ ≤ Real.exp (l (σ_inf w) - l w) ∧ δ_ρ ≤ Real.exp (l w - l (σ_inf w)) := by
        obtain ⟨p0, hp0⟩ := ePair.surjective w; rw [← hp0]
        have hbd : |l (σ_inf (ePair p0)) - l (ePair p0)| ≤ 2 * Mρ := by
          dsimp only [ePair]; rcases p0 with τ | τ
          · have hτ := hl.2 τ; rw [quadPlacePairEquiv_inl]
            change |l (σ_inf (s_sec τ)) - l (s_sec τ)| ≤ 2 * Mρ; rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hτ; linarith
          · have hτ := hl.2 τ; rw [quadPlacePairEquiv_inr]
            change |l (σ_inf (σ_inf (s_sec τ))) - l (σ_inf (s_sec τ))| ≤ 2 * Mρ
            dsimp only [σ_inf, s_sec]; rw [quadSigmaInfPlace_involutive F hσ, abs_sub_comm]
            rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)] at hτ; linarith
        exact ⟨Real.exp_le_exp.mpr (by linarith [(abs_le.mp hbd).1]), Real.exp_le_exp.mpr (by linarith [(abs_le.mp hbd).2])⟩
      have hmeas_x : Measurable fun x : InfinitePlace F₀ → ℝ ↦ ‖quadTwistedArch F k (M₂ (eMul m)) (hilbertXT x l)‖ₑ :=
        ((continuous_quadTwistedArch F k (M₂ (eMul m))).comp (hxt_cont.comp (continuous_id.prodMk continuous_const))).measurable.eNorm
      simp_rw [Set.indicator_of_mem ((hmem_iff _ l).mpr hl), lintegral_const_mul _ hmeas_x]
      rw [← lintegral_const_mul _ hmeas_x]; refine lintegral_mono fun x ↦ ?_
      have hsh := quadTwistedArch_shimizu_le F hk (hM₂_pos (eMul m)) (by rw [hM₂_10]; exact hc0) x l
      rw [hM₂_det, hM₂_10, hM₂_11, hM₂_00] at hsh
      refine (mul_le_mul_of_nonneg_left hsh bot_le).trans ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ENNReal.ofReal_le_ofReal ?_
      dsimp only [g_mxl, C_arch, g₀, F₀]; rw [← mul_assoc (Real.exp (-∑ w, l w))]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun w _ ↦ mul_nonneg (Real.rpow_nonneg (hD_emb w).le _) (Real.rpow_nonneg (by have := hD_emb w; positivity) _))
        fun w _ ↦ by
          rw [mul_assoc ((realEmb w D) ^ ((k : ℝ) / 2))]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (hD_emb w).le _)
          let αw := -(realEmb w c_val / realEmb w c_bal_val) * (x (σ_inf w) - realEmb w a₀_val / realEmb w c_val)
          have hB2 : qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 = qtcA σ_inf c_val d₀_val D δ_ρ l w (x w) / (δ_ρ * (realEmb w c_bal_val) ^ 2) := by
            have := hD_emb w; have := hc_bal_emb w; exact Real.sq_sqrt (by dsimp [qtcA, qtcA₀]; positivity)
          have hsq_eq : (realEmb w c_bal_val) ^ 2 * (αw + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2 =
              (realEmb w c_val) ^ 2 * (x (σ_inf w) - realEmb w (a₀_val + c_val * ((N₁ : F₀) * ((eMul m : 𝓞 F₀) : F₀))) / realEmb w c_val) ^ 2 := by
            rw [← congrFun (htoZ_eq m) w, show ((eMul m : 𝓞 F₀) : F₀) = ((η : 𝓞 F₀) : F₀) * (m : F₀) by simp [eMul]]
            dsimp [αw, c_bal_val]; simp only [map_add, map_mul, map_natCast]
            field_simp [hc_emb w, (hη_pos w).ne', mul_ne_zero (hη_pos w).ne' (hc_emb w)]; ring
          have h1 : δ_ρ * (realEmb w c_val) ^ 2 * (x w + realEmb w d₀_val / realEmb w c_val) ^ 2 ≤
              (realEmb w c_val) ^ 2 * Real.exp (l (σ_inf w) - l w) * (x w + realEmb w d₀_val / realEmb w c_val) ^ 2 := by
            nlinarith [(hl_exp w).1, sq_nonneg (realEmb w c_val * (x w + realEmb w d₀_val / realEmb w c_val))]
          have h2' : δ_ρ * ((realEmb w c_bal_val) ^ 2 * (αw + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ≤
              (realEmb w c_val) ^ 2 * Real.exp (l w - l (σ_inf w)) *
                (x (σ_inf w) - realEmb w (a₀_val + c_val * ((N₁ : F₀) * ((eMul m : 𝓞 F₀) : F₀))) / realEmb w c_val) ^ 2 := by
            rw [hsq_eq]; nlinarith [(hl_exp w).2, sq_nonneg (realEmb w c_val * (x (σ_inf w) -
              realEmb w (a₀_val + c_val * ((N₁ : F₀) * ((eMul m : 𝓞 F₀) : F₀))) / realEmb w c_val))]
          have hBsq : (δ_ρ * (realEmb w c_bal_val) ^ 2) * (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 + (αw + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) ≤
              (realEmb w c_val) ^ 2 * Real.exp (l w + l (quadSigmaInfPlace F d w)) + 2 * realEmb w D + (realEmb w c_val) ^ 2 * Real.exp (l (quadSigmaInfPlace F d w) - l w) * (x w + realEmb w d₀_val / realEmb w c_val) ^ 2 + (realEmb w c_val) ^ 2 * Real.exp (l w - l (quadSigmaInfPlace F d w)) * (x (quadSigmaInfPlace F d w) - realEmb w (a₀_val + c_val * ((N₁ : F₀) * ((eMul m : 𝓞 F₀) : F₀))) / realEmb w c_val) ^ 2 := by
            rw [← mul_assoc] at h2'; rw [mul_add, hB2, mul_div_cancel₀ _ (by have := hc_bal_emb w; positivity)]; dsimp [qtcA, qtcA₀, σ_inf] at *; linarith
          have hposL : 0 < (δ_ρ * (realEmb w c_bal_val) ^ 2) * (qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ l w (x w) ^ 2 + (αw + (∑ i, (toZ m i : ℝ) • b i) w) ^ 2) := by
            have := hD_emb w; have := hc_bal_emb w; dsimp [qtcB, qtcA, qtcA₀]
            exact mul_pos (by positivity) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (Real.sqrt_pos.mpr (by positivity))) (sq_nonneg _))
          exact (Real.rpow_le_rpow_of_nonpos hposL hBsq (by linarith : (-((k : ℝ)) / 2) ≤ 0)).trans_eq (Real.mul_rpow (by positivity) (by positivity))) (by positivity)
    · rw [Set.indicator_of_notMem hl]; have hn (x : InfinitePlace F₀ → ℝ) : hilbertXT x l ∉ Hw := (hmem_iff x l).not.mpr hl; simp_rw [Set.indicator_of_notMem (hn _)]; simp
  have hCountO : Countable (𝓞 F₀) := Function.Injective.countable ((Module.Free.chooseBasis ℚ F₀).equivFun.injective.comp Subtype.coe_injective)
  let F_l : (InfinitePlace F₀ → ℝ) → ℝ≥0∞ := fun l ↦ ENNReal.ofReal (Real.exp (-∑ w, l w) * ∏ w : InfinitePlace F₀,
    ((realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) +
      R⁻¹ * realEmb w D * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2))))
  have hF_l_meas : Measurable F_l := by
    have _ (w : InfinitePlace F₀) : Measurable fun l : InfinitePlace F₀ → ℝ ↦
        (realEmb w D) ^ ((1 : ℝ) / 2) * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-p) +
          R⁻¹ * realEmb w D * (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp ((l w + l (σ_inf w)) / 2)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by fun_prop
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hmeas_g (m : 𝓞 F₀) : Measurable (g_mxl m) := by
    have _ (w : InfinitePlace F₀) : Measurable fun q : (InfinitePlace F₀ → ℝ) × (InfinitePlace F₀ → ℝ) ↦ qtcB σ_inf c_val d₀_val D c_bal_val δ_ρ q.2 w (q.1 w) := by
      dsimp [qtcB, qtcA, qtcA₀]; fun_prop
    dsimp [g_mxl]; exact Measurable.ennreal_ofReal (by fun_prop)
  have hmeas_l (m : 𝓞 F₀) : Measurable (S_l.indicator fun l ↦ ∫⁻ x, g_mxl m (x, l) ∂volume) :=
    Measurable.indicator (Measurable.lintegral_prod_left' (hmeas_g m)) hS_l
  have hsum_l : ∑' m : 𝓞 F₀, ∫⁻ w, Hw.indicator (fun w ↦ ‖quadTwistedArch F k (M₂ (eMul m)) w‖ₑ) w ∂volume ≤
      ENNReal.ofReal (C_arch * C_lat * C_x' ^ g₀ * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) * ∫⁻ l in S_l, F_l l ∂volume := by
    calc ∑' m : 𝓞 F₀, ∫⁻ w, Hw.indicator (fun w ↦ ‖quadTwistedArch F k (M₂ (eMul m)) w‖ₑ) w ∂volume
        ≤ ∑' m : 𝓞 F₀, ∫⁻ l in S_l, ∫⁻ x : InfinitePlace F₀ → ℝ, g_mxl m (x, l) ∂volume ∂volume := tsum_le_tsum hm_xt
      _ = ∫⁻ l in S_l, ∑' m : 𝓞 F₀, ∫⁻ x : InfinitePlace F₀ → ℝ, g_mxl m (x, l) ∂volume ∂volume := by
          simp_rw [← lintegral_indicator hS_l]; rw [← lintegral_tsum (fun m ↦ (hmeas_l m).aemeasurable)]
          exact lintegral_congr fun l ↦ by by_cases hl : l ∈ S_l <;> simp [hl]
      _ ≤ ∫⁻ l in S_l, ENNReal.ofReal (C_arch * C_lat * C_x' ^ g₀ * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) * F_l l ∂volume :=
          setLIntegral_mono' hS_l fun l _ ↦ qtc_m_sum_at_l_le σ_inf k hk hC_arch0 hC_lat0 hδ_ρ hc_bal₀_pos b toZ htoZ_inj
            (fun B hB α ↦ by simpa only [neg_div] using hC_lat B hB α) rfl rfl rfl hc0 hD_emb hc_bal_emb hc_bal_inv l
      _ = _ := lintegral_const_mul _ hF_l_meas
  rw [(eMul.tsum_eq _).symm]; refine hsum_l.trans ?_
  have hmp_sr := measurePreserving_pairSRToInfPlace F h2 hσ
  have hpair_avg (s y : InfinitePlace F → ℝ) (w : InfinitePlace F₀) :
      (pairSRToInfPlace F h2 hσ (s, y) w + pairSRToInfPlace F h2 hσ (s, y) (σ_inf w)) / 2 = s (w.comap (algebraMap F F₀)) := by
    obtain ⟨p0, hp0⟩ := ePair.surjective w; rcases p0 with τ | τ
    · rw [← hp0, quadPlacePairEquiv_inl, comap_quadPlaceSection, pairSRToInfPlace_section, pairSRToInfPlace_sigma_section]; ring
    · rw [← hp0, quadPlacePairEquiv_inr, comap_quadSigmaInfPlace, comap_quadPlaceSection]
      dsimp only [σ_inf]; rw [quadSigmaInfPlace_involutive F hσ, pairSRToInfPlace_section, pairSRToInfPlace_sigma_section]; ring
  have hpair_sum (s y : InfinitePlace F → ℝ) : ∑ w : InfinitePlace F₀, pairSRToInfPlace F h2 hσ (s, y) w = 2 * ∑ τ : InfinitePlace F, s τ := by
    rw [← ePair.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun τ _ ↦ by rw [quadPlacePairEquiv_inl, quadPlacePairEquiv_inr, pairSRToInfPlace_section, pairSRToInfPlace_sigma_section]; ring
  have hpair_mem (s y : InfinitePlace F → ℝ) :
      pairSRToInfPlace F h2 hσ (s, y) ∈ S_l ↔ Real.log (T * Cσ) / 2 < ∑ τ, s τ ∧ ∀ τ, y τ ∈ Set.Icc (-2 * Mρ) (2 * Mρ) := by
    dsimp only [S_l]; rw [Set.mem_ofPred_eq, hpair_sum]; dsimp [σ_inf, s_sec]
    simp_rw [pairSRToInfPlace_section, pairSRToInfPlace_sigma_section]; simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2'⟩
    · refine ⟨by linarith, fun τ ↦ ?_⟩
      have := h2' τ; rw [show ((s τ + y τ / 2) - (s τ - y τ / 2)) / 2 = y τ / 2 by ring, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos, abs_le] at this; exact ⟨by linarith, by linarith⟩
    · refine ⟨by linarith, fun τ ↦ ?_⟩
      rw [show ((s τ + y τ / 2) - (s τ - y τ / 2)) / 2 = y τ / 2 by ring, abs_div,
        abs_of_pos (two_pos : (0 : ℝ) < 2), div_le_iff₀ two_pos, abs_le]; exact ⟨by linarith [(h2' τ).1], by linarith [(h2' τ).2]⟩
  let S_s : Set (InfinitePlace F → ℝ) := {s | Real.log (T * Cσ) / 2 < ∑ τ, s τ}
  let B_y : Set (InfinitePlace F → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-2 * Mρ) (2 * Mρ)
  have hS_s : MeasurableSet S_s := measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ)
  have hB_y : MeasurableSet B_y := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  let G_s (s : InfinitePlace F → ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-2 * ∑ τ, s τ) * ∏ w : InfinitePlace F₀, (f₀ w s + f₁ w s))
  have hG_s_meas : Measurable G_s := by
    have hm0 (w : InfinitePlace F₀) : Measurable fun s : InfinitePlace F → ℝ ↦
        (((|realEmb w c_val| / (realEmb w D) ^ ((1 : ℝ) / 2)) * Real.exp (s (w.comap (algebraMap F F₀)))) ^ 2 + 1) :=
      ((measurable_const.mul (Real.measurable_exp.comp (measurable_pi_apply _))).pow_const 2).add measurable_const
    have _ (w : InfinitePlace F₀) : Measurable fun s : InfinitePlace F → ℝ ↦ f₀ w s + f₁ w s :=
      (measurable_const.mul ((hm0 w).pow_const _)).add (measurable_const.mul ((hm0 w).pow_const _))
    exact Measurable.ennreal_ofReal (by fun_prop)
  have hsr_eq : (∫⁻ l in S_l, F_l l ∂volume) = volume B_y * ∫⁻ s in S_s, G_s s ∂volume := by
    rw [← lintegral_indicator hS_l, ← hmp_sr.lintegral_comp (hF_l_meas.indicator hS_l), Measure.volume_eq_prod]
    refine (lintegral_prod (fun p ↦ S_l.indicator F_l (pairSRToInfPlace F h2 hσ p))
      ((hF_l_meas.indicator hS_l).comp hmp_sr.measurable).aemeasurable).trans ?_
    have hinner (s : InfinitePlace F → ℝ) : (∫⁻ y : InfinitePlace F → ℝ, S_l.indicator F_l (pairSRToInfPlace F h2 hσ (s, y)) ∂volume) =
        volume B_y * S_s.indicator G_s s := by
      by_cases hs : s ∈ S_s
      · rw [Set.indicator_of_mem hs, mul_comm (volume B_y), ← setLIntegral_const]
        have heq_y (y : InfinitePlace F → ℝ) : S_l.indicator F_l (pairSRToInfPlace F h2 hσ (s, y)) = B_y.indicator (fun _ ↦ G_s s) y := by
          by_cases hy : y ∈ B_y
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem ((hpair_mem s y).mpr ⟨hs, fun τ ↦ hy τ (Set.mem_univ _)⟩)]
            dsimp only [F_l, G_s, f₀, f₁, F₀, F₀']; congr 2
            · rw [hpair_sum]; ring_nf
            · refine Finset.prod_congr rfl fun w _ ↦ ?_; rw [hpair_avg]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (fun hmem ↦ hy fun τ _ ↦ ((hpair_mem s y).mp hmem).2 τ)]
        simp_rw [heq_y, lintegral_indicator hB_y]
      · rw [Set.indicator_of_notMem hs, mul_zero]
        have h0 (y : InfinitePlace F → ℝ) : S_l.indicator F_l (pairSRToInfPlace F h2 hσ (s, y)) = 0 :=
          Set.indicator_of_notMem (fun hmem ↦ hs ((hpair_mem s y).mp hmem).1) F_l
        simp [h0]
    simp_rw [hinner, lintegral_const_mul _ (hG_s_meas.indicator hS_s), lintegral_indicator hS_s]
  have hBy_le : volume B_y ≤ ENNReal.ofReal ((4 * Mρ + 1) ^ g) := by
    rw [show (volume : Measure (InfinitePlace F → ℝ)) B_y = ∏ _τ : InfinitePlace F, volume (Set.Icc (-2 * Mρ) (2 * Mρ)) by
        change (Measure.pi fun _ ↦ volume) (Set.pi Set.univ fun _ ↦ Set.Icc (-2 * Mρ) (2 * Mρ)) = _; rw [Measure.pi_pi],
      Finset.prod_const, Finset.card_univ, Real.volume_Icc, show 2 * Mρ - -2 * Mρ = 4 * Mρ by ring, ← ENNReal.ofReal_pow (by linarith)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by linarith) (by linarith) g)
  rw [hsr_eq, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hBy_le bot_le).trans_eq ?_) bot_le
  rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp [C_pre]; ring

lemma lintegral_exp_neg_abs_le_QTCS {ε : ℝ} (hε0 : 0 < ε) :
    ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp (-ε * |u|)) ≤ ENNReal.ofReal (2 / ε) := by
  refine lintegral_Ioc_bound (Measurable.ennreal_ofReal (by fun_prop)) fun N ↦ ?_
  have hint (c a b : ℝ) (hab : a ≤ b) : ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (Real.exp (c * u)) = ENNReal.ofReal (∫ u in a..b, Real.exp (c * u)) := by
    rw [intervalIntegral.integral_of_le hab]
    exact (ofReal_integral_eq_lintegral_ofReal (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
  have hL : ∫⁻ u in Set.Ioc (-(N : ℝ)) 0, ENNReal.ofReal (Real.exp (ε * u)) ≤ ENNReal.ofReal (1 / ε) := by
    rw [hint ε (-(N : ℝ)) 0 (by linarith)]; apply ENNReal.ofReal_le_ofReal
    have hm := intervalIntegral.mul_integral_comp_mul_left ε (a := -(N : ℝ)) (b := 0) (f := Real.exp); rw [integral_exp, mul_zero, Real.exp_zero] at hm
    rw [show ∫ x in (-(N : ℝ))..0, Real.exp (ε * x) = (1 - Real.exp (ε * -(N : ℝ))) / ε from eq_div_of_mul_eq hε0.ne' (by linarith [hm])]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (ε * -(N : ℝ))]) hε0.le
  have hR : ∫⁻ u in Set.Ioc 0 (N : ℝ), ENNReal.ofReal (Real.exp (-ε * u)) ≤ ENNReal.ofReal (1 / ε) := by
    rw [hint (-ε) 0 (N : ℝ) (by positivity)]; apply ENNReal.ofReal_le_ofReal
    have hm := intervalIntegral.mul_integral_comp_mul_left (-ε) (a := 0) (b := (N : ℝ)) (f := Real.exp); rw [integral_exp, mul_zero, Real.exp_zero] at hm
    rw [show ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-ε * x) = (1 - Real.exp (-ε * (N : ℝ))) / ε from
      eq_div_of_mul_eq hε0.ne' (by linarith [show (-ε) * ∫ x in (0 : ℝ)..(N : ℝ), Real.exp (-ε * x) = Real.exp (-ε * (N : ℝ)) - 1 by simpa [neg_mul] using hm])]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-ε * (N : ℝ))]) hε0.le
  calc ∫⁻ u in Set.Ioc (-(N : ℝ)) N, ENNReal.ofReal (Real.exp (-ε * |u|))
      = (∫⁻ u in Set.Ioc (-(N : ℝ)) 0, ENNReal.ofReal (Real.exp (ε * u))) + (∫⁻ u in Set.Ioc 0 (N : ℝ), ENNReal.ofReal (Real.exp (-ε * u))) := by
        rw [← Set.Ioc_union_Ioc_eq_Ioc (by linarith : -(N : ℝ) ≤ 0) (by positivity), lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le (le_refl 0))]
        congr 1
        · refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_; rw [abs_of_nonpos hu.2]; ring_nf
        · refine setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_; rw [abs_of_pos hu.1]
    _ ≤ ENNReal.ofReal (1 / ε) + ENNReal.ofReal (1 / ε) := add_le_add hL hR
    _ = ENNReal.ofReal (2 / ε) := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma quadTwisted_norm_ge {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyReal K]
    {N₀ : ℕ} (hN₀ : N₀ ≠ 0) {c_val : K} (hc0 : c_val ≠ 0) (hc_int : IsIntegral ℤ ((N₀ : K) * c_val)) :
    ((N₀ : ℝ) ^ Fintype.card (InfinitePlace K))⁻¹ ≤ |(Algebra.norm ℚ c_val : ℝ)| := by
  let g₀ := Fintype.card (InfinitePlace K); let c' : 𝓞 K := ⟨(N₀ : K) * c_val, hc_int⟩
  have hfinrank : Module.finrank ℚ K = g₀ := by
    dsimp only [g₀]; rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hc'_ne : c' ≠ 0 := fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hN₀) hc0 (congrArg Subtype.val h0)
  have hn_ne : Algebra.norm ℤ c' ≠ 0 := fun h0 ↦ hc'_ne (Subtype.ext ((Algebra.norm_eq_zero_iff (S := K) (R := ℚ)).mp (by
    have hq : Algebra.norm ℚ (c' : K) = ((Algebra.norm ℤ c' : ℤ) : ℚ) := (Algebra.coe_norm_int c').symm; rw [h0, Int.cast_zero] at hq; exact hq)))
  have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ ((N₀ : K) * c_val) : ℝ)| := by
    rw [show (N₀ : K) * c_val = (c' : K) from rfl, ← Algebra.coe_norm_int c', Rat.cast_intCast, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn_ne
  have h2' : |(Algebra.norm ℚ ((N₀ : K) * c_val) : ℝ)| = (N₀ : ℝ) ^ g₀ * |(Algebra.norm ℚ c_val : ℝ)| := by
    rw [show (N₀ : K) * c_val = algebraMap ℚ K (N₀ : ℚ) * c_val by norm_cast, map_mul, Algebra.norm_algebraMap, hfinrank]
    push_cast; rw [abs_mul, abs_of_pos (by positivity)]
  calc ((N₀ : ℝ) ^ g₀)⁻¹ = ((N₀ : ℝ) ^ g₀)⁻¹ * 1 := by ring
    _ ≤ ((N₀ : ℝ) ^ g₀)⁻¹ * ((N₀ : ℝ) ^ g₀ * |(Algebra.norm ℚ c_val : ℝ)|) := by gcongr; linarith
    _ = |(Algebra.norm ℚ c_val : ℝ)| := by field_simp [Nat.cast_ne_zero.mpr hN₀]

def qtcGamma (g : ℕ) (q : ℝ) : ℝ := 2 + 2 * q + 2 * q * (1 - 1 / (4 * (g : ℝ))) - 1 / (4 * (g : ℝ))

lemma pair_cosh_hp_QTCS {F : Type*} [Field F] [NumberField F] (τ₀ : InfinitePlace F) {q : ℝ} (hq : (1 : ℝ) / 2 ≤ q) (lam : InfinitePlace F → ℝ)
    (w : ℝ) (s : {τ : InfinitePlace F // τ ≠ τ₀} → ℝ) :
    ENNReal.ofReal (Real.exp (-2 * ∑ τ, hyperplaneParam τ₀ (w, s) τ) * ∏ τ : InfinitePlace F,
      ((Real.exp (hyperplaneParam τ₀ (w, s) τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (hyperplaneParam τ₀ (w, s) τ - lam τ)) ^ 2 + 1) ^ (-q)) ≤
      ENNReal.ofReal ((∏ τ, Real.exp (-2 * q * (1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |lam τ|)) *
          Real.exp (-qtcGamma (Fintype.card (InfinitePlace F)) q * w)) *
        ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, ENNReal.ofReal (Real.exp (-(1 / (4 * (Fintype.card (InfinitePlace F) : ℝ))) * |w / (Fintype.card (InfinitePlace F) : ℝ) + s σ|)) := by
  let g := Fintype.card (InfinitePlace F); let α : ℝ := 1 / (4 * (g : ℝ)); let ε : ℝ := 1 / (4 * (g : ℝ)); let γ : ℝ := qtcGamma g q
  have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr (Fintype.card_pos_iff.mpr ⟨τ₀⟩); have hg_pos : (0 : ℝ) < g := by linarith
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have hα_le : α ≤ 1 / 4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let β : ℝ := 2 * q * (1 - α)
  have h1d (x : ℝ) : ((Real.exp x) ^ 2 + 1) ^ (-q) ≤ Real.exp (-q * x) * Real.exp (-q * |x|) := by
    have hlow : Real.exp x * Real.exp |x| ≤ (Real.exp x) ^ 2 + 1 := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx, ← sq]; linarith
      · rw [abs_of_nonpos hx, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne']; linarith [sq_nonneg (Real.exp x)]
    calc ((Real.exp x) ^ 2 + 1) ^ (-q) ≤ (Real.exp x * Real.exp |x|) ^ (-q) := Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = Real.exp (-q * x) * Real.exp (-q * |x|) := by rw [Real.mul_rpow (Real.exp_pos _).le (Real.exp_pos _).le, ← Real.exp_mul, ← Real.exp_mul]; ring_nf
  have hpair_pt (t_τ l_τ : ℝ) : ((Real.exp (t_τ + l_τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t_τ - l_τ)) ^ 2 + 1) ^ (-q) ≤
      Real.exp (-2 * q * t_τ) * Real.exp (-β * |t_τ|) * Real.exp (-2 * q * α * |l_τ|) := by
    have ha1 : |2 * t_τ| ≤ |t_τ + l_τ| + |t_τ - l_τ| := by rw [show 2 * t_τ = (t_τ + l_τ) + (t_τ - l_τ) by ring]; exact abs_add_le _ _
    have ha2 : |2 * l_τ| ≤ |t_τ + l_τ| + |t_τ - l_τ| := by
      rw [show 2 * l_τ = (t_τ + l_τ) - (t_τ - l_τ) by ring]
      have hsub := abs_sub_le (t_τ + l_τ) 0 (t_τ - l_τ); simp only [sub_zero, zero_sub, abs_neg] at hsub; exact hsub
    have htri : (1 - α) * (2 * |t_τ|) + α * (2 * |l_τ|) ≤ |t_τ + l_τ| + |t_τ - l_τ| := by rw [abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)] at ha1 ha2; nlinarith
    calc ((Real.exp (t_τ + l_τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t_τ - l_τ)) ^ 2 + 1) ^ (-q)
        ≤ (Real.exp (-q * (t_τ + l_τ)) * Real.exp (-q * |t_τ + l_τ|)) * (Real.exp (-q * (t_τ - l_τ)) * Real.exp (-q * |t_τ - l_τ|)) := mul_le_mul (h1d _) (h1d _) (by positivity) (by positivity)
      _ = Real.exp (-2 * q * t_τ) * Real.exp (-q * (|t_τ + l_τ| + |t_τ - l_τ|)) := by rw [mul_mul_mul_comm, ← Real.exp_add, ← Real.exp_add]; congr 1 <;> congr 1 <;> ring
      _ ≤ Real.exp (-2 * q * t_τ) * Real.exp (-q * ((1 - α) * (2 * |t_τ|) + α * (2 * |l_τ|))) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      _ = Real.exp (-2 * q * t_τ) * Real.exp (-β * |t_τ|) * Real.exp (-2 * q * α * |l_τ|) := by
          rw [show -q * ((1 - α) * (2 * |t_τ|) + α * (2 * |l_τ|)) = -β * |t_τ| + (-2 * q * α * |l_τ|) by dsimp [β]; ring, Real.exp_add, ← mul_assoc]
  let t := hyperplaneParam τ₀ (w, s)
  have hsum_t : ∑ τ : InfinitePlace F, t τ = w := by
    simp only [t, hyperplaneParam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have heq : ∑ τ ∈ Finset.univ.erase τ₀, extZeroSum τ₀ s τ = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, s σ :=
      Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
        (fun τ hτ ↦ by simp [extZeroSum, (Finset.mem_erase.mp hτ).1])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀), heq]; simp only [extZeroSum, ↓reduceDIte, neg_add_cancel, add_zero]
    change (g : ℝ) * (w / (g : ℝ)) = w; field_simp [hg_pos.ne']
  have hprod_le : ∏ τ : InfinitePlace F, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q) ≤
      Real.exp (-2 * q * w) * Real.exp (-β * ∑ τ, |t τ|) * ∏ τ, Real.exp (-2 * q * α * |lam τ|) :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ hpair_pt (t τ) (lam τ)).trans_eq (by
      simp_rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, hsum_t])
  have hsum_abs_ge : w ≤ ∑ τ, |t τ| := hsum_t ▸ (le_abs_self _).trans (Finset.abs_sum_le_sum_abs _ _)
  have hsub_abs : ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, |w / (g : ℝ) + s σ| ≤ ∑ τ, |t τ| := by
    have heq : ∑ τ ∈ Finset.univ.erase τ₀, |t τ| = ∑ σ : {τ : InfinitePlace F // τ ≠ τ₀}, |w / (g : ℝ) + s σ| :=
      Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_erase.mp hτ).1⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun σ _ ↦ ⟨σ.1, Finset.mem_erase.mpr ⟨σ.2, Finset.mem_univ _⟩, rfl⟩)
        (fun τ hτ ↦ by dsimp [t, hyperplaneParam, g]; simp [extZeroSum, (Finset.mem_erase.mp hτ).1])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ τ₀), heq]; exact le_add_of_nonneg_left (abs_nonneg _)
  have hβ_exp : Real.exp (-β * ∑ τ, |t τ|) ≤ Real.exp (-(β - ε) * w) * ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, Real.exp (-ε * |w / (g : ℝ) + s σ|) := by
    have hβε : 0 ≤ β - ε := by dsimp [β, α, ε]; have h14 : 1 / (4 * (g : ℝ)) ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one zero_lt_four (by linarith); nlinarith [hq, h14]
    calc Real.exp (-β * ∑ τ, |t τ|) = Real.exp (-(β - ε) * ∑ τ, |t τ|) * Real.exp (-ε * ∑ τ, |t τ|) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(β - ε) * w) * ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, Real.exp (-ε * |w / (g : ℝ) + s σ|) :=
          mul_le_mul (Real.exp_le_exp.mpr (by nlinarith)) (by rw [← Real.exp_sum, ← Finset.mul_sum]; exact Real.exp_le_exp.mpr (by nlinarith))
            (Real.exp_pos (-ε * ∑ τ, |t τ|)).le (Real.exp_pos (-(β - ε) * w)).le
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp_w : Real.exp (-2 * w) * (Real.exp (-2 * q * w) * Real.exp (-(β - ε) * w)) = Real.exp (-γ * w) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [γ, qtcGamma, β, α, ε]; ring
  calc Real.exp (-2 * ∑ τ, t τ) * ∏ τ, ((Real.exp (t τ + lam τ)) ^ 2 + 1) ^ (-q) * ((Real.exp (t τ - lam τ)) ^ 2 + 1) ^ (-q)
      ≤ Real.exp (-2 * w) * (Real.exp (-2 * q * w) * (Real.exp (-(β - ε) * w) *
          ∏ σ : {τ : InfinitePlace F // τ ≠ τ₀}, Real.exp (-ε * |w / (g : ℝ) + s σ|)) * ∏ τ, Real.exp (-2 * q * α * |lam τ|)) := by
        rw [hsum_t]; exact mul_le_mul_of_nonneg_left (hprod_le.trans (by gcongr)) (Real.exp_pos _).le
    _ = _ := by rw [← hexp_w]; ring

end Lib.HilbertGalois
