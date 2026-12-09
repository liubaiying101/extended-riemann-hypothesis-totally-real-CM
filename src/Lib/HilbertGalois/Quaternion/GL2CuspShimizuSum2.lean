module

public import Lib.HilbertGalois.Quaternion.GL2TruncCover
import Lib.HilbertGalois.Quaternion.GL2CuspHoroballSetup
import Lib.HilbertGalois.Quaternion.GL2CuspShimizuSum1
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

lemma lintegral_shimizu_arch_sum_le (k N₀ N₁ : ℕ) (hk : 3 ≤ k) (hN₀ : N₀ ≠ 0) (hN₁ : 0 < N₁)
    {c_bal T Cσ : ℝ} (hc_bal : 0 < c_bal) (hT : 0 < T) (hCσ : 0 < Cσ) {D : F} (hD_pos : NumberField.IsTotallyPositive D) :
    ∃ C_D : ℝ, 0 < C_D ∧
      ∀ (c_val : F) (_hc0 : c_val ≠ 0) (_hc_int : IsIntegral ℤ ((N₀ : F) * c_val))
        (_hc_bal_le : ∀ τ : InfinitePlace F, |realEmb τ c_val| ≤ c_bal * |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)))
        (a₀_val d₀_val : F) (M₂ : 𝓞 F → GL (Fin 2) F)
        (_hM₂_pos : ∀ m, M₂ m ∈ GL2Plus F) (_hM₂_det : ∀ m, ((M₂ m).det : F) = D)
        (_hM₂_10 : ∀ m, (M₂ m).1 1 0 = c_val) (_hM₂_00 : ∀ m, (M₂ m).1 0 0 = a₀_val)
        (_hM₂_11 : ∀ m, (M₂ m).1 1 1 = d₀_val + c_val * ((N₁ : F) * (m : F))),
        ∑' m : 𝓞 F, ∫⁻ w : HilbertHalfSpace F, {w : HilbertHalfSpace F | T * Cσ < prodIm w}.indicator
            (fun w ↦ ‖bergmanDiagArch k (M₂ m) w‖ₑ) w ∂volume ≤
          ENNReal.ofReal (C_D * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
            (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * Fintype.card (InfinitePlace F)))))) := by
  let g := Fintype.card (InfinitePlace F); have hg_pos : 0 < (g : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hg1 : (1 : ℝ) ≤ g := Nat.one_le_cast.mpr Fintype.card_pos
  have hfinrank : Module.finrank ℚ F = g := by
    dsimp only [g]; rw [NumberField.IsTotallyReal.finrank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  let τ₀ := Classical.arbitrary (InfinitePlace F)
  obtain ⟨b, toZ, htoZ_inj, htoZ_eq⟩ := exists_intBasisReal (F := F) N₁ hN₁
  let p : ℝ := ((k : ℝ) - 1) / 2; have hp1 : 1 ≤ p := by dsimp [p]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  obtain ⟨C_x, hC_x0, hC_x⟩ := lintegral_rpow_denom_x_le hk; obtain ⟨C_lat, hC_lat0, hC_lat⟩ := tsum_lattice_rpow_le b hp1
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]
  let C_arch : ℝ := (((k : ℝ) - 1) / (4 * Real.pi)) ^ g * 4 ^ (k * g); have hC_arch0 : 0 < C_arch := by positivity
  have hD_emb (τ : InfinitePlace F) : 0 < realEmb τ D := NumberField.isTotallyPositive_iff.mp hD_pos τ (NumberField.IsTotallyReal.isReal τ)
  have hND_pos : 0 < (Algebra.norm ℚ D : ℝ) := by rw [← prod_realEmb_eq_norm]; exact Finset.prod_pos fun τ _ ↦ hD_emb τ
  let a₀ : ℝ := ((N₀ : ℝ) ^ g)⁻¹; have ha₀ : 0 < a₀ := by positivity
  let cW : ℝ := min 1 (T * Cσ * a₀ / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2))
  have hcW0 : 0 < cW := lt_min one_pos (by positivity); have hcW1 : cW ≤ 1 := min_le_left _ _
  obtain ⟨C_t1, hC_t1, htail1⟩ := lintegral_cosh_tail_le τ₀ (p := p) (ε := 1 / 2)
    (by linarith) (by norm_num) (by dsimp [p]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]) hcW0 hcW1
  obtain ⟨C_t2, hC_t2, htail2⟩ := lintegral_cosh_tail_le τ₀ (p := p - 1 / 2) (ε := 1 / (3 * (g : ℝ)))
    (by dsimp [p]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk]) (by positivity)
    (by have : 1 / (3 * (g : ℝ)) ≤ 1 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith); dsimp [p]; linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk])
    hcW0 hcW1
  let K_S (S : Finset (InfinitePlace F)) : ℝ := (∏ τ ∈ S, (realEmb τ D) ^ ((1 : ℝ) / 2)) * (∏ τ ∈ Finset.univ \ S, realEmb τ D)
  let C_pre : ℝ := C_lat * C_arch * C_x ^ g
  let C_S (S : Finset (InfinitePlace F)) : ℝ :=
    if S = Finset.univ then C_t1 * (T * Cσ) ^ (-((k : ℝ) - 1 / 2)) * (Algebra.norm ℚ D : ℝ) ^ (((k : ℝ) + 1 / 2) / 2)
    else K_S S * c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
      C_t2 * (T * Cσ) ^ (-((k : ℝ) - 1 - 1 / (3 * (g : ℝ)))) * (Algebra.norm ℚ D : ℝ) ^ (((k : ℝ) - 1 - 1 / (3 * (g : ℝ))) / 2)
  have hC_S0 (S : Finset (InfinitePlace F)) : 0 ≤ C_S S := by
    dsimp [C_S]; split_ifs
    · exact mul_nonneg (mul_nonneg hC_t1.le (Real.rpow_nonneg (mul_pos hT hCσ).le _)) (Real.rpow_nonneg hND_pos.le _)
    · have : 0 < a₀ ^ (-(1 / (g : ℝ))) := Real.rpow_pos_of_pos ha₀ _
      have : 0 ≤ K_S S := mul_nonneg (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hD_emb τ).le _) (Finset.prod_nonneg fun τ _ ↦ (hD_emb τ).le)
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg this (pow_nonneg hc_bal.le _)) (pow_nonneg (Real.rpow_pos_of_pos ha₀ _).le _)) hC_t2.le)
        (Real.rpow_nonneg (mul_pos hT hCσ).le _)) (Real.rpow_nonneg hND_pos.le _)
  have hC_pre0 : 0 < C_pre := by dsimp [C_pre]; positivity
  have hsumS0 : 0 ≤ ∑ S : Finset (InfinitePlace F), C_S S := Finset.sum_nonneg fun S _ ↦ hC_S0 S
  refine ⟨C_pre * (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2)) * (∑ S : Finset (InfinitePlace F), C_S S + 1),
      mul_pos (mul_pos hC_pre0 (Real.rpow_pos_of_pos hND_pos _)) (by linarith),
      fun c_val hc0 hc_int hc_bal_le a₀_val d₀_val M₂ hM₂_pos hM₂_det hM₂_10 hM₂_00 hM₂_11 ↦ ?_⟩
  have hN₀_pos : (0 : ℝ) < N₀ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₀)
  have hc_norm_ge : a₀ ≤ |(Algebra.norm ℚ c_val : ℝ)| := by
    let c' : 𝓞 F := ⟨(N₀ : F) * c_val, hc_int⟩
    have hc'_ne : c' ≠ 0 := fun h0 ↦ mul_ne_zero (Nat.cast_ne_zero.mpr hN₀) hc0 (congrArg Subtype.val h0)
    have hn_ne : Algebra.norm ℤ c' ≠ 0 := fun h0 ↦ hc'_ne (Subtype.ext ((Algebra.norm_eq_zero_iff (S := F) (R := ℚ)).mp (by
      have hq : Algebra.norm ℚ (c' : F) = ((Algebra.norm ℤ c' : ℤ) : ℚ) := (Algebra.coe_norm_int c').symm
      rw [h0, Int.cast_zero] at hq; exact hq)))
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ ((N₀ : F) * c_val) : ℝ)| := by
      rw [show (N₀ : F) * c_val = (c' : F) from rfl, ← Algebra.coe_norm_int c', Rat.cast_intCast, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn_ne
    have hnorm_y : Algebra.norm ℚ ((N₀ : F) * c_val) = (N₀ : ℚ) ^ g * Algebra.norm ℚ c_val := by
      rw [show (N₀ : F) * c_val = algebraMap ℚ F (N₀ : ℚ) * c_val by norm_cast, map_mul, Algebra.norm_algebraMap, hfinrank]
    have h2 : |(Algebra.norm ℚ ((N₀ : F) * c_val) : ℝ)| = (N₀ : ℝ) ^ g * |(Algebra.norm ℚ c_val : ℝ)| := by
      rw [hnorm_y]; push_cast; rw [abs_mul, abs_of_pos (by positivity)]
    calc a₀ = ((N₀ : ℝ) ^ g)⁻¹ * 1 := by simp [a₀]
      _ ≤ ((N₀ : ℝ) ^ g)⁻¹ * ((N₀ : ℝ) ^ g * |(Algebra.norm ℚ c_val : ℝ)|) := by gcongr; linarith
      _ = |(Algebra.norm ℚ c_val : ℝ)| := by field_simp
  have hc_norm_pos : 0 < |(Algebra.norm ℚ c_val : ℝ)| := lt_of_lt_of_le ha₀ hc_norm_ge
  have hc_emb (τ : InfinitePlace F) : realEmb τ c_val ≠ 0 := (map_ne_zero (realEmb τ)).mpr hc0
  have hc_prod : ∏ τ : InfinitePlace F, |realEmb τ c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by rw [← prod_realEmb_eq_norm, Finset.abs_prod]
  let B (l : InfinitePlace F → ℝ) (τ : InfinitePlace F) : ℝ := Real.sqrt ((Real.exp (l τ)) ^ 2 + realEmb τ D / (realEmb τ c_val) ^ 2)
  let Tlog : ℝ := Real.log (T * Cσ); let S_l : Set (InfinitePlace F → ℝ) := {l | Tlog < ∑ τ, l τ}
  let f₀ (τ : InfinitePlace F) (l : InfinitePlace F → ℝ) : ℝ :=
    (realEmb τ D) ^ ((1 : ℝ) / 2) * (((|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2)) * Real.exp (l τ)) ^ 2 + 1) ^ (-p)
  let f₁ (τ : InfinitePlace F) (l : InfinitePlace F → ℝ) : ℝ :=
    |realEmb τ c_val| ^ (-1 : ℝ) * realEmb τ D * (((|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2)) * Real.exp (l τ)) ^ 2 + 1) ^ (-(p - 1 / 2))
  have hsum_l := lintegral_shimizu_m_sum_le k N₁ hk hN₁ hT hCσ hD_pos b toZ htoZ_inj htoZ_eq
    hC_x0 hC_lat0 hC_x hC_lat c_val hc0 a₀_val d₀_val M₂ hM₂_pos hM₂_det hM₂_10 hM₂_00 hM₂_11
  let v : InfinitePlace F → ℝ := fun τ ↦ Real.log (|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2))
  let a_c : ℝ := Real.log (T * Cσ * |(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2))
  have hv_sum : ∑ τ, v τ = Real.log (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) := by
    rw [← Real.log_prod (s := Finset.univ) (f := fun τ ↦ |realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2))
      (fun τ _ ↦ div_ne_zero (abs_pos.mpr (hc_emb τ)).ne' (by have := hD_emb τ; positivity)),
      Finset.prod_div_distrib, hc_prod, ← prod_rpow_eq Finset.univ (fun τ ↦ realEmb τ D) (fun τ _ ↦ (hD_emb τ).le), prod_realEmb_eq_norm]
  have ha_c_eq : Tlog + ∑ τ, v τ = a_c := by
    rw [hv_sum, ← Real.log_mul (mul_pos hT hCσ).ne' (div_pos hc_norm_pos (Real.rpow_pos_of_pos hND_pos _)).ne']; congr 1; ring
  have ha_c_ge : cW ≤ Real.exp a_c := by rw [Real.exp_log (by positivity)]; exact (min_le_right _ _).trans (by gcongr)
  let g₀ (τ : InfinitePlace F) (t : InfinitePlace F → ℝ) : ℝ := (realEmb τ D) ^ ((1 : ℝ) / 2) * ((Real.exp (t τ)) ^ 2 + 1) ^ (-p)
  let g₁ (τ : InfinitePlace F) (t : InfinitePlace F → ℝ) : ℝ := |realEmb τ c_val| ^ (-1 : ℝ) * realEmb τ D * ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))
  have hg_meas_t : Measurable fun t : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) := by
    have h1 (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ g₀ τ t + g₁ τ t := by dsimp [g₀, g₁]; fun_prop
    exact Measurable.ennreal_ofReal ((Real.measurable_exp.comp (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ).neg).mul
      (Finset.measurable_prod _ fun τ _ ↦ h1 τ))
  have hshift_l : (∫⁻ l in S_l, ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l)) ∂volume) =
      ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) *
        ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) ∂volume := by
    have hmp := (MeasureTheory.measurePreserving_add_right (volume : Measure (InfinitePlace F → ℝ)) (-v)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addRight (-v)).measurableEmbedding (fun l : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ τ, l τ) * ∏ τ, (f₀ τ l + f₁ τ l))) S_l
    rw [show (fun t : InfinitePlace F → ℝ ↦ t + -v) ⁻¹' S_l = {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ} by
      ext t; simp only [Set.mem_preimage, S_l, Set.mem_ofPred_eq, Pi.add_apply, Pi.neg_apply, ← ha_c_eq]
      have hs : ∑ τ, (t τ + -v τ) = ∑ τ, t τ - ∑ τ, v τ := by simp [Finset.sum_add_distrib, sub_eq_add_neg]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hmp
    rw [← hmp]
    have hfac (t : InfinitePlace F → ℝ) : ENNReal.ofReal (Real.exp (-∑ τ, (t + -v) τ) * ∏ τ, (f₀ τ (t + -v) + f₁ τ (t + -v))) =
        ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) := by
      rw [← ENNReal.ofReal_mul (div_nonneg hc_norm_pos.le (Real.rpow_nonneg hND_pos.le _))]; congr 1
      have hexp_t (τ : InfinitePlace F) : (|realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2)) * Real.exp ((t + -v) τ) = Real.exp (t τ) := by
        rw [Pi.add_apply, Pi.neg_apply]; dsimp [v]
        rw [Real.exp_add, Real.exp_neg, Real.exp_log (div_pos (abs_pos.mpr (hc_emb τ)) (Real.rpow_pos_of_pos (hD_emb τ) _))]
        have hpos : |realEmb τ c_val| / (realEmb τ D) ^ ((1 : ℝ) / 2) ≠ 0 :=
          div_ne_zero (abs_pos.mpr (hc_emb τ)).ne' (Real.rpow_pos_of_pos (hD_emb τ) _).ne'
        rw [mul_left_comm, mul_inv_cancel₀ hpos, mul_one]
      have hexp_s : Real.exp (-∑ τ, (t + -v) τ) = (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) * Real.exp (-∑ τ, t τ) := by
        have : -∑ τ, (t + -v) τ = (∑ τ, v τ) + -∑ τ, t τ := by simp [Finset.sum_add_distrib]
        rw [this, Real.exp_add, hv_sum, Real.exp_log (div_pos hc_norm_pos (Real.rpow_pos_of_pos hND_pos _))]
      have hg_eq (τ : InfinitePlace F) : f₀ τ (t + -v) + f₁ τ (t + -v) = g₀ τ t + g₁ τ t := by
        dsimp only [f₀, f₁, g₀, g₁]; rw [hexp_t τ]
      simp_rw [hg_eq, hexp_s]; ring
    change ∫⁻ t in {t | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-∑ τ, (t + -v) τ) * ∏ τ, (f₀ τ (t + -v) + f₁ τ (t + -v))) ∂volume = _
    simp_rw [hfac]; exact lintegral_const_mul _ hg_meas_t
  have hc_inv_le (τ : InfinitePlace F) : |realEmb τ c_val| ^ (-1 : ℝ) ≤ c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) := by
    have hprod_other : ∏ τ' ∈ Finset.univ.erase τ, |realEmb τ' c_val| ≤ c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ ((g - 1 : ℝ) / (g : ℝ)) := by
      calc ∏ τ' ∈ Finset.univ.erase τ, |realEmb τ' c_val|
          ≤ ∏ _τ' ∈ Finset.univ.erase τ, (c_bal * |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun τ' _ ↦ hc_bal_le τ'
        _ = c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ ((g - 1 : ℝ) / (g : ℝ)) := by
            rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ τ), Finset.card_univ, mul_pow]
            change c_bal ^ (g - 1) * (|(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ))) ^ (g - 1) = _
            rw [← Real.rpow_natCast (|(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ))) (g - 1), ← Real.rpow_mul hc_norm_pos.le, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; congr 2; ring
    have hmul : |realEmb τ c_val| * ∏ τ' ∈ Finset.univ.erase τ, |realEmb τ' c_val| = |(Algebra.norm ℚ c_val : ℝ)| := by
      rw [← hc_prod]; exact Finset.mul_prod_erase Finset.univ (fun τ' ↦ |realEmb τ' c_val|) (Finset.mem_univ τ)
    have h1 : |(Algebra.norm ℚ c_val : ℝ)| ≤ |realEmb τ c_val| * (c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ ((g - 1 : ℝ) / (g : ℝ))) :=
      calc |(Algebra.norm ℚ c_val : ℝ)| = |realEmb τ c_val| * ∏ τ' ∈ Finset.univ.erase τ, |realEmb τ' c_val| := hmul.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hprod_other (abs_nonneg _)
    rw [← div_le_iff₀ (mul_pos (pow_pos hc_bal _) (Real.rpow_pos_of_pos hc_norm_pos _))] at h1
    have h2 : |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ)) / c_bal ^ (g - 1) ≤ |realEmb τ c_val| := by
      refine le_trans ?_ h1; rw [div_le_div_iff₀ (pow_pos hc_bal _) (mul_pos (pow_pos hc_bal _) (Real.rpow_pos_of_pos hc_norm_pos _))]
      exact le_of_eq (by
        calc |(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ)) * (c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ ((g - 1 : ℝ) / (g : ℝ)))
            = c_bal ^ (g - 1) * (|(Algebra.norm ℚ c_val : ℝ)| ^ (1 / (g : ℝ)) * |(Algebra.norm ℚ c_val : ℝ)| ^ ((g - 1 : ℝ) / (g : ℝ))) := by ring
          _ = |(Algebra.norm ℚ c_val : ℝ)| * c_bal ^ (g - 1) := by
              rw [← Real.rpow_add hc_norm_pos, show (1 : ℝ) / (g : ℝ) + ((g : ℝ) - 1) / (g : ℝ) = 1 by field_simp [hg_pos.ne']; ring,
                Real.rpow_one, mul_comm])
    rw [Real.rpow_neg_one, inv_le_comm₀ (abs_pos.mpr (hc_emb τ)) (by positivity)]
    exact le_trans (le_of_eq (by rw [mul_inv, Real.rpow_neg hc_norm_pos.le, inv_inv, mul_comm, ← div_eq_mul_inv])) h2
  have hexp_ac : Real.exp a_c = T * Cσ * |(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) := Real.exp_log (by positivity)
  have hS_bound : ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) ∂volume ≤
      ENNReal.ofReal ((∑ S : Finset (InfinitePlace F), C_S S) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
        (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))) := by
    have hprod_exp (t : InfinitePlace F → ℝ) :
        ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) =
          ∑' S : Finset (InfinitePlace F), ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))) := by
      rw [tsum_fintype, Finset.prod_add, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by
        refine mul_nonneg (Real.exp_pos _).le (mul_nonneg (Finset.prod_nonneg fun τ _ ↦ ?_) (Finset.prod_nonneg fun τ _ ↦ ?_))
        · dsimp [g₀]; have := hD_emb τ; positivity
        · dsimp [g₁]; have := hD_emb τ; positivity)]
      rfl
    have hS_meas (S : Finset (InfinitePlace F)) : Measurable fun t : InfinitePlace F → ℝ ↦
        ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))) := by
      have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ g₀ τ t := by dsimp [g₀]; fun_prop
      have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ g₁ τ t := by dsimp [g₁]; fun_prop
      exact Measurable.ennreal_ofReal (by fun_prop)
    have hS_term (S : Finset (InfinitePlace F)) :
        ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ},
            ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))) ∂volume ≤
          ENNReal.ofReal (C_S S * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
            (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))) := by
      by_cases hS : S = Finset.univ
      · subst hS
        have hterm_eq (t : InfinitePlace F → ℝ) :
            Real.exp (-∑ τ, t τ) * ((∏ τ ∈ Finset.univ, g₀ τ t) * (∏ τ ∈ Finset.univ \ Finset.univ, g₁ τ t)) =
              (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-p)) := by
          simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, g₀, Finset.prod_mul_distrib,
            ← prod_rpow_eq Finset.univ (fun τ ↦ realEmb τ D) (fun τ _ ↦ (hD_emb τ).le), prod_realEmb_eq_norm]; ring
        simp_rw [hterm_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hND_pos.le _)]
        have hm_t : Measurable fun t : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-p)) := by
          have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ ((Real.exp (t τ)) ^ 2 + 1) ^ (-p) := by fun_prop
          exact Measurable.ennreal_ofReal (by fun_prop)
        rw [lintegral_const_mul _ hm_t]
        refine ((mul_le_mul_of_nonneg_left (htail1 ha_c_ge) bot_le).trans_eq (ENNReal.ofReal_mul (by positivity)).symm).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hexp_ac, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hc_norm_pos.le, ← Real.rpow_mul hND_pos.le]
        have hpow_eq : (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * (C_t1 * ((T * Cσ) ^ (-(2 * p + 1 - 1 / 2)) *
            |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * p + 1 - 1 / 2)) / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2 * -(2 * p + 1 - 1 / 2)))) =
            C_S Finset.univ * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) := by
          dsimp [C_S]; simp only [↓reduceIte]
          rw [div_eq_mul_inv (_ * |(Algebra.norm ℚ c_val : ℝ)| ^ _), ← Real.rpow_neg hND_pos.le]
          calc (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * (C_t1 * ((T * Cσ) ^ (-(2 * p + 1 - 1 / 2)) *
                |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * p + 1 - 1 / 2)) * (Algebra.norm ℚ D : ℝ) ^ (-(1 / 2 * -(2 * p + 1 - 1 / 2)))))
              = C_t1 * (T * Cσ) ^ (-(2 * p + 1 - 1 / 2)) *
                  ((Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2) * (Algebra.norm ℚ D : ℝ) ^ (-(1 / 2 * -(2 * p + 1 - 1 / 2)))) *
                  |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * p + 1 - 1 / 2)) := by ring
            _ = C_t1 * (T * Cσ) ^ (-(2 * p + 1 - 1 / 2)) * (Algebra.norm ℚ D : ℝ) ^ (((k : ℝ) + 1 / 2) / 2) *
                  (|(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2))) := by
                rw [← Real.rpow_add hND_pos, ← Real.rpow_add hc_norm_pos,
                  show (1 : ℝ) / 2 + -(1 / 2 * -(2 * p + 1 - 1 / 2)) = ((k : ℝ) + 1 / 2) / 2 by dsimp [p]; ring,
                  show (-1 : ℝ) + -((k : ℝ) - 3 / 2) = -(2 * p + 1 - 1 / 2) by dsimp [p]; ring]
            _ = _ := by rw [show -(2 * p + 1 - 1 / 2) = -((k : ℝ) - 1 / 2) by dsimp [p]; ring]; ring
        rw [hpow_eq]
        refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
          (mul_nonneg (hC_S0 Finset.univ) (Real.rpow_nonneg hc_norm_pos.le _))
      · have hne : (Finset.univ \ S).Nonempty := Finset.ne_empty_iff_nonempty.mp fun h0 ↦ hS (Finset.eq_univ_iff_forall.mpr fun τ ↦
          by_contra fun hτ ↦ by simpa [h0] using Finset.mem_sdiff.mpr ⟨Finset.mem_univ τ, hτ⟩)
        obtain ⟨τ₁, hτ₁⟩ := hne
        have hprod_c_le : ∏ τ ∈ Finset.univ \ S, |realEmb τ c_val| ^ (-1 : ℝ) ≤
            c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
              |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) := by
          rw [← Finset.mul_prod_erase _ _ hτ₁]
          have h1 : |realEmb τ₁ c_val| ^ (-1 : ℝ) ≤ c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) := hc_inv_le τ₁
          have h2 : ∏ τ ∈ (Finset.univ \ S).erase τ₁, |realEmb τ c_val| ^ (-1 : ℝ) ≤
              ∏ _τ ∈ (Finset.univ \ S).erase τ₁, (c_bal ^ (g - 1) * a₀ ^ (-(1 / (g : ℝ)))) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun τ _ ↦ (hc_inv_le τ).trans
              (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha₀ hc_norm_ge (neg_nonpos.mpr (by positivity))) (by positivity))
          rw [Finset.prod_const, Finset.card_erase_of_mem hτ₁, mul_pow, ← pow_mul] at h2
          calc |realEmb τ₁ c_val| ^ (-1 : ℝ) * ∏ τ ∈ (Finset.univ \ S).erase τ₁, |realEmb τ c_val| ^ (-1 : ℝ)
              ≤ (c_bal ^ (g - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ)))) *
                  (c_bal ^ ((g - 1) * ((Finset.univ \ S).card - 1)) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = c_bal ^ (g - 1 + (g - 1) * ((Finset.univ \ S).card - 1)) *
                  (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) := by rw [pow_add]; ring
            _ = _ := by
                have hcard_pos : 1 ≤ (Finset.univ \ S).card := Finset.Nonempty.card_pos ⟨τ₁, hτ₁⟩
                rw [show g - 1 + (g - 1) * ((Finset.univ \ S).card - 1) = (g - 1) * (Finset.univ \ S).card by zify [hcard_pos]; ring]
        have hterm_le (t : InfinitePlace F → ℝ) :
            Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t)) ≤
              K_S S * (c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
                |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ)))) * (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) := by
          have hS_le : ∏ τ ∈ S, g₀ τ t ≤ (∏ τ ∈ S, (realEmb τ D) ^ ((1 : ℝ) / 2)) * ∏ τ ∈ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by
            rw [← Finset.prod_mul_distrib]; exact Finset.prod_le_prod₀ (fun τ _ ↦ by dsimp [g₀]; have := hD_emb τ; positivity) fun τ _ ↦
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (Real.exp (t τ))]) (by linarith)) (by have := hD_emb τ; positivity)
          have hSc_eq : ∏ τ ∈ Finset.univ \ S, g₁ τ t = (∏ τ ∈ Finset.univ \ S, |realEmb τ c_val| ^ (-1 : ℝ)) *
              (∏ τ ∈ Finset.univ \ S, realEmb τ D) * ∏ τ ∈ Finset.univ \ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by
            simp only [g₁, Finset.prod_mul_distrib]
          have hprod_split : (∏ τ ∈ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) *
              (∏ τ ∈ Finset.univ \ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) = ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by
            rw [← Finset.prod_union disjoint_sdiff_self_right]; congr 1; exact Finset.union_sdiff_of_subset (Finset.subset_univ S)
          have hSc_le : ∏ τ ∈ Finset.univ \ S, g₁ τ t ≤
              (c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
                |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ)))) *
                (∏ τ ∈ Finset.univ \ S, realEmb τ D) * ∏ τ ∈ Finset.univ \ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by
            rw [hSc_eq]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hprod_c_le (Finset.prod_nonneg fun τ _ ↦ (hD_emb τ).le))
              (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (by linarith [sq_nonneg (Real.exp (t τ))]) _)
          have hS_nn : 0 ≤ (∏ τ ∈ S, (realEmb τ D) ^ ((1 : ℝ) / 2)) * ∏ τ ∈ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) :=
            mul_nonneg (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hD_emb τ).le _)
              (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (by linarith [sq_nonneg (Real.exp (t τ))]) _)
          calc Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))
              ≤ Real.exp (-∑ τ, t τ) * (((∏ τ ∈ S, (realEmb τ D) ^ ((1 : ℝ) / 2)) * ∏ τ ∈ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) *
                  ((c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
                    |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ)))) *
                    (∏ τ ∈ Finset.univ \ S, realEmb τ D) * ∏ τ ∈ Finset.univ \ S, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)))) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hS_le hSc_le
                  (Finset.prod_nonneg fun τ _ ↦ by dsimp [g₁]; have := hD_emb τ; positivity) hS_nn) (Real.exp_pos _).le
            _ = _ := by rw [← hprod_split]; dsimp [K_S]; ring
        let C_pref := K_S S * (c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
          |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))))
        have hC_pref_nn : 0 ≤ C_pref := by
          have : 0 < a₀ ^ (-(1 / (g : ℝ))) := Real.rpow_pos_of_pos ha₀ _
          have : 0 ≤ K_S S := mul_nonneg (Finset.prod_nonneg fun τ _ ↦ Real.rpow_nonneg (hD_emb τ).le _) (Finset.prod_nonneg fun τ _ ↦ (hD_emb τ).le)
          positivity
        have hm_t2 : Measurable fun t : InfinitePlace F → ℝ ↦ ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) := by
          have _ (τ : InfinitePlace F) : Measurable fun t : InfinitePlace F → ℝ ↦ ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2)) := by fun_prop
          exact Measurable.ennreal_ofReal (by fun_prop)
        calc ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))) ∂volume
            ≤ ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal C_pref *
                ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) ∂volume :=
              setLIntegral_mono' (measurableSet_lt measurable_const (Finset.measurable_sum _ fun τ _ ↦ measurable_pi_apply τ))
                fun t _ ↦ by rw [← ENNReal.ofReal_mul hC_pref_nn]; exact ENNReal.ofReal_le_ofReal (hterm_le t)
          _ = ENNReal.ofReal C_pref * ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ},
                ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, ((Real.exp (t τ)) ^ 2 + 1) ^ (-(p - 1 / 2))) ∂volume := lintegral_const_mul _ hm_t2
          _ ≤ ENNReal.ofReal C_pref * ENNReal.ofReal (C_t2 * (Real.exp a_c) ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ))))) :=
              mul_le_mul_of_nonneg_left (htail2 ha_c_ge) bot_le
          _ ≤ ENNReal.ofReal (C_S S * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
                (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))) := by
              rw [← ENNReal.ofReal_mul hC_pref_nn]; refine ENNReal.ofReal_le_ofReal ?_
              rw [hexp_ac, Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hc_norm_pos.le, ← Real.rpow_mul hND_pos.le]
              have hpow_eq : C_pref * (C_t2 * ((T * Cσ) ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) *
                  |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) /
                  (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2 * -(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))))) =
                  C_S S * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))) := by
                dsimp [C_S, C_pref]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS, div_eq_mul_inv (_ * |(Algebra.norm ℚ c_val : ℝ)| ^ _), ← Real.rpow_neg hND_pos.le]
                have hc_exp : |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) *
                    |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) =
                    |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))) := by
                  rw [← Real.rpow_add hc_norm_pos, ← Real.rpow_add hc_norm_pos]; congr 1; dsimp [p]; ring
                calc K_S S * (c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
                      |(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ)))) * (C_t2 * ((T * Cσ) ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) *
                      |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) *
                      (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2 * -(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))))))
                    = K_S S * c_bal ^ ((g - 1) * (Finset.univ \ S).card) * (a₀ ^ (-(1 / (g : ℝ)))) ^ ((Finset.univ \ S).card - 1) *
                        C_t2 * (T * Cσ) ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ)))) *
                        (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2 * -(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ))))) *
                        (|(Algebra.norm ℚ c_val : ℝ)| ^ (-(1 / (g : ℝ))) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ))))) := by ring
                  _ = _ := by
                      rw [hc_exp,
                        show -(2 * (p - 1 / 2) + 1 - 1 / (3 * (g : ℝ))) = -((k : ℝ) - 1 - 1 / (3 * (g : ℝ))) by dsimp [p]; ring,
                        show -(1 / 2 * -((k : ℝ) - 1 - 1 / (3 * (g : ℝ)))) = ((k : ℝ) - 1 - 1 / (3 * (g : ℝ))) / 2 by ring]
                      ring
              rw [hpow_eq]; refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (mul_nonneg (hC_S0 S) (by positivity))
    calc ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ}, ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ∏ τ, (g₀ τ t + g₁ τ t)) ∂volume
        = ∑ S : Finset (InfinitePlace F), ∫⁻ t in {t : InfinitePlace F → ℝ | a_c < ∑ τ, t τ},
            ENNReal.ofReal (Real.exp (-∑ τ, t τ) * ((∏ τ ∈ S, g₀ τ t) * (∏ τ ∈ Finset.univ \ S, g₁ τ t))) ∂volume := by
          simp_rw [hprod_exp]; rw [lintegral_tsum (fun S ↦ (hS_meas S).aemeasurable.restrict), tsum_fintype]
      _ ≤ ∑ S : Finset (InfinitePlace F), ENNReal.ofReal (C_S S * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
            (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))) :=
          Finset.sum_le_sum fun S _ ↦ hS_term S
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun S _ ↦ mul_nonneg (mul_nonneg (hC_S0 S) (by positivity)) (by positivity)),
            ← Finset.sum_mul, ← Finset.sum_mul]
  calc ∑' m, _ ≤ ENNReal.ofReal (C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ)) *
        (ENNReal.ofReal (|(Algebra.norm ℚ c_val : ℝ)| / (Algebra.norm ℚ D : ℝ) ^ ((1 : ℝ) / 2)) *
          ENNReal.ofReal ((∑ S : Finset (InfinitePlace F), C_S S) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
            (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ))))))) := by
        refine hsum_l.trans (mul_le_mul_of_nonneg_left ?_ bot_le); rw [hshift_l]; exact mul_le_mul_of_nonneg_left hS_bound bot_le
    _ ≤ ENNReal.ofReal (C_pre * (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2)) * (∑ S : Finset (InfinitePlace F), C_S S + 1) *
          |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
            (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hc_norm_pos.le (Real.rpow_nonneg hND_pos.le _)), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcancel : |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)| = 1 := by
          rw [Real.rpow_neg_one, inv_mul_cancel₀ hc_norm_pos.ne']
        have hsum_nonneg : 0 ≤ ∑ S : Finset (InfinitePlace F), C_S S := Finset.sum_nonneg fun S _ ↦ hC_S0 S
        rw [div_eq_mul_inv, ← Real.rpow_neg hND_pos.le]
        calc C_pre * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * (|(Algebra.norm ℚ c_val : ℝ)| * (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2)) *
              ((∑ S, C_S S) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
                (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ)))))))
            = C_pre * (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2)) * (∑ S, C_S S) *
                (|(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) * |(Algebra.norm ℚ c_val : ℝ)|) *
                |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
                (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ))))) := by ring
          _ = C_pre * (Algebra.norm ℚ D : ℝ) ^ (-((1 : ℝ) / 2)) * (∑ S, C_S S) * |(Algebra.norm ℚ c_val : ℝ)| ^ (-1 : ℝ) *
                (|(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 3 / 2)) + |(Algebra.norm ℚ c_val : ℝ)| ^ (-((k : ℝ) - 2 + 2 / (3 * (g : ℝ))))) := by
              rw [hcancel, mul_one]
          _ ≤ _ := by
              gcongr; linarith


end Lib.HilbertGalois
