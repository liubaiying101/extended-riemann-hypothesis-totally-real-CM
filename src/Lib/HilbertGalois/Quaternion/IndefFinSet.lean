module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Analytic slash bounds and finiteness of `indefFinSet` on Shimura curves
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms
  UpperHalfPlane
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma norm_le_of_iteratedDeriv_zero {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.closedBall c R))
    (hbd : ∀ z ∈ Metric.closedBall c R, ‖g z‖ ≤ M) {N : ℕ}
    (hder : ∀ n < N, iteratedDeriv n g c = 0) {z : ℂ} (hz : z ∈ Metric.closedBall c (R / 3)) :
    ‖g z‖ ≤ 2 * M * (1 / 3 : ℝ) ^ N := by
  let Rnn : NNReal := ⟨R, hR.le⟩
  have hps := hg.hasFPowerSeriesOnBall (R := Rnn) hR
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hzw : z - c ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; linarith
  have hzw_eb : z - c ∈ Metric.eball (0 : ℂ) (Rnn : ENNReal) := by
    rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe, ← NNReal.coe_lt_coe]
    change ‖z - c‖ < R; simpa [dist_zero_right] using Metric.mem_ball.mp hzw
  have hsum : HasSum (fun n : ℕ ↦ cauchyPowerSeries g c R n fun _ ↦ z - c) (g z) := by
    have h1 := hps.hasSum hzw_eb
    rwa [show c + (z - c) = z by ring] at h1
  have hterm (n : ℕ) : ‖cauchyPowerSeries g c R n fun _ ↦ z - c‖ ≤
      if n < N then 0 else M * (1 / 3 : ℝ) ^ n := by
    split_ifs with hn
    · have hc0 : cauchyPowerSeries g c R n = 0 := by
        have hci := hg.circleIntegral_one_div_sub_center_pow_smul hR n
        have heq : (∮ x in C(c, R), (x - c)⁻¹ ^ n • (x - c)⁻¹ • g x) =
            ∮ x in C(c, R), (1 / (x - c) ^ (n + 1)) • g x :=
          circleIntegral.integral_congr hR.le fun x _ ↦ by
            rw [smul_smul]; congr 1; rw [pow_succ, one_div, mul_inv, inv_pow]
        have hzero : (2 * Real.pi * Complex.I : ℂ)⁻¹ •
            ∮ x in C(c, R), (x - c)⁻¹ ^ n • (x - c)⁻¹ • g x = 0 := by
          rw [heq, hci, hder n hn, smul_zero, smul_zero]
        change ContinuousMultilinearMap.mkPiRing ℂ (Fin n) _ = 0
        rw [hzero]; ext; simp
      simp [hc0]
    · have h1 := (cauchyPowerSeries g c R n).le_opNorm (fun _ ↦ z - c)
      have h2 := norm_cauchyPowerSeries_le g c R n
      have h3 : ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap c R θ)‖ ≤ M * (2 * Real.pi) := by
        calc ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap c R θ)‖
            ≤ ∫ _ : ℝ in 0..2 * Real.pi, M := intervalIntegral.integral_mono_on Real.two_pi_pos.le
              ((hg.continuousOn.comp (continuous_circleMap c R).continuousOn fun θ _ ↦
                Metric.sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)).norm.intervalIntegrable)
              intervalIntegrable_const fun θ _ ↦ hbd _ (Metric.sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))
          _ = M * (2 * Real.pi) := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      have h4 : (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap c R θ)‖ ≤ M := by
        calc (2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap c R θ)‖
            ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr Real.two_pi_pos.le)
          _ = M := by field_simp [Real.two_pi_pos.ne']
      have h5 : |R|⁻¹ ^ n * ‖z - c‖ ^ n ≤ (1 / 3 : ℝ) ^ n := by
        rw [abs_of_pos hR, ← mul_pow]; exact pow_le_pow_left₀ (by positivity)
          ((mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'])) n
      calc ‖cauchyPowerSeries g c R n fun _ ↦ z - c‖
          ≤ ‖cauchyPowerSeries g c R n‖ * ‖z - c‖ ^ n := by simpa [Fin.prod_const] using h1
        _ ≤ (((2 * Real.pi)⁻¹ * ∫ θ : ℝ in 0..2 * Real.pi, ‖g (circleMap c R θ)‖) * |R|⁻¹ ^ n) * ‖z - c‖ ^ n :=
            mul_le_mul_of_nonneg_right h2 (pow_nonneg (norm_nonneg _) _)
        _ ≤ (M * |R|⁻¹ ^ n) * ‖z - c‖ ^ n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (by positivity)) (pow_nonneg (norm_nonneg _) _)
        _ = M * (|R|⁻¹ ^ n * ‖z - c‖ ^ n) := by ring
        _ ≤ M * (1 / 3 : ℝ) ^ n := mul_le_mul_of_nonneg_left h5 hM
  have hgeo : HasSum (fun n : ℕ ↦ if n < N then (0 : ℝ) else M * (1 / 3 : ℝ) ^ n) (M * (1 / 3 : ℝ) ^ N * (3 / 2)) := by
    have h0 : HasSum (fun k : ℕ ↦ M * (1 / 3 : ℝ) ^ (k + N)) (M * (1 / 3 : ℝ) ^ N * (3 / 2)) := by
      have h1 := (hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left (M * (1 / 3 : ℝ) ^ N)
      convert h1 using 1
      · ext k; rw [add_comm, pow_add]; ring
      · norm_num
    rw [← hasSum_nat_add_iff' N, Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi], sub_zero]
    simpa only [show ∀ k : ℕ, ¬(k + N < N) from fun k ↦ Nat.not_lt_of_le (Nat.le_add_left N k), ↓reduceIte] using h0
  have hle := hsum.norm_le_of_bounded hgeo hterm
  have : 0 ≤ M * (1 / 3 : ℝ) ^ N := mul_nonneg hM (by positivity)
  linarith

def cSlash (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F)
    (γ : D.Carrierˣ) (z : UpperHalfPlane) : ℂ :=
  ((realEmb τ₀ (D.nrd γ.val) : ℂ) ^ (1 - w.detPow τ₀)) *
    (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) ^ (-(w.k τ₀ : ℤ))

omit [NumberField F] in
lemma continuous_norm_cSlash (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (w : QuatWeight F) (γ : D.Carrierˣ) :
    Continuous (fun z : UpperHalfPlane ↦ ‖cSlash D τ₀ hsplit w γ z‖) := by
  have hden : Continuous (fun z : UpperHalfPlane ↦ UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) :=
    (continuous_const.mul UpperHalfPlane.continuous_coe).add continuous_const
  exact (continuous_const.mul (hden.zpow₀ _ fun z ↦ Or.inl (UpperHalfPlane.denom_ne_zero _ z))).norm

def repNorm (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (γ : D.Carrierˣ) : ℝ :=
  let Widx := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let repMat : Matrix Widx Widx ℂ := fun r c ↦
    (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((D.toGL2Complex τ.1 γ⁻¹).det.val) ^ w.detPow τ.1) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ⁻¹).val (r τ) (c τ)
  ∑ i : Widx, ∑ j : Widx, ‖repMat i j‖

omit [IsTotallyReal F] in
lemma repNorm_nonneg (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (γ : D.Carrierˣ) : 0 ≤ repNorm D τ₀ w γ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

omit [IsTotallyReal F] in
lemma norm_indefWeightRep_inv_le (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (w : QuatWeight F) (γ : D.Carrierˣ) (v : IndefWeightSpace F τ₀ w) :
    ‖D.indefWeightRep τ₀ w γ⁻¹ v‖ ≤ repNorm D τ₀ w γ * ‖v‖ := by
  classical
  let Widx := ∀ τ : {τ : InfinitePlace F // τ ≠ τ₀}, Fin (w.k τ.1 - 2 + 1)
  let repMat : Matrix Widx Widx ℂ := fun r c ↦
    (∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, ((D.toGL2Complex τ.1 γ⁻¹).det.val) ^ w.detPow τ.1) *
      ∏ τ : {τ : InfinitePlace F // τ ≠ τ₀}, symMatrix (w.k τ.1 - 2) (D.toGL2Complex τ.1 γ⁻¹).val (r τ) (c τ)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (repNorm_nonneg D τ₀ w γ) (norm_nonneg _))).mpr fun i ↦ ?_
  have hi : ‖D.indefWeightRep τ₀ w γ⁻¹ v i‖ ≤ ∑ j : Widx, ‖repMat i j‖ * ‖v‖ := by
    change ‖∑ j : Widx, repMat i j * v j‖ ≤ _
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _))
  rw [← Finset.sum_mul] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun r _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    (norm_nonneg _))

def indefFinSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (K : Subgroup D.QuatAdelic)
    (B C : Set UpperHalfPlane) (c_max : ℝ) (q : IndefDoubleCoset D τ₀ K) : Set D.Carrierˣ :=
  { γ : D.Carrierˣ | D.diagEmb γ ∈ K.map (MulAut.conj q.out).toMonoidHom ∧
    (∀ τ : InfinitePlace F, 0 < realEmb τ (D.nrd γ.val) ∧ realEmb τ (D.nrd γ.val) ≤ c_max) ∧
    ∃ z ∈ B, (D.toGL2Real τ₀ hsplit γ) • z ∈ C }

lemma finite_indefFinSet (D : QuatAlg F) (τ₀ : InfinitePlace F)
    (hsplit : D.IsSplitAtInfPlace τ₀) (hcurve : D.IsIndefiniteCurveQuat τ₀)
    (hg : 2 ≤ Module.finrank ℚ F) (K : Subgroup D.QuatAdelic)
    (hcpt : IsCompact (K : Set D.QuatAdelic))
    {B C : Set UpperHalfPlane} (hB_cpt : IsCompact B) (hB_ne : B.Nonempty)
    (hC_cpt : IsCompact C) (hC_ne : C.Nonempty) {c_max : ℝ} (hc_max_pos : 0 < c_max)
    (q : IndefDoubleCoset D τ₀ K) :
    (indefFinSet D τ₀ hsplit K B C c_max q).Finite := by
  classical
  let _ := isTopologicalRing_adelicRing D; let _ := continuousSMul_adelicRing D
  obtain ⟨τ₁, hτ₁_ne, _⟩ := exists_ramInfPlace_ne D τ₀ hcurve hg
  let K_q : Subgroup D.QuatAdelic := K.map (MulAut.conj q.out).toMonoidHom
  have hcpt_Kq : IsCompact (K_q : Set D.QuatAdelic) := by
    have : (K_q : Set D.QuatAdelic) = (fun x ↦ q.out * x * q.out⁻¹) '' (K : Set D.QuatAdelic) := by
      ext x; simp [K_q, MulAut.conj_apply]
    rw [this]; exact hcpt.image (by fun_prop)
  let U_ad : Set D.AdelicRing := quatHomeo D ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F)))
  have hU_ad_nhds : U_ad ∈ nhds (0 : D.AdelicRing) :=
    (IsOpen.preimage (quatHomeo D).continuous (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô)).mem_nhds
      fun k _ ↦ by rw [show quatHomeo D (0 : D.AdelicRing) k = 0 from (by fin_cases k <;> simp [quatHomeo])]; exact zero_mem _
  obtain ⟨N₀, hN₀, hN₀_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F (hcpt_Kq.image Units.continuous_val) hU_ad_nhds
  obtain ⟨A_B, y_minB, hyB, hB_sub⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hB_cpt
  obtain ⟨A_C, y_minC, hyC, hC_sub⟩ := UpperHalfPlane.subset_verticalStrip_of_isCompact hC_cpt
  have hmB := hB_cpt.exists_isMaxOn hB_ne UpperHalfPlane.continuous_im.continuousOn
  have hmC := hC_cpt.exists_isMaxOn hC_ne UpperHalfPlane.continuous_im.continuousOn
  let y_maxB : ℝ := hmB.choose.im
  let y_maxC : ℝ := hmC.choose.im
  let A_bd := max A_B A_C + 1; let y_min := min y_minB y_minC; let y_max := max y_maxB y_maxC + 1
  have hy_min_pos : 0 < y_min := lt_min hyB hyC
  have hy_max_pos : 0 < y_max := by
    have : 0 ≤ max y_maxB y_maxC := le_max_of_le_left hmB.choose.im_pos.le
    linarith
  have him_leB : ∀ z ∈ B, z.im ≤ y_max := fun z hz ↦ by
    have hle : z.im ≤ y_maxB := hmB.choose_spec.2 hz
    dsimp [y_max]; linarith [le_max_left y_maxB y_maxC]
  have him_leC : ∀ z ∈ C, z.im ≤ y_max := fun z hz ↦ by
    have hle : z.im ≤ y_maxC := hmC.choose_spec.2 hz
    dsimp [y_max]; linarith [le_max_right y_maxB y_maxC]
  let φ₀ := Classical.choice hsplit
  let M_mat : ℝ := max (√(c_max * y_max / y_min) / y_min) (max (√(c_max * y_max / y_min) * (1 + A_bd / y_min))
    (max ((y_max * ((√(c_max * y_max / y_min) / y_min) * A_bd + √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
      A_bd * ((√(c_max * y_max / y_min) / y_min) * y_max)) / y_min)
      ((A_bd + y_max) * ((√(c_max * y_max / y_min) / y_min) * (A_bd + y_max) +
        √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
        ((y_max * ((√(c_max * y_max / y_min) / y_min) * A_bd + √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
          A_bd * ((√(c_max * y_max / y_min) / y_min) * y_max)) / y_min) * (A_bd + y_max))))
  let Eij : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := fun r c i j ↦ if i = r ∧ j = c then 1 else 0
  let C_φ0 : ℝ := ∑ r : Fin 2, ∑ c : Fin 2, max |(φ₀.symm (Eij r c)).re|
    (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|))
  let c_τ (τ : InfinitePlace F) : ℝ := min 1 (min (-realEmb τ D.a) (min (-realEmb τ D.b) (realEmb τ D.a * realEmb τ D.b)))
  have hc_pos_ram (τ : {τ : InfinitePlace F // τ ≠ τ₀}) : 0 < c_τ τ.1 := by
    have hle : realEmb τ.1 D.a ≤ 0 ∧ realEmb τ.1 D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ.1] using hcurve.2 τ.1 τ.2
    have ha := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha); have hb := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
    exact lt_min zero_lt_one (lt_min (neg_pos.mpr ha) (lt_min (neg_pos.mpr hb) (mul_pos_of_neg_of_neg ha hb)))
  have hne_ram : (Finset.univ : Finset {τ : InfinitePlace F // τ ≠ τ₀}).Nonempty := ⟨⟨τ₁, hτ₁_ne⟩, Finset.mem_univ _⟩
  let c₀_ram := Finset.univ.inf' hne_ram fun τ ↦ c_τ τ.1
  have hc₀_pos : 0 < c₀_ram := (Finset.lt_inf'_iff hne_ram).mpr fun τ _ ↦ hc_pos_ram τ
  let R_ram : ℝ := √(c_max / c₀_ram)
  let B_bound : ℝ := (N₀ : ℝ) * max (M_mat * C_φ0) R_ram
  let A₀ : Set F := {y : F | IsIntegral ℤ y ∧ ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B_bound}
  have hA₀_fin : A₀.Finite := NumberField.Embeddings.finite_of_norm_le F ℂ B_bound
  have hbd_fn (γ : D.Carrierˣ) (hγ : γ ∈ indefFinSet D τ₀ hsplit K B C c_max q) (x : F)
      (hx : x = γ.val.re ∨ x = γ.val.imI ∨ x = γ.val.imJ ∨ x = γ.val.imK) (φ : F →+* ℂ) :
      ‖φ ((N₀ : F) * x)‖ ≤ B_bound := by
    let τ := InfinitePlace.mk φ
    have hnorm : ‖φ ((N₀ : F) * x)‖ = (N₀ : ℝ) * |realEmb τ x| := by
      rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
      congr 1; rw [show ‖φ x‖ = τ x from rfl, ← InfinitePlace.norm_embedding_of_isReal (IsTotallyReal.isReal τ), Real.norm_eq_abs]; rfl
    rw [hnorm]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N₀)
    by_cases hτ : τ = τ₀
    · rw [hτ]
      obtain ⟨z, hzB, hwC⟩ := hγ.2.2; let w' := (D.toGL2Real τ₀ hsplit γ) • z
      let A := (D.toGL2Real τ₀ hsplit γ).val
      have hdetA : A.det = realEmb τ₀ (D.nrd γ.val) := by
        change (φ₀ (quatMap (realEmb τ₀) γ.val)).det = _; rw [algEquiv_det_eq_quatNrd']; simp [quatNrd, quatMap]
      have hdet_pos : 0 < A.det := hdetA ▸ (hγ.2.1 τ₀).1
      have hdet_ub : A.det ≤ c_max := hdetA ▸ (hγ.2.1 τ₀).2
      have hden_ub : Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) ≤ c_max * y_max / y_min := by
        have him := UpperHalfPlane.im_smul_eq_div_normSq (g := D.toGL2Real τ₀ hsplit γ) (z := z)
        change w'.im = |A.det| * z.im / Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) at him
        have hw_im : y_min ≤ w'.im := (min_le_right y_minB y_minC).trans (hC_sub hwC).2
        have hz_im : z.im ≤ y_max := him_leB z hzB
        rw [abs_of_pos hdet_pos] at him
        have hp : 0 < Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) := by
          rw [Complex.normSq_pos]; exact UpperHalfPlane.denom_ne_zero _ _
        rw [him, le_div_iff₀ hp] at hw_im
        exact (le_div_iff₀ hy_min_pos).mpr ((mul_comm _ y_min).le.trans (hw_im.trans (mul_le_mul hdet_ub hz_im z.im_pos.le hc_max_pos.le)))
      have hc10 : |A 1 0| ≤ √(c_max * y_max / y_min) / y_min := by
        have h1 : (A 1 0 * z.im) ^ 2 ≤ c_max * y_max / y_min := (UpperHalfPlane.c_mul_im_sq_le_normSq_denom _ _).trans hden_ub
        have h2 : |A 1 0| * z.im ≤ √(c_max * y_max / y_min) := by
          rw [← abs_of_pos z.im_pos, ← abs_mul, ← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt h1
        have hz_lb : y_min ≤ z.im := (min_le_left y_minB y_minC).trans (hB_sub hzB).2
        exact (le_div_iff₀ hy_min_pos).mpr ((mul_le_mul_of_nonneg_left hz_lb (abs_nonneg _)).trans h2)
      have hden_re : |A 1 0 * z.re + A 1 1| ≤ √(c_max * y_max / y_min) := by
        have hre : (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z).re = A 1 0 * z.re + A 1 1 := by
          simp [UpperHalfPlane.denom, A]
        have h1 : (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z).re ^ 2 ≤
            Complex.normSq (UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z) := by
          rw [Complex.normSq_apply, sq]; exact le_add_of_nonneg_right (mul_self_nonneg _)
        rw [← hre, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (h1.trans hden_ub)
      have hc11 : |A 1 1| ≤ √(c_max * y_max / y_min) * (1 + A_bd / y_min) := by
        have hz_re : |z.re| ≤ A_bd := (hB_sub hzB).1.trans (by dsimp [A_bd]; linarith [le_max_left A_B A_C])
        have h1 : |A 1 1| ≤ |A 1 0 * z.re + A 1 1| + |A 1 0| * |z.re| := by
          simpa [abs_mul] using abs_sub (A 1 0 * z.re + A 1 1) (A 1 0 * z.re)
        calc |A 1 1| ≤ √(c_max * y_max / y_min) + (√(c_max * y_max / y_min) / y_min) * A_bd :=
            h1.trans (add_le_add hden_re (mul_le_mul hc10 hz_re (abs_nonneg _) (by positivity)))
          _ = _ := by ring
      have hmob : (A 0 0 : ℂ) * z + A 0 1 = (w' : ℂ) * ((A 1 0 : ℂ) * z + A 1 1) := by
        have hcoe := UpperHalfPlane.coe_smul_of_det_pos hdet_pos z
        change (w' : ℂ) = UpperHalfPlane.num (D.toGL2Real τ₀ hsplit γ) z / UpperHalfPlane.denom (D.toGL2Real τ₀ hsplit γ) z at hcoe
        have hmul := (eq_div_iff (UpperHalfPlane.denom_ne_zero (D.toGL2Real τ₀ hsplit γ) z)).mp hcoe
        simpa [UpperHalfPlane.num, UpperHalfPlane.denom, A] using hmul.symm
      have hA_entry (r c : Fin 2) : |A r c| ≤ M_mat := by
        have hz_re : |z.re| ≤ A_bd := (hB_sub hzB).1.trans (by dsimp [A_bd]; linarith [le_max_left A_B A_C])
        have hA_bd_nn : 0 ≤ A_bd := (abs_nonneg z.re).trans hz_re
        have hc00 : |A 0 0| ≤ (y_max * ((√(c_max * y_max / y_min) / y_min) * A_bd + √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
            A_bd * ((√(c_max * y_max / y_min) / y_min) * y_max)) / y_min := by
          have him_eq := congrArg Complex.im hmob
          simp only [Complex.add_im, Complex.mul_im, Complex.add_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
            zero_mul, sub_zero, add_zero] at him_eq
          have hz_lb : y_min ≤ z.im := (min_le_left y_minB y_minC).trans (hB_sub hzB).2
          have hw_re : |w'.re| ≤ A_bd := (hC_sub hwC).1.trans (by dsimp [A_bd]; linarith [le_max_right A_B A_C])
          have h1 : |A 0 0| * z.im ≤ |w'.im| * (|A 1 0| * |z.re| + |A 1 1|) + |w'.re| * (|A 1 0| * z.im) := by
            conv_lhs => rw [← abs_of_pos z.im_pos, ← abs_mul, him_eq]
            calc |w'.re * (A 1 0 * z.im) + w'.im * (A 1 0 * z.re + A 1 1)|
                ≤ |w'.re * (A 1 0 * z.im)| + |w'.im * (A 1 0 * z.re + A 1 1)| := abs_add_le _ _
              _ = |w'.im| * |A 1 0 * z.re + A 1 1| + |w'.re| * (|A 1 0| * z.im) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_of_pos z.im_pos, add_comm]
              _ ≤ |w'.im| * (|A 1 0| * |z.re| + |A 1 1|) + |w'.re| * (|A 1 0| * z.im) := by
                  gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul])
          have h2 : |A 0 0| * y_min ≤ y_max * ((√(c_max * y_max / y_min) / y_min) * A_bd +
              √(c_max * y_max / y_min) * (1 + A_bd / y_min)) + A_bd * ((√(c_max * y_max / y_min) / y_min) * y_max) := by
            calc |A 0 0| * y_min ≤ |A 0 0| * z.im := mul_le_mul_of_nonneg_left hz_lb (abs_nonneg _)
              _ ≤ _ := h1.trans (add_le_add
                  (mul_le_mul (by rw [abs_of_pos w'.im_pos]; exact him_leC w' hwC)
                    (add_le_add (mul_le_mul hc10 hz_re (abs_nonneg _) (by positivity)) hc11) (by positivity) hy_max_pos.le)
                  (mul_le_mul hw_re (mul_le_mul hc10 (him_leB z hzB) z.im_pos.le (by positivity))
                    (by positivity) hA_bd_nn))
          exact (le_div_iff₀ hy_min_pos).mpr h2
        have hc01 : |A 0 1| ≤ (A_bd + y_max) * ((√(c_max * y_max / y_min) / y_min) * (A_bd + y_max) +
            √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
            ((y_max * ((√(c_max * y_max / y_min) / y_min) * A_bd + √(c_max * y_max / y_min) * (1 + A_bd / y_min)) +
              A_bd * ((√(c_max * y_max / y_min) / y_min) * y_max)) / y_min) * (A_bd + y_max) := by
          have hz_n : ‖(z : ℂ)‖ ≤ A_bd + y_max := (Complex.norm_le_abs_re_add_abs_im z).trans
            (add_le_add ((hB_sub hzB).1.trans (by dsimp [A_bd]; linarith [le_max_left A_B A_C]))
              (by change |(z : ℂ).im| ≤ y_max; rw [UpperHalfPlane.coe_im, abs_of_pos z.im_pos]; exact him_leB z hzB))
          have hw_n : ‖(w' : ℂ)‖ ≤ A_bd + y_max := (Complex.norm_le_abs_re_add_abs_im w').trans
            (add_le_add ((hC_sub hwC).1.trans (by dsimp [A_bd]; linarith [le_max_right A_B A_C]))
              (by change |(w' : ℂ).im| ≤ y_max; rw [UpperHalfPlane.coe_im, abs_of_pos w'.im_pos]; exact him_leC w' hwC))
          have h01 : |A 0 1| ≤ ‖(w' : ℂ)‖ * (|A 1 0| * ‖(z : ℂ)‖ + |A 1 1|) + |A 0 0| * ‖(z : ℂ)‖ := by
            have h_sub := norm_sub_le ((w' : ℂ) * ((A 1 0 : ℂ) * z + A 1 1)) ((A 0 0 : ℂ) * z)
            rw [← eq_sub_of_add_eq' hmob] at h_sub
            have hna01 : ‖((A 0 1 : ℝ) : ℂ)‖ = |A 0 1| := Complex.norm_real _
            have hna00 : ‖((A 0 0 : ℝ) : ℂ)‖ = |A 0 0| := Complex.norm_real _
            have hna10 : ‖((A 1 0 : ℝ) : ℂ)‖ = |A 1 0| := Complex.norm_real _
            have hna11 : ‖((A 1 1 : ℝ) : ℂ)‖ = |A 1 1| := Complex.norm_real _
            calc |A 0 1| = ‖((A 0 1 : ℝ) : ℂ)‖ := hna01.symm
              _ ≤ ‖(w' : ℂ) * ((A 1 0 : ℂ) * z + A 1 1)‖ + ‖(A 0 0 : ℂ) * z‖ := h_sub
              _ = ‖(w' : ℂ)‖ * ‖(A 1 0 : ℂ) * z + A 1 1‖ + |A 0 0| * ‖(z : ℂ)‖ := by rw [norm_mul, norm_mul, hna00]
              _ ≤ ‖(w' : ℂ)‖ * (|A 1 0| * ‖(z : ℂ)‖ + |A 1 1|) + |A 0 0| * ‖(z : ℂ)‖ := by
                  gcongr; exact (norm_add_le _ _).trans (by rw [norm_mul, hna10, hna11])
          exact h01.trans (add_le_add (mul_le_mul hw_n (add_le_add (mul_le_mul hc10 hz_n (norm_nonneg _) (by positivity)) hc11)
            (by positivity) (by positivity)) (mul_le_mul hc00 hz_n (norm_nonneg _) (by positivity)))
        fin_cases r <;> fin_cases c
        · exact hc00.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · exact hc01.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        · exact hc10.trans (le_max_left _ _)
        · exact hc11.trans ((le_max_left _ _).trans (le_max_right _ _))
      have hq_eq : quatMap (realEmb τ₀) γ.val = ∑ r : Fin 2, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c) := by
        have hmat : A = ∑ r : Fin 2, ∑ c : Fin 2, A r c • Eij r c := by
          ext i j
          simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          fin_cases i <;> fin_cases j <;> simp [Eij]
        calc quatMap (realEmb τ₀) γ.val = φ₀.symm (φ₀ (quatMap (realEmb τ₀) γ.val)) := (φ₀.symm_apply_apply _).symm
          _ = φ₀.symm A := rfl
          _ = φ₀.symm (∑ r : Fin 2, ∑ c : Fin 2, A r c • Eij r c) := congrArg φ₀.symm hmat
          _ = ∑ r : Fin 2, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c) := by simp_rw [map_sum, map_smul]
      have hcoord_le : |realEmb τ₀ x| ≤ M_mat * C_φ0 := by
        have hsum_le (f : D.atInfPlace τ₀ → ℝ) (hf_add : ∀ u v, f (u + v) = f u + f v)
            (hf_smul : ∀ (c : ℝ) u, f (c • u) = c * f u) (hf_le : ∀ r c, |f (φ₀.symm (Eij r c))| ≤
              max |(φ₀.symm (Eij r c)).re| (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|))) :
            |f (quatMap (realEmb τ₀) γ.val)| ≤ M_mat * C_φ0 := by
          rw [hq_eq]
          have hlin_sum : ∀ s : Finset (Fin 2), f (∑ r ∈ s, ∑ c : Fin 2, A r c • φ₀.symm (Eij r c)) =
              ∑ r ∈ s, ∑ c : Fin 2, A r c * f (φ₀.symm (Eij r c)) := by
            intro s; induction s using Finset.induction_on with
            | empty => simpa using (show f 0 = 0 by have := hf_smul 0 0; simpa using this)
            | @insert a s ha ih =>
              rw [Finset.sum_insert ha, hf_add, ih, Finset.sum_insert ha]; congr 1
              clear ih ha; induction (Finset.univ : Finset (Fin 2)) using Finset.induction_on with
              | empty => simpa using (show f 0 = 0 by have := hf_smul 0 0; simpa using this)
              | @insert b t hb ih2 => rw [Finset.sum_insert hb, hf_add, hf_smul, ih2, Finset.sum_insert hb]
          rw [hlin_sum]
          calc |∑ r : Fin 2, ∑ c : Fin 2, A r c * f (φ₀.symm (Eij r c))|
              ≤ ∑ r : Fin 2, ∑ c : Fin 2, |A r c| * |f (φ₀.symm (Eij r c))| :=
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ by rw [abs_mul]))
            _ ≤ ∑ r : Fin 2, ∑ c : Fin 2, M_mat * max |(φ₀.symm (Eij r c)).re|
                  (max |(φ₀.symm (Eij r c)).imI| (max |(φ₀.symm (Eij r c)).imJ| |(φ₀.symm (Eij r c)).imK|)) :=
                Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
                  mul_le_mul (hA_entry r c) (hf_le r c) (abs_nonneg _) (by linarith [abs_nonneg (A 1 0), hA_entry 1 0])
            _ = M_mat * C_φ0 := by dsimp [C_φ0]; simp_rw [← Finset.mul_sum]
        rcases hx with rfl | rfl | rfl | rfl
        · exact hsum_le (fun q ↦ q.re) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ le_max_left _ _
        · exact hsum_le (fun q ↦ q.imI) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_left _ _).trans (le_max_right _ _)
        · exact hsum_le (fun q ↦ q.imJ) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        · exact hsum_le (fun q ↦ q.imK) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      exact hcoord_le.trans (le_max_left _ _)
    · have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hcurve.2 τ hτ
      have ha := lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha); have hb := lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
      have ha' := (neg_pos.mpr ha).le; have hb' := (neg_pos.mpr hb).le; have hab' := (mul_pos_of_neg_of_neg ha hb).le
      have hre : realEmb τ (D.nrd γ.val) = (realEmb τ γ.val.re) ^ 2 + (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 +
          (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 + (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 := by
        simp [QuatAlg.nrd, quatNrd]; ring
      have hc₀_le : c₀_ram ≤ c_τ τ := Finset.inf'_le (fun τ' : {τ' // τ' ≠ τ₀} ↦ c_τ τ'.1) (Finset.mem_univ ⟨τ, hτ⟩)
      have hsq : c₀_ram * (realEmb τ x) ^ 2 ≤ c_max := by
        have hM := (hγ.2.1 τ).2
        rcases hx with rfl | rfl | rfl | rfl
        · have hc := hc₀_le.trans (min_le_left _ _); have h1 : (realEmb τ γ.val.re) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.re)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans (min_le_left _ _)); have h1 : (-realEmb τ D.a) * (realEmb τ γ.val.imI) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imI)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))); have h1 : (-realEmb τ D.b) * (realEmb τ γ.val.imJ) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hab' (sq_nonneg (realEmb τ γ.val.imK))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imJ)]
        · have hc := hc₀_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))); have h1 : (realEmb τ D.a * realEmb τ D.b) * (realEmb τ γ.val.imK) ^ 2 ≤ realEmb τ (D.nrd γ.val) := by rw [hre]; nlinarith [sq_nonneg (realEmb τ γ.val.re), mul_nonneg ha' (sq_nonneg (realEmb τ γ.val.imI)), mul_nonneg hb' (sq_nonneg (realEmb τ γ.val.imJ))]
          nlinarith [sq_nonneg (realEmb τ γ.val.imK)]
      have habs : |realEmb τ x| ≤ R_ram := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt ((le_div_iff₀' hc₀_pos).mpr hsq)
      exact habs.trans (le_max_right _ _)
  let embed : D.Carrierˣ → F × F × F × F := fun γ ↦
    ((N₀ : F) * γ.val.re, (N₀ : F) * γ.val.imI, (N₀ : F) * γ.val.imJ, (N₀ : F) * γ.val.imK)
  have hinj : Function.Injective embed := fun γ₁ γ₂ h ↦ Units.ext (QuaternionAlgebra.ext
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg Prod.fst h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.1) h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.2.1) h))
    (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hN₀) (congrArg (fun p ↦ p.2.2.2) h)))
  refine Set.Finite.of_finite_image ((hA₀_fin.prod (hA₀_fin.prod (hA₀_fin.prod hA₀_fin))).subset ?_) hinj.injOn
  rintro _ ⟨γ, hγ, rfl⟩
  have hN_int : IsIntegral ℤ ((N₀ : F) * γ.val.re) ∧ IsIntegral ℤ ((N₀ : F) * γ.val.imI) ∧
      IsIntegral ℤ ((N₀ : F) * γ.val.imJ) ∧ IsIntegral ℤ ((N₀ : F) * γ.val.imK) := by
    have hc (k : Fin 4) : quatHomeo D ((N₀ : New.𝔸f F) • (D.diagEmb γ : D.AdelicRing)) k ∈ New.Ô F :=
      hN₀_mem (D.diagEmb γ : D.AdelicRing) ⟨D.diagEmb γ, hγ.1, rfl⟩ k trivial
    refine ⟨New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_,
      New.algebraMap_mem_Ô.mp ?_, New.algebraMap_mem_Ô.mp ?_⟩
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 0
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 1
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 2
    · simpa [quatHomeo, QuatAlg.diagEmb, quatMap, Algebra.smul_def] using hc 3
  exact ⟨⟨hN_int.1, hbd_fn γ hγ _ (Or.inl rfl)⟩, ⟨hN_int.2.1, hbd_fn γ hγ _ (Or.inr (Or.inl rfl))⟩,
    ⟨hN_int.2.2.1, hbd_fn γ hγ _ (Or.inr (Or.inr (Or.inl rfl)))⟩, ⟨hN_int.2.2.2, hbd_fn γ hγ _ (Or.inr (Or.inr (Or.inr rfl)))⟩⟩


end Lib.HilbertGalois
