module

public import Lib.HilbertGalois.Quaternion.IndefQuatDefs
import Lib.HilbertGalois.Quaternion.AdelicOrder
import Lib.HilbertGalois.Quaternion.IndefCompactBase
import Lib.HilbertGalois.Quaternion.IndefTraceFormulaP12
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Algebra.Group.Units

@[expose] public section
noncomputable section

open Complex MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate ENNReal Matrix NNReal nonZeroDivisors NumberField

namespace Lib.HilbertGalois.ITF

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [Field F] [NumberField F] [IsTotallyReal F] in
lemma gl2_elliptic_fixed_mat_bound {A_bd y_min y_max : ℝ} (hy_min : 0 < y_min)
    {M : GL (Fin 2) ℝ} (hM : 0 < (M.det : ℝ))
    {z : UpperHalfPlane} (hz : M • z = z)
    (hz_lo : y_min ≤ z.im) (hz_hi : z.im ≤ y_max) (hz_re : |z.re| ≤ A_bd) (r c : Fin 2) :
    |M.1 r c| ≤ 4 * (1 + A_bd + y_max) * ((y_max + 1 + A_bd) / y_min) * Real.sqrt (M.det : ℝ) := by
  let B_mat : Matrix (Fin 2) (Fin 2) ℝ := !![z.im, z.re; 0, 1]
  have hB_det : B_mat.det = z.im := by simp [B_mat, Matrix.det_fin_two]
  let B_z : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mk'' B_mat (hB_det ▸ isUnit_iff_ne_zero.mpr z.im_pos.ne')
  have hB_smul : B_z • UpperHalfPlane.I = z := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.coe_smul_of_det_pos (by simp [B_z, hB_det, z.im_pos])]
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, B_z, Matrix.GeneralLinearGroup.val_mk'', B_mat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, zero_mul,
      Complex.ofReal_one, zero_add, div_one, UpperHalfPlane.coe_I]
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im]
  let X : GL (Fin 2) ℝ := B_z⁻¹ * M * B_z
  have hX_det : (X.det : ℝ) = (M.det : ℝ) := by
    simp only [X, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    rw [mul_comm _ (M.det : ℝ), mul_assoc, inv_mul_cancel₀ B_z.det.ne_zero, mul_one]
  have hX_pos : 0 < (X.det : ℝ) := hX_det ▸ hM
  have hX_fix : X • UpperHalfPlane.I = UpperHalfPlane.I := by
    change (B_z⁻¹ * M * B_z) • UpperHalfPlane.I = UpperHalfPlane.I
    rw [mul_smul, mul_smul, hB_smul, hz, ← hB_smul, inv_smul_smul]
  have hX_entry : X.1 0 0 = X.1 1 1 ∧ X.1 0 1 = -X.1 1 0 := by
    have hdz := UpperHalfPlane.denom_ne_zero X UpperHalfPlane.I
    have h1 := congrArg UpperHalfPlane.coe hX_fix
    rw [UpperHalfPlane.coe_smul_of_det_pos hX_pos, div_eq_iff hdz] at h1
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, UpperHalfPlane.coe_I] at h1
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, zero_mul, mul_zero, mul_one, sub_zero, zero_add, Complex.add_im, Complex.mul_im,
      add_zero] at hre him
    exact ⟨by linarith only [him], by linarith only [hre]⟩
  have hX_sq : (X.1 0 0) ^ 2 + (X.1 1 0) ^ 2 = (M.det : ℝ) := by
    rw [← hX_det, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hX_entry.1, hX_entry.2]
    ring
  have hX_bd (k l : Fin 2) : |X.1 k l| ≤ Real.sqrt (M.det : ℝ) := by
    have hX_sq' : (X.1 1 1) ^ 2 + (X.1 1 0) ^ 2 = (M.det : ℝ) := hX_entry.1 ▸ hX_sq
    have hsq : (X.1 k l) ^ 2 ≤ (M.det : ℝ) := by
      have h00 : X.1 0 0 ^ 2 ≤ (M.det : ℝ) := by linarith only [sq_nonneg (X.1 1 0), hX_sq]
      have h11 : X.1 1 1 ^ 2 ≤ (M.det : ℝ) := by rw [← hX_entry.1]; exact h00
      have h10 : X.1 1 0 ^ 2 ≤ (M.det : ℝ) := by linarith only [sq_nonneg (X.1 0 0), hX_sq]
      have h01 : X.1 0 1 ^ 2 ≤ (M.det : ℝ) := by rw [hX_entry.2, neg_sq]; exact h10
      fin_cases k <;> fin_cases l <;> assumption
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
  have hB_bd (i j : Fin 2) : |B_z.1 i j| ≤ 1 + A_bd + y_max := by
    have hy0 : 0 ≤ y_max := hy_min.le.trans hz_lo |>.trans hz_hi
    have ha0 : 0 ≤ A_bd := (abs_nonneg _).trans hz_re
    fin_cases i <;> fin_cases j <;> simp [B_z, B_mat, abs_of_pos z.im_pos] <;>
      linarith only [hz_hi, hz_re, hy0, ha0]
  have hBinv_eq : B_z⁻¹.1 = !![z.im⁻¹, -z.re / z.im; 0, 1] := by
    have hmul : B_mat * !![z.im⁻¹, -z.re / z.im; 0, 1] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [B_mat, Matrix.mul_apply, Fin.sum_univ_two, z.im_pos.ne']
      field_simp [z.im_pos.ne']; ring
    have h2 : B_z.1 * !![z.im⁻¹, -z.re / z.im; 0, 1] = 1 := hmul
    have h3 : B_z⁻¹.1 * (B_z.1 * !![z.im⁻¹, -z.re / z.im; 0, 1]) = B_z⁻¹.1 * 1 :=
      congrArg (B_z⁻¹.1 * ·) h2
    rw [← Matrix.mul_assoc, show B_z⁻¹.1 * B_z.1 = 1 by simp, Matrix.one_mul, Matrix.mul_one] at h3
    exact h3.symm
  have hBinv_bd (i j : Fin 2) : |B_z⁻¹.1 i j| ≤ (y_max + 1 + A_bd) / y_min := by
    have hy0 : 0 ≤ y_max := hy_min.le.trans hz_lo |>.trans hz_hi
    have ha0 : 0 ≤ A_bd := (abs_nonneg _).trans hz_re
    have him_abs : |z.im| = z.im := abs_of_pos z.im_pos
    rw [hBinv_eq]
    fin_cases i <;> fin_cases j <;> simp [him_abs]
    · rw [inv_eq_one_div]
      exact div_le_div₀ (by linarith) (by linarith) hy_min hz_lo
    · rw [abs_div, abs_neg, him_abs]
      exact (div_le_div_of_nonneg_right (by linarith only [hz_re, hy0]) z.im_pos.le).trans
        (div_le_div_of_nonneg_left (by linarith only [hz_re, hy0, abs_nonneg z.re]) hy_min hz_lo)
    · positivity
    · exact (le_div_iff₀ hy_min).mpr (by linarith only [hz_lo, hz_hi, ha0])
  have hM_eq : M = B_z * X * B_z⁻¹ := by simp [X, mul_assoc]
  conv_lhs => rw [hM_eq]
  change |((B_z.1 * X.1) * B_z⁻¹.1) r c| ≤ _
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  have htri4 : ∀ x₁ x₂ x₃ x₄ : ℝ, |x₁ + x₂ + (x₃ + x₄)| ≤ |x₁| + |x₂| + |x₃| + |x₄| := fun x₁ x₂ x₃ x₄ ↦ by
    linarith [abs_add_le (x₁ + x₂) (x₃ + x₄), abs_add_le x₁ x₂, abs_add_le x₃ x₄]
  have hterm (k l : Fin 2) : |B_z.1 r k * X.1 k l * B_z⁻¹.1 l c| ≤
      (1 + A_bd + y_max) * ((y_max + 1 + A_bd) / y_min) * Real.sqrt (M.det : ℝ) := by
    rw [abs_mul, abs_mul]
    calc |B_z.1 r k| * |X.1 k l| * |B_z⁻¹.1 l c|
        ≤ (1 + A_bd + y_max) * Real.sqrt (M.det : ℝ) * ((y_max + 1 + A_bd) / y_min) :=
          mul_le_mul (mul_le_mul (hB_bd r k) (hX_bd k l) (abs_nonneg _) (by
            have := (abs_nonneg _).trans (hB_bd r k); exact this))
            (hBinv_bd l c) (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hB_bd r k)) (Real.sqrt_nonneg _))
      _ = _ := by ring
  calc |(B_z.1 r 0 * X.1 0 0 + B_z.1 r 1 * X.1 1 0) * B_z⁻¹.1 0 c +
        (B_z.1 r 0 * X.1 0 1 + B_z.1 r 1 * X.1 1 1) * B_z⁻¹.1 1 c|
      = |B_z.1 r 0 * X.1 0 0 * B_z⁻¹.1 0 c + B_z.1 r 1 * X.1 1 0 * B_z⁻¹.1 0 c +
          (B_z.1 r 0 * X.1 0 1 * B_z⁻¹.1 1 c + B_z.1 r 1 * X.1 1 1 * B_z⁻¹.1 1 c)| := by
        congr 1; ring
    _ ≤ |B_z.1 r 0 * X.1 0 0 * B_z⁻¹.1 0 c| + |B_z.1 r 1 * X.1 1 0 * B_z⁻¹.1 0 c| +
          |B_z.1 r 0 * X.1 0 1 * B_z⁻¹.1 1 c| + |B_z.1 r 1 * X.1 1 1 * B_z⁻¹.1 1 c| := htri4 _ _ _ _
    _ ≤ 4 * ((1 + A_bd + y_max) * ((y_max + 1 + A_bd) / y_min) * Real.sqrt (M.det : ℝ)) := by
        linarith only [hterm 0 0, hterm 1 0, hterm 0 1, hterm 1 1]
    _ = _ := by ring

omit [IsTotallyReal F] in
lemma adelic_norm_le_of_mem_compact (D : QuatAlg F) {C_ad : Set D.QuatAdelic}
    (hC_ad : IsCompact C_ad) :
    ∃ (N₁ N₂ : ℕ) (d : 𝓞 F) (N_max : ℝ), 0 < N₁ ∧ 0 < N₂ ∧ d ≠ 0 ∧ 0 < N_max ∧
      ∀ (x : D.QuatAdelic) (γ : D.Carrierˣ) (g : D.QuatAdelic),
        x ∈ C_ad → x = g⁻¹ * D.diagEmb γ * g →
        IsIntegral ℤ ((N₁ : F) * D.trd γ.val) ∧
        IsIntegral ℤ ((d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd γ.val) ∧
        |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ N_max := by
  let _ := isTopologicalRing_adelicRing D
  let _ := continuousSMul_adelicRing D
  let U_ad : Set D.AdelicRing := quatHomeo D ⁻¹' (Set.univ.pi fun _ : Fin 4 ↦ (New.Ô F : Set (New.𝔸f F)))
  have hU_ad_nhds : U_ad ∈ nhds (0 : D.AdelicRing) :=
    (IsOpen.preimage (quatHomeo D).continuous (isOpen_set_pi Set.finite_univ fun _ _ ↦ New.isOpen_Ô)).mem_nhds
      fun k _ ↦ by rw [show quatHomeo D (0 : D.AdelicRing) k = 0 from (by fin_cases k <;> simp [quatHomeo])]; exact zero_mem _
  obtain ⟨N₁, hN₁, hN₁_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F (hC_ad.image Units.continuous_val) hU_ad_nhds
  obtain ⟨N₂, hN₂, hN₂_mem⟩ := New.exists_natCast_smul_mem_of_isCompact F
    ((hC_ad.image continuous_inv).image Units.continuous_val) hU_ad_nhds
  obtain ⟨d, da', db', hd0, hda', hdb'⟩ := exists_quatBox_denom D
  let N_max : ℝ := max 1 |(Algebra.norm ℚ ((d : F) ^ 2 * (N₂ : F) ^ 2) : ℝ)|
  refine ⟨N₁, N₂, d, N_max, Nat.pos_of_ne_zero hN₁, Nat.pos_of_ne_zero hN₂, hd0, by positivity,
    fun x γ g hx hxeq ↦ ?_⟩
  have htrd_c (a b : D.AdelicRing) : quatTrd (a * b) = quatTrd (b * a) := by simp [quatTrd]; ring
  have htr_x : quatTrd x.val = algebraMap F (New.𝔸f F) (D.trd γ.val) := by
    have heq : x.val = (g⁻¹ : D.QuatAdelic).val * (D.diagEmb γ : D.AdelicRing) * g.val := by
      rw [hxeq]; rfl
    rw [heq, htrd_c _ g.val, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    simp [QuatAlg.diagEmb, QuatAlg.trd, quatTrd, quatMap, map_mul, map_ofNat]
  have hnrd_x : D.adelicNrd x = D.adelicNrd (D.diagEmb γ) := by
    rw [hxeq, map_mul, map_mul, map_inv, mul_assoc, mul_comm (D.adelicNrd (D.diagEmb γ)),
      ← mul_assoc, inv_mul_cancel, one_mul]
  have hnrd_diag : D.adelicNrd (D.diagEmb γ) =
      New.principalIdele (Units.mk0 (D.nrd γ.val) (unit_nrd_ne_zero D γ)) := by
    apply Units.ext
    change quatNrd (quatMap (algebraMap F (New.𝔸f F)) γ.val) = _
    simp [QuatAlg.nrd, quatNrd, quatMap]
  have hmem_Ô (N : ℕ) (S_ad : Set D.QuatAdelic)
      (hN_mem : ∀ y ∈ (fun u : D.QuatAdelic ↦ (u : D.AdelicRing)) '' S_ad, (N : New.𝔸f F) • y ∈ U_ad)
      (y : D.QuatAdelic) (hy : y ∈ S_ad) :
      algebraMap F (New.𝔸f F) ((d : F) ^ 2 * (N : F) ^ 2) * (D.adelicNrd y).val ∈ New.Ô F := by
    have hq (i : Fin 4) : quatHomeo D ((N : New.𝔸f F) • y.val) i ∈ New.Ô F := hN_mem y.val ⟨y, hy, rfl⟩ i trivial
    let u0 := quatHomeo D ((N : New.𝔸f F) • y.val) 0
    let u1 := quatHomeo D ((N : New.𝔸f F) • y.val) 1
    let u2 := quatHomeo D ((N : New.𝔸f F) • y.val) 2
    let u3 := quatHomeo D ((N : New.𝔸f F) • y.val) 3
    have hu0 : u0 = (N : New.𝔸f F) * y.val.re := by simp [u0, quatHomeo, Algebra.smul_def]
    have hu1 : u1 = (N : New.𝔸f F) * y.val.imI := by simp [u1, quatHomeo, Algebra.smul_def]
    have hu2 : u2 = (N : New.𝔸f F) * y.val.imJ := by simp [u2, quatHomeo, Algebra.smul_def]
    have hu3 : u3 = (N : New.𝔸f F) * y.val.imK := by simp [u3, quatHomeo, Algebra.smul_def]
    let dA : New.𝔸f F := algebraMap (𝓞 F) (New.𝔸f F) d
    let daA : New.𝔸f F := algebraMap (𝓞 F) (New.𝔸f F) da'
    let dbA : New.𝔸f F := algebraMap (𝓞 F) (New.𝔸f F) db'
    have hdA : dA ∈ New.Ô F := New.coe_mem_Ô d
    have hdaA : daA ∈ New.Ô F := New.coe_mem_Ô da'
    have hdbA : dbA ∈ New.Ô F := New.coe_mem_Ô db'
    have hda_eq : dA * algebraMap F (New.𝔸f F) D.a = daA := by
      rw [show dA = algebraMap F (New.𝔸f F) (d : F) from rfl, ← map_mul, hda']; rfl
    have hdb_eq : dA * algebraMap F (New.𝔸f F) D.b = dbA := by
      rw [show dA = algebraMap F (New.𝔸f F) (d : F) from rfl, ← map_mul, hdb']; rfl
    have heq : algebraMap F (New.𝔸f F) ((d : F) ^ 2 * (N : F) ^ 2) * (D.adelicNrd y).val =
        (dA * u0) ^ 2 - (daA * dA) * u1 ^ 2 - (dbA * dA) * u2 ^ 2 + (daA * dbA) * u3 ^ 2 := by
      change algebraMap F (New.𝔸f F) ((d : F) ^ 2 * (N : F) ^ 2) * quatNrd y.val = _
      rw [map_mul, map_pow, map_pow, map_natCast,
        show (algebraMap F (New.𝔸f F) (d : F)) = dA from rfl,
        show quatNrd y.val = y.val.re ^ 2 - algebraMap F (New.𝔸f F) D.a * y.val.imI ^ 2 -
          algebraMap F (New.𝔸f F) D.b * y.val.imJ ^ 2 +
          algebraMap F (New.𝔸f F) D.a * algebraMap F (New.𝔸f F) D.b * y.val.imK ^ 2 by
          simp [quatNrd, sq]; ring]
      rw [hu0, hu1, hu2, hu3, ← hda_eq, ← hdb_eq]
      ring
    rw [heq]
    exact add_mem (sub_mem (sub_mem (pow_mem (mul_mem hdA (hq 0)) 2)
      (mul_mem (mul_mem hdaA hdA) (pow_mem (hq 1) 2)))
      (mul_mem (mul_mem hdbA hdA) (pow_mem (hq 2) 2)))
      (mul_mem (mul_mem hdaA hdbA) (pow_mem (hq 3) 2))
  have htr_int : IsIntegral ℤ ((N₁ : F) * D.trd γ.val) := by
    refine New.algebraMap_mem_Ô.mp ?_
    have hq0 : quatHomeo D ((N₁ : New.𝔸f F) • x.val) 0 ∈ New.Ô F := hN₁_mem x.val ⟨x, hx, rfl⟩ 0 trivial
    have heq : algebraMap F (New.𝔸f F) ((N₁ : F) * D.trd γ.val) =
        2 * quatHomeo D ((N₁ : New.𝔸f F) • x.val) 0 := by
      rw [map_mul, map_natCast, ← htr_x]
      simp [quatHomeo, quatTrd, Algebra.smul_def]; ring
    rw [heq]; exact mul_mem (ofNat_mem _ 2) hq0
  have hnrd_int : IsIntegral ℤ ((d : F) ^ 2 * (N₁ : F) ^ 2 * D.nrd γ.val) := by
    refine New.algebraMap_mem_Ô.mp ?_
    have h1 := hmem_Ô N₁ C_ad (fun y hy k _ ↦ hN₁_mem y hy k trivial) x hx
    rw [hnrd_x, hnrd_diag] at h1
    simpa [New.principalIdele, ← map_mul, mul_assoc] using h1
  have hnorm_le : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ N_max := by
    have hd_F0 : (d : F) ≠ 0 := (FaithfulSMul.algebraMap_injective (𝓞 F) F).ne hd0
    have hc0 : (d : F) ^ 2 * (N₂ : F) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hd_F0) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hN₂))
    have hnrd0 : D.nrd γ.val ≠ 0 := unit_nrd_ne_zero D γ
    let y₀ : Fˣ := Units.mk0 ((d : F) ^ 2 * (N₂ : F) ^ 2) hc0 * (Units.mk0 (D.nrd γ.val) hnrd0)⁻¹
    have hy₀_Ô : (New.principalIdele y₀).val ∈ New.Ô F := by
      have h1 := hmem_Ô N₂ ((fun u : D.QuatAdelic ↦ u⁻¹) '' C_ad) (fun y hy k _ ↦ by
        obtain ⟨u, ⟨xu, hxu, hinv⟩, rfl⟩ := hy
        rw [← hinv]
        exact hN₂_mem xu⁻¹.val ⟨xu⁻¹, ⟨xu, hxu, rfl⟩, rfl⟩ k trivial) x⁻¹ ⟨x, hx, rfl⟩
      have h2 : (D.adelicNrd x⁻¹).val = ((New.principalIdele (Units.mk0 (D.nrd γ.val) hnrd0))⁻¹ : (New.𝔸f F)ˣ).val := by
        rw [map_inv, hnrd_x, hnrd_diag]
      rw [h2] at h1
      simpa [y₀, New.principalIdele, map_mul] using h1
    have hy₀_int : New.principalIdele y₀ ∈ integralFiniteIdeles (𝓞 F) F :=
      mem_integralFiniteIdeles.mpr (mem_integralAdeles.mpr fun v ↦ by
        rw [HeightOneSpectrum.mem_adicCompletionIntegers]; exact New.mem_Ô.mp hy₀_Ô v)
    let I := toIntegralIdeal ⟨New.principalIdele y₀, hy₀_int⟩
    have hI_pos : 0 < Ideal.absNorm I.1 :=
      Nat.pos_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero I.2 (Ideal.absNorm_eq_zero_iff.mp h)
    have hI_real : (Ideal.absNorm I.1 : ℝ) = (finIdeleNorm (New.principalIdele y₀))⁻¹ := by
      rw [finIdeleNorm, inv_inv, ← coe_toIntegralIdeal ⟨New.principalIdele y₀, hy₀_int⟩,
        FractionalIdeal.coeIdeal_absNorm]; simp [I]
    have hfin_le1 : finIdeleNorm (New.principalIdele y₀) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ (Ideal.absNorm I.1 : ℝ) := Nat.one_le_cast.mpr hI_pos
      rw [hI_real] at h1
      exact (one_le_inv₀ (finIdeleNorm_pos _)).mp h1
    have hpf := finIdeleNorm_principal_mul_norm y₀
    have hnorm_ge1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (y₀ : F) : ℝ)| := by
      calc (1 : ℝ) = finIdeleNorm (New.principalIdele y₀) * |(Algebra.norm ℚ (y₀ : F) : ℝ)| := hpf.symm
        _ ≤ 1 * |(Algebra.norm ℚ (y₀ : F) : ℝ)| := mul_le_mul_of_nonneg_right hfin_le1 (abs_nonneg _)
        _ = |(Algebra.norm ℚ (y₀ : F) : ℝ)| := one_mul _
    have hy₀_val : (y₀ : F) = ((d : F) ^ 2 * (N₂ : F) ^ 2) * (D.nrd γ.val)⁻¹ := by
      simp [y₀]
    have hnorm_inv : Algebra.norm ℚ (D.nrd γ.val)⁻¹ = (Algebra.norm ℚ (D.nrd γ.val))⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, mul_inv_cancel₀ hnrd0, map_one])
    rw [hy₀_val, map_mul, hnorm_inv, Rat.cast_mul, Rat.cast_inv, abs_mul, abs_inv] at hnorm_ge1
    have hnrd_norm_pos : 0 < |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| :=
      abs_pos.mpr (Rat.cast_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hnrd0))
    have hle := (le_div_iff₀ hnrd_norm_pos).mp (by simpa [div_eq_mul_inv] using hnorm_ge1)
    have hle' : |(Algebra.norm ℚ (D.nrd γ.val) : ℝ)| ≤ |(Algebra.norm ℚ ((d : F) ^ 2 * (N₂ : F) ^ 2) : ℝ)| := by
      simpa [mul_one] using hle
    exact hle'.trans (le_max_right _ _)
  exact ⟨htr_int, hnrd_int, hnorm_le⟩

omit [IsTotallyReal F] in
lemma isCompact_quatTestFn_supp (D : QuatAlg F) (K : Subgroup D.QuatAdelic)
    (hcpt : IsCompact (K : Set D.QuatAdelic)) {φ : D.QuatAdelic → ℂ} (hφ : IsQuatTestFn D K φ) :
    let C_supp : Set D.QuatAdelic :=
      ⋃ q₀ ∈ hφ.2.2.toFinset, (fun k : D.QuatAdelic ↦ q₀.out * k) '' (K : Set D.QuatAdelic)
    IsCompact C_supp ∧ ∀ x : D.QuatAdelic, φ x ≠ 0 → x ∈ C_supp := by
  let _ := isTopologicalRing_adelicRing D
  refine ⟨hφ.2.2.toFinset.finite_toSet.isCompact_biUnion fun q₀ _ ↦
      hcpt.image (continuous_const_mul q₀.out),
    fun x hx ↦ ?_⟩
  let q₀ : D.QuatAdelic ⧸ K := QuotientGroup.mk x
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K x
  have hq₀_ne : φ q₀.out ≠ 0 := by
    have h1 : φ q₀.out = φ x := by dsimp only [q₀] at *; rw [hk, hφ.2.1 _ k.2]
    exact h1.symm ▸ hx
  exact Set.mem_iUnion₂.mpr ⟨q₀, hφ.2.2.mem_toFinset.mpr hq₀_ne,
    ⟨k.1⁻¹, K.inv_mem k.2, by dsimp only [q₀] at *; rw [hk, mul_inv_cancel_right]⟩⟩

omit [NumberField F] in
lemma isIndefElliptic_mul_center (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {γ a : D.Carrierˣ} (ha : a ∈ D.centerUnits) :
    IsIndefElliptic D τ₀ (γ * a) ↔ IsIndefElliptic D τ₀ γ := by
  obtain ⟨u, rfl⟩ := ha
  have htr : D.trd (γ * D.centerUnitsHom u).val = (u : F) * D.trd γ.val := by
    change D.trd (γ.val * algebraMap F D.Carrier u.val) = _
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]; simp [QuatAlg.trd, quatTrd]
  have hnrd : D.nrd (γ * D.centerUnitsHom u).val = (u : F) ^ 2 * D.nrd γ.val := by
    change D.nrd (γ.val * algebraMap F D.Carrier u.val) = _
    rw [map_mul, show D.nrd (algebraMap F D.Carrier u.val) = (u : F) ^ 2 by
      simp [QuatAlg.nrd, quatNrd, sq], mul_comm]
  have hu2_pos : 0 < (realEmb τ₀ (u : F)) ^ 2 :=
    sq_pos_of_ne_zero ((map_ne_zero (realEmb τ₀)).mpr u.ne_zero)
  simp only [IsIndefElliptic, htr, hnrd, map_mul, map_pow]
  rw [mul_pow, mul_left_comm (4 : ℝ)]
  exact mul_lt_mul_iff_right₀ hu2_pos

omit [NumberField F] in
lemma not_center_of_isIndefElliptic' (D : QuatAlg F) (τ₀ : InfinitePlace F)
    {γ : D.Carrierˣ} (hγ : IsIndefElliptic D τ₀ γ) : γ ∉ D.centerUnits := by
  intro ⟨u, hu⟩
  have htr : D.trd γ.val = 2 * (u : F) := by
    rw [← hu]; simp [QuatAlg.centerUnitsHom, QuatAlg.trd, quatTrd]
  have hnrd : D.nrd γ.val = (u : F) ^ 2 := by
    rw [← hu]; simp [QuatAlg.centerUnitsHom, QuatAlg.nrd, quatNrd, sq]
  have h0 : (realEmb τ₀ (D.trd γ.val)) ^ 2 = 4 * realEmb τ₀ (D.nrd γ.val) := by
    rw [htr, hnrd]; simp [map_mul, map_pow, map_ofNat]; ring
  exact hγ.ne h0

end Lib.HilbertGalois.ITF
