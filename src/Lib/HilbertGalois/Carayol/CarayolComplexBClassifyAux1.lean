module

public import Lib.HilbertGalois.Carayol.CarayolComplexStruct

/-!
# `2 × 2` matrix lemmas for the classification of complex `B`-PEL tori

Elementary `M₂(ℂ)` facts for the split-place involution `M ↦ M^⋆ = -J₀ Mᴴ J₀`:
* `carayolSplitStar_apply`: explicit entries; anti-multiplicativity, involutivity;
* `carayol_comm_herm_eq`: a `⋆`-Hermitian matrix commuting with a real `j ∈ SL₂(ℝ)`, `j² = -1`,
  is `p + i r j` with `p r : ℝ`;
* `carayol_exists_sqrt_comm`: if `p > |r|` then `p + i r j = g g^⋆` for some `g ∈ GL₂(ℂ)`;
* `carayol_real_of_star_inv`: `K² = -1`, `det K = 1`, `K K^⋆ = 1` force `K = ± j(w)`.
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped Matrix ComplexOrder

namespace Lib.HilbertGalois.Carayol

/-- Split-place involution `M^⋆ = -J₀ Mᴴ J₀` on `M₂(ℂ)`. -/
def carayolSplitStar (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (-sympJ0C) * Mᴴ * sympJ0C

theorem carayolSplitStar_apply (M : Matrix (Fin 2) (Fin 2) ℂ) :
    carayolSplitStar M = !![star (M 1 1), -star (M 0 1); -star (M 1 0), star (M 0 0)] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [carayolSplitStar, sympJ0C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]

theorem carayolSplitStar_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    carayolSplitStar (M * N) = carayolSplitStar N * carayolSplitStar M := by
  simp only [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem carayolSplitStar_splitStar (M : Matrix (Fin 2) (Fin 2) ℂ) :
    carayolSplitStar (carayolSplitStar M) = M := by
  simp only [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem carayolSplitStar_add (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    carayolSplitStar (M + N) = carayolSplitStar M + carayolSplitStar N := by
  simp only [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

theorem carayolSplitStar_smul (c : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    carayolSplitStar (c • M) = star c • carayolSplitStar M := by
  simp only [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem carayolSplitStar_one : carayolSplitStar 1 = 1 := by
  simp only [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- A real `2 × 2` matrix with `j² = -1` and `det j = 1` has trace `0` and `j₁₀ ≠ 0`. -/
theorem carayol_real_sq_neg_one {U : Matrix (Fin 2) (Fin 2) ℝ} (hsq : U * U = -1)
    (hdet : U.det = 1) : U 1 1 = -U 0 0 ∧ U 0 1 * U 1 0 = -1 - U 0 0 ^ 2 ∧ U 1 0 ≠ 0 := by
  have h00 := congrFun (congrFun hsq 0) 0
  have h11 := congrFun (congrFun hsq 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00 h11
  rw [Matrix.det_fin_two] at hdet
  have htr : U 1 1 = -U 0 0 := by
    have h1 : U 0 0 * (U 0 0 + U 1 1) = 0 := by linear_combination h00 + hdet
    have h2 : U 1 1 * (U 0 0 + U 1 1) = 0 := by linear_combination h11 + hdet
    by_contra hne
    have hs : U 0 0 + U 1 1 ≠ 0 := fun h ↦ hne (by linarith)
    have ha := (mul_eq_zero.mp h1).resolve_right hs
    have hb := (mul_eq_zero.mp h2).resolve_right hs
    exact hs (by rw [ha, hb]; ring)
  have hbc : U 0 1 * U 1 0 = -1 - U 0 0 ^ 2 := by linear_combination h00
  refine ⟨htr, hbc, fun h ↦ ?_⟩
  rw [h, mul_zero] at hbc; nlinarith [sq_nonneg (U 0 0)]

/-- For real `U` with trace `0`, `U^⋆ = -U`. -/
theorem carayolSplitStar_real_traceless {U : Matrix (Fin 2) (Fin 2) ℝ} (htr : U 1 1 = -U 0 0) :
    carayolSplitStar (U.map (algebraMap ℝ ℂ)) = -U.map (algebraMap ℝ ℂ) := by
  rw [carayolSplitStar_apply]
  ext i j; fin_cases i <;> fin_cases j <;> simp [htr]

/-- A `⋆`-Hermitian matrix commuting with a real `j`, `j² = -1`, `det j = 1`, is `p + i r j`. -/
theorem carayol_comm_herm_eq {U : Matrix (Fin 2) (Fin 2) ℝ} (hsq : U * U = -1) (hdet : U.det = 1)
    {H : Matrix (Fin 2) (Fin 2) ℂ}
    (hcomm : U.map (algebraMap ℝ ℂ) * H = H * U.map (algebraMap ℝ ℂ))
    (hherm : carayolSplitStar H = H) :
    ∃ p r : ℝ, H = (p : ℂ) • 1 + ((r : ℂ) * Complex.I) • U.map (algebraMap ℝ ℂ) := by
  obtain ⟨htr, hbc, hc⟩ := carayol_real_sq_neg_one hsq hdet
  rw [carayolSplitStar_apply] at hherm
  have e00 := congrFun (congrFun hcomm 0) 0
  have e01 := congrFun (congrFun hcomm 0) 1
  have e10 := congrFun (congrFun hcomm 1) 0
  have s01 := congrFun (congrFun hherm 0) 1
  have s10 := congrFun (congrFun hherm 1) 0
  have s11 := congrFun (congrFun hherm 1) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two, htr] at e00 e01 e10 s01 s10 s11
  have r01 : (H 0 1).re = 0 := by have := congrArg Complex.re s01; simp at this; linarith
  have r10 : (H 1 0).re = 0 := by have := congrArg Complex.re s10; simp at this; linarith
  have h11re : (H 1 1).re = (H 0 0).re := by have := congrArg Complex.re s11; simp at this; linarith
  have h11im : (H 1 1).im = -(H 0 0).im := by have := congrArg Complex.im s11; simp at this; linarith
  have i00 : U 1 0 * (H 0 0).im = U 0 0 * (H 1 0).im := by
    have := congrArg Complex.im e10; simp at this; rw [h11im] at this; linarith
  have i01 : U 0 1 * (H 1 0).im = U 1 0 * (H 0 1).im := by
    have := congrArg Complex.im e00; simp at this; linarith
  refine ⟨(H 0 0).re, (H 1 0).im / U 1 0, ?_⟩
  have i00' : (H 0 0).im * U 1 0 = (H 1 0).im * U 0 0 := by
    rw [mul_comm _ (U 1 0), i00, mul_comm]
  have i01' : (H 0 1).im * U 1 0 = (H 1 0).im * U 0 1 := by
    rw [mul_comm _ (U 1 0), ← i01, mul_comm]
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext
  all_goals simp [htr, r01, r10, h11re, h11im]
  all_goals field_simp
  all_goals first
    | exact i00'
    | exact i01'

/-- If `p > |r|`, then `p + i r j = g g^⋆` for an invertible `g = s + i t j`. -/
theorem carayol_exists_sqrt_comm {U : Matrix (Fin 2) (Fin 2) ℝ} (hsq : U * U = -1)
    (hdet : U.det = 1) {p r : ℝ} (hpr₁ : r < p) (hpr₂ : -r < p) :
    ∃ g : GL (Fin 2) ℂ, (p : ℂ) • 1 + ((r : ℂ) * Complex.I) • U.map (algebraMap ℝ ℂ) =
      g.val * carayolSplitStar g.val := by
  obtain ⟨htr, hbc, -⟩ := carayol_real_sq_neg_one hsq hdet
  set u := Real.sqrt (p + r); set v := Real.sqrt (p - r)
  have hu : u ^ 2 = p + r := Real.sq_sqrt (by linarith)
  have hv : v ^ 2 = p - r := Real.sq_sqrt (by linarith)
  have hu0 : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hv0 : 0 < v := Real.sqrt_pos.mpr (by linarith)
  set s := (u + v) / 2; set t := (u - v) / 2
  let M : Matrix (Fin 2) (Fin 2) ℂ := (s : ℂ) • 1 + ((t : ℂ) * Complex.I) • U.map (algebraMap ℝ ℂ)
  have hdetM : M.det = ((u * v : ℝ) : ℂ) := by
    simp only [M, Matrix.det_fin_two]
    simp [htr]
    apply Complex.ext <;> simp [s, t] <;> nlinarith [hbc]
  have hdet_ne : M.det ≠ 0 := by rw [hdetM]; exact_mod_cast (mul_pos hu0 hv0).ne'
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hdet_ne, ?_⟩
  change _ = M * carayolSplitStar M
  have hst : carayolSplitStar M = M := by
    simp only [M, carayolSplitStar_add, carayolSplitStar_smul, carayolSplitStar_one,
      carayolSplitStar_real_traceless htr]
    simp [Complex.conj_ofReal, smul_neg, neg_smul]
  rw [hst]
  have hU2 : U.map (algebraMap ℝ ℂ) * U.map (algebraMap ℝ ℂ) = -1 := by
    rw [← Matrix.map_mul, hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp
  simp only [M, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hU2, smul_neg]
  have hp : (p : ℂ) = (s : ℂ) * s + (t * Complex.I) * (t * Complex.I) * (-1) := by
    ring_nf; rw [Complex.I_sq]
    have : p = s * s + t * t := by simp only [s, t]; nlinarith [hu, hv]
    rw [this]; push_cast; ring
  have hr : ((r : ℂ) * Complex.I) = (s : ℂ) * (t * Complex.I) + (t * Complex.I) * s := by
    have : r = 2 * s * t := by simp only [s, t]; nlinarith [hu, hv]
    rw [this]; push_cast; ring
  rw [hp, hr]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- `K² = -1`, `det K = 1`, `K K^⋆ = 1` force `K = s · j(w)` with `s = ±1`, `w ∈ ℍ`. -/
theorem carayol_real_of_star_inv {K : Matrix (Fin 2) (Fin 2) ℂ} (hsq : K * K = -1)
    (hdet : K.det = 1) (hstar : K * carayolSplitStar K = 1) :
    ∃ (w : UpperHalfPlane) (s : ℝ), (s = 1 ∨ s = -1) ∧
      K = (s • uhpComplexMatrix w).map (algebraMap ℝ ℂ) := by
  have hadj : carayolSplitStar K = K.adjugate := by
    calc carayolSplitStar K = (K.adjugate * K) * carayolSplitStar K := by
          rw [Matrix.adjugate_mul, hdet, one_smul, one_mul]
      _ = K.adjugate := by rw [mul_assoc, hstar, mul_one]
  rw [carayolSplitStar_apply, Matrix.adjugate_fin_two] at hadj
  have q00 := congrFun (congrFun hadj 0) 0
  have q01 := congrFun (congrFun hadj 0) 1
  have q10 := congrFun (congrFun hadj 1) 0
  have q11 := congrFun (congrFun hadj 1) 1
  simp at q00 q01 q10 q11
  have i00 : (K 0 0).im = 0 := by have := congrArg Complex.im q11; simp at this; linarith
  have i01 : (K 0 1).im = 0 := by have := congrArg Complex.im q01; simp at this; linarith
  have i10 : (K 1 0).im = 0 := by have := congrArg Complex.im q10; simp at this; linarith
  have i11 : (K 1 1).im = 0 := by have := congrArg Complex.im q00; simp at this; linarith
  let Kr : Matrix (Fin 2) (Fin 2) ℝ := K.map Complex.re
  have hK : K = Kr.map (algebraMap ℝ ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [Kr, i00, i01, i10, i11]
  have hinj : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M.map (algebraMap ℝ ℂ)) :=
    fun M N h ↦ by ext i j; simpa using congrFun (congrFun h i) j
  have hKr_sq : Kr * Kr = -1 := hinj (by
    simp only; rw [Matrix.map_mul, ← hK, hsq]; ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hKr_det : Kr.det = 1 := by
    have h := congrArg Matrix.det hK
    rw [hdet] at h
    have hdet_map : (Kr.map (algebraMap ℝ ℂ)).det = ((Kr.det : ℝ) : ℂ) := by
      simp [Matrix.det_fin_two]
    rw [hdet_map] at h
    exact_mod_cast h.symm
  obtain ⟨htr, hbc, hc⟩ := carayol_real_sq_neg_one hKr_sq hKr_det
  rcases lt_or_gt_of_ne hc with hneg | hpos
  · refine ⟨⟨(-Kr 0 0 / -Kr 1 0 : ℂ) + (1 / -Kr 1 0 : ℝ) * Complex.I, by
      simp; exact hneg⟩, -1, Or.inr rfl, ?_⟩
    rw [hK]; congr 1
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [uhpComplexMatrix, UpperHalfPlane.re, UpperHalfPlane.im, htr]
    all_goals field_simp
    exact hbc
  · refine ⟨⟨(Kr 0 0 / Kr 1 0 : ℂ) + (1 / Kr 1 0 : ℝ) * Complex.I, by simp; exact hpos⟩,
      1, Or.inl rfl, ?_⟩
    rw [hK]; congr 1
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp [uhpComplexMatrix, UpperHalfPlane.re, UpperHalfPlane.im, htr]
    all_goals field_simp
    exact hbc

end Lib.HilbertGalois.Carayol
