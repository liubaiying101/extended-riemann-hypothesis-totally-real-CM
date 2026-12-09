module

public import Lib.HilbertGalois.Quaternion.GL2Cusps
public import Lib.HilbertGalois.Quaternion.HyperbolicVanishing
import Lib.HilbertModularForms.FiniteDim.Bound
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Single-orbit vanishing of `F`-split hyperbolic orbits on two-cusp truncation domains

Round-6 shared helper skeleton:
* `hypTruncDomain P c γ T`: `{z | ∀ κ, γ • κ = κ → siegelHeightCusp P c z κ ≤ T}`, truncating
  only the two cusps fixed by an `F`-split hyperbolic `γ ∈ GL₂⁺(F)`.
* `exists_sl2_diag_of_isHyperbolicGL2`: diagonalization by `σ ∈ SL₂(F)`.
* `hypTruncDomain_eq_two_cusps`: explicit `(u, Y)` description of `hypTruncDomain` and uniform
  product bound `C_∞(σ) * C_0(σ) ≤ N(periodIdeal P c)²`.
* `integral_hypTruncDomain_eq_zero`: for `g ≥ 2`, `k ≥ 3`, and EVERY `T > N(periodIdeal P c)`,
  the orbital integral of `bergmanDiag` over `hypTruncDomain P c γ T` modulo the unit stabilizer
  vanishes identically via `HyperbolicVanishing.hypTruncatedOrbitalIntegral_eq_zero`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory NumberField UpperHalfPlane Lib.HilbertModularForms
  IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
open scoped Classical ComplexConjugate Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Two-cusp truncation domain `{z | ∀ κ, γ • κ = κ → siegelHeightCusp P c z κ ≤ T}` for an
`F`-split hyperbolic matrix `γ`. -/
def hypTruncDomain (P : PolarizationData F) (c : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (T : ℝ) : Set (HilbertHalfSpace F) :=
  {z | ∀ κ : P1Cusp F, γ • κ = κ → siegelHeightCusp P c z κ ≤ T}

omit [NumberField F] [IsTotallyReal F] in
private lemma eigvec_of_charpoly (M : Matrix (Fin 2) (Fin 2) F) {μ₁ μ₂ : F} (hne : μ₁ ≠ μ₂)
    (htr : M 0 0 + M 1 1 = μ₁ + μ₂) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = μ₁ * μ₂) :
    ∃ v : Fin 2 → F, v ≠ 0 ∧ M *ᵥ v = μ₁ • v := by
  refine ⟨if M 0 0 - μ₂ ≠ 0 then ![M 0 0 - μ₂, M 1 0] else ![M 0 1, M 1 1 - μ₂], ?_, ?_⟩
  · intro h0
    by_cases h : M 0 0 - μ₂ ≠ 0
    · exact h (by have h' := congrFun h0 0; simp [h] at h')
    · have h1 : M 1 1 - μ₂ = 0 := by have h' := congrFun h0 1; simpa [h] using h'
      have h0' : M 0 0 - μ₂ = 0 := not_not.mp h
      exact hne (by linear_combination -htr + h0' + h1)
  · ext i; fin_cases i
    · split_ifs with h <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination M 0 0 * htr - hdet
      · linear_combination M 0 1 * htr
    · split_ifs with h <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination M 1 0 * htr
      · linear_combination M 1 1 * htr - hdet

/-- Every `F`-split hyperbolic matrix `γ ∈ GL₂⁺(F)` is `SL₂(F)`-conjugate to a diagonal matrix
`diag(μ₁, μ₂)` with `μ₁ ≠ μ₂`. -/
theorem exists_sl2_diag_of_isHyperbolicGL2 {γ : GL (Fin 2) F}
    (hγ : IsHyperbolicGL2 γ) :
    ∃ (σ : GL (Fin 2) F) (μ₁ μ₂ : Fˣ), (σ.det : F) = 1 ∧ μ₁ ≠ μ₂ ∧
      σ * γ * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂] := by
  let _ := ‹NumberField.IsTotallyReal F›
  obtain ⟨_, μ₁₀, μ₂₀, hne₀, hcp⟩ := hγ
  set M : Matrix (Fin 2) (Fin 2) F := γ.1
  have hmul : μ₁₀ * μ₂₀ = (γ.det : F) := by
    have h0 : M.charpoly.eval 0 = (γ.det : F) := by simp [M, Matrix.eval_charpoly, Matrix.det_neg]
    have hev := congrArg (Polynomial.eval 0) hcp
    rw [h0] at hev
    simpa [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul] using hev.symm
  have hμ₁₀ : μ₁₀ ≠ 0 := fun h ↦ γ.det.ne_zero (by rw [← hmul, h, zero_mul])
  have hμ₂₀ : μ₂₀ ≠ 0 := fun h ↦ γ.det.ne_zero (by rw [← hmul, h, mul_zero])
  have htr : M 0 0 + M 1 1 = μ₁₀ + μ₂₀ := by
    have hfin : M.charpoly = (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 0 1) * Polynomial.C (M 1 0) := by
      rw [Matrix.charpoly, Matrix.det_fin_two]; simp [Matrix.charmatrix]
    have hcoeff (a b : F) :
        ((Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b)).coeff 1 = -(a + b) := by
      simp [sub_mul, mul_sub, Polynomial.coeff_X]; ring
    have hc := congrArg (fun p : Polynomial F ↦ p.coeff 1) (hfin.symm.trans hcp)
    rw [Polynomial.coeff_sub, hcoeff, hcoeff, ← Polynomial.C_mul, Polynomial.coeff_C,
      ite_eq_right one_ne_zero, sub_zero] at hc
    linear_combination -hc
  have hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = μ₁₀ * μ₂₀ := by
    simpa [M, Matrix.det_fin_two, Matrix.GeneralLinearGroup.val_det_apply] using hmul.symm
  obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ := eigvec_of_charpoly M hne₀ htr hdet
  obtain ⟨v₂, hv₂_ne, hv₂_eig⟩ := eigvec_of_charpoly M hne₀.symm
    (by linear_combination htr) (by linear_combination hdet)
  let P : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j ↦ if j = 0 then v₁ i else v₂ i
  have hP_eig : M * P = P * Matrix.diagonal ![μ₁₀, μ₂₀] := by
    ext i j; fin_cases j
    · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hv₁_eig i
    · simpa [P, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm] using
        congrFun hv₂_eig i
  have hP_det : P.det ≠ 0 := by
    intro hdet0
    have hd : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := by simpa [P, Matrix.det_fin_two] using hdet0
    have hrel (k : Fin 2) : v₂ k • v₁ = v₁ k • v₂ := by
      ext i; fin_cases k <;> fin_cases i <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
      · ring
      · linear_combination -hd
      · linear_combination hd
      · ring
    have hv₂_zero : v₂ = 0 := by
      ext k
      have h1 := congrArg (M *ᵥ ·) (hrel k)
      rw [Matrix.mulVec_smul, hv₁_eig, Matrix.mulVec_smul, hv₂_eig, smul_comm, smul_comm (v₁ k),
        ← hrel k] at h1
      have hk : ((μ₁₀ - μ₂₀) * v₂ k) • v₁ = 0 := by
        ext i; have hi := congrFun h1 i
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linear_combination hi
      rcases smul_eq_zero.mp hk with hk' | hv
      · exact (mul_eq_zero.mp hk').resolve_left (sub_ne_zero.mpr hne₀)
      · exact absurd hv hv₁_ne
    exact hv₂_ne hv₂_zero
  let P' : Matrix (Fin 2) (Fin 2) F := P * Matrix.diagonal ![P.det⁻¹, 1]
  have hP'_det : P'.det = 1 := by simp [P', Matrix.det_mul, Matrix.det_diagonal, mul_inv_cancel₀ hP_det]
  have hP'_eig : M * P' = P' * Matrix.diagonal ![μ₁₀, μ₂₀] := by
    rw [show M * P' = (M * P) * Matrix.diagonal ![P.det⁻¹, 1] from (Matrix.mul_assoc _ _ _).symm,
      hP_eig, Matrix.mul_assoc, show Matrix.diagonal ![μ₁₀, μ₂₀] *
      Matrix.diagonal ![P.det⁻¹, 1] = Matrix.diagonal ![P.det⁻¹, 1] * Matrix.diagonal ![μ₁₀, μ₂₀] from by
        ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm], ← Matrix.mul_assoc]
  let P'GL : GL (Fin 2) F :=
    ⟨P', P'.adjugate, by rw [Matrix.mul_adjugate, hP'_det, one_smul],
      by rw [Matrix.adjugate_mul, hP'_det, one_smul]⟩
  refine ⟨P'GL⁻¹, Units.mk0 μ₁₀ hμ₁₀, Units.mk0 μ₂₀ hμ₂₀, ?_, fun h ↦ hne₀ (congrArg Units.val h), ?_⟩
  · rw [show (P'GL⁻¹).det = P'GL.det⁻¹ from map_inv _ _, Units.val_inv_eq_inv_val, inv_eq_one,
      Matrix.GeneralLinearGroup.val_det_apply]
    exact hP'_det
  · apply Units.ext
    rw [inv_inv, Units.val_mul, Units.val_mul, TauCeti.diagGL_coe]
    have hP'GL : P'GL.1 = P' := rfl
    rw [show P'GL⁻¹.1 * M * P'GL.1 = P'GL⁻¹.1 * M * P' from by rw [hP'GL],
      mul_assoc, hP'_eig, ← mul_assoc, show P'GL⁻¹.1 * P' = 1 from P'GL.inv_mul, one_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp

omit [IsTotallyReal F] in
private lemma absNorm_anti_of_le {I J : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) (hle : I ≤ J) :
    FractionalIdeal.absNorm J ≤ FractionalIdeal.absNorm I := by
  have hJ : J ≠ 0 := fun h0 ↦ hI (le_antisymm (h0 ▸ hle) bot_le)
  have hle1 : J⁻¹ * I ≤ 1 := by
    calc J⁻¹ * I ≤ J⁻¹ * J := by gcongr
      _ = 1 := inv_mul_cancel₀ hJ
  obtain ⟨𝔞, h𝔞⟩ : ∃ 𝔞 : Ideal (𝓞 F), (𝔞 : FractionalIdeal (𝓞 F)⁰ F) = J⁻¹ * I := by
    refine ⟨(J⁻¹ * I : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule.comap (Algebra.linearMap (𝓞 F) F), ?_⟩
    ext x; rw [FractionalIdeal.mem_coeIdeal]
    refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
    have hx1 : x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := hle1 hx
    rw [FractionalIdeal.mem_one_iff] at hx1
    obtain ⟨a, ha⟩ := hx1
    exact ⟨a, show (Algebra.linearMap (𝓞 F) F) a ∈ J⁻¹ * I by simpa [ha] using hx, ha⟩
  have h𝔞_ne : 𝔞 ≠ ⊥ := fun h0 ↦ mul_ne_zero (inv_ne_zero hJ) hI (by rw [← h𝔞, h0, FractionalIdeal.coeIdeal_bot])
  have h1 : (1 : ℚ) ≤ FractionalIdeal.absNorm (J⁻¹ * I) := by
    rw [← h𝔞, FractionalIdeal.coeIdeal_absNorm]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr h𝔞_ne)
  calc FractionalIdeal.absNorm J = FractionalIdeal.absNorm J * 1 := (mul_one _).symm
    _ ≤ FractionalIdeal.absNorm J * FractionalIdeal.absNorm (J⁻¹ * I) :=
        mul_le_mul_of_nonneg_left h1 (FractionalIdeal.absNorm_nonneg J)
    _ = FractionalIdeal.absNorm (J * (J⁻¹ * I)) := (map_mul _ _ _).symm
    _ = FractionalIdeal.absNorm I := by rw [← mul_assoc, mul_inv_cancel₀ hJ, one_mul]

private lemma siegelHeightCusp_sl2_inv_smul (P : PolarizationData F) (c : NarrowClassGroup F)
    {σ : GL (Fin 2) F} (hσ : (σ.det : F) = 1) (w : HilbertHalfSpace F) (i : Fin 2) :
    siegelHeightCusp P c (σ⁻¹ • w) (cuspOfRow σ i) =
      prodIm w * ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 i 0) (σ.1 i 1)) : ℝ) ^ 2) /
        ∏ τ : InfinitePlace F, Complex.normSq
          (((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (w τ : ℂ) +
            ((if i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
  rw [cuspOfRow, siegelHeightCusp_mk, siegelHeightAt]
  have hdet1 : (σ⁻¹.det : F) = 1 := by simp [hσ]
  have hdet_r (τ : InfinitePlace F) : ((toGLReal τ σ⁻¹).det : ℝ) = 1 := by
    change ((realEmb τ).mapMatrix σ⁻¹.1).det = 1
    rw [← RingHom.map_det, ← Matrix.GeneralLinearGroup.val_det_apply, hdet1, map_one]
  have hdet_pos (τ : InfinitePlace F) : 0 < ((toGLReal τ σ⁻¹).det : ℝ) := by rw [hdet_r]; exact zero_lt_one
  have hprodIm : prodIm (σ⁻¹ • w) = prodIm w /
      ∏ τ : InfinitePlace F, Complex.normSq (UpperHalfPlane.denom (toGLReal τ σ⁻¹) (w τ)) := by
    have hterm (τ : InfinitePlace F) : ((σ⁻¹ • w) τ).im = (w τ).im /
        Complex.normSq (UpperHalfPlane.denom (toGLReal τ σ⁻¹) (w τ)) := by
      rw [HilbertModularForms.smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, hdet_r, abs_one, one_mul]
    simp only [prodIm, hterm, Finset.prod_div_distrib]
  have h0 : σ.1 i 0 * σ⁻¹.1 0 0 + σ.1 i 1 * σ⁻¹.1 1 0 = (if i = 0 then (1 : F) else 0) := by
    have hm := congrFun (congrFun σ.mul_inv i) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm
    fin_cases i <;> simp at hm ⊢ <;> exact hm
  have h1 : σ.1 i 0 * σ⁻¹.1 0 1 + σ.1 i 1 * σ⁻¹.1 1 1 = (if i = 0 then (0 : F) else 1) := by
    have hm := congrFun (congrFun σ.mul_inv i) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm
    fin_cases i <;> simp at hm ⊢ <;> exact hm
  have hlin (τ : InfinitePlace F) :
      Complex.normSq ((realEmb τ (σ.1 i 0) : ℂ) * ((σ⁻¹ • w) τ : ℂ) + (realEmb τ (σ.1 i 1) : ℂ)) *
        Complex.normSq (UpperHalfPlane.denom (toGLReal τ σ⁻¹) (w τ)) =
      Complex.normSq (((if i = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (w τ : ℂ) +
        ((if i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) := by
    rw [← map_mul]; congr 1
    rw [HilbertModularForms.smul_apply, UpperHalfPlane.coe_smul_of_det_pos (hdet_pos τ), add_mul,
      mul_div_assoc', div_mul_cancel₀ _ (UpperHalfPlane.denom_ne_zero _ _)]
    have hre0 : realEmb τ (σ.1 i 0 * σ⁻¹.1 0 0 + σ.1 i 1 * σ⁻¹.1 1 0) =
        if i = 0 then (1 : ℝ) else 0 := by rw [h0]; split_ifs <;> simp
    have hre1 : realEmb τ (σ.1 i 0 * σ⁻¹.1 0 1 + σ.1 i 1 * σ⁻¹.1 1 1) =
        if i = 0 then (0 : ℝ) else 1 := by rw [h1]; split_ifs <;> simp
    simp only [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal, Matrix.GeneralLinearGroup.map_apply]
    rw [← hre0, ← hre1]; simp only [map_add, map_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
  rw [hprodIm, div_mul_eq_mul_div, div_div,
    mul_comm (∏ τ, Complex.normSq (UpperHalfPlane.denom (toGLReal τ σ⁻¹) (w τ))), ← Finset.prod_mul_distrib]
  congr 1; exact Finset.prod_congr rfl fun τ _ ↦ hlin τ

/-- Exact two-cusp height formulas on `w = σ • z` and uniform bound
`C_∞(σ) * C_0(σ) ≤ N(periodIdeal P c)²` for any `σ ∈ SL₂(F)` diagonalizing `γ`. -/
theorem hypTruncDomain_eq_two_cusps (P : PolarizationData F) (c : NarrowClassGroup F)
    {γ σ : GL (Fin 2) F} {μ₁ μ₂ : Fˣ} (hσ : (σ.det : F) = 1) (hne : μ₁ ≠ μ₂)
    (hdiag : σ * γ * σ⁻¹ = TauCeti.diagGL ![μ₁, μ₂]) :
    (∀ κ : P1Cusp F, γ • κ = κ ↔ κ = cuspOfBottomRow σ ∨ κ = cuspOfTopRow σ) ∧
      (∀ w : HilbertHalfSpace F,
        siegelHeightCusp P c (σ⁻¹ • w) (cuspOfBottomRow σ) =
          prodIm w * ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) ^ 2)) ∧
      (∀ w : HilbertHalfSpace F,
        siegelHeightCusp P c (σ⁻¹ • w) (cuspOfTopRow σ) =
          ((FractionalIdeal.absNorm (rowIdeal P c (σ.1 0 0) (σ.1 0 1)) : ℝ) ^ 2) /
            (prodIm w * ∏ τ : InfinitePlace F, (1 + ((w τ).re / (w τ).im) ^ 2))) ∧
      (FractionalIdeal.absNorm (rowIdeal P c (σ.1 1 0) (σ.1 1 1)) : ℝ) *
        (FractionalIdeal.absNorm (rowIdeal P c (σ.1 0 0) (σ.1 0 1)) : ℝ) ≤
        (FractionalIdeal.absNorm (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
  refine ⟨fun κ ↦ ?_, fun w ↦ ?_, fun w ↦ ?_, ?_⟩
  · let eTop : P1Cusp F := Quotient.mk (p1CuspSetoid F) ⟨(1, 0), Or.inl one_ne_zero⟩
    let eBot : P1Cusp F := Quotient.mk (p1CuspSetoid F) ⟨(0, 1), Or.inr one_ne_zero⟩
    have hσ_row (i : Fin 2) : σ • cuspOfRow σ i =
        Quotient.mk (p1CuspSetoid F) ⟨(if i = 0 then (1 : F) else 0, if i = 0 then (0 : F) else 1),
          by fin_cases i <;> simp⟩ := by
      apply Quotient.sound
      have h0 : σ.1 i 0 * σ⁻¹.1 0 0 + σ.1 i 1 * σ⁻¹.1 1 0 = (if i = 0 then (1 : F) else 0) := by
        have hm := congrFun (congrFun σ.mul_inv i) 0
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm; fin_cases i <;> simp at hm ⊢ <;> exact hm
      have h1 : σ.1 i 0 * σ⁻¹.1 0 1 + σ.1 i 1 * σ⁻¹.1 1 1 = (if i = 0 then (0 : F) else 1) := by
        have hm := congrFun (congrFun σ.mul_inv i) 1
        simp only [Matrix.mul_apply, Fin.sum_univ_two] at hm; fin_cases i <;> simp at hm ⊢ <;> exact hm
      change (cuspRowAct σ ⟨(σ.1 i 0, σ.1 i 1), _⟩).1.1 * _ = _ * (cuspRowAct σ _).1.2
      simp only [cuspRowAct, h0, h1]
    have hconj : γ • κ = κ ↔ TauCeti.diagGL ![μ₁, μ₂] • (σ • κ) = σ • κ := by
      rw [← hdiag, mul_smul, mul_smul, inv_smul_smul]
      exact ⟨fun h ↦ by rw [h], fun h ↦ by simpa [← mul_smul] using congrArg (σ⁻¹ • ·) h⟩
    have hsmul_eq (κ₁ κ₂ : P1Cusp F) : κ₁ = κ₂ ↔ σ • κ₁ = σ • κ₂ :=
      ⟨fun h ↦ by rw [h], fun h ↦ by simpa [← mul_smul] using congrArg (σ⁻¹ • ·) h⟩
    rw [hconj, hsmul_eq κ (cuspOfBottomRow σ), hsmul_eq κ (cuspOfTopRow σ),
      show σ • cuspOfBottomRow σ = eBot from hσ_row 1,
      show σ • cuspOfTopRow σ = eTop from hσ_row 0]
    have hdiag_fix (κ' : P1Cusp F) :
        TauCeti.diagGL ![μ₁, μ₂] • κ' = κ' ↔ κ' = eBot ∨ κ' = eTop := by
      induction κ' using Quotient.inductionOn' with
      | h v =>
        let d := TauCeti.diagGL ![μ₁, μ₂]
        have hdinv : d⁻¹ = TauCeti.diagGL ![μ₁⁻¹, μ₂⁻¹] := by
          apply inv_eq_of_mul_eq_one_right
          ext i j; fin_cases i <;> fin_cases j <;> simp [d, TauCeti.diagGL_coe]
        change Quotient.mk (p1CuspSetoid F) (cuspRowAct d v) = Quotient.mk (p1CuspSetoid F) v ↔ _
        simp only [Quotient.eq, p1CuspSetoid, cuspRowAct, hdinv, TauCeti.diagGL_coe,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
          one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add]
        have hdiff : (μ₁⁻¹ : F) - (μ₂⁻¹ : F) ≠ 0 :=
          sub_ne_zero.mpr (inv_injective.ne (fun h ↦ hne (Units.ext h)))
        constructor
        · intro h
          have hxy : v.1.1 * v.1.2 * ((μ₁⁻¹ : F) - (μ₂⁻¹ : F)) = 0 := by
            simp only [Units.val_inv_eq_inv_val] at h ⊢; linear_combination h
          rcases mul_eq_zero.mp (mul_eq_zero.mp hxy |>.resolve_right hdiff) with hx | hy
          · exact Or.inl (Quotient.sound (show v.1.1 * 1 = 0 * v.1.2 from by simp [hx]))
          · exact Or.inr (Quotient.sound (show v.1.1 * 0 = 1 * v.1.2 from by simp [hy]))
        · rintro (h | h)
          · have hx : v.1.1 = 0 := by
              have h' : v.1.1 * 1 = 0 * v.1.2 := Quotient.exact h; simpa using h'
            simp [hx]
          · have hy : v.1.2 = 0 := by
              have h' : v.1.1 * 0 = 1 * v.1.2 := Quotient.exact h; simpa using h'.symm
            simp [hy]
    exact hdiag_fix (σ • κ)
  · rw [cuspOfBottomRow, siegelHeightCusp_sl2_inv_smul P c hσ w 1]
    have hden1 (τ : InfinitePlace F) :
        Complex.normSq (((if (1 : Fin 2) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (w τ : ℂ) +
          ((if (1 : Fin 2) = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) = 1 := by
      split_ifs <;> simp_all
    simp_rw [hden1, Finset.prod_const_one, div_one]
  · rw [cuspOfTopRow, siegelHeightCusp_sl2_inv_smul P c hσ w 0]
    have hden (τ : InfinitePlace F) :
        Complex.normSq (((if (0 : Fin 2) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (w τ : ℂ) +
          ((if (0 : Fin 2) = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) =
          (w τ).im ^ 2 * (1 + ((w τ).re / (w τ).im) ^ 2) := by
      simp only [↓reduceIte, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero,
        Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, ← sq]
      field_simp [(w τ).im_pos.ne']; ring
    have hprod_den :
        ∏ τ : InfinitePlace F, Complex.normSq
          (((if (0 : Fin 2) = 0 then (1 : ℝ) else 0 : ℝ) : ℂ) * (w τ : ℂ) +
            ((if (0 : Fin 2) = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) =
          (prodIm w) ^ 2 * ∏ τ : InfinitePlace F, (1 + ((w τ).re / (w τ).im) ^ 2) := by
      rw [Finset.prod_congr rfl fun τ _ ↦ hden τ, Finset.prod_mul_distrib, Finset.prod_pow]; rfl
    have hprod_im : prodIm w ≠ 0 := (prod_im_pos w).ne'
    rw [hprod_den, show prodIm w ^ 2 * ∏ τ : InfinitePlace F, (1 + ((w τ).re / (w τ).im) ^ 2) =
      prodIm w * (prodIm w * ∏ τ : InfinitePlace F, (1 + ((w τ).re / (w τ).im) ^ 2)) by ring,
      mul_div_mul_left _ _ hprod_im]
  · set I : FractionalIdeal (𝓞 F)⁰ F := (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)
    set J₁ : FractionalIdeal (𝓞 F)⁰ F := rowIdeal P c (σ.1 1 0) (σ.1 1 1)
    set J₀ : FractionalIdeal (𝓞 F)⁰ F := rowIdeal P c (σ.1 0 0) (σ.1 0 1)
    have hdet : σ.1 0 0 * σ.1 1 1 - σ.1 0 1 * σ.1 1 0 = 1 := by
      simpa [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] using hσ
    have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 0 * σ.1 1 1) * I ≤ J₀ * J₁ := by
      rw [map_mul, mul_right_comm]; exact mul_le_mul' le_sup_left le_sup_right
    have h2 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 1 * σ.1 1 0) * I ≤ J₀ * J₁ := by
      rw [map_mul, mul_assoc]; exact mul_le_mul' le_sup_right le_sup_left
    have hsub : FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 : F) ≤
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 0 * σ.1 1 1) +
        FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 1 * σ.1 1 0) := by
      rw [FractionalIdeal.spanSingleton_le_iff_mem, ← hdet, sub_eq_add_neg]
      exact Submodule.add_mem_sup (FractionalIdeal.mem_spanSingleton_self _ _)
        (Submodule.neg_mem _ (FractionalIdeal.mem_spanSingleton_self _ _))
    have hI_le : I ≤ J₁ * J₀ := by
      calc I = FractionalIdeal.spanSingleton (𝓞 F)⁰ (1 : F) * I := by simp
        _ ≤ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 0 * σ.1 1 1) +
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 1 * σ.1 1 0)) * I := by gcongr
        _ = FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 0 * σ.1 1 1) * I +
              FractionalIdeal.spanSingleton (𝓞 F)⁰ (σ.1 0 1 * σ.1 1 0) * I := add_mul _ _ _
        _ ≤ J₀ * J₁ := sup_le h1 h2
        _ = J₁ * J₀ := mul_comm _ _
    have hq := absNorm_anti_of_le (periodIdeal P c).ne_zero hI_le
    rw [map_mul] at hq; exact_mod_cast hq


end Lib.HilbertGalois
