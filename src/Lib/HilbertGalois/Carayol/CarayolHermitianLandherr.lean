module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
import Lib.HilbertGalois.Carayol.CarayolHermitianNorm
import Lib.HilbertGalois.Carayol.CarayolHermitianOrth
import Lib.HilbertGalois.Carayol.CarayolHermitianSig
import Lib.HilbertGalois.Carayol.CarayolHermitianVPlus
import Lib.HilbertGalois.Carayol.CarayolQuatLocalSplit
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Hermitian Landherr Congruence Theorem for Carayol Frames

Proves `carayol_hermitian_congruence_one`: for any Hermitian unit `β ∈ Bˣ` lying in an adelic
frame `IsCarayolFrameFor β x_ad` and positive `IsCarayolPosBeta e₀ β` (with `2 ≤ [F : ℚ]`), there
exists `γ ∈ Bˣ` with `γ * carayolStar γ = β`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section HermitianLandherr

/-- **Hermitian Landherr Congruence**: if `IsCarayolFrameFor β x_ad` and `IsCarayolPosBeta e₀ β`
hold over a totally real field `F` with `2 ≤ [F : ℚ]`, then `β` represents `1` under the Hermitian
form `(x, y) ↦ x * carayolStar y` on `B`. -/
theorem carayol_hermitian_congruence_one {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hF2 : 2 ≤ Module.finrank ℚ F)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {β : (carayolAlg D (cmCompositum F d))ˣ} {x_ad : carayolAdelicUnits D (cmCompositum F d)}
    (hframe : IsCarayolFrameFor β x_ad) (hpos : IsCarayolPosBeta e₀ β) :
    ∃ γ : (carayolAlg D (cmCompositum F d))ˣ, γ.val * carayolStar γ.val = β.val := by
  let E := cmCompositum F d; let B := carayolAlg D E
  obtain ⟨u₀, hu₀⟩ := exists_cmNorm_eq_quatNrd_beta hindef d e₀ hframe hpos
  obtain ⟨e, d_c, tE, hmul, hdet⟩ := carayol_hermitian_vplus_gram d hu₀ hframe.1
  obtain ⟨σ, t', ht'_sq, hram_pos, hneg0, hneg1, hpos2, hpos3⟩ :=
    carayol_ram_and_split_sig_of_diag hindef hF2 d e₀ e d_c tE hmul hdet hpos
  let d₀ := d_c (σ 0); let d₁ := d_c (σ 1); let d₂ := d_c (σ 2); let d₃ := d_c (σ 3)
  have hperm_prod : d₀ * d₁ * d₂ * d₃ = t' ^ 2 := by
    have h4 : d₀ * d₁ * d₂ * d₃ = ∏ j : Fin 4, d_c (σ j) := by
      rw [Fin.prod_univ_four]
    have h4' : ∏ j : Fin 4, d_c j = d_c 0 * d_c 1 * d_c 2 * d_c 3 := by
      rw [Fin.prod_univ_four]
    rw [h4, Fintype.prod_equiv σ _ d_c (fun _ ↦ rfl), h4', ht'_sq]
  let qa : Fˣ := -(d₂ / d₀)
  let qb : Fˣ := -(d₃ / d₀)
  have hqa₀ : 0 < realEmb τ₀ qa := by
    rw [show (qa : F) = -(d₂.val / d₀.val) from by simp [qa, div_eq_mul_inv], map_neg, map_div₀]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hpos2 hneg0)
  have hqb₀ : 0 < realEmb τ₀ qb := by
    rw [show (qb : F) = -(d₃.val / d₀.val) from by simp [qb, div_eq_mul_inv], map_neg, map_div₀]
    exact neg_pos.mpr (div_neg_of_pos_of_neg hpos3 hneg0)
  have hqa_neg (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : realEmb τ qa < 0 := by
    rw [show (qa : F) = -(d₂.val / d₀.val) from by simp [qa, div_eq_mul_inv], map_neg, map_div₀]
    exact neg_neg_of_pos (div_pos (hram_pos τ hτ (σ 2)) (hram_pos τ hτ (σ 0)))
  have hqb_neg (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : realEmb τ qb < 0 := by
    rw [show (qb : F) = -(d₃.val / d₀.val) from by simp [qb, div_eq_mul_inv], map_neg, map_div₀]
    exact neg_neg_of_pos (div_pos (hram_pos τ hτ (σ 3)) (hram_pos τ hτ (σ 0)))
  have hc_pos (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : 0 < realEmb τ (d₀⁻¹ : Fˣ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
    exact inv_pos.mpr (hram_pos τ hτ (σ 0))
  obtain ⟨y, hy⟩ := exists_quat_norm_eq_of_signs hqa₀ hqb₀ hqa_neg hqb_neg hc_pos
  have hy' : y.re ^ 2 - (qa : F) * y.imI ^ 2 - (qb : F) * y.imJ ^ 2 +
      (qa : F) * (qb : F) * y.imK ^ 2 = d₀.val⁻¹ := by
    simpa [QuaternionAlgebra.normForm_apply_coordinates] using hy
  let vals : Fin 4 → F := ![y.re, (t'.val / (d₀.val * d₁.val)) * y.imK, y.imI, y.imJ]
  let f : Fin 4 → F := fun i ↦ vals (σ.symm i)
  have hf_sum : d_c 0 * f 0 ^ 2 + d_c 1 * f 1 ^ 2 + d_c 2 * f 2 ^ 2 + d_c 3 * f 3 ^ 2 = 1 := by
    have hsum1 : d_c 0 * f 0 ^ 2 + d_c 1 * f 1 ^ 2 + d_c 2 * f 2 ^ 2 + d_c 3 * f 3 ^ 2 =
        ∑ i : Fin 4, d_c i * f i ^ 2 := by rw [Fin.sum_univ_four]
    have hsum2 : ∑ i : Fin 4, d_c i * f i ^ 2 =
        ∑ j : Fin 4, (d_c (σ j) : F) * vals j ^ 2 := by
      refine (Fintype.sum_equiv σ (fun j ↦ (d_c (σ j) : F) * vals j ^ 2)
        (fun i ↦ (d_c i : F) * f i ^ 2) fun j ↦ ?_).symm
      simp [f]
    rw [hsum1, hsum2, Fin.sum_univ_four]
    change (d₀ : F) * y.re ^ 2 + (d₁ : F) * ((t'.val / (d₀.val * d₁.val)) * y.imK) ^ 2 +
      (d₂ : F) * y.imI ^ 2 + (d₃ : F) * y.imJ ^ 2 = 1
    have hprod_F : (d₀ : F) * d₁ * d₂ * d₃ = t'.val ^ 2 := congrArg Units.val hperm_prod
    have ht_sq : ((t'.val / (d₀.val * d₁.val)) * y.imK) ^ 2 =
        (d₂.val * d₃.val / (d₀.val * d₁.val)) * y.imK ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, ← hprod_F]
      field_simp [d₀.ne_zero, d₁.ne_zero]
    have hqa_F : (qa : F) = -(d₂ : F) / d₀ := by simp [qa, div_eq_mul_inv]
    have hqb_F : (qb : F) = -(d₃ : F) / d₀ := by simp [qb, div_eq_mul_inv]
    have h_id (qa' qb' r i j k : F) (h1 : qa' = -(d₂ : F) / d₀) (h2 : qb' = -(d₃ : F) / d₀) :
        (d₀ : F) * r ^ 2 + (d₁ : F) * ((d₂.val * d₃.val / (d₀.val * d₁.val)) * k ^ 2) +
          (d₂ : F) * i ^ 2 + (d₃ : F) * j ^ 2 =
          (d₀ : F) * (r ^ 2 - qa' * i ^ 2 - qb' * j ^ 2 + qa' * qb' * k ^ 2) := by
      rw [h1, h2]; field_simp [d₀.ne_zero, d₁.ne_zero]; ring
    rw [ht_sq, h_id (qa : F) (qb : F) y.re y.imI y.imJ y.imK hqa_F hqb_F, hy', mul_inv_cancel₀ d₀.ne_zero]
  let x : B := algebraMap F E (f 0) • e 0 + algebraMap F E (f 1) • e 1 +
    algebraMap F E (f 2) • e 2 + algebraMap F E (f 3) • e 3
  have hx_mul : x * carayolStar x = β.val := by
    have h := hmul (f 0) (f 1) (f 2) (f 3)
    dsimp only at h
    rwa [hf_sum, map_one, one_smul] at h
  have hnrd_ne : quatNrd x ≠ 0 := fun h0 ↦ by
    have h1 : x * (carayolStar x * (β⁻¹ : Bˣ).val) = 1 := by
      rw [← mul_assoc, hx_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hn : quatNrd x * quatNrd (carayolStar x * (β⁻¹ : Bˣ).val) = 1 := by
      rw [← map_mul, h1, map_one]
    rw [h0, zero_mul] at hn; exact zero_ne_one hn
  let x_inv : B := (quatNrd x)⁻¹ • star x
  have hR : x * x_inv = 1 := by
    dsimp only [x_inv]
    rw [mul_smul_comm, quat_mul_star_eq_nrd', ← mul_one ({ re := quatNrd x, imI := 0, imJ := 0, imK := 0 } : B),
      ← quat_smul_eq_quatMap, smul_smul, inv_mul_cancel₀ hnrd_ne, one_smul]
  have hL : x_inv * x = 1 := by
    dsimp only [x_inv]
    let sx : ℍ[E, algebraMap F E D.a, algebraMap F E D.b] := star x
    have hmul : (x : ℍ[E, algebraMap F E D.a, algebraMap F E D.b]) * sx =
        ⟨quatNrd x, 0, 0, 0⟩ := quat_mul_star_eq_nrd' x
    have hsx_nrd : quatNrd sx = quatNrd x := by
      have hmul_nrd := congrArg quatNrd hmul
      rw [map_mul, show quatNrd (⟨quatNrd x, 0, 0, 0⟩ : ℍ[E, algebraMap F E D.a, algebraMap F E D.b]) =
        quatNrd x * quatNrd x from by simp [quatNrd]] at hmul_nrd
      exact mul_left_cancel₀ hnrd_ne hmul_nrd
    have hst : sx * star sx = ({ re := quatNrd x, imI := 0, imJ := 0, imK := 0 } : B) := by
      rw [← hsx_nrd]; exact quat_mul_star_eq_nrd' sx
    rw [show (quatNrd x)⁻¹ • star x * x = (quatNrd x)⁻¹ • (sx * star sx) from by
        dsimp [sx]; rw [smul_mul_assoc, star_star],
      hst, ← mul_one ({ re := quatNrd x, imI := 0, imJ := 0, imK := 0 } : B),
      ← quat_smul_eq_quatMap, smul_smul, inv_mul_cancel₀ hnrd_ne, one_smul]
  exact ⟨⟨x, x_inv, hR, hL⟩, hx_mul⟩

end HermitianLandherr

end Lib.HilbertGalois.Carayol
