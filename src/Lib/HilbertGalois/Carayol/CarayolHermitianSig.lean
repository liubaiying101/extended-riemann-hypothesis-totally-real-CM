module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
import Lib.HilbertGalois.Carayol.CarayolHermitianOrth
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Signature `(2, 2)` at `τ₀` and `(4, 0)` at `τ ≠ τ₀` for Carayol `V⁺`

Proves `carayol_ram_and_split_sig_of_diag`: given an orthogonal `F`-basis `(e₀, e₁, e₂, e₃)`
representing `(d_c i) • β` with `∏ d_c i = tE^2`, combines `carayol_ram_pos_and_det_sq` with the
complex symplectic diagonalization `Z = P⁻¹ g₀⁻¹ M P` to conclude that `d_c` has signature `(2, 2)`
at the split place `τ₀`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section SplitSignature

theorem carayol_ram_and_split_sig_of_diag {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hF2 : 2 ≤ Module.finrank ℚ F)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {β : (carayolAlg D (cmCompositum F d))ˣ}
    (e : Fin 4 → carayolAlg D (cmCompositum F d)) (d_c : Fin 4 → Fˣ)
    (tE : (cmCompositum F d)ˣ)
    (hmul : ∀ (x₀ x₁ x₂ x₃ : F),
      let x : carayolAlg D (cmCompositum F d) :=
        algebraMap F (cmCompositum F d) x₀ • e 0 +
        algebraMap F (cmCompositum F d) x₁ • e 1 +
        algebraMap F (cmCompositum F d) x₂ • e 2 +
        algebraMap F (cmCompositum F d) x₃ • e 3
      x * carayolStar x =
        algebraMap F (cmCompositum F d)
          (d_c 0 * x₀ ^ 2 + d_c 1 * x₁ ^ 2 + d_c 2 * x₂ ^ 2 + d_c 3 * x₃ ^ 2) • β.val)
    (hdet : algebraMap F (cmCompositum F d) (d_c 0 * d_c 1 * d_c 2 * d_c 3) = tE.val ^ 2)
    (hpos : IsCarayolPosBeta e₀ β) :
    ∃ (σ : Equiv.Perm (Fin 4)) (t' : Fˣ),
      (d_c 0 * d_c 1 * d_c 2 * d_c 3 = t' ^ 2) ∧
      (∀ (τ : InfinitePlace F), τ ≠ τ₀ → ∀ i : Fin 4, 0 < realEmb τ (d_c i)) ∧
      realEmb τ₀ (d_c (σ 0)) < 0 ∧ realEmb τ₀ (d_c (σ 1)) < 0 ∧
      0 < realEmb τ₀ (d_c (σ 2)) ∧ 0 < realEmb τ₀ (d_c (σ 3)) := by
  let E := cmCompositum F d
  have hdiag (i : Fin 4) : e i * carayolStar (e i) = algebraMap F E (d_c i) • β.val := by
    fin_cases i
    · simpa using hmul 1 0 0 0
    · simpa using hmul 0 1 0 0
    · simpa using hmul 0 0 1 0
    · simpa using hmul 0 0 0 1
  obtain ⟨t', ht'_sq, hram_pos⟩ :=
    carayol_ram_pos_and_det_sq hindef hF2 d e₀ e d_c tE hdiag hdet hpos
  have hP0 : 0 < realEmb τ₀ (d_c 0 * d_c 1 * d_c 2 * d_c 3) := by
    rw [← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ht'_sq, Units.val_pow_eq_pow_val, map_pow]
    exact sq_pos_of_ne_zero ((map_ne_zero_iff _ (realEmb τ₀).injective).mpr t'.ne_zero)
  obtain ⟨g₀, hg₀⟩ := hpos.1
  let S_mat : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ splitQuatToMat F d e₀ (e i)
  have hS_diag (i : Fin 4) : S_mat i * (-sympJ0C) * (S_mat i)ᴴ * sympJ0C =
      (realEmb τ₀ (d_c i) : ℂ) • (g₀.val * (-sympJ0C) * g₀.valᴴ * sympJ0C) := by
    have hhom := splitQuatToMat_hom_and_trace (F := F) d e₀
    calc S_mat i * (-sympJ0C) * (S_mat i)ᴴ * sympJ0C
        = splitQuatToMat F d e₀ (e i * carayolStar (e i)) := by
          rw [hhom.2.2.1, splitQuatToMat_star]; simp only [S_mat, mul_assoc]
      _ = (realEmb τ₀ (d_c i) : ℂ) • (g₀.val * (-sympJ0C) * g₀.valᴴ * sympJ0C) := by
          rw [hdiag i, splitQuatToMat_smul_F, hg₀]; simp only [mul_assoc]
  have hS_cross {i j : Fin 4} (hij : i ≠ j) :
      S_mat i * (-sympJ0C) * (S_mat j)ᴴ * sympJ0C +
        S_mat j * (-sympJ0C) * (S_mat i)ᴴ * sympJ0C = 0 := by
    have hcross : e i * carayolStar (e j) + e j * carayolStar (e i) = 0 := by
      have hst_add (u v : carayolAlg D E) : carayolStar (u + v) = carayolStar u + carayolStar v :=
        QuaternionAlgebra.ext (star_add _ _)
          (by change -star (u.imI + v.imI) = -star u.imI + -star v.imI; rw [star_add, neg_add])
          (by change -star (u.imJ + v.imJ) = -star u.imJ + -star v.imJ; rw [star_add, neg_add])
          (by change -star (u.imK + v.imK) = -star u.imK + -star v.imK; rw [star_add, neg_add])
      have hsym {a b : Fin 4}
          (h : (e a + e b) * carayolStar (e a + e b) = algebraMap F E (d_c a + d_c b) • β.val) :
          (e b + e a) * carayolStar (e b + e a) = algebraMap F E (d_c b + d_c a) • β.val := by
        rwa [add_comm (e b) (e a), add_comm (d_c b : F) (d_c a)]
      have hbij (u v : Fin 4) (huv : u ≠ v) :
          (e u + e v) * carayolStar (e u + e v) =
            algebraMap F E (d_c u + d_c v) • β.val := by
        fin_cases u <;> fin_cases v
        all_goals first
          | exact absurd rfl huv
          | (have h1 := hmul 1 1 0 0; simpa [add_assoc] using h1)
          | (have h1 := hmul 1 0 1 0; simpa [add_assoc] using h1)
          | (have h1 := hmul 1 0 0 1; simpa [add_assoc] using h1)
          | (have h1 := hmul 0 1 1 0; simpa [add_assoc] using h1)
          | (have h1 := hmul 0 1 0 1; simpa [add_assoc] using h1)
          | (have h1 := hmul 0 0 1 1; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 1 1 0 0; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 1 0 1 0; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 1 0 0 1; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 0 1 1 0; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 0 1 0 1; simpa [add_assoc] using h1)
          | exact hsym (by have h1 := hmul 0 0 1 1; simpa [add_assoc] using h1)
      have htot := hbij i j hij
      rw [hst_add, add_mul, mul_add, mul_add, hdiag i, hdiag j, map_add, add_smul] at htot
      have h1 : (algebraMap F E (d_c i) • β.val + algebraMap F E (d_c j) • β.val) +
          (e i * carayolStar (e j) + e j * carayolStar (e i)) =
          (algebraMap F E (d_c i) • β.val + algebraMap F E (d_c j) • β.val) + 0 := by
        rw [add_zero]; calc _ = _ := by abel
          _ = algebraMap F E (d_c i) • β.val + algebraMap F E (d_c j) • β.val := htot
      exact add_left_cancel h1
    have hhom := splitQuatToMat_hom_and_trace (F := F) d e₀
    have hzero : splitQuatToMat F d e₀ 0 = 0 := by
      have h1 := hhom.2.1 0 0; rw [add_zero] at h1
      exact (add_left_cancel ((add_zero _).trans h1)).symm
    have h0 := congrArg (splitQuatToMat F d e₀) hcross
    rw [hhom.2.1, hhom.2.2.1, hhom.2.2.1, splitQuatToMat_star, splitQuatToMat_star, hzero] at h0
    simpa [S_mat, mul_assoc] using h0
  let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; Complex.I, -Complex.I]
  let Pinv : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • Pᴴ
  let Dsig : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let Z : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun r ↦ Pinv * ((g₀⁻¹ : GL (Fin 2) ℂ).val * ∑ i : Fin 4, (r i : ℂ) • S_mat i) * P
      map_add' := fun r s ↦ by
        simp only [Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib, mul_add, add_mul]
      map_smul' := fun c r ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, ← smul_smul, ← Finset.smul_sum,
          mul_smul_comm, smul_mul_assoc, RingHom.id_apply]; rfl }
  have hZ_eq (r : Fin 4 → ℝ) :
      Z r * Dsig * (Z r)ᴴ =
        ((∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2 : ℝ) : ℂ) • Dsig := by
    let M := ∑ i : Fin 4, (r i : ℂ) • S_mat i
    let Y := (g₀⁻¹ : GL (Fin 2) ℂ).val * M
    let q : ℝ := ∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2
    have hM : M * (-sympJ0C) * Mᴴ * sympJ0C = (q : ℂ) • (g₀.val * (-sympJ0C) * g₀.valᴴ * sympJ0C) := by
      let C_term (i j : Fin 4) := ((r i * r j : ℝ) : ℂ) • (S_mat i * (-sympJ0C) * (S_mat j)ᴴ * sympJ0C)
      have hterm (i j : Fin 4) : ((r i : ℂ) • S_mat i) * (-sympJ0C) * ((r j : ℂ) • S_mat j)ᴴ * sympJ0C =
          C_term i j := by
        dsimp [C_term]
        rw [Matrix.conjTranspose_smul, star_trivial,
          smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul]
      have hM_sum : M * (-sympJ0C) * Mᴴ * sympJ0C = ∑ i : Fin 4, ∑ j : Fin 4, C_term i j := by
        simp only [M, Finset.sum_mul, Matrix.conjTranspose_sum, Finset.mul_sum, hterm]
        exact Finset.sum_comm
      have hpair (i j : Fin 4) (hij : i ≠ j) : C_term i j + C_term j i = 0 := by
        dsimp [C_term]; rw [mul_comm (r j) (r i), ← smul_add, hS_cross hij, smul_zero]
      have hdecomp : (∑ i : Fin 4, ∑ j : Fin 4, C_term i j) =
          (C_term 0 0 + C_term 1 1 + C_term 2 2 + C_term 3 3) +
            ((C_term 0 1 + C_term 1 0) + (C_term 0 2 + C_term 2 0) + (C_term 0 3 + C_term 3 0) +
              (C_term 1 2 + C_term 2 1) + (C_term 1 3 + C_term 3 1) + (C_term 2 3 + C_term 3 2)) := by
        simp only [Fin.sum_univ_four]; abel
      have hsq (k : Fin 4) : r k * r k * realEmb τ₀ (d_c k) = realEmb τ₀ (d_c k) * r k ^ 2 := by ring
      rw [hM_sum, hdecomp, hpair 0 1 (by decide), hpair 0 2 (by decide), hpair 0 3 (by decide),
        hpair 1 2 (by decide), hpair 1 3 (by decide), hpair 2 3 (by decide)]
      simp only [add_zero, C_term, hS_diag, smul_smul, ← Complex.ofReal_mul, hsq, q, Fin.sum_univ_four,
        Complex.ofReal_add, add_smul]
    have hY1 : Y * (-sympJ0C) * Yᴴ * sympJ0C = (q : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hgg : (g₀⁻¹ : GL (Fin 2) ℂ).val * g₀.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hsy : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
      have hsy2 : (-sympJ0C) * sympJ0C = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
      have hghg : (-sympJ0C) * g₀.valᴴ * sympJ0C * (-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C = 1 := by
        have hgH : g₀.valᴴ * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ = 1 := by rw [← Matrix.conjTranspose_mul, hgg, Matrix.conjTranspose_one]
        calc (-sympJ0C) * g₀.valᴴ * sympJ0C * (-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C
            = (-sympJ0C) * g₀.valᴴ * (sympJ0C * (-sympJ0C)) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C := by simp only [mul_assoc]
          _ = (-sympJ0C) * (g₀.valᴴ * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ) * sympJ0C := by rw [hsy, mul_one]; simp only [mul_assoc]
          _ = 1 := by rw [hgH, mul_one, hsy2]
      calc Y * (-sympJ0C) * Yᴴ * sympJ0C
          = (g₀⁻¹ : GL (Fin 2) ℂ).val * (M * (-sympJ0C) * Mᴴ * sympJ0C) *
              ((-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C) := by
            simp only [Y, Matrix.conjTranspose_mul, mul_assoc]
            rw [← mul_assoc sympJ0C (-sympJ0C), hsy, one_mul]
        _ = (q : ℂ) • ((g₀⁻¹ : GL (Fin 2) ℂ).val * (g₀.val * (-sympJ0C) * g₀.valᴴ * sympJ0C) *
              ((-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C)) := by
            rw [hM, mul_smul_comm, smul_mul_assoc]
        _ = (q : ℂ) • 1 := by
            congr 1
            calc ((g₀⁻¹ : GL (Fin 2) ℂ).val * (g₀.val * (-sympJ0C) * g₀.valᴴ * sympJ0C) *
                    ((-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C))
                = ((g₀⁻¹ : GL (Fin 2) ℂ).val * g₀.val) * ((-sympJ0C) * g₀.valᴴ * sympJ0C * (-sympJ0C) * ((g₀⁻¹ : GL (Fin 2) ℂ).val)ᴴ * sympJ0C) := by
                  simp only [mul_assoc]
              _ = 1 := by rw [hgg, one_mul, hghg]
    let H : Matrix (Fin 2) (Fin 2) ℂ := Complex.I • sympJ0C
    have hYH : Y * H * Yᴴ = (q : ℂ) • H := by
      have hsy : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
      have h1 := congrArg (· * (Complex.I • (-sympJ0C))) hY1
      simp only [mul_assoc, mul_smul_comm, smul_mul_assoc] at h1
      rw [hsy, mul_one, one_mul] at h1
      have hlhs : Complex.I • (Y * (-sympJ0C * Yᴴ)) = -(Y * H * Yᴴ) := by
        simp only [H, mul_neg, neg_mul, smul_neg, mul_smul_comm, smul_mul_assoc, mul_assoc]
      rw [show (Complex.I • (q : ℂ) • (-sympJ0C)) = -((q : ℂ) • H) by
        simp [H, smul_comm Complex.I, smul_neg], hlhs] at h1
      exact neg_inj.mp h1
    have hPH : P * Dsig * Pᴴ = (2 : ℂ) • H := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, Dsig, H, sympJ0C, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> ring
    have hPP : Pinv * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Pinv, P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
        ring_nf <;> simp [Complex.I_sq] <;> norm_num
    have hPinvH : Pinv * H * Pinvᴴ = (1 / 2 : ℂ) • Dsig := by
      have hH2 : H = (1 / 2 : ℂ) • (P * Dsig * Pᴴ) := by rw [hPH, smul_smul]; norm_num
      have hPinv_H : Pinvᴴ = (1 / 2 : ℂ) • P := by
        simp [Pinv, Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose]
      have h2 : Pᴴ * P = (2 : ℂ) • 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;> norm_num
      have hPP' : Pᴴ * Pinvᴴ = 1 := by
        rw [hPinv_H, mul_smul_comm, h2, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
      calc Pinv * H * Pinvᴴ
          = (1 / 2 : ℂ) • ((Pinv * P) * Dsig * (Pᴴ * Pinvᴴ)) := by
            rw [hH2, mul_smul_comm, smul_mul_assoc]; simp only [mul_assoc]
        _ = (1 / 2 : ℂ) • Dsig := by rw [hPP, one_mul, hPP', mul_one]
    have hZ_def : Z r = Pinv * Y * P := rfl
    have hZ_H : (Z r)ᴴ = Pᴴ * Yᴴ * Pinvᴴ := by simp [hZ_def, Matrix.conjTranspose_mul, mul_assoc]
    calc Z r * Dsig * (Z r)ᴴ
        = Pinv * Y * (P * Dsig * Pᴴ) * Yᴴ * Pinvᴴ := by rw [hZ_H, hZ_def]; simp only [mul_assoc]
      _ = (2 : ℂ) • (Pinv * (Y * H * Yᴴ) * Pinvᴴ) := by
          rw [hPH]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = (2 * q : ℂ) • (Pinv * H * Pinvᴴ) := by
          rw [hYH, mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
      _ = (q : ℂ) • Dsig := by rw [hPinvH, smul_smul]; congr 1; ring
  have hLHS00 (r : Fin 4 → ℝ) : ((Z r * Dsig * (Z r)ᴴ) 0 0).re =
      ((Z r 0 0).re ^ 2 + (Z r 0 0).im ^ 2) - ((Z r 0 1).re ^ 2 + (Z r 0 1).im ^ 2) := by
    simp [Dsig, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def, sq]; ring
  have hLHS11 (r : Fin 4 → ℝ) : ((Z r * Dsig * (Z r)ᴴ) 1 1).re =
      ((Z r 1 0).re ^ 2 + (Z r 1 0).im ^ 2) - ((Z r 1 1).re ^ 2 + (Z r 1 1).im ^ 2) := by
    simp [Dsig, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.star_def, sq]; ring
  have hnot_pos : ¬ ∀ i : Fin 4, 0 < realEmb τ₀ (d_c i) := by
    intro hall
    let Lpos : (Fin 4 → ℝ) →ₗ[ℝ] ℂ × ℂ :=
      { toFun := fun r ↦ (Z r 0 0, Z r 1 1)
        map_add' := fun r s ↦ by simp [map_add]
        map_smul' := fun c r ↦ by simp [map_smul] }
    have hker : LinearMap.ker Lpos = ⊥ := by
      rw [eq_bot_iff]; intro r hr
      have h00 : Z r 0 0 = 0 := congrArg Prod.fst hr
      have hZ00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) (hZ_eq r)
      rw [hLHS00 r, h00, Complex.zero_re, Complex.zero_im, zero_pow two_ne_zero, add_zero, zero_sub] at hZ00
      simp only [Dsig, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
        mul_one, Complex.ofReal_re] at hZ00
      by_contra hr0
      obtain ⟨i₀, hi₀⟩ := by_contra (fun h ↦ hr0 (funext fun i ↦ not_not.mp (not_exists.mp h i)))
      have hq_pos : 0 < ∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2 :=
        Finset.sum_pos' (fun i _ ↦ mul_nonneg (hall i).le (sq_nonneg _))
          ⟨i₀, Finset.mem_univ _, mul_pos (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
      linarith [sq_nonneg (Z r 0 1).re, sq_nonneg (Z r 0 1).im]
    have hsurj : LinearMap.range Lpos = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have hsum := LinearMap.finrank_range_add_finrank_ker Lpos
      rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hsum
      have hC2 : Module.finrank ℝ (ℂ × ℂ) = 4 := by rw [Module.finrank_prod, Complex.finrank_real_complex]
      linarith
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp (hsurj ▸ Submodule.mem_top : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.range Lpos)
    have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hr; exact zero_ne_one (congrArg Prod.fst hr)
    obtain ⟨i₀, hi₀⟩ := by_contra (fun h ↦ hr_ne (funext fun i ↦ not_not.mp (not_exists.mp h i)))
    have hq_pos : 0 < ∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hall i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ _, mul_pos (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
    have h11 : Z r 1 1 = 0 := congrArg Prod.snd hr
    have hZ11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).re) (hZ_eq r)
    rw [hLHS11 r, h11, Complex.zero_re, Complex.zero_im, zero_pow two_ne_zero, add_zero, sub_zero] at hZ11
    simp only [Dsig, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re] at hZ11
    linarith [sq_nonneg (Z r 1 0).re, sq_nonneg (Z r 1 0).im]
  have hnot_neg : ¬ ∀ i : Fin 4, realEmb τ₀ (d_c i) < 0 := by
    intro hall
    let Lneg : (Fin 4 → ℝ) →ₗ[ℝ] ℂ × ℂ :=
      { toFun := fun r ↦ (Z r 0 1, Z r 1 0)
        map_add' := fun r s ↦ by simp [map_add]
        map_smul' := fun c r ↦ by simp [map_smul] }
    have hker : LinearMap.ker Lneg = ⊥ := by
      rw [eq_bot_iff]; intro r hr
      have h01 : Z r 0 1 = 0 := congrArg Prod.fst hr
      have hZ00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 0).re) (hZ_eq r)
      rw [hLHS00 r, h01, Complex.zero_re, Complex.zero_im, zero_pow two_ne_zero, add_zero, sub_zero] at hZ00
      simp only [Dsig, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, smul_eq_mul,
        mul_one, Complex.ofReal_re] at hZ00
      by_contra hr0
      obtain ⟨i₀, hi₀⟩ := by_contra (fun h ↦ hr0 (funext fun i ↦ not_not.mp (not_exists.mp h i)))
      have hq_neg : ∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2 < 0 :=
        Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hall i).le (sq_nonneg _))
          ⟨i₀, Finset.mem_univ _, mul_neg_of_neg_of_pos (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
      linarith [sq_nonneg (Z r 0 0).re, sq_nonneg (Z r 0 0).im]
    have hsurj : LinearMap.range Lneg = ⊤ := Submodule.eq_top_of_finrank_eq <| by
      have hsum := LinearMap.finrank_range_add_finrank_ker Lneg
      rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hsum
      have hC2 : Module.finrank ℝ (ℂ × ℂ) = 4 := by rw [Module.finrank_prod, Complex.finrank_real_complex]
      linarith
    obtain ⟨r, hr⟩ := LinearMap.mem_range.mp (hsurj ▸ Submodule.mem_top : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.range Lneg)
    have hr_ne : r ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hr; exact zero_ne_one (congrArg Prod.fst hr)
    obtain ⟨i₀, hi₀⟩ := by_contra (fun h ↦ hr_ne (funext fun i ↦ not_not.mp (not_exists.mp h i)))
    have hq_neg : ∑ i : Fin 4, realEmb τ₀ (d_c i) * r i ^ 2 < 0 :=
      Finset.sum_neg' (fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hall i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ _, mul_neg_of_neg_of_pos (hall i₀) (sq_pos_of_ne_zero hi₀)⟩
    have h10 : Z r 1 0 = 0 := congrArg Prod.snd hr
    have hZ11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 1 1).re) (hZ_eq r)
    rw [hLHS11 r, h10, Complex.zero_re, Complex.zero_im, zero_pow two_ne_zero, add_zero, zero_sub] at hZ11
    simp only [Dsig, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      smul_eq_mul, mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re] at hZ11
    linarith [sq_nonneg (Z r 1 1).re, sq_nonneg (Z r 1 1).im]
  obtain ⟨σ, hs0, hs1, hs2, hs3⟩ := perm_two_neg_two_pos (fun i ↦ realEmb τ₀ (d_c i))
    (fun i ↦ (map_ne_zero_iff _ (realEmb τ₀).injective).mpr (d_c i).ne_zero)
    (by simpa [map_mul] using hP0) hnot_pos hnot_neg
  exact ⟨σ, t', ht'_sq, hram_pos, hs0, hs1, hs2, hs3⟩

end SplitSignature

end Lib.HilbertGalois.Carayol
