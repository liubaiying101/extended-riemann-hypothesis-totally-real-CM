module

public import Lib.General.Algebra.AdicCompletion
public import Lib.General.LinearAlgebra.MatrixPolynomials
public import Mathlib.Topology.Instances.Matrix
import Lib.GaloisRep.Pseudocharacter.SemisimpleRepresentations
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.NumberTheory.Padics.AlgebraicClosure.Basic

/-!
# 2D semisimplicity and Brauer–Nesbitt

Proves `exists_conj_of_trace_eq_2d_aux` and `exists_semisimplification_2d_aux`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Matrix

namespace Lib.HilbertGalois.Rational

/-- Explicit `2 × 2` characteristic polynomial `X² - (tr M) X + det M`. -/
lemma charpoly_fin_two {R : Type*} [CommRing R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.charpoly = X ^ 2 - C M.trace * X + C M.det := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.trace,
    Matrix.scalar_apply, Fin.sum_univ_two]
  ring

/-- 2D Brauer–Nesbitt via `New.IsTraceNondeg.exists_conj_of_trace_eq`. -/
theorem exists_conj_of_trace_eq_2d_aux {ℓ : ℕ} [New.ThePrime ℓ] {G : Type} [Group G]
    {r₁ r₂ : G →* GL (Fin 2) (PadicAlgCl ℓ)}
    (h₁ : New.IsTraceNondeg r₁) (h₂ : New.IsTraceNondeg r₂)
    (htr : ∀ g : G, (r₁ g).val.trace = (r₂ g).val.trace) :
    ∃ P : GL (Fin 2) (PadicAlgCl ℓ), ∀ g : G, r₁ g = P * r₂ g * P⁻¹ := by
  obtain ⟨P, hP⟩ := New.IsTraceNondeg.exists_conj_of_trace_eq
    (ρ := (Units.coeHom (Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))).comp r₂)
    h₁ (AlgHom.id (PadicAlgCl ℓ) _) h₂.hasSemiprimeSpan htr
  exact ⟨P, fun g ↦ eq_mul_inv_of_mul_eq (Units.ext (hP g))⟩

private lemma upperTri_of_not_isTraceNondeg {k G : Type} [Field k] [CharZero k] [Group G]
    (r : G →* GL (Fin 2) k) (hnot : ¬ New.IsTraceNondeg r) :
    ∃ Q : GL (Fin 2) k, ∀ g : G, (Q * r g * Q⁻¹).val 1 0 = 0 := by
  unfold New.IsTraceNondeg at hnot
  push Not at hnot
  obtain ⟨x, hx_span, hx_tr, hx0⟩ := hnot
  have htr_span : ∀ y ∈ Submodule.span k (Set.range fun g : G ↦ (r g).val), (x * y).trace = 0 := by
    intro y hy
    refine Submodule.span_induction (fun z hz ↦ ?_) (by simp) (fun a b _ _ ha hb ↦ by
      rw [mul_add, Matrix.trace_add, ha, hb, add_zero]) (fun c a _ ha ↦ by
      rw [mul_smul_comm, Matrix.trace_smul, ha, smul_zero]) hy
    obtain ⟨g, rfl⟩ := hz
    exact hx_tr g
  have htr1 : x.trace = 0 := by
    simpa using htr_span 1 (Submodule.subset_span ⟨1, by simp⟩)
  have htr2 : (x * x).trace = 0 := htr_span x hx_span
  have h1 : x 0 0 + x 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr1
  have hdet0 : x.det = 0 := by
    have h2 : (x * x) 0 0 + (x * x) 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using htr2
    simp only [Matrix.mul_apply, Fin.sum_univ_two] at h2
    rw [Matrix.det_fin_two]
    apply mul_left_cancel₀ (two_ne_zero (α := k))
    linear_combination (x 0 0 + x 1 1) * h1 - h2
  have hxsq : x * x = 0 := by
    ext i j
    have hdet' : x 0 0 * x 1 1 - x 0 1 * x 1 0 = 0 := by rwa [Matrix.det_fin_two] at hdet0
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination x 0 0 * h1 - hdet'
    · linear_combination x 0 1 * h1
    · linear_combination x 1 0 * h1
    · linear_combination x 1 1 * h1 - hdet'
  have hex_v : ∃ v : Fin 2 → k, x *ᵥ v ≠ 0 := by
    by_contra hall; push Not at hall; apply hx0; ext i j
    simpa [Matrix.mulVec_single] using congrFun (hall (Pi.single j 1)) i
  obtain ⟨e₂, he₁0⟩ := hex_v
  let e₁ : Fin 2 → k := x *ᵥ e₂
  have hxe₁ : x *ᵥ e₁ = 0 := by
    dsimp [e₁]; rw [Matrix.mulVec_mulVec, hxsq, Matrix.zero_mulVec]
  let Pmat : Matrix (Fin 2) (Fin 2) k := !![e₁ 0, e₂ 0; e₁ 1, e₂ 1]
  have hdetP : Pmat.det ≠ 0 := by
    intro hd
    have hcol : e₁ 0 * e₂ 1 - e₂ 0 * e₁ 1 = 0 := by
      simpa [Pmat, Matrix.det_fin_two, mul_comm] using hd
    rcases eq_or_ne (e₁ 0) 0 with h0 | h0
    · have h1' : e₁ 1 ≠ 0 := fun h1' ↦ he₁0 (by ext i; fin_cases i <;> assumption)
      have he20 : e₂ 0 = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp (by simpa [h0] using hcol))).resolve_right h1'
      have hscale : e₂ = (e₂ 1 / e₁ 1) • e₁ := by
        ext i; fin_cases i <;> simp [h0, he20, div_mul_cancel₀ _ h1']
      exact he₁0 (by rw [hscale, Matrix.mulVec_smul, hxe₁, smul_zero])
    · have hscale : e₂ = (e₂ 0 / e₁ 0) • e₁ := by
        ext i; fin_cases i
        · simp [div_mul_cancel₀ _ h0]
        · change e₂ 1 = (e₂ 0 / e₁ 0) * e₁ 1
          rw [div_mul_eq_mul_div, eq_comm, div_eq_iff h0]; linear_combination -hcol
      exact he₁0 (by rw [hscale, Matrix.mulVec_smul, hxe₁, smul_zero])
  let P : GL (Fin 2) k := Matrix.GeneralLinearGroup.mkOfDetNeZero Pmat hdetP
  refine ⟨P⁻¹, fun g ↦ ?_⟩
  have hPval : P.val = Pmat := rfl
  have hPx : P⁻¹.val * x * P.val = !![0, 1; 0, 0] := by
    have hmul : x * P.val = P.val * !![0, 1; 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> dsimp
      · simpa [hPval, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxe₁ 0
      · simp [hPval, Pmat, e₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simpa [hPval, Pmat, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hxe₁ 1
      · simp [hPval, Pmat, e₁, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, Matrix.one_mul]
  have htr0 : ((P⁻¹.val * x * P.val) * (P⁻¹ * r g * P).val).trace = 0 := by
    have heq : (P⁻¹.val * x * P.val) * (P⁻¹ * r g * P).val =
        P⁻¹.val * (x * (r g).val) * P.val := by
      simp only [Units.val_mul, Matrix.mul_assoc]
      congr 1; rw [← Matrix.mul_assoc P.val, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [heq, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    exact hx_tr g
  rw [hPx] at htr0
  simpa [Matrix.trace, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using htr0

/-- Continuous 2D semisimplification preserving charpoly and kernel. -/
theorem exists_semisimplification_2d_aux {ℓ : ℕ} [New.ThePrime ℓ]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (r : G →* GL (Fin 2) (PadicAlgCl ℓ)) (hr : Continuous r) :
    ∃ r_ss : G →* GL (Fin 2) (PadicAlgCl ℓ),
      Continuous r_ss ∧ New.IsTraceNondeg r_ss ∧
      (∀ g : G, (r_ss g).val.charpoly = (r g).val.charpoly) ∧
      (∀ g : G, r g = 1 → r_ss g = 1) ∧
      (r_ss = r ∨ ∃ Q : GL (Fin 2) (PadicAlgCl ℓ),
        ∀ g : G, (Q * r_ss g * Q⁻¹).val 1 0 = 0 ∧ (Q * r_ss g * Q⁻¹).val 0 1 = 0) := by
  by_cases hnd : New.IsTraceNondeg r
  · exact ⟨r, hr, hnd, fun _ ↦ rfl, fun _ h ↦ h, Or.inl rfl⟩
  · obtain ⟨Q, hQ⟩ := upperTri_of_not_isTraceNondeg r hnd
    let M : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := fun g ↦ (Q * r g * Q⁻¹).val
    have hM10 : ∀ g : G, M g 1 0 = 0 := hQ
    have hM_mul : ∀ g h : G, M (g * h) = M g * M h := fun g h ↦ by
      simp only [M, map_mul, ← Units.val_mul]; congr 1; group
    have hM_det : ∀ g : G, M g 0 0 * M g 1 1 ≠ 0 := fun g ↦ by
      have hdet : (M g).det ≠ 0 := (Q * r g * Q⁻¹).det.ne_zero
      rw [Matrix.det_fin_two, hM10 g, mul_zero, sub_zero] at hdet; exact hdet
    let dMat : G → Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ) := fun g ↦ !![M g 0 0, 0; 0, M g 1 1]
    have hd_det : ∀ g : G, (dMat g).det ≠ 0 := fun g ↦ by
      simpa [dMat, Matrix.det_fin_two] using hM_det g
    let r_ss : G →* GL (Fin 2) (PadicAlgCl ℓ) :=
      { toFun := fun g ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (dMat g) (hd_det g)
        map_one' := by apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [dMat, M]
        map_mul' := fun g h ↦ by
          apply Units.ext; ext i j
          fin_cases i <;> fin_cases j
          · simp [dMat, hM_mul, Matrix.mul_apply, Fin.sum_univ_two, hM10 h]
          · simp [dMat, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [dMat, Matrix.mul_apply, Fin.sum_univ_two]
          · simp [dMat, hM_mul, Matrix.mul_apply, Fin.sum_univ_two, hM10 g] }
    have hr_ss_cont : Continuous r_ss := by
      have hM_cont : Continuous M := by
        have h1 : Continuous (fun g ↦ (r g : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) :=
          Units.continuous_iff.mp hr |>.1
        have h2 : M = fun g ↦ Q.val * (r g).val * Q⁻¹.val := by ext g i j; simp [M]
        rw [h2]; fun_prop
      have hd_cont : Continuous dMat := by
        refine continuous_matrix fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> dsimp [dMat]
        · exact (continuous_apply 0).comp ((continuous_apply 0).comp hM_cont)
        · exact continuous_const
        · exact continuous_const
        · exact (continuous_apply 1).comp ((continuous_apply 1).comp hM_cont)
      rw [Units.continuous_iff]
      refine ⟨hd_cont, ?_⟩
      change Continuous fun g : G ↦
        (((r_ss g)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))
      have hinv : (fun g : G ↦
          (((r_ss g)⁻¹ : GL (Fin 2) (PadicAlgCl ℓ)) : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) =
          dMat ∘ Inv.inv := by
        ext g i j; rw [← map_inv r_ss]; rfl
      rw [hinv]; exact hd_cont.comp continuous_inv
    have hr_ss_nd : New.IsTraceNondeg r_ss := by
      intro x hx_span hx_tr
      have hdiag : x 0 1 = 0 ∧ x 1 0 = 0 := by
        refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
          (fun a b _ _ ha hb ↦ by simp [ha.1, ha.2, hb.1, hb.2])
          (fun c a _ ha ↦ by simp [ha.1, ha.2]) hx_span
        obtain ⟨g, rfl⟩ := hz; simp [r_ss, dMat]
      have htr_eq : ∀ g : G, x 0 0 * M g 0 0 + x 1 1 * M g 1 1 = 0 := fun g ↦ by
        simpa [r_ss, dMat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, hdiag.1, hdiag.2] using hx_tr g
      by_cases hsame : ∀ g : G, M g 0 0 = M g 1 1
      · have hscalar : x 0 0 = x 1 1 := by
          refine Submodule.span_induction (fun z hz ↦ ?_) (by simp)
            (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun c a _ ha ↦ by simp [ha]) hx_span
          obtain ⟨g, rfl⟩ := hz; simpa [r_ss, dMat] using hsame g
        have h1 := htr_eq 1
        simp only [M, map_one, mul_one, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq] at h1
        have h00 : x 0 0 = 0 := by
          have : (2 : PadicAlgCl ℓ) * x 0 0 = 0 := by linear_combination h1 + hscalar
          exact (mul_eq_zero.mp this).resolve_left two_ne_zero
        ext i j; fin_cases i <;> fin_cases j <;> simp [hdiag.1, hdiag.2, h00, ← hscalar]
      · push Not at hsame; obtain ⟨g₀, hg₀⟩ := hsame
        have h1 : x 0 0 + x 1 1 = 0 := by simpa [M] using htr_eq 1
        have h00 : x 0 0 = 0 :=
          (mul_eq_zero.mp (by linear_combination htr_eq g₀ - M g₀ 1 1 * h1 :
            x 0 0 * (M g₀ 0 0 - M g₀ 1 1) = 0)).resolve_right (sub_ne_zero.mpr hg₀)
        have h11 : x 1 1 = 0 := by linear_combination h1 - h00
        ext i j; fin_cases i <;> fin_cases j <;> simp [hdiag.1, hdiag.2, h00, h11]
    refine ⟨r_ss, hr_ss_cont, hr_ss_nd, fun g ↦ ?_, fun g hg ↦ ?_, Or.inr ⟨1, fun g ↦ by simp [r_ss, dMat]⟩⟩
    · rw [charpoly_fin_two, charpoly_fin_two]
      have htr_M : (r_ss g).val.trace = (r g).val.trace := by
        have h1 : (r_ss g).val.trace = (M g).trace := by simp [r_ss, dMat, Matrix.trace, Fin.sum_univ_two]
        rw [h1]; simp only [M, Units.val_mul]; rw [Matrix.trace_mul_cycle]; simp
      have hdet_M : (r_ss g).val.det = (r g).val.det := by
        have h1 : (r_ss g).val.det = (M g).det := by
          rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp [r_ss, dMat, hM10 g]
        rw [h1]
        have hQdet : Q.val.det * Q⁻¹.val.det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        simp only [M, Units.val_mul, Matrix.det_mul]
        calc Q.val.det * (r g).val.det * Q⁻¹.val.det
            = (Q.val.det * Q⁻¹.val.det) * (r g).val.det := by ring
          _ = (r g).val.det := by rw [hQdet, one_mul]
      rw [htr_M, hdet_M]
    · apply Units.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [r_ss, dMat, M, hg]

end Lib.HilbertGalois.Rational
