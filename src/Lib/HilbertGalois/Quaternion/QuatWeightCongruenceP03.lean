module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Lib.HilbertGalois.Quaternion.QuatWeightCongruenceP02
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Quaternion Matrix Kronecker nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QWC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section WeightMatrixHelpers
section SymWronskian
variable {K : Type*} [Field K] [CharZero K]

lemma symMatrix_mul_X_coeff (m : ℕ) (i₁ j₁ : Fin (m + 1)) (a b : Fin 2) :
    ∃ (cPlus : Fin (m + 2) → Fin (m + 2) → K)
      (cMinus : Fin m → Fin m → K),
      ∀ g : Matrix (Fin 2) (Fin 2) K,
        symMatrix m g i₁ j₁ * g a b =
          (∑ r : Fin (m + 2), ∑ s : Fin (m + 2), cPlus r s * symMatrix (m + 1) g r s) +
            if 1 ≤ m then g.det * ∑ r : Fin m, ∑ s : Fin m,
              cMinus r s * symMatrix (m - 1) g ⟨r.1, by omega⟩ ⟨s.1, by omega⟩
            else 0 := by
  classical
  have hmul_eq (g : Matrix (Fin 2) (Fin 2) K) (r : Fin (m + 2)) :
      symMatrix (m + 1) g r ⟨j₁.1 + b.1, by omega⟩ =
        ∑ i : Fin (m + 1), ∑ a' : Fin 2,
          if i.1 + a'.1 = r.1 then symMatrix m g i j₁ * g a' b else 0 := by
    have h1 : symLinHom g (MvPolynomial.monomial (symExp m j₁) 1 * MvPolynomial.X b) =
        symLinHom g (MvPolynomial.monomial (symExp m j₁) 1) * symLinHom g (MvPolynomial.X b) := map_mul _ _ _
    have h2 : MvPolynomial.monomial (symExp m j₁) (1 : K) * MvPolynomial.X b =
        MvPolynomial.monomial (symExp (m + 1) ⟨j₁.1 + b.1, by omega⟩) 1 := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, symExp_add_X]
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (symExp (m + 1) r))
      (h1.symm.trans (congrArg (symLinHom g) h2))
    change _ = symMatrix (m + 1) g r ⟨j₁.1 + b.1, by omega⟩ at hcoeff
    rw [← hcoeff, symLinHom_homogeneous]
    have hL : symLinHom g (MvPolynomial.X b) =
        ∑ a' : Fin 2, MvPolynomial.C (g a' b) * MvPolynomial.X a' := by
      simp [symLinHom, Fin.sum_univ_two]
    rw [hL, Finset.sum_mul]
    simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [show (MvPolynomial.C (symMatrix m g i j₁) * MvPolynomial.monomial (symExp m i) 1) *
        (MvPolynomial.C (g a' b) * MvPolynomial.X a') =
      MvPolynomial.C (symMatrix m g i j₁ * g a' b) *
        MvPolynomial.monomial (symExp m i + Finsupp.single a' 1) 1 by
      rw [MvPolynomial.X, mul_mul_mul_comm, ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]]
    rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    simp only [symExp_mul_X_eq_iff]
  by_cases h0 : a = 0 ∧ i₁.1 = 0
  · rcases h0 with ⟨rfl, hi0⟩
    have hi1 : i₁ = 0 := Fin.ext hi0
    refine ⟨fun r s ↦ if r = 0 ∧ s = ⟨j₁.1 + b.1, by omega⟩ then 1 else 0, fun _ _ ↦ 0, fun g ↦ ?_⟩
    have hsum0 : (∑ r : Fin (m + 2), ∑ s : Fin (m + 2),
        (if r = 0 ∧ s = ⟨j₁.1 + b.1, by omega⟩ then (1 : K) else 0) * symMatrix (m + 1) g r s) =
        symMatrix (m + 1) g 0 ⟨j₁.1 + b.1, by omega⟩ := by
      rw [Finset.sum_eq_single (0 : Fin (m + 2)) (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single ⟨j₁.1 + b.1, by omega⟩ (fun s _ hs ↦ by simp [hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    simp only [zero_mul, Finset.sum_const_zero, hsum0, hmul_eq g 0]
    rw [Finset.sum_eq_single (0 : Fin (m + 1)) (fun i _ hi ↦ by
        rw [Finset.sum_eq_zero]; intro a' _
        split_ifs with h
        · exfalso; exact hi (Fin.ext (by have := i.isLt; have := a'.isLt; simp only [Fin.val_zero] at h; omega))
        · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (0 : Fin 2) (fun a' _ ha' ↦ by
        split_ifs with h
        · exfalso; exact ha' (Fin.ext (by have := a'.isLt; simp only [Fin.val_zero] at h; omega))
        · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hi1]
  by_cases hm : a = 1 ∧ i₁.1 = m
  · rcases hm with ⟨rfl, him⟩
    have him' : i₁ = ⟨m, by omega⟩ := Fin.ext him
    let mFin : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let r₀ : Fin (m + 2) := ⟨m + 1, by omega⟩
    refine ⟨fun r s ↦ if r = r₀ ∧ s = ⟨j₁.1 + b.1, by omega⟩ then 1 else 0, fun _ _ ↦ 0, fun g ↦ ?_⟩
    simp only [zero_mul, mul_zero, Finset.sum_const_zero, ite_self]
    have hsum : (∑ r : Fin (m + 2), ∑ s : Fin (m + 2),
        (if r = r₀ ∧ s = ⟨j₁.1 + b.1, by omega⟩ then (1 : K) else 0) * symMatrix (m + 1) g r s) =
        symMatrix (m + 1) g r₀ ⟨j₁.1 + b.1, by omega⟩ := by
      rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single ⟨j₁.1 + b.1, by omega⟩ (fun s _ hs ↦ by simp [hs])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    rw [add_zero, hsum, hmul_eq g r₀]
    rw [Finset.sum_eq_single mFin (fun i _ hi ↦ Finset.sum_eq_zero fun a' _ ↦ by
        split_ifs with h
        · exfalso; exact hi (Fin.ext (by have := i.isLt; have := a'.isLt; dsimp [mFin, r₀] at h ⊢; omega))
        · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (1 : Fin 2) (fun a' _ ha' ↦ by
        split_ifs with h
        · exfalso; exact ha' (Fin.ext (by have := a'.isLt; dsimp [mFin, r₀] at h ⊢; omega))
        · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mFin, r₀, him']
  have hm1 : 1 ≤ m := by
    by_contra! hm0
    have hm_zero : m = 0 := by omega
    subst hm_zero
    fin_cases a <;> fin_cases i₁ <;> simp_all
  have hi₁_lt : i₁.1 < m + 1 := i₁.isLt
  let s₀ : Fin m := if ha : a = 1 then ⟨i₁.1, by
      have : i₁.1 ≠ m := fun h ↦ hm ⟨ha, h⟩
      omega⟩
    else ⟨i₁.1 - 1, by
      have ha0 : a = 0 := by fin_cases a <;> simp_all
      have : i₁.1 ≠ 0 := fun h ↦ h0 ⟨ha0, h⟩
      omega⟩
  have hs₀_lt : s₀.1 < m := s₀.isLt
  have hs₀_eq : (a = 1 ∧ i₁.1 = s₀.1) ∨ (a = 0 ∧ i₁.1 = s₀.1 + 1) := by
    by_cases ha : a = 1
    · left; exact ⟨ha, by simp [s₀, ha]⟩
    · right
      have ha0 : a = 0 := by fin_cases a <;> simp_all
      have hi_ne0 : i₁.1 ≠ 0 := fun h ↦ h0 ⟨ha0, h⟩
      refine ⟨ha0, ?_⟩
      dsimp [s₀]
      by_cases h' : a = 1
      · exact absurd h' ha
      · simp [h']; omega
  let r₀ : Fin (m + 2) := ⟨s₀.1 + 1, by omega⟩
  let s₀m : Fin (m + 1) := ⟨s₀.1, by omega⟩
  let s₁m : Fin (m + 1) := ⟨s₀.1 + 1, by omega⟩
  have hsum_eq (g : Matrix (Fin 2) (Fin 2) K) :
      symMatrix (m + 1) g r₀ ⟨j₁.1 + b.1, by omega⟩ =
        symMatrix m g s₀m j₁ * g 1 b + symMatrix m g s₁m j₁ * g 0 b := by
    rw [hmul_eq g r₀]
    have hsplit : (∑ i : Fin (m + 1), ∑ a' : Fin 2,
        if i.1 + a'.1 = r₀.1 then symMatrix m g i j₁ * g a' b else 0) =
      (∑ i : Fin (m + 1), if i.1 + 1 = r₀.1 then symMatrix m g i j₁ * g 1 b else 0) +
      (∑ i : Fin (m + 1), if i.1 + 0 = r₀.1 then symMatrix m g i j₁ * g 0 b else 0) := by
      simp only [Fin.sum_univ_two, Finset.sum_add_distrib]
      rw [add_comm]; rfl
    rw [hsplit]
    have h1 : (∑ i : Fin (m + 1), if i.1 + 1 = r₀.1 then symMatrix m g i j₁ * g 1 b else 0) =
        symMatrix m g s₀m j₁ * g 1 b := by
      rw [Finset.sum_eq_single s₀m (fun i _ hi ↦ by
          split_ifs with h
          · exfalso; exact hi (Fin.ext (by dsimp [s₀m, r₀] at h ⊢; omega))
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [s₀m, r₀]
    have h2 : (∑ i : Fin (m + 1), if i.1 + 0 = r₀.1 then symMatrix m g i j₁ * g 0 b else 0) =
        symMatrix m g s₁m j₁ * g 0 b := by
      rw [Finset.sum_eq_single s₁m (fun i _ hi ↦ by
          split_ifs with h
          · exfalso; exact hi (Fin.ext (by dsimp [s₁m, r₀] at h ⊢; omega))
          · rfl) (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [s₁m, r₀]
    rw [h1, h2]
  let P₀ : MvPolynomial (Fin 2) K := symWronskian (MvPolynomial.monomial (symExp m j₁) 1) (MvPolynomial.X b)
  have hW_coeff (g : Matrix (Fin 2) (Fin 2) K) :
      g.det * (symLinHom g P₀).coeff (symExp (m - 1) ⟨s₀.1, by omega⟩) =
        ((m : K) - s₀.1) * symMatrix m g s₀m j₁ * g 1 b -
          (s₀.1 + 1 : K) * symMatrix m g s₁m j₁ * g 0 b := by
    have hW := symWronskian_symLinHom g (MvPolynomial.monomial (symExp m j₁) (1 : K)) (MvPolynomial.X b)
    have hW' := congrArg (fun p : MvPolynomial (Fin 2) K ↦ p.coeff (symExp (m - 1) ⟨s₀.1, by omega⟩)) hW
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul] at hW'
    rw [← hW']
    set R := symLinHom g (MvPolynomial.monomial (symExp m j₁) (1 : K))
    set L := symLinHom g (MvPolynomial.X b)
    have hL0 : MvPolynomial.pderiv 0 L = MvPolynomial.C (g 0 b) := by
      simp [L, symLinHom]
    have hL1 : MvPolynomial.pderiv 1 L = MvPolynomial.C (g 1 b) := by
      simp [L, symLinHom]
    have hsub (P Q : MvPolynomial (Fin 2) K) (e : Fin 2 →₀ ℕ) : (P - Q).coeff e = P.coeff e - Q.coeff e :=
      eq_sub_of_add_eq (by
        conv_rhs => rw [← sub_add_cancel P Q]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply])
    simp only [symWronskian, hL0, hL1]
    rw [hsub, mul_comm _ (MvPolynomial.C (g 1 b)), mul_comm _ (MvPolynomial.C (g 0 b)),
      MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      symExp_add_single_zero, symExp_add_single_one]
    have hR0 : R.coeff (symExp m s₀m) = symMatrix m g s₀m j₁ := rfl
    have hR1 : R.coeff (symExp m s₁m) = symMatrix m g s₁m j₁ := rfl
    rw [hR0, hR1]
    have he0 : symExp (m - 1) ⟨s₀.1, by omega⟩ 0 = m - 1 - s₀.1 := by simp [symExp]
    have he1 : symExp (m - 1) ⟨s₀.1, by omega⟩ 1 = s₀.1 := by simp [symExp]
    rw [he0, he1]
    have hle : s₀.1 ≤ m - 1 := by omega
    have hcast : ((m - 1 - s₀.1 : ℕ) : K) + 1 = (m : K) - s₀.1 := by
      have h1 : m - 1 - s₀.1 + 1 + s₀.1 = m := by omega
      have h2 : ((m - 1 - s₀.1 + 1 + s₀.1 : ℕ) : K) = (m : K) := by rw [h1]
      push_cast at h2; linear_combination h2
    rw [hcast]; ring
  let colMinus : Fin m := if hb : b = 0 then ⟨j₁.1 - 1, by have := j₁.isLt; omega⟩
    else if hj : j₁.1 = m then ⟨0, by omega⟩ else ⟨j₁.1, by have := j₁.isLt; omega⟩
  let w_minus : K := if b = 0 then -(j₁.1 : K) else (m : K) - j₁.1
  have hP₀_exp (g : Matrix (Fin 2) (Fin 2) K) :
      (symLinHom g P₀).coeff (symExp (m - 1) ⟨s₀.1, by omega⟩) =
        w_minus * symMatrix (m - 1) g ⟨s₀.1, by omega⟩ ⟨colMinus.1, by omega⟩ := by
    fin_cases b
    · have hP : P₀ = MvPolynomial.C (-(j₁.1 : K)) *
          MvPolynomial.monomial (symExp m j₁ - Finsupp.single 1 1) 1 := by
        ext e
        simp only [P₀, symWronskian, symExp, MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial,
          mul_one]
        rw [MvPolynomial.coeff_monomial]
        simp [MvPolynomial.coeff_monomial]
        split_ifs <;> ring
      by_cases hj : j₁.1 = 0
      · rw [hP, hj]; simp [w_minus, hj]
      · have hexp : symExp m j₁ - Finsupp.single 1 1 =
            symExp (m - 1) ⟨colMinus.1, by omega⟩ := by
          ext c; fin_cases c
          · simp [symExp, colMinus]; have := j₁.isLt; omega
          · simp [symExp, colMinus]
        rw [hP, hexp, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul]
        have hw : (-(j₁.1 : K)) = w_minus := by simp [w_minus]
        rw [hw]; rfl
    · have hP : P₀ = MvPolynomial.C ((m - j₁.1 : ℕ) : K) *
          MvPolynomial.monomial (symExp m j₁ - Finsupp.single 0 1) 1 := by
        ext e
        simp only [P₀, symWronskian, symExp, MvPolynomial.pderiv_monomial, MvPolynomial.C_mul_monomial,
          mul_one]
        rw [MvPolynomial.coeff_monomial]
        simp [MvPolynomial.coeff_monomial]
      by_cases hj : j₁.1 = m
      · have h0' : m - j₁.1 = 0 := by omega
        rw [hP, h0']; simp [w_minus, show (m : K) - j₁.1 = 0 by rw [hj]; simp]
      · have hexp : symExp m j₁ - Finsupp.single 0 1 =
            symExp (m - 1) ⟨colMinus.1, by omega⟩ := by
          ext c; fin_cases c
          · simp [symExp, colMinus, hj]; omega
          · simp [symExp, colMinus, hj]
        rw [hP, hexp, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
          MvPolynomial.coeff_C_mul]
        have hcast : ((m - j₁.1 : ℕ) : K) = (m : K) - j₁.1 := by
          have hj_le : j₁.1 ≤ m := by have := j₁.isLt; omega
          have h1 : m - j₁.1 + j₁.1 = m := by omega
          have h2 : ((m - j₁.1 + j₁.1 : ℕ) : K) = (m : K) := by rw [h1]
          push_cast at h2; linear_combination h2
        have hw : ((m - j₁.1 : ℕ) : K) = w_minus := by simp [w_minus, hcast]
        rw [hw]; rfl
  let denom : K := (1 + (m : K))⁻¹
  let w_plus : K := if a = 1 then denom * ((s₀.1 : K) + 1) else denom * ((m : K) - s₀.1)
  let w_wronsk : K := if a = 1 then denom else -denom
  refine ⟨fun r s ↦ if r = r₀ ∧ s = ⟨j₁.1 + b.1, by omega⟩ then w_plus else 0,
    fun r s ↦ if r = s₀ ∧ s = colMinus then w_wronsk * w_minus else 0, fun g ↦ ?_⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hm1 h]
  have hsumP : (∑ r : Fin (m + 2), ∑ s : Fin (m + 2),
      (if r = r₀ ∧ s = ⟨j₁.1 + b.1, by omega⟩ then w_plus else 0) * symMatrix (m + 1) g r s) =
      w_plus * symMatrix (m + 1) g r₀ ⟨j₁.1 + b.1, by omega⟩ := by
    rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single ⟨j₁.1 + b.1, by omega⟩ (fun s _ hs ↦ by simp [hs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  have hsumM : (∑ r : Fin m, ∑ s : Fin m,
      (if r = s₀ ∧ s = colMinus then w_wronsk * w_minus else 0) *
        symMatrix (m - 1) g ⟨r.1, by omega⟩ ⟨s.1, by omega⟩) =
      w_wronsk * (w_minus * symMatrix (m - 1) g ⟨s₀.1, by omega⟩ ⟨colMinus.1, by omega⟩) := by
    rw [Finset.sum_eq_single s₀ (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by simp [hr])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single colMinus (fun s _ hs ↦ by simp [hs])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [mul_assoc]
  rw [hsumP, hsumM, hsum_eq g, mul_left_comm g.det w_wronsk, ← hP₀_exp g, hW_coeff g]
  have hden : (1 + (m : K))⁻¹ * (1 + (m : K)) = 1 :=
    inv_mul_cancel₀ (by rw [add_comm]; exact_mod_cast Nat.succ_ne_zero m)
  rcases hs₀_eq with ⟨rfl, hi_eq⟩ | ⟨rfl, hi_eq⟩
  · have hsym_eq : symMatrix m g i₁ j₁ = symMatrix m g s₀m j₁ :=
      congrArg (fun r ↦ symMatrix m g r j₁) (Fin.ext hi_eq)
    rw [hsym_eq]
    simp only [w_plus, w_wronsk, denom, ↓reduceIte]
    linear_combination -(symMatrix m g s₀m j₁ * g 1 b) * hden
  · have hsym_eq : symMatrix m g i₁ j₁ = symMatrix m g s₁m j₁ :=
      congrArg (fun r ↦ symMatrix m g r j₁) (Fin.ext hi_eq)
    rw [hsym_eq]
    simp only [w_plus, w_wronsk, denom, Fin.reduceEq, ↓reduceIte]
    linear_combination -(symMatrix m g s₁m j₁ * g 0 b) * hden

end SymWronskian
end WeightMatrixHelpers

end Lib.HilbertGalois.QWC
