module

public import Lib.HilbertGalois.Interface.QuaternionDefs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Bombieri–Weyl Transpose Identity and Unitary Scaling on `Sym^n(ℂ²)`

Proves the algebraic transpose identity for `symMatrix n g` and its consequence for matrices `U`
satisfying `Uᴴ * U = r • 1`.
-/

@[expose] public section

noncomputable section

open Complex Matrix
open scoped Matrix

namespace Lib.HilbertGalois.Carayol

private def ι01 : Fin 2 → Fin 4 := ![0, 1]
private def ι23 : Fin 2 → Fin 4 := ![2, 3]

private def symExp4 (n : ℕ) (i j : Fin (n + 1)) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 (n - i.1) + Finsupp.single 1 i.1 +
    Finsupp.single 2 (n - j.1) + Finsupp.single 3 j.1

private lemma symExp_inj' {n : ℕ} {a b : Fin (n + 1)} (h : symExp n a = symExp n b) : a = b :=
  Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)

private lemma mapDomain_ι01_add_ι23_eq_iff {n : ℕ} {d e : Fin 2 →₀ ℕ} {i j : Fin (n + 1)} :
    d.mapDomain ι01 + e.mapDomain ι23 = symExp4 n i j ↔ d = symExp n i ∧ e = symExp n j := by
  have hd : d = Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1) := by ext k; fin_cases k <;> simp
  have he : e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by ext k; fin_cases k <;> simp
  conv_lhs => rw [hd, he]
  simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single, ι01, ι23, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp [symExp, symExp4, add_assoc]⟩
  have hk (k : Fin 4) := congrArg (fun f : Fin 4 →₀ ℕ ↦ f k) h
  have h0 := hk 0; have h1 := hk 1; have h2 := hk 2; have h3 := hk 3
  simp only [symExp4, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Fin.isValue] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  exact ⟨by ext a; fin_cases a <;> simp [symExp, h0, h1], by ext a; fin_cases a <;> simp [symExp, h2, h3]⟩

private lemma coeff_symExp4_rename_mul {R : Type*} [CommRing R] (n : ℕ) (i j : Fin (n + 1))
    (p q : MvPolynomial (Fin 2) R) :
    (MvPolynomial.rename ι01 p * MvPolynomial.rename ι23 q).coeff (symExp4 n i j) =
      p.coeff (symExp n i) * q.coeff (symExp n j) := by
  conv_lhs => rw [MvPolynomial.as_sum p, MvPolynomial.as_sum q, map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm (d e : Fin 2 →₀ ℕ) :
      (MvPolynomial.rename ι01 (MvPolynomial.monomial d (p.coeff d)) *
        MvPolynomial.rename ι23 (MvPolynomial.monomial e (q.coeff e))).coeff (symExp4 n i j) =
        if d = symExp n i ∧ e = symExp n j then p.coeff d * q.coeff e else 0 := by
    rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, MvPolynomial.monomial_mul_monomial,
      MvPolynomial.coeff_monomial, eq_comm]; simp only [mapDomain_ι01_add_ι23_eq_iff]
  simp_rw [hterm]
  rw [Finset.sum_eq_single (symExp n i)
    (fun d _ hd ↦ Finset.sum_eq_zero fun e _ ↦ by simp [hd])
    (fun h ↦ Finset.sum_eq_zero fun e _ ↦ by simp [MvPolynomial.notMem_support_iff.mp h])]
  rw [Finset.sum_eq_single (symExp n j)
    (fun e _ he ↦ by simp [he])
    (fun h ↦ by simp [MvPolynomial.notMem_support_iff.mp h])]
  simp

private lemma monomial_symExp_eq_X_pow {R : Type*} [CommRing R] (n : ℕ) (k : Fin (n + 1)) :
    MvPolynomial.monomial (symExp n k) (1 : R) =
      MvPolynomial.X (0 : Fin 2) ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
  simp [symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]

private lemma symLin_pow_expansion {R : Type*} [CommRing R] (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (f₁ f₂ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 4) R) :
    (f₁ (symLinHom g (MvPolynomial.X 0)) * f₂ (MvPolynomial.X 0) +
     f₁ (symLinHom g (MvPolynomial.X 1)) * f₂ (MvPolynomial.X 1)) ^ n =
      ∑ k : Fin (n + 1), (n.choose k.1 : R) •
        (f₁ (symLinHom g (MvPolynomial.monomial (symExp n k) 1)) *
         f₂ (MvPolynomial.monomial (symExp n k) 1)) := by
  rw [add_pow, ← Fin.sum_univ_eq_sum_range _ (n + 1)]
  conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrev : (Fin.revPerm k).1 = n - k.1 := by simp [Fin.revPerm]
  rw [hrev, Nat.sub_sub_self (by omega : k.1 ≤ n), Nat.choose_symm (by omega : k.1 ≤ n),
    monomial_symExp_eq_X_pow n k, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  simp only [map_mul, map_pow, map_natCast]; ring

/-- **Bombieri–Weyl transpose identity** for `symMatrix`. -/
theorem symMatrix_transpose_binomial {R : Type*} [CommRing R] (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) (i j : Fin (n + 1)) :
    (n.choose j.1 : R) * symMatrix n g i j = (n.choose i.1 : R) * symMatrix n gᵀ j i := by
  have hLR : MvPolynomial.rename ι01 (symLinHom g (MvPolynomial.X 0)) * MvPolynomial.rename ι23 (MvPolynomial.X 0) +
      MvPolynomial.rename ι01 (symLinHom g (MvPolynomial.X 1)) * MvPolynomial.rename ι23 (MvPolynomial.X 1) =
      MvPolynomial.rename ι23 (symLinHom gᵀ (MvPolynomial.X 0)) * MvPolynomial.rename ι01 (MvPolynomial.X 0) +
      MvPolynomial.rename ι23 (symLinHom gᵀ (MvPolynomial.X 1)) * MvPolynomial.rename ι01 (MvPolynomial.X 1) := by
    simp only [symLinHom, MvPolynomial.aeval_X, map_add, map_mul, MvPolynomial.rename_C,
      MvPolynomial.rename_X, Matrix.transpose_apply, ι01, ι23, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hcoeff := congrArg (fun p : MvPolynomial (Fin 4) R ↦ p.coeff (symExp4 n i j))
    ((symLin_pow_expansion n g (MvPolynomial.rename ι01) (MvPolynomial.rename ι23)).symm.trans
      (congrArg (· ^ n) hLR) |>.trans (symLin_pow_expansion n gᵀ (MvPolynomial.rename ι23) (MvPolynomial.rename ι01)))
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
  have htermL (k : Fin (n + 1)) : ((n.choose k.1 : R) •
      (MvPolynomial.rename ι01 (symLinHom g (MvPolynomial.monomial (symExp n k) 1)) *
       MvPolynomial.rename ι23 (MvPolynomial.monomial (symExp n k) 1))).coeff (symExp4 n i j) =
      if k = j then (n.choose j.1 : R) * symMatrix n g i j else 0 := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_symExp4_rename_mul,
      MvPolynomial.coeff_monomial]
    by_cases hkj : k = j
    · subst hkj; simp [symMatrix, mul_comm]
    · by_cases heq : symExp n k = symExp n j
      · exact absurd (symExp_inj' heq) hkj
      · simp [hkj, heq]
  have htermR (k : Fin (n + 1)) : ((n.choose k.1 : R) •
      (MvPolynomial.rename ι23 (symLinHom gᵀ (MvPolynomial.monomial (symExp n k) 1)) *
       MvPolynomial.rename ι01 (MvPolynomial.monomial (symExp n k) 1))).coeff (symExp4 n i j) =
      if k = i then (n.choose i.1 : R) * symMatrix n gᵀ j i else 0 := by
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      mul_comm (MvPolynomial.rename ι23 _), coeff_symExp4_rename_mul, MvPolynomial.coeff_monomial]
    by_cases hki : k = i
    · subst hki; simp [symMatrix]
    · by_cases heq : symExp n k = symExp n i
      · exact absurd (symExp_inj' heq) hki
      · simp [hki, heq]
  simp_rw [htermL, htermR] at hcoeff
  simpa using hcoeff

theorem symMatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : ℕ)
    (g : Matrix (Fin 2) (Fin 2) R) : symMatrix n (g.map φ) = (symMatrix n g).map φ := by
  have hlin (p : MvPolynomial (Fin 2) R) :
      MvPolynomial.map φ (symLinHom g p) = symLinHom (g.map φ) (MvPolynomial.map φ p) := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [symLinHom]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, MvPolynomial.map_X, hp]; congr 1; fin_cases j <;> simp [symLinHom]
  ext i j
  have h := congrArg (fun q : MvPolynomial (Fin 2) S ↦ q.coeff (symExp n i))
    (hlin (MvPolynomial.monomial (symExp n j) (1 : R)))
  simpa [symMatrix, MvPolynomial.coeff_map, MvPolynomial.map_monomial] using h.symm

theorem symMatrix_scalar {R : Type*} [CommRing R] (n : ℕ) (r : R) :
    symMatrix n (r • (1 : Matrix (Fin 2) (Fin 2) R)) = r ^ n • 1 := by
  have hlin (j : Fin (n + 1)) :
      symLinHom (r • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.monomial (symExp n j) 1) =
        MvPolynomial.C (r ^ n) * MvPolynomial.monomial (symExp n j) 1 := by
    rw [monomial_symExp_eq_X_pow n j, map_mul, map_pow, map_pow,
      show symLinHom (r • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X 0) = MvPolynomial.C r * MvPolynomial.X 0 by simp [symLinHom],
      show symLinHom (r • (1 : Matrix (Fin 2) (Fin 2) R)) (MvPolynomial.X 1) = MvPolynomial.C r * MvPolynomial.X 1 by simp [symLinHom],
      mul_pow, mul_pow, ← map_pow, ← map_pow,
      show (MvPolynomial.C (r ^ (n - j.1)) * MvPolynomial.X (0 : Fin 2) ^ (n - j.1)) *
        (MvPolynomial.C (r ^ j.1) * MvPolynomial.X 1 ^ j.1) =
        (MvPolynomial.C (r ^ (n - j.1)) * MvPolynomial.C (r ^ j.1)) *
          (MvPolynomial.X 0 ^ (n - j.1) * MvPolynomial.X 1 ^ j.1) by ring,
      ← map_mul, ← pow_add, show n - j.1 + j.1 = n by omega]
  ext i j; simp only [symMatrix, hlin, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst h; simp
  · by_cases heq : symExp n j = symExp n i
    · exact absurd (symExp_inj' heq).symm h
    · simp [h, heq]

/-- Unitary-similitude orthogonality for `symMatrix n U` when `Uᴴ * U = r • 1`. -/
lemma symUnitary_col_sum {n : ℕ} {U : Matrix (Fin 2) (Fin 2) ℂ} {r : ℂ}
    (hU : Uᴴ * U = r • 1) (j k : Fin (n + 1)) :
    ∑ i : Fin (n + 1), ((n.choose i.1 : ℂ)⁻¹) * starRingEnd ℂ (symMatrix n U i j) * symMatrix n U i k =
      ((n.choose j.1 : ℂ)⁻¹) * r ^ n * (if j = k then 1 else 0) := by
  have hterm (i : Fin (n + 1)) :
      ((n.choose i.1 : ℂ)⁻¹) * starRingEnd ℂ (symMatrix n U i j) =
        ((n.choose j.1 : ℂ)⁻¹) * symMatrix n Uᴴ j i := by
    have hci : (n.choose i.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcj : (n.choose j.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hconj : starRingEnd ℂ (symMatrix n U i j) = symMatrix n (U.map (starRingEnd ℂ)) i j := by
      rw [symMatrix_map]; rfl
    have htb := symMatrix_transpose_binomial n (U.map (starRingEnd ℂ)) i j
    rw [show (U.map (starRingEnd ℂ))ᵀ = Uᴴ from rfl] at htb
    rw [hconj, inv_mul_eq_iff_eq_mul₀ hci, mul_left_comm, ← htb, ← mul_assoc, inv_mul_cancel₀ hcj, one_mul]
  calc ∑ i, ((n.choose i.1 : ℂ)⁻¹) * starRingEnd ℂ (symMatrix n U i j) * symMatrix n U i k
      = ((n.choose j.1 : ℂ)⁻¹) * ∑ i, symMatrix n Uᴴ j i * symMatrix n U i k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hterm i]; ring
    _ = ((n.choose j.1 : ℂ)⁻¹) * symMatrix n (Uᴴ * U) j k := by rw [symMatrix_mul]; rfl
    _ = ((n.choose j.1 : ℂ)⁻¹) * r ^ n * (if j = k then 1 else 0) := by
          rw [hU, symMatrix_scalar]; simp [Matrix.one_apply]

end Lib.HilbertGalois.Carayol
