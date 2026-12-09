module

public import Lib.HilbertGalois.Quaternion.DefiniteHecke
import Lib.Speed
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Hermitian invariance of the definite quaternion weight representation

Round-3 skeleton split from `DefiniteWeightInner.lean`:
* `symMatrix_hermitian_unitary`: 1-place Hermitian matrix identity for `Sym^n` of definite
  quaternion matrices `!![α, b * β; conj β, conj α]` (`b < 0`).
* `quatWeightInner_weightRep`: exact scaling of `quatWeightInner` under `D.weightRep w γ` for
  definite `D` (`2 ≤ w.k τ`).
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField ComplexConjugate

namespace Lib.HilbertGalois

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- 1-place Hermitian unitarity identity for `symMatrix n` on definite quaternion matrices
`g = !![α, b * β; conj β, conj α]` with `b < 0` in the diagonal metric `(n choose i)⁻¹ |b|^i`. -/
theorem symMatrix_hermitian_unitary (n : ℕ) {b : ℝ} (hb : b < 0) (α β : ℂ)
    (j₁ j₂ : Fin (n + 1)) :
    let g : Matrix (Fin 2) (Fin 2) ℂ := !![α, (b : ℂ) * β; conj β, conj α]
    ∑ i : Fin (n + 1),
      (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
        conj (symMatrix n g i j₁) * symMatrix n g i j₂ =
      ((Complex.normSq α - b * Complex.normSq β : ℝ) : ℂ) ^ n *
        if j₁ = j₂ then (((Nat.choose n j₁.1 : ℝ)⁻¹ * |b| ^ j₁.1 : ℝ) : ℂ) else 0 := by
  intro g
  let P2 := MvPolynomial (Fin 2) ℂ
  let T₁ : P2 := MvPolynomial.X 0
  let T₂ : P2 := MvPolynomial.X 1
  have hadd_pow {R : Type} [CommRing R] (x y : R) :
      (x + y) ^ n = ∑ j : Fin (n + 1), (Nat.choose n j.1 : R) * x ^ (n - j.1) * y ^ j.1 := by
    rw [add_comm, add_pow,
      Fin.sum_univ_eq_sum_range (fun j ↦ (Nat.choose n j : R) * x ^ (n - j) * y ^ j) (n + 1)]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcm {R : Type} [CommRing R] (c : R) (s e : Fin 2 →₀ ℕ) :
      (MvPolynomial.C c * MvPolynomial.monomial s (1 : R)).coeff e = if s = e then c else 0 := by
    rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  have hsymExp_inj : Function.Injective (symExp n) := fun _ _ h ↦
    Fin.ext (by simpa [symExp] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
  have hrow (i : Fin (n + 1)) (T : P2) :
      ∑ j : Fin (n + 1), MvPolynomial.C ((Nat.choose n j.1 : ℂ) * symMatrix n g i j) * T ^ j.1 =
        (Nat.choose n i.1 : P2) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T) ^ (n - i.1) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T) ^ i.1 := by
    let X₀ : MvPolynomial (Fin 2) P2 := MvPolynomial.X 0
    let X₁ : MvPolynomial (Fin 2) P2 := MvPolynomial.X 1
    let gP : Matrix (Fin 2) (Fin 2) P2 := g.map MvPolynomial.C
    have hmap_hom (Q : MvPolynomial (Fin 2) ℂ) :
        MvPolynomial.map MvPolynomial.C (symLinHom g Q) =
          symLinHom gP (MvPolynomial.map MvPolynomial.C Q) := by
      have hcomp : (MvPolynomial.map (MvPolynomial.C : ℂ →+* P2)).comp (symLinHom g).toRingHom =
          (symLinHom gP).toRingHom.comp (MvPolynomial.map (MvPolynomial.C : ℂ →+* P2)) := by
        refine MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun j ↦ ?_)
        fin_cases j <;> simp [symLinHom, gP]
      exact DFunLike.congr_fun hcomp Q
    have hsym_map (a b' : Fin (n + 1)) :
        symMatrix n gP a b' = MvPolynomial.C (symMatrix n g a b') := by
      simp only [symMatrix]
      have hmon : MvPolynomial.monomial (symExp n b') (1 : P2) =
          MvPolynomial.map MvPolynomial.C (MvPolynomial.monomial (symExp n b') (1 : ℂ)) := by
        simp [MvPolynomial.map_monomial]
      rw [hmon, ← hmap_hom, MvPolynomial.coeff_map]
    have hmon_eq (k : Fin (n + 1)) :
        X₀ ^ (n - k.1) * X₁ ^ k.1 = MvPolynomial.monomial (symExp n k) (1 : P2) := by
      simp [X₀, X₁, symExp, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
    have hpow1 : (X₀ + MvPolynomial.C T * X₁) ^ n =
        ∑ j : Fin (n + 1), MvPolynomial.C ((Nat.choose n j.1 : P2) * T ^ j.1) *
          MvPolynomial.monomial (symExp n j) (1 : P2) := by
      rw [hadd_pow X₀ (MvPolynomial.C T * X₁)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow, ← MvPolynomial.C_pow, ← hmon_eq j]
      simp only [map_natCast, map_mul]; ring
    have hpow2 : symLinHom gP ((X₀ + MvPolynomial.C T * X₁) ^ n) =
        ∑ i' : Fin (n + 1), MvPolynomial.C ((Nat.choose n i'.1 : P2) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T) ^ (n - i'.1) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T) ^ i'.1) *
          MvPolynomial.monomial (symExp n i') (1 : P2) := by
      have hC : symLinHom gP (MvPolynomial.C T) = MvPolynomial.C T := MvPolynomial.aeval_C _ T
      have hx0 : symLinHom gP X₀ = MvPolynomial.C (MvPolynomial.C α) * X₀ +
          MvPolynomial.C (MvPolynomial.C (conj β)) * X₁ := by simp [symLinHom, X₀, X₁, gP, g]
      have hx1 : symLinHom gP X₁ = MvPolynomial.C (MvPolynomial.C ((b : ℂ) * β)) * X₀ +
          MvPolynomial.C (MvPolynomial.C (conj α)) * X₁ := by simp [symLinHom, X₀, X₁, gP, g]
      rw [map_pow, map_add, map_mul, hC]
      have hlin : symLinHom gP X₀ + MvPolynomial.C T * symLinHom gP X₁ =
          MvPolynomial.C (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T) * X₀ +
          MvPolynomial.C (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T) * X₁ := by
        rw [hx0, hx1]; simp only [map_add, map_mul]; ring
      rw [hlin, hadd_pow (MvPolynomial.C _ * X₀) (MvPolynomial.C _ * X₁)]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow, ← hmon_eq i']
      simp only [map_natCast, map_mul]; ring
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) P2 ↦ p.coeff (symExp n i))
      (congrArg (symLinHom gP) hpow1)
    rw [hpow2, map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff
    symm
    refine (Eq.trans ?_ hcoeff).trans ?_
    · simp_rw [hcm, hsymExp_inj.eq_iff]
      rw [Finset.sum_eq_single i (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)
        (fun hi ↦ absurd (Finset.mem_univ i) hi), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hCj : symLinHom gP (MvPolynomial.C ((Nat.choose n j.1 : P2) * T ^ j.1)) =
          MvPolynomial.C ((Nat.choose n j.1 : P2) * T ^ j.1) := MvPolynomial.aeval_C _ _
      rw [map_mul, hCj, MvPolynomial.coeff_C_mul]
      change ((Nat.choose n j.1 : P2) * T ^ j.1) * symMatrix n gP i j = _
      rw [hsym_map i j]; simp only [map_natCast, map_mul]; ring
  let conjPoly : P2 →+* P2 := MvPolynomial.map (starRingEnd ℂ)
  have hconjC (z : ℂ) : conjPoly (MvPolynomial.C z) = MvPolynomial.C (conj z) := MvPolynomial.map_C _ _
  have hconjX (k : Fin 2) : conjPoly (MvPolynomial.X k) = MvPolynomial.X k := MvPolynomial.map_X _ _
  have hL :
      ∑ j₁ : Fin (n + 1), ∑ j₂ : Fin (n + 1),
        MvPolynomial.C ((Nat.choose n j₁.1 : ℂ) * (Nat.choose n j₂.1 : ℂ) *
          ∑ i : Fin (n + 1), (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
            conj (symMatrix n g i j₁) * symMatrix n g i j₂) * T₁ ^ j₁.1 * T₂ ^ j₂.1 =
      ∑ i : Fin (n + 1),
        MvPolynomial.C (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
          conjPoly (∑ j₁ : Fin (n + 1), MvPolynomial.C ((Nat.choose n j₁.1 : ℂ) * symMatrix n g i j₁) * T₁ ^ j₁.1) *
          (∑ j₂ : Fin (n + 1), MvPolynomial.C ((Nat.choose n j₂.1 : ℂ) * symMatrix n g i j₂) * T₂ ^ j₂.1) := by
    simp only [T₁, T₂, map_sum, map_mul, map_pow, hconjC, hconjX, map_natCast,
      Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, j₁]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
  have hR_term (i : Fin (n + 1)) :
      MvPolynomial.C (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
        conjPoly ((Nat.choose n i.1 : P2) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T₁) ^ (n - i.1) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T₁) ^ i.1) *
        ((Nat.choose n i.1 : P2) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T₂) ^ (n - i.1) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T₂) ^ i.1) =
      (Nat.choose n i.1 : P2) *
        ((MvPolynomial.C (conj α) + MvPolynomial.C ((b : ℂ) * conj β) * T₁) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T₂)) ^ (n - i.1) *
        (MvPolynomial.C ((|b| : ℝ) : ℂ) *
          ((MvPolynomial.C β + MvPolynomial.C α * T₁) *
            (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T₂))) ^ i.1 := by
    have hch : (Nat.choose n i.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp i.2)).ne'
    have hinv : (MvPolynomial.C (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
        MvPolynomial.C (Nat.choose n i.1 : ℂ) * MvPolynomial.C (Nat.choose n i.1 : ℂ) : P2) =
        MvPolynomial.C (Nat.choose n i.1 : ℂ) * MvPolynomial.C (((|b| : ℝ) : ℂ) ^ i.1) := by
      simp only [← map_mul]; congr 1; push_cast; field_simp [hch]
    simp only [T₁, T₂, map_mul, map_add, map_pow, hconjC, hconjX, map_natCast,
      Complex.conj_ofReal, starRingEnd_self_apply]
    rw [mul_pow, mul_pow, mul_pow, ← MvPolynomial.C_pow]
    have hreorder :
        MvPolynomial.C (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
          ((Nat.choose n i.1 : P2) * (MvPolynomial.C (conj α) + MvPolynomial.C (b : ℂ) * MvPolynomial.C (conj β) * MvPolynomial.X 0) ^ (n - i.1) *
            (MvPolynomial.C β + MvPolynomial.C α * MvPolynomial.X 0) ^ i.1) *
          ((Nat.choose n i.1 : P2) * (MvPolynomial.C α + MvPolynomial.C (b : ℂ) * MvPolynomial.C β * MvPolynomial.X 1) ^ (n - i.1) *
            (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * MvPolynomial.X 1) ^ i.1) =
        (MvPolynomial.C (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
            MvPolynomial.C (Nat.choose n i.1 : ℂ) * MvPolynomial.C (Nat.choose n i.1 : ℂ)) *
          (MvPolynomial.C (conj α) + MvPolynomial.C ((b : ℂ) * conj β) * MvPolynomial.X 0) ^ (n - i.1) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * MvPolynomial.X 1) ^ (n - i.1) *
          (MvPolynomial.C β + MvPolynomial.C α * MvPolynomial.X 0) ^ i.1 *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * MvPolynomial.X 1) ^ i.1 := by
      simp only [map_natCast, map_mul]; ring
    rw [hreorder, hinv]; simp only [map_natCast, map_mul]; ring
  have hquad :
      (MvPolynomial.C (conj α) + MvPolynomial.C ((b : ℂ) * conj β) * T₁) *
        (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T₂) +
      MvPolynomial.C ((|b| : ℝ) : ℂ) *
        ((MvPolynomial.C β + MvPolynomial.C α * T₁) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T₂)) =
      MvPolynomial.C ((Complex.normSq α - b * Complex.normSq β : ℝ) : ℂ) *
        (1 + MvPolynomial.C ((|b| : ℝ) : ℂ) * T₁ * T₂) := by
    have habs : ((|b| : ℝ) : ℂ) = -(b : ℂ) := by rw [abs_of_neg hb, Complex.ofReal_neg]
    have hna : conj α * α = (Complex.normSq α : ℂ) := by rw [mul_comm, Complex.mul_conj]
    have hnb : β * conj β = (Complex.normSq β : ℂ) := Complex.mul_conj β
    rw [habs]; simp only [Complex.ofReal_sub, Complex.ofReal_mul, ← hna, ← hnb, map_sub, map_mul, map_neg]; ring
  have hsum_eq :
      ∑ j₁ : Fin (n + 1), ∑ j₂ : Fin (n + 1),
        MvPolynomial.C ((Nat.choose n j₁.1 : ℂ) * (Nat.choose n j₂.1 : ℂ) *
          ∑ i : Fin (n + 1), (((Nat.choose n i.1 : ℝ)⁻¹ * |b| ^ i.1 : ℝ) : ℂ) *
            conj (symMatrix n g i j₁) * symMatrix n g i j₂) * (T₁ ^ j₁.1 * T₂ ^ j₂.1) =
      ∑ j : Fin (n + 1),
        MvPolynomial.C (((Complex.normSq α - b * Complex.normSq β : ℝ) : ℂ) ^ n *
          (Nat.choose n j.1 : ℂ) * ((|b| : ℝ) : ℂ) ^ j.1) * (T₁ ^ j.1 * T₂ ^ j.1) := by
    simp_rw [← mul_assoc]; rw [hL]; simp_rw [hrow _ T₁, hrow _ T₂, hR_term]
    rw [← hadd_pow ((MvPolynomial.C (conj α) + MvPolynomial.C ((b : ℂ) * conj β) * T₁) *
          (MvPolynomial.C α + MvPolynomial.C ((b : ℂ) * β) * T₂))
        (MvPolynomial.C ((|b| : ℝ) : ℂ) * ((MvPolynomial.C β + MvPolynomial.C α * T₁) *
          (MvPolynomial.C (conj β) + MvPolynomial.C (conj α) * T₂))),
      hquad, mul_pow, hadd_pow 1 (MvPolynomial.C ((|b| : ℝ) : ℂ) * T₁ * T₂), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, mul_pow, ← MvPolynomial.C_pow, ← MvPolynomial.C_pow]
    simp only [map_natCast, map_mul, map_pow]; ring
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 j₁.1 + Finsupp.single 1 j₂.1
  have hmono (a b' : ℕ) :
      (T₁ ^ a * T₂ ^ b' : P2) = MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b') 1 := by
    rw [show T₁ = MvPolynomial.X 0 from rfl, show T₂ = MvPolynomial.X 1 from rfl,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  have hd_iff (a b' : ℕ) :
      Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b' = d ↔ a = j₁.1 ∧ b' = j₂.1 :=
    ⟨fun h ↦ ⟨by simpa [d] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h,
              by simpa [d] using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h⟩,
     by rintro ⟨rfl, rfl⟩; rfl⟩
  have hcoeff_eq := congrArg (fun p : P2 ↦ p.coeff d) hsum_eq
  rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_sum] at hcoeff_eq
  simp only [MvPolynomial.coeff_sum, hmono, hcm] at hcoeff_eq
  rw [Finset.sum_eq_single j₁ (fun a _ ha ↦ Finset.sum_eq_zero fun b' _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ((hd_iff a.1 b'.1).mp h).1) ha)
      (fun h ↦ absurd (Finset.mem_univ j₁) h),
    Finset.sum_eq_single j₂ (fun b' _ hb' ↦
        ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ((hd_iff j₁.1 b'.1).mp h).2) hb')
      (fun h ↦ absurd (Finset.mem_univ j₂) h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoeff_eq
  have hR_coeff :
      (∑ j : Fin (n + 1), if Finsupp.single (0 : Fin 2) j.1 + Finsupp.single 1 j.1 = d then
        ((Complex.normSq α - b * Complex.normSq β : ℝ) : ℂ) ^ n *
          (Nat.choose n j.1 : ℂ) * ((|b| : ℝ) : ℂ) ^ j.1 else 0) =
      ((Complex.normSq α - b * Complex.normSq β : ℝ) : ℂ) ^ n *
        (if j₁ = j₂ then (Nat.choose n j₁.1 : ℂ) * ((|b| : ℝ) : ℂ) ^ j₁.1 else 0) := by
    by_cases hij : j₁ = j₂
    · subst hij
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        Finset.sum_eq_single j₁ (fun j _ hj ↦
          ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext ((hd_iff j.1 j.1).mp h).1) hj)
        (fun h ↦ absurd (Finset.mem_univ j₁) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, mul_zero]
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦
        absurd (Fin.ext (((hd_iff j.1 j.1).mp h).1.symm.trans ((hd_iff j.1 j.1).mp h).2)) hij
  rw [hR_coeff] at hcoeff_eq
  have hch1 : (Nat.choose n j₁.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j₁.2)).ne'
  have hch2 : (Nat.choose n j₂.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.lt_succ_iff.mp j₂.2)).ne'
  apply mul_left_cancel₀ (mul_ne_zero hch1 hch2)
  rw [hcoeff_eq]
  split_ifs with hij
  · subst hij; push_cast; field_simp [hch1]
  · simp

/-- Exact scaling of `quatWeightInner` under `D.weightRep w γ` for definite `D` (`2 ≤ w.k τ`). -/
theorem quatWeightInner_weightRep (D : QuatAlg F) (hdef : D.IsDefiniteQuat) (w : QuatWeight F)
    (hk : ∀ τ : InfinitePlace F, 2 ≤ w.k τ) (γ : D.Carrierˣ) (u v : QuatWeightSpace F w) :
    quatWeightInner D w (D.weightRep w γ u) (D.weightRep w γ v) =
      (∏ τ : InfinitePlace F,
        (realEmb τ (D.nrd γ.val) : ℂ) ^ ((w.k τ : ℤ) - 2 + 2 * w.detPow τ)) *
        quatWeightInner D w u v := by
  have hb_neg (τ : InfinitePlace F) : realEmb τ D.b < 0 := by
    have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
    exact lt_of_le_of_ne hle.2 ((map_ne_zero _).mpr D.hb)
  have ha_neg (τ : InfinitePlace F) : realEmb τ D.a < 0 := by
    have hle : realEmb τ D.a ≤ 0 ∧ realEmb τ D.b ≤ 0 := by simpa [D.isSplitAtInfPlace_iff τ] using hdef τ
    exact lt_of_le_of_ne hle.1 ((map_ne_zero _).mpr D.ha)
  have hEmb (τ : InfinitePlace F) (y : F) : τ.embedding y = (realEmb τ y : ℂ) :=
    (InfinitePlace.embedding_of_isReal_apply (IsTotallyReal.isReal τ) y).symm
  have hmat (τ : InfinitePlace F) :
      ∃ α β : ℂ,
        (D.toGL2Complex τ γ).val = !![α, (realEmb τ D.b : ℂ) * β; conj β, conj α] ∧
        Complex.normSq α - realEmb τ D.b * Complex.normSq β = realEmb τ (D.nrd γ.val) ∧
        (D.toGL2Complex τ γ).det.val = (realEmb τ (D.nrd γ.val) : ℂ) := by
    let s : ℂ := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose
    have hs2 : s ^ 2 = τ.embedding D.a := (IsAlgClosed.exists_pow_nat_eq (τ.embedding D.a) two_pos).choose_spec
    have hs_conj : conj s = -s := by
      have hsq : (conj s) ^ 2 = s ^ 2 := by rw [← map_pow, hs2, hEmb τ D.a, Complex.conj_ofReal]
      rcases mul_eq_zero.mp (show (conj s - s) * (conj s + s) = 0 by linear_combination hsq) with h | h
      · exfalso
        have hsreal : s = (s.re : ℂ) := Complex.ext rfl (Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h))
        have hre2 : s.re ^ 2 = realEmb τ D.a := Complex.ofReal_injective (by
          rw [Complex.ofReal_pow, ← hsreal, hs2, hEmb])
        linarith [sq_nonneg s.re, ha_neg τ]
      · exact eq_neg_of_add_eq_zero_left h
    let α : ℂ := (realEmb τ γ.val.re : ℂ) + s * (realEmb τ γ.val.imI : ℂ)
    let β : ℂ := (realEmb τ γ.val.imJ : ℂ) + s * (realEmb τ γ.val.imK : ℂ)
    have hα : conj α = (realEmb τ γ.val.re : ℂ) - s * (realEmb τ γ.val.imI : ℂ) := by simp [α, hs_conj]; ring
    have hβ : conj β = (realEmb τ γ.val.imJ : ℂ) - s * (realEmb τ γ.val.imK : ℂ) := by simp [β, hs_conj]; ring
    have hM : (D.toGL2Complex τ γ).val = !![α, (realEmb τ D.b : ℂ) * β; conj β, conj α] := by
      ext i j; fin_cases i <;> fin_cases j
      · change τ.embedding γ.val.re + s * τ.embedding γ.val.imI = α; simp [hEmb, α]
      · change τ.embedding D.b * (τ.embedding γ.val.imJ + s * τ.embedding γ.val.imK) =
          (realEmb τ D.b : ℂ) * β; simp [hEmb, β]
      · change τ.embedding γ.val.imJ - s * τ.embedding γ.val.imK = conj β; simp [hEmb, hβ]
      · change τ.embedding γ.val.re - s * τ.embedding γ.val.imI = conj α; simp [hEmb, hα]
    have hnrd_C : ((Complex.normSq α - realEmb τ D.b * Complex.normSq β : ℝ) : ℂ) =
        (realEmb τ (D.nrd γ.val) : ℂ) := by
      have hna : α * conj α = (Complex.normSq α : ℂ) := Complex.mul_conj α
      have hnb : β * conj β = (Complex.normSq β : ℂ) := Complex.mul_conj β
      have hs2' : s ^ 2 = (realEmb τ D.a : ℂ) := hs2.trans (hEmb τ D.a)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, ← hna, ← hnb]
      rw [hα, hβ]
      simp only [α, β, QuatAlg.nrd, quatNrd, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
        QuaternionAlgebra.re_mul, QuaternionAlgebra.re_star, QuaternionAlgebra.imI_star,
        QuaternionAlgebra.imJ_star, QuaternionAlgebra.imK_star, map_add, map_sub, map_mul, map_neg,
        zero_mul, add_zero]
      push_cast
      linear_combination (-(realEmb τ γ.val.imI : ℂ) ^ 2 +
        (realEmb τ D.b : ℂ) * (realEmb τ γ.val.imK : ℂ) ^ 2) * hs2'
    refine ⟨α, β, hM, Complex.ofReal_injective hnrd_C, ?_⟩
    change Matrix.det (D.toGL2Complex τ γ).val = (realEmb τ (D.nrd γ.val) : ℂ)
    rw [hM, Matrix.det_fin_two]
    calc α * conj α - (realEmb τ D.b : ℂ) * β * conj β
        = ((Complex.normSq α : ℂ) - (realEmb τ D.b : ℂ) * (Complex.normSq β : ℂ)) := by
          rw [← Complex.mul_conj α, ← Complex.mul_conj β]; ring
      _ = (realEmb τ (D.nrd γ.val) : ℂ) := by push_cast at hnrd_C; exact hnrd_C
  choose α β hM hnrd hdet using hmat
  have hnrd_ne (τ : InfinitePlace F) : (realEmb τ (D.nrd γ.val) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr (left_ne_zero_of_mul_eq_one (by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one])))
  let D_det : ℂ := ∏ τ : InfinitePlace F, (D.toGL2Complex τ γ).det.val ^ w.detPow τ
  have hD_det : conj D_det * D_det = ∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (2 * w.detPow τ) := by
    simp only [D_det, hdet, map_prod, map_zpow₀, Complex.conj_ofReal, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun τ _ ↦ by rw [← zpow_add₀ (hnrd_ne τ), two_mul]
  have hrep (x : QuatWeightSpace F w) (idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) :
      D.weightRep w γ x idx =
        D_det * ∑ idx' : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
          (∏ τ : InfinitePlace F, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx' τ)) * x idx' := by
    change (∑ idx', D_det *
      (∏ τ, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx' τ)) * x idx') = _
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun idx' _ ↦ by ring
  simp only [quatWeightInner, hrep]
  have hexp :
      (∑ idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
        (quatWeightDiag D w idx : ℂ) *
          conj (D_det * ∑ idx₁ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
            (∏ τ, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₁ τ)) * u idx₁) *
          (D_det * ∑ idx₂ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
            (∏ τ, symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₂ τ)) * v idx₂)) =
      (conj D_det * D_det) *
        ∑ idx₁ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1),
        ∑ idx₂ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1), conj (u idx₁) * v idx₂ *
        ∑ idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1), ∏ τ : InfinitePlace F,
          (((Nat.choose (w.k τ - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ D.b| ^ (idx τ).1 : ℝ) : ℂ) *
            conj (symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₁ τ)) *
            symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₂ τ) := by
    simp only [map_mul, map_sum, map_prod, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]; enter [2, idx₁]; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun idx₁ _ ↦
      Finset.sum_congr rfl fun idx₂ _ ↦ ?_
    simp only [quatWeightDiag, Complex.ofReal_prod]
    conv_rhs => rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  rw [hexp, hD_det]
  have hinner (idx₁ idx₂ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1)) :
      (∑ idx : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1), ∏ τ : InfinitePlace F,
        (((Nat.choose (w.k τ - 2) (idx τ).1 : ℝ)⁻¹ * |realEmb τ D.b| ^ (idx τ).1 : ℝ) : ℂ) *
          conj (symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₁ τ)) *
          symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val (idx τ) (idx₂ τ)) =
      (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (w.k τ - 2)) *
        (if idx₁ = idx₂ then (quatWeightDiag D w idx₁ : ℂ) else 0) := by
    rw [← Fintype.prod_sum (f := fun τ (i : Fin (w.k τ - 2 + 1)) ↦
      (((Nat.choose (w.k τ - 2) i.1 : ℝ)⁻¹ * |realEmb τ D.b| ^ i.1 : ℝ) : ℂ) *
        conj (symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val i (idx₁ τ)) *
        symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val i (idx₂ τ))]
    have hτ (τ : InfinitePlace F) :
        (∑ i : Fin (w.k τ - 2 + 1),
          (((Nat.choose (w.k τ - 2) i.1 : ℝ)⁻¹ * |realEmb τ D.b| ^ i.1 : ℝ) : ℂ) *
            conj (symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val i (idx₁ τ)) *
            symMatrix (w.k τ - 2) (D.toGL2Complex τ γ).val i (idx₂ τ)) =
        (realEmb τ (D.nrd γ.val) : ℂ) ^ (w.k τ - 2) *
          (if idx₁ τ = idx₂ τ then
            (((Nat.choose (w.k τ - 2) (idx₁ τ).1 : ℝ)⁻¹ * |realEmb τ D.b| ^ (idx₁ τ).1 : ℝ) : ℂ) else 0) := by
      rw [hM τ]; simpa [hnrd τ] using symMatrix_hermitian_unitary (w.k τ - 2) (hb_neg τ) (α τ) (β τ) (idx₁ τ) (idx₂ τ)
    simp_rw [hτ, Finset.prod_mul_distrib]; congr 1
    by_cases hij : idx₁ = idx₂
    · subst hij; simp [quatWeightDiag, Complex.ofReal_prod]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij]
      obtain ⟨τ₀, hτ₀⟩ := Function.ne_iff.mp hij
      exact Finset.prod_eq_zero (Finset.mem_univ τ₀) (ite_eq_right_iff.mpr fun h ↦ absurd h hτ₀)
  simp_rw [hinner]
  have hcollapse :
      (∑ idx₁ : ∀ τ : InfinitePlace F, Fin (w.k τ - 2 + 1), ∑ idx₂,
        conj (u idx₁) * v idx₂ *
          ((∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (w.k τ - 2)) *
            if idx₁ = idx₂ then (quatWeightDiag D w idx₁ : ℂ) else 0)) =
      (∏ τ : InfinitePlace F, (realEmb τ (D.nrd γ.val) : ℂ) ^ (w.k τ - 2)) *
        ∑ idx₁, (quatWeightDiag D w idx₁ : ℂ) * conj (u idx₁) * v idx₁ := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun idx₁ _ ↦ ?_
    rw [Finset.sum_eq_single idx₁ (fun idx₂ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_univ idx₁) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; ring
  rw [hcollapse, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun τ _ ↦ ?_
  rw [← zpow_natCast ((realEmb τ (D.nrd γ.val) : ℂ)) (w.k τ - 2), ← zpow_add₀ (hnrd_ne τ),
    Int.ofNat_sub (hk τ), Nat.cast_ofNat, add_comm]

end Lib.HilbertGalois
