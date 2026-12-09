module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Newton–Vandermonde Discriminant Polynomial for Monic Separable Polynomials

Constructs the exact polynomial discriminant `monicDiscriminant R e ∈ A` for any monic polynomial
`R : A[X]` of degree `e` via Newton's identities and the Vandermonde–Gram matrix
`(Vᵀ V)_{r, s} = ∑_i α_i^{r + s}`, and proves:
1. `map_monicDiscriminant`: base-change naturality under any ring hom `φ : A →+* B`.
2. `monicDiscriminant_eq_vandermonde_sq`: over any field where `R = ∏ j : Fin e, (X - C (α j))`,
   `monicDiscriminant R e = (Matrix.det (Matrix.vandermonde α)) ^ 2`.
3. `norm_monicDiscriminant_eq_prod_erase`: over `ℂ`,
   `‖monicDiscriminant p e‖ = ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖`.
4. `monicDiscriminant_ne_zero_of_separable`: `monicDiscriminant R e ≠ 0` whenever `R` is monic
   of degree `e` over an integral domain `A` and separable over `FractionRing A`.
-/

@[expose] public section

noncomputable section

open Complex Finset Matrix MvPolynomial Polynomial
open scoped BigOperators Classical Polynomial

namespace Lib.HilbertModularForms.Silliman.Rationality

section NewtonDiscriminant

/-- Elementary symmetric coefficient `e_j = (-1)^j · R.coeff (e - j)` of a degree-`e` monic
polynomial `R : A[X]` (`0` for `j > e`). -/
def esymmCoeff {A : Type*} [CommRing A] (R : A[X]) (e j : ℕ) : A :=
  if j ≤ e then (-1 : A) ^ j * R.coeff (e - j) else 0

lemma map_esymmCoeff {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (R : A[X]) (e j : ℕ) :
    φ (esymmCoeff R e j) = esymmCoeff (R.map φ) e j := by
  dsimp only [esymmCoeff]
  split_ifs <;> simp [Polynomial.coeff_map]

/-- Newton's recursive `k`-th power sum `p_k` of the roots of a degree-`e` monic polynomial `R`,
expressed purely as a polynomial in the coefficients of `R`. -/
def newtonPowerSum {A : Type*} [CommRing A] (R : A[X]) (e : ℕ) : ℕ → A
  | 0 => (e : A)
  | k + 1 =>
    (-1 : A) ^ (k + 2) * ((k + 1 : ℕ) : A) * esymmCoeff R e (k + 1) -
      ∑ a ∈ ((Finset.antidiagonal (k + 1)).filter (fun a ↦ a.1 ∈ Set.Ioo 0 (k + 1))).attach,
        (-1 : A) ^ a.1.1 * esymmCoeff R e a.1.1 *
          newtonPowerSum R e a.1.2
termination_by k => k
decreasing_by
  have hmem := Finset.mem_filter.mp a.2
  have ha := Finset.mem_antidiagonal.mp hmem.1
  have h1 : 0 < a.1.1 := hmem.2.1
  omega

lemma newtonPowerSum_zero {A : Type*} [CommRing A] (R : A[X]) (e : ℕ) :
    newtonPowerSum R e 0 = (e : A) := by
  rw [newtonPowerSum]

lemma newtonPowerSum_succ {A : Type*} [CommRing A] (R : A[X]) (e k : ℕ) :
    newtonPowerSum R e (k + 1) =
      (-1 : A) ^ (k + 2) * ((k + 1 : ℕ) : A) * esymmCoeff R e (k + 1) -
        ∑ a ∈ (Finset.antidiagonal (k + 1)).filter (fun a ↦ a.1 ∈ Set.Ioo 0 (k + 1)),
          (-1 : A) ^ a.1 * esymmCoeff R e a.1 * newtonPowerSum R e a.2 := by
  rw [newtonPowerSum]
  congr 1
  exact Finset.sum_attach
    ((Finset.antidiagonal (k + 1)).filter (fun a ↦ a.1 ∈ Set.Ioo 0 (k + 1)))
    (fun a ↦ (-1 : A) ^ a.1 * esymmCoeff R e a.1 * newtonPowerSum R e a.2)

lemma map_newtonPowerSum {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (R : A[X]) (e : ℕ) (k : ℕ) :
    φ (newtonPowerSum R e k) = newtonPowerSum (R.map φ) e k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp [newtonPowerSum_zero]
    | succ k =>
      rw [newtonPowerSum_succ, newtonPowerSum_succ, map_sub, map_mul, map_mul, map_pow,
        map_neg, map_one, map_natCast, map_esymmCoeff, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hmem := Finset.mem_filter.mp ha
      have hsum := Finset.mem_antidiagonal.mp hmem.1
      have hlt : a.2 < k + 1 := by have := hmem.2.1; omega
      rw [map_mul, map_mul, map_pow, map_neg, map_one, map_esymmCoeff, ih a.2 hlt]

/-- Explicit Vandermonde–Gram discriminant `det (newtonPowerSum R e (r + s))_{r, s}` of a
degree-`e` monic polynomial `R : A[X]`. -/
def monicDiscriminant {A : Type*} [CommRing A] (R : A[X]) (e : ℕ) : A :=
  Matrix.det (Matrix.of fun r s : Fin e ↦ newtonPowerSum R e (r.1 + s.1))

lemma map_monicDiscriminant {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (R : A[X]) (e : ℕ) :
    φ (monicDiscriminant R e) = monicDiscriminant (R.map φ) e := by
  rw [monicDiscriminant, monicDiscriminant, RingHom.map_det]
  congr 1
  ext r s
  simp [map_newtonPowerSum]

private lemma esymmCoeff_prod_X_sub_C {K : Type*} [Field K] {e : ℕ} (α : Fin e → K) (j : ℕ) :
    esymmCoeff (∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))) e j =
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin e) K j) := by
  let p : K[X] := ∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))
  have hp_monic : p.Monic := Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hp_deg : p.natDegree = e := by
    dsimp [p]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]
    simp
  have hp_roots : p.roots = Multiset.map α Finset.univ.val := by
    dsimp [p]
    rw [Finset.prod_eq_multiset_prod,
      show Multiset.map (fun i ↦ Polynomial.X - Polynomial.C (α i)) Finset.univ.val =
        Multiset.map (fun c ↦ Polynomial.X - Polynomial.C c) (Multiset.map α Finset.univ.val) by
        rw [Multiset.map_map]; rfl]
    exact Polynomial.roots_multiset_prod_X_sub_C (Multiset.map α Finset.univ.val)
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [hp_roots, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hp_deg]
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, ← hp_roots]
  dsimp only [esymmCoeff]
  split_ifs with hje
  · have hcoeff := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := e - j) (by omega)
    rw [hp_monic.leadingCoeff, one_mul, hp_deg, Nat.sub_sub_self hje] at hcoeff
    rw [hcoeff, ← mul_assoc, ← pow_add, show j + j = 2 * j by ring,
      show (-1 : K) ^ (2 * j) = 1 from Even.neg_one_pow ⟨j, by ring⟩, one_mul]
  · symm
    unfold Multiset.esymm
    have hempty : Multiset.powersetCard j p.roots = 0 :=
      Multiset.card_eq_zero.mp (by
        rw [Multiset.card_powersetCard, Nat.choose_eq_zero_of_lt (by rw [hcard, hp_deg]; omega)])
    rw [hempty]; simp

private lemma newtonPowerSum_prod_X_sub_C {K : Type*} [Field K] {e : ℕ} (α : Fin e → K) (k : ℕ) :
    newtonPowerSum (∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))) e k =
      ∑ i : Fin e, (α i) ^ k := by
  let p : K[X] := ∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      rw [newtonPowerSum_zero]
      simp
    | succ k =>
      have hnewt := congrArg (MvPolynomial.aeval α)
        (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin e) K (k + 1) (Nat.succ_pos k))
      have hpsum : MvPolynomial.aeval α (MvPolynomial.psum (Fin e) K (k + 1)) =
          ∑ i : Fin e, (α i) ^ (k + 1) := by
        simp [MvPolynomial.psum, map_sum, map_pow]
      rw [hpsum] at hnewt
      rw [hnewt, newtonPowerSum_succ]
      simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
        esymmCoeff_prod_X_sub_C α]
      congr 1
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hmem := Finset.mem_filter.mp ha
      have hsum := Finset.mem_antidiagonal.mp hmem.1
      have hlt : a.2 < k + 1 := by have := hmem.2.1; omega
      rw [ih a.2 hlt]
      simp [MvPolynomial.psum, map_sum, map_pow]

/-- Over any field `K`, for `p = ∏ j : Fin e, (X - C (α j))`, `monicDiscriminant p e` equals
`(det (Matrix.vandermonde α)) ^ 2`. -/
theorem monicDiscriminant_eq_vandermonde_sq {K : Type*} [Field K] {e : ℕ} (α : Fin e → K) :
    monicDiscriminant (∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))) e =
      (Matrix.det (Matrix.vandermonde α)) ^ 2 := by
  have hmat : Matrix.of (fun r s : Fin e ↦
        newtonPowerSum (∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))) e (r.1 + s.1)) =
      (Matrix.vandermonde α)ᵀ * Matrix.vandermonde α := by
    ext r s
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, newtonPowerSum_prod_X_sub_C, pow_add]
  rw [monicDiscriminant, hmat, Matrix.det_mul, Matrix.det_transpose, sq]

/-- Over `ℂ`, `‖monicDiscriminant (∏ j, (X - C (α j))) e‖ = ∏ i, ∏ j ≠ i, ‖α i - α j‖`. -/
theorem norm_monicDiscriminant_eq_prod_erase {e : ℕ} (α : Fin e → ℂ) :
    ‖monicDiscriminant (∏ i : Fin e, (Polynomial.X - Polynomial.C (α i))) e‖ =
      ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ := by
  rw [monicDiscriminant_eq_vandermonde_sq, norm_pow, Matrix.det_vandermonde, norm_prod]
  simp_rw [norm_prod]
  have hsplit : ∀ i : Fin e,
      ∏ j ∈ Finset.univ.erase i, ‖α i - α j‖ =
        (∏ j ∈ Finset.Ioi i, ‖α j - α i‖) * (∏ j ∈ Finset.Iio i, ‖α i - α j‖) := by
    intro i
    have hdisj : Disjoint (Finset.Ioi i) (Finset.Iio i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact lt_asymm (Finset.mem_Ioi.mp hj1) (Finset.mem_Iio.mp hj2)
    have hunion : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Ioi, Finset.mem_Iio]
      exact ne_iff_gt_or_lt
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ norm_sub_rev (α i) (α j)
  simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [sq]
  congr 1
  let S₁ : Finset (Fin e × Fin e) := Finset.univ.sigma (fun i ↦ Finset.Ioi i) |>.map
    ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by cases a; cases b; simpa using h⟩
  let S₂ : Finset (Fin e × Fin e) := Finset.univ.sigma (fun i ↦ Finset.Iio i) |>.map
    ⟨fun x ↦ (x.1, x.2), fun a b h ↦ by cases a; cases b; simpa using h⟩
  have h1 : ∏ i : Fin e, ∏ j ∈ Finset.Ioi i, ‖α j - α i‖ =
      ∏ p ∈ S₁, ‖α p.2 - α p.1‖ := by
    simp [S₁, Finset.prod_sigma]
    rfl
  have h2 : ∏ i : Fin e, ∏ j ∈ Finset.Iio i, ‖α i - α j‖ =
      ∏ p ∈ S₂, ‖α p.1 - α p.2‖ := by
    simp [S₂, Finset.prod_sigma]
    rfl
  rw [h1, h2]
  refine Finset.prod_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_Ioi, Finset.mem_Iio] at hp ⊢
      rcases hp with ⟨⟨i, j⟩, hij, rfl⟩
      exact ⟨⟨j, i⟩, hij, rfl⟩)
    (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun q hq ↦ by
      simp only [S₁, S₂, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_Ioi, Finset.mem_Iio] at hq ⊢
      rcases hq with ⟨⟨i, j⟩, hij, rfl⟩
      exact ⟨(j, i), ⟨⟨j, i⟩, hij, rfl⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- If `R : A[X]` is monic of degree `e` over an integral domain `A` and its image in
`(FractionRing A)[X]` is separable, then `monicDiscriminant R e ≠ 0`. -/
theorem monicDiscriminant_ne_zero_of_separable {A : Type*} [CommRing A] [IsDomain A]
    {e : ℕ} {R : A[X]} (hmonic : R.Monic) (hdeg : R.natDegree = e)
    (hsep : (R.map (algebraMap A (FractionRing A))).Separable) :
    monicDiscriminant R e ≠ 0 := by
  let K := FractionRing A
  let L := AlgebraicClosure K
  let ι : A →+* L := (algebraMap K L).comp (algebraMap A K)
  have hι_inj : Function.Injective ι :=
    (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  intro h0
  have h0L : monicDiscriminant (R.map ι) e = 0 := by
    rw [← map_monicDiscriminant ι R e, h0, map_zero]
  let pL : L[X] := R.map ι
  have hpL_eq : pL = (R.map (algebraMap A K)).map (algebraMap K L) := by
    simp [pL, ι, Polynomial.map_map]
  have hpL_sep : pL.Separable := hpL_eq ▸ hsep.map
  have hpL_monic : pL.Monic := hmonic.map ι
  have hpL_deg : pL.natDegree = e := by
    rw [hmonic.natDegree_map ι, hdeg]
  have hpL_splits : pL.Splits := IsAlgClosed.splits pL
  have hcard : pL.roots.card = e := by
    rw [Polynomial.splits_iff_card_roots.mp hpL_splits, hpL_deg]
  have hnd : pL.roots.Nodup := Polynomial.nodup_roots hpL_sep
  let α : Fin e → L := fun j ↦ pL.roots.toList.get (j.cast (by rw [Multiset.length_toList, hcard]))
  have hα_inj : Function.Injective α := by
    have hnd_list : pL.roots.toList.Nodup := Multiset.coe_nodup.mp (by simpa using hnd)
    intro i j hij
    have hget := (List.Nodup.get_inj_iff hnd_list).mp hij
    exact Fin.ext (by simpa using congrArg Fin.val hget)
  have hroots_eq : pL.roots = Multiset.map α Finset.univ.val := by
    have hlist : pL.roots.toList = List.ofFn α := by
      refine List.ext_get (by simp [hcard]) fun n hn1 hn2 ↦ ?_
      simp [α]
    rw [← Multiset.coe_toList pL.roots, hlist, List.ofFn_eq_map]
    rfl
  have hpL_prod : pL = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)) := by
    have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hpL_deg.symm)
    rw [hpL_monic.leadingCoeff, map_one, one_mul, hroots_eq, Multiset.map_map] at h1
    rw [← h1, Finset.prod_eq_multiset_prod]
    rfl
  rw [show R.map ι = pL from rfl, hpL_prod, monicDiscriminant_eq_vandermonde_sq α] at h0L
  exact (Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj) (eq_zero_of_pow_eq_zero h0L)

/-- Over `ℂ`, if `monicDiscriminant (R.map (MvPolynomial.eval x)) e ≠ 0` and
`R.map (MvPolynomial.eval x) = ∏ j : Fin e, (X - C (α j))`, then `α` is injective. -/
theorem injective_roots_of_eval_monicDiscriminant_ne_zero {g e : ℕ}
    {R : (MvPolynomial (Fin g) ℂ)[X]} {x : Fin g → ℂ} {α : Fin e → ℂ}
    (hsplit : R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α j)))
    (hΔ : MvPolynomial.eval x (monicDiscriminant R e) ≠ 0) :
    Function.Injective α := by
  rw [map_monicDiscriminant, hsplit, monicDiscriminant_eq_vandermonde_sq] at hΔ
  exact Matrix.det_vandermonde_ne_zero_iff.mp (fun h0 ↦ hΔ (by simp [h0]))

end NewtonDiscriminant

end Lib.HilbertModularForms.Silliman.Rationality
