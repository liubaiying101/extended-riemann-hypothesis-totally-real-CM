module

public import Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper1
public import Lib.General.Algebra.Determinantal.SegreRing
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Helper part 2 for `ComplexExactness`
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper

lemma LForm_eq_sum (sh : MatrixShape) (u : Fin (sh.k + sh.s)) :
    LForm sh u = ∑ l : Fin sh.r, LFormCoeffRP sh u l * fB sh l := by
  dsimp only [LForm, relMatForm, LFormCoeffRP, coeffShiftRP]
  cases sh.rowKind u with
  | none =>
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rfl
  | some ij =>
    rcases ij with ⟨i₀, j₀⟩
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two, Matrix.sum_apply, ↓reduceIte,
      Fin.zero_eq_one_iff, Nat.succ_ne_self]
    change (fA sh i₀ + fNu sh i₀ * 1) * fB sh j₀ + (fB sh i₀ + fNu sh i₀ * 0) * fD sh j₀ -
        ∑ x : Fin sh.r, fCoeff sh u x * fB sh x =
      ∑ x : Fin sh.r, ((if x = j₀ then fA sh i₀ + fNu sh i₀ else 0) +
        (if x = i₀ then fD sh j₀ else 0) - fCoeff sh u x) * fB sh x
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

lemma rPolyMultiBlockEquiv_LForm (sh : MatrixShape) (u : Fin (sh.k + sh.s)) :
    Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.multiBlockDetIdeal ℤ
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) (rPolyMultiBlockEquiv sh (LForm sh u)) =
      Lib.General.Algebra.Determinantal.genericLinearForm ℤ
        (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m u := by
  let e := rPolyMultiBlockEquiv sh
  rw [LForm_eq_sum, map_sum, ← Fintype.sum_equiv sh.colEquiv _
    (fun l ↦ e (LFormCoeffRP sh u l * fB sh l)) (fun _ ↦ rfl)]
  simp only [Fintype.sum_sum_type, map_mul]
  have hB0 : ∑ τ : Fin sh.m₀,
      e (LFormCoeffRP sh u (sh.colEquiv (Sum.inr (Sum.inl τ)))) *
        e (fB sh (sh.colEquiv (Sum.inr (Sum.inl τ)))) = 0 :=
    Finset.sum_eq_zero fun τ _ ↦ by
      change _ * e (fB sh (sh.colB0 τ)) = 0
      rw [fB_colB0 sh τ, map_zero, mul_zero]
  rw [hB0, zero_add, map_add, map_sum, map_sum]
  dsimp only [Lib.General.Algebra.Determinantal.genericLinearForm]
  rw [Fintype.sum_sum_type]; congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · have hc : e (LFormCoeffRP sh u (sh.colEquiv (Sum.inl j))) =
        MvPolynomial.X (Sum.inr (Sum.inl (u, Sum.inl j))) := by
      simpa [e, rPolyMultiBlockEquiv_apply, bIdxToCol, MatrixShape.colInit] using
        rPolyToMBFwd_LFormCoeffRP sh u (Sum.inl j)
    have hb : e (fB sh (sh.colEquiv (Sum.inl j))) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) := by
      simp only [e, rPolyMultiBlockEquiv_apply]
      change rPolyToMBFwd sh (fB sh (sh.colInit j)) = _
      rw [fB]; dsimp only [RationalGL2.matB]; rw [rPolyToMBFwd_mat]; simp [fwdFB, MatrixShape.colInit]
    rw [hc, hb, map_mul]; rfl
  · have hc : e (LFormCoeffRP sh u (sh.colEquiv (Sum.inr (Sum.inr j)))) =
        MvPolynomial.X (Sum.inr (Sum.inl (u, Sum.inr j))) := by
      simpa [e, rPolyMultiBlockEquiv_apply, bIdxToCol, MatrixShape.colL] using
        rPolyToMBFwd_LFormCoeffRP sh u (Sum.inr j)
    have hb : e (fB sh (sh.colEquiv (Sum.inr (Sum.inr j)))) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨j.1, (0, j.2)⟩))) := by
      simp only [e, rPolyMultiBlockEquiv_apply]
      change rPolyToMBFwd sh (fB sh (sh.colL j)) = _
      rw [fB]; dsimp only [RationalGL2.matB]; rw [rPolyToMBFwd_mat]; simp [fwdFB, MatrixShape.colL]
    rw [hc, hb, map_mul]; rfl

/-- **BS2 eq. (7.7) (`L769–775`)**: invertible `ℤ`-algebra equivalence
`R_poly ≃ₐ[ℤ] MultiBlockPoly sh` sending the Type-L variables `(b_{v,σ}, b'_{v,σ})` to the `v`-th
determinantal block, `∑_v J'_v` to `multiBlockDetIdeal`, and each `L_u` to the `u`-th generic
bilinear form `∑_j V_{u,j} b_j`. -/
theorem exists_rPoly_multiBlockEquiv (sh : MatrixShape) :
    ∃ e : RPoly sh ≃ₐ[ℤ] MultiBlockPoly sh,
      (∀ (v : Fin sh.s) (σ : Fin (sh.m v)),
        e (fB sh (sh.colL ⟨v, σ⟩)) =
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, σ)⟩))) ∧
        e (fB' sh ⟨v, σ⟩) =
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, σ)⟩)))) ∧
      Ideal.map e.toRingHom (⨆ v : Fin sh.s, idealJ'v sh v) =
        Lib.General.Algebra.Determinantal.multiBlockDetIdeal
          ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m ∧
      (∀ u : Fin (sh.k + sh.s),
        Ideal.Quotient.mk
            (Lib.General.Algebra.Determinantal.multiBlockDetIdeal
              ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m)
            (e (LForm sh u)) =
          Lib.General.Algebra.Determinantal.genericLinearForm
            ℤ (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m u) := by
  let e := rPolyMultiBlockEquiv sh
  have hB : ∀ (v : Fin sh.s) (σ : Fin (sh.m v)),
      e (fB sh (sh.colL ⟨v, σ⟩)) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, σ)⟩))) ∧
      e (fB' sh ⟨v, σ⟩) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, σ)⟩))) := fun v σ ↦ by
    simp only [e, rPolyMultiBlockEquiv_apply]
    refine ⟨?_, ?_⟩
    · rw [fB]; dsimp only [RationalGL2.matB]; rw [rPolyToMBFwd_mat]; simp [fwdFB, MatrixShape.colL]
    · rw [fB', fX, fA, map_sub, rPolyToMBFwd_ofR0]; dsimp only [RationalGL2.matA]
      rw [rPolyToMBFwd_mat]; simp [rPolyToMBFwdR0, fwdFA, MatrixShape.colL]
  refine ⟨e, hB, ?_, ?_⟩
  · refine le_antisymm ?_ ?_
    · rw [Ideal.map_iSup]; refine iSup_le fun v ↦ ?_
      rw [Ideal.map_le_iff_le_comap, idealJ'v, Ideal.span_le]
      rintro _ ⟨σ, τ, _, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]; change e (BForm sh v σ τ) ∈ _
      rw [BForm, map_sub, map_mul, map_mul, (hB v σ).1, (hB v τ).2, (hB v τ).1, (hB v σ).2]
      exact Ideal.subset_span ⟨v, σ, τ, rfl⟩
    · rw [Lib.General.Algebra.Determinantal.multiBlockDetIdeal, Ideal.span_le]
      rintro _ ⟨v, σ, τ, rfl⟩
      by_cases hst : σ = τ
      · subst hst; simp
      · have hmem : BForm sh v σ τ ∈ ⨆ v : Fin sh.s, idealJ'v sh v :=
          le_iSup (idealJ'v sh) v (Ideal.subset_span ⟨σ, τ, hst, rfl⟩)
        rw [← (hB v σ).1, ← (hB v τ).2, ← (hB v τ).1, ← (hB v σ).2,
          ← map_mul, ← map_mul, ← map_sub]
        exact Ideal.mem_map_of_mem e.toRingHom hmem
  · intro u; exact rPolyMultiBlockEquiv_LForm sh u



noncomputable def idealL (sh : MatrixShape) (l : List (Fin sh.s)) : Ideal (RPoly sh) :=
  ⨆ v ∈ l, idealJ'v sh v

noncomputable def detIdealLR (R : Type) [CommRing R] (sh : MatrixShape) (l : List (Fin sh.s)) :
    Ideal (MvPolynomial
      (Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m) R) :=
  Ideal.span { p | ∃ v ∈ l, ∃ i j : Fin (sh.m v),
    p = MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, i)⟩))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, j)⟩))) -
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, j)⟩))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, i)⟩))) }

noncomputable abbrev detIdealL (sh : MatrixShape) (l : List (Fin sh.s)) :
    Ideal (MultiBlockPoly sh) :=
  detIdealLR ℤ sh l

lemma map_idealL (sh : MatrixShape) (l : List (Fin sh.s)) :
    Ideal.map (rPolyMultiBlockEquiv sh).toRingHom (idealL sh l) = detIdealL sh l := by
  have hB : ∀ (v : Fin sh.s) (σ : Fin (sh.m v)),
      rPolyMultiBlockEquiv sh (fB sh (sh.colL ⟨v, σ⟩)) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (0, σ)⟩))) ∧
      rPolyMultiBlockEquiv sh (fB' sh ⟨v, σ⟩) =
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr ⟨v, (1, σ)⟩))) := fun v σ ↦ by
    simp only [rPolyMultiBlockEquiv_apply]
    refine ⟨?_, ?_⟩
    · rw [fB]; dsimp only [RationalGL2.matB]; rw [rPolyToMBFwd_mat]; simp [fwdFB, MatrixShape.colL]
    · rw [fB', fX, fA, map_sub, rPolyToMBFwd_ofR0]; dsimp only [RationalGL2.matA]
      rw [rPolyToMBFwd_mat]; simp [rPolyToMBFwdR0, fwdFA, MatrixShape.colL]
  refine le_antisymm ?_ ?_
  · rw [idealL, Ideal.map_iSup]; refine iSup_le fun v ↦ ?_
    rw [Ideal.map_iSup]; refine iSup_le fun hv ↦ ?_
    rw [Ideal.map_le_iff_le_comap, idealJ'v, Ideal.span_le]
    rintro _ ⟨σ, τ, _, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]; change rPolyMultiBlockEquiv sh (BForm sh v σ τ) ∈ _
    rw [BForm, map_sub, map_mul, map_mul, (hB v σ).1, (hB v τ).2, (hB v τ).1, (hB v σ).2]
    exact Ideal.subset_span ⟨v, hv, σ, τ, rfl⟩
  · rw [detIdealL, detIdealLR, Ideal.span_le]
    rintro _ ⟨v, hv, σ, τ, rfl⟩
    by_cases hst : σ = τ
    · subst hst; simp
    · have hmem : BForm sh v σ τ ∈ idealL sh l :=
        le_iSup₂ (f := fun v (_ : v ∈ l) ↦ idealJ'v sh v) v hv (Ideal.subset_span ⟨σ, τ, hst, rfl⟩)
      rw [← (hB v σ).1, ← (hB v τ).2, ← (hB v τ).1, ← (hB v σ).2, ← map_mul, ← map_mul, ← map_sub]
      exact Ideal.mem_map_of_mem (rPolyMultiBlockEquiv sh).toRingHom hmem

noncomputable def quotBlockData (R : Type) [CommRing R] (sh : MatrixShape) :
    List (Fin sh.s) → Σ (A : Type) (_ : CommRing A), Algebra R A
  | [] => ⟨R, inferInstance, Algebra.id R⟩
  | v :: vs =>
    let tail := quotBlockData R sh vs
    letI := tail.2.1; letI := tail.2.2
    ⟨Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v) ⊗[R] tail.1,
      inferInstance, inferInstance⟩

noncomputable abbrev QuotBlock (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) : Type :=
  (quotBlockData R sh l).1

noncomputable instance instCommRingQuotBlock (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) : CommRing (QuotBlock R sh l) := (quotBlockData R sh l).2.1

noncomputable instance instAlgebraQuotBlock (R : Type) [CommRing R] (sh : MatrixShape)
    (l : List (Fin sh.s)) : Algebra R (QuotBlock R sh l) := (quotBlockData R sh l).2.2

lemma quotBlock_flat (R : Type) [CommRing R] (sh : MatrixShape)
    (hflat : ∀ m, Module.Flat R (Lib.General.Algebra.Determinantal.DeterminantalQuot R m)) :
    ∀ l : List (Fin sh.s), Module.Flat R (QuotBlock R sh l)
  | [] => show Module.Flat R R from inferInstance
  | v :: vs => by
    have : Module.Flat R (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v)) :=
      hflat (sh.m v)
    have : Module.Flat R (QuotBlock R sh vs) := quotBlock_flat R sh hflat vs
    have : Module.Flat (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v))
        (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v) ⊗[R]
          QuotBlock R sh vs) :=
      Module.Flat.baseChange R _ _
    exact show Module.Flat R (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v) ⊗[R]
        QuotBlock R sh vs) from
      Module.Flat.trans R (Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m v)) _

abbrev RestVar (sh : MatrixShape) (l : List (Fin sh.s)) : Type :=
  { z : Lib.General.Algebra.Determinantal.MultiBlockVar (nAux sh) sh.k sh.s (sh.k + sh.s) sh.m //
    ∀ v ∈ l, ∀ p, z ≠ Sum.inr (Sum.inr (Sum.inr ⟨v, p⟩)) }

noncomputable def blockGenL (R : Type) [CommRing R] (sh : MatrixShape) :
    ∀ (l : List (Fin sh.s)) (v : Fin sh.s), Fin 2 × Fin (sh.m v) → QuotBlock R sh l
  | [], _, _ => 0
  | w :: ws, v, p =>
    show Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w) ⊗[R] QuotBlock R sh ws from
    if h : v = w then
      Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m w))
        (MvPolynomial.X (h ▸ p)) ⊗ₜ[R] (1 : QuotBlock R sh ws)
    else (1 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w)) ⊗ₜ[R]
        blockGenL R sh ws v p

lemma blockGenL_det (R : Type) [CommRing R] (sh : MatrixShape) :
    ∀ (l : List (Fin sh.s)) (v : Fin sh.s) (i j : Fin (sh.m v)),
      blockGenL R sh l v (0, i) * blockGenL R sh l v (1, j) -
        blockGenL R sh l v (0, j) * blockGenL R sh l v (1, i) = 0
  | [], _, _, _ => by simp [blockGenL]
  | w :: ws, v, i, j => by
    by_cases h : v = w
    · subst h
      have hmem : MvPolynomial.X (0, i) * MvPolynomial.X (1, j) -
          MvPolynomial.X (0, j) * MvPolynomial.X (1, i) ∈
          Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v) := by
        rw [Lib.General.Algebra.Determinantal.detIdeal2]
        simpa [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two,
          Matrix.mvPolynomialX_apply] using
          MvPolynomial.mvPolynomialMinor_mem_determinantalIdeal (R := R) (id : Fin 2 → Fin 2) ![i, j]
      have hq : Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
          (MvPolynomial.X (0, i)) *
          Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (1, j)) -
          Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (0, j)) *
          Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (1, i)) = 0 := by
        rw [← map_mul, ← map_mul, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]; exact hmem
      dsimp only [blockGenL]; simp only [↓reduceDIte]
      change (Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (0, i)) ⊗ₜ[R] (1 : QuotBlock R sh ws)) *
          (Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (1, j)) ⊗ₜ[R] (1 : QuotBlock R sh ws)) -
          (Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (0, j)) ⊗ₜ[R] (1 : QuotBlock R sh ws)) *
          (Ideal.Quotient.mk (Lib.General.Algebra.Determinantal.detIdeal2 R (sh.m v))
            (MvPolynomial.X (1, i)) ⊗ₜ[R] (1 : QuotBlock R sh ws)) = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ← TensorProduct.sub_tmul, hq, TensorProduct.zero_tmul]
    · dsimp only [blockGenL]; simp only [h, ↓reduceDIte]
      change ((1 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w)) ⊗ₜ[R]
            blockGenL R sh ws v (0, i)) *
          ((1 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w)) ⊗ₜ[R]
            blockGenL R sh ws v (1, j)) -
          ((1 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w)) ⊗ₜ[R]
            blockGenL R sh ws v (0, j)) *
          ((1 : Lib.General.Algebra.Determinantal.DeterminantalQuot R (sh.m w)) ⊗ₜ[R]
            blockGenL R sh ws v (1, i)) = 0
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        ← TensorProduct.tmul_sub, blockGenL_det R sh ws v i j, TensorProduct.tmul_zero]

end Lib.BrumerStark.DyadicRibet.ComplexExactnessHelper
