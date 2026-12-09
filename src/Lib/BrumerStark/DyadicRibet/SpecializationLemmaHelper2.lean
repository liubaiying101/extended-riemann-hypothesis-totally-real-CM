module

public import Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper1
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Helper 2 for `SpecializationLemma`

Proves `thetaHom_eForm`, `thetaHom_eq_zero_of_mem_idealIA`, and
`thetaHom_mem_idealJ0Prime_of_mem_idealJ` over `HelperR0PrimeVar`.
-/

@[expose] public section

noncomputable section

open scoped Matrix

namespace Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper

theorem thetaHom_eForm (sh : MatrixShape) : thetaHom sh (eForm sh) = 0 := by
  have hmat : (matD'Form sh).map (thetaHom sh) = (matDForm sh).map (thetaHom sh) := by
    refine Matrix.ext fun rIdx cIdx ↦ ?_
    simp only [Matrix.map_apply, matD'Form, matDForm, Matrix.of_apply]
    cases h : sh.rowColEquiv.symm rIdx with
    | inl u =>
      cases cIdx with
      | inl l =>
        dsimp only; cases hk : sh.rowKind u with
        | none => rfl
        | some ij =>
          rcases ij with ⟨i, j⟩; dsimp only; rw [(thetaHom sh).map_sub, (thetaHom sh).map_sub]
          have h1 : thetaHom sh (if l = j then fA sh i + fNu sh i else 0) = 0 := by
            split_ifs
            · rw [(thetaHom sh).map_add, thetaHom_fA, thetaHom_fNu, neg_add_cancel]
            · exact (thetaHom sh).map_zero
          have h2 : thetaHom sh (if l = i then fD sh j else 0) = 0 := by
            split_ifs
            · exact thetaHom_fD sh j
            · exact (thetaHom sh).map_zero
          rw [h1, h2, sub_zero, sub_zero]
      | inr v => rfl
    | inr τp =>
      cases τp with
      | inl τ => rfl
      | inr p =>
        cases cIdx with
        | inl l => rfl
        | inr v =>
          dsimp only; split_ifs
          · rw [fB', (thetaHom sh).map_sub, thetaHom_fX, thetaHom_fA, thetaHom_fNu]; ring
          · rfl
  rw [eForm, (thetaHom sh).map_sub, RingHom.map_det, RingHom.map_det]
  change ((matD'Form sh).map (thetaHom sh)).det - ((matDForm sh).map (thetaHom sh)).det = 0
  rw [hmat, sub_self]

theorem thetaHom_eq_zero_of_mem_idealIA (sh : MatrixShape) {a : subalgA sh} (ha : a ∈ idealIA sh) :
    thetaHom sh (a : RPoly sh) = 0 := by
  let φ : subalgA sh →+* HelperR0PrimeRing sh := (thetaHom sh).comp (subalgA sh).val.toRingHom
  change a ∈ RingHom.ker φ
  refine Ideal.span_le.mpr ?_ ha
  rintro x (((⟨p, rfl⟩ | ⟨τ, rfl⟩) | ⟨i, rfl⟩) | ⟨w, hw, rfl⟩)
  · exact thetaHom_fX sh p
  · exact thetaHom_fD sh (sh.colB0 τ)
  · change thetaHom sh ((fRho sh i).det) = 0
    rw [RingHom.map_det]; change ((fRho sh i).map (thetaHom sh)).det = 0
    rw [thetaHom_fRho]; simp
  · change thetaHom sh (RationalGL2.rPolyMk (R0Ring sh) sh.B0 (RationalGL2.matTrWord (R0Ring sh) w) -
      (w.map fun i ↦ -fNu sh i).prod) = 0
    rw [(thetaHom sh).map_sub, thetaHom_matTrWord sh w hw, ringHom_map_list_prod, List.map_map]
    have hnu : w.map (⇑(thetaHom sh) ∘ fun i ↦ -fNu sh i) =
        w.map (fun i ↦ -MvPolynomial.X (HelperR0PrimeVar.nu i)) := by
      congr 1; ext i; rw [Function.comp_apply, (thetaHom sh).map_neg, thetaHom_fNu]
    rw [hnu, sub_self]

theorem thetaHom_mem_idealJ0Prime_of_mem_idealJ (sh : MatrixShape) {f : RPoly sh}
    (hf : f ∈ idealJ sh) : thetaHom sh f ∈ idealJ0Prime sh := by
  suffices h : idealJ sh ≤ Ideal.comap (thetaHom sh) (idealJ0Prime sh) from h hf
  refine sup_le (Ideal.span_le.mpr ?_) (iSup_le fun v ↦ Ideal.span_le.mpr ?_)
  · rintro _ ⟨u, a, b, rfl⟩; change thetaHom sh (relMatForm sh u a b) ∈ idealJ0Prime sh
    have hgen : ∑ l : Fin sh.r,
        MvPolynomial.X (HelperR0PrimeVar.coeff u l) * MvPolynomial.X (HelperR0PrimeVar.nu l) ∈
        idealJ0Prime sh := Ideal.subset_span ⟨u, rfl⟩
    have hsum (a b : Fin 2) : thetaHom sh ((∑ l : Fin sh.r, fCoeff sh u l • fRho sh l) a b) ∈
        idealJ0Prime sh := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ringHom_map_sum]
      have hterm (l : Fin sh.r) : thetaHom sh (fCoeff sh u l * fRho sh l a b) =
          MvPolynomial.X (HelperR0PrimeVar.coeff u l) *
            Matrix.diagonal ![-MvPolynomial.X (HelperR0PrimeVar.nu l), (0 : HelperR0PrimeRing sh)] a b := by
        rw [(thetaHom sh).map_mul, fCoeff, thetaHom_ofR0, thetaR0Hom, MvPolynomial.eval₂Hom_X']
        congr 1; exact congr_fun (congr_fun (thetaHom_fRho sh l) a) b
      simp_rw [hterm]
      fin_cases a <;> fin_cases b
      · change ∑ x, MvPolynomial.X (HelperR0PrimeVar.coeff u x) *
          (-MvPolynomial.X (HelperR0PrimeVar.nu x)) ∈ idealJ0Prime sh
        simp_rw [mul_neg]
        rw [Finset.sum_neg_distrib, neg_mem_iff]; exact hgen
      · change ∑ x, MvPolynomial.X (HelperR0PrimeVar.coeff u x) * (0 : HelperR0PrimeRing sh) ∈
          idealJ0Prime sh
        simp [(idealJ0Prime sh).zero_mem]
      · change ∑ x, MvPolynomial.X (HelperR0PrimeVar.coeff u x) * (0 : HelperR0PrimeRing sh) ∈
          idealJ0Prime sh
        simp [(idealJ0Prime sh).zero_mem]
      · change ∑ x, MvPolynomial.X (HelperR0PrimeVar.coeff u x) * (0 : HelperR0PrimeRing sh) ∈
          idealJ0Prime sh
        simp [(idealJ0Prime sh).zero_mem]
    dsimp only [relMatForm]; cases hk : sh.rowKind u with
    | none => exact hsum a b
    | some ij =>
      rcases ij with ⟨i, j⟩; dsimp only; rw [Matrix.sub_apply, (thetaHom sh).map_sub]
      have hmul : thetaHom sh (((fRho sh i + fNu sh i • 1) * fRho sh j) a b) = 0 := by
        have h1 : (fRho sh i + fNu sh i • 1).map (thetaHom sh) =
            Matrix.diagonal ![(0 : HelperR0PrimeRing sh), MvPolynomial.X (HelperR0PrimeVar.nu i)] := by
          ext p q; rw [Matrix.map_apply, Matrix.add_apply, (thetaHom sh).map_add]
          fin_cases p <;> fin_cases q <;>
            simp [fRho, RationalGL2.coordMat, thetaHom_mk, thetaR1Hom, thetaHom_fNu]
        have hprod : ((fRho sh i + fNu sh i • 1) * fRho sh j).map (thetaHom sh) = 0 := by
          rw [matrix_map_mul, h1, thetaHom_fRho, Matrix.diagonal_mul_diagonal]
          ext p q; fin_cases p <;> fin_cases q <;> simp
        exact congr_fun (congr_fun hprod a) b
      rw [hmul, zero_sub, neg_mem_iff]; exact hsum a b
  · rintro _ ⟨σ, τ, _, a, b, rfl⟩; change thetaHom sh (MForm sh v σ τ a b) ∈ idealJ0Prime sh
    have hadj (M : Matrix (Fin 2) (Fin 2) (RPoly sh)) :
        M.adjugate.map (thetaHom sh) = (M.map (thetaHom sh)).adjugate := by
      refine Matrix.ext fun p q ↦ ?_
      fin_cases p <;> fin_cases q <;>
        simp [Matrix.adjugate_fin_two, (thetaHom sh).map_neg]
    have hM : (MForm sh v σ τ).map (thetaHom sh) = 0 := by
      dsimp only [MForm]
      rw [matrix_map_mul, Matrix.map_neg _ (thetaHom sh).map_neg,
        Matrix.map_sub _ (thetaHom sh).map_sub, hadj, Matrix.map_sub _ (thetaHom sh).map_sub]
      have hX (p : (v : Fin sh.s) × Fin (sh.m v)) :
          (fX sh p • (1 : Matrix (Fin 2) (Fin 2) (RPoly sh))).map (thetaHom sh) = 0 := by
        refine Matrix.ext fun p q ↦ ?_; fin_cases p <;> fin_cases q <;> simp [thetaHom_fX]
      rw [hX, hX, sub_zero, sub_zero, thetaHom_fRho, thetaHom_fRho, Matrix.adjugate_fin_two]
      refine Matrix.ext fun p q ↦ ?_
      fin_cases p <;> fin_cases q <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [show thetaHom sh (MForm sh v σ τ a b) = 0 from congr_fun (congr_fun hM a) b]
    exact (idealJ0Prime sh).zero_mem

end Lib.BrumerStark.DyadicRibet.SpecializationLemmaHelper
