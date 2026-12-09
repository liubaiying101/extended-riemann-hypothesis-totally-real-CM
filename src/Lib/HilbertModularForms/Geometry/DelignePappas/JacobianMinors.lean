module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Tactic.Continuity
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.Smooth.Jacobian

/-!
# Jacobian Matrix and Sylvester Minors of `DPChartRing E r s`

Defines `dpJacobianMatrix`, the two `e × e` Sylvester minors `jacDetRight` and `jacDetLeft`, and
`singIdeal`. Proves that `jacDetRight` (resp. `jacDetLeft`) is nonvanishing whenever `P₁, Q₁`
(resp. `P₂, Q₂`) are coprime, and that inverting either minor yields a standard smooth `K`-algebra
of relative dimension `r + s` (all characteristics including `2`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial Matrix

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- The `e × 2e` Jacobian matrix of the `e = r + s` chart relations `P₁ P₂ - Q₁ Q₂ - T^e`. -/
def dpJacobianMatrix (R : Type u) [CommRing R] (r s : ℕ) :
    Matrix (Fin (r + s)) (ChartVar r s) (MvPolynomial (ChartVar r s) R) :=
  fun k v ↦ MvPolynomial.pderiv v (chartRelation (Polynomial.X ^ (r + s) : Polynomial R) r s k)

/-- The `e × e` Jacobian minor with respect to `(varC, varD)` (Sylvester resultant of `P₁, Q₁`). -/
def jacDetRight (R : Type u) [CommRing R] (r s : ℕ) : MvPolynomial (ChartVar r s) R :=
  ((dpJacobianMatrix R r s).submatrix id
    (Sum.elim varC varD ∘ finSumFinEquiv.symm ∘ finCongr (add_comm r s))).det

/-- The `e × e` Jacobian minor with respect to `(varA, varB)` (Sylvester resultant of `P₂, Q₂`). -/
def jacDetLeft (R : Type u) [CommRing R] (r s : ℕ) : MvPolynomial (ChartVar r s) R :=
  ((dpJacobianMatrix R r s).submatrix id (Sum.elim varA varB ∘ finSumFinEquiv.symm)).det

/-- The singular ideal in `DPChartRing (X ^ (r + s)) r s`: `⊤` if `r = 0` or `s = 0`, and
`(a₀, b₀, c₀, d₀)` if `r ≥ 1, s ≥ 1`. -/
def singIdeal (K : Type u) [Field K] :
    (r s : ℕ) → Ideal (DPChartRing (Polynomial.X ^ (r + s) : Polynomial K) r s)
  | 0, _ => ⊤
  | _ + 1, 0 => ⊤
  | r' + 1, s' + 1 =>
    Ideal.span
      {Ideal.Quotient.mk _ (MvPolynomial.X (varA (0 : Fin (r' + 1)))),
       Ideal.Quotient.mk _ (MvPolynomial.X (varB (0 : Fin (s' + 1)))),
       Ideal.Quotient.mk _ (MvPolynomial.X (varC (0 : Fin (s' + 1)))),
       Ideal.Quotient.mk _ (MvPolynomial.X (varD (0 : Fin (r' + 1))))}

private lemma pderiv_sum_coeff {R : Type u} [CommRing R] {r s n : ℕ}
    (v : ChartVar r s) (f : Fin n → ChartVar r s) (hf : Function.Injective f) (m : ℕ) :
    MvPolynomial.pderiv v ((∑ i : Fin n,
        Polynomial.C (MvPolynomial.X (f i) : MvPolynomial (ChartVar r s) R) *
          Polynomial.X ^ (i : ℕ)).coeff m) =
      if ∃ i : Fin n, v = f i ∧ m = (i : ℕ) then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    map_sum, apply_ite (MvPolynomial.pderiv v), map_zero, pderiv_X, Pi.single_apply]
  split_ifs with h
  · obtain ⟨i, rfl, rfl⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hf.ne hj]) (by simp)]; simp
  · exact Finset.sum_eq_zero fun i _ ↦ by
      split_ifs with h1 h2
      · exact (h ⟨i, h2.symm, h1⟩).elim
      all_goals rfl

lemma pderiv_chartRelation {R : Type u} [CommRing R] (E : Polynomial R) {r s : ℕ}
    (k : Fin (r + s)) :
    (∀ i : Fin r, MvPolynomial.pderiv (varA i) (chartRelation E r s k) =
      (-(polyP₂ R r s * Polynomial.X ^ (i : ℕ))).coeff k) ∧
    (∀ j : Fin s, MvPolynomial.pderiv (varB j) (chartRelation E r s k) =
      (-(polyQ₂ R r s * Polynomial.X ^ (j : ℕ))).coeff k) ∧
    (∀ j : Fin s, MvPolynomial.pderiv (varC j) (chartRelation E r s k) =
      (-(polyP₁ R r s * Polynomial.X ^ (j : ℕ))).coeff k) ∧
    (∀ i : Fin r, MvPolynomial.pderiv (varD i) (chartRelation E r s k) =
      (-(polyQ₁ R r s * Polynomial.X ^ (i : ℕ))).coeff k) := by
  have hp_const (n : ℕ) (v : ChartVar r s) (m : ℕ) :
      MvPolynomial.pderiv v ((Polynomial.X ^ n : Polynomial (MvPolynomial (ChartVar r s) R)).coeff m) = 0 := by
    rw [Polynomial.coeff_X_pow]; split_ifs <;> simp
  have hbase (v : ChartVar r s) : MvPolynomial.pderiv v (chartRelation E r s k) =
      ∑ p ∈ Finset.antidiagonal (k : ℕ),
        ((MvPolynomial.pderiv v ((polyP₁ R r s).coeff p.1) * (polyP₂ R r s).coeff p.2 +
          (polyP₁ R r s).coeff p.1 * MvPolynomial.pderiv v ((polyP₂ R r s).coeff p.2)) -
         (MvPolynomial.pderiv v ((polyQ₁ R r s).coeff p.1) * (polyQ₂ R r s).coeff p.2 +
          (polyQ₁ R r s).coeff p.1 * MvPolynomial.pderiv v ((polyQ₂ R r s).coeff p.2))) := by
    simp only [chartRelation, chartRelPoly, Polynomial.coeff_sub, Polynomial.coeff_map,
      Polynomial.coeff_mul, map_sub, pderiv_C, sub_zero, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun p _ ↦ by ring) (Finset.sum_congr rfl fun p _ ↦ by ring)
  have hL (P : Polynomial (MvPolynomial (ChartVar r s) R)) (m : ℕ) :
      (∑ p ∈ Finset.antidiagonal (k : ℕ), (if p.1 = m then (-1 : MvPolynomial (ChartVar r s) R) else 0) *
        P.coeff p.2) = (-(P * Polynomial.X ^ m)).coeff k := by
    rw [Polynomial.coeff_neg, Polynomial.coeff_mul_X_pow']
    split_ifs with h
    · rw [Finset.sum_eq_single (m, (k : ℕ) - m)]
      · simp
      · intro ⟨a, b⟩ hab hne
        rw [Finset.mem_antidiagonal] at hab
        split_ifs with ha
        · exact (hne (Prod.ext ha (by omega))).elim
        · simp
      · simp [Finset.mem_antidiagonal, h]
    · rw [Finset.sum_eq_zero, neg_zero]
      intro ⟨a, b⟩ hab; rw [Finset.mem_antidiagonal] at hab; split_ifs <;> [omega; simp]
  have hR (P : Polynomial (MvPolynomial (ChartVar r s) R)) (m : ℕ) :
      (∑ p ∈ Finset.antidiagonal (k : ℕ), P.coeff p.1 *
        (if p.2 = m then (-1 : MvPolynomial (ChartVar r s) R) else 0)) = (-(P * Polynomial.X ^ m)).coeff k := by
    rw [← hL P m]
    exact Finset.sum_equiv (Equiv.prodComm ℕ ℕ) (by simp [Finset.mem_antidiagonal, add_comm])
      (fun ⟨a, b⟩ _ ↦ by simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]; by_cases hbm : b = m <;> simp [hbm])
  have hA {n : ℕ} := @pderiv_sum_coeff R _ r s n
  have hpc (v : ChartVar r s) (m : ℕ) :
      (MvPolynomial.pderiv v ((polyP₁ R r s).coeff m) =
        if ∃ i : Fin r, v = varA i ∧ m = (i : ℕ) then -1 else 0) ∧
      (MvPolynomial.pderiv v ((polyP₂ R r s).coeff m) =
        if ∃ j : Fin s, v = varC j ∧ m = (j : ℕ) then -1 else 0) ∧
      (MvPolynomial.pderiv v ((polyQ₁ R r s).coeff m) =
        if ∃ j : Fin s, v = varB j ∧ m = (j : ℕ) then 1 else 0) ∧
      (MvPolynomial.pderiv v ((polyQ₂ R r s).coeff m) =
        if ∃ i : Fin r, v = varD i ∧ m = (i : ℕ) then 1 else 0) :=
    ⟨by simp only [polyP₁, Polynomial.coeff_sub, map_sub, hp_const, zero_sub,
        hA v varA (fun _ _ h ↦ by simpa using h)]; split_ifs <;> simp,
     by simp only [polyP₂, Polynomial.coeff_sub, map_sub, hp_const, zero_sub,
        hA v varC (fun _ _ h ↦ by simpa using h)]; split_ifs <;> simp,
     hA v varB (fun _ _ h ↦ by simpa using h) m, hA v varD (fun _ _ h ↦ by simpa using h) m⟩
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩ <;> rw [hbase]
  · simp only [hpc, varA, varB, varC, varD, reduceCtorEq, Sum.inl.injEq,
      false_and, exists_false, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero, exists_eq_left']
    exact hL (polyP₂ R r s) i
  · simp only [hpc, varA, varB, varC, varD, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      false_and, exists_false, ↓reduceIte, mul_zero, add_zero, exists_eq_left']
    simpa [neg_ite, ← Finset.sum_neg_distrib] using hL (polyQ₂ R r s) j
  · simp only [hpc, varA, varB, varC, varD, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      false_and, exists_false, ↓reduceIte, zero_mul, mul_zero, zero_add, sub_zero, exists_eq_left']
    exact hR (polyP₁ R r s) j
  · simp only [hpc, varA, varB, varC, varD, reduceCtorEq, Sum.inr.injEq,
      false_and, exists_false, ↓reduceIte, zero_mul, mul_zero, zero_add, zero_sub, exists_eq_left']
    simpa [neg_ite, ← Finset.sum_neg_distrib] using hR (polyQ₁ R r s) i

lemma poly_monic_deg {K L : Type*} [CommRing K] [Field L]
    {r s : ℕ} (φ : MvPolynomial (ChartVar r s) K →+* L) :
    ((polyP₁ K r s).map φ).Monic ∧ ((polyP₁ K r s).map φ).natDegree = r ∧
    ((polyP₂ K r s).map φ).Monic ∧ ((polyP₂ K r s).map φ).natDegree = s ∧
    (∀ m ≥ s, ((polyQ₁ K r s).map φ).coeff m = 0) ∧
    (∀ m ≥ r, ((polyQ₂ K r s).map φ).coeff m = 0) := by
  have hmonic {n : ℕ} (f : Fin n → ChartVar r s) :
      (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (φ (MvPolynomial.X (f i))) *
        Polynomial.X ^ (i : ℕ)).Monic ∧
      (Polynomial.X ^ n - ∑ i : Fin n, Polynomial.C (φ (MvPolynomial.X (f i))) *
        Polynomial.X ^ (i : ℕ)).natDegree = n := by
    rcases n with _ | n'
    · simp
    · have hlt : (∑ i : Fin (n' + 1), Polynomial.C (φ (MvPolynomial.X (f i))) *
          Polynomial.X ^ (i : ℕ)).natDegree < n' + 1 :=
        (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)).trans_lt
          (Nat.lt_succ_self _)
      have hdeg : (∑ i : Fin (n' + 1), Polynomial.C (φ (MvPolynomial.X (f i))) *
          Polynomial.X ^ (i : ℕ)).degree < (Polynomial.X ^ (n' + 1) : Polynomial L).degree := by
        rw [Polynomial.degree_X_pow]
        exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr hlt)
      exact ⟨Polynomial.monic_X_pow_sub (by rwa [← Polynomial.degree_X_pow (R := L)]),
        by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simpa using hlt),
          Polynomial.natDegree_X_pow]⟩
  have hm_sum {n : ℕ} (f : Fin n → ChartVar r s) (m : ℕ) (hm : n ≤ m) :
      (∑ i : Fin n, Polynomial.C (φ (MvPolynomial.X (f i))) * Polynomial.X ^ (i : ℕ)).coeff m = 0 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; split_ifs <;> [omega; simp]
  simp only [polyP₁, polyP₂, polyQ₁, polyQ₂, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
  exact ⟨(hmonic varA).1, (hmonic varA).2, (hmonic varC).1, (hmonic varC).2,
    hm_sum varB, hm_sum varD⟩

private lemma det_ne_zero_of_isCoprime_aux {L : Type*} [Field L] {a b n : ℕ}
    (hn : n = a + b) (e : Fin n ≃ Fin a ⊕ Fin b)
    {P Q : Polynomial L} (hP : P.Monic) (hPdeg : P.natDegree = b)
    (hQdeg : ∀ m ≥ a, Q.coeff m = 0) (hcop : IsCoprime P Q)
    (M : Matrix (Fin n) (Fin n) L)
    (hM : ∀ k c, M k c = Sum.elim (fun j : Fin a ↦ -(P * Polynomial.X ^ (j : ℕ)).coeff k)
      (fun i : Fin b ↦ -(Q * Polynomial.X ^ (i : ℕ)).coeff k) (e c)) :
    M.det ≠ 0 := by
  by_contra hdet
  obtain ⟨u, hu0, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let u₁ : Fin a → L := fun j ↦ u (e.symm (.inl j))
  let u₂ : Fin b → L := fun i ↦ u (e.symm (.inr i))
  let A : Polynomial L := ∑ j : Fin a, Polynomial.C (u₁ j) * Polynomial.X ^ (j : ℕ)
  let B : Polynomial L := ∑ i : Fin b, Polynomial.C (u₂ i) * Polynomial.X ^ (i : ℕ)
  have hmul {d : ℕ} (R : Polynomial L) (w : Fin d → L) (m : ℕ) :
      (R * ∑ i : Fin d, Polynomial.C (w i) * Polynomial.X ^ (i : ℕ)).coeff m =
        ∑ i : Fin d, (R * Polynomial.X ^ (i : ℕ)).coeff m * w i := by
    simp only [Finset.mul_sum, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_assoc, mul_comm R _, mul_assoc, Polynomial.coeff_C_mul, mul_comm]
  have hcomb : P * A + Q * B = 0 := by
    ext m
    rw [Polynomial.coeff_zero, Polynomial.coeff_add, hmul, hmul]
    by_cases hm : m < n
    · have hk := congr_fun hMu ⟨m, hm⟩
      simp only [mulVec, dotProduct, Pi.zero_apply] at hk
      rw [← e.symm.sum_comp, Fintype.sum_sum_type] at hk
      simp only [hM, e.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, neg_mul,
        Finset.sum_neg_distrib] at hk
      dsimp [u₁, u₂]; linear_combination -hk
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro i _; rw [Polynomial.coeff_mul_X_pow']; split_ifs <;> [rw [hQdeg _ (by omega), zero_mul]; simp]
      · intro j _; rw [Polynomial.coeff_mul_X_pow']; split_ifs <;>
          [rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]; simp]
  have hdvd : P ∣ B := hcop.dvd_of_dvd_mul_left ⟨-A, by linear_combination hcomb⟩
  have hB0 : B = 0 := by
    by_cases hb : b = 0
    · subst hb; simp [B]
    · refine Polynomial.eq_zero_of_dvd_of_natDegree_lt hdvd (by rw [hPdeg]; exact
        (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun i _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_sub_one_of_lt i.isLt)).trans_lt (by omega))
  have hA0 : A = 0 := (mul_eq_zero.mp (by simpa [hB0] using hcomb)).resolve_left hP.ne_zero
  apply hu0; ext c
  rcases h_ec : e c with j | i
  · have hc : c = e.symm (.inl j) := by rw [← h_ec, e.symm_apply_apply]
    simpa [hc, A, u₁, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj] using congrArg (fun p : Polynomial L ↦ p.coeff (j : ℕ)) hA0
  · have hc : c = e.symm (.inr i) := by rw [← h_ec, e.symm_apply_apply]
    simpa [hc, B, u₂, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Fin.val_inj] using congrArg (fun p : Polynomial L ↦ p.coeff (i : ℕ)) hB0

/-- If `P₁` and `Q₁` are coprime in `L[T]`, then `jacDetRight` does not vanish at `v`. -/
theorem jacDetRight_ne_zero_of_isCoprime {K L : Type u} [Field K] [Field L] [Algebra K L]
    {r s : ℕ} (v : ChartVar r s → L)
    (hcop : IsCoprime ((polyP₁ K r s).map (MvPolynomial.aeval v).toRingHom)
      ((polyQ₁ K r s).map (MvPolynomial.aeval v).toRingHom)) :
    MvPolynomial.aeval v (jacDetRight K r s) ≠ 0 := by
  set φ := (MvPolynomial.aeval (R := K) v).toRingHom
  have hdeg := poly_monic_deg φ
  rw [jacDetRight, AlgHom.map_det]
  refine det_ne_zero_of_isCoprime_aux (add_comm r s)
    ((finCongr (add_comm r s)).trans finSumFinEquiv.symm) hdeg.1 hdeg.2.1 hdeg.2.2.2.2.1 hcop _
    fun k c ↦ ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
    Function.comp_apply, Equiv.trans_apply]
  rcases finSumFinEquiv.symm (finCongr (add_comm r s) c) with j | i <;>
  · simp [dpJacobianMatrix, Sum.elim_inl, Sum.elim_inr, (pderiv_chartRelation _ k).2.2]
    change φ _ = _
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

/-- If `P₂` and `Q₂` are coprime in `L[T]`, then `jacDetLeft` does not vanish at `v`. -/
theorem jacDetLeft_ne_zero_of_isCoprime {K L : Type u} [Field K] [Field L] [Algebra K L]
    {r s : ℕ} (v : ChartVar r s → L)
    (hcop : IsCoprime ((polyP₂ K r s).map (MvPolynomial.aeval v).toRingHom)
      ((polyQ₂ K r s).map (MvPolynomial.aeval v).toRingHom)) :
    MvPolynomial.aeval v (jacDetLeft K r s) ≠ 0 := by
  set φ := (MvPolynomial.aeval (R := K) v).toRingHom
  have hdeg := poly_monic_deg φ
  rw [jacDetLeft, AlgHom.map_det]
  refine det_ne_zero_of_isCoprime_aux rfl finSumFinEquiv.symm
    hdeg.2.2.1 hdeg.2.2.2.1 hdeg.2.2.2.2.2 hcop _ fun k c ↦ ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
    Function.comp_apply]
  rcases finSumFinEquiv.symm c with i | j <;>
  · simp [dpJacobianMatrix, Sum.elim_inl, Sum.elim_inr, (pderiv_chartRelation _ k).1,
      (pderiv_chartRelation _ k).2.1]
    change φ _ = _
    rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]

lemma isStandardSmooth_localizationAway_minor {K : Type u} [Field K]
    {E : Polynomial K} {r s : ℕ} (τ : Fin (r + s) → ChartVar r s)
    (hτ : Function.Injective τ) :
    Algebra.IsStandardSmoothOfRelativeDimension (r + s) K (Localization.Away
      (Ideal.Quotient.mk (chartIdeal E r s) ((dpJacobianMatrix K r s).submatrix id τ).det)) := by
  let P : Algebra.PreSubmersivePresentation K (DPChartRing E r s) (ChartVar r s) (Fin (r + s)) :=
    { dpChartPresentation E r s with map := τ, map_inj := hτ }
  have hp_eq (k : Fin (r + s)) (v : ChartVar r s) :
      MvPolynomial.pderiv v (chartRelation E r s k) =
        MvPolynomial.pderiv v (chartRelation (Polynomial.X ^ (r + s) : Polynomial K) r s k) := by
    rcases v with (i | j) | (j | i) <;> simp [pderiv_chartRelation]
  have hmat : P.jacobiMatrix = ((dpJacobianMatrix K r s).submatrix id τ)ᵀ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, Matrix.transpose_apply,
      Matrix.submatrix_apply, id_eq]
    exact hp_eq j (τ i)
  have hjac : P.jacobian = Ideal.Quotient.mk (chartIdeal E r s)
      ((dpJacobianMatrix K r s).submatrix id τ).det := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, hmat, Matrix.det_transpose,
      P.algebraMap_eq]
    have hmk : MvPolynomial.aeval (fun v : ChartVar r s ↦
        Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)) =
        Ideal.Quotient.mkₐ K (chartIdeal E r s) := by ext v; simp
    change (MvPolynomial.aeval fun v : ChartVar r s ↦
      Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)) _ = _
    rw [hmk]; rfl
  have hdim : P.dimension = r + s := by
    change Nat.card (ChartVar r s) - Nat.card (Fin (r + s)) = r + s
    simp; omega
  rw (occs := .pos [1]) [← hdim]
  let : IsLocalization.Away P.jacobian (Localization.Away (Ideal.Quotient.mk (chartIdeal E r s)
      ((dpJacobianMatrix K r s).submatrix id τ).det)) := by
    rw [hjac]; infer_instance
  exact P.isStandardSmoothOfRelativeDimension_localizationAway _

/-- Inverting `jacDetRight` in `DPChartRing E r s` yields a standard smooth `K`-algebra of
relative dimension `r + s`. -/
theorem isStandardSmooth_localizationAway_jacDetRight {K : Type u} [Field K]
    {E : Polynomial K} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    Algebra.IsStandardSmoothOfRelativeDimension (r + s) K
      (Localization.Away (Ideal.Quotient.mk (chartIdeal E r s) (jacDetRight K r s))) := by
  have _ := hE; have _ := hdeg
  exact isStandardSmooth_localizationAway_minor
    (Sum.elim varC varD ∘ finSumFinEquiv.symm ∘ finCongr (add_comm r s)) <|
    (Sum.elim_injective.2 ⟨fun _ _ h ↦ by simpa using h, fun _ _ h ↦ by simpa using h,
      fun _ _ h ↦ by simp at h⟩).comp (finSumFinEquiv.symm.injective.comp (finCongr _).injective)

/-- Inverting `jacDetLeft` in `DPChartRing E r s` yields a standard smooth `K`-algebra of
relative dimension `r + s`. -/
theorem isStandardSmooth_localizationAway_jacDetLeft {K : Type u} [Field K]
    {E : Polynomial K} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    Algebra.IsStandardSmoothOfRelativeDimension (r + s) K
      (Localization.Away (Ideal.Quotient.mk (chartIdeal E r s) (jacDetLeft K r s))) := by
  have _ := hE; have _ := hdeg
  exact isStandardSmooth_localizationAway_minor (Sum.elim varA varB ∘ finSumFinEquiv.symm) <|
    (Sum.elim_injective.2 ⟨fun _ _ h ↦ by simpa using h, fun _ _ h ↦ by simpa using h,
      fun _ _ h ↦ by simp at h⟩).comp finSumFinEquiv.symm.injective

end Lib.HilbertModularForms.Geometry.DelignePappas
