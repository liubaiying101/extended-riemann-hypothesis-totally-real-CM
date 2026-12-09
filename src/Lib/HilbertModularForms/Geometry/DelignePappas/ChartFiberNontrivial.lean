module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Nontriviality and Algebraic Divisor Helpers for `DPChartRing` over Fields

Proves `nontrivial_dpChartRing_field` (by factoring `E` over `AlgebraicClosure K`) and
`isAlgebraic_coeff_of_dvd_map` (coefficients of any monic divisor of `E` in `L[X]` are algebraic
over `K`), supplying the base lemmas for `ChartFiberDim`.
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

lemma monic_natDegree_prod_X_sub_C {L : Type*} [Field L] (l : List L) :
    (l.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod.Monic ∧
      (l.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod.natDegree = l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hm : (Polynomial.X - Polynomial.C a).Monic := monic_X_sub_C a
    refine ⟨hm.mul ih.1, ?_⟩
    rw [List.map_cons, List.prod_cons, hm.natDegree_mul ih.1, natDegree_X_sub_C, ih.2,
      List.length_cons, add_comm]

lemma map_polyP₁_eq {R L : Type*} [CommRing R] [Field L] [Algebra R L] {r s : ℕ}
    (v : ChartVar r s → L) (P : L[X]) (hPm : P.Monic) (hPd : P.natDegree = r)
    (hv : ∀ i, v (varA i) = -(P.coeff i)) :
    (polyP₁ R r s).map (MvPolynomial.aeval v).toRingHom = P := by
  simp only [polyP₁, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, hv, Polynomial.C_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ,
    Polynomial.coeff_natDegree, hPm.leadingCoeff, Polynomial.C_1, one_mul, hPd, add_comm,
    ← Fin.sum_univ_eq_sum_range]

lemma map_polyP₂_eq {R L : Type*} [CommRing R] [Field L] [Algebra R L] {r s : ℕ}
    (v : ChartVar r s → L) (P : L[X]) (hPm : P.Monic) (hPd : P.natDegree = s)
    (hv : ∀ j, v (varC j) = -(P.coeff j)) :
    (polyP₂ R r s).map (MvPolynomial.aeval v).toRingHom = P := by
  simp only [polyP₂, Polynomial.map_sub, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.aeval_X, hv, Polynomial.C_neg, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow P, Finset.sum_range_succ,
    Polynomial.coeff_natDegree, hPm.leadingCoeff, Polynomial.C_1, one_mul, hPd, add_comm,
    ← Fin.sum_univ_eq_sum_range]

/-- Over any field `K` and any monic polynomial `E ∈ K[T]` of degree `r + s`, the chart ring
`DPChartRing E r s` is nontrivial. -/
theorem nontrivial_dpChartRing_field {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    Nontrivial (DPChartRing E r s) := by
  classical
  let L := AlgebraicClosure K
  let EL := E.map (algebraMap K L)
  have hELm : EL.Monic := hE.map (algebraMap K L)
  have hsp : EL.Splits := IsAlgClosed.splits EL
  let l : List L := EL.roots.toList
  have hlen : l.length = r + s := by
    simpa [l] using (splits_iff_card_roots.mp hsp).trans
      (by rw [Polynomial.natDegree_map_eq_of_injective (algebraMap K L).injective, hdeg])
  let P₁ := ((l.take r).map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  let P₂ := ((l.drop r).map (fun a ↦ Polynomial.X - Polynomial.C a)).prod
  obtain ⟨hP₁m, hP₁d⟩ := monic_natDegree_prod_X_sub_C (l.take r)
  obtain ⟨hP₂m, hP₂d⟩ := monic_natDegree_prod_X_sub_C (l.drop r)
  rw [List.length_take, hlen, min_eq_left (Nat.le_add_right r s)] at hP₁d
  rw [List.length_drop, hlen, Nat.add_sub_cancel_left] at hP₂d
  have hprod : P₁ * P₂ = EL := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop,
      show (l.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        (EL.roots.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod by
        rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]]
    have hsplit := hsp.eq_prod_roots
    rwa [hELm.leadingCoeff, Polynomial.C_1, one_mul, eq_comm] at hsplit
  let v : ChartVar r s → L
    | Sum.inl (Sum.inl i) => -(P₁.coeff i)
    | Sum.inl (Sum.inr j) => -(P₂.coeff j)
    | Sum.inr _ => 0
  have hv : ∀ k : Fin (r + s), MvPolynomial.aeval v (chartRelation E r s k) = 0 := by
    refine (chartHom_iff_polyEq hE hdeg v).mpr ?_
    rw [map_polyP₁_eq v P₁ hP₁m hP₁d (fun _ ↦ rfl), map_polyP₂_eq v P₂ hP₂m hP₂d (fun _ ↦ rfl)]
    have hq1 : (polyQ₁ K r s).map (MvPolynomial.aeval v).toRingHom = 0 := by
      simp [polyQ₁, Polynomial.map_sum, v]
    have hq2 : (polyQ₂ K r s).map (MvPolynomial.aeval v).toRingHom = 0 := by
      simp [polyQ₂, Polynomial.map_sum, v]
    rw [hq1, hq2, mul_zero, sub_zero, hprod]
  exact (Ideal.Quotient.lift (chartIdeal E r s) (MvPolynomial.aeval v).toRingHom fun _ hx ↦
    RingHom.mem_ker.mp (Ideal.span_le.mpr (Set.range_subset_iff.mpr hv) hx)).domain_nontrivial

lemma coeff_prod_X_sub_C_mem {K M : Type*} [Field K] [Field M] [Algebra K M]
    (l : List M) (hl : ∀ a ∈ l, a ∈ integralClosure K M) (i : ℕ) :
    (l.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod.coeff i ∈ integralClosure K M := by
  induction l generalizing i with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Polynomial.coeff_one]
    split_ifs <;> simp [zero_mem, one_mem]
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have ha := hl a List.mem_cons_self
    have ht : ∀ b ∈ t, b ∈ integralClosure K M := fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)
    refine (integralClosure K M).sub_mem ?_ ((integralClosure K M).mul_mem ha (ih ht i))
    cases i with
    | zero => simp [zero_mem]
    | succ j => simpa [Polynomial.coeff_X_mul] using ih ht j

lemma isAlgebraic_coeff_of_dvd_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    {E : K[X]} (hE : E ≠ 0) {D : L[X]} (hDm : D.Monic) (hdvd : D ∣ E.map (algebraMap K L)) :
    ∀ i, IsAlgebraic K (D.coeff i) := by
  classical
  let M := AlgebraicClosure L
  let DM := D.map (algebraMap L M)
  have hDmM : DM.Monic := hDm.map (algebraMap L M)
  have hsp : DM.Splits := IsAlgClosed.splits DM
  have hdivM : DM ∣ E.map (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K L M, ← Polynomial.map_map]
    exact Polynomial.map_dvd (algebraMap L M) hdvd
  have hroot : ∀ a ∈ DM.roots.toList, a ∈ integralClosure K M := fun a ha ↦ by
    have ha0 : DM.IsRoot a := (Polynomial.mem_roots hDmM.ne_zero).mp (Multiset.mem_toList.mp ha)
    have haE : Polynomial.aeval a E = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact Polynomial.dvd_iff_isRoot.mp (dvd_trans (Polynomial.dvd_iff_isRoot.mpr ha0) hdivM)
    exact isAlgebraic_iff_isIntegral.mp ⟨E, hE, haE⟩
  have hDM : DM = (DM.roots.toList.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod := by
    rw [show (DM.roots.toList.map (fun a ↦ Polynomial.X - Polynomial.C a)).prod =
        (DM.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]]
    have hsplit := hsp.eq_prod_roots
    rwa [hDmM.leadingCoeff, Polynomial.C_1, one_mul] at hsplit
  intro i
  have hint : IsIntegral K (algebraMap L M (D.coeff i)) := by
    rw [← Polynomial.coeff_map, show D.map (algebraMap L M) = DM from rfl, hDM]
    exact coeff_prod_X_sub_C_mem DM.roots.toList hroot i
  exact isAlgebraic_iff_isIntegral.mpr
    ((isIntegral_algHom_iff (IsScalarTower.toAlgHom K L M) (algebraMap L M).injective).mp hint)

end Lib.HilbertModularForms.Geometry.DelignePappas
