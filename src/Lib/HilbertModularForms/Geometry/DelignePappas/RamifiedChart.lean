module

public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Monad

/-!
# Ramified Affine Chart Algebra `DPChartRing E r s`

Constructs the explicit affine chart algebra `DPChartRing E r s` for a monic polynomial
`E : Polynomial R` of degree `e = r + s` (Deligne–Pappas, *Compositio Math.* **90**, 1994, §4.4),
its canonical finite presentation `dpChartPresentation`, the polynomial-factorization point
characterization `chartHom_iff_polyEq`, and arbitrary base change compatibility
`exists_algEquiv_dpChartRing_baseChange`.
-/

@[expose] public section

noncomputable section

open TensorProduct MvPolynomial Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- The `2 * (r + s)` coordinate variables of the `(r, s)`-chart:
`varA : Fin r`, `varC : Fin s`, `varB : Fin s`, `varD : Fin r`. -/
abbrev ChartVar (r s : ℕ) : Type :=
  (Fin r ⊕ Fin s) ⊕ (Fin s ⊕ Fin r)

/-- Coefficient `a_i` of `P₁(T) = T^r - ∑ a_i T^i`. -/
abbrev varA {r s : ℕ} (i : Fin r) : ChartVar r s := Sum.inl (Sum.inl i)

/-- Coefficient `c_j` of `P₂(T) = T^s - ∑ c_j T^j`. -/
abbrev varC {r s : ℕ} (j : Fin s) : ChartVar r s := Sum.inl (Sum.inr j)

/-- Coefficient `b_j` of `Q₁(T) = ∑ b_j T^j`. -/
abbrev varB {r s : ℕ} (j : Fin s) : ChartVar r s := Sum.inr (Sum.inl j)

/-- Coefficient `d_i` of `Q₂(T) = ∑ d_i T^i`. -/
abbrev varD {r s : ℕ} (i : Fin r) : ChartVar r s := Sum.inr (Sum.inr i)

/-- Universal monic polynomial `P₁(T) = T^r - ∑_{i < r} a_i T^i`. -/
def polyP₁ (R : Type u) [CommRing R] (r s : ℕ) :
    Polynomial (MvPolynomial (ChartVar r s) R) :=
  Polynomial.X ^ r - ∑ i : Fin r, Polynomial.C (MvPolynomial.X (varA i)) * Polynomial.X ^ (i : ℕ)

/-- Universal monic polynomial `P₂(T) = T^s - ∑_{j < s} c_j T^j`. -/
def polyP₂ (R : Type u) [CommRing R] (r s : ℕ) :
    Polynomial (MvPolynomial (ChartVar r s) R) :=
  Polynomial.X ^ s - ∑ j : Fin s, Polynomial.C (MvPolynomial.X (varC j)) * Polynomial.X ^ (j : ℕ)

/-- Universal polynomial `Q₁(T) = ∑_{j < s} b_j T^j` of degree `< s`. -/
def polyQ₁ (R : Type u) [CommRing R] (r s : ℕ) :
    Polynomial (MvPolynomial (ChartVar r s) R) :=
  ∑ j : Fin s, Polynomial.C (MvPolynomial.X (varB j)) * Polynomial.X ^ (j : ℕ)

/-- Universal polynomial `Q₂(T) = ∑_{i < r} d_i T^i` of degree `< r`. -/
def polyQ₂ (R : Type u) [CommRing R] (r s : ℕ) :
    Polynomial (MvPolynomial (ChartVar r s) R) :=
  ∑ i : Fin r, Polynomial.C (MvPolynomial.X (varD i)) * Polynomial.X ^ (i : ℕ)

/-- The relation polynomial `P₁(T) P₂(T) - Q₁(T) Q₂(T) - E(T)`. -/
def chartRelPoly {R : Type u} [CommRing R] (E : Polynomial R) (r s : ℕ) :
    Polynomial (MvPolynomial (ChartVar r s) R) :=
  polyP₁ R r s * polyP₂ R r s - polyQ₁ R r s * polyQ₂ R r s - E.map MvPolynomial.C

/-- The `k`-th defining equation `[T^k](P₁ P₂ - Q₁ Q₂ - E)` for `k < r + s`. -/
def chartRelation {R : Type u} [CommRing R] (E : Polynomial R) (r s : ℕ) (k : Fin (r + s)) :
    MvPolynomial (ChartVar r s) R :=
  (chartRelPoly E r s).coeff (k : ℕ)

/-- The defining ideal `(f_0, …, f_{r+s-1})` in `R[a, c, b, d]`. -/
def chartIdeal {R : Type u} [CommRing R] (E : Polynomial R) (r s : ℕ) :
    Ideal (MvPolynomial (ChartVar r s) R) :=
  Ideal.span (Set.range (chartRelation E r s))

/-- The coordinate ring `DPChartRing E r s` of the `(r, s)`-chart of the Deligne–Pappas local
model for `E(T)`. -/
abbrev DPChartRing {R : Type u} [CommRing R] (E : Polynomial R) (r s : ℕ) : Type u :=
  MvPolynomial (ChartVar r s) R ⧸ chartIdeal E r s

/-- The canonical finite presentation of `DPChartRing E r s` with `2 * (r + s)` generators and
`r + s` relations. -/
def dpChartPresentation {R : Type u} [CommRing R] (E : Polynomial R) (r s : ℕ) :
    Algebra.Presentation R (DPChartRing E r s) (ChartVar r s) (Fin (r + s)) where
  val v := Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)
  σ' x := Quotient.out x
  aeval_val_σ' x := by
    have hmk : MvPolynomial.aeval (fun v : ChartVar r s ↦
        Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)) =
        Ideal.Quotient.mkₐ R (chartIdeal E r s) := by
      ext v; simp
    rw [hmk]
    exact Quotient.out_eq x
  relation := chartRelation E r s
  span_range_relation_eq_ker := by
    have hmk : MvPolynomial.aeval (fun v : ChartVar r s ↦
        Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)) =
        Ideal.Quotient.mkₐ R (chartIdeal E r s) := by
      ext v; simp
    change chartIdeal E r s = RingHom.ker (MvPolynomial.aeval (fun v : ChartVar r s ↦
      Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v))).toRingHom
    rw [hmk]
    exact (Ideal.mk_ker (I := chartIdeal E r s)).symm

/-- A point `φ : DPChartRing E r s →ₐ[R] B` corresponds to polynomials `(P₁, P₂, Q₁, Q₂)` over `B`
with `P₁` monic of degree `r`, `P₂` monic of degree `s`, `deg Q₁ < s`, `deg Q₂ < r`, satisfying
`P₁ * P₂ - Q₁ * Q₂ = E.map (algebraMap R B)`. -/
theorem chartHom_iff_polyEq {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    {E : Polynomial R} {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (v : ChartVar r s → B) :
    (∀ k : Fin (r + s), MvPolynomial.aeval v (chartRelation E r s k) = 0) ↔
      (polyP₁ R r s).map (MvPolynomial.aeval v).toRingHom *
          (polyP₂ R r s).map (MvPolynomial.aeval v).toRingHom -
        (polyQ₁ R r s).map (MvPolynomial.aeval v).toRingHom *
          (polyQ₂ R r s).map (MvPolynomial.aeval v).toRingHom =
        E.map (algebraMap R B) := by
  let f : MvPolynomial (ChartVar r s) R →+* B := (MvPolynomial.aeval v).toRingHom
  have hfc : f.comp MvPolynomial.C = algebraMap R B :=
    RingHom.ext fun x ↦ MvPolynomial.aeval_C v x
  let P₁' := (polyP₁ R r s).map f
  let P₂' := (polyP₂ R r s).map f
  let Q₁' := (polyQ₁ R r s).map f
  let Q₂' := (polyQ₂ R r s).map f
  let E' := E.map (algebraMap R B)
  have hΔ : (chartRelPoly E r s).map f = P₁' * P₂' - Q₁' * Q₂' - E' := by
    simp [chartRelPoly, P₁', P₂', Q₁', Q₂', E', Polynomial.map_map, hfc]
  have hrel (k : Fin (r + s)) :
      MvPolynomial.aeval v (chartRelation E r s k) = (P₁' * P₂' - Q₁' * Q₂' - E').coeff k := by
    simp [chartRelation, ← hΔ, f, Polynomial.coeff_map]
  simp_rw [hrel]
  rw [← sub_eq_zero (b := E')]
  refine ⟨fun h ↦ ?_, fun h k ↦ by rw [h, Polynomial.coeff_zero]⟩
  ext n
  rw [Polynomial.coeff_zero]
  by_cases hn : n < r + s
  · exact h ⟨n, hn⟩
  have hp1_r : P₁'.coeff r = 1 := by
    simp [P₁', polyP₁]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [i.isLt.ne']
  have hp1_gt {m : ℕ} (hm : r < m) : P₁'.coeff m = 0 := by
    simp [P₁', polyP₁, hm.ne']
    exact Finset.sum_eq_zero fun i _ ↦ by simp [(i.isLt.trans hm).ne']
  have hp2_s : P₂'.coeff s = 1 := by
    simp [P₂', polyP₂]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [j.isLt.ne']
  have hp2_gt {m : ℕ} (hm : s < m) : P₂'.coeff m = 0 := by
    simp [P₂', polyP₂, hm.ne']
    exact Finset.sum_eq_zero fun j _ ↦ by simp [(j.isLt.trans hm).ne']
  have hq1_ge {m : ℕ} (hm : s ≤ m) : Q₁'.coeff m = 0 := by
    simp [Q₁', polyQ₁]
    exact Finset.sum_eq_zero fun j _ ↦ by simp [(j.isLt.trans_le hm).ne']
  have hq2_ge {m : ℕ} (hm : r ≤ m) : Q₂'.coeff m = 0 := by
    simp [Q₂', polyQ₂]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [(i.isLt.trans_le hm).ne']
  have hq_mul {m : ℕ} (hm : r + s ≤ m) : (Q₁' * Q₂').coeff m = 0 := by
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    by_cases hs : s ≤ p.1
    · simp [hq1_ge hs]
    · simp [hq2_ge (by omega : r ≤ p.2)]
  simp only [Polynomial.coeff_sub]
  rcases eq_or_lt_of_le (not_lt.mp hn) with rfl | hgt
  · have hmul : (P₁' * P₂').coeff (r + s) = 1 := by
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (r, s)]
      · simp [hp1_r, hp2_s]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        by_cases hr : r < p.1
        · simp [hp1_gt hr]
        · have hs : s < p.2 := by
            rcases lt_or_eq_of_le (not_lt.mp hr) with hlt | heq
            · omega
            · exfalso; exact hne (Prod.ext heq (by omega))
          simp [hp2_gt hs]
      · simp
    have hEc : E'.coeff (r + s) = 1 := by
      simp [E', Polynomial.coeff_map, ← hdeg, hE.coeff_natDegree]
    rw [hmul, hq_mul le_rfl, hEc]; ring
  · have hmul : (P₁' * P₂').coeff n = 0 := by
      rw [Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hr : r < p.1
      · simp [hp1_gt hr]
      · simp [hp2_gt (by omega : s < p.2)]
    have hEc : E'.coeff n = 0 := by
      rw [Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt),
        map_zero]
    rw [hmul, hq_mul hgt.le, hEc]; ring

/-- Compatibility of `DPChartRing E r s` with arbitrary base change `R → R'`. -/
theorem exists_algEquiv_dpChartRing_baseChange {R R' : Type u} [CommRing R] [CommRing R']
    [Algebra R R'] (E : Polynomial R) (r s : ℕ) :
    Nonempty ((R' ⊗[R] DPChartRing E r s) ≃ₐ[R']
      DPChartRing (E.map (algebraMap R R')) r s) := by
  let E' := E.map (algebraMap R R')
  let m : MvPolynomial (ChartVar r s) R →ₐ[R] MvPolynomial (ChartVar r s) R' :=
    MvPolynomial.mapAlgHom (Algebra.ofId R R')
  have hm_poly : (chartRelPoly E r s).map m.toRingHom = chartRelPoly E' r s := by
    have hmc : m.toRingHom.comp MvPolynomial.C = MvPolynomial.C.comp (algebraMap R R') := by
      ext x; simp [m]
    simp only [chartRelPoly, polyP₁, polyP₂, polyQ₁, polyQ₂, E', Polynomial.map_sub,
      Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
      Polynomial.map_C, Polynomial.map_map, hmc]
    simp [m]
  have hm_rel (k : Fin (r + s)) : m (chartRelation E r s k) = chartRelation E' r s k := by
    simp [chartRelation, ← hm_poly, Polynomial.coeff_map]
  let φ : DPChartRing E r s →ₐ[R] DPChartRing E' r s :=
    Ideal.Quotient.liftₐ (chartIdeal E r s)
      (((Ideal.Quotient.mkₐ R' (chartIdeal E' r s)).restrictScalars R).comp m) fun a ha ↦ by
        change a ∈ RingHom.ker _
        refine Ideal.span_le.mpr ?_ ha
        rintro _ ⟨k, rfl⟩
        show Ideal.Quotient.mk (chartIdeal E' r s) (m (chartRelation E r s k)) = 0
        rw [hm_rel k, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.subset_span ⟨k, rfl⟩
  let toFun : R' ⊗[R] DPChartRing E r s →ₐ[R'] DPChartRing E' r s :=
    Algebra.TensorProduct.lift (Algebra.ofId R' _) φ fun _ _ ↦ Commute.all _ _
  let g : ChartVar r s → R' ⊗[R] DPChartRing E r s := fun v ↦
    (1 : R') ⊗ₜ[R] Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)
  have hg_map (p : MvPolynomial (ChartVar r s) R) :
      MvPolynomial.aeval g (m p) =
        (1 : R') ⊗ₜ[R] Ideal.Quotient.mk (chartIdeal E r s) p := by
    change (MvPolynomial.aeval g).restrictScalars R (m p) =
      Algebra.TensorProduct.includeRight (Ideal.Quotient.mkₐ R (chartIdeal E r s) p)
    have hcomp : ((MvPolynomial.aeval g).restrictScalars R).comp m =
        (Algebra.TensorProduct.includeRight.restrictScalars R).comp
          (Ideal.Quotient.mkₐ R (chartIdeal E r s)) := by
      ext v; simp [g, m]
    exact DFunLike.congr_fun hcomp p
  let invFun : DPChartRing E' r s →ₐ[R'] R' ⊗[R] DPChartRing E r s :=
    Ideal.Quotient.liftₐ (chartIdeal E' r s) (MvPolynomial.aeval g) fun a ha ↦ by
      change a ∈ RingHom.ker _
      refine Ideal.span_le.mpr ?_ ha
      rintro _ ⟨k, rfl⟩
      change MvPolynomial.aeval g (chartRelation E' r s k) = 0
      rw [← hm_rel k, hg_map]
      have hk : Ideal.Quotient.mk (chartIdeal E r s) (chartRelation E r s k) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
      simp [hk]
  refine ⟨AlgEquiv.ofAlgHom toFun invFun ?_ ?_⟩
  · refine Ideal.Quotient.algHom_ext R' (MvPolynomial.algHom_ext fun v ↦ ?_)
    have h1 (p : MvPolynomial (ChartVar r s) R') :
        invFun (Ideal.Quotient.mk (chartIdeal E' r s) p) = MvPolynomial.aeval g p := rfl
    have h2 (p : MvPolynomial (ChartVar r s) R) :
        φ (Ideal.Quotient.mk (chartIdeal E r s) p) =
          Ideal.Quotient.mk (chartIdeal E' r s) (m p) := rfl
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk]
    erw [h1 (MvPolynomial.X v)]
    simp only [MvPolynomial.aeval_X, g, toFun, Algebra.TensorProduct.lift_tmul, map_one]
    erw [h2 (MvPolynomial.X v)]
    simp only [m, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_X, one_mul]
    rfl
  · refine Algebra.TensorProduct.ext (by ext) ?_
    refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun v ↦ ?_)
    have h1 (p : MvPolynomial (ChartVar r s) R') :
        invFun (Ideal.Quotient.mk (chartIdeal E' r s) p) = MvPolynomial.aeval g p := rfl
    have h2 (p : MvPolynomial (ChartVar r s) R) :
        φ (Ideal.Quotient.mk (chartIdeal E r s) p) =
          Ideal.Quotient.mk (chartIdeal E' r s) (m p) := rfl
    have h3 (x : DPChartRing E r s) : toFun ((1 : R') ⊗ₜ[R] x) = φ x := by simp [toFun]
    change invFun (toFun ((1 : R') ⊗ₜ[R] Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v))) =
      (1 : R') ⊗ₜ[R] Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X v)
    rw [h3, h2, h1]
    simp [m, g]

end Lib.HilbertModularForms.Geometry.DelignePappas
