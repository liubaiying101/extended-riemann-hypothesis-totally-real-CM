module

public import Lib.HilbertModularForms.Geometry.Compactification.SheetedCoverLagrange
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import Lib.HilbertModularForms.Silliman.Rationality.DiscriminantPoly
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertModularForms.Geometry.Engine.RMComponentGAGAHelpers
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Unconditional `SheetedCoverData` Construction from Monic Minimal Polynomials

Constructs `SheetedCoverData g e` directly from:
- a monic separable minimal polynomial `R : (MvPolynomial (Fin g) ℂ)[X]` of degree `e ≥ 1`,
- its Newton–Vandermonde discriminant `Δ = monicDiscriminant R e` (`DiscriminantPoly`),
- a bad-locus clearing polynomial `B_bad ≠ 0`,
- an algebraic dependence polynomial `Q ≠ 0` (`1 ≤ Q.natDegree`) on the meromorphic weight-`0`
  quotient `u = (f · h) / f₀^r`, and
- local holomorphic sheet parametrizations `τ' : W → ℍ^F` over `ℂ^g \ V(Δ · B_bad)`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section AlgebraicDependenceEval

variable {F : Type} [Field F] [NumberField F]

/-- If `x_k = f_basis k / f₀` are algebraically independent over `ℂ` and `Q(x; u) = 0` with
`Q ≠ 0`, then `1 ≤ Q.natDegree`. -/
theorem one_le_natDegree_of_algDep_of_algIndep
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hx_indep :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {u : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      FractionRing (HolomorphicHalfSpaceRing F)}
    {Q : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X]}
    (hQ : Q ≠ 0)
    (hQ_eval :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Q.eval₂ (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)) u = 0) :
    1 ≤ Q.natDegree := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  by_contra hlt
  have hdeg0 : Q.natDegree = 0 := by omega
  have hQeq : Q = Polynomial.C (Q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : Q.coeff 0 ≠ 0 := fun h0 ↦ hQ (by rw [hQeq, h0, map_zero])
  rw [hQeq, Polynomial.eval₂_C] at hQ_eval
  exact hc0 (hx_indep (hQ_eval.trans (map_zero _).symm))

private lemma ringHom_map_sum {R S ι : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (s : Finset ι) (g : ι → R) : f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := map_sum f g s

/-- Clearing denominators of `P(f_basis / f₀)`: a holomorphic `num` with
`num = P(f_basis / f₀) * f₀^D` in the fraction field and pointwise on `f₀ ≠ 0`. -/
lemma mvPoly_clear_denom_eval_halfSpace {g : ℕ}
    (P : MvPolynomial (Fin g) ℂ) (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin g → HolomorphicHalfSpaceRing F) (hf₀ : f₀ ≠ 0) (D : ℕ) (hD : P.totalDegree ≤ D) :
    letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
    ∃ num : HolomorphicHalfSpaceRing F,
      algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F)) num =
        MvPolynomial.eval₂Hom (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
          (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
            algebraMap (HolomorphicHalfSpaceRing F) _ f₀) P *
        algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ D) ∧
      ∀ (τ : HilbertHalfSpace F) (x : Fin g → ℂ), f₀.1 τ ≠ 0 →
        (∀ k, (f_basis k).1 τ = x k * f₀.1 τ) → num.1 τ = MvPolynomial.eval x P * (f₀.1 τ) ^ D := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let K := FractionRing (HolomorphicHalfSpaceRing F); let ι := algebraMap (HolomorphicHalfSpaceRing F) K
  have hf₀K : ι f₀ ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ K)).mpr hf₀
  let φ := MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ ι (f_basis k) / ι f₀)
  let term (d : Fin g →₀ ℕ) : HolomorphicHalfSpaceRing F :=
    P.coeff d • ((∏ k : Fin g, f_basis k ^ d k) * f₀ ^ (D - d.sum fun _ n ↦ n))
  refine ⟨∑ d ∈ P.support, term d, ?_, ?_⟩
  · change ι (∑ d ∈ P.support, term d) = φ P * ι (f₀ ^ D)
    rw [ringHom_map_sum ι]
    conv_rhs => rw [MvPolynomial.as_sum P, ringHom_map_sum φ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d.sum fun _ n ↦ n) ≤ D := (MvPolynomial.le_totalDegree hd).trans hD
    have hmon : φ (MvPolynomial.monomial d (P.coeff d)) =
        algebraMap ℂ K (P.coeff d) * ∏ k : Fin g, (ι (f_basis k) / ι f₀) ^ d k := by
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod,
        map_prod]
      congr 1
      dsimp only [φ]
      simp_rw [map_pow, MvPolynomial.eval₂Hom_X']
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      have hk0 : d k = 0 := Finsupp.notMem_support_iff.mp hk
      simp [hk0]
    rw [hmon, map_pow]
    have hsplit : (ι f₀) ^ D = (∏ k : Fin g, (ι f₀) ^ d k) * (ι f₀) ^ (D - d.sum fun _ n ↦ n) := by
      rw [Finset.prod_pow_eq_pow_sum, ← pow_add,
        show ∑ k : Fin g, d k = d.sum fun _ n ↦ n from by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)],
        Nat.add_sub_cancel' hd_le]
    have hprod : (∏ k : Fin g, (ι (f_basis k) / ι f₀) ^ d k) * (∏ k : Fin g, (ι f₀) ^ d k) =
        ι (∏ k : Fin g, f_basis k ^ d k) := by
      rw [← Finset.prod_mul_distrib, map_prod]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hf₀K), map_pow]
    dsimp only [term]
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, hsplit]
    have halg : ι (algebraMap ℂ (HolomorphicHalfSpaceRing F) (P.coeff d)) =
        algebraMap ℂ K (P.coeff d) :=
      (IsScalarTower.algebraMap_apply ℂ (HolomorphicHalfSpaceRing F) K (P.coeff d)).symm
    rw [halg]
    calc algebraMap ℂ K (P.coeff d) * (ι (∏ k : Fin g, f_basis k ^ d k) * ι f₀ ^ (D - d.sum fun _ n ↦ n))
        = algebraMap ℂ K (P.coeff d) * ((∏ k : Fin g, (ι (f_basis k) / ι f₀) ^ d k) *
            (∏ k : Fin g, (ι f₀) ^ d k)) * ι f₀ ^ (D - d.sum fun _ n ↦ n) := by
          rw [hprod]; ring
      _ = _ := by ring
  · intro τ x _ hx
    have hev_sum : (∑ d ∈ P.support, term d).1 τ = ∑ d ∈ P.support, (term d).1 τ := by
      clear hx
      induction P.support using Finset.induction with
      | empty => rfl
      | @insert d s hd ih => rw [Finset.sum_insert hd, Finset.sum_insert hd]; exact congrArg (_ + ·) ih
    rw [hev_sum]
    conv_rhs => rw [MvPolynomial.as_sum P, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_le : (d.sum fun _ n ↦ n) ≤ D := (MvPolynomial.le_totalDegree hd).trans hD
    have hprod_ev : (∏ k : Fin g, f_basis k ^ d k).1 τ =
        (∏ k : Fin g, x k ^ d k) * (f₀.1 τ) ^ (∑ k : Fin g, d k) := by
      have h1 : (∏ k : Fin g, f_basis k ^ d k).1 τ = ∏ k : Fin g, ((f_basis k).1 τ) ^ d k := by
        induction (Finset.univ : Finset (Fin g)) using Finset.induction with
        | empty => rfl
        | @insert k s hk ih =>
          rw [Finset.prod_insert hk, Finset.prod_insert hk]
          exact congrArg₂ (· * ·) (by induction d k with | zero => rfl | succ m _ => simp) ih
      rw [h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ by rw [hx k, mul_pow]
    have hmon_ev : MvPolynomial.eval x (MvPolynomial.monomial d (P.coeff d)) =
        P.coeff d * ∏ k : Fin g, x k ^ d k := by
      rw [MvPolynomial.eval_monomial, Finsupp.prod]
      congr 1
      refine Finset.prod_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
      simp [Finsupp.notMem_support_iff.mp hk]
    have hterm_ev : (term d).1 τ = P.coeff d * ((∏ k : Fin g, f_basis k ^ d k).1 τ *
        (f₀.1 τ) ^ (D - d.sum fun _ n ↦ n)) := by
      have hpow : (f₀ ^ (D - d.sum fun _ n ↦ n)).1 τ = (f₀.1 τ) ^ (D - d.sum fun _ n ↦ n) := by
        induction (D - d.sum fun _ n ↦ n) with
        | zero => rfl
        | succ m _ => simp [pow_succ]
      change P.coeff d * ((∏ k : Fin g, f_basis k ^ d k).1 τ * (f₀ ^ (D - d.sum fun _ n ↦ n)).1 τ) = _
      rw [hpow]
    rw [hterm_ev, hprod_ev, hmon_ev,
      show ∑ k : Fin g, d k = d.sum fun _ n ↦ n from by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]]
    have hpow_add : (f₀.1 τ) ^ (d.sum fun _ n ↦ n) * (f₀.1 τ) ^ (D - d.sum fun _ n ↦ n) =
        (f₀.1 τ) ^ D := by
      rw [← pow_add, Nat.add_sub_cancel' hd_le]
    calc P.coeff d * ((∏ k : Fin g, x k ^ d k) * f₀.1 τ ^ (d.sum fun _ n ↦ n) *
          f₀.1 τ ^ (D - d.sum fun _ n ↦ n))
        = P.coeff d * (∏ k : Fin g, x k ^ d k) *
            (f₀.1 τ ^ (d.sum fun _ n ↦ n) * f₀.1 τ ^ (D - d.sum fun _ n ↦ n)) := by ring
      _ = P.coeff d * (∏ k : Fin g, x k ^ d k) * f₀.1 τ ^ D := by rw [hpow_add]

/-- Pointwise evaluation of an algebraic dependence `Q(f_basis/f₀; (f * h)/f₀^r) = 0` at any
half-space point `τ` with `f₀(τ) ≠ 0` and `f_basis k (τ) = x k * f₀(τ)`. -/
theorem eval_algDep_at_halfSpace {g : ℕ}
    {f₀ num : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ≠ 0)
    {f_basis : Fin g → HolomorphicHalfSpaceRing F} {r : ℕ}
    {Q : (MvPolynomial (Fin g) ℂ)[X]}
    (hQ_eval :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Q.eval₂ (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀))
        (algebraMap (HolomorphicHalfSpaceRing F) _ num /
          algebraMap (HolomorphicHalfSpaceRing F) _ (f₀ ^ r)) = 0)
    {τ : HilbertHalfSpace F} {x : Fin g → ℂ} (hf₀τ : f₀.1 τ ≠ 0)
    (hx : ∀ k, (f_basis k).1 τ = x k * f₀.1 τ) :
    (Q.map (MvPolynomial.eval x)).eval (num.1 τ / (f₀.1 τ) ^ r) = 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  let K := FractionRing (HolomorphicHalfSpaceRing F)
  let ι := algebraMap (HolomorphicHalfSpaceRing F) K
  have hf₀K : ι f₀ ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ K)).mpr hf₀
  let D : ℕ := Finset.univ.sup fun m : Fin (Q.natDegree + 1) ↦ (Q.coeff m.1).totalDegree
  choose cnum hcnum_alg hcnum_ev using fun m : Fin (Q.natDegree + 1) ↦
    mvPoly_clear_denom_eval_halfSpace (Q.coeff m.1) f₀ f_basis hf₀ D
      (Finset.le_sup (f := fun j : Fin (Q.natDegree + 1) ↦ (Q.coeff j.1).totalDegree)
        (Finset.mem_univ m))
  let totalH : HolomorphicHalfSpaceRing F :=
    ∑ m : Fin (Q.natDegree + 1), cnum m * num ^ m.1 * f₀ ^ (r * (Q.natDegree - m.1))
  have htotal_zero : totalH = 0 := by
    apply IsFractionRing.injective (HolomorphicHalfSpaceRing F) K
    rw [map_zero]
    have hmul0 :
        Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ ι (f_basis k) / ι f₀))
          (ι num / ι (f₀ ^ r)) * ι (f₀ ^ (D + r * Q.natDegree)) = 0 := by
      rw [hQ_eval, zero_mul]
    change ι totalH = 0
    rw [← hmul0, Polynomial.eval₂_eq_sum_range, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    dsimp only [totalH]
    rw [ringHom_map_sum ι]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_le : m.1 ≤ Q.natDegree := Nat.lt_succ_iff.mp m.2
    have hpow_f0 : ι (f₀ ^ (D + r * Q.natDegree)) =
        ι (f₀ ^ D) * (ι (f₀ ^ r)) ^ m.1 * ι (f₀ ^ (r * (Q.natDegree - m.1))) := by
      simp only [map_pow, ← pow_mul, ← pow_add]
      congr 1
      have : r * m.1 + r * (Q.natDegree - m.1) = r * Q.natDegree := by
        rw [← mul_add, Nat.add_sub_cancel' hm_le]
      omega
    have hcancel : (ι num / ι (f₀ ^ r)) ^ m.1 * (ι (f₀ ^ r)) ^ m.1 = ι (num ^ m.1) := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (by rw [map_pow]; exact pow_ne_zero _ hf₀K)),
        map_pow]
    rw [map_mul, map_mul, hcnum_alg m, hpow_f0]
    calc (MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ ι (f_basis k) / ι f₀) (Q.coeff m.1) *
            ι (f₀ ^ D)) * ι (num ^ m.1) * ι (f₀ ^ (r * (Q.natDegree - m.1)))
        = MvPolynomial.eval₂Hom (algebraMap ℂ K) (fun k ↦ ι (f_basis k) / ι f₀) (Q.coeff m.1) *
            ((ι num / ι (f₀ ^ r)) ^ m.1 * (ι (f₀ ^ r)) ^ m.1) *
            ι (f₀ ^ D) * ι (f₀ ^ (r * (Q.natDegree - m.1))) := by rw [hcancel]; ring
      _ = _ := by ring
  have hval0 : totalH.1 τ = 0 := by rw [htotal_zero]; rfl
  have hval_eq : totalH.1 τ =
      (Q.map (MvPolynomial.eval x)).eval (num.1 τ / (f₀.1 τ) ^ r) *
        (f₀.1 τ) ^ (D + r * Q.natDegree) := by
    have hsum_ev : totalH.1 τ =
        ∑ m : Fin (Q.natDegree + 1),
          (cnum m).1 τ * (num.1 τ) ^ m.1 * (f₀.1 τ) ^ (r * (Q.natDegree - m.1)) := by
      have hfin : ∀ (s : Finset (Fin (Q.natDegree + 1))) (g : Fin (Q.natDegree + 1) → HolomorphicHalfSpaceRing F),
          (∑ m ∈ s, g m).1 τ = ∑ m ∈ s, (g m).1 τ := fun s g ↦ by
        induction s using Finset.induction with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congrArg (_ + ·) ih
      rw [hfin]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hpow : ∀ (a : HolomorphicHalfSpaceRing F) (n : ℕ), (a ^ n).1 τ = (a.1 τ) ^ n := fun a n ↦ by
        induction n with | zero => rfl | succ k _ => simp [pow_succ]
      change (cnum m).1 τ * (num ^ m.1).1 τ * (f₀ ^ (r * (Q.natDegree - m.1))).1 τ = _
      rw [hpow, hpow]
    rw [hsum_ev, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_le : m.1 ≤ Q.natDegree := Nat.lt_succ_iff.mp m.2
    rw [hcnum_ev m τ x hf₀τ hx]
    have hpow_f0 : (f₀.1 τ) ^ (D + r * Q.natDegree) =
        (f₀.1 τ) ^ D * ((f₀.1 τ) ^ r) ^ m.1 * (f₀.1 τ) ^ (r * (Q.natDegree - m.1)) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      have : r * m.1 + r * (Q.natDegree - m.1) = r * Q.natDegree := by
        rw [← mul_add, Nat.add_sub_cancel' hm_le]
      omega
    have hcancel : (num.1 τ / (f₀.1 τ) ^ r) ^ m.1 * ((f₀.1 τ) ^ r) ^ m.1 = (num.1 τ) ^ m.1 := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hf₀τ))]
    rw [hpow_f0]
    calc MvPolynomial.eval x (Q.coeff m.1) * f₀.1 τ ^ D * num.1 τ ^ m.1 *
          f₀.1 τ ^ (r * (Q.natDegree - m.1))
        = MvPolynomial.eval x (Q.coeff m.1) *
            ((num.1 τ / (f₀.1 τ) ^ r) ^ m.1 * ((f₀.1 τ) ^ r) ^ m.1) *
            f₀.1 τ ^ D * f₀.1 τ ^ (r * (Q.natDegree - m.1)) := by rw [hcancel]; ring
      _ = _ := by ring
  rw [hval_eq] at hval0
  exact (mul_eq_zero.mp hval0).resolve_right (pow_ne_zero _ hf₀τ)

end AlgebraicDependenceEval

section SheetedCoverFromMonic

/-- Unconditional `SheetedCoverData g e` builder for a monic separable minimal polynomial `R`
(with `Δ = monicDiscriminant R e`), bad-locus clearing polynomial `B_bad ≠ 0`, algebraic
dependence `Q` (`1 ≤ Q.natDegree`), and local holomorphic sheets over `ℂ^g \ V(Δ · B_bad · Q.lc)`. -/
def sheetedCoverData_of_monic_separable {g e : ℕ} (he_pos : 0 < e)
    (R : (MvPolynomial (Fin g) ℂ)[X]) (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    (hR_sep : (R.map (algebraMap (MvPolynomial (Fin g) ℂ)
      (FractionRing (MvPolynomial (Fin g) ℂ)))).Separable)
    (B_bad : MvPolynomial (Fin g) ℂ) (hB_bad : B_bad ≠ 0)
    (α h : (Fin g → ℂ) → Fin e → ℂ)
    (hsplit : ∀ x, MvPolynomial.eval x B_bad ≠ 0 →
      R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (α x j)))
    (Q : (MvPolynomial (Fin g) ℂ)[X]) (hQ_deg : 1 ≤ Q.natDegree)
    (hQ_eval : ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad * Q.leadingCoeff) ≠ 0 →
      ∀ j : Fin e, (Q.map (MvPolynomial.eval x)).eval (h x j) = 0)
    (hlocal : ∀ x₀, MvPolynomial.eval x₀ (monicDiscriminant R e * B_bad * Q.leadingCoeff) ≠ 0 →
      ∃ U ∈ 𝓝 x₀, ∃ (α' h' : (Fin g → ℂ) → Fin e → ℂ),
        (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) U ∧ DifferentiableOn ℂ (fun x ↦ h' x j) U) ∧
        ∀ x ∈ U, ∃ σ : Equiv.Perm (Fin e), ∀ j, α' x j = α x (σ j) ∧ h' x j = h x (σ j)) :
    SheetedCoverData g e := by
  let Δ : MvPolynomial (Fin g) ℂ := monicDiscriminant R e
  have hΔ_ne : Δ ≠ 0 := monicDiscriminant_ne_zero_of_separable hR_monic hR_deg hR_sep
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hQ_deg; omega
  let Pcov : MvPolynomial (Fin g) ℂ := Δ * B_bad * Q.leadingCoeff
  have hPcov : Pcov ≠ 0 := mul_ne_zero (mul_ne_zero hΔ_ne hB_bad) (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  have hR_lc : R.leadingCoeff = 1 := hR_monic.leadingCoeff
  have hR1 : 1 ≤ R.natDegree := hR_deg ▸ he_pos
  let α_safe : (Fin g → ℂ) → Fin e → ℂ := fun x ↦
    if MvPolynomial.eval x B_bad ≠ 0 then α x else
      fun j ↦ (R.map (MvPolynomial.eval x)).roots.toList.get (j.cast (by
        rw [Multiset.length_toList, Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits _),
          hR_monic.natDegree_map, hR_deg]))
  have hsplit_all : ∀ x, R.map (MvPolynomial.eval x) =
      Polynomial.C (MvPolynomial.eval x R.leadingCoeff) *
        ∏ j : Fin e, (Polynomial.X - Polynomial.C (α_safe x j)) := fun x ↦ by
    dsimp only [α_safe]
    rw [hR_lc, map_one, map_one, one_mul]
    split_ifs with hBx
    · exact hsplit x hBx
    · let p := R.map (MvPolynomial.eval x)
      have hp_deg : p.natDegree = e := by rw [hR_monic.natDegree_map, hR_deg]
      have hcard : p.roots.card = e := by
        rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p), hp_deg]
      have hlist : p.roots.toList = List.ofFn (fun j : Fin e ↦
          p.roots.toList.get (j.cast (by rw [Multiset.length_toList, hcard]))) :=
        List.ext_get (by simp [hcard]) fun _ _ _ ↦ by simp
      have hroots : p.roots = Multiset.map (fun j : Fin e ↦
          p.roots.toList.get (j.cast (by rw [Multiset.length_toList, hcard]))) Finset.univ.val := by
        conv_lhs => rw [← Multiset.coe_toList p.roots, hlist, List.ofFn_eq_map]
        rfl
      have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcard.trans hp_deg.symm)
      rw [(hR_monic.map _).leadingCoeff, map_one, one_mul, hroots, Multiset.map_map] at h1
      change p = _
      rw [← h1, Finset.prod_eq_multiset_prod]; rfl
  have hdiff_le : ∀ x, MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 →
      ‖MvPolynomial.eval x Δ‖ ≤
        ‖MvPolynomial.eval x R.leadingCoeff‖ ^ (2 * e - 2) *
          ∏ i : Fin e, ∏ j ∈ Finset.univ.erase i, ‖α_safe x i - α_safe x j‖ := fun x _ ↦ by
    have hsp := hsplit_all x
    rw [hR_lc, map_one, map_one, one_mul] at hsp
    rw [hR_lc, map_one, norm_one, one_pow, one_mul, map_monicDiscriminant, hsp,
      norm_monicDiscriminant_eq_prod_erase]
  exact
    { P := Pcov, hP := hPcov, α := α, h := h
      distinct := fun x hx ↦ by
        have hBx : MvPolynomial.eval x B_bad ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have hΔx : MvPolynomial.eval x Δ ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        exact injective_roots_of_eval_monicDiscriminant_ne_zero (hsplit x hBx) hΔx
      disc_poly_bound := by
        obtain ⟨M₁', d₁, C₁, hC₁, hbd₁⟩ :=
          poly_root_diff_inv_bound R Δ le_rfl α_safe (fun x _ ↦ hsplit_all x) hdiff_le
        obtain ⟨C₃, d₃, hC₃, hbd₃⟩ := mvPoly_eval_norm_le (B_bad * Q.leadingCoeff)
        refine ⟨M₁', d₁ + M₁' * d₃, C₁ * C₃ ^ M₁', by positivity, fun x hx i j hij ↦ ?_⟩
        have hBx : MvPolynomial.eval x B_bad ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have hΔx : MvPolynomial.eval x Δ ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have hP0x : MvPolynomial.eval x (R.leadingCoeff * Δ) ≠ 0 := by
          rw [hR_lc, one_mul]; exact hΔx
        have hαeq : α_safe x = α x := by simp [α_safe, hBx]
        have h1 := hbd₁ x hP0x i j hij
        rw [hαeq, hR_lc, one_mul] at h1
        have hq : ‖(MvPolynomial.eval x (B_bad * Q.leadingCoeff)) ^ M₁'‖ ≤
            C₃ ^ M₁' * (1 + ∑ k, ‖x k‖) ^ (M₁' * d₃) := by
          rw [norm_pow, mul_comm M₁' d₃, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd₃ x) M₁'
        have hPeq : (MvPolynomial.eval x Pcov) ^ M₁' =
            (MvPolynomial.eval x Δ) ^ M₁' * (MvPolynomial.eval x (B_bad * Q.leadingCoeff)) ^ M₁' := by
          simp [Pcov, map_mul, mul_pow, mul_assoc]
        rw [hPeq, norm_mul, mul_assoc]
        calc ‖(MvPolynomial.eval x Δ) ^ M₁'‖ *
              (‖(MvPolynomial.eval x (B_bad * Q.leadingCoeff)) ^ M₁'‖ * ‖α x i - α x j‖⁻¹)
            = (‖(MvPolynomial.eval x Δ) ^ M₁'‖ * ‖α x i - α x j‖⁻¹) *
                ‖(MvPolynomial.eval x (B_bad * Q.leadingCoeff)) ^ M₁'‖ := by ring
          _ ≤ (C₁ * (1 + ∑ k, ‖x k‖) ^ d₁) *
                (C₃ ^ M₁' * (1 + ∑ k, ‖x k‖) ^ (M₁' * d₃)) :=
              mul_le_mul h1 hq (norm_nonneg _) (by positivity)
          _ = (C₁ * C₃ ^ M₁') * (1 + ∑ k, ‖x k‖) ^ (d₁ + M₁' * d₃) := by rw [pow_add]; ring
      α_poly_bound := by
        obtain ⟨M₂', d₂, C₂, hC₂, hbd₂⟩ := poly_root_poly_bound R hR1
        obtain ⟨C₄, d₄, hC₄, hbd₄⟩ := mvPoly_eval_norm_le Pcov
        refine ⟨M₂', d₂ + M₂' * d₄, C₂ * C₄ ^ M₂', by positivity, fun x hx i ↦ ?_⟩
        have hBx : MvPolynomial.eval x B_bad ≠ 0 := fun h0 ↦ hx (by simp [Pcov, map_mul, h0])
        have hroot : (R.map (MvPolynomial.eval x)).eval (α x i) = 0 := by
          rw [hsplit x hBx, Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        have h2 := hbd₂ x (by rw [hR_lc, map_one]; exact one_ne_zero) (α x i) hroot
        rw [hR_lc, map_one, one_pow, one_mul] at h2
        have hPbd : ‖(MvPolynomial.eval x Pcov) ^ M₂'‖ ≤
            C₄ ^ M₂' * (1 + ∑ k, ‖x k‖) ^ (M₂' * d₄) := by
          rw [norm_pow, mul_comm M₂' d₄, pow_mul, ← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hbd₄ x) M₂'
        rw [norm_mul]
        calc ‖(MvPolynomial.eval x Pcov) ^ M₂'‖ * ‖α x i‖
            ≤ (C₄ ^ M₂' * (1 + ∑ k, ‖x k‖) ^ (M₂' * d₄)) * (C₂ * (1 + ∑ k, ‖x k‖) ^ d₂) :=
              mul_le_mul hPbd h2 (norm_nonneg _) (by positivity)
          _ = (C₂ * C₄ ^ M₂') * (1 + ∑ k, ‖x k‖) ^ (d₂ + M₂' * d₄) := by rw [pow_add]; ring
      Q := Q, hQ_deg := hQ_deg, hQ_eval := hQ_eval, local_holomorphic := hlocal
      hQ_lc := fun x hx h0 ↦ hx (by simp [Pcov, map_mul, h0]) }

end SheetedCoverFromMonic

end Lib.HilbertModularForms.Silliman.Rationality
