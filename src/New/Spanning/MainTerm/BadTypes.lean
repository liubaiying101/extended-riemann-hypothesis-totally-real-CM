module

public import New.UpperBound.Objects.LabelsAndIndexTypes
import TauCeti.FieldTheory.Finite.PrimitivePolynomial
import TauCeti.NumberTheory.SecondMoment.AllowedLabel
import TauCeti.NumberTheory.SecondMoment.GoodTuple

/-!
# The share of good polynomial tuples at the identity

A good tuple consists of allowed labels of degree `r`, one over each field, with at least one
primitive component. Tau Ceti's weighted count of good tuples bounds the coefficient at the
identity of one minus the sum of their idempotents.

## Main definitions and results

* `New.re_coeff_one_sub_sum_tupleIdem_le`: the bound on the coefficient at the identity of one minus
  the sum of the idempotents of the good tuples.

Notions from other files:
* `New.tupleIdem`: For a tuple (c_w) of polynomials over the fields k_w, the tensor product of the
  polynomial idempotents e_{c_w} in the group algebra of ∏ GL_n(k_w).

## Relation to the literature

In the regular representation of a product of groups GL_r(F_q), types that are not good have share
at most a multiple of 1/q per factor plus a term decaying exponentially in the number of factors. So
the projection to good types discards little when translates of the Poincaré series fill the rows.
It computes the Plancherel shares for GL_r(F_q) from Green's degree formula and counts of squarefree
and primitive polynomials over F_q, followed by a union bound over the factors. Related work: Green,
The characters of the finite general linear groups, 1955; Dudko, Plancherel measures for GL(n,q),
arXiv 0806.1345, 2008; Lidl–Niederreiter, Finite Fields, ch. 3, 1983.
-/

@[expose] public section
open New

section BadShare

open Finset Fintype Real Polynomial Nat ComplexOrder

attribute [local instance low] Fintype.ofFinite

private lemma New.General.isPrimitivePolynomial_iff_tauCeti {k : Type*} [Field k] [Finite k]
    {r : ℕ} {c : k[X]} :
    IsPrimitivePolynomial r c ↔ c.IsPrimitivePolynomial ∧ c.natDegree = r :=
  ⟨fun h ↦ ⟨h.2, h.natDegree_eq⟩, fun ⟨hc, hr⟩ ↦
    ⟨⟨hc.monic, hc.irreducible.squarefree, hr, hc.coeff_zero_ne_zero⟩, hc⟩⟩

open scoped Classical in
/-- Over a field with `q` elements and for `1 < r < q`, weight every polynomial by
`(1 - r / q) / q ^ r`. Then the allowed polynomials of degree `r` (monic, squarefree, no root at `0`
or at an `M`-th root of unity in the field) weigh at least `1 - ε` in total if
`(1 + M + 2 r) / q ≤ ε`. -/
lemma New.General.one_sub_le_card_allowed_mul (k : Type*) [Field k] [Finite k] {q M r : ℕ} [NeZero M]
    {ε : ℝ} (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q)
    (hε_ge : (1 + M + 2 * r) / q ≤ ε) :
    1 - ε ≤ #{c ∈ monicsOfDegree k r | IsAllowedPolynomial M r c} * ((1 - r / q) / q ^ r) := by
  have _ := hr_one_lt
  subst q
  rw [← Set.ncard_coe_finset]
  convert TauCeti.SecondMoment.one_sub_le_ncard_isAllowedLabel_mul (K := k) (NeZero.ne M) hε_ge
    using 4
  ext c
  simp [monicsOfDegree, IsAllowedPolynomial, IsLabel, TauCeti.SecondMoment.isAllowedLabel_iff,
    TauCeti.SecondMoment.isLabel_iff]
  tauto

open scoped Classical in
/-- Over a field `k` with `q` elements and for `1 < r < q`, weight every polynomial by
`(1 - r / q) / q ^ r`. The monic polynomials of degree `r` that are not primitive polynomials weigh
at most `exp (-1 / (2 r (2 r log q + 1)))` in total. -/
lemma New.General.card_not_primitive_mul_le (k : Type*) [Field k] [Finite k] {q r : ℕ}
    (hq : Nat.card k = q) (hr_one_lt : 1 < r) (hrq : r < q) :
    #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} * ((1 - r / q) / q ^ r : ℝ) ≤
      exp (-(1 / (2 * r * (2 * (r * Real.log q) + 1)))) := by
  subst q
  have hcard : #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} =
      {p : k[X] | p.Monic ∧ p.natDegree = r ∧ ¬p.IsPrimitivePolynomial}.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq, monicsOfDegree,
      Set.mem_toFinset, isPrimitivePolynomial_iff_tauCeti]
    tauto
  have hle : (1 - r / (Nat.card k : ℝ)) / (Nat.card k : ℝ) ^ r ≤ 1 / (Nat.card k : ℝ) ^ r := by
    gcongr
    linarith [show (0 : ℝ) ≤ r / Nat.card k by positivity]
  calc _ ≤ #{c ∈ monicsOfDegree k r | ¬IsPrimitivePolynomial r c} * (1 / (Nat.card k : ℝ) ^ r) :=
        mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
    _ = ({p : k[X] | p.Monic ∧ p.natDegree = r ∧ ¬p.IsPrimitivePolynomial}.ncard : ℝ) /
          (Nat.card k : ℝ) ^ r := by rw [hcard, mul_one_div]
    _ ≤ _ := by
        simpa only [mul_assoc] using
          Polynomial.ncard_monic_not_isPrimitivePolynomial_div_le_exp (K := k) r

/-- `IsAllowedPolynomial M r c` holds iff `c.natDegree = r` and
`TauCeti.SecondMoment.IsAllowedLabel M c`. -/
private lemma New.General.isAllowedPolynomial_iff {k : Type*} [Field k] {M r : ℕ} {c : k[X]} :
    IsAllowedPolynomial M r c ↔ c.natDegree = r ∧ TauCeti.SecondMoment.IsAllowedLabel M c := by
  simp only [IsAllowedPolynomial, IsLabel, TauCeti.SecondMoment.isAllowedLabel_iff,
    TauCeti.SecondMoment.isLabel_iff]
  tauto

/-- Over a finite field, `IsPrimitivePolynomial r c` holds iff `c.IsPrimitivePolynomial` and
`c.natDegree = r`, since a primitive polynomial already has the label properties of monicity,
squarefreeness and nonzero constant coefficient. -/
private lemma New.General.isPrimitivePolynomial_iff {k : Type*} [Field k] [Finite k] {r : ℕ} {c : k[X]} :
    IsPrimitivePolynomial r c ↔ c.IsPrimitivePolynomial ∧ c.natDegree = r :=
  ⟨fun h ↦ ⟨h.2, h.natDegree_eq⟩, fun ⟨hc, hr⟩ ↦
    ⟨⟨hc.monic, hc.irreducible.squarefree, hr, hc.coeff_zero_ne_zero⟩, hc⟩⟩

section TupleIdem

variable {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  {k : ι → Type*} [∀ w : ι, Field (k w)] [∀ w : ι, Finite (k w)]

/-- Let `k w` be finitely many fields with `q` elements, `r = card n`, and `c w` a label of
degree `r` over `k w`: a monic squarefree polynomial of degree `r` that does not vanish at `0`. The
idempotent `tupleIdem n c` is the tensor product over `w` of the `labelIdem n (c w)`; it lies in the
complex group algebra of ∏ GL_n(k w). The real part of its coefficient at the identity element of
that group is at least the product over `w` of `(1 - r / q) / q ^ r` when this weight is
nonnegative. -/
lemma New.General.prod_le_re_tupleIdem_coeff_one {q r : ℕ}
    (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r)
    (h_weight : 0 ≤ (1 - r / q : ℝ) / q ^ r)
    {c : ∀ w : ι, (k w)[X]} (hc : ∀ w : ι, IsLabel r (c w)) :
    ∏ _ : ι, ((1 - r / q) / q ^ r : ℝ) ≤ ((tupleIdem n c).coeff 1).re := by
  subst r
  -- each factor of the coefficient at 1 is at least the weight, by labelChar_degree_bounds
  have prod_ge : ∏ _ : ι, (((1 - card n / q) / q ^ card n : ℝ) : ℂ) ≤
      ∏ w, (labelIdem n (c w)).coeff 1 :=
    prod_le_prod₀ (fun _ _ ↦ Complex.zero_le_real.mpr h_weight) fun w _ ↦ by
      simpa [labelIdem, ← hq w, hc w] using (labelChar_degree_bounds _ (hc w)).2
  -- the real parts; the coefficient of a tensor product at `1` is the product of the coefficients
  exact_mod_cast (Complex.le_def.mp prod_ge).1

/-- The set of tuples of degree `r` satisfying `TauCeti.SecondMoment.IsGoodTuple M` equals
`↑(goodTuples M r)`, since Tau Ceti separates the common degree from the allowed and primitive
label conditions. -/
private lemma New.General.setOf_isGoodTuple_eq_coe_goodTuples (M r : ℕ) :
    {c : ∀ w, (k w)[X] | (∀ w, (c w).natDegree = r) ∧ TauCeti.SecondMoment.IsGoodTuple M c} =
      ↑(goodTuples (k := k) M r) := by
  ext c
  simp only [Set.mem_ofPred_eq, mem_coe, mem_goodTuples, isAllowedPolynomial_iff,
    isPrimitivePolynomial_iff, TauCeti.SecondMoment.isGoodTuple_iff, forall_and]
  grind

/-- Let `k w` be `f` fields with `q` elements each and `r = card n`. A tuple `c` of labels is good
if no `c w` vanishes at an `M`-th root of unity of `k w` and some `c w` is primitive: irreducible
with a root of order `q ^ r - 1`. In the complex group algebra of ∏ GL_n(k w), take one minus the
sum over the good tuples of `tupleIdem n c`, the tensor product over `w` of the idempotents
`∑ g, (Ξ(1) / |G|) conj Ξ(g) • g` of ℂ[G], where G = GL_n(k w) and Ξ is the character `labelChar` of
the label `c w`. Its coefficient at the identity has real part at most `f * ε + exp (-L)` if
`0 < r`, `(1 + M + 2 r) / q ≤ ε ≤ 1` and `2 r (2 r log q + 1) L ≤ f`. -/
lemma New.General.re_coeff_one_sub_sum_tupleIdem_le {q M r f : ℕ} [NeZero M]
    (ε L : ℝ) (hq : ∀ w : ι, Nat.card (k w) = q) (hr : Fintype.card n = r) (hf : Fintype.card ι = f)
    (hr_pos : 0 < r) (hε_le : ε ≤ 1) (hε_ge : (1 + M + 2 * r) / q ≤ ε)
    (hL : 2 * r * (2 * (r * Real.log q) + 1) * L ≤ f) :
    ((1 - ∑ c ∈ goodTuples M r, tupleIdem (k := k) n c).coeff 1).re ≤ f * ε + exp (-L) := by
  classical
  subst f
  set good : Finset (∀ w : ι, (k w)[X]) := goodTuples M r
  let m : ℝ := (1 - r / q) / q ^ r
  have h_ratio : (r : ℝ) / q ≤ 1 := calc
    (r : ℝ) / q ≤ (1 + M + 2 * r) / q := div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
    _ ≤ 1 := hε_ge.trans hε_le
  have hm_nonneg : 0 ≤ m := div_nonneg (sub_nonneg.mpr h_ratio) (by positivity)
  -- Each good tuple contributes at least the product of the single-place weights.
  have h_weight (c : ∀ w, (k w)[X]) (hc : c ∈ good) :
      m ^ card ι ≤ ((tupleIdem n c).coeff 1).re := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      prod_le_re_tupleIdem_coeff_one hq hr hm_nonneg fun w ↦ ((mem_goodTuples.mp hc).1 w).isLabel
  calc _ = 1 - ∑ c ∈ good, ((tupleIdem n c).coeff 1).re := by simp
    _ ≤ 1 - #good * m ^ card ι := by
      gcongr
      simpa [nsmul_eq_mul] using card_nsmul_le_sum good _ _ h_weight
    _ ≤ _ := by
      simpa only [setOf_isGoodTuple_eq_coe_goodTuples, Set.ncard_coe_finset] using
        TauCeti.SecondMoment.one_sub_ncard_isGoodTuple_mul_le hq (NeZero.ne M) hr_pos hε_ge hε_le
          (by simpa only [mul_assoc] using hL)

end TupleIdem

end BadShare
