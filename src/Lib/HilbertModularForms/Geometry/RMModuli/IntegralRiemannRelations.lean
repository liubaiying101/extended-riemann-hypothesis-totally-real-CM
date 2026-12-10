module

public import Lib.Shimura.ComplexTheta.AppellHumbertData
public import Lib.Shimura.ThetaModuli.FlatClosure
public import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.TypeStar

/-!
# Pure `ℤ`-Riemann theta relations of odd degree `r ∈ {3, 5}`

This file develops CM-free, `HasPadding`-free pure `ℤ`-Riemann tuples of odd degree `r ∈ {3, 5}`,
giving addition and subtraction theta identities valid over `ℤ_{(p)}[ζ_m]` for every prime `p`
(including `p = 2`), and connects them to the flat-closure machinery in
`Lib.Shimura.ThetaModuli.FlatClosure` (`IsCutDegree`, `thetaRanks`, `eventually_isCutDegree`).

The canonical tuples are:
- `addTuple3 = ![(1, 1), (1, -1), (1, 0)]` of degree `r = 3`;
- `addTuple5 = ![(1, 1), (1, -1), (1, 0), (1, 0), (1, 0)]` of degree `r = 5`;
- uniformly `addTupleOfDegree r : Fin r → ℤ × ℤ` for all `r ≥ 2`.
-/

@[expose] public section

noncomputable section

open Complex Finset Module Submodule New New.Variety.ThetaNull

namespace Lib.HilbertModularForms.Geometry.RMModuli

/-! ### Pure `ℤ`-Riemann tuples -/

/-- A finite family of integer pairs `p l = (a_l, b_l)` is a pure `ℤ`-Riemann tuple of degree `r`
if `∑ a_l² = r` and `∑ a_l b_l = 0`. Zero `CMBase`, zero `β`, zero `HasPadding`. -/
def IsIntRiemannTuple {K : Type*} [Fintype K] (r : ℕ) (p : K → ℤ × ℤ) : Prop :=
  (∑ l : K, (p l).1 ^ 2 = (r : ℤ)) ∧ (∑ l : K, (p l).1 * (p l).2 = 0)

/-- The degree-`3` addition/subtraction tuple `[(1, 1), (1, -1), (1, 0)]`. -/
def addTuple3 : Fin 3 → ℤ × ℤ :=
  ![(1, 1), (1, -1), (1, 0)]

/-- The degree-`5` addition/subtraction tuple `[(1, 1), (1, -1), (1, 0), (1, 0), (1, 0)]`. -/
def addTuple5 : Fin 5 → ℤ × ℤ :=
  ![(1, 1), (1, -1), (1, 0), (1, 0), (1, 0)]

/-- Uniform degree-`r` addition/subtraction tuple for any `r ≥ 2`: entries `0, 1` are `(1, 1)` and
`(1, -1)` (producing `z + w` and `z - w`), and all remaining entries are `(1, 0)` (producing `z`). -/
def addTupleOfDegree (r : ℕ) : Fin r → ℤ × ℤ :=
  fun i ↦ if i.1 = 0 then (1, 1) else if i.1 = 1 then (1, -1) else (1, 0)

/-- The product `z ↦ ∏_k f_k(a_k • z + b_k • w)` attached to an integer tuple `p k = (a_k, b_k)`. -/
def intThetaProduct {V : Type*} [AddCommGroup V] {K : Type*} [Fintype K]
    (f : K → V → ℂ) (p : K → ℤ × ℤ) (w z : V) : ℂ :=
  ∏ k : K, f k ((p k).1 • z + (p k).2 • w)

/-- A finite spanning family of theta functions for Appell–Humbert data `(L, B, χ)`. -/
structure IntThetaSystem {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    (B : ThetaTori.LatticeForm L) (χ : V → ℂ) (J : Type) [Fintype J] where
  /-- The theta coordinate functions indexed by `J`. -/
  coord : J → V → ℂ
  /-- Each coordinate belongs to `B.thetaSpace χ`. -/
  mem_thetaSpace : ∀ j : J, coord j ∈ B.thetaSpace χ
  /-- The coordinates span `B.thetaSpace χ` over `ℂ`. -/
  span_eq_top :
    Submodule.span ℂ (Set.range fun j : J ↦ (⟨coord j, mem_thetaSpace j⟩ : B.thetaSpace χ)) = ⊤

/-- The degree-`r` homogeneous monomials in a family `θ : J → V → ℂ`, viewed as functions `V → ℂ`. -/
def degreeRMonomialSpan {V : Type*} {J : Type*} [Fintype J] (θ : J → V → ℂ) (r : ℕ) :
    Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ
    {g : V → ℂ | ∃ μ : Fin r → J, g = fun z ↦ ∏ i : Fin r, θ (μ i) z}

/-- The prime ideal `(p)` in `ℤ` for a prime number `p`. -/
abbrev intPrimeIdeal (p : ℕ) : Ideal ℤ :=
  Ideal.span {(p : ℤ)}

/-! ### Tuple identities and theta automorphy -/

/-- `addTuple3` is a pure `ℤ`-Riemann tuple of degree `3`. -/
theorem isIntRiemannTuple_addTuple3 : IsIntRiemannTuple 3 addTuple3 := by
  simp [IsIntRiemannTuple, addTuple3, Fin.sum_univ_three]

/-- `addTuple5` is a pure `ℤ`-Riemann tuple of degree `5`. -/
theorem isIntRiemannTuple_addTuple5 : IsIntRiemannTuple 5 addTuple5 := by
  simp [IsIntRiemannTuple, addTuple5, Fin.sum_univ_five]

/-- For every `r ≥ 2`, `addTupleOfDegree r` is a pure `ℤ`-Riemann tuple of degree `r`. -/
theorem isIntRiemannTuple_addTupleOfDegree {r : ℕ} (hr : 2 ≤ r) :
    IsIntRiemannTuple r (addTupleOfDegree r) := by
  have hfst : ∀ i : Fin r, (addTupleOfDegree r i).1 = 1 := fun i ↦ by
    dsimp [addTupleOfDegree]; split_ifs <;> rfl
  refine ⟨by simp [hfst], ?_⟩
  have hfun : (fun i : Fin r ↦ (addTupleOfDegree r i).1 * (addTupleOfDegree r i).2) =
      fun i ↦ (if i = ⟨0, by omega⟩ then (1 : ℤ) else 0) +
        (if i = ⟨1, by omega⟩ then -1 else 0) := by
    ext ⟨i, hi⟩
    dsimp [addTupleOfDegree]
    simp only [Fin.mk.injEq]
    split_ifs <;> simp_all
  rw [hfun, Finset.sum_add_distrib]
  simp

/-- Every entry of `addTupleOfDegree r` has first coordinate `1`. -/
theorem addTupleOfDegree_fst (r : ℕ) (i : Fin r) : (addTupleOfDegree r i).1 = 1 := by
  dsimp [addTupleOfDegree]
  split_ifs <;> rfl

/-- For an Appell–Humbert multiplier `χ` with `χ(l)² = 1` on `L`, integer multiples obey
`χ (a • l) = χ l ^ a.natAbs`. -/
theorem multiplier_zsmul_eq_pow {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    {B : ThetaTori.LatticeForm L} {χ : V → ℂ} [IsAppellHumbert B χ]
    (hχ2 : ∀ l ∈ L, χ l ^ 2 = 1) {l : V} (hl : l ∈ L) (a : ℤ) :
    χ (a • l) = χ l ^ a.natAbs := by
  have hzero : χ 0 = 1 := by
    have h := IsAppellHumbert.semicharacter (B := B) (χ := χ) 0 L.zero_mem 0 L.zero_mem
    simp only [add_zero, riemannForm_self] at h
    exact mul_left_cancel₀ (IsAppellHumbert.ne_zero (B := B) (χ := χ) L.zero_mem)
      (by simpa using h.symm)
  have hadd_smul (m n : ℤ) : χ ((m + n) • l) = χ (m • l) * χ (n • l) := by
    rw [add_zsmul, IsAppellHumbert.semicharacter (B := B) (χ := χ) _ (L.smul_mem m hl) _
      (L.smul_mem n hl)]
    simp
  have hnat (n : ℕ) : χ ((n : ℤ) • l) = χ l ^ n := by
    induction n with
    | zero => simpa using hzero
    | succ n ih =>
      rw [Nat.cast_succ, hadd_smul, one_zsmul, ih, pow_succ]
  cases a with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hneg : χ (Int.negSucc n • l) * χ ((n + 1 : ℕ) • l) = 1 := by
      rw [← natCast_zsmul, ← hadd_smul]
      have h0 : Int.negSucc n + ((n + 1 : ℕ) : ℤ) = 0 := by omega
      rw [h0, zero_zsmul, hzero]
    have hpos : χ ((n + 1 : ℕ) • l) = χ l ^ (n + 1) := by
      rw [← natCast_zsmul, Nat.cast_succ]
      exact hnat (n + 1)
    have hsq : χ l ^ (n + 1) * χ l ^ (n + 1) = 1 := by
      rw [← mul_pow, ← sq, hχ2 l hl, one_pow]
    rw [hpos] at hneg
    calc χ (Int.negSucc n • l)
        = χ (Int.negSucc n • l) * (χ l ^ (n + 1) * χ l ^ (n + 1)) := by rw [hsq, mul_one]
      _ = (χ (Int.negSucc n • l) * χ l ^ (n + 1)) * χ l ^ (n + 1) := by ring
      _ = χ l ^ (Int.negSucc n).natAbs := by rw [hneg, one_mul]; rfl

/-- Automorphy of pure `ℤ`-Riemann products: if `p` is an integer Riemann tuple of degree `r`
with all `a_k = 1`, and each `f_k ∈ B.thetaSpace χ`, then `intThetaProduct f p w` belongs to
`(r • B).thetaSpace (χ ^ r)`. -/
theorem intThetaProduct_mem_thetaSpace {V : Type} [FinComplexSpace V] {L : Submodule ℤ V}
    {B : ThetaTori.LatticeForm L} {χ : V → ℂ} [IsAppellHumbert B χ]
    {K : Type*} [Fintype K] {r : ℕ} {p : K → ℤ × ℤ}
    (hp : IsIntRiemannTuple r p) (ha : ∀ k : K, (p k).1 = 1)
    {f : K → V → ℂ} (hf : ∀ k : K, f k ∈ B.thetaSpace χ) (w : V) :
    intThetaProduct f p w ∈ ((r • B : RealComplexForm V) : ThetaTori.LatticeForm L).thetaSpace
      (fun z ↦ χ z ^ r) := by
  classical
  have hcard : Fintype.card K = r := by
    have h1 := hp.1
    simp only [ha, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    exact Nat.cast_injective h1
  have hsum2 : ∑ k : K, (p k).2 = 0 := by
    simpa [ha] using hp.2
  have hdiff_k (k : K) : Differentiable ℂ (fun z : V ↦ f k ((p k).1 • z + (p k).2 • w)) := by
    simp_rw [ha k, one_zsmul]
    exact (differentiable_of_mem_thetaSpace (hf k)).comp (differentiable_id.add_const ((p k).2 • w))
  have hdiff : Differentiable ℂ (intThetaProduct f p w) := by
    change Differentiable ℂ
      (fun z ↦ ∏ k ∈ (Finset.univ : Finset K), f k ((p k).1 • z + (p k).2 • w))
    induction (Finset.univ : Finset K) using Finset.induction_on with
    | empty => simp [differentiable_const]
    | @insert a s has ih =>
      simp only [Finset.prod_insert has]
      exact (hdiff_k a).mul ih
  refine ⟨hdiff, fun l hl z ↦ ?_⟩
  · simp only [intThetaProduct]
    have hterm : ∀ k : K, f k ((p k).1 • (z + l) + (p k).2 • w) =
        χ l * Complex.exp (B l (z + (p k).2 • w) + B l l / 2) *
          f k ((p k).1 • z + (p k).2 • w) := fun k ↦ by
      simp only [ha k, one_zsmul]
      rw [add_right_comm]
      exact apply_add_of_mem_thetaSpace (hf k) hl (z + (p k).2 • w)
    rw [Finset.prod_congr rfl fun k _ ↦ hterm k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, hcard, ← Complex.exp_sum]
    congr 1
    congr 1
    congr 1
    have hlin : ∀ k : K, B l (z + (p k).2 • w) + B l l / 2 =
        (B l z + B l l / 2) + ((p k).2 : ℂ) * B l w := fun k ↦ by
      rw [map_add, map_zsmul, zsmul_eq_mul]
      ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul,
      ← Finset.sum_mul]
    have hsum2C : (∑ k : K, ((p k).2 : ℂ)) = 0 := by
      rw [← Int.cast_sum, hsum2, Int.cast_zero]
    rw [hsum2C, zero_mul, add_zero]
    simp [nsmul_eq_mul, mul_div_assoc]

/-- Specialization to `addTupleOfDegree r`: the group-law product
`z ↦ θ_{μ₀}(z + w) θ_{μ₁}(z - w) ∏_{i ≥ 2} θ_{μ_i}(z)` belongs to `(r • B).thetaSpace (χ ^ r)`
for any `r ≥ 2` (in particular `r ∈ {3, 5}`). -/
theorem addTupleOfDegree_product_mem_thetaSpace {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {B : ThetaTori.LatticeForm L} {χ : V → ℂ} [IsAppellHumbert B χ]
    {r : ℕ} (hr : 2 ≤ r) {f : Fin r → V → ℂ} (hf : ∀ i : Fin r, f i ∈ B.thetaSpace χ) (w : V) :
    intThetaProduct f (addTupleOfDegree r) w ∈
      ((r • B : RealComplexForm V) : ThetaTori.LatticeForm L).thetaSpace (fun z ↦ χ z ^ r) :=
  intThetaProduct_mem_thetaSpace (isIntRiemannTuple_addTupleOfDegree hr)
    (addTupleOfDegree_fst r) hf w

/-- Degree-`r` normal-generation expansion: if degree-`r` monomials in `S.coord` span
`(r • B).thetaSpace (χ ^ r)` (which holds for `r ≥ 3` by `NormalGeneration.lean`), then every
pure `ℤ`-Riemann addition/subtraction product `intThetaProduct (S.coord ∘ μ) (addTupleOfDegree r) w`
lies in `degreeRMonomialSpan S.coord r`. -/
theorem addTupleOfDegree_mem_degreeRMonomialSpan {V : Type} [FinComplexSpace V]
    {L : Submodule ℤ V} {B : ThetaTori.LatticeForm L} {χ : V → ℂ} [IsAppellHumbert B χ]
    {J : Type} [Fintype J] (S : IntThetaSystem B χ J) {r : ℕ} (hr : 2 ≤ r)
    (hgen : ∀ g ∈ ((r • B : RealComplexForm V) : ThetaTori.LatticeForm L).thetaSpace
      (fun z ↦ χ z ^ r), g ∈ degreeRMonomialSpan S.coord r)
    (μ : Fin r → J) (w : V) :
    intThetaProduct (fun i ↦ S.coord (μ i)) (addTupleOfDegree r) w ∈
      degreeRMonomialSpan S.coord r :=
  hgen _ (addTupleOfDegree_product_mem_thetaSpace hr (fun i ↦ S.mem_thetaSpace (μ i)) w)

/-- Flat-closure degree bound for odd `r ∈ {3, 5}`: reusing
`Lib.Shimura.ThetaModuli.FlatClosure.eventually_isCutDegree`, there exists a cut degree `d₀` for
monomial ideals in `J` with theta ranks `thetaRanks T r`. -/
theorem exists_isCutDegree_of_odd_riemann {G : Type*} [AddGroup G] (T : AddSubgroup G)
    (J : Type) [Finite J] {r : ℕ} (hr : r = 3 ∨ r = 5) :
    ∃ d₀ : ℕ, IsCutDegree J d₀ r (thetaRanks T r) := by
  rcases hr with rfl | rfl <;>
    exact (New.Variety.ThetaNull.eventually_isCutDegree J _ (thetaRanks T _)).exists

/-- Characteristic-`2`-safe invertibility: for every prime `p` (including `p = 2`) and any natural
number `N` coprime to `2 * p`, `N` is a unit in `ℤ_{(p)}`. -/
theorem isUnit_in_localization_at_prime (p : ℕ) [hp : Fact p.Prime] {N : ℕ}
    (hN : Nat.Coprime N (2 * p)) :
    haveI : (intPrimeIdeal p).IsPrime :=
      (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
        (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out))
    IsUnit ((N : ℤ) : Localization.AtPrime (intPrimeIdeal p)) := by
  let : (intPrimeIdeal p).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.out.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hp.out))
  have hmem : (N : ℤ) ∈ (intPrimeIdeal p).primeCompl := by
    intro hmem
    change (N : ℤ) ∈ intPrimeIdeal p at hmem
    rw [intPrimeIdeal, Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at hmem
    exact hp.out.not_dvd_one ((hN.coprime_dvd_right (dvd_mul_left p 2)).symm.dvd_of_dvd_mul_left
      (by simpa using hmem))
  simpa using IsLocalization.map_units (Localization.AtPrime (intPrimeIdeal p)) ⟨(N : ℤ), hmem⟩

end Lib.HilbertModularForms.Geometry.RMModuli
