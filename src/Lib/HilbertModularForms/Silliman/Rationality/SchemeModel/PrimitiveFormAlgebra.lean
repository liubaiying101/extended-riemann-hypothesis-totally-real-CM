module

public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Choose
import Mathlib.Tactic.TypeStar

/-!
# Integral Polynomial Primitive Elements over a Fraction Field (`PrimitiveFormAlgebra`)

Pure algebra behind `exists_primitive_form`. Let `A₀` be an integrally closed domain with fraction
field `K`, `L ⊇ A₀` a field of characteristic `0`, and `y : ι → L` a finite family of elements
algebraic over `A₀`. Then (`exists_primitive_integral_poly`) there is a polynomial
`P ∈ A₀[Y_a : a ∈ ι]` such that `α = P(y)` is integral over `A₀` and generates `K(y)` over `K`:

* the minimal polynomial `R ∈ A₀[T]` of `α` is monic and irreducible over `K`;
* every `y_a` satisfies `D_a · y_a = N_a(α)` with `D_a ∈ A₀ \ {0}` and `N_a ∈ A₀[T]`.

`exists_primitive_integral_poly_eval₂` is the special case `A₀ = k[X_j]`, `X_j ↦ x_j ∈ L`.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical nonZeroDivisors Polynomial IntermediateField

namespace Lib.HilbertModularForms.Silliman.Rationality

/-- Clearing denominators in an adjunction: every element of `K[s]` (`K = Frac A₀`) has a nonzero
`A₀`-multiple in `A₀[s]`. -/
theorem exists_smul_mem_adjoin_of_mem_adjoin_fractionRing {A₀ K L : Type*} [CommRing A₀]
    [IsDomain A₀] [Field K] [Algebra A₀ K] [IsFractionRing A₀ K] [Field L] [Algebra A₀ L]
    [Algebra K L] [IsScalarTower A₀ K L] (s : Set L) {z : L} (hz : z ∈ Algebra.adjoin K s) :
    ∃ d : A₀, d ≠ 0 ∧ d • z ∈ Algebra.adjoin A₀ s := by
  induction hz using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, one_ne_zero, by rw [one_smul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap k =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A₀) k
    have hb0 : algebraMap A₀ K b ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).mpr (nonZeroDivisors.ne_zero hb)
    refine ⟨b, nonZeroDivisors.ne_zero hb, ?_⟩
    have h : b • algebraMap K L (algebraMap A₀ K a / algebraMap A₀ K b) = algebraMap A₀ L a := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A₀ K L b, ← map_mul,
        mul_div_cancel₀ _ hb0, ← IsScalarTower.algebraMap_apply]
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    have h : (d₁ * d₂) • (x + y) = d₂ • (d₁ • x) + d₁ • (d₂ • y) := by
      rw [smul_add, mul_smul, mul_smul, smul_comm d₁ d₂ x]
    rw [h]
    exact add_mem (Subalgebra.smul_mem _ m₁ _) (Subalgebra.smul_mem _ m₂ _)
  | mul x y _ _ hx hy =>
    obtain ⟨d₁, h₁, m₁⟩ := hx
    obtain ⟨d₂, h₂, m₂⟩ := hy
    refine ⟨d₁ * d₂, mul_ne_zero h₁ h₂, ?_⟩
    rw [← smul_mul_smul_comm]
    exact mul_mem m₁ m₂

/-- **Integral polynomial primitive element.** For a finite family `y` of elements of a
characteristic-`0` field `L`, algebraic over an integrally closed subdomain `A₀`, some polynomial
expression `α = P(y)` over `A₀` is integral over `A₀` with minimal polynomial `R` irreducible
over `Frac A₀`, and every `y_a` is, up to a nonzero denominator `D_a ∈ A₀`, a polynomial
`N_a(α)` over `A₀`. -/
theorem exists_primitive_integral_poly {A₀ L : Type*} [CommRing A₀] [IsDomain A₀]
    [IsIntegrallyClosed A₀] [Field L] [CharZero L] [Algebra A₀ L] [FaithfulSMul A₀ L]
    {ι : Type*} [Finite ι] (y : ι → L) (hy : ∀ a, IsAlgebraic A₀ (y a)) :
    ∃ (P : MvPolynomial ι A₀) (R : A₀[X]) (D : ι → A₀) (N : ι → A₀[X]),
      R.Monic ∧ 0 < R.natDegree ∧ Irreducible (R.map (algebraMap A₀ (FractionRing A₀))) ∧
      Polynomial.aeval (MvPolynomial.aeval y P) R = 0 ∧
      ∀ a, D a ≠ 0 ∧
        algebraMap A₀ L (D a) * y a = Polynomial.aeval (MvPolynomial.aeval y P) (N a) := by
  let K := FractionRing A₀
  let _ : Algebra K L := FractionRing.liftAlgebra A₀ L
  have : IsScalarTower A₀ K L := FractionRing.isScalarTower_liftAlgebra A₀ L
  have : CharZero K := (algebraMap K L).charZero
  have hyK : ∀ a, IsAlgebraic K (y a) := fun a ↦ (IsFractionRing.isAlgebraic_iff A₀ K L).mp (hy a)
  let E : IntermediateField K L := IntermediateField.adjoin K (Set.range y)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨a, rfl⟩
    exact (hyK a).isIntegral)
  obtain ⟨β, hβ⟩ := Field.exists_primitive_element K E
  have hβK : IsAlgebraic K β := Algebra.IsAlgebraic.isAlgebraic β
  have hβKL : IsAlgebraic K (β : L) := IntermediateField.isAlgebraic_iff.mp hβK
  have hβmem : (β : L) ∈ Algebra.adjoin K (Set.range y) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (F := K) (S := Set.range y) (by
      rintro _ ⟨a, rfl⟩
      exact hyK a)]
    exact β.2
  obtain ⟨d, hd, hdmem⟩ := exists_smul_mem_adjoin_of_mem_adjoin_fractionRing (A₀ := A₀) _ hβmem
  obtain ⟨c, hc, hcint⟩ :=
    ((IsFractionRing.isAlgebraic_iff A₀ K L).mpr hβKL).exists_integral_multiple
  -- The integral primitive element `α = (d c) β ∈ A₀[y]`.
  let e : A₀ := d * c
  have he : e ≠ 0 := mul_ne_zero hd hc
  let α : L := e • (β : L)
  have hαint : IsIntegral A₀ α := by
    have h : α = d • (c • (β : L)) := mul_smul d c _
    rw [h]
    exact hcint.smul d
  have hαmem : α ∈ Algebra.adjoin A₀ (Set.range y) := by
    have h : α = c • (d • (β : L)) := by
      change (d * c) • (β : L) = _
      rw [mul_comm, mul_smul]
    rw [h]
    exact Subalgebra.smul_mem _ hdmem c
  rw [Algebra.adjoin_range_eq_range_aeval] at hαmem
  obtain ⟨P, hP⟩ := hαmem
  have hP' : MvPolynomial.aeval y P = α := hP
  have hβα : (β : L) = algebraMap K L (algebraMap A₀ K e)⁻¹ * α := by
    change (β : L) = _ * e • (β : L)
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A₀ K L e, ← mul_assoc, ← map_mul,
      inv_mul_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).mpr he), map_one,
      one_mul]
  have key : ∀ a, ∃ (D : A₀) (N : A₀[X]), D ≠ 0 ∧
      algebraMap A₀ L D * y a = Polynomial.aeval α N := by
    intro a
    have hya : y a ∈ E := IntermediateField.subset_adjoin K _ ⟨a, rfl⟩
    have hmem : (⟨y a, hya⟩ : E) ∈ K⟮β⟯.toSubalgebra := by
      rw [hβ]
      exact trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβK,
      Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hn' : Polynomial.aeval (β : L) n = y a := by
      have h := Polynomial.aeval_algHom_apply E.val β n
      rw [show (Polynomial.aeval β) n = (⟨y a, hya⟩ : E) from hn] at h
      exact h
    let n' : K[X] := n.comp (Polynomial.C (algebraMap A₀ K e)⁻¹ * Polynomial.X)
    have hn'α : Polynomial.aeval α n' = y a := by
      rw [Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← hβα, hn']
    obtain ⟨b, hb, hbN⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A₀) n'
    refine ⟨b, IsLocalization.integerNormalization (nonZeroDivisors A₀) n',
      nonZeroDivisors.ne_zero hb, ?_⟩
    rw [← Polynomial.aeval_map_algebraMap K, hbN, ← algebraMap_smul K b n', map_smul, hn'α,
      algebraMap_smul, Algebra.smul_def]
  choose D N hD hN using key
  refine ⟨P, minpoly A₀ α, D, N, minpoly.monic hαint, minpoly.natDegree_pos hαint, ?_, ?_,
    fun a ↦ ⟨hD a, ?_⟩⟩
  · rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hαint]
    exact minpoly.irreducible hαint.tower_top
  · rw [hP']
    exact minpoly.aeval A₀ α
  · rw [hP']
    exact hN a

/-- **Integral polynomial primitive element over `k[x]`.** Form of
`exists_primitive_integral_poly` for `A₀ = k[X_j]` embedded in a field `L` through algebraically
independent elements `x_j`, phrased with `eval₂` (no auxiliary algebra structure on `L`). -/
theorem exists_primitive_integral_poly_eval₂ {k L σ : Type*} [Field k] [Field L] [CharZero L]
    [Algebra k L] (x : σ → L)
    (hx : Function.Injective (MvPolynomial.eval₂Hom (algebraMap k L) x))
    {ι : Type*} [Finite ι] (y : ι → L)
    (hy : ∀ a, ∃ Q : (MvPolynomial σ k)[X], Q ≠ 0 ∧
      Q.eval₂ (MvPolynomial.eval₂Hom (algebraMap k L) x) (y a) = 0) :
    ∃ (α : L) (R : (MvPolynomial σ k)[X]) (D : ι → MvPolynomial σ k)
      (N : ι → (MvPolynomial σ k)[X]),
      α ∈ Algebra.adjoin k (Set.range x ∪ Set.range y) ∧
      R.Monic ∧ 0 < R.natDegree ∧
      Irreducible (R.map (algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)))) ∧
      R.eval₂ (MvPolynomial.eval₂Hom (algebraMap k L) x) α = 0 ∧
      ∀ a, D a ≠ 0 ∧ MvPolynomial.eval₂Hom (algebraMap k L) x (D a) * y a =
        (N a).eval₂ (MvPolynomial.eval₂Hom (algebraMap k L) x) α := by
  let φ : MvPolynomial σ k →+* L := MvPolynomial.eval₂Hom (algebraMap k L) x
  let _ : Algebra (MvPolynomial σ k) L := φ.toAlgebra
  have : FaithfulSMul (MvPolynomial σ k) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hx
  have hy' : ∀ a, IsAlgebraic (MvPolynomial σ k) (y a) := hy
  obtain ⟨P, R, D, N, hRm, hRpos, hRirr, hRα, hDN⟩ := exists_primitive_integral_poly y hy'
  refine ⟨MvPolynomial.aeval y P, R, D, N, ?_, hRm, hRpos, hRirr, hRα, hDN⟩
  have hx_mem : ∀ j, x j ∈ Algebra.adjoin k (Set.range x ∪ Set.range y) :=
    fun j ↦ Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)
  have hy_mem : ∀ a, y a ∈ Algebra.adjoin k (Set.range x ∪ Set.range y) :=
    fun a ↦ Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
  exact MvPolynomial.eval₂_mem (fun i _ ↦
    MvPolynomial.eval₂_mem (fun _ _ ↦ Subalgebra.algebraMap_mem _ _) hx_mem) hy_mem

end Lib.HilbertModularForms.Silliman.Rationality
