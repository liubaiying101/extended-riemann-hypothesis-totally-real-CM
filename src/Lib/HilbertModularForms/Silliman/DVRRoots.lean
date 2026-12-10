module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic

/-!
# Finite `ℤ_[p]`-DVR Root-of-Unity Extensions, Canonical Embeddings, and Non-Zerodivisor Powers

Shared `p`-adic DVR algebra lemmas:
1. `isAdicComplete_maximalIdeal_of_finite_padicInt`: every finite `ℤ_[p]`-DVR `O` is complete at
   `maximalIdeal O`.
2. `exists_finite_dvr_adjoin_roots`: adjoining a primitive `n`-th root of unity (`n > 0`) to any
   finite `ℤ_[p]`-DVR `O` produces a finite `ℤ_[p]`-DVR extension `O'` of `O`.
3. `exists_canonical_embedding_with_primRoot`: selecting a primitive `m`-th root `ζ : O` and an
   injective embedding `ιK : FractionRing O →+* ℂ` sending `ζ ↦ exp(2πi / m)`.
4. `exists_pow_p_mem_span_nzd`: for any finite `ℤ_[p]`-torsion-free `ℤ_[p]`-algebra `A` and
   non-zerodivisor `x ∈ A⁰`, there exists `m : ℕ` with `(p : A) ^ m ∈ Ideal.span {x}`.
-/

@[expose] public section

noncomputable section

open Lib.BrumerStark
open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman

variable {p : ℕ} [Fact p.Prime]

/-- Any finite `ℤ_[p]`-DVR `O` is complete at its maximal ideal. -/
theorem isAdicComplete_maximalIdeal_of_finite_padicInt (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] :
    IsAdicComplete (IsLocalRing.maximalIdeal O) O := by
  have : IsAdicComplete (Ideal.span {(p : O)}) O := isAdicComplete_span_prime_of_finite (p := p) O
  have hinj : Function.Injective (algebraMap ℤ_[p] O) := Ribet.algebraMap_padicInt_injective_of_dvr
  have hp0 : (p : O) ≠ 0 := fun h0 ↦
    (Nat.cast_ne_zero (R := ℤ_[p]).mpr (Fact.out : p.Prime).ne_zero)
      (hinj (by simpa using h0))
  have hp_mem : (p : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal O ▸ IsAdicComplete.le_jacobson (Ideal.span {(p : O)}))
      (Ideal.subset_span rfl)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨e, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have hmax : IsLocalRing.maximalIdeal O = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hϖ
  have hpow_le : IsLocalRing.maximalIdeal O ^ e ≤ Ideal.span {(p : O)} := by
    rw [hmax, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨(↑u⁻¹ : O), by rw [hu, mul_comm (u : O), mul_assoc, Units.mul_inv, mul_one]⟩
  have hp_le : Ideal.span {(p : O)} ^ 1 ≤ IsLocalRing.maximalIdeal O := by
    rw [pow_one, Ideal.span_singleton_le_iff_mem]; exact hp_mem
  exact IsAdicComplete.of_pow_le_of_pow_le (I := Ideal.span {(p : O)}) hpow_le hp_le

/-- Given a finite `ℤ_[p]`-DVR `O` and `n ≥ 1`, there exists a finite `ℤ_[p]`-DVR extension `O'`
of `O` containing a primitive `n`-th root of unity. -/
theorem exists_finite_dvr_adjoin_roots (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {n : ℕ} (hn : 0 < n) :
    ∃ (O' : Type) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
      (_ : Algebra ℤ_[p] O') (_ : Module.Finite ℤ_[p] O') (_ : Algebra O O')
      (_ : IsScalarTower ℤ_[p] O O') (_ : Module.Finite O O'),
      ∃ ζ : O', IsPrimitiveRoot ζ n := by
  let K := FractionRing O
  have hinjO : Function.Injective (algebraMap ℤ_[p] O) := Ribet.algebraMap_padicInt_injective_of_dvr
  have : CharZero O := ⟨fun a b h ↦ CharZero.cast_injective <| hinjO <| by simpa using h⟩
  have : CharZero K := ⟨fun a b h ↦ CharZero.cast_injective <|
    IsFractionRing.injective O K <| by simpa using h⟩
  let f : Polynomial K := Polynomial.X ^ n - 1
  let L := f.SplittingField
  let O' : Type := integralClosure O L
  have : IsAdicComplete (IsLocalRing.maximalIdeal O) O :=
    isAdicComplete_maximalIdeal_of_finite_padicInt (p := p) O
  have : HenselianRing O (IsLocalRing.maximalIdeal O) :=
    IsAdicComplete.henselianRing O (IsLocalRing.maximalIdeal O)
  have : IsDiscreteValuationRing O' := TauCeti.integralClosure.isDiscreteValuationRing_fractionRing O L
  have : Module.Finite O O' := TauCeti.IsIntegralClosure.finite_of_isAdicComplete O K L O'
  let _ : Algebra ℤ_[p] O' := ((algebraMap O O').comp (algebraMap ℤ_[p] O)).toAlgebra
  have : IsScalarTower ℤ_[p] O O' := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite ℤ_[p] O' := Module.Finite.trans O O'
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : L) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  classical
  have hsplit : Polynomial.Splits (f.map (algebraMap K L)) := Polynomial.SplittingField.splits f
  have hsep : (Polynomial.X ^ n - 1 : Polynomial L).Separable :=
    Polynomial.separable_X_pow_sub_C 1 (NeZero.ne (n : L)) one_ne_zero
  have hroots : ((Polynomial.X ^ n - 1 : Polynomial L).roots.toFinset).card = n := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      (Polynomial.Splits.natDegree_eq_card_roots (by simpa [f] using hsplit)).symm,
      show (Polynomial.X ^ n - 1 : Polynomial L) = Polynomial.X ^ n - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C]
  have hpoly0 : (Polynomial.X ^ n - 1 : Polynomial L) ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero hn (1 : L)
  let eR : rootsOfUnity n L ≃ (Polynomial.X ^ n - 1 : Polynomial L).roots.toFinset :=
    Equiv.ofBijective
      (fun u : rootsOfUnity n L ↦ ⟨((u : Lˣ) : L), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
          ← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).mp u.2, Units.val_one, sub_self]⟩)
      ⟨fun u v huv ↦ Subtype.ext (Units.ext (congrArg Subtype.val huv)), fun ⟨x, hx⟩ ↦ by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def,
          Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one, sub_eq_zero] at hx
        have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hn.ne'] at hx; exact zero_ne_one hx
        exact ⟨⟨Units.mk0 x hx0, (mem_rootsOfUnity n _).mpr (Units.ext (by simpa using hx))⟩, rfl⟩⟩
  let _ : Fintype (rootsOfUnity n L) := Fintype.ofEquiv _ eR.symm
  have hcard : Fintype.card (rootsOfUnity n L) = n := by
    rw [Fintype.card_congr eR, Fintype.card_coe, hroots]
  obtain ⟨ξL, hξL⟩ := IsCyclic.exists_generator (α := rootsOfUnity n L)
  have hord_eq : orderOf ξL = n := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hξL, Nat.card_eq_fintype_card, hcard]
  have hprimL : IsPrimitiveRoot (((ξL : Lˣ) : L)) n :=
    ⟨by rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity n _).mp ξL.2, Units.val_one],
     fun l hl ↦ by
      rw [← hord_eq]
      refine orderOf_dvd_of_pow_eq_one (Subtype.ext (Units.ext ?_))
      simpa [Subgroup.coe_pow] using hl⟩
  have hint : IsIntegral O (((ξL : Lˣ) : L)) :=
    ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by
      simp [hprimL.pow_eq_one]⟩
  let ζ : O' := ⟨((ξL : Lˣ) : L), hint⟩
  have hprimO' : IsPrimitiveRoot ζ n :=
    hprimL.of_map_of_injective (f := Subalgebra.val (integralClosure O L)) Subtype.val_injective
  exact ⟨O', inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ζ, hprimO'⟩

/-- Given a finite `ℤ_[p]`-DVR `O` containing a primitive `m`-th root of unity (`m > 0`), there
exist a primitive `m`-th root `ζ : O` and an injective embedding `ιK : FractionRing O →+* ℂ`
sending `ζ` to `exp(2πi / m)`. -/
theorem exists_canonical_embedding_with_primRoot (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] {m : ℕ} (hm : 0 < m)
    {ζ₀ : O} (hζ₀ : IsPrimitiveRoot ζ₀ m) :
    ∃ (ζ : O) (_ : IsPrimitiveRoot ζ m) (ιK : FractionRing O →+* ℂ),
      Function.Injective ιK ∧
      ιK (algebraMap O (FractionRing O) ζ) =
        Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨eℂ⟩ := nonempty_algClosure_fractionRing_ringEquiv_complex (p := p) O
  let ιK : FractionRing O →+* ℂ :=
    eℂ.toRingHom.comp (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O)))
  have hιK : Function.Injective ιK :=
    eℂ.injective.comp (algebraMap (FractionRing O) _).injective
  let ιO : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  have hιO : Function.Injective ιO := hιK.comp (IsFractionRing.injective O (FractionRing O))
  have hζ₀C : IsPrimitiveRoot (ιO ζ₀) m := hζ₀.map_of_injective hιO
  have hξC : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))) m :=
    Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨b, -, hb⟩ := hζ₀C.eq_pow_of_pow_eq_one hξC.pow_eq_one
  refine ⟨ζ₀ ^ b, ?_, ιK, hιK, by simpa [ιO, map_pow] using hb⟩
  have hmap : ιO (ζ₀ ^ b) = Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) := by
    simpa [map_pow] using hb
  exact (hmap ▸ hξC).of_map_of_injective hιO

/-- For any finite `ℤ_[p]`-torsion-free `ℤ_[p]`-algebra `A` and non-zerodivisor `x ∈ A⁰`, some
power `(p : A) ^ m` belongs to `Ideal.span {x}` (via Cayley–Hamilton over `ℤ_[p]`). -/
theorem exists_pow_p_mem_span_nzd {A : Type} [CommRing A] [Algebra ℤ_[p] A] [Module.Finite ℤ_[p] A]
    [Module.IsTorsionFree ℤ_[p] A] {x : A} (hx : x ∈ A⁰) :
    ∃ m : ℕ, (p : A) ^ m ∈ Ideal.span {x} := by
  have hInt : IsIntegral ℤ_[p] x := Algebra.IsIntegral.isIntegral x
  obtain ⟨P, hPmon, hPx⟩ := hInt
  -- Strip factors of `X` from `P` using `x ∈ A⁰`: since `P.Monic`, `P ≠ 0`.
  have hstrip : ∀ q : Polynomial ℤ_[p], q ≠ 0 → Polynomial.aeval x q = 0 →
      ∃ c : ℤ_[p], c ≠ 0 ∧ algebraMap ℤ_[p] A c ∈ Ideal.span {x} := by
    intro q
    induction hdeg : q.natDegree using Nat.strong_induction_on generalizing q with
    | ind d ih =>
      intro hq0 hqx
      by_cases hc0 : q.coeff 0 = 0
      · have hX : Polynomial.X ∣ q := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨r, hr⟩ := hX
        have hr0 : r ≠ 0 := fun h0 ↦ hq0 (by rw [hr, h0, mul_zero])
        have hrdeg : r.natDegree < d := by
          rw [← hdeg, hr, Polynomial.natDegree_X_mul hr0]; omega
        have hrx : Polynomial.aeval x r = 0 := by
          have h1 : x * Polynomial.aeval x r = 0 := by
            simpa [hr, map_mul, Polynomial.aeval_X] using hqx
          exact (mem_nonZeroDivisors_iff.mp hx).1 _ h1
        exact ih r.natDegree hrdeg r rfl hr0 hrx
      · refine ⟨q.coeff 0, hc0, ?_⟩
        obtain ⟨s, hs⟩ := Polynomial.X_dvd_iff.mpr (show (q - Polynomial.C (q.coeff 0)).coeff 0 = 0 by simp)
        have hqeq : q = Polynomial.C (q.coeff 0) + Polynomial.X * s := eq_add_of_sub_eq' hs
        have hev := congrArg (Polynomial.aeval x) hqeq
        rw [hqx, map_add, Polynomial.aeval_C, map_mul, Polynomial.aeval_X] at hev
        rw [Ideal.mem_span_singleton]
        exact ⟨-Polynomial.aeval x s, by linear_combination -hev⟩
  obtain ⟨c, hc0, hc_mem⟩ := hstrip P hPmon.ne_zero hPx
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hc0 PadicInt.irreducible_p
  refine ⟨m, ?_⟩
  have hcm : (p : A) ^ m = algebraMap ℤ_[p] A (↑u⁻¹ : ℤ_[p]) * algebraMap ℤ_[p] A c := by
    rw [← map_mul, hu, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
      map_pow, map_natCast]
  rw [hcm]
  exact Ideal.mul_mem_left _ _ hc_mem

end Lib.HilbertModularForms.Silliman
