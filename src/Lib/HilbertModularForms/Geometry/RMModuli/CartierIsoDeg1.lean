module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.RingTheory.DeRham.Differential
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Frobenius.AffineSpace
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

/-!
# Cartier isomorphism in degree 1: Frobenius twist and elementary Cartier classes

Sets up the diamond-free affine Frobenius twist `FrobTwist R A p hR = FrobBase R p hR ⊗[R] A`,
the relative Frobenius `relFrobHom : A^(p) →+* A`, degree-1 algebraic de Rham cohomology
`DeRhamH1 R A`, and proves all elementary Cartier-class identities (`[a^{p-1} da]` is closed,
additive modulo exact forms, obeys the Frobenius-twisted Leibniz rule, and vanishes on `R`) in all
prime characteristics `p` (incl. `p = 2`) over arbitrary (possibly singular) `𝔽_p`-bases `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

/-! ### Diamond-free Frobenius base and affine Frobenius twist -/

/-- Wrapper around `R` carrying the Frobenius `R`-algebra structure `r ↦ r ^ p`, so
`FrobBase R p hR ⊗[R] A` is the Frobenius twist `A^(p)` with zero instance diamonds. -/
structure FrobBase (R : Type u) [CommRing R] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) where
  /-- Underlying element of `R`. -/
  val : R

namespace FrobBase
variable {R : Type u} [CommRing R] {p : ℕ} [Fact p.Prime] {hR : (p : R) = 0}
/-- Underlying bijection `FrobBase R p hR ≃ R`. -/
def equiv : FrobBase R p hR ≃ R := ⟨FrobBase.val, FrobBase.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instCommRing : CommRing (FrobBase R p hR) := equiv.commRing
/-- Canonical ring isomorphism `FrobBase R p hR ≃+* R`. -/
def toRingEquiv : FrobBase R p hR ≃+* R := equiv.ringEquiv
instance instRingHomInvPair :
    RingHomInvPair (toRingEquiv (R := R) (p := p) (hR := hR)).toRingHom
      (toRingEquiv (R := R) (p := p) (hR := hR)).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (toRingEquiv (R := R) (p := p) (hR := hR))
instance instRingHomInvPairSymm :
    RingHomInvPair (toRingEquiv (R := R) (p := p) (hR := hR)).symm.toRingHom
      (toRingEquiv (R := R) (p := p) (hR := hR)).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (toRingEquiv (R := R) (p := p) (hR := hR))
/-- Frobenius `R`-algebra structure on `FrobBase R p hR`, via `r ↦ r ^ p`. -/
instance instAlgebra : Algebra R (FrobBase R p hR) :=
  ((toRingEquiv (hR := hR)).symm.toRingHom.comp (TauCeti.powRingHom R p hR)).toAlgebra
end FrobBase

/-- Wrapper around `A` carrying the `p`-th power `R`-algebra structure `r ↦ (algebraMap R A r)^p`. -/
structure FrobTarget (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) where
  /-- Underlying element of `A`. -/
  val : A

namespace FrobTarget
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {p : ℕ} [Fact p.Prime] {hR : (p : R) = 0}
/-- Underlying bijection `FrobTarget R A p hR ≃ A`. -/
def equiv : FrobTarget R A p hR ≃ A := ⟨FrobTarget.val, FrobTarget.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
instance instCommRing : CommRing (FrobTarget R A p hR) := equiv.commRing
/-- Canonical ring isomorphism `FrobTarget R A p hR ≃+* A`. -/
def toRingEquiv : FrobTarget R A p hR ≃+* A := equiv.ringEquiv
/-- Frobenius `R`-algebra structure `r ↦ (algebraMap R A r)^p` on `FrobTarget R A p hR`. -/
instance instAlgebra : Algebra R (FrobTarget R A p hR) :=
  ((toRingEquiv (R := R) (A := A) (hR := hR)).symm.toRingHom.comp
    ((TauCeti.powRingHom A p (by simpa using congrArg (algebraMap R A) hR)).comp
      (algebraMap R A))).toAlgebra
end FrobTarget

section AffineCartier

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]
  (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)

/-- The affine Frobenius twist `A^(p) = FrobBase R p hR ⊗[R] A`. -/
abbrev FrobTwist : Type u :=
  FrobBase R p hR ⊗[R] A

/-- The affine relative Frobenius ring homomorphism `F_{A/R} : A^(p) →+* A`, sending
`⟨r⟩ ⊗ₜ a ↦ (algebraMap R A r) * a ^ p`. -/
def relFrobHom : FrobTwist R A p hR →+* A :=
  let f : FrobBase R p hR →ₐ[R] FrobTarget R A p hR :=
    { toRingHom := (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).symm.toRingHom.comp
        ((algebraMap R A).comp (FrobBase.toRingEquiv (hR := hR)).toRingHom)
      commutes' := fun r ↦ by
        apply (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).injective
        simp [RingHom.algebraMap_toAlgebra, TauCeti.powRingHom_apply, map_pow] }
  let g : A →ₐ[R] FrobTarget R A p hR :=
    { toRingHom := (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).symm.toRingHom.comp
        (TauCeti.powRingHom A p (by simpa using congrArg (algebraMap R A) hR))
      commutes' := fun _ ↦ rfl }
  (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).toRingHom.comp
    (Algebra.TensorProduct.lift f g (fun _ _ ↦ mul_comm _ _)).toRingHom

/-! ### Degree-1 de Rham cohomology `H¹(Ω•_{A/R})` -/

/-- Closed 1-forms `Z¹(Ω•_{A/R}) = ker (d¹ : Ω¹_{A/R} → Ω²_{A/R})`. -/
abbrev deRhamCycles1 : Submodule R (Forms R A 1) := LinearMap.ker (TauCeti.DeRham.d R A 1)
/-- Exact 1-forms `B¹(Ω•_{A/R}) = range (d⁰ : Ω⁰_{A/R} → Ω¹_{A/R})`. -/
abbrev deRhamBoundaries1 : Submodule R (Forms R A 1) := LinearMap.range (TauCeti.DeRham.d R A 0)
/-- Exact 1-forms are closed (`d¹ ∘ d⁰ = 0`). -/
theorem deRhamBoundaries1_le_cycles1 : deRhamBoundaries1 R A ≤ deRhamCycles1 R A := by
  rintro _ ⟨ω, rfl⟩
  exact TauCeti.DeRham.d_d ω
/-- Degree-1 algebraic de Rham cohomology `H¹(Ω•_{A/R}) = Z¹ / B¹`. -/
abbrev DeRhamH1 : Type u :=
  deRhamCycles1 R A ⧸ (deRhamBoundaries1 R A).submoduleOf (deRhamCycles1 R A)
/-- Canonical quotient map `Z¹(Ω•_{A/R}) →ₗ[R] H¹(Ω•_{A/R})`. -/
abbrev deRhamH1Mk : deRhamCycles1 R A →ₗ[R] DeRhamH1 R A := Submodule.mkQ _

/-- Evaluation of `relFrobHom` on pure tensors `r ⊗ₜ a`. -/
theorem relFrobHom_tmul (r : FrobBase R p hR) (a : A) :
    relFrobHom R A p hR (r ⊗ₜ[R] a) = algebraMap R A r.val * a ^ p := by
  rw [relFrobHom]
  dsimp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  erw [Algebra.TensorProduct.lift_tmul]
  rw [map_mul]
  change (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR))
      ((FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).symm
        (algebraMap R A (FrobBase.toRingEquiv r))) *
    (FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR))
      ((FrobTarget.toRingEquiv (R := R) (A := A) (hR := hR)).symm
        (TauCeti.powRingHom A p (by simpa using congrArg (algebraMap R A) hR) a)) = _
  simp [TauCeti.powRingHom_apply, FrobBase.toRingEquiv, FrobBase.equiv]
  rfl

/-- Every element in the image of `relFrobHom` has vanishing Kähler differential. -/
theorem D_relFrobHom (x : FrobTwist R A p hR) :
    KaehlerDifferential.D R A (relFrobHom R A p hR x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul r a =>
    rw [relFrobHom_tmul, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero,
      Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, hR, zero_smul, smul_zero]

private lemma wedgeLeft_zero (n : ℕ) (η : Forms R A n) :
    TauCeti.ExteriorAlgebra.wedgeLeft (0 : Ω[A⁄R]) n η = 0 :=
  Subtype.ext (by simp)

/-- Multiplication by `relFrobHom x` preserves closed 1-forms (`d(a^p) = 0`). -/
theorem relFrobHom_smul_mem_cycles1
    (x : FrobTwist R A p hR) {ω : Forms R A 1} (hω : ω ∈ deRhamCycles1 R A) :
    relFrobHom R A p hR x • ω ∈ deRhamCycles1 R A := by
  rw [LinearMap.mem_ker, TauCeti.DeRham.d_smul, D_relFrobHom R A p hR x, wedgeLeft_zero,
    zero_add, LinearMap.mem_ker.mp hω, smul_zero]

/-- Multiplication by `relFrobHom x` preserves exact 1-forms (`a^p d(b) = d(a^p b)`). -/
theorem relFrobHom_smul_mem_boundaries1
    (x : FrobTwist R A p hR) {ω : Forms R A 1} (hω : ω ∈ deRhamBoundaries1 R A) :
    relFrobHom R A p hR x • ω ∈ deRhamBoundaries1 R A := by
  obtain ⟨η, rfl⟩ := hω
  refine ⟨relFrobHom R A p hR x • η, ?_⟩
  rw [TauCeti.DeRham.d_smul, D_relFrobHom R A p hR x, wedgeLeft_zero, zero_add]

/-- The elementary closed 1-form `a^{p-1} da ∈ Forms R A 1`. -/
def cartierElemForm (a : A) : Forms R A 1 :=
  (exteriorPower.oneEquiv A Ω[A⁄R]).symm (a ^ (p - 1) • KaehlerDifferential.D R A a)

omit [Fact p.Prime] in
/-- `a^{p-1} da` is closed in `Ω•_{A/R}` in all char `p` (including `p = 2`). -/
theorem cartierElemForm_mem_cycles1 (a : A) :
    cartierElemForm R A p a ∈ deRhamCycles1 R A := by
  have helem : cartierElemForm R A p a = elementary R (a ^ (p - 1)) ![a] := by
    apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
    simp [cartierElemForm, elementary_def, exteriorPower.oneEquiv_ιMulti]
  rw [LinearMap.mem_ker, helem, d_elementary]
  have hD : KaehlerDifferential.D R A (a ^ (p - 1)) =
      (((p - 1 : ℕ) : A) * a ^ (p - 1 - 1)) • KaehlerDifferential.D R A a := by
    rw [Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A, smul_smul]
  rw [hD, ← Fin.update_cons_zero (0 : Ω[A⁄R]) _ _, AlternatingMap.map_update_smul,
    Fin.update_cons_zero, AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1)
      (by simp) Fin.zero_ne_one, smul_zero]

/-- Class `[a^{p-1} da] ∈ H¹(Ω•_{A/R})`. -/
def cartierElemClass (a : A) : DeRhamH1 R A :=
  deRhamH1Mk R A ⟨cartierElemForm R A p a, cartierElemForm_mem_cycles1 R A p a⟩

/-- Additivity of `a ↦ [a^{p-1} da]` modulo exact 1-forms (incl. `p = 2`). -/
theorem cartierElemClass_add (a b : A) :
    cartierElemClass R A p (a + b) = cartierElemClass R A p a + cartierElemClass R A p b := by
  have hp : p.Prime := Fact.out
  let S : A := ∑ k ∈ Finset.Ico 1 p, ((p.choose k / p : ℕ) : A) * a ^ k * b ^ (p - k)
  have hDS : KaehlerDifferential.D R A S =
      (a + b) ^ (p - 1) • KaehlerDifferential.D R A (a + b) -
        a ^ (p - 1) • KaehlerDifferential.D R A a -
        b ^ (p - 1) • KaehlerDifferential.D R A b := by
    have hndvd_fac : ∀ n < p, ¬ p ∣ Nat.factorial n := by
      intro n hn
      induction n with
      | zero => rw [Nat.factorial_zero]; exact hp.not_dvd_one
      | succ n ih =>
        rw [Nat.factorial_succ, hp.dvd_mul]
        rintro (h | h)
        · exact absurd (Nat.le_of_dvd (Nat.succ_pos n) h) (by omega)
        · exact ih (by omega) h
    have hdvd_choose (k : ℕ) (hk : k ∈ Finset.Ico 1 p) : p ∣ p.choose k := by
      rw [Finset.mem_Ico] at hk
      have h1 : p ∣ p.choose k * (Nat.factorial k * Nat.factorial (p - k)) := by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk.2.le]
        exact Nat.dvd_factorial hp.pos le_rfl
      refine (hp.dvd_mul.mp h1).resolve_right fun h ↦ ?_
      rcases hp.dvd_mul.mp h with h2 | h2
      · exact hndvd_fac k hk.2 h2
      · exact hndvd_fac (p - k) (by omega) h2
    have hchoose_mul (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
        n.choose m * m = n * (n - 1).choose (m - 1) := by
      apply Nat.eq_of_mul_eq_mul_right
        (Nat.mul_pos (Nat.factorial_pos (m - 1)) (Nat.factorial_pos (n - m)))
      calc n.choose m * m * ((m - 1).factorial * (n - m).factorial)
          = n.choose m * (m * (m - 1).factorial) * (n - m).factorial := by ring
        _ = n.choose m * m.factorial * (n - m).factorial := by
          rw [Nat.mul_factorial_pred (by omega)]
        _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hmn
        _ = n * (n - 1).factorial := (Nat.mul_factorial_pred (by omega)).symm
        _ = n * ((n - 1).choose (m - 1) * (m - 1).factorial * ((n - 1) - (m - 1)).factorial) := by
          rw [Nat.choose_mul_factorial_mul_factorial (Nat.sub_le_sub_right hmn 1)]
        _ = n * (n - 1).choose (m - 1) * ((m - 1).factorial * (n - m).factorial) := by
          rw [show (n - 1) - (m - 1) = n - m from by omega]; ring
    have hk1 (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
        p.choose k / p * k = (p - 1).choose (k - 1) := by
      have hdvd := hdvd_choose k hk
      rw [Finset.mem_Ico] at hk
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd, hchoose_mul p k hk.1 hk.2.le]
    have hk2 (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
        p.choose k / p * (p - k) = (p - 1).choose k := by
      have hdvd := hdvd_choose k hk
      rw [Finset.mem_Ico] at hk
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [← mul_assoc, Nat.mul_div_cancel' hdvd, ← Nat.choose_symm hk.2.le,
        hchoose_mul p (p - k) (by omega) (Nat.sub_le p k),
        show p - k - 1 = (p - 1) - k from by omega, Nat.choose_symm (by omega)]
    have hterm (k : ℕ) (hk : k ∈ Finset.Ico 1 p) :
        KaehlerDifferential.D R A (((p.choose k / p : ℕ) : A) * a ^ k * b ^ (p - k)) =
          (((p - 1).choose (k - 1) : A) * a ^ (k - 1) * b ^ (p - k)) • KaehlerDifferential.D R A a +
          (((p - 1).choose k : A) * a ^ k * b ^ (p - k - 1)) • KaehlerDifferential.D R A b := by
      rw [mul_assoc, Derivation.leibniz, Derivation.map_natCast, smul_zero, add_zero,
        Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
        ← Nat.cast_smul_eq_nsmul A, ← Nat.cast_smul_eq_nsmul A, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul, smul_smul, smul_smul, add_comm]
      refine congrArg₂ (· + ·) (congrArg (· • KaehlerDifferential.D R A a) ?_)
        (congrArg (· • KaehlerDifferential.D R A b) ?_)
      · rw [← hk1 k hk]; push_cast; ring
      · rw [← hk2 k hk]; push_cast; ring
    rw [map_sum, Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.Ico 1 p,
        (((p - 1).choose (k - 1) : A) * a ^ (k - 1) * b ^ (p - k)) =
        (a + b) ^ (p - 1) - a ^ (p - 1) := by
      have hbij : ∑ k ∈ Finset.Ico 1 p,
          (((p - 1).choose (k - 1) : A) * a ^ (k - 1) * b ^ (p - k)) =
          ∑ j ∈ Finset.range (p - 1),
            ((p - 1).choose j : A) * a ^ j * b ^ (p - 1 - j) :=
        Finset.sum_bij (fun k _ ↦ k - 1)
          (fun _ hk ↦ Finset.mem_range.2 (by rw [Finset.mem_Ico] at hk; omega))
          (fun _ hk₁ _ hk₂ h ↦ by rw [Finset.mem_Ico] at hk₁ hk₂; omega)
          (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.2 ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
            Nat.add_sub_cancel j 1⟩)
          (fun _ hk ↦ by rw [Finset.mem_Ico] at hk; congr 2; omega)
      have hpow : (a + b) ^ (p - 1) =
          ∑ j ∈ Finset.range (p - 1), ((p - 1).choose j : A) * a ^ j * b ^ (p - 1 - j) +
            a ^ (p - 1) := by
        conv_lhs => rw [add_pow, ← Nat.sub_add_cancel hp.one_le, Finset.sum_range_succ,
          Nat.sub_add_cancel hp.one_le]
        simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
        exact congrArg (· + a ^ (p - 1)) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [hpow, add_sub_cancel_right, hbij]
    have hsum2 : ∑ k ∈ Finset.Ico 1 p,
        (((p - 1).choose k : A) * a ^ k * b ^ (p - k - 1)) =
        (a + b) ^ (p - 1) - b ^ (p - 1) := by
      have hpow : (a + b) ^ (p - 1) = b ^ (p - 1) + ∑ k ∈ Finset.Ico 1 p,
          ((p - 1).choose k : A) * a ^ k * b ^ (p - 1 - k) := by
        rw [add_pow, Finset.range_eq_Ico, Nat.sub_add_cancel hp.one_le,
          Finset.sum_eq_sum_Ico_succ_bot hp.pos]
        simp only [pow_zero, one_mul, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one]
        exact congrArg (b ^ (p - 1) + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
      rw [show (∑ k ∈ Finset.Ico 1 p, ((p - 1).choose k : A) * a ^ k * b ^ (p - k - 1)) =
        ∑ k ∈ Finset.Ico 1 p, ((p - 1).choose k : A) * a ^ k * b ^ (p - 1 - k) from
          Finset.sum_congr rfl fun _ _ ↦ by rw [Nat.sub_right_comm], hpow, add_sub_cancel_left]
    rw [← Finset.sum_smul, ← Finset.sum_smul, hsum1, hsum2, map_add, smul_add, sub_smul, sub_smul]
    abel
  have hmem : cartierElemForm R A p (a + b) - cartierElemForm R A p a - cartierElemForm R A p b ∈
      deRhamBoundaries1 R A := by
    refine ⟨(exteriorPower.zeroEquiv A Ω[A⁄R]).symm S, ?_⟩
    apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
    rw [TauCeti.DeRham.oneEquiv_d_zeroEquiv_symm, hDS]
    simp [cartierElemForm]
  have hsub : deRhamH1Mk R A ⟨cartierElemForm R A p (a + b) - cartierElemForm R A p a -
      cartierElemForm R A p b,
      sub_mem (sub_mem (cartierElemForm_mem_cycles1 R A p (a + b))
        (cartierElemForm_mem_cycles1 R A p a)) (cartierElemForm_mem_cycles1 R A p b)⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hmem
  rw [show (⟨cartierElemForm R A p (a + b) - cartierElemForm R A p a - cartierElemForm R A p b, _⟩ :
      deRhamCycles1 R A) =
    ⟨cartierElemForm R A p (a + b), cartierElemForm_mem_cycles1 R A p (a + b)⟩ -
    ⟨cartierElemForm R A p a, cartierElemForm_mem_cycles1 R A p a⟩ -
    ⟨cartierElemForm R A p b, cartierElemForm_mem_cycles1 R A p b⟩ from rfl,
    map_sub, map_sub, sub_eq_zero, sub_eq_iff_eq_add] at hsub
  dsimp only [cartierElemClass]
  rw [hsub, add_comm]

include hR in
/-- `a^p • cartierElemForm b` is closed (`p = 2` safe). -/
theorem pow_smul_cartierElemForm_mem_cycles1 (a b : A) :
    a ^ p • cartierElemForm R A p b ∈ deRhamCycles1 R A := by
  have h1 : relFrobHom R A p hR ((1 : FrobBase R p hR) ⊗ₜ[R] a) = a ^ p := by
    rw [relFrobHom_tmul]; change algebraMap R A 1 * a ^ p = a ^ p; simp
  rw [← h1]
  exact relFrobHom_smul_mem_cycles1 R A p hR _ (cartierElemForm_mem_cycles1 R A p b)

/-- Leibniz rule: `[(ab)^{p-1} d(ab)] = [b^p a^{p-1} da] + [a^p b^{p-1} db]` in `H¹(Ω•_{A/R})`. -/
theorem cartierElemClass_mul (a b : A) :
    cartierElemClass R A p (a * b) =
      deRhamH1Mk R A ⟨b ^ p • cartierElemForm R A p a,
          pow_smul_cartierElemForm_mem_cycles1 R A p hR b a⟩ +
      deRhamH1Mk R A ⟨a ^ p • cartierElemForm R A p b,
          pow_smul_cartierElemForm_mem_cycles1 R A p hR a b⟩ := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  have hform : cartierElemForm R A p (a * b) =
      b ^ p • cartierElemForm R A p a + a ^ p • cartierElemForm R A p b := by
    apply (exteriorPower.oneEquiv A Ω[A⁄R]).injective
    simp only [cartierElemForm, map_add, map_smul, LinearEquiv.apply_symm_apply,
      Derivation.leibniz, mul_pow, smul_add, smul_smul]
    have hpa : a ^ (p - 1) * b ^ (p - 1) * a = a ^ p * b ^ (p - 1) := by
      rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hp]
    have hpb : a ^ (p - 1) * b ^ (p - 1) * b = b ^ p * a ^ (p - 1) := by
      rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hp, mul_comm (b ^ p)]
    rw [hpa, hpb, add_comm]
  dsimp only [cartierElemClass]
  rw [← map_add]; congr 1; exact Subtype.ext hform

omit [Fact p.Prime] in
/-- Vanishing of `cartierElemClass` on base-ring scalars `R`. -/
theorem cartierElemClass_algebraMap (r : R) :
    cartierElemClass R A p (algebraMap R A r) = 0 := by
  have h0 : cartierElemForm R A p (algebraMap R A r) = 0 := by
    simp [cartierElemForm]
  rw [cartierElemClass, ← map_zero (deRhamH1Mk R A)]
  congr 1; exact Subtype.ext h0

/-- Global smooth scheme covering via étale coordinates over affine space for gluing the degree-1
Cartier isomorphism across smooth morphisms `π : X ⟶ S`. -/
theorem exists_etale_chart_cover_of_smooth {X S : Scheme.{u}} (π : X ⟶ S) [Smooth π]
    (hS : (p : Γ(S, ⊤)) = 0) :
    ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (n : ℕ)
      (g : U.toScheme ⟶ 𝔸(ULift.{u} (Fin n); S)),
      Etale g ∧ g ≫ 𝔸(ULift.{u} (Fin n); S) ↘ S = U.ι ≫ π ∧
      Flat ((U.ι ≫ π).relativeFrobenius p hS) := by
  intro x
  obtain ⟨U, _, hxU, n, g, hg_etale, hg_over⟩ := Smooth.exists_etale_affineSpace π x
  exact ⟨U, hxU, n, g, hg_etale, hg_over,
    AlgebraicGeometry.AffineSpace.flat_relativeFrobenius_of_etale hS g hg_over⟩

end AffineCartier

end Lib.HilbertModularForms.Geometry.RMModuli
