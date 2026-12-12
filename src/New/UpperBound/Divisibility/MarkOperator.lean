module

import Mathlib.Data.Rat.Cast.OfScientific
import Std.Tactic.BVDecide.Normalize.BitVec
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.CycleBounds
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.ThetaLift.FrobeniusCycle.DivisorConstant
public import New.UpperBound.Divisibility.MarkedPrimes
public import New.UpperBound.ElementaryDivisors.ElementaryDivisorTheorem
import New.Reduction.Data.Sizes
import New.UpperBound.Divisibility.HeckeEdges

/-!
# Elementary divisors of one scaled Hecke operator on the integral source forms

Let `l` be a place of a marked set `Λ` above a prime `p`, and write `o₀ = D.o₀ p`. This file
applies the theorem on elementary divisors, `New.FrobeniusCycle.elementary_divisors`, to the
normalised Hecke operator `New.Data.IsMarked.scaledHeckeOperator` at `l`, acting on the integral
source forms `New.Data.integralSourceForms`. The a-places that induce `l` or its conjugate form one
orbit under the place named by `-p ^ o₀` (`New.Data.exists_orbit_of_mem_aPlaces`), where the place
named by an integer acts on infinite places by multiplication. This orbit gives a Frobenius cycle.

## Main definitions and results

* `New.Data.IsMarked.exists_frobeniusCycle`: such a Frobenius cycle exists.
* `New.Data.IsMarked.isOntoUpToColength_scaledHeckeOperator`: the operator keeps the integral source
  forms and is onto modulo `p ^ j₀` up to a bounded colength.

Notions from other files:
* `Module.End.IsOntoUpToColength`: The endomorphism `y` keeps `M`, and for some natural number `i ≤ c` the
  sum `y (M) + p ^ j₀ • M` has index dividing `p ^ i` in `M` (in the sense of `Submodule.ColengthDvd`):
  `y` is onto on `M` modulo `p ^ j₀` up to an index `p ^ i`.
* `New.Data.IsMarked`: a marked set `Λ` of primes of `E` is disjoint from its complex conjugate,
  each of its primes is induced by an a-place (an element of `D.aPlaces`), `p` is exceptional
  (`New.Data.IsExceptional`), and `p` is below `D.x₁` and not split in the imaginary quadratic
  field.
* `New.Data.integralSourceForms`: the module of the elements of `D.SourceForm` of gauge at most `1`.
* `New.FrobeniusCycle`: ring maps `T.embedding i : W → R` for `i` in `ℤ/N`, alternately even and
  odd, with `T.embedding (i + 1) ≡ T.embedding i ^ P` modulo `p`, where `P = p ^ frobExp` and the
  residue field of `W` has `P ^ N` elements.

## Relation to the literature

An integrally scaled Hecke operator above p, acting on forms at a-places linked in a circle by
Frobenius and conjugation, has elementary divisors of small mean exponent outside a small share. So
using it once per theta lift, to keep divisibility when the partner of an a-place is an a-place,
costs little colength. Slopes of T_p of at most about k/(p+1) for GL(2) over Q and regular p, and
integral scalings of Hecke operators, are known. Related work: Arsovski, Limiting measures of
supersingularities, 2019; Liu–Truong–Xiao–Zhao, Slopes of modular forms and geometry of eigencurves,
2023; Fakhruddin–Pilloni, Hecke operators and the coherent cohomology of Shimura varieties, 2021.
-/

@[expose] public section

namespace New.General.Data
open New

open Finset ZMod Nat Columns _root_.New.Parameters _root_.New.General.Parameters RingHom Module Real IsLocalization AtPrime NumberField

/-- Let `T` be a Frobenius cycle with `N` letters: a cycle of `N` ring maps from a local ring `W`,
each congruent modulo the prime `p = T.p` to the `P`-th power of the one before, with
`P = p ^ T.frobExp`; put `q = P ^ N`, the size of the residue field. Let `13 ≤ p < D.x₁`, let
`T.frobExp ≤ r`, where `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`,
let `N` be at most the number of infinite places, and let `D.m ≤ T.frobExp * N`. With `k = D.k`,
`a = D.a` and `θ = 1 / (m ^ 2 f)` for the numerical parameters `m = D.m`, `f = D.f` of the data, the
size conditions `IsLargeDegree` then hold: `0 < r`, `2 r ≤ k`, `0 < θ ≤ 1`, `a ^ 4 ≤ q` and
`(N k log q / θ) ^ 5 P ^ (3 r) ≤ a`. -/
theorem isLargeDegree_of_le_card {P : Parameters} (D : Data P) {N : ℕ} {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O) (h13 : 13 ≤ T.p)
    (hp : T.p < D.x₁)
    (hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p)
    (hN_le : N ≤ Fintype.card D.Φ) (hm_le : D.m ≤ T.frobExp * N) :
    T.IsLargeDegree D.k D.a (D.ceilLogLifts T.p) (1 / (D.m ^ 2 * D.f)) := by
  have hq : T.q = T.p ^ (T.frobExp * N) := (pow_mul _ _ _).symm
  have hsq : Real.exp (D.logX / 2) ^ 2 = D.x := by rw [sq, ← Real.exp_add, add_halves]
  have hsmall : Real.log D.x₁ ^ 6 ≤ Real.log D.b := by
    rw [Real.log_exp, Real.log_exp,
      ← Real.log_le_log_iff (pow_pos (HasLogBound.pos D) 6) (HasLogBound.pos D)]
    simpa only [Real.log_pow, Nat.cast_ofNat] using D.log_logX₁_le_log_logB
  obtain ⟨h₁, h₂, ⟨h₃, h₄⟩, h₅, h₆⟩ := TauCeti.OneSidedBound.frobenius_cycle_degree_bounds
    (x := D.x) (x₁ := D.x₁) (b := D.b) (m := D.m) (k := D.k) (f := D.f) (n := N)
    (p := T.p) (e := T.frobExp)
    D.le_of_hasLogBound (Real.exp_pos D.logB) hsmall
    (by rw [Real.log_exp]; exact D.le_of_hasLogBound)
    (hsq.symm.trans_le (pow_le_pow_left₀ (Real.exp_pos _).le D.m_mem.1 2))
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) D.m_mem.2 2).trans_eq
      (by rw [mul_pow, hsq, show (2 : ℝ) ^ 2 = 4 by norm_num]))
    D.le_of_hasLogBound D.le_of_hasLogBound D.le_of_hasLogBound
    hN_le (by omega) hp.le hfrobExp_le hm_le
  exact ⟨h₁, h₂, h₃, h₄,
    by rw [← Nat.cast_le (α := ℝ), Nat.cast_pow, D.cast_a, hq, Nat.cast_pow]; exact h₅,
    by simpa only [D.cast_a, hq, Nat.cast_pow, ceilLogLifts] using h₆⟩

/-- For a Frobenius cycle with `N = ℓ + ℓ` letters, prime `p = T.p` and `P = p ^ T.frobExp`,
where `r = D.ceilLogLifts p` is the least natural number with `D.m ≤ p ^ r`, the divisor constant
`c = T.divisorConstant D.k a r = N a (P ^ (-2 r) + r ^ 2 / (k P))` for `k = D.k` and `a = D.a`
satisfies `3 c ≤ 12 a ℓ / (m p)`, with `m = D.m`. -/
theorem three_mul_divisorConstant_le {P : Parameters} (D : Data P) {N ℓ : ℕ} {W O : Type}
    [CommRing W] [IsLocalRing W] [CommRing O] (T : FrobeniusCycle N W O)
    (hℓ : ℓ + ℓ = N) :
    3 * T.divisorConstant D.k D.a (D.ceilLogLifts T.p) ≤ 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
  have : Fact T.p.Prime := ⟨T.prime⟩
  let cycle : TauCeti.FrobeniusCycle W O N :=
    { p := T.p
      prime := T.prime
      e := T.frobExp
      five_le_pow := T.five_le_P
      ι := T.embedding
      isEven := T.isEven
      isEven_add_one := T.isEven_succ
      w := T.sqrtPrime
      w_sq := T.sqrtPrime_sq
      card_residueField := T.card_residueField
      dvd_ι_add_one_sub_pow := T.frobenius_congr }
  have hm : 1 < D.m := lt_of_lt_of_le (by decide) D.ten_thousand_le_m
  have hk : D.m * (D.ceilLogLifts T.p) ^ 2 ≤ D.k := D.nat_le_of_hasLogBound
  -- Tau Ceti bounds each term in the divisor constant's bracket by `1 / (m p)`.
  calc 3 * T.divisorConstant D.k D.a (D.ceilLogLifts T.p)
      ≤ 6 * (N : ℝ) * D.a / (D.m * T.p) := by
        simpa only [FrobeniusCycle.divisorConstant, TauCeti.FrobeniusCycle.divisorConstant_def,
          TauCeti.FrobeniusCycle.P_def, ceilLogLifts] using
          cycle.three_mul_divisorConstant_le D.a hm hk
    _ = 12 * (D.a * ℓ : ℕ) / (D.m * T.p) := by
      rw [show (N : ℝ) = ℓ + ℓ by exact_mod_cast hℓ.symm]
      push_cast
      ring

/-- Let `p` be inert in `K`, let `o₀ = D.o₀ p` be odd, and let `τ` be an `a`-place. Write
`o_τ = minimalPeriod (cF s p) τ` and `N = o_τ / o₀`. Then `o₀ ∣ o_τ`, `0 < N`, `N ≤ card D.Φ`,
and there is an injective family `t : ZMod N → D.Φ` stepping by `P.partner D.towerExp p o₀` whose
range consists of exactly the `a`-places inducing `inducedPlace τ` or its conjugate. -/
theorem exists_orbit_of_mem_aPlaces {P : Parameters} {p : ℕ} (D : Data P) [Fact p.Prime]
    [PadicPlace p]
    (h_inert : chiK P.d p = -1) (ho₀_odd : Odd (D.o₀ p)) {τ : D.Φ} (hτ : τ ∈ D.aPlaces) :
    let o_τ : ℕ := Function.minimalPeriod (P.cF D.towerExp p) τ
    let N : ℕ := o_τ / D.o₀ p
    o_τ = D.o₀ p * N ∧ 0 < N ∧ N ≤ Fintype.card D.Φ ∧
    ∃ t : ZMod N → D.Φ,
      t.Injective ∧
      (∀ i : ZMod N, t (i + 1) = P.partner D.towerExp p (D.o₀ p) (t i)) ∧
      ∀ σ : D.Φ,
        σ ∈ Set.range t ↔
          σ ∈ D.aPlaces ∧
          (inducedPlace σ = inducedPlace τ ∨ inducedPlace σ = star (inducedPlace τ)) := by
  set o : ℕ := D.o₀ p with ho_def
  set o_τ : ℕ := Function.minimalPeriod (P.cF D.towerExp p) τ with hoτ_def
  set N : ℕ := o_τ / o with hN_def
  have hres (i : ℕ) (σ : D.Φ) : P.resM'' D.towerExp ((P.cF D.towerExp p ^ i) σ) =
      (P.cFM D.towerExp p ^ i) (P.resM'' D.towerExp σ) := by
    induction i with
    | zero => simp
    | succ k ih =>
      rw [_root_.pow_succ', _root_.pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        P.resM''_cF, ih]
  have h_aPlace_iff (i : ℕ) : (P.cF D.towerExp p ^ i) τ ∈ D.aPlaces ↔ o ∣ i := by
    rw [aPlaces, P.mem_aPlaces D.towerExp, hres, (P.mem_aPlaces D.towerExp).1 hτ, Equiv.Perm.coe_pow,
      ho_def, o₀]
    exact Function.isPeriodicPt_iff_minimalPeriod_dvd
  have ho_τ_pos : 0 < o_τ := by
    refine Function.minimalPeriod_pos_of_mem_periodicPts
      ⟨orderOf (P.cF D.towerExp p), orderOf_pos _, ?_⟩
    change (P.cF D.towerExp p)^[orderOf (P.cF D.towerExp p)] τ = τ
    rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
    rfl
  have ho_dvd : o ∣ o_τ := by
    have hfix : (P.cF D.towerExp p ^ o_τ) τ = τ := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    exact (h_aPlace_iff o_τ).1 (hfix.symm ▸ hτ)
  have h_eq : o_τ = o * N := (Nat.mul_div_cancel' ho_dvd).symm
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := Nat.eq_zero_of_not_pos h0
    rw [hN0, mul_zero] at h_eq
    exact ho_τ_pos.ne' h_eq
  have : NeZero N := .of_pos hN_pos
  have h_inj_fin : Function.Injective (fun k : Fin o_τ ↦ (P.cF D.towerExp p ^ k.val) τ) := by
    intro a b hab
    apply Fin.ext
    dsimp only at hab
    rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow] at hab
    exact Function.iterate_injOn_Iio_minimalPeriod a.isLt b.isLt hab
  have ho_τ_le : o_τ ≤ Fintype.card D.Φ := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective _ h_inj_fin
  have hN_le : N ≤ Fintype.card D.Φ := (Nat.div_le_self o_τ o).trans ho_τ_le
  have h_iter_mod (n : ℕ) :
      (P.cF D.towerExp p ^ n) τ = (P.cF D.towerExp p ^ (n % o_τ)) τ := by
    have hfix : (P.cF D.towerExp p ^ o_τ) τ = τ := by
      rw [Equiv.Perm.coe_pow]
      exact Function.iterate_minimalPeriod
    have hmul (q : ℕ) : (P.cF D.towerExp p ^ (o_τ * q)) τ = τ := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    conv_lhs => rw [← Nat.div_add_mod n o_τ, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  refine ⟨h_eq, hN_pos, hN_le, fun i ↦ (P.cF D.towerExp p ^ (o * i.val)) τ, ?_, ?_, ?_⟩
  · intro i j hij
    have hi : o * i.val < o_τ :=
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt i) ho₀_odd.pos).trans_eq h_eq.symm
    have hj : o * j.val < o_τ :=
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt j) ho₀_odd.pos).trans_eq h_eq.symm
    have hval : o * i.val = o * j.val :=
      congrArg Fin.val (@h_inj_fin ⟨o * i.val, hi⟩ ⟨o * j.val, hj⟩ hij)
    exact ZMod.val_injective N (Nat.eq_of_mul_eq_mul_left ho₀_odd.pos hval)
  · intro i
    rw [P.partner_eq_cF_pow_of_odd ho₀_odd, ← Equiv.Perm.mul_apply, ← pow_add]
    have hmod : o * (i + 1).val ≡ o + o * i.val [MOD o_τ] := by
      have h1 : (i + 1).val ≡ i.val + 1 [MOD N] := by
        rw [← ZMod.natCast_eq_natCast_iff]
        simp
      have h2 : o * (i + 1).val ≡ o * (i.val + 1) [MOD o * N] := h1.mul_left' o
      rw [mul_add, mul_one, add_comm (o * i.val) o] at h2
      rwa [← h_eq] at h2
    dsimp only
    rw [h_iter_mod (o * (i + 1).val), h_iter_mod (o + o * i.val), hmod]
  · intro σ
    have h_range : σ ∈ Set.range (fun i : ZMod N ↦ (P.cF D.towerExp p ^ (o * i.val)) τ) ↔
        ∃ k : ℕ, (P.cF D.towerExp p ^ (o * k)) τ = σ := by
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i.val, rfl⟩
      · rintro ⟨k, rfl⟩
        refine ⟨(k : ZMod N), ?_⟩
        have hmod : o * (k : ZMod N).val ≡ o * k [MOD o_τ] := by
          have h2 : o * (k : ZMod N).val ≡ o * k [MOD o * N] :=
            ((ZMod.natCast_eq_natCast_iff _ _ _).1 (ZMod.natCast_zmod_val (k : ZMod N))).mul_left' o
          rwa [← h_eq] at h2
        dsimp only
        rw [h_iter_mod (o * (k : ZMod N).val), h_iter_mod (o * k), hmod]
    rw [h_range, inducedPlace_eq_or_star_iff h_inert]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨(h_aPlace_iff _).2 (dvd_mul_right o k), o * k, rfl⟩
    · rintro ⟨h_mem, i, rfl⟩
      obtain ⟨k, rfl⟩ := (h_aPlace_iff i).1 h_mem
      exact ⟨k, rfl⟩

section Ring

open ComplexConjugate

variable {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E}

open scoped Classical in
/-- The embedding at the infinite place `σ`, composed with conjugation if `σ` does not induce the
prime `l`. -/
noncomputable def embeddingToward (l : FinPlace D.E) (σ : D.Φ) : D.E →+* ℂ :=
  if inducedPlace σ = l then Φ σ else (Φ σ).comp conj

section EmbeddingToward

variable {σ : D.Φ} (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
include hσ

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` induces `l`. -/
lemma placeOfEmb_embeddingToward :
    placeOfEmb (ιₚ.comp (embeddingToward l σ)) = l := by
  rw [embeddingToward]
  split_ifs with h
  · exact h
  · rw [← comp_assoc, placeOfEmb_comp_star]
    exact star_eq_iff_star_eq.1 (hσ.resolve_left h).symm

/-- If `σ` induces `l` or its conjugate, then `embeddingToward l σ` maps the valuation ring of `l`
into `embValRing`. -/
lemma embeddingToward_mem_embValRing {x : D.E} (hx : x ∈ l.valuationSubringAtPrime D.E) :
    embeddingToward l σ x ∈ embValRing := by
  rw [l.valuationSubringAtPrime_eq_valuationSubring, Valuation.mem_valuationSubring_iff,
    ← placeOfEmb_embeddingToward hσ] at hx
  exact (isEquiv_placeOfEmb (ιₚ.comp (embeddingToward l σ))).le_one_iff_le_one.2 hx

end EmbeddingToward

/-- For an infinite place `σ` that induces `l` or its conjugate, `embeddingToward l σ` as a map
from the valuation ring of `l` to `embValRing`. -/
noncomputable def letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l) :
    l.valuationSubringAtPrime D.E →+* embValRing :=
  (embeddingToward l σ).restrict _ _ fun _ ↦ embeddingToward_mem_embValRing hσ

/-- Coercing `letterEmbedding σ hσ x` to `ℂ` gives `embeddingToward l σ x`. -/
lemma coe_letterEmbedding (σ : D.Φ) (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (x : l.valuationSubringAtPrime D.E) : (letterEmbedding σ hσ x : ℂ) = embeddingToward l σ x :=
  rfl

/-- Since `‖ιₚ p‖ < 1`, `p` lies in the maximal ideal of `embValRing`, giving a
nontrivial residue field of characteristic `p`. -/
lemma not_isUnit_natCast_embValRing : ¬IsUnit (p : embValRing) := by
  rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal, Valuation.mem_maximalIdeal_iff]
  change ‖ιₚ (p : ℂ)‖ < 1
  simpa using PadicComplex.norm_p_lt_one p

/-- Let `D` be data for the parameters `P`, let `p` be inert in the imaginary quadratic field, let
`l` be a split finite place of `D.E` and let `e` be odd. The infinite places form a group `(ℤ/q₁)ˣ`,
in which an integer prime to `q₁` names its class; let `σ'` be the product of `σ` and the place
named by `-p ^ e`, and let the primes induced by both through `ιₚ : ℂ → ℂ_p` be `l` or its
conjugate. For every `x` in the valuation ring of `l`, the image of `x` under `letterEmbedding σ'`
is congruent modulo `p` to the `p ^ e`-th power of its image under `letterEmbedding σ`. -/
lemma dvd_letterEmbedding_sub_pow {P : Parameters} {D : Data P} {p : ℕ} [hp : Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} (h_inert : chiK P.d p = -1) (hl : l.IsSplit) {e : ℕ}
    (he : Odd e) {σ σ' : D.Φ} (h_next : σ' = P.partner D.towerExp p e σ)
    (hσ : inducedPlace σ = l ∨ inducedPlace σ = star l)
    (hσ' : inducedPlace σ' = l ∨ inducedPlace σ' = star l) (x : l.valuationSubringAtPrime D.E) :
    (p : embValRing) ∣ letterEmbedding σ' hσ' x - letterEmbedding σ hσ x ^ p ^ e := by
  have : CharP (embValRing ⧸ Ideal.span {(p : embValRing)}) p :=
    CharP.quotient _ p not_isUnit_natCast_embValRing
  let red : embValRing →+* embValRing ⧸ Ideal.span {(p : embValRing)} := Ideal.Quotient.mk _
  let j : 𝓞 D.E →+* l.valuationSubringAtPrime D.E := algebraMap _ _
  have h_ne_d : p ≠ P.d := ne_of_chiK_ne_zero (by simp [h_inert])
  have he_mem : e ∈ partnerExponents P.d p := mem_partnerExponents.2 (.inr ⟨h_inert, he⟩)
  have hpi_eq : ‖ιₚ (piPrime P.d p)‖ = ‖(p : ℂ_[p])‖ := by
    simp [piPrime, ite_eq_right h_ne_d]
  have h_dvd_of_norm (y : embValRing) (hy : ‖ιₚ (y : ℂ)‖ ≤ ‖(p : ℂ_[p])‖) :
      (p : embValRing) ∣ y := by
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hp_cp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    have hq_mem : (y : ℂ) / p ∈ embValRing := by
      change ‖ιₚ ((y : ℂ) / p)‖ ≤ 1
      rw [map_div₀, map_natCast, norm_div]
      exact (div_le_one (norm_pos_iff.2 hp_cp_ne)).2 hy
    refine ⟨⟨(y : ℂ) / p, hq_mem⟩, Subtype.ext ?_⟩
    change (y : ℂ) = p * ((y : ℂ) / p)
    rw [mul_div_cancel₀ _ hp_ne]
  have h_conj : inducedPlace σ' = star (inducedPlace σ) := by
    rw [h_next, D.inducedPlace_partner_of_odd h_inert he]
  have h_hom : red.comp (letterEmbedding σ' hσ') =
      (iterateFrobenius _ p e).comp (red.comp (letterEmbedding σ hσ)) := by
    refine ringHom_ext l.asIdeal.primeCompl (RingHom.ext fun a ↦ ?_)
    change red (letterEmbedding σ' hσ' (j a)) = red (letterEmbedding σ hσ (j a)) ^ p ^ e
    rw [← map_pow]
    refine Ideal.mk_span_eq_iff_dvd_sub.2 (h_dvd_of_norm _ ?_)
    change ‖ιₚ (embeddingToward l σ' a - embeddingToward l σ a ^ p ^ e)‖ ≤ ‖(p : ℂ_[p])‖
    rw [map_sub, map_pow, norm_sub_rev, embeddingToward, embeddingToward, h_conj]
    have hl_ne : star l ≠ l := hl
    obtain h | h := hσ
    · rw [h, ite_eq_right hl_ne, ite_eq_left rfl, RingHom.comp_apply, starRingEnd_apply,
        map_star_complex, ← starRingEnd_apply]
      simpa only [h_next, hpi_eq] using P.norm_pow_sub_conj_partner_le he_mem σ a
    · rw [h, star_star, ite_eq_left rfl, ite_eq_right hl_ne, RingHom.comp_apply, starRingEnd_apply]
      have hstar : Φ σ' a = conj (Φ σ' (star (a : D.E))) := by
        rw [map_star_complex, starRingEnd_apply, star_star]
      rw [hstar]
      simpa only [h_next, hpi_eq, coe_star_ringOfIntegers] using
        P.norm_pow_sub_conj_partner_le he_mem σ (star a)
  exact Ideal.mk_span_eq_iff_dvd_sub.1 (RingHom.congr_fun h_hom x)

/-- For an exceptional prime `p` and `τ : D.Φ`, the residue field of `D.inducedPlace τ` has
`p ^ minimalPeriod (P.cF D.towerExp p) τ` elements. -/
lemma IsExceptional.card_residueField (h_served : D.IsExceptional p) (τ : D.Φ) :
    Nat.card (IsLocalRing.ResidueField ((D.inducedPlace τ).valuationSubringAtPrime D.E)) =
      p ^ Function.minimalPeriod (P.cF D.towerExp p) τ := by
  have h_even : 2 ∣ Function.minimalPeriod (P.cF D.towerExp p) τ :=
    D.m_even.two_dvd.trans (h_served.m_dvd_minimalPeriod τ)
  calc Nat.card (IsLocalRing.ResidueField ((D.inducedPlace τ).valuationSubringAtPrime D.E))
      = (D.inducedPlace τ).q :=
        (Nat.card_congr (equivQuotMaximalIdeal (D.inducedPlace τ).asIdeal _).toEquiv).symm.trans
          (Ideal.absNorm_eq_natCard _).symm
    _ = p ^ (Function.minimalPeriod (P.cF D.towerExp p) τ).lcm 2 :=
        P.q_eq_pow_minimalPeriod_of_inert h_served.chiK_eq_neg_one τ
    _ = p ^ Function.minimalPeriod (P.cF D.towerExp p) τ := by rw [Nat.lcm_eq_left h_even]

/-- Existence of the Frobenius cycle at a marked prime `l ∈ Λ`. -/
theorem IsMarked.exists_frobeniusCycle {P : Parameters} {D : Data P} {p : ℕ} [Fact p.Prime]
    [PadicPlace p] {l : FinPlace D.E} {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (hl : l ∈ Λ)
    {τ : D.Φ} (hτl : inducedPlace τ = l)
    {N : ℕ} (h_order : Function.minimalPeriod (P.cF D.towerExp p) τ = D.o₀ p * N) {t : ZMod N → D.Φ}
    (ht_succ : ∀ i : ZMod N, t (i + 1) = P.partner D.towerExp p (D.o₀ p) (t i))
    (ht_ind : ∀ i : ZMod N, inducedPlace (t i) = l ∨ inducedPlace (t i) = star l) :
    ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
      T.p = p ∧
      T.frobExp = D.o₀ p ∧
      (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
      ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) := by
  classical
  obtain ⟨h_inert, -, h_odd, -⟩ : D.IsExceptional p := hΛ.isExceptional
  have h_split : l.IsSplit := hΛ.isSplit hl
  have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out hΛ.isSmallNonsplit.2
  obtain ⟨w, hw⟩ : ∃ w : ℂ, p = w ^ 2 := (Complex.isSquare p).exists_sq
  have hw_mem : w ∈ embValRing := by simpa [hw, pow_le_one_iff] using natCast_mem embValRing p
  refine ⟨{
    p := p
    frobExp := D.o₀ p
    embedding i := letterEmbedding (t i) (ht_ind i)
    isEven i := decide (inducedPlace (t i) = l)
    sqrtPrime := ⟨w, hw_mem⟩
    prime := Fact.out
    five_le_P := (by lia : 5 ≤ p).trans (Nat.le_self_pow h_odd.pos.ne' p)
    sqrtPrime_sq := Subtype.ext hw.symm
    frobenius_congr i := dvd_letterEmbedding_sub_pow h_inert h_split h_odd (ht_succ i) _ _
    isEven_succ i := ?_
    card_residueField := ?_ }, rfl, rfl, fun i ↦ decide_eq_true_iff, fun i ↦ rfl⟩
  · -- `P.partner D.towerExp p o₀` exchanges `l` and `star l`.
    rw [ht_succ, D.inducedPlace_partner_of_odd h_inert h_odd]
    obtain h | h := ht_ind i <;> simp [h, h_split]
  · rw [← hτl, hΛ.isExceptional.card_residueField τ, h_order, pow_mul]

end Ring

/-- Let `t` list the a-places that induce `l` or `star l`, each once, and let `i` be even for the
Frobenius cycle `T` exactly when `t i` induces `l`. Then `D.heckeScalingExponent l` is `D.a` times
the number of even `i`. -/
private lemma heckeScalingExponent_eq_mul_card_isEven {P : Parameters} {D : Data P} {p : ℕ}
    [Fact p.Prime] [PadicPlace p] {l : FinPlace D.E} {N : ℕ} [NeZero N] {W R : Type}
    [CommRing W] [IsLocalRing W] [CommRing R] {T : FrobeniusCycle N W R} {t : ZMod N → D.Φ}
    (ht_inj : t.Injective)
    (ht_range : ∀ σ : D.Φ, σ ∈ Set.range t ↔
      σ ∈ D.aPlaces ∧ (inducedPlace σ = l ∨ inducedPlace σ = star l))
    (hT_even : ∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) :
    heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} := by
  classical
  have h_image : {σ ∈ D.aPlaces | inducedPlace σ = l} = image t {i : ZMod N | T.isEven i} := by
    ext σ
    simp only [mem_filter, mem_image, mem_univ, true_and, hT_even]
    constructor
    · rintro ⟨hσ_top, hσ_ind⟩
      obtain ⟨i, rfl⟩ : σ ∈ Set.range t := (ht_range σ).2 ⟨hσ_top, .inl hσ_ind⟩
      exact ⟨i, hσ_ind, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨((ht_range (t i)).1 ⟨i, rfl⟩).1, hi⟩
  rw [heckeScalingExponent, h_image, card_image_of_injective _ ht_inj]

/-- Let `Λ` be a marked set of finite places above `p`, let `l ∈ Λ`, and let `j₀` be a natural
number. The scaled Hecke operator at `l` acts on `D.SourceForm`, the forms of weight `D.columnCount`
and level `D.levelX 0`; it is `p ^ A` times the Hecke operator of index `r` at `l`, where
`A = D.heckeScalingExponent l` is `D.a` times the number of a-places inducing `l` and
`r = D.ceilLogLifts p` is least with `m ≤ p ^ r`. It maps the module of integral source forms (gauge
at most `1`) to itself, and it is onto modulo `p ^ j₀` up to an index dividing `p ^ i` for some
natural `i ≤ (12 A / (m p) + j₀ / (m ^ 2 f)) * dim`, the divisions being those of real numbers. Here
`m = D.m` and `f = D.f` are the numerical parameters of `D`, and `dim` is the complex dimension of
`D.SourceForm`. -/
theorem IsMarked.isOntoUpToColength_scaledHeckeOperator {P : Parameters} {p : ℕ} {D : Data P}
    [Fact p.Prime] [PadicPlace p] {Λ : Finset (FinPlace D.E)} (hΛ : D.IsMarked Λ) (j₀ : ℕ)
    {l : FinPlace D.E} (hl : l ∈ Λ) :
    (hΛ.scaledHeckeOperator ⟨l, hl⟩).IsOntoUpToColength D.integralSourceForms (p : embValRing) j₀
      ((12 * D.heckeScalingExponent l / (D.m * p) + 1 / (D.m ^ 2 * D.f) * j₀) *
        finrank ℂ D.SourceForm) := by
  classical
  have h_orbits : D.HasExceptionalOrbits p := hΛ.isExceptional.hasExceptionalOrbits
  have h_odd : Odd (D.o₀ p) := h_orbits.odd_o₀
  obtain ⟨hp_lt, h_nonsplit⟩ : D.IsSmallNonsplit p := hΛ.isSmallNonsplit
  obtain ⟨τ, hτ, hτl⟩ : ∃ τ ∈ D.aPlaces, inducedPlace τ = l := hΛ.induced_by_aPlace l hl
  set o_τ : ℕ := Function.minimalPeriod (P.cF D.towerExp p) τ
  set N : ℕ := o_τ / D.o₀ p
  obtain ⟨hN, hN_pos, hN_le, t, ht_inj, ht_succ, ht_range⟩ :=
    D.exists_orbit_of_mem_aPlaces hΛ.isExceptional.chiK_eq_neg_one h_odd hτ
  rw [hτl] at ht_range
  have : NeZero N := .of_pos hN_pos
  have ht_ind (i : ZMod N) : inducedPlace (t i) = l ∨ inducedPlace (t i) = star l :=
    ((ht_range _).1 ⟨i, rfl⟩).2
  obtain ⟨T, hT_p, hT_o₀, hT_even, hT_ι⟩ :
      ∃ T : FrobeniusCycle N (l.valuationSubringAtPrime D.E) embValRing,
        T.p = p ∧ T.frobExp = D.o₀ p ∧
        (∀ i : ZMod N, T.isEven i ↔ inducedPlace (t i) = l) ∧
        ∀ i : ZMod N, T.embedding i = letterEmbedding (t i) (ht_ind i) :=
    hΛ.exists_frobeniusCycle hl hτl hN ht_succ ht_ind
  have h_nonunit : ¬IsUnit (T.p : embValRing) := by
    simpa only [hT_p] using not_isUnit_natCast_embValRing
  have hι (i : ZMod N) (x : l.valuationSubringAtPrime D.E) :
      T.embedding i x = (if T.isEven i then Φ (t i) else (Φ (t i)).comp (starRingEnd D.E)) x := by
    simp only [hT_ι, hT_even, coe_letterEmbedding, embeddingToward]
  have h_exponent : heckeScalingExponent l = D.a * #{i : ZMod N | T.isEven i} :=
    heckeScalingExponent_eq_mul_card_isEven ht_inj ht_range hT_even
  have hfrobExp_le : T.frobExp ≤ D.ceilLogLifts T.p := by
    simpa only [hT_o₀, hT_p] using h_orbits.o₀_le_ceilLogLifts
  have h_large : T.IsLargeDegree D.k D.a (D.ceilLogLifts p) (1 / (D.m ^ 2 * D.f)) := by
    have hm : D.m ≤ T.frobExp * N :=
      (le_of_dvd (by rw [hN]; exact Nat.mul_pos h_odd.pos hN_pos)
        (h_orbits.m_dvd_minimalPeriod τ)).trans_eq (by rw [hN, hT_o₀])
    have h13 : 13 ≤ p := P.thirteen_le_of_chiK_ne_one Fact.out h_nonsplit
    rw [← hT_p] at h13 hp_lt
    simpa only [hT_p] using
      D.isLargeDegree_of_le_card T h13 hp_lt hfrobExp_le hN_le hm
  have h_cost : 3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) ≤
      12 * D.heckeScalingExponent l / (D.m * p) := by
    simpa only [hT_p, h_exponent] using
      D.three_mul_divisorConstant_le T T.card_isEven_add_self
  -- The constant of the Frobenius cycle is at most the stated one.
  have h_onto :
      (hΛ.scaledHeckeOperator ⟨l, hl⟩).IsOntoUpToColength D.integralSourceForms (p : embValRing) j₀
        ((3 * T.divisorConstant D.k D.a (D.ceilLogLifts p) + 1 / (D.m ^ 2 * D.f) * j₀) *
          finrank ℂ D.SourceForm) := by
    simpa only [hT_p] using Columns.isOntoUpToColength_scaledHeckeOperator_of_frobeniusCycle hΛ hl
      l.valuationSubringAtPrime_eq_valuationSubring T h_nonunit hT_p (.ofInjective t ht_inj)
      ht_range hι h_exponent h_large j₀
  exact h_onto.mono (by grw [h_cost])

end New.General.Data
