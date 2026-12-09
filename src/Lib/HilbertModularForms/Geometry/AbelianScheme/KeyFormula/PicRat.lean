module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# Rational Equality in `Pic(S)`

Defines `PicRatEq a b : ∃ M : ℕ, 0 < M ∧ a ^ M = b ^ M` on `LineBundleClass S` along with its
congruence, power-cancellation, and `InvertibleSheaf` isomorphism extraction lemmas.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- Rational equivalence in `Pic(S)`: two line bundle classes agree in `Pic(S) ⊗ ℚ` iff some
positive power makes them equal in `LineBundleClass S`. -/
def PicRatEq {S : Scheme.{u}} (a b : LineBundleClass S) : Prop :=
  ∃ M : ℕ, 0 < M ∧ a ^ M = b ^ M

lemma PicRatEq.refl {S : Scheme.{u}} (a : LineBundleClass S) : PicRatEq a a :=
  ⟨1, one_pos, rfl⟩

lemma PicRatEq.of_eq {S : Scheme.{u}} {a b : LineBundleClass S} (h : a = b) : PicRatEq a b :=
  h ▸ PicRatEq.refl a

lemma PicRatEq.symm {S : Scheme.{u}} {a b : LineBundleClass S} (h : PicRatEq a b) : PicRatEq b a :=
  let ⟨M, hM, heq⟩ := h; ⟨M, hM, heq.symm⟩

lemma PicRatEq.trans {S : Scheme.{u}} {a b c : LineBundleClass S}
    (h₁ : PicRatEq a b) (h₂ : PicRatEq b c) : PicRatEq a c := by
  obtain ⟨M₁, hM₁, he₁⟩ := h₁; obtain ⟨M₂, hM₂, he₂⟩ := h₂
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  rw [pow_mul, he₁, ← pow_mul, mul_comm, pow_mul, he₂, ← pow_mul]

lemma PicRatEq.mul {S : Scheme.{u}} {a₁ b₁ a₂ b₂ : LineBundleClass S}
    (h₁ : PicRatEq a₁ b₁) (h₂ : PicRatEq a₂ b₂) : PicRatEq (a₁ * a₂) (b₁ * b₂) := by
  obtain ⟨M₁, hM₁, he₁⟩ := h₁; obtain ⟨M₂, hM₂, he₂⟩ := h₂
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  rw [mul_pow, mul_pow, pow_mul, he₁, ← pow_mul, mul_comm M₁ M₂, pow_mul a₂, he₂,
    ← pow_mul, mul_comm M₂ M₁, pow_mul b₁, pow_mul b₂]

lemma PicRatEq.inv {S : Scheme.{u}} {a b : LineBundleClass S}
    (h : PicRatEq a b) : PicRatEq a⁻¹ b⁻¹ := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, hM, by rw [inv_pow, inv_pow, he]⟩

lemma PicRatEq.pow {S : Scheme.{u}} {a b : LineBundleClass S}
    (h : PicRatEq a b) (k : ℕ) : PicRatEq (a ^ k) (b ^ k) := by
  obtain ⟨M, hM, he⟩ := h
  refine ⟨M, hM, ?_⟩
  rw [← pow_mul, mul_comm k M, pow_mul, he, ← pow_mul, mul_comm M k, pow_mul]

lemma PicRatEq.zpow {S : Scheme.{u}} {a b : LineBundleClass S}
    (h : PicRatEq a b) (k : ℤ) : PicRatEq (a ^ k) (b ^ k) := by
  obtain ⟨M, hM, he⟩ := h
  refine ⟨M, hM, ?_⟩
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm k M, zpow_mul, zpow_mul,
    zpow_natCast, zpow_natCast, he]

lemma PicRatEq.of_zpow_eq {S : Scheme.{u}} {a b : LineBundleClass S} {k : ℤ} (hk : k ≠ 0)
    (h : PicRatEq (a ^ k) (b ^ k)) : PicRatEq a b := by
  obtain ⟨M, hM, he⟩ := h
  refine ⟨k.natAbs * M, Nat.mul_pos (Int.natAbs_pos.mpr hk) hM, ?_⟩
  have h1 : a ^ (k * (M : ℤ)) = b ^ (k * (M : ℤ)) := by
    simpa only [← zpow_natCast, ← zpow_mul] using he
  rcases Int.natAbs_eq k with hpos | hneg
  · rw [← zpow_natCast, ← zpow_natCast, Nat.cast_mul, ← hpos]; exact h1
  · have h2 : (a ^ (k * (M : ℤ)))⁻¹ = (b ^ (k * (M : ℤ)))⁻¹ := congrArg (·⁻¹) h1
    rw [← zpow_neg, ← zpow_neg, ← neg_mul] at h2
    rw [← zpow_natCast, ← zpow_natCast, Nat.cast_mul, show (k.natAbs : ℤ) = -k by omega]
    exact h2

lemma PicRatEq.pullback {S T : Scheme.{u}} (f : T ⟶ S) {a b : LineBundleClass S}
    (h : PicRatEq a b) : PicRatEq (LineBundleClass.pullback f a) (LineBundleClass.pullback f b) := by
  obtain ⟨M, hM, he⟩ := h
  exact ⟨M, hM, by rw [← LineBundleClass.pullback_pow, he, LineBundleClass.pullback_pow]⟩

lemma PicRatEq.to_nonempty_tensorPow_iso {S : Scheme.{u}} (L₁ L₂ : InvertibleSheaf S)
    (h : PicRatEq (LineBundleClass.mk L₁) (LineBundleClass.mk L₂)) :
    ∃ M : ℕ, 0 < M ∧ Nonempty ((TauCeti.tensorPow L₁ M).obj ≅ (TauCeti.tensorPow L₂ M).obj) := by
  obtain ⟨M, hM, he⟩ := h
  refine ⟨M, hM, LineBundleClass.mk_eq_mk_iff.mp ?_⟩
  rwa [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
