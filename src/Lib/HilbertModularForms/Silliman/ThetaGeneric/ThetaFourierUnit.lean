module

public import Lib.HilbertModularForms.Analytic.QExpansion
public import Lib.HilbertModularForms.Silliman.Theta.ThetaFourierUnit
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaSeriesBasic
public import Lib.HilbertModularForms.Silliman.ThetaGeneric.ThetaUnitProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Fourier Integral and Prime-`p` Free-Orbit Helpers for Product Theta Series

Proves `summable_norm_thetaTerm` for `ThetaLatticeData` and `prime_dvd_card_of_fpf_action`
via `IsPGroup.card_modEq_card_fixedPoints`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing MeasureTheory Module
  NumberField NumberField.InfinitePlace TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ThetaGeneric

open Lib.HilbertModularForms.Silliman.Theta (TestFn boxIndicator
  exists_eq_sum_boxIndicator norm_eF_eq)

section ProductHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma summable_norm_thetaTerm {m p : ℕ} (D : ThetaLatticeData m p F)
    {Φ : (Fin (m + m) → 𝔸ᶠ[𝓞 F, F]) → ℂ} (hΦ : Φ ∈ TestFn F (m + m))
    {u : F} (hu : NumberField.IsTotallyPositive u) (y : InfinitePlace F → ℝ) (hy : ∀ w, 0 < y w) :
    Summable fun x : Fin (m + m) → F ↦
      Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w (u * Q_mat D.G x) * y w) *
        ‖Φ (diagVec x)‖ := by
  obtain ⟨I, s, c, hc⟩ := exists_eq_sum_boxIndicator hΦ
  let z : HilbertHalfSpace F := fun w ↦
    ⟨realEmb w u * y w * Complex.I, by
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_zero, sub_zero, add_zero, mul_one, zero_mul]
      exact mul_pos (NumberField.isTotallyPositive_iff.mp hu w (IsTotallyReal.isReal w)) (hy w)⟩
  have hz_im (w : InfinitePlace F) : (z w).im = realEmb w u * y w := by
    simp [z, Complex.mul_re]
  have hbox (b : Fin (m + m) → F) :
      Summable fun x : Fin (m + m) → F ↦
        Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_mat D.G x) * y w) *
          ‖boxIndicator I b (diagVec x)‖ := by
    refine (summable_thetaAdelic_box D I b z).norm.congr fun x ↦ ?_
    rw [norm_mul, norm_eF_eq]
    congr 2; congr 2
    ext w
    rw [map_mul, hz_im]; ring
  have hsum_bd : Summable fun x : Fin (m + m) → F ↦
      ∑ b ∈ s, ‖c b‖ * (Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_mat D.G x) * y w) *
        ‖boxIndicator I b (diagVec x)‖) :=
    summable_sum fun b _ ↦ (hbox b).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
    (fun x ↦ ?_) hsum_bd
  have hbd : ‖Φ (diagVec x)‖ ≤ ∑ b ∈ s, ‖c b‖ * ‖boxIndicator I b (diagVec x)‖ := by
    rw [hc (diagVec x)]
    exact (norm_sum_le s _).trans (Finset.sum_le_sum fun b _ ↦ (norm_mul _ _).le)
  calc _ ≤ Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_mat D.G x) * y w) *
          ∑ b ∈ s, ‖c b‖ * ‖boxIndicator I b (diagVec x)‖ :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = ∑ b ∈ s, ‖c b‖ * (Real.exp (-2 * Real.pi * ∑ w, realEmb w (u * Q_mat D.G x) * y w) *
          ‖boxIndicator I b (diagVec x)‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] in
/-- A fixed-point-free self-map of order dividing a prime `p` on a finite set `s` forces
`p ∣ s.card`. -/
theorem prime_dvd_card_of_fpf_action {α : Type*} {p : ℕ} [hp : Fact p.Prime]
    (s : Finset α) (τ : α → α)
    (hmem : ∀ x ∈ s, τ x ∈ s)
    (hpow : ∀ x ∈ s, τ^[p] x = x)
    (hne : ∀ x ∈ s, τ x ≠ x) :
    p ∣ s.card := by
  have hmem_iter : ∀ (n : ℕ) {x : α}, x ∈ s → τ^[n] x ∈ s := by
    intro n; induction n with
    | zero => intro _ hx; exact hx
    | succ n ih => intro x hx; rw [Function.iterate_succ_apply']; exact hmem _ (ih hx)
  have hp_pos : 0 < p := hp.out.pos
  let g : Equiv.Perm {x // x ∈ s} :=
    { toFun := fun x ↦ ⟨τ x.1, hmem x.1 x.2⟩
      invFun := fun x ↦ ⟨τ^[p - 1] x.1, hmem_iter (p - 1) x.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        change τ^[p - 1] (τ x.1) = x.1
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos,
          hpow x.1 x.2]
      right_inv := fun x ↦ Subtype.ext <| by
        change τ (τ^[p - 1] x.1) = x.1
        rw [← Function.iterate_succ_apply' τ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp_pos,
          hpow x.1 x.2] }
  have hg_pow_apply : ∀ (n : ℕ) (x : {x // x ∈ s}), ((g ^ n) x).1 = τ^[n] x.1 := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply']
      exact congrArg τ (ih x)
  have hg_pow_p : g ^ p = 1 := by
    ext x; exact (hg_pow_apply p x).trans (hpow x.1 x.2)
  have hg_pow_mod (n : ℕ) : g ^ (n % p) = g ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n p, pow_add, pow_mul, hg_pow_p, one_pow, one_mul]
  let φ : Multiplicative (ZMod p) →* Equiv.Perm {x // x ∈ s} :=
    { toFun := fun k ↦ g ^ (Multiplicative.toAdd k).val
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [toAdd_mul, ZMod.val_add, hg_pow_mod, pow_add] }
  let _ : MulAction (Multiplicative (ZMod p)) {x // x ∈ s} := MulAction.compHom _ φ
  have hP : IsPGroup p (Multiplicative (ZMod p)) := by
    refine IsPGroup.of_card (n := 1) ?_
    rw [Nat.card_eq_fintype_card, pow_one]
    exact (Fintype.card_congr Multiplicative.toAdd).trans (ZMod.card p)
  have hmod := hP.card_modEq_card_fixedPoints {x // x ∈ s}
  have hempty : IsEmpty (MulAction.fixedPoints (Multiplicative (ZMod p)) {x // x ∈ s}) := by
    refine ⟨fun ⟨x, hx⟩ ↦ ?_⟩
    have h1 := hx (Multiplicative.ofAdd (1 : ZMod p))
    have hval1 : (1 : ZMod p).val = 1 := by
      have : NeZero p := ⟨hp.out.ne_zero⟩
      exact ZMod.val_one p
    have hgx : g x = x := by
      change (φ (Multiplicative.ofAdd (1 : ZMod p))) x = x at h1
      simpa [φ, hval1] using h1
    exact hne x.1 x.2 (congrArg Subtype.val hgx)
  have hcard_fp : Nat.card (MulAction.fixedPoints (Multiplicative (ZMod p)) {x // x ∈ s}) = 0 := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  rw [hcard_fp, Nat.card_eq_fintype_card, Fintype.card_coe] at hmod
  exact Nat.modEq_zero_iff_dvd.mp hmod

end ProductHelpers

end Lib.HilbertModularForms.Silliman.ThetaGeneric
