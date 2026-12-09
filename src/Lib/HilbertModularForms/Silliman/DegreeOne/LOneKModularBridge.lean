module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDiscriminantQExp
public import Lib.HilbertModularForms.Silliman.DegreeOne.ModularBaseFormUnified
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Modular-Form-to-`LOneK` Ratios and `gActionLOneK` Compatibility (`g = 1`)

Constructs:
1. `mfPow12DivDelta`, `mfPow12DivE4`, `mfRatio : LOneK N m hmN`.
2. `mfRatio_pow_twelve_mul_delta` and `mfRatio_pow_twelve_mul_E4`.
3. `gActionLOneK_mfWeight12DivDelta`, `gActionLOneK_mfPow12DivDelta`, `gActionLOneK_mfRatio`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ModularRatioLOneK

theorem pow_qExpansion_mem_subfield {N m : ℕ} [NeZero N] (k : ℕ) {w : ℤ}
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) w)
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (n : ℕ) :
    (qExpansion 1 (f.pow k)).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  have hpow (k n : ℕ) : (qExpansion 1 f ^ k).coeff n ∈ Km := by
    induction k generalizing n with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> [exact Km.one_mem; exact Km.zero_mem]
    | succ k ih =>
      rw [pow_succ, PowerSeries.coeff_mul]
      exact Km.sum_mem fun x _ ↦ Km.mul_mem (ih x.1) (hf_q x.2)
  have hq : qExpansion 1 (f.pow k) = qExpansion 1 f ^ k := by
    simpa using _root_.ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma1_map N) f k
  rw [hq]
  exact hpow k n

theorem mul_pow_eleven_qExpansion_mem {N m w : ℕ} [NeZero N]
    (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (n : ℕ) :
    (qExpansion 1 (_root_.ModularForm.mcast (show (w : ℤ) + ((11 * w : ℕ) : ℤ) = ((12 * w : ℕ) : ℤ)
      by push_cast; ring) (f₁.mul (f₂.pow 11)))).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  have hq : qExpansion 1 (_root_.ModularForm.mcast
        (show (w : ℤ) + ((11 * w : ℕ) : ℤ) = ((12 * w : ℕ) : ℤ) by push_cast; ring)
        (f₁.mul (f₂.pow 11))) =
      qExpansion 1 f₁ * qExpansion 1 (f₂.pow 11) := by
    change qExpansion 1 (f₁.mul (f₂.pow 11) : ℍ → ℂ) = _
    simpa using _root_.ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods_Gamma1_map N)
      f₁ (f₂.pow 11)
  rw [hq, PowerSeries.coeff_mul]
  exact Km.sum_mem fun x _ ↦ Km.mul_mem (hf₁_q x.1) (pow_qExpansion_mem_subfield 11 f₂ hf₂_q x.2)

private lemma mapGL_abs_det (γ : SL(2, ℤ)) :
    |(Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ)| = 1 := by
  have h : (Matrix.GeneralLinearGroup.det (mapGL ℝ γ) : ℝ) = 1 := by
    change Matrix.det (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ :
      Matrix (Fin 2) (Fin 2) ℝ) = 1
    exact Matrix.SpecialLinearGroup.det_coe _
  rw [h, abs_one]

private lemma slash_pow_eq {w : ℕ} (k : ℕ) (f : ℍ → ℂ) (γ : SL(2, ℤ)) :
    (f ^ k) ∣[((k * w : ℕ) : ℤ)] mapGL ℝ γ = (f ∣[(w : ℤ)] mapGL ℝ γ) ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.zero_mul, Nat.cast_zero]
    ext τ
    change ((1 : ℍ → ℂ) ∣[(0 : ℤ)] mapGL ℝ γ) τ = 1
    simp [_root_.ModularForm.slash_apply]
  | succ k ih =>
    have hw : ((k * w : ℕ) : ℤ) + (w : ℤ) = (((k + 1) * w : ℕ) : ℤ) := by push_cast; ring
    rw [pow_succ, pow_succ, ← ih]
    rw [← hw]
    have hm := _root_.ModularForm.mul_slash ((k * w : ℕ) : ℤ) (w : ℤ) (mapGL ℝ γ) (f ^ k) f
    rw [mapGL_abs_det γ, one_smul] at hm
    exact hm

/-- `f^{12} / Δ^w` in `LOneK N m hmN` for a weight-`w` form `f` with `q`-expansion in `ℚ(ζ_m)`. -/
def mfPow12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    LOneK N m hmN :=
  mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring) (f.pow 12))
    (pow_qExpansion_mem_subfield 12 f hf_q)

@[simp]
theorem coe_mfPow12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    ((mfPow12DivDelta hmN w f hf_q).1 :
      MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
      (mfWeight12DivDeltaFun w (_root_.ModularForm.mcast (by push_cast; ring) (f.pow 12))).meromorphicFunction :=
  coe_mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring) (f.pow 12))
    (pow_qExpansion_mem_subfield 12 f hf_q)

/-- `f^{12} / E₄^{3 w}` in `LOneK N m hmN`. -/
def mfPow12DivE4 {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    LOneK N m hmN :=
  mfPow12DivDelta hmN w f hf_q / ((jUnit hmN : LOneK N m hmN) ^ w)

/-- Quotient `f₁ / f₂` of two weight-`w` modular forms in `LOneK N m hmN`. -/
def mfRatio {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    LOneK N m hmN :=
  mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (f₂.pow 11)))
      (mul_pow_eleven_qExpansion_mem f₁ f₂ hf₁_q hf₂_q) /
    mfPow12DivDelta hmN w f₂ hf₂_q

theorem mfPow12DivDelta_ne_zero {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf_q : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf0 : f ≠ 0) :
    mfPow12DivDelta hmN w f hf_q ≠ 0 := by
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, f τ ≠ 0 := by
    by_contra h; push Not at h; exact hf0 (by ext τ; exact h τ)
  intro h0
  have hval := congrArg (fun x : LOneK N m hmN ↦
    (x.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ))) h0
  rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk,
    Subfield.coe_zero, Subfield.coe_zero, congrFun MeromorphicFunction.coe_zero _,
    OnePoint.coe_eq_coe] at hval
  simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast] at hval
  have h12 : (f.pow 12) τ ≠ 0 := by
    change f τ ^ 12 ≠ 0
    exact pow_ne_zero 12 hτ
  have hD : _root_.ModularForm.discriminant τ ^ (- (w : ℤ)) ≠ 0 :=
    zpow_ne_zero _ (_root_.ModularForm.discriminant_ne_zero τ)
  exact mul_ne_zero h12 hD hval

private lemma ext_ofQuotient_bridge {N : ℕ}
    {F G : MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with | h τ => exact h τ)

theorem mfRatio_pow_twelve_mul_delta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂0 : f₂ ≠ 0) :
    mfRatio hmN w f₁ f₂ hf₁_q hf₂_q ^ 12 * mfPow12DivDelta hmN w f₂ hf₂_q =
      mfPow12DivDelta hmN w f₁ hf₁_q := by
  have hden0 := mfPow12DivDelta_ne_zero hmN w f₂ hf₂_q hf₂0
  rw [mfRatio, div_pow]
  have hpow12 :
      mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (f₂.pow 11)))
          (mul_pow_eleven_qExpansion_mem f₁ f₂ hf₁_q hf₂_q) ^ 12 =
        mfPow12DivDelta hmN w f₁ hf₁_q * (mfPow12DivDelta hmN w f₂ hf₂_q) ^ 11 := by
    apply Subtype.ext; apply Subtype.ext; apply ext_ofQuotient_bridge
    intro τ
    have hL0 : ((mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring)
        (f₁.mul (f₂.pow 11))) (mul_pow_eleven_qExpansion_mem f₁ f₂ hf₁_q hf₂_q)).1.1 :
        MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) =
        ((f₁ τ * f₂ τ ^ 11) * (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ)) : ℂ) := by
      rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl
    have h1 : ((mfPow12DivDelta hmN w f₁ hf₁_q).1.1 : MeromorphicFunction _)
        (ofQuotient (Quotient.mk _ τ)) =
        (f₁ τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ)) : ℂ) := by
      rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
    have h2 : ((mfPow12DivDelta hmN w f₂ hf₂_q).1.1 : MeromorphicFunction _)
        (ofQuotient (Quotient.mk _ τ)) =
        (f₂ τ ^ 12 * (_root_.ModularForm.discriminant τ) ^ (- (w : ℤ)) : ℂ) := by
      rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
      simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast]; rfl
    change (((mfWeight12DivDelta hmN w _ _).1.1 : MeromorphicFunction _) ^ 12)
        (ofQuotient (Quotient.mk _ τ)) =
      (((mfPow12DivDelta hmN w f₁ hf₁_q).1.1 : MeromorphicFunction _) *
        (((mfPow12DivDelta hmN w f₂ hf₂_q).1.1 : MeromorphicFunction _) ^ 11))
        (ofQuotient (Quotient.mk _ τ))
    rw [MeromorphicFunction.pow_apply_of_eq_coe hL0,
      MeromorphicFunction.mul_apply_of_eq_coe h1 (MeromorphicFunction.pow_apply_of_eq_coe h2 11)]
    congr 1; ring
  rw [hpow12, div_mul_eq_mul_div, mul_assoc, pow_succ _ 11]
  have hp11 : (mfPow12DivDelta hmN w f₂ hf₂_q) ^ 11 ≠ 0 := pow_ne_zero 11 hden0
  field_simp [hden0, hp11]

theorem mfRatio_pow_twelve_mul_E4 {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂0 : f₂ ≠ 0) :
    mfRatio hmN w f₁ f₂ hf₁_q hf₂_q ^ 12 * mfPow12DivE4 hmN w f₂ hf₂_q =
      mfPow12DivE4 hmN w f₁ hf₁_q := by
  rw [mfPow12DivE4, mfPow12DivE4, ← mul_div_assoc,
    mfRatio_pow_twelve_mul_delta hmN w f₁ f₂ hf₁_q hf₂_q hf₂0]

theorem gActionLOneK_mfWeight12DivDelta {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (g g_tr : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (hg_q : ∀ n : ℕ, (qExpansion 1 g).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hgtr_q : ∀ n : ℕ, (qExpansion 1 g_tr).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (a : (ZMod N)ˣ) (γ : SL(2, ℤ))
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a)
    (hsl : (g_tr : ℍ → ℂ) = ((g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ γ)) :
    gActionLOneK hmN a (mfWeight12DivDelta hmN w g hg_q) = mfWeight12DivDelta hmN w g_tr hgtr_q := by
  apply Subtype.ext; apply Subtype.ext
  change ((unop (modularFunctionFieldGLAction N (diagSL N a))
      (mfWeight12DivDelta hmN w g hg_q).1).1 : MeromorphicFunction _) = _
  rw [modularFunctionFieldGLAction_toGL, coe_unop_modularFunctionFieldActionZMod_apply,
    coe_mfWeight12DivDelta, coe_mfWeight12DivDelta, ← hγ, modularFunctionActionZMod_map]
  apply ext_ofQuotient_bridge; intro τ
  rw [mfWeight12DivDelta_slash_meromorphic, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  have hsl' : (g : ℍ → ℂ) ∣[((12 * w : ℕ) : ℤ)] γ = g_tr := by
    rw [_root_.ModularForm.SL_slash]; exact hsl.symm
  rw [hsl']; rfl

theorem gActionLOneK_mfRatio {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (w : ℕ) (f₁ f₂ f₁_tr f₂_tr : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf₁_q : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂_q : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₁tr_q : ∀ n : ℕ, (qExpansion 1 f₁_tr).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂tr_q : ∀ n : ℕ, (qExpansion 1 f₂_tr).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (a : (ZMod N)ˣ) (γ : SL(2, ℤ))
    (hγ : Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ = diagSL N a)
    (hsl₁ : (f₁_tr : ℍ → ℂ) = ((f₁ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ))
    (hsl₂ : (f₂_tr : ℍ → ℂ) = ((f₂ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ γ)) :
    gActionLOneK hmN a (mfRatio hmN w f₁ f₂ hf₁_q hf₂_q) =
      mfRatio hmN w f₁_tr f₂_tr hf₁tr_q hf₂tr_q := by
  have hnum := gActionLOneK_mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) (f₁.mul (f₂.pow 11)))
    (_root_.ModularForm.mcast (by push_cast; ring) (f₁_tr.mul (f₂_tr.pow 11)))
    (mul_pow_eleven_qExpansion_mem f₁ f₂ hf₁_q hf₂_q)
    (mul_pow_eleven_qExpansion_mem f₁_tr f₂_tr hf₁tr_q hf₂tr_q) a γ hγ (by
      change (f₁_tr : ℍ → ℂ) * (f₂_tr : ℍ → ℂ) ^ 11 =
        ((f₁ : ℍ → ℂ) * (f₂ : ℍ → ℂ) ^ 11) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ γ
      have hm := _root_.ModularForm.mul_slash (w : ℤ) ((11 * w : ℕ) : ℤ) (mapGL ℝ γ)
        (f₁ : ℍ → ℂ) ((f₂ : ℍ → ℂ) ^ 11)
      have h12 : (w : ℤ) + ((11 * w : ℕ) : ℤ) = ((12 * w : ℕ) : ℤ) := by push_cast; ring
      rw [h12, mapGL_abs_det γ, one_smul] at hm
      rw [hm, slash_pow_eq 11 (f₂ : ℍ → ℂ) γ, ← hsl₁, ← hsl₂])
  have hden := gActionLOneK_mfWeight12DivDelta hmN w
    (_root_.ModularForm.mcast (by push_cast; ring) (f₂.pow 12))
    (_root_.ModularForm.mcast (by push_cast; ring) (f₂_tr.pow 12))
    (pow_qExpansion_mem_subfield 12 f₂ hf₂_q)
    (pow_qExpansion_mem_subfield 12 f₂_tr hf₂tr_q) a γ hγ (by
      change (f₂_tr : ℍ → ℂ) ^ 12 = ((f₂ : ℍ → ℂ) ^ 12) ∣[((12 * w : ℕ) : ℤ)] mapGL ℝ γ
      rw [slash_pow_eq 12 (f₂ : ℍ → ℂ) γ, ← hsl₂])
  rw [mfRatio, mfRatio, map_div₀, hnum]
  exact congrArg (_ / ·) hden

end ModularRatioLOneK

end Lib.HilbertModularForms.Silliman.DegreeOne
