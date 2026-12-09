module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesBdry
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivAct
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesPeriod
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesInfEquivActBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKChartBase
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PowerSeries.Basic

/-!
# Invariance of `cuspConstTermHom` under `j⁻¹`-Twisting (`g = 1`)

Proves `cuspConstTermHom_mul_jInvPow`: for `W := W_r B hcase r`, `W' := W_qr B hcase q r`,
`y ∈ root12Submodule A_inf K W'.aInf`, and `x ∈ root12Submodule A_inf K W.aInf` related by
`x.1 = y.1 * ((jUnit hmN)⁻¹ : _) ^ ((vgMid B (pe * m)).D * q)`, we have
`cuspConstTermHom ... W' z y = cuspConstTermHom ... W z x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Complex Filter IsLocalRing
  Matrix.SpecialLinearGroup MulOpposite Subgroup.CompactifiedQuotient TauCeti
  TauCeti.AlgebraicGeometry TauCeti.ModularForm TauCeti.RiemannSurface UpperHalfPlane
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical Matrix MatrixGroups ModularForm nonZeroDivisors Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section ConstTermShift

attribute [local instance] trivMulActionFinTwo

variable {p m : ℕ} [Fact p.Prime] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
  {E : UnramifiedCyclotomicExt p ℤ_[p] m}

private lemma ext_ofQuotient_gOne_shift {N : ℕ}
    {F G : MeromorphicFunction ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient}
    (h : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) : F = G :=
  DFunLike.coe_injective <| F.continuous.ext_on Subgroup.CompactifiedQuotient.dense_range_ofQuotient
    G.continuous (by rintro _ ⟨p, rfl⟩; induction p using Quotient.inductionOn with | h τ => exact h τ)
private lemma qExpansion_mul_mem_closure {N m : ℕ} [NeZero N] {w₁ w₂ : ℕ}
    (f₁ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w₁ : ℤ))
    (f₂ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w₂ : ℤ))
    (hf₁ : ∀ n : ℕ, (qExpansion 1 f₁).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (hf₂ : ∀ n : ℕ, (qExpansion 1 f₂).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (n : ℕ) :
    (qExpansion 1 (_root_.ModularForm.mcast rfl (f₁.mul f₂))).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
  have hm_eq : (qExpansion 1 (_root_.ModularForm.mcast rfl (f₁.mul f₂)) : PowerSeries ℂ) = qExpansion 1 f₁ * qExpansion 1 f₂ := by
    rw [← _root_.ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods_Gamma1_map N)]; rfl
  rw [hm_eq, PowerSeries.coeff_mul]
  exact Subring.sum_mem (Subfield.closure {z : ℂ | z ^ m = 1}).toSubring fun p _ ↦ Subring.mul_mem _ (hf₁ p.1) (hf₂ p.2)
private lemma qExpansion_pow_mem_closure {N m : ℕ} [NeZero N] {w : ℕ}
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hf : ∀ n : ℕ, (qExpansion 1 f).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (k n : ℕ) :
    (qExpansion 1 (f.pow k)).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1} := by
  rw [_root_.ModularForm.qExpansion_pow one_pos (one_mem_strictPeriods_Gamma1_map N) f k]
  induction k generalizing n with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> [exact one_mem _; exact zero_mem _]
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Subring.sum_mem (Subfield.closure {z : ℂ | z ^ m = 1}).toSubring fun p _ ↦ Subring.mul_mem _ (ih p.1) (hf p.2)
private lemma slash_pow_eq_shift {N : ℕ} {w : ℤ}
    (f : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) w) (A : SL(2, ℤ)) (k : ℕ) :
    (((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) ∣[(k : ℤ) * w] mapGL ℝ A) = ((f : ℍ → ℂ) ∣[w] mapGL ℝ A) ^ k := by
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ)| = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A)
    change (Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ) = 1 at h; rw [h, abs_one]
  induction k with
  | zero =>
    have h0 : ((f.pow 0 : _root_.ModularForm _ _) : ℍ → ℂ) = 1 := funext fun x ↦ pow_zero (f x)
    ext τ; rw [h0]; simp [_root_.ModularForm.slash_apply]
  | succ k ih =>
    have hkw : ((k : ℤ) * w) + w = (((k + 1 : ℕ) : ℤ) * w) := by push_cast; ring
    have hm := _root_.ModularForm.mul_slash ((k : ℤ) * w) w (mapGL ℝ A) ((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) (f : ℍ → ℂ)
    rw [hdet, one_smul, hkw] at hm
    rw [show ((f.pow (k + 1) : _root_.ModularForm _ _) : ℍ → ℂ) = ((f.pow k : _root_.ModularForm _ _) : ℍ → ℂ) * (f : ℍ → ℂ) from rfl, hm, ih, pow_succ]

private lemma jLOneK_ofQuotient_mk {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (τ : ℍ) :
    ((jLOneK hmN : LOneK N m hmN).1.1 (ofQuotient (Quotient.mk _ τ)) : OnePoint ℂ) =
      ((_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ : ℂ) : OnePoint ℂ) := by
  rw [show (jLOneK hmN : LOneK N m hmN).1.1 = Subgroup.compactifiedQuotientComap
      (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
      ModularGroup.jMeromorphicFunction from coe_modularFunctionFieldMapOfLevelOne_apply _,
    _root_.Subgroup.compactifiedQuotientComap_apply,
    _root_.Subgroup.compactifiedQuotientMap_ofQuotient,
    ModularGroup.coe_jMeromorphicFunction, ModularGroup.jSphere_ofQuotient]
  erw [ModularGroup.jQuotient_mk]
  exact congrArg OnePoint.some (TauCeti.ModularForm.j_apply τ)

private lemma jLOneK_pow_ofQuotient_mk {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (k : ℕ)
    (τ : ℍ) :
    ((jLOneK hmN : LOneK N m hmN) ^ k).1.1 (ofQuotient (Quotient.mk _ τ)) =
      (((_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ) ^ k : ℂ) : OnePoint ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact MeromorphicFunction.mul_apply_of_eq_coe ih (jLOneK_ofQuotient_mk hmN τ)

private lemma coe_mfW12_ofQuotient {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (w : ℕ)
    (G12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((12 * w : ℕ) : ℤ))
    (hG : ∀ n : ℕ, (qExpansion 1 G12).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (τ : ℍ) :
    ((mfWeight12DivDelta hmN w G12 hG).1.1 (ofQuotient (Quotient.mk _ τ)) : OnePoint ℂ) =
      ((G12 τ * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) : ℂ) : OnePoint ℂ) := by
  rw [coe_mfWeight12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]; rfl

private lemma coe_mfPow12_ofQuotient {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N) (w : ℕ)
    (F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ))
    (hF : ∀ n : ℕ, (qExpansion 1 F).coeff n ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (τ : ℍ) :
    ((mfPow12DivDelta hmN w F hF).1.1 (ofQuotient (Quotient.mk _ τ)) : OnePoint ℂ) =
      ((F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)) : ℂ) : OnePoint ℂ) := by
  rw [coe_mfPow12DivDelta, IsWeakForm.meromorphicFunction_ofQuotient_mk]
  simp only [Pi.mul_apply, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_pow, Pi.pow_apply]

private lemma e12_qExpansion_mem_closure {N m : ℕ} [NeZero N] (i : ℕ) :
    (qExpansion 1 (evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N)).coeff i ∈
      Subfield.closure {z : ℂ | z ^ m = 1} :=
  let ⟨c, hc⟩ := (evenLevelOneUnitForm_qExpansion_int 12 (Or.inr (by decide)) (by decide) N).2 i
  hc ▸ (Subfield.closure _).intCast_mem c

private lemma e12_apply_eq (N : ℕ) [NeZero N] (τ : ℍ) :
    (evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N : ℍ → ℂ) τ =
      _root_.ModularForm.E₄ τ ^ 3 := by
  change (_root_.ModularForm.E₄ τ ^ 3) * (_root_.ModularForm.E₆ τ ^ 0) = _; rw [pow_zero, mul_one]

private lemma mfRatio_mul_jPow_eq_shift {N m w n : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (F₁ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) (hF₁_q : ∀ i, (qExpansion 1 F₁).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1})
    (W_F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) (hW_q : ∀ i, (qExpansion 1 W_F).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (hW0 : W_F ≠ 0)
    (W'_F : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ)) (hW'_q : ∀ i, (qExpansion 1 W'_F).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1}) (hW'0 : W'_F ≠ 0)
    (hW'τ : ∀ τ : ℍ, W'_F τ = W_F τ * _root_.ModularForm.discriminant τ ^ n)
    (hwE : (w : ℤ) + ((n : ℤ) * 12) = ((w + 12 * n : ℕ) : ℤ))
    (U1E : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ))
    (hU1E_def : U1E = _root_.ModularForm.mcast hwE (F₁.mul ((evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N).pow n)))
    (hU1E_q : ∀ i, (qExpansion 1 U1E).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1}) :
    mfRatio hmN w F₁ W_F hF₁_q hW_q * (jLOneK hmN) ^ n = mfRatio hmN (w + 12 * n) U1E W'_F hU1E_q hW'_q := by
  let B₁ := mfPow12DivDelta hmN w W_F hW_q
  let A₁ := mfWeight12DivDelta hmN w (_root_.ModularForm.mcast (by push_cast; ring) (F₁.mul (W_F.pow 11)))
    (mul_pow_eleven_qExpansion_mem F₁ W_F hF₁_q hW_q)
  let BW' := mfPow12DivDelta hmN (w + 12 * n) W'_F hW'_q
  let A_U1E := mfWeight12DivDelta hmN (w + 12 * n) (_root_.ModularForm.mcast (by push_cast; ring) (U1E.mul (W'_F.pow 11)))
    (mul_pow_eleven_qExpansion_mem U1E W'_F hU1E_q hW'_q)
  have hB1 : B₁ ≠ 0 := mfPow12DivDelta_ne_zero hmN w W_F hW_q hW0
  have hBW' : BW' ≠ 0 := mfPow12DivDelta_ne_zero hmN (w + 12 * n) W'_F hW'_q hW'0
  change (A₁ / B₁) * (jLOneK hmN) ^ n = A_U1E / BW'
  rw [div_mul_eq_mul_div, div_eq_div_iff hB1 hBW']
  apply Subtype.ext; apply Subtype.ext; refine ext_ofQuotient_gOne_shift fun τ ↦ ?_
  change ((A₁.1.1 * ((jLOneK hmN : LOneK N m hmN) ^ n).1.1) * BW'.1.1) (ofQuotient (Quotient.mk _ τ)) =
    (A_U1E.1.1 * B₁.1.1) (ofQuotient (Quotient.mk _ τ))
  rw [MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.mul_apply_of_eq_coe (coe_mfW12_ofQuotient hmN w _ _ τ) (jLOneK_pow_ofQuotient_mk hmN n τ))
      (coe_mfPow12_ofQuotient hmN (w + 12 * n) W'_F hW'_q τ),
    MeromorphicFunction.mul_apply_of_eq_coe (coe_mfW12_ofQuotient hmN (w + 12 * n) _ _ τ)
      (coe_mfPow12_ofQuotient hmN w W_F hW_q τ)]
  congr 1
  have hU1Eτ : U1E τ = F₁ τ * (_root_.ModularForm.E₄ τ ^ 3) ^ n := by
    rw [hU1E_def, _root_.ModularForm.coe_mcast, _root_.ModularForm.coe_mul, Pi.mul_apply,
      _root_.ModularForm.coe_pow, Pi.pow_apply, e12_apply_eq]
  have hDn : (_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ) ^ n *
      _root_.ModularForm.discriminant τ ^ n = (_root_.ModularForm.E₄ τ ^ 3) ^ n := by
    rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero n (_root_.ModularForm.discriminant_ne_zero τ))]
  change (((F₁ τ * W_F τ ^ 11) * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))) *
      (_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ) ^ n) *
      (W'_F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-((w + 12 * n : ℕ) : ℤ))) =
    ((U1E τ * W'_F τ ^ 11) * _root_.ModularForm.discriminant τ ^ (-((w + 12 * n : ℕ) : ℤ))) *
      (W_F τ ^ 12 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)))
  have h12' : W'_F τ ^ 12 = (W_F τ * _root_.ModularForm.discriminant τ ^ n) * W'_F τ ^ 11 := by
    rw [← hW'τ τ]; ring
  have h12 : W_F τ ^ 12 = W_F τ * W_F τ ^ 11 := by ring
  rw [hU1Eτ, h12', h12]
  calc (((F₁ τ * W_F τ ^ 11) * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))) *
          (_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ) ^ n) *
          ((W_F τ * _root_.ModularForm.discriminant τ ^ n * W'_F τ ^ 11) *
            _root_.ModularForm.discriminant τ ^ (-((w + 12 * n : ℕ) : ℤ)))
      = ((_root_.ModularForm.E₄ τ ^ 3 / _root_.ModularForm.discriminant τ) ^ n *
            _root_.ModularForm.discriminant τ ^ n) *
          (F₁ τ * W'_F τ ^ 11 * _root_.ModularForm.discriminant τ ^ (-((w + 12 * n : ℕ) : ℤ)) *
            (W_F τ * W_F τ ^ 11 * _root_.ModularForm.discriminant τ ^ (-(w : ℤ)))) := by ring
    _ = ((F₁ τ * (_root_.ModularForm.E₄ τ ^ 3) ^ n * W'_F τ ^ 11) *
          _root_.ModularForm.discriminant τ ^ (-((w + 12 * n : ℕ) : ℤ))) *
          ((W_F τ * W_F τ ^ 11) * _root_.ModularForm.discriminant τ ^ (-(w : ℤ))) := by rw [hDn]; ring

private lemma qExpansion_U1E_slash_eq {N w n : ℕ} [NeZero N]
    (F₁ : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w : ℤ)) (A : SL(2, ℤ))
    (hwE : (w : ℤ) + ((n : ℤ) * 12) = ((w + 12 * n : ℕ) : ℤ)) :
    let E12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 12 :=
      evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N
    let U1E : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) ((w + 12 * n : ℕ) : ℤ) :=
      _root_.ModularForm.mcast hwE (F₁.mul (E12.pow n))
    (UpperHalfPlane.qExpansion (N : ℝ) ((U1E : ℍ → ℂ) ∣[((w + 12 * n : ℕ) : ℤ)] mapGL ℝ A) : LaurentSeries ℂ) =
      (UpperHalfPlane.qExpansion (N : ℝ) ((F₁ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) : LaurentSeries ℂ) *
        (UpperHalfPlane.qExpansion (N : ℝ) (E12 : ℍ → ℂ) : LaurentSeries ℂ) ^ n := by
  intro E12 U1E
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hper := natCast_mem_strictPeriods_conjAct_of_Gamma_le (Subgroup.map_mono (Gamma_le_Gamma1 N)) A
  have hdet : |(Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ)| = 1 := by
    have h := Matrix.SpecialLinearGroup.det_coe (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) A)
    change (Matrix.GeneralLinearGroup.det (mapGL ℝ A) : ℝ) = 1 at h; rw [h, abs_one]
  have hsl : ((U1E : ℍ → ℂ) ∣[((w + 12 * n : ℕ) : ℤ)] mapGL ℝ A) =
      (_root_.ModularForm.translate F₁ (mapGL ℝ A) : ℍ → ℂ) *
        (((_root_.ModularForm.translate E12 (mapGL ℝ A)).pow n : _root_.ModularForm _ _) : ℍ → ℂ) := by
    have hm := _root_.ModularForm.mul_slash (w : ℤ) ((n : ℤ) * 12) (mapGL ℝ A)
      (F₁ : ℍ → ℂ) ((E12.pow n : _root_.ModularForm _ _) : ℍ → ℂ)
    rw [hdet, one_smul] at hm
    have hcoe : (U1E : ℍ → ℂ) = (F₁ : ℍ → ℂ) * (E12.pow n : ℍ → ℂ) := by
      ext τ; exact congrFun (_root_.ModularForm.coe_mcast hwE _) τ
    rw [hcoe, ← hwE, hm, slash_pow_eq_shift E12 A n]
    ext τ
    change ((F₁ : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ A) τ * ((E12 : ℍ → ℂ) ∣[(12 : ℤ)] mapGL ℝ A) τ ^ n =
      (_root_.ModularForm.translate F₁ (mapGL ℝ A)) τ *
        ((_root_.ModularForm.translate E12 (mapGL ℝ A)).pow n : _root_.ModularForm _ _) τ
    rw [_root_.ModularForm.coe_pow, Pi.pow_apply]; rfl
  have h1 := _root_.ModularForm.qExpansion_mul_coe hNpos hper
    (_root_.ModularForm.translate F₁ (mapGL ℝ A)) ((_root_.ModularForm.translate E12 (mapGL ℝ A)).pow n)
  have h2 := _root_.ModularForm.qExpansion_pow hNpos hper (_root_.ModularForm.translate E12 (mapGL ℝ A)) n
  have htr : ((_root_.ModularForm.translate E12 (mapGL ℝ A) : _root_.ModularForm _ _) : ℍ → ℂ) =
      (E12 : ℍ → ℂ) := evenLevelOneUnitForm_slash 12 (Or.inr (by decide)) (by decide) N A
  have hq_eq : UpperHalfPlane.qExpansion (N : ℝ) ((U1E : ℍ → ℂ) ∣[((w + 12 * n : ℕ) : ℤ)] mapGL ℝ A) =
      UpperHalfPlane.qExpansion (N : ℝ) (_root_.ModularForm.translate F₁ (mapGL ℝ A)) *
        UpperHalfPlane.qExpansion (N : ℝ) (E12 : ℍ → ℂ) ^ n := by
    rw [hsl, h1, h2, htr]
  rw [hq_eq, map_mul, map_pow]; rfl

private lemma qExpansion_E12_pow_coeff_zero (N n : ℕ) [NeZero N] :
    ((UpperHalfPlane.qExpansion (N : ℝ)
      (evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N : ℍ → ℂ) : LaurentSeries ℂ) ^ n).coeff 0 = 1 := by
  let E12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 12 :=
    evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N
  have hqN : UpperHalfPlane.qExpansion N (E12 : ℍ → ℂ) = PowerSeries.expand N (NeZero.ne N) (qExpansion 1 E12) := by
    simpa using TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex E12 (one_mem_strictPeriods_Gamma1_map N))
      (ModularFormClass.analyticAt_cuspFunction_zero E12 one_pos (one_mem_strictPeriods_Gamma1_map N))
  rw [← map_pow (HahnSeries.ofPowerSeries ℤ ℂ), show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff, hqN]
  have h0 := PowerSeries.coeff_expand_mul (p := N) (NeZero.ne N) (qExpansion 1 E12) 0
  rw [mul_zero] at h0
  rw [h0, (evenLevelOneUnitForm_qExpansion_int 12 (Or.inr (by decide)) (by decide) N).1, one_pow]

private lemma field_ratio_eq_aux {F : Type*} [Field F] {y x u₁ u₂ j r A B : F}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hB : B ≠ 0)
    (hy : y = x * j) (hmul : r * (u₁ * j) = u₂) (hr : r * B = A) :
    (y / u₂) * A = (x / u₁) * B := by
  have hdiv : (y / u₂) * u₂ = (x / u₁) * (u₁ * j) := by
    rw [div_mul_cancel₀ y hu₂, ← mul_assoc, div_mul_cancel₀ x hu₁, hy]
  calc (y / u₂) * A = (y / u₂) * (r * B) := by rw [hr]
    _ = ((y / u₂) * u₂) * (r / u₂) * B := by field_simp
    _ = ((x / u₁) * (u₁ * j)) * (r / u₂) * B := by rw [hdiv]
    _ = (x / u₁) * ((r * (u₁ * j)) / u₂) * B := by ring
    _ = (x / u₁) * B := by rw [hmul, div_self hu₂, mul_one]

private lemma laurent_constTerm_cancel {L_y L_x Q₂ Q_U1E D_neg : LaurentSeries ℂ}
    {cy cx z₂ z₁ : ℂ} (hLy_neg : ∀ i : ℤ, i < 0 → L_y.coeff i = 0)
    (hLx_neg : ∀ i : ℤ, i < 0 → L_x.coeff i = 0) (hQ₂_neg : ∀ i : ℤ, i < 0 → Q₂.coeff i = 0)
    (hQU_neg : ∀ i : ℤ, i < 0 → Q_U1E.coeff i = 0) (hLy_0 : L_y.coeff 0 = cy)
    (hLx_0 : L_x.coeff 0 = cx) (hQ₂_0 : Q₂.coeff 0 = z₂) (hQU_0 : Q_U1E.coeff 0 = z₁)
    (hQU_ne0 : Q_U1E ≠ 0) (hD_ne0 : D_neg ≠ 0)
    (hmul : L_y * ((Q₂ * Q_U1E ^ 11) * D_neg) = L_x * (Q_U1E ^ 12 * D_neg)) : z₂ * cy = z₁ * cx := by
  have hprod : (L_y * Q₂) * (Q_U1E ^ 11 * D_neg) = (L_x * Q_U1E) * (Q_U1E ^ 11 * D_neg) := by
    calc (L_y * Q₂) * (Q_U1E ^ 11 * D_neg) = L_y * ((Q₂ * Q_U1E ^ 11) * D_neg) := by ring
      _ = L_x * (Q_U1E ^ 12 * D_neg) := hmul
      _ = (L_x * Q_U1E) * (Q_U1E ^ 11 * D_neg) := by ring
  have hcancel := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 11 hQU_ne0) hD_ne0) hprod
  have hc0 := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 0) hcancel
  rw [show (0 : ℤ) = 0 + 0 from rfl, hahn_mul_coeff_add_of_vanish_lt hLy_neg hQ₂_neg,
    hahn_mul_coeff_add_of_vanish_lt hLx_neg hQU_neg, hQ₂_0, hQU_0, hLy_0, hLx_0] at hc0
  rw [mul_comm z₂ cy, mul_comm z₁ cx]; exact hc0

theorem cuspConstTermHom_mul_jInvPow {pe q : ℕ} [NeZero pe]
    {B : RLocCyclotomicBridge p hm hcop E} (C : CuspLocalLiftBridge B (dvd_mul_left m pe))
    (hcop_pe : Nat.Coprime m pe) (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe))
    (hcase : (p ∣ pe ∧ (p = 2 → 4 ∣ pe)) ∨ 3 ≤ m)
    (r : Fin (m_per B pe)) (z : Gamma1CuspsUnram pe m)
    (y : let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (LOneK (pe * m) m hmN) (W_qr B hcase q r).aInf)
    (x : let hmN := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK (pe * m) m hmN) := (rLocToLOneK B hmN).toAlgebra
      have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
      root12Submodule (projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)) (LOneK (pe * m) m hmN) (W_r B hcase r).aInf)
    (hx : x.1 = y.1 * (((jUnit (N := pe * m) (dvd_mul_left m pe))⁻¹ : _) :
      LOneK (pe * m) m (dvd_mul_left m pe)) ^ ((vgMid B (pe * m)).D * q))
    (hw_odd : Odd (2 * r.1 + 13)) (hw13 : 13 ≤ 2 * r.1 + 13)
    (hw'_odd : Odd ((2 * r.1 + 13) + 12 * ((vgMid B (pe * m)).D * q)))
    (hw'13 : 13 ≤ (2 * r.1 + 13) + 12 * ((vgMid B (pe * m)).D * q)) :
    cuspConstTermHom C hcop_pe hpe hw'_odd hw'13 (W_qr B hcase q r) z y =
      cuspConstTermHom C hcop_pe hpe hw_odd hw13 (W_r B hcase r) z x := by
  let N := pe * m; let hmN : m ∣ N := dvd_mul_left m pe; let _ : Algebra B.RLoc (LOneK N m hmN) := (rLocToLOneK B hmN).toAlgebra
  have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.1; have _ := (infinityChart_finite_frac_ic_aux B hmN rfl).2.2
  let W := W_r B hcase r; let n := (vgMid B N).D * q; let W' := W_qr B hcase q r
  let w := 2 * r.1 + 13; let w' := w + 12 * n; let U₁ := cuspUnitForm B hpe z w hw_odd hw13; let U₂ := cuspUnitForm B hpe z w' hw'_odd hw'13
  apply B.toCyclotomicField_injective; apply (cyclotomicFieldToComplex m).injective
  have hcz (P : PowerSeries B.RLoc) : C.rNToComplex (C.rLocToRN (PowerSeries.constantCoeff P)) =
      (laurentSeriesOfRN C (P.map C.rLocToRN)).coeff 0 := by
    rw [laurentSeriesOfRN, RingHom.comp_apply, show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_map]
  let E12 : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) 12 := evenLevelOneUnitForm 12 (Or.inr (by decide)) (by decide) N
  have hwE : (w : ℤ) + ((n : ℤ) * 12) = (w' : ℤ) := by dsimp [w']; omega
  let U1E : _root_.ModularForm ((Gamma1 N).map (mapGL ℝ)) (w' : ℤ) := _root_.ModularForm.mcast hwE (U₁.FA.mul (E12.pow n))
  have hU1E_q : ∀ i : ℕ, (qExpansion 1 U1E).coeff i ∈ Subfield.closure {z : ℂ | z ^ m = 1} := fun i ↦ by
    have hcoe : (U1E : ℍ → ℂ) = (_root_.ModularForm.mcast rfl (U₁.FA.mul (E12.pow n)) : ℍ → ℂ) := by
      ext τ; exact (congrFun (_root_.ModularForm.coe_mcast hwE _) τ).trans
        (congrFun (_root_.ModularForm.coe_mcast rfl _) τ).symm
    have hq_mc : qExpansion 1 U1E = qExpansion 1 (_root_.ModularForm.mcast rfl (U₁.FA.mul (E12.pow n))) :=
      congrArg (UpperHalfPlane.qExpansion 1) hcoe
    rw [hq_mc]
    exact qExpansion_mul_mem_closure (m := m) U₁.FA (E12.pow n) U₁.hFA_q
      (qExpansion_pow_mem_closure E12 (e12_qExpansion_mem_closure (m := m)) n) i
  let Q₂ := (UpperHalfPlane.qExpansion (N : ℝ) ((U₂.FA : ℍ → ℂ) ∣[(w' : ℤ)] mapGL ℝ z.rep) : LaurentSeries ℂ)
  let Q₁ := (UpperHalfPlane.qExpansion (N : ℝ) ((U₁.FA : ℍ → ℂ) ∣[(w : ℤ)] mapGL ℝ z.rep) : LaurentSeries ℂ)
  let Q_E := (UpperHalfPlane.qExpansion (N : ℝ) (E12 : ℍ → ℂ) : LaurentSeries ℂ)
  let Q_U1E := (UpperHalfPlane.qExpansion (N : ℝ) ((U1E : ℍ → ℂ) ∣[(w' : ℤ)] mapGL ℝ z.rep) : LaurentSeries ℂ)
  have hQ_U1E_eq : Q_U1E = Q₁ * Q_E ^ n := qExpansion_U1E_slash_eq U₁.FA z.rep hwE
  have hQ2_0 : Q₂.coeff 0 = (U₂.z0 : ℂ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, ← U₂.hFA_sl]; simpa [N] using U₂.hz0
  have hQ1_0 : Q₁.coeff 0 = (U₁.z0 : ℂ) := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, ← U₁.hFA_sl]; simpa [N] using U₁.hz0
  have hQ1En_0 : (Q₁ * Q_E ^ n).coeff 0 = (U₁.z0 : ℂ) := by
    rw [show (0 : ℤ) = 0 + 0 from rfl, hahn_mul_coeff_add_of_vanish_lt (fun i hi ↦ coeff_ofPowerSeries_of_lt _ hi)
      (fun j hj ↦ by rw [← map_pow (HahnSeries.ofPowerSeries ℤ ℂ)]; exact coeff_ofPowerSeries_of_lt _ hj),
      hQ1_0, qExpansion_E12_pow_coeff_zero N n, mul_one]
  have hU1E_ne : U1E ≠ 0 := fun h0 ↦ by
    have h0' : Q_U1E = 0 := by
      dsimp only [Q_U1E]; rw [show (U1E : ℍ → ℂ) = 0 from congrArg DFunLike.coe h0,
        SlashAction.zero_slash, UpperHalfPlane.qExpansion_zero, map_zero]
    have hz0 : (U₁.z0 : ℂ) = 0 := by rw [← hQ1En_0, ← hQ_U1E_eq, h0', HahnSeries.coeff_zero]
    exact U₁.hz0_ndvd (by rw [Int.cast_eq_zero.mp hz0]; exact dvd_zero _)
  have hRatio_eq : U₁.u W * (jLOneK hmN) ^ n = mfRatio hmN w' U1E W'.F hU1E_q W'.hF_q :=
    mfRatio_mul_jPow_eq_shift hmN U₁.FA U₁.hFA_q W.F W.hF_q W.hF0 W'.F W'.hF_q W'.hF0
      (W_qr_F B hcase q r) hwE U1E rfl hU1E_q
  let fy : LOneK N m hmN := y.1 / U₂.u W'; let fx : LOneK N m hmN := x.1 / U₁.u W
  let A₂₁ := mfWeight12DivDelta hmN w' (_root_.ModularForm.mcast (by push_cast; ring) (U₂.FA.mul (U1E.pow 11)))
    (mul_pow_eleven_qExpansion_mem U₂.FA U1E U₂.hFA_q hU1E_q)
  let B_U1E := mfPow12DivDelta hmN w' U1E hU1E_q
  have hB_U1E_0 : B_U1E ≠ 0 := mfPow12DivDelta_ne_zero hmN w' U1E hU1E_q hU1E_ne
  have hy_eq : y.1 = x.1 * (jLOneK hmN) ^ n := by
    have hj : (((jUnit hmN : (LOneK N m hmN)ˣ)⁻¹ : _) : LOneK N m hmN) * jLOneK hmN = 1 := Units.inv_mul (jUnit hmN)
    rw [hx, mul_assoc, ← mul_pow, hj, one_pow, mul_one]
  have hLOneK_eq : fy * A₂₁ = fx * B_U1E :=
    field_ratio_eq_aux (U₁.u_ne_zero W) (U₂.u_ne_zero W') hB_U1E_0 hy_eq
      (hRatio_eq ▸ mfRatio_mul_mfRatio hmN w' U₂.FA U1E W'.F U₂.hFA_q hU1E_q W'.hF_q hU1E_ne W'.hF0)
      (div_mul_cancel₀ A₂₁ hB_U1E_0)
  let L_y := (cuspLOneKFracHom C z.rep fy).1; let L_x := (cuspLOneKFracHom C z.rep fx).1
  have hLy_neg : ∀ i : ℤ, i < 0 → L_y.coeff i = 0 := fun i hi ↦ by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W' U₂ y; change _ = L_y at hps
    rw [← hps, laurentSeriesOfRN, RingHom.comp_apply, coeff_ofPowerSeries_of_lt _ hi]
  have hLx_neg : ∀ i : ℤ, i < 0 → L_x.coeff i = 0 := fun i hi ↦ by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W U₁ x; change _ = L_x at hps
    rw [← hps, laurentSeriesOfRN, RingHom.comp_apply, coeff_ofPowerSeries_of_lt _ hi]
  let D_neg_w' := (UpperHalfPlane.qExpansion (N : ℝ) _root_.ModularForm.discriminant : LaurentSeries ℂ) ^ (-(w' : ℤ))
  have hfrac_id (t : LOneK N m hmN) : (cuspLOneKFracHom C z.rep t).1 =
      laurentQExpansion (cuspDatumInftyGamma N) (unop (modularFunctionAction N z.rep) t.1.1) := by
    change laurentQExpansion (cuspDatumInftyGamma N) ((unop (modularFunctionFieldActionZMod N
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) z.rep)) t.1 : modularFunctionField N) : MeromorphicFunction _) = _
    rw [coe_unop_modularFunctionFieldActionZMod_apply, modularFunctionActionZMod_map]
  have hw12_pow : (12 : ℤ) * (w' : ℤ) = ((12 * w' : ℕ) : ℤ) := by push_cast; ring
  have hw12 : (w' : ℤ) + ((11 * w' : ℕ) : ℤ) = ((12 * w' : ℕ) : ℤ) := by push_cast; ring
  have hLB : (cuspLOneKFracHom C z.rep B_U1E).1 = Q_U1E ^ 12 * D_neg_w' := by
    rw [hfrac_id B_U1E, coe_mfPow12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w' _ z.rep]
    exact congrArg (· * D_neg_w') (qExpansion_pow12_slash U1E hw12_pow z.rep)
  have hLA : (cuspLOneKFracHom C z.rep A₂₁).1 = (Q₂ * Q_U1E ^ 11) * D_neg_w' := by
    rw [hfrac_id A₂₁, coe_mfWeight12DivDelta, laurentQExpansion_mfWeight12DivDelta_slash w' _ z.rep,
      qExpansion_mcast_mul_pow11_slash U₂.FA U1E hw12 z.rep]
  have hB_ne0_L : (cuspLOneKFracHom C z.rep B_U1E).1 ≠ 0 := fun h0 ↦
    hB_U1E_0 ((map_eq_zero (cuspLOneKFracHom C z.rep)).mp (Subtype.ext h0))
  have hD_ne0 : D_neg_w' ≠ 0 := right_ne_zero_of_mul (by rwa [← hLB])
  have hQU1E_ne0 : Q_U1E ≠ 0 := fun h0 ↦ hB_ne0_L (by rw [hLB, h0, zero_pow (by decide), zero_mul])
  have hmul_L : L_y * ((Q₂ * Q_U1E ^ 11) * D_neg_w') = L_x * (Q_U1E ^ 12 * D_neg_w') := by
    have h1 := congrArg (fun u : fracRNPowerSeries C ↦ u.1) (congrArg (cuspLOneKFracHom C z.rep) hLOneK_eq)
    rw [map_mul, map_mul, Subfield.coe_mul, Subfield.coe_mul] at h1
    exact ((congrArg (L_y * ·) hLA).symm.trans (h1.trans (congrArg (L_x * ·) hLB)))
  have hLy_0 : L_y.coeff 0 = C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W' U₂ y)) := by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W' U₂ y
    change laurentSeriesOfRN C ((cuspRatioPowerSeries C hcop_pe z.rep z.hrep W' U₂ y).map C.rLocToRN) = L_y at hps
    rw [← hps]
    exact (hcz (cuspRatioPowerSeries C hcop_pe z.rep z.hrep W' U₂ y)).symm
  have hLx_0 : L_x.coeff 0 = C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ x)) := by
    have hps := cuspRatioPowerSeries_spec C hcop_pe z.rep z.hrep W U₁ x
    change laurentSeriesOfRN C ((cuspRatioPowerSeries C hcop_pe z.rep z.hrep W U₁ x).map C.rLocToRN) = L_x at hps
    rw [← hps]
    exact (hcz (cuspRatioPowerSeries C hcop_pe z.rep z.hrep W U₁ x)).symm
  have hQU_0 : Q_U1E.coeff 0 = (U₁.z0 : ℂ) :=
    (congrArg (fun L : LaurentSeries ℂ ↦ L.coeff 0) hQ_U1E_eq).trans hQ1En_0
  have hc_eq := laurent_constTerm_cancel hLy_neg hLx_neg
    (fun j hj ↦ coeff_ofPowerSeries_of_lt _ hj) (fun j hj ↦ coeff_ofPowerSeries_of_lt _ hj)
    hLy_0 hLx_0 hQ2_0 hQU_0 hQU1E_ne0 hD_ne0 hmul_L
  have h1 : cyclotomicFieldToComplex m (B.toCyclotomicField (cuspConstTermHom C hcop_pe hpe hw'_odd hw'13 W' z y)) =
      (U₂.z0 : ℂ) * C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W' U₂ y)) := by
    rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField, ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
    change C.rNToComplex (C.rLocToRN ((U₂.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W' U₂ y)) = _
    rw [map_mul, map_mul, map_intCast, map_intCast]
  have h2 : cyclotomicFieldToComplex m (B.toCyclotomicField (cuspConstTermHom C hcop_pe hpe hw_odd hw13 W z x)) =
      (U₁.z0 : ℂ) * C.rNToComplex (C.rLocToRN (cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ x)) := by
    rw [← RingHom.comp_apply (cyclotomicFieldToComplex m) B.toCyclotomicField, ← C.rNToComplex_comp_rLocToRN, RingHom.comp_apply]
    change C.rNToComplex (C.rLocToRN ((U₁.z0 : B.RLoc) * cuspRatioEvalHom C hcop_pe z.rep z.hrep W U₁ x)) = _
    rw [map_mul, map_mul, map_intCast, map_intCast]
  exact h1.trans (hc_eq.trans h2.symm)

end ConstTermShift

end Lib.HilbertModularForms.Silliman.DegreeOne
