module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BigCycTower
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspGalCong
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGalShift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGeneral
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cyclotomic Integral-Coefficient Lifts and Fiber Invariance (`OrbitK1QExpLift`)

1. `exists_pos_nat_mem_fracIdeal`, `exists_pos_nat_mul_mem`, `exists_pos_nat_mul_le`:
   positive-integer denominator clearing for nonzero fractional ideals.
2. `exists_lift_bruhatLevelThetaQSeries_int`: lifts `M_W^g * bruhatLevelThetaQSeries ...` to a
   `FormalQSeries F M' (CyclotomicField D ℚ)` whose coefficients are ALL `IsIntegral ℤ`!
3. `e12Shift_fiber_invariance` & `unitSq_fiber_invariance`: exact fiber invariance of `(M.X c).ηU`
   and `rmTorsionComplexPt` under `E12 m` and `γ * diagGLF (u^2) 1` (`u ≡ 1 mod C_unit`).
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section ClearingHelpers

variable {F : Type} [Field F] [NumberField F]

/-- Every nonzero fractional ideal contains a positive natural number. -/
lemma exists_pos_nat_mem_fracIdeal (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ N : ℕ, 0 < N ∧ (N : F) ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
  have hne : (L : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := L.ne_zero
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ (L : FractionalIdeal (𝓞 F)⁰ F), y ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (FractionalIdeal.coeToSubmodule_injective <| Submodule.ext fun x ↦
      ⟨fun hx ↦ by dsimp only; rw [FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot]; exact hall x hx,
       fun hx ↦ by dsimp only at hx; rw [FractionalIdeal.coeToSubmodule_zero, Submodule.mem_bot] at hx; rw [hx]; exact (L : FractionalIdeal (𝓞 F)⁰ F).zero_mem⟩)
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 F)⁰ y
  have ha0 : a ≠ 0 := fun h0 ↦ hy0 <| by
    rw [h0, map_zero] at hab
    exact (mul_eq_zero.mp hab).resolve_right (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2)
  have ha_mem : algebraMap (𝓞 F) F a ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← hab, mul_comm]; exact Submodule.smul_mem _ (b : 𝓞 F) hy
  let I : Ideal (𝓞 F) := Ideal.span {a}
  have hI0 : I ≠ ⊥ := by
    intro hbot; apply ha0
    exact Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span (Set.mem_singleton a))
  refine ⟨Ideal.absNorm I, Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hI0), ?_⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem I)
  have hcast : ((Ideal.absNorm I : ℕ) : F) = algebraMap (𝓞 F) F r * algebraMap (𝓞 F) F a := by
    rw [← map_mul, mul_comm, ← hr, map_natCast]
  rw [hcast]; exact Submodule.smul_mem _ r ha_mem

/-- For any nonzero fractional ideal `L` and `x : F`, there exists `0 < N` with `N * x ∈ L`. -/
lemma exists_pos_nat_mul_mem (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (x : F) :
    ∃ N : ℕ, 0 < N ∧ (N : F) * x ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (𝓞 F)⁰ x
  have hb0 : (b : 𝓞 F) ≠ 0 := nonZeroDivisors.ne_zero b.2
  let Ib : Ideal (𝓞 F) := Ideal.span {(b : 𝓞 F)}
  have hIb0 : Ib ≠ ⊥ := fun hbot ↦ hb0 (Ideal.mem_bot.mp (hbot ▸ Ideal.subset_span rfl))
  let N₁ := Ideal.absNorm Ib
  have hN₁_pos : 0 < N₁ := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hIb0)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem Ib)
  have hx1 : (N₁ : F) * x ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨r * a, ?_⟩
    have h1 : (N₁ : F) = algebraMap (𝓞 F) F (b : 𝓞 F) * algebraMap (𝓞 F) F r := by
      rw [← map_mul, ← hr, map_natCast]
    rw [h1, mul_comm (algebraMap (𝓞 F) F (b : 𝓞 F)), mul_assoc, mul_comm (algebraMap (𝓞 F) F (b : 𝓞 F)),
      hab, ← map_mul]
  obtain ⟨N₂, hN₂_pos, hN₂⟩ := exists_pos_nat_mem_fracIdeal L
  refine ⟨N₂ * N₁, Nat.mul_pos hN₂_pos hN₁_pos, ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  simpa only [mul_one] using FractionalIdeal.mul_mem_mul hN₂ hx1

/-- For any nonzero fractional ideals `I, J`, there exists `0 < N` with `N • I ≤ J`. -/
lemma exists_pos_nat_mul_le (I J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ (I : FractionalIdeal (𝓞 F)⁰ F),
      (N : F) * x ∈ (J : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨N, hN, hmem⟩ := exists_pos_nat_mem_fracIdeal (J * I⁻¹)
  refine ⟨N, hN, fun x hx ↦ ?_⟩
  have hm := FractionalIdeal.mul_mem_mul hmem hx
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ I.ne_zero, mul_one] at hm
  exact hm

end ClearingHelpers

section IntegralCycLift

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Every `exp(2πi Tr(x))` with `D * x ∈ dual(1)` lifts to an `IsIntegral ℤ` element of
`CyclotomicField D ℚ` under `bigCycToComplex`. -/
lemma exists_algLift_exp_two_pi_I (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) {x : F}
    (hx : (D : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ u : CyclotomicField D ℚ, IsIntegral ℤ u ∧
      bigCycToComplex M 𝔫 D hdiv u =
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  have htr : (k : ℚ) = (D : ℚ) * Algebra.trace ℚ F x := by
    have h1 : (k : ℚ) = Algebra.trace ℚ F ((D : F) * x) := by simpa [Algebra.traceForm_apply] using hk
    rwa [show (D : F) * x = (D : ℚ) • x by rw [Rat.smul_def]; simp, map_smul, smul_eq_mul] at h1
  let ζ : (CyclotomicField D ℚ)ˣ := bigCycZeta M 𝔫 D hdiv
  let u : CyclotomicField D ℚ := ((ζ ^ k : (CyclotomicField D ℚ)ˣ) : CyclotomicField D ℚ)
  have huD : u ^ D = 1 := by
    change ((ζ ^ k : (CyclotomicField D ℚ)ˣ) : CyclotomicField D ℚ) ^ D = 1
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul, mul_comm k (D : ℤ), zpow_mul,
      zpow_natCast, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      (isPrimitiveRoot_bigCycZeta M 𝔫 D hdiv).pow_eq_one, one_zpow]
  have hint : IsIntegral ℤ u :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C 1 (NeZero.ne D), by simp [huD]⟩
  refine ⟨u, hint, ?_⟩
  have hDC : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne D)
  have hsum_eq : 2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I / (D : ℂ)) := by
    have htr_R : ((k : ℤ) : ℝ) = (D : ℝ) * Algebra.trace ℚ F x := by exact_mod_cast htr
    rw [← sum_realEmb_eq_trace] at htr_R
    have hkC := congrArg Complex.ofReal htr_R
    simp only [Complex.ofReal_intCast, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum] at hkC
    rw [hkC]; field_simp [hDC]
  rw [hsum_eq, Complex.exp_intCast_mul, ← bigCycToComplex_bigCycZeta M 𝔫 D hdiv]
  change (bigCycToComplex M 𝔫 D hdiv).toMonoidHom ((ζ ^ k : (CyclotomicField D ℚ)ˣ) : CyclotomicField D ℚ) = _
  rw [← Units.coe_map, map_zpow, Units.val_zpow_eq_zpow_val]; rfl

/-- Lifts `M_W^g * bruhatLevelThetaQSeries` to `FormalQSeries F M' (CyclotomicField D ℚ)` with
ALL coefficients `IsIntegral ℤ`. -/
theorem exists_lift_bruhatLevelThetaQSeries_int
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (D : ℕ) [NeZero D] (hdiv : orbitMBig M 𝔫 ∣ D) (hEven : Even D)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    (P_id : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he : NumberField.IsTotallyPositive e)
    {n r M₀ M_W : ℕ} (hn : n ≠ 0) (hMW : 0 < M_W) (hMW_D : M_W ∣ D) (hM0W_D : M₀ * M_W ∣ D)
    (u₀ u₁ : F) (s : RMLevelIndex P_id e (r * r * n))
    {M_L M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 / (γ.det : F)) * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M_L : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 / (γ.det : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hb_M0 : (M₀ : F) * ((n : F) * e * ((r : F) * (u₁ + rmLevelU1 P_id e (r * r * n) s))) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * ((r : F) * (u₀ + rmLevelU0 P_id e (r * r * n) s)) ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - (n : F) * e * ((r : F) * (u₁ + rmLevelU1 P_id e (r * r * n) s))) ^ 2 /
        ((n : F) * e) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hD_phase : (D : F) * (-((((Nat.card (RMLevelIndex P_id e (r * r * n)) + 1) / 2 : ℕ) : F) *
        (((r * r * n : ℕ) : F) * e * rmLevelU0 P_id e (r * r * n) s * rmLevelU1 P_id e (r * r * n) s) +
        ((r * r * n : ℕ) : F) * e * u₀ * rmLevelU1 P_id e (r * r * n) s)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    ∃ f : FormalQSeries F M' (CyclotomicField D ℚ),
      (∀ ν, IsIntegral ℤ (f.coeff ν)) ∧
      TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 D hdiv) f =
        FormalQSeries.constHom ((M_W : ℂ) ^ Fintype.card (InfinitePlace F)) *
          bruhatLevelThetaQSeries hγ hα P_id e he n r M_W hn u₀ u₁ s hMs := by
  let S_int : Subring ℂ :=
    (integralClosure ℤ (CyclotomicField D ℚ)).toSubring.map (bigCycToComplex M 𝔫 D hdiv)
  have hmem_exp {x : F} (hx : (D : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) ∈ S_int := by
    obtain ⟨u, hu, hval⟩ := exists_algLift_exp_two_pi_I M 𝔫 D hdiv hx
    exact ⟨u, hu, hval⟩
  have hphase_mem : rmShiftPhase P_id e n r u₀ s ∈ S_int := hmem_exp hD_phase
  let a := (r : F) * (u₀ + rmLevelU0 P_id e (r * r * n) s)
  let b := (r : F) * (u₁ + rmLevelU1 P_id e (r * r * n) s)
  let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ : Matrix (Fin 2) (Fin 2) F) 0 0
  have hCe21_mem (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) : C_e21 e n M_W a b c x₀ ∈ S_int := by
    dsimp only [C_e21]; refine S_int.sum_mem fun r₀ _ ↦ ?_
    let q0 : F := -((((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) / 2 +
      ((Quotient.out r₀ : dualOneZ F) : F) * a +
      ((Quotient.out r₀ : dualOneZ F) : F) * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))
    have harg : Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w (((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) : ℂ) ^ 2 /
            ((n : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w ((Quotient.out r₀ : dualOneZ F) : F) : ℂ) *
            (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ)) =
        2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w q0 : ℂ) := by
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [q0, map_add, map_neg, map_div₀, map_mul, map_pow, map_natCast, map_ofNat,
        Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      ring
    rw [harg]; refine hmem_exp ?_
    rw [mul_add, mul_add]
    have hD2 : (D : F) = 2 * ((D / 2 : ℕ) : F) := by
      exact_mod_cast (show D = 2 * (D / 2) by obtain ⟨m, hm⟩ := hEven; omega)
    have ht1 : (D : F) * (-((((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 / ((n : F) * e) * c) / 2) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hD2, show 2 * ((D / 2 : ℕ) : F) * (-((((Quotient.out r₀ : dualOneZ F) : F) - (n : F) * e * b) ^ 2 /
          ((n : F) * e) * c) / 2) = -(((D / 2 : ℕ) : F) * ((((Quotient.out r₀ : dualOneZ F) : F) -
          (n : F) * e * b) ^ 2 / ((n : F) * e) * c)) by ring]
      exact Submodule.neg_mem _ (hD_quad (Quotient.out r₀))
    obtain ⟨qW, hqW⟩ := hMW_D
    have hD_W : (D : F) = (qW : F) * (M_W : F) := by exact_mod_cast (by rw [hqW, mul_comm])
    have ht2 : (D : F) * (((Quotient.out r₀ : dualOneZ F) : F) * a) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [hD_W, show (qW : F) * (M_W : F) * (((Quotient.out r₀ : dualOneZ F) : F) * a) =
          (qW : 𝓞 F) • (((Quotient.out r₀ : dualOneZ F) : F) * ((M_W : F) * a)) by
        rw [Algebra.smul_def, map_natCast]; ring]
      have hmul : ((Quotient.out r₀ : dualOneZ F) : F) * ((M_W : F) * a) ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hr0 : ((Quotient.out r₀ : dualOneZ F) : F) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := (Quotient.out r₀).2
        simpa only [mul_one] using FractionalIdeal.mul_mem_mul hr0 ha_MW
      exact Submodule.smul_mem _ (qW : 𝓞 F) hmul
    have ht3 : (D : F) * (((Quotient.out r₀ : dualOneZ F) : F) * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hMW0 : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      rw [hD_W, show (qW : F) * (M_W : F) * (((Quotient.out r₀ : dualOneZ F) : F) *
          (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) =
          ((qW : 𝓞 F) * Quotient.out x₀) • ((Quotient.out r₀ : dualOneZ F) : F) by
        rw [Algebra.smul_def, map_mul, map_natCast]; field_simp [hMW0]]
      exact Submodule.smul_mem _ _ (Quotient.out r₀).2
    exact Submodule.add_mem _ (Submodule.add_mem _ ht1 ht2) ht3
  have hterm_mem (m : 𝓞 F) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)}) :
      coeffE21Term e n M_W a b c m x₀ ∈ S_int := by
    refine S_int.mul_mem (hCe21_mem x₀) (hmem_exp ?_)
    obtain ⟨q0, hq0⟩ := hM0W_D
    have hD_0W : (D : F) = (q0 : F) * (M₀ : F) * (M_W : F) := by
      exact_mod_cast (by rw [hq0]; ring)
    have hMW0 : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
    rw [hD_0W, show (q0 : F) * (M₀ : F) * (M_W : F) * ((n : F) * e * ((m : F) +
        ((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) * (-b)) =
        -((q0 : 𝓞 F) * ((M_W : 𝓞 F) * m + Quotient.out x₀)) • ((M₀ : F) * ((n : F) * e * b)) by
      rw [Algebra.smul_def, map_neg, map_mul, map_add, map_mul, map_natCast, map_natCast]
      field_simp [hMW0]]
    exact Submodule.smul_mem _ _ hb_M0
  let target : FormalQSeries F M' ℂ :=
    FormalQSeries.constHom ((M_W : ℂ) ^ Fintype.card (InfinitePlace F)) *
      bruhatLevelThetaQSeries hγ hα P_id e he n r M_W hn u₀ u₁ s hMs
  have hcoeff_mem (ν' : PosSupport M') : target.coeff ν' ∈ S_int := by
    have hconst_mul (r_c : ℂ) (g_s : FormalQSeries F M' ℂ) :
        (FormalQSeries.constHom r_c * g_s).coeff ν' = r_c * g_s.coeff ν' := by
      change ∑ p ∈ posPairs M' ν', (if p.1 = PosSupport.zero M' then r_c else 0) * g_s.coeff p.2 = _
      rw [Finset.sum_eq_single (PosSupport.zero M', ν') (fun p hp hne ↦ if h0 : p.1 = PosSupport.zero M' then
          absurd (Prod.ext h0 (Subtype.ext (by
            have h := FormalQSeries.mem_posPairs.mp hp
            change p.2.1 = ν'.1; rw [congrArg Subtype.val h0] at h
            change (0 : F) + p.2.1 = ν'.1 at h; rw [zero_add] at h; exact h))) hne
        else by simp [h0]) (fun h ↦ absurd (FormalQSeries.mem_posPairs.mpr (zero_add _)) h)]; simp
    dsimp only [target, bruhatLevelThetaQSeries]
    rw [hconst_mul, hconst_mul, mul_left_comm ((M_W : ℂ) ^ Fintype.card (InfinitePlace F))]
    refine S_int.mul_mem hphase_mem ?_
    dsimp only [bruhatThetaQSeries, borelQSeriesHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    split_ifs with hmem
    · have hMWC : (M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
      dsimp only [e21ThetaQSeries]
      rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMWC, one_pow, one_mul]
      exact S_int.mul_mem (S_int.sum_mem fun x₀ _ ↦ S_int.sum_mem fun m _ ↦ hterm_mem m x₀) (hmem_exp (hDt _ hmem))
    · rw [mul_zero]; exact S_int.zero_mem
  refine ⟨⟨fun ν' ↦ (hcoeff_mem ν').choose⟩, fun ν' ↦ (hcoeff_mem ν').choose_spec.1, ?_⟩
  ext ν'; exact (hcoeff_mem ν').choose_spec.2

end IntegralCycLift

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
