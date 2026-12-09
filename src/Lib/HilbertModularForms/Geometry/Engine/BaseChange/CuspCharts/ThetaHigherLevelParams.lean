module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDivisionCover
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.NormDomination
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullPowExpand
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.ThetaNullRatioMinNorm
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.Algebra.Order.Star.Int

/-!
# Higher-Level Odd Prime-to-`p` Parameters for the Theta-Null Norm-Division System (`M2b`)

Given `(P, he, hn, hr, hr3, i)` and a prime `p ∤ |RMLevelIndex P e (r² n)|`, constructs
`ThetaHigherLevelParams` with a SINGLE odd prime-to-`p` level `r_big` satisfying:
- `r ∣ r_big`, `3 ≤ r_big`, `Odd r_big`, `¬ p ∣ r_big`,
- `RMHasPadding F r_big 1` (via `eventually_rmHasPadding`),
- coprime totally-positive torus `ε`-net `{a_1, ..., a_K} ⊂ 𝓞_F⁺` with `M₁ · N(a_j) ∣ r_big`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section HigherLevelParams

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Bundled parameters for the higher-level odd prime-to-`p` theta-null `NormDivisionSystem`. -/
structure ThetaHigherLevelParams
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r) (i p : ℕ) [Fact p.Prime] where
  C_odd : ℕ
  hC_eq : C_odd = r * r ^ i * Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  hC_odd : Odd C_odd
  hC3 : 3 ≤ C_odd
  hp_C : ¬ p ∣ C_odd
  M₁ : ℕ
  hM₁_odd : Odd M₁
  hCM : C_odd ∣ M₁
  hM₁_big : 4 * 2 ^ Module.finrank ℚ F ≤ M₁
  hp_M₁ : ¬ p ∣ M₁
  c_U : ℝ
  hcU_pos : 0 < c_U
  hcU : ∀ v ∈ sqCongUnitSubgroup (F := F) C_odd, v ≠ 1 →
    (Fintype.card (InfinitePlace F) : ℝ) + c_U ≤
      ∑ w : InfinitePlace F, realEmb w ((v : 𝓞 F) : F)
  ε : ℝ
  t₀ : ℝ
  hε_pos : 0 < ε
  hε_lt : ε < 1 / 2
  ht₀_pos : 0 < t₀
  ht₀_half : (1 + ε) * t₀ ≤ 1 / 2
  hdom : ∀ (M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (μ : PosSupport M_hi), μ ≠ PosSupport.zero M_hi →
    ∀ (ν : PosSupport M_hi), ν ≠ PosSupport.zero M_hi →
      let t := (posNormReal μ / posNormReal ν) ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
      t ≤ t₀ →
      (∀ w : InfinitePlace F, (1 - ε) * t ≤ realEmb w μ.1 / realEmb w ν.1 ∧
        realEmb w μ.1 / realEmb w ν.1 ≤ (1 + ε) * t) →
      ∃ ν' : PosSupport M_hi, ν'.1 = ν.1 - μ.1 ∧ ν' ≠ PosSupport.zero M_hi ∧
        (1 / 2 : ℝ) ^ Fintype.card (InfinitePlace F) * posNormReal ν ≤ posNormReal ν' ∧
        posNormInt M_hi ν' < posNormInt M_hi ν ∧
        ∀ (ν_y : PosSupport M_hi), ν_y ≠ PosSupport.zero M_hi →
          ((∃ u : sqCongUnitSubgroup (F := F) C_odd,
              PosSupport.smulUnit u.1 (sqCongUnitSubgroup_le_totPos C_odd u.2) μ = ν_y ∧ ν_y ≠ μ) ∨
            thetaPowerGap (F := F) c_U * posNormReal μ ≤ posNormReal ν_y) →
          posNormInt M_hi ν < posNormInt M_hi (PosSupport.add ν' ν_y)
  K : ℕ
  a : Fin K → 𝓞 F
  ha_tot : ∀ j, NumberField.IsTotallyPositive ((a j : 𝓞 F) : F)
  ha_cop : ∀ j, Nat.Coprime (Algebra.norm ℤ (a j)).natAbs (2 * p * M₁)
  ha_cov : ∀ ν : F, NumberField.IsTotallyPositive ν →
    ∃ (j : Fin K) (u : sqCongUnitSubgroup (F := F) C_odd),
      RayApprox ε (e * ((a j : 𝓞 F) : F) ^ 2) ((((u.1 : 𝓞 F) : F)) * ν)
  r_big : ℕ
  hr_big_odd : Odd r_big
  hr_big3 : 3 ≤ r_big
  hpad_big : RMHasPadding F r_big 1
  hr_dvd : r ∣ r_big
  hp_rbig : ¬ p ∣ r_big
  hdiv : ∀ j : Fin K, M₁ * (Algebra.norm ℤ (a j)).natAbs ∣ r_big

/-- Constructs `ThetaHigherLevelParams` unconditionally whenever `p ∤ |RMLevelIndex P e (r² n)|`. -/
def mkThetaHigherLevelParams
    (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) (hr3 : 3 ≤ r) (i p : ℕ) [Fact p.Prime]
    (hp_MT : ¬ p ∣ Nat.card (RMLevelIndex P e (r * r * n))) :
    ThetaHigherLevelParams P he hn hr hr3 i p := by
  have hp_prime : p.Prime := Fact.out
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN1 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have hMT_card : Nat.card (RMLevelIndex P e (r * r * n)) =
      ((r * r * n) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN0
  have hM1_card : Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) =
      ((r ^ i * (r * r * n)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 := card_rmLevelIndex P he hN1
  have hp_r : ¬ p ∣ r := fun hpr ↦ hp_MT (by
    rw [hMT_card]
    exact dvd_trans (dvd_trans (dvd_trans hpr ⟨r * n, by ring⟩)
      (dvd_pow_self _ Module.finrank_pos.ne')) (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero)))
  have hp_n : ¬ p ∣ n := fun hpn ↦ hp_MT (by
    rw [hMT_card]
    exact dvd_trans (dvd_trans (dvd_trans hpn ⟨r * r, by ring⟩)
      (dvd_pow_self _ Module.finrank_pos.ne')) (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero)))
  have hp_pol : ¬ p ∣ polDegree P e := fun hpd ↦ hp_MT (by
    rw [hMT_card]
    exact dvd_trans (dvd_trans hpd (dvd_mul_left _ _)) (dvd_pow_self _ two_ne_zero))
  let C_odd : ℕ := r * r ^ i * Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))
  have hM1_odd : Odd (Nat.card (RMLevelIndex P e (r ^ i * (r * r * n)))) := by
    rw [hM1_card]
    exact ((((hr.pow).mul ((hr.mul hr).mul hn)).pow).mul (odd_polDegree_of_isOddPolChoice he)).pow
  have hC_odd : Odd C_odd := (hr.mul hr.pow).mul hM1_odd
  have hC3 : 3 ≤ C_odd := by
    have h1 : 1 ≤ r ^ i * Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) :=
      Nat.mul_pos (pow_pos hr.pos i) hM1_odd.pos
    dsimp [C_odd]; nlinarith
  have hp_M1 : ¬ p ∣ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) := by
    rw [hM1_card]; intro h
    rcases hp_prime.dvd_mul.mp (hp_prime.dvd_of_dvd_pow h) with h1 | h2
    · rcases hp_prime.dvd_mul.mp (hp_prime.dvd_of_dvd_pow h1) with hri | hrrn
      · exact hp_r (hp_prime.dvd_of_dvd_pow hri)
      · rcases hp_prime.dvd_mul.mp hrrn with hrr | hpn
        · rcases hp_prime.dvd_mul.mp hrr with hpr | hpr <;> exact hp_r hpr
        · exact hp_n hpn
    · exact hp_pol h2
  have hp_C : ¬ p ∣ C_odd := fun h ↦ by
    rcases hp_prime.dvd_mul.mp h with h1 | h2
    · rcases hp_prime.dvd_mul.mp h1 with hpr | hpri
      · exact hp_r hpr
      · exact hp_r (hp_prime.dvd_of_dvd_pow hpri)
    · exact hp_M1 h2
  let M₁ : ℕ := C_odd * r ^ (4 * 2 ^ Module.finrank ℚ F)
  have hM₁_odd : Odd M₁ := hC_odd.mul hr.pow
  have hM₁_big : 4 * 2 ^ Module.finrank ℚ F ≤ M₁ := by
    have h1 : 4 * 2 ^ Module.finrank ℚ F ≤ 2 ^ (4 * 2 ^ Module.finrank ℚ F) := Nat.lt_two_pow_self.le
    have h2 : 2 ^ (4 * 2 ^ Module.finrank ℚ F) ≤ r ^ (4 * 2 ^ Module.finrank ℚ F) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : 1 ≤ C_odd := hC_odd.pos
    dsimp [M₁]; exact (h1.trans h2).trans (Nat.le_mul_of_pos_left _ h3)
  have hp_M₁ : ¬ p ∣ M₁ := fun h ↦ by
    rcases hp_prime.dvd_mul.mp h with h1 | h2
    · exact hp_C h1
    · exact hp_r (hp_prime.dvd_of_dvd_pow h2)
  have hgap_ex := unitTraceGap (sqCongUnitSubgroup (F := F) C_odd) (sqCongUnitSubgroup_le_totPos C_odd)
  let c_U := hgap_ex.choose
  have hcU_pos : 0 < c_U := hgap_ex.choose_spec.1
  have hcU := hgap_ex.choose_spec.2
  have hdom_ex := exists_norm_domination_params (sqCongUnitSubgroup (F := F) C_odd)
    (sqCongUnitSubgroup_le_totPos C_odd) (thetaPowerGap (F := F) c_U) (one_lt_thetaPowerGap hcU_pos)
  let ε := hdom_ex.choose
  let t₀ := hdom_ex.choose_spec.choose
  have hdom_sp := hdom_ex.choose_spec.choose_spec
  have _ : (sqCongUnitSubgroup (F := F) C_odd).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex hC_odd.pos.ne'
  have hD0 : 2 * p * M₁ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hp_prime.ne_zero) hM₁_odd.pos.ne'
  have hnet_ex := exists_torus_eps_net_coprime (sqCongUnitSubgroup (F := F) C_odd)
    (sqCongUnitSubgroup_le_totPos C_odd) e he.2.1 (2 * p * M₁) hD0 ε hdom_sp.1
  let K := hnet_ex.choose
  let a := hnet_ex.choose_spec.choose
  have hnet_sp := hnet_ex.choose_spec.choose_spec
  have hpad_ev := Filter.eventually_atTop.mp (eventually_rmHasPadding (F := F) 1)
  let N_pad : ℕ := hpad_ev.choose
  have hN_pad : ∀ m, N_pad ≤ m → RMHasPadding F m 1 := hpad_ev.choose_spec
  let r_big : ℕ := r ^ N_pad * (r * M₁ * ∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs)
  have ha_odd (j : Fin K) : Odd (Algebra.norm ℤ (a j)).natAbs :=
    Nat.coprime_two_right.mp ((hnet_sp.2.1 j).coprime_dvd_right ⟨p * M₁, by ring⟩)
  have ha_not_p (j : Fin K) : ¬ p ∣ (Algebra.norm ℤ (a j)).natAbs := fun hdiv ↦ by
    have hcop : Nat.Coprime (Algebra.norm ℤ (a j)).natAbs p :=
      (hnet_sp.2.1 j).coprime_dvd_right ⟨2 * M₁, by ring⟩
    exact hp_prime.not_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdiv))
  have hprod_odd : Odd (∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs) := by
    induction (Finset.univ : Finset (Fin K)) using Finset.induction_on with
    | empty => simp [odd_one]
    | insert j s hj ih => rw [Finset.prod_insert hj]; exact (ha_odd j).mul ih
  have hr_big_odd : Odd r_big := hr.pow.mul ((hr.mul hM₁_odd).mul hprod_odd)
  have hr_big_ge_pad : N_pad ≤ r_big := by
    have h1 : N_pad ≤ 2 ^ N_pad := Nat.lt_two_pow_self.le
    have h2 : 2 ^ N_pad ≤ r ^ N_pad := Nat.pow_le_pow_left (by omega) _
    have h3 : 1 ≤ r * M₁ * ∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs :=
      Nat.mul_pos (Nat.mul_pos hr.pos hM₁_odd.pos) hprod_odd.pos
    dsimp [r_big]; nlinarith
  have hr_big3 : 3 ≤ r_big := by
    have h1 : 1 ≤ r ^ N_pad * (M₁ * ∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs) :=
      Nat.mul_pos (pow_pos hr.pos _) (Nat.mul_pos hM₁_odd.pos hprod_odd.pos)
    have h2 : r_big = r * (r ^ N_pad * (M₁ * ∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs)) := by
      dsimp [r_big]; ring
    nlinarith
  have hp_rbig : ¬ p ∣ r_big := fun h ↦ by
    rcases hp_prime.dvd_mul.mp h with hpad_p | hrest
    · exact hp_r (hp_prime.dvd_of_dvd_pow hpad_p)
    · rcases hp_prime.dvd_mul.mp hrest with h1 | h2
      · rcases hp_prime.dvd_mul.mp h1 with hpr | hpM1
        · exact hp_r hpr
        · exact hp_M₁ hpM1
      · obtain ⟨j, -, hpj⟩ := Prime.exists_mem_finset_dvd hp_prime.prime h2
        exact ha_not_p j hpj
  exact
    { C_odd := C_odd, hC_eq := rfl, hC_odd := hC_odd, hC3 := hC3, hp_C := hp_C
      M₁ := M₁, hM₁_odd := hM₁_odd, hCM := dvd_mul_right C_odd _, hM₁_big := hM₁_big, hp_M₁ := hp_M₁
      c_U := c_U, hcU_pos := hcU_pos, hcU := hcU
      ε := ε, t₀ := t₀, hε_pos := hdom_sp.1, hε_lt := hdom_sp.2.1, ht₀_pos := hdom_sp.2.2.1
      ht₀_half := hdom_sp.2.2.2.1, hdom := hdom_sp.2.2.2.2
      K := K, a := a, ha_tot := hnet_sp.1, ha_cop := hnet_sp.2.1, ha_cov := hnet_sp.2.2
      r_big := r_big, hr_big_odd := hr_big_odd, hr_big3 := hr_big3
      hpad_big := hN_pad r_big hr_big_ge_pad
      hr_dvd := ⟨r ^ N_pad * M₁ * ∏ j : Fin K, (Algebra.norm ℤ (a j)).natAbs, by dsimp [r_big]; ring⟩
      hp_rbig := hp_rbig
      hdiv := fun j ↦ by
        obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun k : Fin K ↦ (Algebra.norm ℤ (a k)).natAbs)
          (Finset.mem_univ j)
        exact ⟨r ^ N_pad * r * q, by dsimp [r_big]; rw [hq]; ring⟩ }

/-- Combined ambient fractional ideal `M_hi_big = rmAugQLattice r_big ⊔ rmLevelTorsionQLattice r i`. -/
def ThetaHigherLevelParams.M_hi_big
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0
    ((rmAugQLattice P he hn par.hr_big_odd : FractionalIdeal (𝓞 F)⁰ F) ⊔
      (rmLevelTorsionQLattice P he hn hr i : FractionalIdeal (𝓞 F)⁰ F))
    (fun h ↦ (rmAugQLattice P he hn par.hr_big_odd).ne_zero (le_bot_iff.mp (le_sup_left.trans h.le)))

/-- Ambient `ℤ`-submodule `L_big := (M_hi_big : Submodule (𝓞 F) F).restrictScalars ℤ`. -/
def ThetaHigherLevelParams.L_big
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p) : Submodule ℤ F :=
  ((par.M_hi_big : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ

theorem ThetaHigherLevelParams.stab_L_big
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr3 : 3 ≤ r} {i p : ℕ} [Fact p.Prime]
    (par : ThetaHigherLevelParams P he hn hr hr3 i p)
    (u : (𝓞 F)ˣ) (_ : u ∈ sqCongUnitSubgroup (F := F) par.C_odd) (ν : F) (hν : ν ∈ par.L_big) :
    ((u : 𝓞 F) : F) * ν ∈ par.L_big := by
  exact Submodule.smul_mem ((par.M_hi_big : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)
    (u : 𝓞 F) hν

end HigherLevelParams

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
