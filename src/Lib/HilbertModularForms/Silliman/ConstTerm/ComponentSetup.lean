module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.GlobalCyclotomicSetup
public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.Integrality
public import Lib.HilbertModularForms.Geometry.Engine.RMCutOutComplex
public import Lib.HilbertModularForms.Geometry.Engine.RMPadding
public import Lib.HilbertModularForms.Geometry.RMModuli.OddPolarization
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum

/-!
# Unconditional Global-to-Local Component Setup

Unconditionally constructs `S7ComponentGlobalLocal P p m hpm` (choosing odd polarization `e`,
coprime odd `r ≥ 3` with `RMHasPadding`, cut degree `i`, `M := |RMLevelIndex P e (r^i * (r*r*1))|`,
`GlobalAugmentedSetup`, and `LocalCompletionSetup`) for every prime `p` (including `p = 2` and
`p ∣ discr F`), totally real `F`, polarization ideal `P`, and coprime auxiliary modulus `m`.
-/

@[expose] public section

noncomputable section

open NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.RMModuli New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-- Unconditional global-to-local theta-level augmented setup for a single polarization ideal `P`,
prime `p` (including `p = 2` and `p ∣ discr F`), and coprime auxiliary modulus `m`. -/
structure S7ComponentGlobalLocal {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (p m : ℕ) [Fact p.Prime] [NeZero m] (hpm : ¬ p ∣ m) : Type 2 where
  e : F
  he : IsOddPolChoice P p e
  r : ℕ
  hr : Odd r
  hr3 : 3 ≤ r
  hrcop : Nat.Coprime r (2 * p)
  hpad : RMHasPadding F r 1
  i : ℕ
  h_deg : IsCutDegree (RMLevelIndex P e (r * r * 1)) i r (rmThetaRank P e 1 r)
  [instFin1 : Fintype (RMLevelIndex P e (r * r * 1))]
  [instFin2 : Fintype (RMLevelIndex P e (r ^ i * (r * r * 1)))]
  M : ℕ
  [instNeZeroM : NeZero M]
  hM_dvd_lev : Nat.card (RMLevelIndex P e (r ^ i * (r * r * 1))) ∣ M
  hM_dvd_base : Nat.card (RMLevelIndex P e (r * r * 1)) ∣ M
  hpD : ¬ p ∣ (Nat.card (RMLevelIndex P e (r * r * 1)) * M * m)
  [instNeZeroD : NeZero (Nat.card (RMLevelIndex P e (r * r * 1)) * M * m)]
  hcopMm : Nat.Coprime (M * m) p
  G : GlobalAugmentedSetup P he odd_one hr hr3 hpad i h_deg M m
  S : LocalCompletionSetup (M * m) (Nat.card (RMLevelIndex P e (r * r * 1)) * M * m) p hpD

attribute [instance] S7ComponentGlobalLocal.instFin1 S7ComponentGlobalLocal.instFin2
  S7ComponentGlobalLocal.instNeZeroM S7ComponentGlobalLocal.instNeZeroD

/-- Unconditional constructor for `S7ComponentGlobalLocal P p m hpm`. -/
def mkS7ComponentGlobalLocal {F : Type} [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (p m : ℕ) [Fact p.Prime] [NeZero m] (hpm : ¬ p ∣ m) :
    S7ComponentGlobalLocal P p m hpm := by
  classical
  have hp : p.Prime := Fact.out
  let ex_e := exists_oddPolChoice P p hp
  let e := ex_e.choose
  have he : IsOddPolChoice P p e := ex_e.choose_spec
  let ex_r := exists_rmHasPadding_coprime (F := F) hp.ne_zero (1 : 𝓞 F)
  let r := ex_r.choose
  have hr3 : 3 ≤ r := ex_r.choose_spec.1
  have hrcop : Nat.Coprime r (2 * p) := ex_r.choose_spec.2.1
  have hpad : RMHasPadding F r 1 := ex_r.choose_spec.2.2
  have hr : Odd r := Nat.odd_iff.mpr <| by
    have h2 : Nat.Coprime r 2 := hrcop.coprime_dvd_right (dvd_mul_right 2 p)
    have hnd : ¬ 2 ∣ r := by
      intro h; exact absurd (Nat.dvd_gcd h dvd_rfl) (by rw [h2.gcd_eq_one]; norm_num)
    omega
  let τ_std : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let ex_i := exists_isCutDegree_rmThetaRank P he odd_one hr τ_std
  let i := ex_i.choose
  have h_deg : IsCutDegree (RMLevelIndex P e (r * r * 1)) i r (rmThetaRank P e 1 r) :=
    ex_i.choose_spec
  have hN0 : r * r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) one_ne_zero
  have hN20 : r ^ i * (r * r * 1) ≠ 0 := mul_ne_zero (pow_ne_zero i (by omega)) hN0
  letI : Finite (RMLevelIndex P e (r * r * 1)) := finite_rmLevelIndex P he hN0
  letI : Finite (RMLevelIndex P e (r ^ i * (r * r * 1))) := finite_rmLevelIndex P he hN20
  letI : Fintype (RMLevelIndex P e (r * r * 1)) := Fintype.ofFinite _
  letI : Fintype (RMLevelIndex P e (r ^ i * (r * r * 1))) := Fintype.ofFinite _
  let M_T := Nat.card (RMLevelIndex P e (r * r * 1))
  let M := Nat.card (RMLevelIndex P e (r ^ i * (r * r * 1)))
  have hMT_card : M_T = ((r * r * 1) ^ Module.finrank ℚ F * polDegree P e) ^ 2 :=
    card_rmLevelIndex P he hN0
  have hM_card : M = ((r ^ i * (r * r * 1)) ^ Module.finrank ℚ F * polDegree P e) ^ 2 :=
    card_rmLevelIndex P he hN20
  have hM_dvd_base : M_T ∣ M := by
    rw [hMT_card, hM_card]
    exact pow_dvd_pow_of_dvd (mul_dvd_mul (pow_dvd_pow_of_dvd (dvd_mul_left _ _) _) dvd_rfl) 2
  have hM_pos : 0 < M := Nat.card_pos
  letI : NeZero M := ⟨hM_pos.ne'⟩
  have hpr : ¬ p ∣ r := by
    intro h
    have hcp : Nat.Coprime r p := hrcop.coprime_dvd_right (dvd_mul_left p 2)
    exact hp.not_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
  have hppol : ¬ p ∣ polDegree P e := by
    intro h
    have hcp : Nat.Coprime (polDegree P e) p := he.2.2.coprime_dvd_right (dvd_mul_left p 2)
    exact hp.not_dvd_one (hcp.gcd_eq_one ▸ Nat.dvd_gcd h dvd_rfl)
  have hpM_T : ¬ p ∣ M_T := by
    rw [hMT_card]
    intro h
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h1 | h2
    · have h1' : p ∣ r * r * 1 := hp.dvd_of_dvd_pow h1
      rcases hp.dvd_mul.mp h1' with hrr | h1''
      · rcases hp.dvd_mul.mp hrr with hr1 | hr2 <;> exact hpr ‹_›
      · exact hp.not_dvd_one h1''
    · exact hppol h2
  have hpM : ¬ p ∣ M := by
    rw [hM_card]
    intro h
    rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h) with h1 | h2
    · rcases hp.dvd_mul.mp (hp.dvd_of_dvd_pow h1) with ha | hb
      · exact hpr (hp.dvd_of_dvd_pow ha)
      · rcases hp.dvd_mul.mp hb with hrr | h1''
        · rcases hp.dvd_mul.mp hrr with hr1 | hr2 <;> exact hpr ‹_›
        · exact hp.not_dvd_one h1''
    · exact hppol h2
  have hpD : ¬ p ∣ (M_T * M * m) := fun h ↦ by
    rcases hp.dvd_mul.mp h with h1 | h2
    · rcases hp.dvd_mul.mp h1 with ha | hb
      · exact hpM_T ha
      · exact hpM hb
    · exact hpm h2
  letI : NeZero (M_T * M * m) :=
    ⟨mul_ne_zero (mul_ne_zero Nat.card_pos.ne' hM_pos.ne') (NeZero.ne m)⟩
  have hcopMm : Nat.Coprime (M * m) p :=
    (hp.coprime_iff_not_dvd.mpr fun h ↦
      (hp.dvd_mul.mp h).elim hpM hpm).symm
  let G := mkGlobalAugmentedSetup P he odd_one hr hr3 hpad i h_deg M m
  let S := mkLocalCompletionSetup (M * m) (M_T * M * m) p hpD
  exact ⟨e, he, r, hr, hr3, hrcop, hpad, i, h_deg, M, dvd_rfl, hM_dvd_base, hpD, hcopMm, G, S⟩

end Lib.HilbertModularForms.Silliman.ConstTerm
