module

public import Lib.HilbertModularForms.Analytic.FourierTorus
public import Lib.HilbertModularForms.Geometry.Engine.FormalRingQ0Lat
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Split-Borel `q`-Series Invariants and `OUnr` Roots of Unity

1. `traceDualSubmodule L N`: `{ν ∈ L | ∀ t ∈ N, Tr_{F/ℚ}(ν * t) ∈ ℤ}` and its `U_grp`-invariance.
2. `borel_stab_ring_iff_supp`: all-`p` (including `p = 2`) invariant-subring characterization for
   split affine-Borel actions on `FormalRingQ0Lat`.
3. `isUnit_sub_one_of_pow_eq_one_of_isUnit_natCast` and `isUnit_sub_one_of_rootOfUnity_of_prime_p`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsLocalRing NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateCuspData
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section TraceDualAndBorel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma sum_realEmb_eq_trace (x : F) :
    (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = ((Algebra.trace ℚ F x : ℚ) : ℂ) :=
  (trace_eq_sum_realEmb x).symm

lemma exp_two_pi_i_sum_realEmb_eq_one_iff (x : F) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) = 1 ↔
      ∃ m : ℤ, Algebra.trace ℚ F x = (m : ℚ) := by
  rw [sum_realEmb_eq_trace, Complex.exp_eq_one_iff]
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    rw [mul_comm (2 * (Real.pi : ℂ) * Complex.I)] at hm
    have hc : ((Algebra.trace ℚ F x : ℚ) : ℂ) = ((m : ℚ) : ℂ) := by
      simpa [Rat.cast_intCast] using mul_right_cancel₀ h2pi hm
    exact ⟨m, by exact_mod_cast hc⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm, Rat.cast_intCast, mul_comm]⟩

/-- Sublattice `{ν ∈ L | ∀ t ∈ N, Tr_{F/ℚ}(ν * t) ∈ ℤ}` cut out by translation invariance under `N`. -/
def traceDualSubmodule (L : Submodule ℤ F) (N : AddSubgroup F) : Submodule ℤ F where
  carrier := {ν | ν ∈ L ∧ ∀ t ∈ N, ∃ m : ℤ, Algebra.trace ℚ F (ν * t) = (m : ℚ)}
  zero_mem' := ⟨L.zero_mem, fun _ _ ↦ ⟨0, by simp⟩⟩
  add_mem' {a b} ha hb := ⟨L.add_mem ha.1 hb.1, fun t ht ↦ by
    obtain ⟨m₁, hm₁⟩ := ha.2 t ht; obtain ⟨m₂, hm₂⟩ := hb.2 t ht
    exact ⟨m₁ + m₂, by rw [add_mul, map_add, hm₁, hm₂, Int.cast_add]⟩⟩
  smul_mem' k {a} ha := ⟨L.smul_mem k ha.1, fun t ht ↦ by
    obtain ⟨m, hm⟩ := ha.2 t ht
    exact ⟨k * m, by
      rw [zsmul_eq_mul, mul_assoc, show (k : F) = algebraMap ℚ F (k : ℚ) by simp,
        ← Algebra.smul_def, map_smul, hm, smul_eq_mul, Int.cast_mul]⟩⟩

omit [NumberField.IsTotallyReal F] in
lemma traceDualSubmodule_le (L : Submodule ℤ F) (N : AddSubgroup F) :
    traceDualSubmodule L N ≤ L := fun _ h ↦ h.1

omit [NumberField.IsTotallyReal F] in
lemma traceDualSubmodule_smul_mem {L : Submodule ℤ F} {N : AddSubgroup F}
    {U_grp : Subgroup (𝓞 F)ˣ}
    (hUL : ∀ u ∈ U_grp, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L)
    (hUN : ∀ u ∈ U_grp, ∀ t ∈ N, ((u : (𝓞 F)ˣ) : F) * t ∈ N)
    {u : (𝓞 F)ˣ} (hu : u ∈ U_grp) {ν : F} (hν : ν ∈ traceDualSubmodule L N) :
    ((u : (𝓞 F)ˣ) : F) * ν ∈ traceDualSubmodule L N := by
  refine ⟨hUL u hu ν hν.1, fun t ht ↦ ?_⟩
  obtain ⟨m, hm⟩ := hν.2 (((u : (𝓞 F)ˣ) : F) * t) (hUN u hu t ht)
  exact ⟨m, by rw [show (((u : (𝓞 F)ˣ) : F) * ν) * t = ν * (((u : (𝓞 F)ˣ) : F) * t) by ring, hm]⟩

omit [NumberField F] [NumberField.IsTotallyReal F] in
lemma unit_mul_mem_fracIdeal (u : (𝓞 F)ˣ) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), ((u : 𝓞 F) : F) * ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F) :=
  fun _ hν ↦ (M : FractionalIdeal (𝓞 F)⁰ F).1.smul_mem (u : 𝓞 F) hν

lemma borelQSeriesHom_unit_coeff {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (t : F)
    (g : FormalQSeries F M ℂ) (ν : PosSupport M) :
    (borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u M) g).coeff ν =
      g.coeff (PosSupport.smulUnit u⁻¹ (inv_mem hu) ν) *
        Complex.exp (2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F,
            (realEmb w ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 * t) : ℂ)) := by
  classical
  have hinv_coe : (((u : 𝓞 F) : F))⁻¹ = (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hm : (((u : 𝓞 F) : F))⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hinv_coe]; exact unit_mul_mem_fracIdeal u⁻¹ M ν.1 ν.2.1
  change (if h : (((u : 𝓞 F) : F))⁻¹ * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then _ else 0) = _
  rw [dite_eq_left hm]
  have hpos_eq : posSupportInv (NumberField.mem_totallyPositiveIntegerUnits.mp hu) ν hm =
      PosSupport.smulUnit u⁻¹ (inv_mem hu) ν :=
    Subtype.ext (by change (((u : 𝓞 F) : F))⁻¹ * ν.1 = _; rw [hinv_coe]; rfl)
  rw [hpos_eq, hinv_coe]

lemma borelQSeriesHom_unit_eq_smulUnit_of_supp
    {L : Submodule ℤ F} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {N : AddSubgroup F}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    {t : F} (ht : t ∈ N) {A : Type} [CommRing A] (φ : A →+* ℂ) (g : FormalQSeries F M A)
    (hsupp : ∀ ν : PosSupport M, ν.1 ∉ traceDualSubmodule L N → g.coeff ν = 0) :
    borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp hu) t
        (unit_mul_mem_fracIdeal u M) (mapFormalQSeries φ g) =
      mapFormalQSeries φ (FormalQSeries.smulUnit u hu g) := by
  ext ν
  rw [borelQSeriesHom_unit_coeff hu t]
  let ν' := PosSupport.smulUnit u⁻¹ (inv_mem hu) ν
  change φ (g.coeff ν') *
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν'.1 * t) : ℂ)) =
    φ (g.coeff ν')
  by_cases hν' : ν'.1 ∈ traceDualSubmodule L N
  · rw [(exp_two_pi_i_sum_realEmb_eq_one_iff (ν'.1 * t)).mpr (hν'.2 t ht), mul_one]
  · rw [hsupp ν' hν', map_zero, zero_mul]

lemma mapFormalQSeries_injective {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {A B : Type*}
    [CommRing A] [CommRing B] {φ : A →+* B} (hφ : Function.Injective φ) :
    Function.Injective (mapFormalQSeries (F := F) (M := M) φ) := fun _ _ h ↦ by
  ext ν; exact hφ (congrFun (congrArg FormalQSeries.coeff h) ν)

/-- Abstract all-`p` split-Borel invariant-subring characterization on `FormalRingQ0Lat`. -/
theorem borel_stab_ring_iff_supp
    {L : Submodule ℤ F} {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U U_grp : Subgroup (𝓞 F)ˣ}
    {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hU_grp : U_grp ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    {N : AddSubgroup F} {A : Type} [CommRing A] (φ : A →+* ℂ) (hφ : Function.Injective φ)
    {S : Type*} (σ : S → (FormalRingQ0Lat L M_hi hL U hU hUL A ≃+*
      FormalRingQ0Lat L M_hi hL U hU hUL A))
    (hact : ∀ s : S, ∃ (u : (𝓞 F)ˣ) (hu : u ∈ U_grp) (t : F), t ∈ N ∧
      ∀ f, mapFormalQSeries φ (σ s f).1.1 =
        borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp (hU_grp hu)) t
          (unit_mul_mem_fracIdeal u M_hi) (mapFormalQSeries φ f.1.1))
    (htrans : ∀ t ∈ N, ∃ s : S, ∀ f, mapFormalQSeries φ (σ s f).1.1 =
      borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp (hU_grp (one_mem U_grp))) t
        (unit_mul_mem_fracIdeal 1 M_hi) (mapFormalQSeries φ f.1.1))
    (hunit : ∀ (u : (𝓞 F)ˣ) (hu : u ∈ U_grp), ∃ (t : F), t ∈ N ∧ ∃ s : S,
      ∀ f, mapFormalQSeries φ (σ s f).1.1 =
        borelQSeriesHom (NumberField.mem_totallyPositiveIntegerUnits.mp (hU_grp hu)) t
          (unit_mul_mem_fracIdeal u M_hi) (mapFormalQSeries φ f.1.1))
    (f : FormalRingQ0Lat L M_hi hL U hU hUL A) :
    (∀ s : S, σ s f = f) ↔
      (∀ u : U_grp, FormalQSeries.smulUnit u.1 (hU_grp u.2) f.1.1 = f.1.1) ∧
      (∀ ν : PosSupport M_hi, ν.1 ∉ traceDualSubmodule L N → f.1.1.coeff ν = 0) := by
  constructor
  · intro hinv
    have hsupp : ∀ ν : PosSupport M_hi, ν.1 ∉ traceDualSubmodule L N → f.1.1.coeff ν = 0 := by
      intro ν hν
      by_cases hνL : ν.1 ∈ L
      · have hex : ∃ t ∈ N, ¬ ∃ m : ℤ, Algebra.trace ℚ F (ν.1 * t) = (m : ℚ) := by
          by_contra h; push Not at h; exact hν ⟨hνL, h⟩
        obtain ⟨t, ht, hnt⟩ := hex
        obtain ⟨s, hs⟩ := htrans t ht
        have heq := congrArg (fun g : FormalQSeries F M_hi ℂ ↦ g.coeff ν) (hs f)
        rw [hinv s, borelQSeriesHom_unit_coeff (hU_grp (one_mem U_grp)) t] at heq
        have hone : PosSupport.smulUnit (1 : (𝓞 F)ˣ)⁻¹ (inv_mem (hU_grp (one_mem U_grp))) ν = ν :=
          Subtype.ext (by simp [PosSupport.smulUnit])
        have hcoe : ((((1 : (𝓞 F)ˣ)⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1 * t = ν.1 * t := by simp
        rw [hone, hcoe] at heq
        set ζ := Complex.exp (2 * Real.pi * Complex.I *
          ∑ w : InfinitePlace F, (realEmb w (ν.1 * t) : ℂ))
        have hζ : ζ ≠ 1 := fun h1 ↦ hnt ((exp_two_pi_i_sum_realEmb_eq_one_iff (ν.1 * t)).mp h1)
        change φ (f.1.1.coeff ν) = φ (f.1.1.coeff ν) * ζ at heq
        have hmul0 : φ (f.1.1.coeff ν) * (ζ - 1) = 0 := by rw [mul_sub, mul_one, ← heq, sub_self]
        exact hφ ((mul_eq_zero.mp hmul0).resolve_right (sub_ne_zero.mpr hζ) |>.trans
          (map_zero φ).symm)
      · exact f.2 ν hνL
    refine ⟨fun u ↦ ?_, hsupp⟩
    obtain ⟨t, ht, s, hs⟩ := hunit u.1 u.2
    apply mapFormalQSeries_injective hφ
    rw [← borelQSeriesHom_unit_eq_smulUnit_of_supp (hU_grp u.2) ht φ f.1.1 hsupp, ← hs f, hinv s]
  · rintro ⟨hu_inv, hsupp⟩ s
    obtain ⟨u, hu, t, ht, hs⟩ := hact s
    apply Subtype.ext; apply Subtype.ext; apply mapFormalQSeries_injective hφ
    rw [hs f, borelQSeriesHom_unit_eq_smulUnit_of_supp (hU_grp hu) ht φ f.1.1 hsupp, hu_inv ⟨u, hu⟩]

end TraceDualAndBorel

section RootsOfUnity

private lemma isUnit_sub_one_of_pow_eq_one_of_isUnit_natCast
    {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    {ζ : Rˣ} {d : ℕ} (hpow : ζ ^ d = 1) (hd_unit : IsUnit (d : R)) (hne : ζ ≠ 1) :
    IsUnit ((ζ : R) - 1) := by
  rw [← IsLocalRing.notMem_maximalIdeal]; intro hmem
  have hp_val : (ζ : R) ^ d = 1 := by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]
  have hgeom : (∑ i ∈ Finset.range d, (ζ : R) ^ i) * ((ζ : R) - 1) = 0 := by
    rw [geom_sum_mul, hp_val, sub_self]
  have hsum0 : ∑ i ∈ Finset.range d, (ζ : R) ^ i = 0 :=
    (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr fun h ↦ hne (Units.ext h))
  let π := Ideal.Quotient.mk (maximalIdeal R)
  have hζ1 : π (ζ : R) = 1 := by
    have h0 : π ((ζ : R) - 1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rwa [map_sub, map_one, sub_eq_zero] at h0
  have hd_zero : π (d : R) = 0 := by
    have hs := congrArg π hsum0; rw [map_sum, map_zero] at hs
    rw [Finset.sum_congr rfl (fun i _ ↦ by rw [map_pow, hζ1, one_pow]),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    rwa [map_natCast]
  exact IsLocalRing.notMem_maximalIdeal.mpr hd_unit (Ideal.Quotient.eq_zero_iff_mem.mp hd_zero)

private lemma not_dvd_orderOf_of_prime_natCast
    {R : Type} [CommRing R] [IsDomain R] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hp_prime : Prime (p : R)) {ζ : Rˣ} {d : ℕ} (hd : 0 < d) (hpow : ζ ^ d = 1) :
    ¬ p ∣ orderOf ζ := by
  have hord_pos : 0 < orderOf ζ :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨d, hd, hpow⟩)
  rintro ⟨m, hm⟩
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · rw [mul_zero] at hm; exact absurd hm hord_pos.ne'
    · exact h
  let ξ : Rˣ := ζ ^ m
  have hξ_pow : ξ ^ p = 1 := by
    dsimp only [ξ]; rw [← pow_mul, mul_comm m p, ← hm]; exact pow_orderOf_eq_one ζ
  have hξ_val : (ξ : R) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hξ_pow, Units.val_one]
  have hξ_ne : ξ ≠ 1 := fun h1 ↦ by
    have hle : orderOf ζ ≤ m := Nat.le_of_dvd hm_pos (orderOf_dvd_of_pow_eq_one h1)
    have hp_gt : 1 < p := (Fact.out : p.Prime).one_lt; nlinarith
  set π : R := (ξ : R) - 1
  have hπ_ne : π ≠ 0 := sub_ne_zero.mpr (fun h ↦ hξ_ne (Units.ext h))
  have hp_ge3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hbinom : π * ∑ k ∈ Finset.Icc 1 p, (Nat.choose p k : R) * π ^ (k - 1) = 0 := by
    rw [Finset.mul_sum]
    have hcongr : ∑ k ∈ Finset.Icc 1 p, π * ((Nat.choose p k : R) * π ^ (k - 1)) =
        ∑ k ∈ Finset.Icc 1 p, π ^ k * (Nat.choose p k : R) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hk1, mul_comm]
    rw [hcongr]
    have hfull := add_pow π (1 : R) p
    rw [show π + 1 = (ξ : R) from sub_add_cancel _ _, hξ_val] at hfull
    have hset : Finset.range (p + 1) = insert 0 (Finset.Icc 1 p) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp)] at hfull
    simp only [pow_zero, Nat.sub_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one] at hfull
    linear_combination -hfull
  have hsum0 : ∑ k ∈ Finset.Icc 1 p, (Nat.choose p k : R) * π ^ (k - 1) = 0 :=
    (mul_eq_zero.mp hbinom).resolve_left hπ_ne
  have hp_dvd_pow : (p : R) ∣ π ^ (p - 1) := by
    have hset : Finset.Icc 1 p = insert p (Finset.Ico 1 p) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hs := hsum0
    rw [hset, Finset.sum_insert (by simp), Nat.choose_self, Nat.cast_one, one_mul] at hs
    conv_rhs => rw [eq_neg_of_add_eq_zero_left hs]
    exact (Finset.dvd_sum fun k hk ↦ by
      obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
      exact dvd_mul_of_dvd_left
        (Nat.cast_dvd_cast ((Fact.out : p.Prime).dvd_choose_self (k := k) (by omega) hkp)) _).neg_right
  have hp_dvd_π : (p : R) ∣ π := hp_prime.dvd_of_dvd_pow hp_dvd_pow
  have hp2_dvd_p : (p : R) ^ 2 ∣ (p : R) := by
    have hset : Finset.Icc 1 p = insert 1 (Finset.Icc 2 p) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs := hsum0
    rw [hset, Finset.sum_insert (by simp), Nat.choose_one_right, Nat.sub_self, pow_zero,
      mul_one] at hs
    conv_rhs => rw [eq_neg_of_add_eq_zero_left hs]
    exact (Finset.dvd_sum fun k hk ↦ by
      obtain ⟨hk2, hkp⟩ := Finset.mem_Icc.mp hk
      by_cases hke : k = p
      · rw [hke, Nat.choose_self, Nat.cast_one, one_mul]
        exact (pow_dvd_pow (p : R) (by omega : 2 ≤ p - 1)).trans
          (pow_dvd_pow_of_dvd hp_dvd_π (p - 1))
      · have hlt : k < p := lt_of_le_of_ne hkp hke
        have hpos : k - 1 ≠ 0 := by omega
        rw [sq]
        exact mul_dvd_mul
          (Nat.cast_dvd_cast ((Fact.out : p.Prime).dvd_choose_self (k := k) (by omega) hlt))
          (hp_dvd_π.trans (dvd_pow_self π hpos))).neg_right
  obtain ⟨c, hc⟩ := hp2_dvd_p
  rw [sq, mul_assoc] at hc
  exact hp_prime.not_isUnit (isUnit_iff_exists_inv.mpr
    ⟨c, (mul_left_cancel₀ hp_prime.ne_zero (by rwa [mul_one])).symm⟩)

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem isUnit_sub_one_of_pow_eq_one_of_not_dvd
    (U : S7CommonUnramifiedSetup P p m_aux hpm) {ζ : U.S.OUnrˣ} {d : ℕ}
    (hpow : ζ ^ d = 1) (hpd : ¬ p ∣ d) (hne : ζ ≠ 1) :
    IsUnit ((ζ : U.S.OUnr) - 1) :=
  isUnit_sub_one_of_pow_eq_one_of_isUnit_natCast hpow (isUnit_natCast_OUnr U hpd) hne

theorem isUnit_sub_one_of_rootOfUnity_of_prime_p
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hp2 : p ≠ 2)
    (hp_prime : Prime (p : U.S.OUnr)) {ζ : U.S.OUnrˣ} {d : ℕ} (hd : 0 < d)
    (hpow : ζ ^ d = 1) (hne : ζ ≠ 1) :
    IsUnit ((ζ : U.S.OUnr) - 1) :=
  isUnit_sub_one_of_pow_eq_one_of_not_dvd U (pow_orderOf_eq_one ζ)
    (not_dvd_orderOf_of_prime_natCast hp2 hp_prime hd hpow) hne

end RootsOfUnity

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
