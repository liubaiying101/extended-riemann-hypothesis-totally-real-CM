module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetExt
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetNonvanishing
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Dual-Kernel Generator of Order `p` (`ThetaDualKer`)

Proves `exists_dual_ker_of_prime_index`: for any odd prime-index subgroup `M₄ < RMLevelIndex 4`,
produces `u₀ ∈ M₄ \ {0}` of order `p` that lies in `B₁.dualLattice` and has nontrivial phase
pairing with every `v ∉ M₄`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section DualKer

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

private lemma mem_rmLattice_of_forall_riemannForm_int (ep : ExtParams P 𝔫 cl)
    (τ : HilbertHalfSpace F) {u : RMComplexSpace F}
    (hu_dual : u ∈ (rmAutomorphyForm ep.e 4 τ).dualLattice (L := rmLattice (P.t cl) τ))
    (hu : ∀ x : RMLevelIndex (P.t cl) ep.e 4,
      ∃ k : ℤ, (rmAutomorphyForm ep.e 4 τ).riemannForm u (rmLevelLift (P.t cl) ep.e 4 τ x) = k) :
    u ∈ rmLattice (P.t cl) τ := by
  let L := rmLattice (P.t cl) τ
  let B₄ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 4 τ
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have : IsPosRiemann B₄ := rmAutomorphyForm_isPosRiemann ep.he.2.1 (by norm_num) τ
  refine (IsPosRiemann.isDualFamily (L := L) (B := B₄)).mem_of_forall_eq_one u fun ⟨a, ha⟩ ↦ ?_
  obtain ⟨x, hx⟩ := exists_rmLevelLift_sub_mem_dualLattice ep τ ha
  obtain ⟨k, hk⟩ := hu x
  obtain ⟨m, hm⟩ := hu_dual (a - rmLevelLift (P.t cl) ep.e 4 τ x) hx
  have hsum : B₄.riemannForm u a = ((m + k : ℤ) : ℝ) := by
    rw [show a = (a - rmLevelLift (P.t cl) ep.e 4 τ x) + rmLevelLift (P.t cl) ep.e 4 τ x from by abel,
      map_add, hm, hk]
    push_cast; ring
  rw [New.coe_fourierChar_eq_exp, hsum]
  simpa [mul_comm (2 * Real.pi * Complex.I)] using Complex.exp_int_mul_two_pi_mul_I (m + k)

private lemma exists_zsmul_add_of_not_mem_prime_index
    {G : Type*} [AddCommGroup G] [Finite G] {M₄ : AddSubgroup G} {p : ℕ} (hp : Nat.Prime p)
    (hcard : Nat.card (G ⧸ M₄) = p) {v : G} (hv : v ∉ M₄) (x : G) :
    ∃ (k : ℤ) (t : M₄), x = k • v + t.1 := by
  let Q := G ⧸ M₄
  let qv : Q := QuotientAddGroup.mk v
  have hqv_ne : qv ≠ 0 := by rwa [ne_eq, QuotientAddGroup.eq_zero_iff]
  let H : AddSubgroup Q := AddSubgroup.zmultiples qv
  have hcard_H : Nat.card H ∣ p := ⟨H.index, by rw [← hcard]; exact (AddSubgroup.card_mul_index H).symm⟩
  have hH_gt : 1 < Nat.card H := by
    have : Nontrivial H := ⟨⟨⟨0, zero_mem H⟩, ⟨qv, AddSubgroup.mem_zmultiples qv⟩,
      fun h ↦ hqv_ne (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card
  have hH_eq : H = ⊤ := AddSubgroup.eq_top_of_card_eq H (by
    rcases hp.eq_one_or_self_of_dvd _ hcard_H with h1 | hp'
    · omega
    · rw [hp', hcard])
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hH_eq ▸ trivial : QuotientAddGroup.mk x ∈ H)
  have ht : x - k • v ∈ M₄ := by
    rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_zsmul]
    change (QuotientAddGroup.mk x : Q) - k • qv = 0; rw [← hk, sub_self]
  exact ⟨k, ⟨x - k • v, ht⟩, by show x = k • v + (x - k • v); abel⟩

private lemma not_inj_hom_zmod {G : Type*} [AddCommGroup G] [Finite G] (M₄ : AddSubgroup G)
    {p : ℕ} (hp : Nat.Prime p) (hcard : Nat.card (G ⧸ M₄) = p)
    (κ : G →+ (M₄ →+ ZMod (Nat.card G))) : ¬ Function.Injective κ := by
  intro hinj
  have : NeZero (Nat.card G) := ⟨Finite.card_pos.ne'⟩
  have : Finite (M₄ →+ ZMod (Nat.card G)) :=
    Finite.of_injective (fun f : M₄ →+ ZMod (Nat.card G) ↦ (f : M₄ → ZMod (Nat.card G)))
      DFunLike.coe_injective
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (M₄ →+ ZMod (Nat.card G)) := Fintype.ofFinite _
  have h1 : Nat.card G ≤ Nat.card (M₄ →+ ZMod (Nat.card G)) := by
    simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_injective κ hinj
  have h2 : Nat.card (M₄ →+ ZMod (Nat.card G)) ≤ Nat.card M₄ := card_addMonoidHom_zmod_le M₄ _
  have h3 : Nat.card M₄ * p = Nat.card G := by
    have hi : M₄.index = p := by rw [AddSubgroup.index_eq_card]; exact hcard
    rw [← hi]; exact AddSubgroup.card_mul_index M₄
  have h4 : Nat.card M₄ < Nat.card M₄ * p := lt_mul_of_one_lt_right Finite.card_pos hp.one_lt
  exact (not_le_of_gt (h3 ▸ h4)) (h1.trans h2)

private lemma exists_pair_ker_u0 (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {M₄ : AddSubgroup (RMLevelIndex (P.t cl) ep.e 4)} {p : ℕ} (hp : Nat.Prime p)
    (hcard : Nat.card (RMLevelIndex (P.t cl) ep.e 4 ⧸ M₄) = p) :
    ∃ u₀ : RMLevelIndex (P.t cl) ep.e 4, u₀ ≠ 0 ∧
      ∀ t ∈ M₄, ∃ k : ℤ, (rmAutomorphyForm ep.e 4 τ).riemannForm
        (rmLevelLift (P.t cl) ep.e 4 τ u₀) (rmLevelLift (P.t cl) ep.e 4 τ t) = k := by
  classical
  have : Finite (RMLevelIndex (P.t cl) ep.e 4) := finite_rmLevelIndex (P.t cl) ep.he (by norm_num)
  let G := RMLevelIndex (P.t cl) ep.e 4
  let L := rmLattice (P.t cl) τ
  let B₄ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 4 τ
  let z_4 := rmLevelLift (P.t cl) ep.e 4 τ
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have hz_dual (u : G) : z_4 u ∈ B₄.dualLattice := rmLevelLift_mem_rmDualLattice (P.t cl) ep.he (by norm_num) τ u
  let N := Nat.card G
  have hN_pos : 0 < N := Finite.card_pos
  have hNu (u : G) : N • z_4 u ∈ L := by
    have h1 := rmLevelLift_nsmul_sub_mem (P.t cl) ep.e 4 τ N u
    rw [card_nsmul_eq_zero', rmLevelLift_zero, zero_sub, neg_mem_iff] at h1; exact h1
  have hpair (u v : G) : ∃ k : ℤ, (N : ℝ) * B₄.riemannForm (z_4 u) (z_4 v) = k := by
    obtain ⟨k, hk⟩ := hz_dual v (N • z_4 u) (hNu u)
    have hsw := New.riemannForm_swap (B := B₄) (z_4 u) (z_4 v)
    rw [map_nsmul, nsmul_eq_mul, hsw] at hk
    refine ⟨-k, ?_⟩; push_cast; linarith
  let pairInt (u v : G) : ℤ := Classical.choose (hpair u v)
  have hpairInt (u v : G) : (N : ℝ) * B₄.riemannForm (z_4 u) (z_4 v) = pairInt u v :=
    Classical.choose_spec (hpair u v)
  have hpair_zero_r (u : G) : pairInt u 0 = 0 := Int.cast_injective (α := ℝ) <| by
    have := hpairInt u 0; simpa [z_4, rmLevelLift_zero] using this.symm
  have hpair_zero_l (t : G) : pairInt 0 t = 0 := Int.cast_injective (α := ℝ) <| by
    have := hpairInt 0 t; simpa [z_4, rmLevelLift_zero] using this.symm
  have hpair_add_r (u t₁ t₂ : G) :
      ((pairInt u (t₁ + t₂) : ℤ) : ZMod N) = (pairInt u t₁ : ZMod N) + (pairInt u t₂ : ZMod N) := by
    have hl : z_4 (t₁ + t₂) - (z_4 t₁ + z_4 t₂) ∈ L := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ t₁ t₂
    obtain ⟨c, hc⟩ := hz_dual u _ hl
    have hdif : pairInt u (t₁ + t₂) = pairInt u t₁ + pairInt u t₂ + (N : ℤ) * c :=
      Int.cast_injective (α := ℝ) <| by
        have h := hpairInt u (t₁ + t₂)
        have hsub : z_4 (t₁ + t₂) = (z_4 t₁ + z_4 t₂) + (z_4 (t₁ + t₂) - (z_4 t₁ + z_4 t₂)) := by abel
        rw [hsub, map_add, map_add, hc, mul_add, mul_add, hpairInt u t₁, hpairInt u t₂] at h
        rw [← h]; push_cast; ring
    rw [hdif, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  have hpair_add_l (u₁ u₂ t : G) :
      ((pairInt (u₁ + u₂) t : ℤ) : ZMod N) = (pairInt u₁ t : ZMod N) + (pairInt u₂ t : ZMod N) := by
    have hl : z_4 (u₁ + u₂) - (z_4 u₁ + z_4 u₂) ∈ L := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ u₁ u₂
    obtain ⟨c, hc⟩ := hz_dual t _ hl
    have hsw : B₄.riemannForm (z_4 (u₁ + u₂) - (z_4 u₁ + z_4 u₂)) (z_4 t) = -(c : ℝ) := by
      have := New.riemannForm_swap (B := B₄) (z_4 t) (z_4 (u₁ + u₂) - (z_4 u₁ + z_4 u₂))
      linarith
    have hdif : pairInt (u₁ + u₂) t = pairInt u₁ t + pairInt u₂ t + (N : ℤ) * (-c) :=
      Int.cast_injective (α := ℝ) <| by
        have h := hpairInt (u₁ + u₂) t
        have hsub : z_4 (u₁ + u₂) = (z_4 u₁ + z_4 u₂) + (z_4 (u₁ + u₂) - (z_4 u₁ + z_4 u₂)) := by abel
        rw [hsub, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hsw,
          mul_add, mul_add, hpairInt u₁ t, hpairInt u₂ t] at h
        rw [← h]; push_cast; ring
    rw [hdif, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]
  let κ : G →+ (M₄ →+ ZMod N) :=
    { toFun := fun u ↦ ⟨⟨fun t ↦ (pairInt u t.1 : ZMod N), by simp [hpair_zero_r]⟩,
        fun t₁ t₂ ↦ hpair_add_r u t₁.1 t₂.1⟩
      map_zero' := by ext t; simp [hpair_zero_l]
      map_add' := fun u₁ u₂ ↦ by ext t; exact hpair_add_l u₁ u₂ t.1 }
  have hκ_not_inj : ¬ Function.Injective κ := not_inj_hom_zmod M₄ hp hcard κ
  obtain ⟨u₁, u₂, hu_eq, hu_ne⟩ := Function.not_injective_iff.mp hκ_not_inj
  refine ⟨u₁ - u₂, sub_ne_zero.mpr hu_ne, fun t ht ↦ ?_⟩
  have hz : κ (u₁ - u₂) = 0 := by rw [map_sub, hu_eq, sub_self]
  have h0 : (pairInt (u₁ - u₂) t : ZMod N) = 0 := congrArg (fun f : M₄ →+ ZMod N ↦ f ⟨t, ht⟩) hz
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (pairInt (u₁ - u₂) t) N).mp h0
  refine ⟨k, ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
  have h := hpairInt (u₁ - u₂) t
  rw [hk, Int.cast_mul, Int.cast_natCast] at h
  exact mul_left_cancel₀ hN0 h

lemma exists_dual_ker_of_prime_index (ep : ExtParams P 𝔫 cl) (τ : HilbertHalfSpace F)
    {M₄ : AddSubgroup (RMLevelIndex (P.t cl) ep.e 4)} {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (hcard : Nat.card (RMLevelIndex (P.t cl) ep.e 4 ⧸ M₄) = p) :
    ∃ u₀ : RMLevelIndex (P.t cl) ep.e 4,
      u₀ ≠ 0 ∧ p • u₀ = 0 ∧ u₀ ∈ M₄ ∧
      (∀ t ∈ M₄, ∃ k : ℤ, (rmAutomorphyForm ep.e 4 τ).riemannForm
        (rmLevelLift (P.t cl) ep.e 4 τ u₀) (rmLevelLift (P.t cl) ep.e 4 τ t) = k) ∧
      (∀ k : ℤ, k • rmLevelLift (P.t cl) ep.e 4 τ u₀ ∈ rmLattice (P.t cl) τ → (p : ℤ) ∣ k) ∧
      rmLevelLift (P.t cl) ep.e 4 τ u₀ ∈ (rmAutomorphyForm ep.e 1 τ).dualLattice (L := rmLattice (P.t cl) τ) ∧
      (∀ v ∉ M₄, (rmAutomorphyForm ep.e 4 τ).riemannPhase
        (rmLevelLift (P.t cl) ep.e 4 τ u₀) (rmLevelLift (P.t cl) ep.e 4 τ v) ≠ 1) := by
  classical
  have : Finite (RMLevelIndex (P.t cl) ep.e 4) := finite_rmLevelIndex (P.t cl) ep.he (by norm_num)
  let G := RMLevelIndex (P.t cl) ep.e 4
  let L := rmLattice (P.t cl) τ
  let B₁ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 1 τ
  let B₄ : ThetaTori.LatticeForm L := rmAutomorphyForm ep.e 4 τ
  let z_4 := rmLevelLift (P.t cl) ep.e 4 τ
  have := rmLattice_discrete (P.t cl) τ; have := rmLattice_isZLattice (P.t cl) τ
  have hB₁ := rmIsAppellHumbert (P.t cl) ep.he.1 1 τ
  have hz_dual (u : G) : z_4 u ∈ B₄.dualLattice := rmLevelLift_mem_rmDualLattice (P.t cl) ep.he (by norm_num) τ u
  obtain ⟨u₀, hu₀_ne, hker⟩ := exists_pair_ker_u0 ep τ hp hcard
  have hu₀_mem : u₀ ∈ M₄ := by
    by_contra hu₀_not
    have hL : z_4 u₀ ∈ L := mem_rmLattice_of_forall_riemannForm_int ep τ (hz_dual u₀) fun x ↦ by
      obtain ⟨k, t, rfl⟩ := exists_zsmul_add_of_not_mem_prime_index hp hcard hu₀_not x
      obtain ⟨m, hm⟩ := hker t.1 t.2
      have hhl : z_4 (k • u₀ + t.1) - (k • z_4 u₀ + z_4 t.1) ∈ L := by
        have h1 := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ (k • u₀) t.1
        have h2 := rmLevelLift_zsmul_sub_mem (P.t cl) ep.e 4 τ k u₀
        convert add_mem h1 h2 using 1; abel
      obtain ⟨c, hc⟩ := hz_dual u₀ _ hhl
      refine ⟨m + c, ?_⟩
      change B₄.riemannForm (z_4 u₀) (z_4 (k • u₀ + t.1)) = _
      rw [show z_4 (k • u₀ + t.1) = (z_4 (k • u₀ + t.1) - (k • z_4 u₀ + z_4 t.1)) + (k • z_4 u₀ + z_4 t.1) by abel,
        map_add, hc, map_add, map_zsmul, zsmul_eq_mul, riemannForm_self_zero, hm]
      push_cast; ring
    exact hu₀_ne ((rmLevelLift_sub_mem_iff (P.t cl) ep.e 4 τ u₀ 0).mp (by simpa [z_4, rmLevelLift_zero] using hL))
  have hp_z4 : p • z_4 u₀ ∈ L := mem_rmLattice_of_forall_riemannForm_int ep τ
      (by simpa [natCast_zsmul] using Submodule.smul_mem _ (p : ℤ) (hz_dual u₀)) fun x ↦ by
    have hpx : (p : ℤ) • x ∈ M₄ := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change (p : ℤ) • (QuotientAddGroup.mk x : G ⧸ M₄) = 0
      rw [natCast_zsmul, ← hcard]; exact card_nsmul_eq_zero'
    obtain ⟨m, hm⟩ := hker ((p : ℤ) • x) hpx
    have hhl : z_4 ((p : ℤ) • x) - p • z_4 x ∈ L := by
      simpa [natCast_zsmul] using rmLevelLift_nsmul_sub_mem (P.t cl) ep.e 4 τ p x
    obtain ⟨c, hc⟩ := hz_dual u₀ _ hhl
    refine ⟨m - c, ?_⟩
    rw [map_nsmul, LinearMap.smul_apply, ← map_nsmul (B₄.riemannForm (z_4 u₀)),
      show p • z_4 x = z_4 ((p : ℤ) • x) - (z_4 ((p : ℤ) • x) - p • z_4 x) by abel,
      map_sub, hm, hc]; push_cast; ring
  have hpu₀ : p • u₀ = 0 := (rmLevelLift_sub_mem_iff (P.t cl) ep.e 4 τ (p • u₀) 0).mp <| by
    have h := add_mem (rmLevelLift_nsmul_sub_mem (P.t cl) ep.e 4 τ p u₀) hp_z4
    simpa [z_4, rmLevelLift_zero] using h
  have hord : ∀ k : ℤ, k • z_4 u₀ ∈ L → (p : ℤ) ∣ k := fun k hk ↦ by
    have hku : k • u₀ = 0 := (rmLevelLift_sub_mem_iff (P.t cl) ep.e 4 τ (k • u₀) 0).mp <| by
      have h := add_mem (rmLevelLift_zsmul_sub_mem (P.t cl) ep.e 4 τ k u₀) hk
      simpa [z_4, rmLevelLift_zero] using h
    by_contra hdvd
    obtain ⟨a, b, hab⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hdvd
    have h0 : u₀ = 0 := by
      calc u₀ = (1 : ℤ) • u₀ := (one_smul ℤ u₀).symm
        _ = (a * (p : ℤ) + b * k) • u₀ := by rw [hab]
        _ = a • ((p : ℤ) • u₀) + b • (k • u₀) := by rw [add_smul, mul_smul, mul_smul]
        _ = 0 := by rw [natCast_zsmul, hpu₀, hku, smul_zero, smul_zero, add_zero]
    exact hu₀_ne h0
  have hz_B1 : z_4 u₀ ∈ B₁.dualLattice := fun l hl ↦ by
    obtain ⟨m4, hm4⟩ := hz_dual u₀ l hl
    obtain ⟨mp, hmp⟩ := hB₁.le_dualLattice hp_z4 l hl
    have hE4 : B₄.riemannForm (z_4 u₀) l = 4 * B₁.riemannForm (z_4 u₀) l := by
      simp only [B₁, B₄, New.riemannForm_def, rmAutomorphyForm_apply, Nat.cast_one, Nat.cast_ofNat,
        ← Finset.sum_sub_distrib, Complex.im_sum]
      rw [mul_div_assoc', Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [show ((Real.pi * 4 * realEmb w ep.e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (z_4 u₀ w) * l w -
          ((Real.pi * 4 * realEmb w ep.e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (l w) * z_4 u₀ w =
        (4 : ℝ) • (((Real.pi * 1 * realEmb w ep.e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (z_4 u₀ w) * l w -
          ((Real.pi * 1 * realEmb w ep.e / (τ w).im : ℝ) : ℂ) * starRingEnd ℂ (l w) * z_4 u₀ w) by
        rw [Complex.real_smul]; push_cast; ring, Complex.smul_im, smul_eq_mul]
    have hcop4 : IsCoprime (4 : ℤ) p := Nat.isCoprime_iff_coprime.mpr
      (Nat.Coprime.symm ((hp.coprime_iff_not_dvd).mpr fun hd ↦ by
        have hle := Nat.le_of_dvd (by norm_num) (Nat.Prime.dvd_of_dvd_pow hp
          (show p ∣ 2 ^ 2 from by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hd))
        omega))
    obtain ⟨a, b, hab⟩ := hcop4
    refine ⟨a * m4 + b * mp, ?_⟩
    have h1 : (4 : ℝ) * B₁.riemannForm (z_4 u₀) l = m4 := by linarith
    have h2 : (p : ℝ) * B₁.riemannForm (z_4 u₀) l = mp := by
      have := hmp; rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul] at this; exact this
    calc B₁.riemannForm (z_4 u₀) l = ((a * 4 + b * p : ℤ) : ℝ) * B₁.riemannForm (z_4 u₀) l := by rw [hab]; simp
      _ = (a : ℝ) * (4 * B₁.riemannForm (z_4 u₀) l) + (b : ℝ) * ((p : ℝ) * B₁.riemannForm (z_4 u₀) l) := by push_cast; ring
      _ = ((a * m4 + b * mp : ℤ) : ℝ) := by rw [h1, h2]; push_cast; ring
  have hphase : ∀ v ∉ M₄, B₄.riemannPhase (z_4 u₀) (z_4 v) ≠ 1 := fun v hv h1 ↦ by
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (by simpa [RealComplexForm.riemannPhase] using h1)
    have hEv : B₄.riemannForm (z_4 u₀) (z_4 v) = n := Complex.ofReal_injective
      (mul_left_cancel₀ two_pi_I_ne_zero (by push_cast; linear_combination hn))
    have hL : z_4 u₀ ∈ L := mem_rmLattice_of_forall_riemannForm_int ep τ (hz_dual u₀) fun x ↦ by
      obtain ⟨k, t, rfl⟩ := exists_zsmul_add_of_not_mem_prime_index hp hcard hv x
      obtain ⟨m, hm⟩ := hker t.1 t.2
      have hhl : z_4 (k • v + t.1) - (k • z_4 v + z_4 t.1) ∈ L := by
        have h1 := rmLevelLift_add_sub_mem (P.t cl) ep.e 4 τ (k • v) t.1
        have h2 := rmLevelLift_zsmul_sub_mem (P.t cl) ep.e 4 τ k v
        convert add_mem h1 h2 using 1; abel
      obtain ⟨c, hc⟩ := hz_dual u₀ _ hhl
      refine ⟨k * n + m + c, ?_⟩
      change B₄.riemannForm (z_4 u₀) (z_4 (k • v + t.1)) = _
      rw [show z_4 (k • v + t.1) = (z_4 (k • v + t.1) - (k • z_4 v + z_4 t.1)) + (k • z_4 v + z_4 t.1) by abel,
        map_add, hc, map_add, map_zsmul, zsmul_eq_mul, hEv, hm]
      push_cast; ring
    exact hu₀_ne ((rmLevelLift_sub_mem_iff (P.t cl) ep.e 4 τ u₀ 0).mp (by simpa [z_4, rmLevelLift_zero] using hL))
  exact ⟨u₀, hu₀_ne, hpu₀, hu₀_mem, hker, hord, hz_B1, hphase⟩

end DualKer
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
