module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevelTorsion
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCosetNonvanishing
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Appell–Humbert Lattice Extensions (`ThetaCosetExt`)

Proves `card_addMonoidHom_zmod_le`, `rmLevelLift_nsmul_sub_mem`, `rmLevelLift_zsmul_sub_mem`,
`discreteTopology_of_le_dualLattice`, `isZLattice_of_le_dualLattice`, and
`adjoinChar` / `isAppellHumbert_adjoinChar`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori
open scoped Classical nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge
section CosetExt

lemma card_addMonoidHom_zmod_le (A : Type*) [AddCommGroup A] [Finite A] (N : ℕ) [NeZero N] :
    Nat.card (A →+ ZMod N) ≤ Nat.card A := by
  classical
  let I := A →+ ZMod N
  have : Finite I := Finite.of_injective (fun f : I ↦ (f : A → ZMod N)) DFunLike.coe_injective
  let _ : Fintype A := Fintype.ofFinite A; let _ : Fintype I := Fintype.ofFinite I
  let e : I → A → ℂ := fun φ x ↦ Complex.exp (2 * Real.pi * Complex.I * ((φ x).val : ℂ) / N)
  have hce (φ : I) (x : A) :
      e φ x = Complex.exp (((2 * Real.pi * ((φ x).val : ℝ) / N : ℝ) : ℂ) * Complex.I) := by
    simp only [e]; congr 1; push_cast; ring
  have he_add (φ : I) (x y : A) : e φ (x + y) = e φ x * e φ y := by
    dsimp only [e]; rw [← Complex.exp_add, map_add, ZMod.val_add]
    let q : ℕ := ((φ x).val + (φ y).val) / N
    have hk : q * N + ((φ x).val + (φ y).val) % N = (φ x).val + (φ y).val := by
      rw [mul_comm]; exact Nat.div_add_mod _ _
    have hk' : (q : ℂ) * N + (((φ x).val + (φ y).val) % N : ℕ) =
        ((φ x).val : ℂ) + ((φ y).val : ℂ) := by exact_mod_cast hk
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hq : (((((φ x).val + (φ y).val) % N : ℕ) : ℂ) / N) =
        (((φ x).val : ℂ) + ((φ y).val : ℂ)) / N - (q : ℂ) := by
      field_simp [hN]; linear_combination hk'
    rw [show 2 * Real.pi * Complex.I * ((((φ x).val + (φ y).val) % N : ℕ) : ℂ) / N =
        (2 * Real.pi * Complex.I * ((φ x).val : ℂ) / N +
          2 * Real.pi * Complex.I * ((φ y).val : ℂ) / N) + (-(q : ℤ) : ℤ) * (2 * Real.pi * Complex.I) by
      rw [mul_div_assoc, hq]; push_cast; ring]
    rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have horth (φ ψ : I) (hne : φ ≠ ψ) : ∑ x : A, starRingEnd ℂ (e φ x) * e ψ x = 0 := by
    let g : A → ℂ := fun x ↦ starRingEnd ℂ (e φ x) * e ψ x
    have hg_add (x y : A) : g (x + y) = g x * g y := by
      simp only [g, he_add, map_mul]; ring
    obtain ⟨a, ha⟩ := DFunLike.ne_iff.mp hne
    have hga : g a ≠ 1 := by
      intro h1
      dsimp only [g] at h1; rw [hce φ a, hce ψ a, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I, ← Complex.exp_add] at h1
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
      have h1_im : (↑(2 * Real.pi * ((φ a).val : ℝ) / N) * -Complex.I +
          ↑(2 * Real.pi * ((ψ a).val : ℝ) / N) * Complex.I).im =
          2 * Real.pi * (((ψ a).val : ℝ) - ((φ a).val : ℝ)) / N := by
        simp [Complex.mul_im]; ring
      have h2_im : ((k : ℂ) * (2 * Real.pi * Complex.I)).im = (k : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im]
      have hk_im := (congrArg Complex.im hk).symm.trans h1_im
      rw [h2_im] at hk_im
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
      have hre : ((ψ a).val : ℝ) - ((φ a).val : ℝ) = (k : ℝ) * N := by
        field_simp [Real.pi_ne_zero, hN] at hk_im ⊢; linarith
      have hk0 : k = 0 := by
        have h1 : ((ψ a).val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt _)
        have h2 : ((φ a).val : ℝ) < N := Nat.cast_lt.mpr (ZMod.val_lt _)
        have hN0 : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        have h1' : k < 1 := by exact_mod_cast (by nlinarith : (k : ℝ) < 1)
        have h2' : -1 < k := by exact_mod_cast (by nlinarith : (-1 : ℝ) < k)
        omega
      rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hre
      exact ha (ZMod.val_injective N (by exact_mod_cast hre.symm))
    have hsum_eq : ∑ x : A, g x = g a * ∑ x : A, g x := by
      rw [Finset.mul_sum]; simp_rw [← hg_add]
      exact (Equiv.sum_comp (Equiv.addLeft a) g).symm
    exact mul_left_cancel₀ (sub_ne_zero.mpr hga) (by rw [mul_zero]; linear_combination -hsum_eq)
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ψ
    have h0 := congrArg (fun f : A → ℂ ↦ ∑ x : A, starRingEnd ℂ (e ψ x) * f x) hc
    simp only [Finset.sum_apply, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero] at h0
    rw [Finset.sum_comm] at h0
    have hdiag : ∀ φ : I, (∑ x : A, starRingEnd ℂ (e ψ x) * (c φ * e φ x)) =
        if φ = ψ then c ψ * (Fintype.card A : ℂ) else 0 := fun φ ↦ by
      simp_rw [show ∀ x, starRingEnd ℂ (e ψ x) * (c φ * e φ x) =
          c φ * (starRingEnd ℂ (e ψ x) * e φ x) from fun x ↦ by ring, ← Finset.mul_sum]
      split_ifs with h
      · subst h
        have h1 : ∀ x : A, starRingEnd ℂ (e φ x) * e φ x = 1 := fun x ↦ by
          rw [hce φ x, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
            ← Complex.exp_add]; simp
        simp [h1]
      · rw [horth ψ φ (Ne.symm h), mul_zero]
    simp only [hdiag, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  simpa only [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using
    hli.fintype_card_le_finrank

section LatticeLift
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma rmLevelLift_nsmul_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (k : ℕ) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ (k • s) - k • rmLevelLift P e n τ s ∈ rmLattice P τ := by
  induction k with
  | zero => simp [rmLevelLift_zero]
  | succ k ih =>
    rw [succ_nsmul, succ_nsmul]
    have h := add_mem (rmLevelLift_add_sub_mem P e n τ (k • s) s) ih
    convert h using 1; abel

lemma rmLevelLift_zsmul_sub_mem (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n : ℕ)
    (τ : HilbertHalfSpace F) (k : ℤ) (s : RMLevelIndex P e n) :
    rmLevelLift P e n τ (k • s) - k • rmLevelLift P e n τ s ∈ rmLattice P τ := by
  cases k with
  | ofNat m => simpa using rmLevelLift_nsmul_sub_mem P e n τ m s
  | negSucc m =>
    have h1 := rmLevelLift_nsmul_sub_mem P e n τ (m + 1) (-s)
    have h2 : rmLevelLift P e n τ (-s) + rmLevelLift P e n τ s ∈ rmLattice P τ := by
      have ha := rmLevelLift_add_sub_mem P e n τ (-s) s
      rw [neg_add_cancel, rmLevelLift_zero] at ha
      convert neg_mem ha using 1; abel
    have h3 : ((m + 1 : ℕ) : ℤ) • (rmLevelLift P e n τ (-s) + rmLevelLift P e n τ s) ∈ rmLattice P τ :=
      Submodule.smul_mem _ _ h2
    rw [natCast_zsmul] at h3
    have h4 := add_mem h1 h3
    convert h4 using 1
    rw [Int.negSucc_eq, ← Nat.cast_succ, neg_smul, neg_smul, natCast_zsmul, natCast_zsmul,
      smul_neg, smul_add]; abel

lemma riemannForm_self_zero {V : Type} [FinComplexSpace V] (B : RealComplexForm V) (u : V) :
    B.riemannForm u u = 0 := by
  have h := New.riemannForm_swap (B := B) u u; linarith

lemma discreteTopology_of_le_dualLattice {V : Type} [FinComplexSpace V]
    {L L' : Submodule ℤ V} [IsFullRankLattice L] {B : RealComplexForm V}
    [IsPosRiemann B] (hL'dual : L' ≤ B.dualLattice (L := L)) :
    DiscreteTopology L' := by
  have hdisc_dual : DiscreteTopology (B.dualLattice (L := L)) :=
    (IsAppellHumbert.isFullRankLattice_dualLattice (L := L) (B := B)).1
  exact discreteTopology_iff_isOpen_singleton.mpr fun x ↦ by
    have hpre : (Submodule.inclusion hL'dual) ⁻¹' {Submodule.inclusion hL'dual x} = {x} := by
      ext y; simp [Submodule.inclusion_injective hL'dual |>.eq_iff]
    rw [← hpre]; exact (@isOpen_discrete _ _ hdisc_dual _).preimage (continuous_inclusion hL'dual)

lemma isZLattice_of_le_dualLattice {V : Type} [FinComplexSpace V]
    {L L' : Submodule ℤ V} [IsFullRankLattice L] [DiscreteTopology L']
    (hLL' : L ≤ L') :
    IsZLattice ℝ L' :=
  ⟨eq_top_iff.mpr ((IsZLattice.span_top (K := ℝ) (L := L)).symm.le.trans (Submodule.span_mono hLL'))⟩

end LatticeLift

section AdjoinDual
variable {V : Type} [FinComplexSpace V]

private lemma isAppellHumbert_apply_zero {L : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (hB : IsAppellHumbert (L := L) B χ) : χ 0 = 1 := by
  have h := hB.semicharacter 0 (zero_mem _) 0 (zero_mem _)
  simp only [add_zero, map_zero, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at h
  exact mul_left_cancel₀ (hB.ne_zero (zero_mem _)) (by simpa using h.symm)

private lemma isAppellHumbert_zsmul_of_riemannForm_zero {L : Submodule ℤ V} {B : RealComplexForm V}
    {χ : V → ℂ} (hB : IsAppellHumbert (L := L) B χ) {m : V} (hm : m ∈ L) (q : ℤ) :
    χ (q • m) = χ m ^ q := by
  have h0 : B.riemannForm m m = 0 := riemannForm_self_zero B m
  have hnat (n : ℕ) : χ (n • m) = χ m ^ n := by
    induction n with
    | zero => simp [isAppellHumbert_apply_zero hB]
    | succ n ih =>
      rw [succ_nsmul, hB.semicharacter (n • m)
          (by simpa [natCast_zsmul] using Submodule.smul_mem L (n : ℤ) hm) m hm,
        ih, map_nsmul, nsmul_eq_mul, h0, mul_zero, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, pow_succ]
  cases q with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hmem : (n + 1 : ℕ) • m ∈ L := by rw [← natCast_zsmul]; exact Submodule.smul_mem L _ hm
    have hadd := hB.semicharacter ((n + 1 : ℕ) • m) hmem ((-(n + 1 : ℤ)) • m) (Submodule.smul_mem L _ hm)
    have hsum : (n + 1 : ℕ) • m + (-(n + 1 : ℤ)) • m = 0 := by rw [← natCast_zsmul]; module
    have hrf : B.riemannForm ((-(n + 1 : ℤ)) • m) ((n + 1 : ℕ) • m) = 0 := by
      rw [map_zsmul, map_nsmul]; simp only [LinearMap.smul_apply, zsmul_eq_mul, nsmul_eq_mul, h0, mul_zero]
    rw [hsum, hrf, isAppellHumbert_apply_zero hB, hnat] at hadd
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hadd
    rw [Int.negSucc_eq, zpow_neg, show ((n + 1 : ℤ)) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    exact eq_inv_of_mul_eq_one_right hadd.symm

/-- Character extending `χ : L → ℂ` to `L ⊔ ℤ • z` sending `z ↦ μ`. -/
def adjoinChar (L : Submodule ℤ V) (B : RealComplexForm V) (χ : V → ℂ) (z : V) (μ : ℂ) (x : V) : ℂ :=
  if hx : x ∈ L ⊔ Submodule.span ℤ {z} then
    let l := Classical.choose (Submodule.mem_sup.mp hx)
    let k := Classical.choose (Submodule.mem_span_singleton.mp
      (Classical.choose_spec (Classical.choose_spec (Submodule.mem_sup.mp hx)).2).1)
    χ l * μ ^ k * Complex.exp (Real.pi * Complex.I * B.riemannForm (k • z) l)
  else 1

lemma adjoinChar_eq_of_eq {L : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (hB : IsAppellHumbert (L := L) B χ) {z : V} {p : ℕ} (hp : p ≠ 0) (hpz : (p : ℕ) • z ∈ L)
    (hord : ∀ k : ℤ, k • z ∈ L → (p : ℤ) ∣ k) {μ : ℂ} (hμ_pow : μ ^ p = χ ((p : ℕ) • z))
    {l₁ l₂ : V} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) {k₁ k₂ : ℤ} (heq : l₁ + k₁ • z = l₂ + k₂ • z) :
    χ l₁ * μ ^ k₁ * Complex.exp (Real.pi * Complex.I * B.riemannForm (k₁ • z) l₁) =
      χ l₂ * μ ^ k₂ * Complex.exp (Real.pi * Complex.I * B.riemannForm (k₂ • z) l₂) := by
  have hk_mem : (k₁ - k₂) • z ∈ L := by
    rw [sub_smul, show k₁ • z - k₂ • z = l₂ - l₁ from by
      calc k₁ • z - k₂ • z = (l₁ + k₁ • z) - l₁ - k₂ • z := by abel
        _ = (l₂ + k₂ • z) - l₁ - k₂ • z := by rw [heq]
        _ = l₂ - l₁ := by abel]
    exact sub_mem hl₂ hl₁
  obtain ⟨q, hq⟩ := hord (k₁ - k₂) hk_mem
  have hk1 : k₁ = k₂ + (p : ℤ) * q := by linarith
  have hl2 : l₂ = l₁ + q • ((p : ℕ) • z) := by
    have h1 : k₁ • z - k₂ • z = q • ((p : ℕ) • z) := by
      rw [← sub_smul, hq, mul_comm (p : ℤ) q, mul_smul, natCast_zsmul]
    calc l₂ = (l₂ + k₂ • z) - k₂ • z := by abel
      _ = (l₁ + k₁ • z) - k₂ • z := by rw [← heq]
      _ = l₁ + (k₁ • z - k₂ • z) := by abel
      _ = l₁ + q • ((p : ℕ) • z) := by rw [h1]
  have hχq := isAppellHumbert_zsmul_of_riemannForm_zero hB hpz q
  have hχl2 := hB.semicharacter l₁ hl₁ (q • ((p : ℕ) • z)) (Submodule.smul_mem L q hpz)
  rw [← hl2, hχq, ← hμ_pow, ← zpow_natCast, ← zpow_mul] at hχl2
  have hrf_zz : B.riemannForm z z = 0 := riemannForm_self_zero B z
  have hrf_l2 : B.riemannForm (k₂ • z) l₂ = B.riemannForm (k₂ • z) l₁ := by
    rw [hl2, map_add, map_zsmul, LinearMap.smul_apply, map_zsmul, map_nsmul, LinearMap.smul_apply,
      zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, hrf_zz]; simp
  have hrf_l1 : B.riemannForm (k₁ • z) l₁ =
      B.riemannForm (q • ((p : ℕ) • z)) l₁ + B.riemannForm (k₂ • z) l₁ := by
    rw [hk1, add_smul, map_add, mul_comm (p : ℤ) q, mul_smul, natCast_zsmul, LinearMap.add_apply, add_comm]
  rw [hχl2, hrf_l2, hrf_l1, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow hp] at hμ_pow; exact hB.ne_zero hpz hμ_pow.symm
  rw [hk1, zpow_add₀ hμ_ne]; ring

lemma adjoinChar_apply_add_zsmul {L : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (hB : IsAppellHumbert (L := L) B χ) {z : V} {p : ℕ} (hp : p ≠ 0) (hpz : (p : ℕ) • z ∈ L)
    (hord : ∀ k : ℤ, k • z ∈ L → (p : ℤ) ∣ k) {μ : ℂ} (hμ_pow : μ ^ p = χ ((p : ℕ) • z))
    {l : V} (hl : l ∈ L) (k : ℤ) :
    adjoinChar L B χ z μ (l + k • z) =
      χ l * μ ^ k * Complex.exp (Real.pi * Complex.I * B.riemannForm (k • z) l) := by
  have hx : l + k • z ∈ L ⊔ Submodule.span ℤ {z} :=
    Submodule.add_mem_sup hl (Submodule.smul_mem _ k (Submodule.subset_span (Set.mem_singleton z)))
  rw [adjoinChar]; split_ifs
  exact adjoinChar_eq_of_eq hB hp hpz hord hμ_pow
    (Classical.choose_spec (Submodule.mem_sup.mp hx)).1 hl
    (by rw [(Classical.choose_spec (Submodule.mem_span_singleton.mp
      (Classical.choose_spec (Classical.choose_spec (Submodule.mem_sup.mp hx)).2).1)),
      (Classical.choose_spec (Classical.choose_spec (Submodule.mem_sup.mp hx)).2).2])

lemma isAppellHumbert_adjoinChar {L : Submodule ℤ V} {B : RealComplexForm V} {χ : V → ℂ}
    (hB : IsAppellHumbert (L := L) B χ) {z : V} (hz_dual : z ∈ B.dualLattice (L := L))
    {p : ℕ} (hp : p ≠ 0) (hpz : (p : ℕ) • z ∈ L) (hord : ∀ k : ℤ, k • z ∈ L → (p : ℤ) ∣ k)
    {μ : ℂ} (hμ_norm : ‖μ‖ = 1) (hμ_pow : μ ^ p = χ ((p : ℕ) • z)) :
    IsAppellHumbert (L := L ⊔ Submodule.span ℤ {z}) B (adjoinChar L B χ z μ) where
  re_symm := hB.re_symm
  norm_eq_one x hx := by
    obtain ⟨l, hl, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [adjoinChar_apply_add_zsmul hB hp hpz hord hμ_pow hl k, norm_mul, norm_mul,
      hB.norm_eq_one l hl, norm_zpow, hμ_norm, one_zpow, one_mul, one_mul,
      show Real.pi * Complex.I * (B.riemannForm (k • z) l : ℂ) =
        ((Real.pi * B.riemannForm (k • z) l : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  semicharacter x₁ hx₁ x₂ hx₂ := by
    obtain ⟨l₁, hl₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hx₁
    obtain ⟨k₁, rfl⟩ := Submodule.mem_span_singleton.mp hy₁
    obtain ⟨l₂, hl₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hx₂
    obtain ⟨k₂, rfl⟩ := Submodule.mem_span_singleton.mp hy₂
    have hsum : (l₁ + k₁ • z) + (l₂ + k₂ • z) = (l₁ + l₂) + (k₁ + k₂) • z := by rw [add_smul]; abel
    rw [hsum, adjoinChar_apply_add_zsmul hB hp hpz hord hμ_pow (add_mem hl₁ hl₂) (k₁ + k₂),
      adjoinChar_apply_add_zsmul hB hp hpz hord hμ_pow hl₁ k₁,
      adjoinChar_apply_add_zsmul hB hp hpz hord hμ_pow hl₂ k₂, hB.semicharacter l₁ hl₁ l₂ hl₂]
    have hμ_ne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ_norm
    rw [zpow_add₀ hμ_ne]
    obtain ⟨n, hn⟩ := hz_dual l₂ hl₂
    have hrf_zz : B.riemannForm z z = 0 := riemannForm_self_zero B z
    have hper : Complex.exp (Real.pi * Complex.I * (2 * B.riemannForm (k₁ • z) l₂ : ℂ)) = 1 := by
      rw [map_zsmul, LinearMap.smul_apply, zsmul_eq_mul, hn]
      rw [show Real.pi * Complex.I * (2 * (((k₁ : ℝ) * (n : ℝ) : ℝ) : ℂ)) =
          (k₁ * n : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    have hph : Real.pi * Complex.I * ((B.riemannForm l₂ l₁ + B.riemannForm ((k₁ + k₂) • z) (l₁ + l₂) : ℝ) : ℂ) =
        Real.pi * Complex.I * ((B.riemannForm (k₁ • z) l₁ + B.riemannForm (k₂ • z) l₂ +
          B.riemannForm (l₂ + k₂ • z) (l₁ + k₁ • z) : ℝ) : ℂ) +
        Real.pi * Complex.I * (2 * B.riemannForm (k₁ • z) l₂ : ℂ) := by
      simp only [add_smul, map_add, LinearMap.add_apply, map_zsmul, LinearMap.smul_apply]
      rw [New.riemannForm_swap (B := B) l₂ z, hrf_zz]; simp only [zsmul_eq_mul]; push_cast; ring
    have hexp_l : χ l₁ * χ l₂ * Complex.exp (Real.pi * Complex.I * B.riemannForm l₂ l₁) *
          (μ ^ k₁ * μ ^ k₂) *
          Complex.exp (Real.pi * Complex.I * B.riemannForm ((k₁ + k₂) • z) (l₁ + l₂)) =
        (χ l₁ * χ l₂ * (μ ^ k₁ * μ ^ k₂)) *
          Complex.exp (Real.pi * Complex.I *
            ((B.riemannForm l₂ l₁ + B.riemannForm ((k₁ + k₂) • z) (l₁ + l₂) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    have hexp_r : (χ l₁ * μ ^ k₁ * Complex.exp (Real.pi * Complex.I * B.riemannForm (k₁ • z) l₁)) *
          (χ l₂ * μ ^ k₂ * Complex.exp (Real.pi * Complex.I * B.riemannForm (k₂ • z) l₂)) *
          Complex.exp (Real.pi * Complex.I * B.riemannForm (l₂ + k₂ • z) (l₁ + k₁ • z)) =
        (χ l₁ * χ l₂ * (μ ^ k₁ * μ ^ k₂)) *
          Complex.exp (Real.pi * Complex.I *
            ((B.riemannForm (k₁ • z) l₁ + B.riemannForm (k₂ • z) l₂ +
              B.riemannForm (l₂ + k₂ • z) (l₁ + k₁ • z) : ℝ) : ℂ)) := by
      simp_rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    rw [hexp_l, hexp_r, hph, Complex.exp_add, hper, mul_one]

end AdjoinDual

end CosetExt
end Lib.HilbertModularForms.Silliman.Rationality.Discharge
