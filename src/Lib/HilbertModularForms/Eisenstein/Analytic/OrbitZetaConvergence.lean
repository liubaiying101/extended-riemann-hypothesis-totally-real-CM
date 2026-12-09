module

public import Lib.HilbertModularForms.Eisenstein.Analytic.SignedCharMod
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Eisenstein.Analytic.InnerLatticeSum
import Lib.HilbertModularForms.Eisenstein.Analytic.WhittakerOrbitHelpers
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Absolute convergence and ideal-scaling identities for `orbitZetaSum`

Proves `summable_norm_orbitZetaSum` for `Re(2s + k) > 1` using `exists_subgroup_unit_balance` and
`summable_prod_inv_one_add_abs_rpow`, and `orbitZetaSum_scale_of_mem` / unit-index scaling.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField TauCeti.GlobalNumberFields
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Absolute convergence of `orbitZetaSum k U L v₀ s` for `Re(2s + k) > 1`. -/
theorem summable_norm_orbitZetaSum {k : ℤ} {U : Subgroup (𝓞 F)ˣ} (hU : U.FiniteIndex)
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v₀ : F)
    {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    letI : MulAction U F := diagUnitActionF U
    open Classical in
    Summable fun q : Quotient (MulAction.orbitRel U F) ↦
      if Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then
        ‖∏ w : InfinitePlace F,
          (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
            ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖
      else 0 := by
  let _ : MulAction U F := diagUnitActionF U; classical
  have := hUk
  obtain ⟨I₁, hI₁⟩ := exists_unit_ideal_containing_coset L v₀
  let δ : ℝ := (FractionalIdeal.absNorm (I₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hI_pos : 0 < δ := Rat.cast_pos.mpr
    (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero I₁))))
  obtain ⟨c, _, hc, _, hbal⟩ := exists_subgroup_unit_balance hU
  let δ' : ℝ := c * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ))
  have hδ'pos : 0 < δ' := mul_pos hc (Real.rpow_pos_of_pos hI_pos _)
  let σ : ℝ := 2 * s.re + (k : ℝ)
  let K : ℝ := (δ'⁻¹ + 1) ^ σ
  let M : ℝ := K ^ Fintype.card (InfinitePlace F)
  let G : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F) → ℝ :=
    fun u ↦ M * ∏ w : InfinitePlace F, (1 + |realEmb w u.1|) ^ (-σ)
  have hG : Summable G := (summable_prod_inv_one_add_abs_rpow I₁ hs).mul_left M
  have hstep : ∀ q : Quotient (MulAction.orbitRel U F),
      (Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)) →
      ∃ p' : ↥(I₁ : FractionalIdeal (𝓞 F)⁰ F),
        (⟦p'.1⟧ : Quotient (MulAction.orbitRel U F)) = q ∧
        ‖∏ w : InfinitePlace F,
          (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
            ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ ≤ G p' := by
    intro q ⟨hp0, hpL⟩
    let p := Quotient.out q
    obtain ⟨ε, hεU, hεbal⟩ := hbal p hp0
    let p' : F := ((ε : 𝓞 F) : F) * p
    have hp'I : p' ∈ (I₁ : FractionalIdeal (𝓞 F)⁰ F) := by
      simpa [p', Algebra.smul_def] using
        ((I₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (ε : 𝓞 F) (hI₁ p hpL)
    have hp'0 : p' ≠ 0 := mul_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero) hp0
    refine ⟨⟨p', hp'I⟩, (Quotient.out_eq q ▸ Quotient.sound ⟨⟨ε, hεU⟩, rfl⟩), ?_⟩
    have hδ_lb : δ ≤ |(Algebra.norm ℚ p : ℝ)| := by
      have hnorm_eq : |(Algebra.norm ℚ p' : ℝ)| = |(Algebra.norm ℚ p : ℝ)| := by
        rw [← prod_abs_realEmb p', ← prod_abs_realEmb p]
        simp_rw [p', map_mul, abs_mul, Finset.prod_mul_distrib, prod_abs_unit ε, one_mul]
      exact hnorm_eq ▸ absNorm_le_norm_of_mem_ideal hp'I hp'0
    have hp'lb : ∀ w : InfinitePlace F, δ' ≤ |realEmb w p'| := fun w ↦
      calc δ' = c * δ ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) := rfl
        _ ≤ c * |(Algebra.norm ℚ p : ℝ)| ^ (1 / (Fintype.card (InfinitePlace F) : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hI_pos.le hδ_lb (by positivity)) hc.le
        _ ≤ |realEmb w p'| := (hεbal w).1
    have hnorm_p : ‖∏ w : InfinitePlace F, (realEmb w p : ℂ) ^ (-k) *
          ((|realEmb w p| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ =
        ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ) := by
      rw [norm_prod]
      have h1 : ∏ w : InfinitePlace F, ‖(realEmb w p : ℂ) ^ (-k) *
            ((|realEmb w p| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)‖ =
          ∏ w : InfinitePlace F, |realEmb w p| ^ (-σ) := Finset.prod_congr rfl fun w _ ↦ by
        simpa [Complex.norm_real, Real.norm_eq_abs, σ] using
          norm_eisTerm_factor_eq (k := k) (s := s) (Complex.ofReal_ne_zero.mpr ((map_ne_zero _).mpr hp0))
      have h2 : ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ) =
          ∏ w : InfinitePlace F, |realEmb w p| ^ (-σ) := by
        simp_rw [p', map_mul, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
          Finset.prod_mul_distrib, prod_rpow_eq Finset.univ _ (fun _ _ ↦ abs_nonneg _) (-σ),
          prod_abs_unit ε, Real.one_rpow, one_mul]
      rw [h1, h2]
    rw [hnorm_p]
    calc ∏ w : InfinitePlace F, |realEmb w p'| ^ (-σ)
        ≤ ∏ w : InfinitePlace F, (K * (1 + |realEmb w p'|) ^ (-σ)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun w _ ↦ by
            have hδ1 : 1 ≤ δ'⁻¹ * |realEmb w p'| := by
              rw [inv_mul_eq_div, le_div_iff₀ hδ'pos, one_mul]; exact hp'lb w
            have hr := Real.rpow_le_rpow_of_nonpos (by positivity)
              (show 1 + |realEmb w p'| ≤ (δ'⁻¹ + 1) * |realEmb w p'| by linarith)
              (by dsimp [σ]; linarith : -σ ≤ 0)
            rw [Real.mul_rpow (by positivity) (abs_nonneg _)] at hr
            calc |realEmb w p'| ^ (-σ) = K * ((δ'⁻¹ + 1) ^ (-σ) * |realEmb w p'| ^ (-σ)) := by
                  dsimp only [K]; rw [← mul_assoc, ← Real.rpow_add (by positivity),
                    add_neg_cancel, Real.rpow_zero, one_mul]
              _ ≤ K * (1 + |realEmb w p'|) ^ (-σ) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = G ⟨p', hp'I⟩ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  let S := {q : Quotient (MulAction.orbitRel U F) |
    Quotient.out q ≠ 0 ∧ Quotient.out q - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F)}
  let f₀ : Quotient (MulAction.orbitRel U F) → ℂ := fun q ↦
    ∏ w : InfinitePlace F, (realEmb w (Quotient.out q) : ℂ) ^ (-k) *
      ((|realEmb w (Quotient.out q)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)
  choose rep hrep_orb hrep_le using fun q : S ↦ hstep q.1 q.2
  have hS : Summable (fun q : S ↦ ‖f₀ q.1‖) :=
    (hG.comp_injective fun q₁ q₂ heq ↦ Subtype.ext (by rw [← hrep_orb q₁, ← hrep_orb q₂, heq])).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hrep_le
  exact ((summable_subtype_iff_indicator (f := fun q ↦ ‖f₀ q‖) (s := S)).mp hS).congr fun q ↦ by
    by_cases hq : q ∈ S
    · rw [Set.indicator_of_mem hq]; dsimp only [f₀]; split_ifs with h1
      · rfl
      · exact absurd hq h1
    · rw [Set.indicator_of_notMem hq]; split_ifs with h1
      · exact absurd h1 hq
      · simp

private def orbitZetaTerm (k : ℤ) (L : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (v₀ : F) (s : ℂ) (x : F) : ℂ :=
  open Classical in
  if x ≠ 0 ∧ x - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) then
    ∏ w : InfinitePlace F,
      (realEmb w x : ℂ) ^ (-k) * ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)
  else 0

private lemma orbitZetaTerm_unit_smul {k : ℤ} {U : Subgroup (𝓞 F)ˣ}
    (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {v₀ : F}
    (hUL : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F))
    (s : ℂ) {ε : (𝓞 F)ˣ} (hε : ε ∈ U) (x : F) :
    orbitZetaTerm k L v₀ s (((ε : 𝓞 F) : F) * x) = orbitZetaTerm k L v₀ s x := by
  classical
  have hε0 : ((ε : 𝓞 F) : F) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ε.ne_zero
  have hmem_fwd : ∀ (η : (𝓞 F)ˣ), η ∈ U → ∀ (y : F),
      y - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) →
      ((η : 𝓞 F) : F) * y - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := fun η hη y hy ↦ by
    have hadd := ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
      (by simpa [Algebra.smul_def] using
        ((L : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (η : 𝓞 F) hy) (hUL _ hη)
    rwa [show ((η : 𝓞 F) : F) * (y - v₀) + (((η : 𝓞 F) : F) - 1) * v₀ =
      ((η : 𝓞 F) : F) * y - v₀ by ring] at hadd
  have hmem_iff : ((ε : 𝓞 F) : F) * x - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) ↔
      x - v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F) := by
    refine ⟨fun h ↦ ?_, hmem_fwd ε hε x⟩
    have h2 := hmem_fwd ε⁻¹ (U.inv_mem hε) _ h
    have hinv : (((ε⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((ε : 𝓞 F) : F) = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    rwa [← mul_assoc, hinv, one_mul] at h2
  dsimp only [orbitZetaTerm]
  simp only [mul_ne_zero_iff, hε0, ne_eq, not_false_eq_true, true_and, hmem_iff]
  split_ifs with hcond
  · have hprod_k : ∏ w : InfinitePlace F, (realEmb w ((ε : 𝓞 F) : F) : ℂ) ^ (-k) = 1 := by
      let powHom : ℂ →* ℂ :=
        { toFun := (· ^ (-k)), map_one' := one_zpow _, map_mul' := fun a b ↦ mul_zpow a b (-k) }
      change ∏ w : InfinitePlace F, powHom (realEmb w ((ε : 𝓞 F) : F) : ℂ) = 1
      rw [← map_prod powHom (fun w : InfinitePlace F ↦ (realEmb w ((ε : 𝓞 F) : F) : ℂ)) Finset.univ]
      change (∏ w : InfinitePlace F, (realEmb w ((ε : 𝓞 F) : F) : ℂ)) ^ (-k) = 1
      rw [← Complex.ofReal_prod, prod_realEmb_eq_norm, zpow_neg, inv_eq_one]
      exact_mod_cast hUk ε hε
    have hprod_s : ∏ w : InfinitePlace F,
        ((realEmb w ((ε : 𝓞 F) : F) ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) = 1 := by
      rw [prod_ofReal_cpow Finset.univ _ (fun _ _ ↦ sq_nonneg _), Finset.prod_pow,
        prod_realEmb_eq_norm]
      rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h1 | h1 <;>
        simp [← Algebra.coe_norm_int (K := F) (ε : 𝓞 F), h1]
    have hterm : ∀ w : InfinitePlace F,
        (realEmb w (((ε : 𝓞 F) : F) * x) : ℂ) ^ (-k) *
          ((|realEmb w (((ε : 𝓞 F) : F) * x)| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s) =
        ((realEmb w ((ε : 𝓞 F) : F) : ℂ) ^ (-k) *
          ((realEmb w ((ε : 𝓞 F) : F) ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) *
        ((realEmb w x : ℂ) ^ (-k) * ((|realEmb w x| ^ (2 : ℕ) : ℝ) : ℂ) ^ (-s)) := fun w ↦ by
      rw [map_mul, Complex.ofReal_mul, mul_zpow, abs_mul, mul_pow, sq_abs,
        Complex.ofReal_mul, Complex.ofReal_mul_cpow (sq_nonneg _)]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, hprod_k, hprod_s, mul_one, one_mul]
  · rfl

/-- Passage from a subgroup `U' ≤ U` of finite index to `U` multiplies `orbitZetaSum` by
`[U : U']` when `v₀ + L` is `U`-invariant. -/
theorem orbitZetaSum_subgroup_index {k : ℤ} {U' U : Subgroup (𝓞 F)ˣ} (hle : U' ≤ U)
    (hU' : U'.FiniteIndex) (hUk : ∀ ε ∈ U, (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1)
    {L : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {v₀ : F}
    (hUL : ∀ ε ∈ U, (((ε : 𝓞 F) : F) - 1) * v₀ ∈ (L : FractionalIdeal (𝓞 F)⁰ F))
    {s : ℂ} (hs : 1 < 2 * s.re + (k : ℝ)) :
    orbitZetaSum k U' L v₀ s =
      ((U'.subgroupOf U).index : ℂ) * orbitZetaSum k U L v₀ s := by
  let _ : MulAction U' F := diagUnitActionF U'
  let _ : MulAction U F := diagUnitActionF U
  classical
  let Q' := Quotient (MulAction.orbitRel U' F)
  let Q := Quotient (MulAction.orbitRel U F)
  let g : F → ℂ := orbitZetaTerm k L v₀ s
  have hg_inv : ∀ ε ∈ U, ∀ x : F, g (((ε : 𝓞 F) : F) * x) = g x :=
    fun ε hε x ↦ orbitZetaTerm_unit_smul hUk hUL s hε x
  let π : Q' → Q := Quotient.map id fun x₁ x₂ h ↦ by
    obtain ⟨ε, hε⟩ := h; exact ⟨⟨ε.1, hle ε.2⟩, hε⟩
  have hπ_mk : ∀ x : F, π (⟦x⟧ : Q') = (⟦x⟧ : Q) := fun _ ↦ rfl
  have hU : U.FiniteIndex := Subgroup.finiteIndex_of_le hle
  have hUk' : ∀ ε ∈ U', (Algebra.norm ℚ ((ε : 𝓞 F) : F)) ^ k = 1 := fun ε hε ↦ hUk ε (hle hε)
  have hsum' : Summable fun q' : Q' ↦ g (Quotient.out q') :=
    ((summable_norm_orbitZetaSum hU' hUk' L v₀ hs).congr fun q' ↦ by
      dsimp only [g, orbitZetaTerm]; split_ifs <;> simp).of_norm
  have hsum : Summable fun q : Q ↦ g (Quotient.out q) :=
    ((summable_norm_orbitZetaSum hU hUk L v₀ hs).congr fun q ↦ by
      dsimp only [g, orbitZetaTerm]; split_ifs <;> simp).of_norm
  have hfib_sum : Summable fun p : (q : Q) × {q' : Q' // π q' = q} ↦ g (Quotient.out p.2.1) :=
    hsum'.comp_injective (Equiv.sigmaFiberEquiv π).injective
  have hU_sub_fin : Finite (U ⧸ U'.subgroupOf U) := by
    have : Finite ((𝓞 F)ˣ ⧸ U') := @Subgroup.finite_quotient_of_finiteIndex _ _ U' hU'
    refine Finite.of_injective
      (fun q : U ⧸ U'.subgroupOf U ↦ (QuotientGroup.mk (Quotient.out q).1 : (𝓞 F)ˣ ⧸ U'))
      fun q₁ q₂ hq ↦ ?_
    rw [QuotientGroup.eq] at hq
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, QuotientGroup.eq]
    exact hq
  let _ : Fintype (U ⧸ U'.subgroupOf U) := Fintype.ofFinite _
  have hfib_eval : ∀ q : Q, (∑' q' : {q' : Q' // π q' = q}, g (Quotient.out q'.1)) =
      ((U'.subgroupOf U).index : ℂ) * g (Quotient.out q) := fun q ↦ by
    by_cases hq0 : Quotient.out q = 0
    · have hg0 : g (Quotient.out q) = 0 := by simp [g, orbitZetaTerm, hq0]
      have hfib0 : ∀ q' : {q' : Q' // π q' = q}, g (Quotient.out q'.1) = 0 := fun q' ↦ by
        have hπq' : (⟦Quotient.out q'.1⟧ : Q) = (⟦0⟧ : Q) := by
          rw [← hπ_mk, Quotient.out_eq, q'.2, ← Quotient.out_eq q, hq0]
        obtain ⟨ε, hε⟩ := Quotient.exact hπq'
        have hq'0 : Quotient.out q'.1 = 0 := by
          change ((ε.1 : 𝓞 F) : F) * 0 = Quotient.out q'.1 at hε
          simpa using hε.symm
        simp [g, orbitZetaTerm, hq'0]
      simp [hg0, hfib0]
    · have hterm_eq : ∀ q' : {q' : Q' // π q' = q}, g (Quotient.out q'.1) = g (Quotient.out q) := fun q' ↦ by
        have hπq' : (⟦Quotient.out q'.1⟧ : Q) = (⟦Quotient.out q⟧ : Q) := by
          rw [← hπ_mk, Quotient.out_eq, q'.2, Quotient.out_eq]
        obtain ⟨ε, hε⟩ := Quotient.exact hπq'
        change ((ε.1 : 𝓞 F) : F) * Quotient.out q = Quotient.out q'.1 at hε
        rw [← hε, hg_inv ε.1 ε.2]
      let fibRep : {q' : Q' // π q' = q} → U := fun q' ↦
        (Quotient.exact (show (⟦Quotient.out q'.1⟧ : Q) = (⟦Quotient.out q⟧ : Q) by
          rw [← hπ_mk, Quotient.out_eq, q'.2, Quotient.out_eq])).choose
      have hfibRep : ∀ q' : {q' : Q' // π q' = q},
          (((fibRep q').1 : 𝓞 F) : F) * Quotient.out q = Quotient.out q'.1 := fun q' ↦
        (Quotient.exact (show (⟦Quotient.out q'.1⟧ : Q) = (⟦Quotient.out q⟧ : Q) by
          rw [← hπ_mk, Quotient.out_eq, q'.2, Quotient.out_eq])).choose_spec
      let toFib : (U ⧸ U'.subgroupOf U) → {q' : Q' // π q' = q} := fun uq ↦
        ⟨(⟦(((Quotient.out uq : U).1 : 𝓞 F) : F) * Quotient.out q⟧ : Q'), by
          rw [hπ_mk]
          exact (Quotient.sound (show (MulAction.orbitRel U F).r _ _ from
            ⟨(Quotient.out uq : U), rfl⟩)).trans (Quotient.out_eq q)⟩
      let e_fib : (U ⧸ U'.subgroupOf U) ≃ {q' : Q' // π q' = q} :=
        { toFun := toFib
          invFun := fun q' ↦ QuotientGroup.mk (fibRep q')
          left_inv := fun uq ↦ by
            let u : U := (Quotient.out uq : U)
            let ε : U := fibRep (toFib uq)
            have hε : ((ε.1 : 𝓞 F) : F) * Quotient.out q = Quotient.out (toFib uq).1 :=
              hfibRep (toFib uq)
            obtain ⟨η, hη⟩ := Quotient.exact (Quotient.out_eq (toFib uq).1)
            change ((η.1 : 𝓞 F) : F) * (((u.1 : 𝓞 F) : F) * Quotient.out q) =
              Quotient.out (toFib uq).1 at hη
            have hmul : ((η.1 : 𝓞 F) : F) * ((u.1 : 𝓞 F) : F) = ((ε.1 : 𝓞 F) : F) := by
              apply mul_right_cancel₀ hq0
              rw [mul_assoc, hη, hε]
            change QuotientGroup.mk ε = uq
            rw [← Quotient.out_eq uq, QuotientGroup.eq]
            change (ε⁻¹ * u : U) ∈ U'.subgroupOf U
            rw [Subgroup.mem_subgroupOf]
            have hu_eq : ε⁻¹.1 * u.1 = (η⁻¹).1 := by
              ext1; apply IsFractionRing.injective (𝓞 F) F
              have hη' : ((η.1 : 𝓞 F) : F) * (((η⁻¹).1 : 𝓞 F) : F) = 1 := by
                rw [← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel]; simp
              have hinv_e : ((ε⁻¹.1 : 𝓞 F) : F) * ((ε.1 : 𝓞 F) : F) = 1 := by
                rw [← map_mul, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel]; simp
              rw [Units.val_mul, map_mul]
              linear_combination
                ((ε⁻¹.1 : 𝓞 F) : F) * (((η⁻¹).1 : 𝓞 F) : F) * hmul -
                ((ε⁻¹.1 : 𝓞 F) : F) * ((u.1 : 𝓞 F) : F) * hη' +
                (((η⁻¹).1 : 𝓞 F) : F) * hinv_e
            rw [Subgroup.coe_mul, hu_eq]; exact (η⁻¹).2
          right_inv := fun q' ↦ Subtype.ext <| by
            let ε : U := fibRep q'
            have hε : ((ε.1 : 𝓞 F) : F) * Quotient.out q = Quotient.out q'.1 := hfibRep q'
            let uq : U ⧸ U'.subgroupOf U := QuotientGroup.mk ε
            obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul (U'.subgroupOf U) ε
            have h1 : (Quotient.out uq : U) = (δ : U) * ε := by rw [hδ, mul_comm]
            have hmul : (((Quotient.out uq : U).1 : 𝓞 F) : F) * Quotient.out q =
                (((δ : U).1 : 𝓞 F) : F) * Quotient.out q'.1 := by
              rw [h1]; push_cast; rw [mul_assoc, hε]
            change (toFib uq).1 = q'.1
            dsimp only [toFib]
            rw [hmul]
            exact (Quotient.sound (show (MulAction.orbitRel U' F).r _ _ from
              ⟨⟨(δ : U).1, δ.2⟩, rfl⟩)).trans (Quotient.out_eq q'.1) }
      simp_rw [hterm_eq]
      rw [← e_fib.tsum_eq, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Fintype.card_eq_nat_card, ← Subgroup.index_eq_card]
  calc orbitZetaSum k U' L v₀ s
      = ∑' q' : Q', g (Quotient.out q') := rfl
    _ = ∑' p : (q : Q) × {q' : Q' // π q' = q}, g (Quotient.out p.2.1) :=
        ((Equiv.sigmaFiberEquiv π).tsum_eq (fun q' ↦ g (Quotient.out q'))).symm
    _ = ∑' q : Q, ∑' q' : {q' : Q' // π q' = q}, g (Quotient.out q'.1) :=
        hfib_sum.tsum_sigma' fun q ↦ hsum'.subtype _
    _ = ∑' q : Q, ((U'.subgroupOf U).index : ℂ) * g (Quotient.out q) :=
        tsum_congr hfib_eval
    _ = ((U'.subgroupOf U).index : ℂ) * orbitZetaSum k U L v₀ s :=
        hsum.tsum_mul_left _

end Lib.HilbertModularForms
