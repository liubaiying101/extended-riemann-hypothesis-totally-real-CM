module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CuspAdelicCong
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.GammaPartialEisVert
import Lib.Adelic.Adeles.Basic
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cusp-separating `Gamma P 𝔫 c₀`-modular forms from partial Eisenstein series

For any two cusps `g₁, g₂ ∈ GL₂⁺(F)` representing distinct adelic cusps in `AdelicCusp F 𝔫`,
and any positive even base weight `2 * w₀`, constructs `d > 0` and forms
`F₁, F₀ ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) (d * (2 * w₀))` whose vertical-ray limits at
`g₁` and `g₂` satisfy `L₀₁ ≠ 0`, `L₀₂ ≠ 0`, and `L₁₁ / L₀₁ ≠ L₁₂ / L₀₂`.
-/

@[expose] public section
noncomputable section

open Complex Filter IsDedekindDomain NumberField UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CuspSepPartialEis

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- At its own cusp `g₁`, `|N(det g₁)|^m * gammaCuspLim ≥ 1`. -/
lemma self_gammaCuspLim_ge_one (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) {m : ℕ} (hm : 2 ≤ m) :
    1 ≤ |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₁) m := by
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  classical
  let r₀ : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀ := QuotientGroup.mk 1
  have hr₀_mem : (Quotient.out r₀).1 ∈ GammaPrincipal P 𝔫 c₀ := by
    have h := (QuotientGroup.leftRel_apply (s := gammaPrincipalInGamma P 𝔫 c₀)).mp
      (Quotient.exact (s := QuotientGroup.leftRel _) (Quotient.out_eq r₀))
    simpa [r₀] using (GammaPrincipal P 𝔫 c₀).inv_mem h
  let q₀ : Quotient (MulAction.orbitRel (eisUnits 𝔫 4) F) := ⟦(g₁.det : F)⟧
  obtain ⟨ε, hε⟩ := Quotient.exact (Quotient.out_eq q₀)
  have hq₀_out : Quotient.out q₀ = ((ε.1 : 𝓞 F) : F) * (g₁.det : F) := hε.symm
  have hq₀_ne : Quotient.out q₀ ≠ 0 := by
    rw [hq₀_out]
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap (𝓞 F) F) (IsFractionRing.injective (𝓞 F) F)).mpr ε.1.ne_zero)
      g₁.det.ne_zero
  have hq₀_norm : |(Algebra.norm ℚ (Quotient.out q₀) : ℝ)| = |(Algebra.norm ℚ (g₁.det : F) : ℝ)| := by
    rw [hq₀_out, map_mul, Rat.cast_mul, abs_mul]
    rcases Int.isUnit_iff.mp (ε.1.isUnit.map (Algebra.norm ℤ)) with h | h <;>
      simp [← Algebra.coe_norm_int (K := F) (ε.1 : 𝓞 F), h]
  have hq₀_cos : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
      (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
      (mulRow (Quotient.out r₀).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).1
      (mulRow (Quotient.out r₀).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).2
      (mulRow g₁⁻¹ (0, Quotient.out q₀)) := by
    have hdiff := mulRow_sub_mem_of_mem_gammaPrincipal (𝔟 := cuspB P ⟨g₁, hg₁, c₀⟩) hr₀_mem
      (row_g_mem_cuspB hg₁).1 (row_g_mem_cuspB hg₁).2
    have hU := unit_sub_one_mul_mem (P := P) (𝔫 := 𝔫) (c₀ := c₀)
      (row_g_mem_cuspB (P := P) (c₀ := c₀) hg₁).1 (row_g_mem_cuspB (P := P) (c₀ := c₀) hg₁).2
    rw [mulRow_inv_zero, hq₀_out, mul_div_cancel_right₀ _ g₁.det.ne_zero]
    refine ⟨?_, ?_⟩
    · rw [show ((ε.1 : 𝓞 F) : F) * -(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 - _ =
          (((ε.1 : 𝓞 F) : F) - 1) * -(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 -
            ((mulRow (Quotient.out r₀).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0,
              (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).1 - -(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0) by ring]
      exact Submodule.sub_mem _ (hU.1 ε.1 ε.2) hdiff.1
    · rw [show ((ε.1 : 𝓞 F) : F) * (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 - _ =
          (((ε.1 : 𝓞 F) : F) - 1) * (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 -
            ((mulRow (Quotient.out r₀).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0,
              (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).2 - (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0) by ring]
      exact Submodule.sub_mem _ (hU.2 ε.1 ε.2) hdiff.2
  have hsum_r₀ := (tendsto_slash_partialEis_vert P 𝔫 c₀ hg₁ hg₁ (Quotient.out r₀).2 hm).1
  have hterm_ge : |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ (-((2 * m : ℕ) : ℤ)) ≤
      ∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₁) (Quotient.out r₀).1 m q := by
    have hle := hsum_r₀.le_tsum q₀ fun q _ ↦ cuspLimTerm_nonneg P 𝔫 c₀ hg₁ (Quotient.out r₀).1 m q
    simpa [cuspLimTerm, hq₀_ne, hq₀_cos, hq₀_norm] using hle
  have hsum_ge : |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ (-((2 * m : ℕ) : ℤ)) ≤
      ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
        ∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₁) (Quotient.out r).1 m q :=
    hterm_ge.trans (Finset.single_le_sum (fun r _ ↦ tsum_nonneg fun q ↦
      cuspLimTerm_nonneg P 𝔫 c₀ hg₁ (Quotient.out r).1 m q) (Finset.mem_univ r₀))
  have hdet_pos : 0 < |(Algebra.norm ℚ (g₁.det : F) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₁.det.ne_zero)
  calc (1 : ℝ) = |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m *
          (|(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m *
            |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ (-((2 * m : ℕ) : ℤ))) := by
        rw [zpow_neg, zpow_natCast, two_mul, pow_add, ← mul_assoc, ← pow_add, ← two_mul,
          mul_inv_cancel₀ (pow_ne_zero _ hdet_pos.ne')]
    _ ≤ |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₁) m := by
        rw [gammaCuspLim]; gcongr

/-- At any cusp `g₂` with a distinct adelic cusp class from `g₁`, the normalized limit decays
exponentially as `2^{-(2m - 4)}` times the `m = 2` constant. -/
lemma other_gammaCuspLim_le (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    (hne : mkAdelicCusp 𝔫 (diagEmb g₁⁻¹ * componentRep P c₀) ≠
      mkAdelicCusp 𝔫 (diagEmb g₂⁻¹ * componentRep P c₀))
    {m : ℕ} (hm : 2 ≤ m) :
    let N₁ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
    let N₂ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
    |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * (N₁ / N₂) ^ (2 * m) *
      gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m ≤
    ((2 : ℝ) ^ (-(2 * m - 4 : ℤ))) *
      (|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ 2 * (N₁ / N₂) ^ 4 *
        gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) 2) := by
  let _ : MulAction (eisUnits 𝔫 4) F := diagUnitActionF (eisUnits 𝔫 4)
  classical
  let N₁ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  let N₂ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hN1 : 0 < N₁ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _))))
  have hN2 : 0 < N₂ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _))))
  have hΔ2 : 0 < |(Algebra.norm ℚ (g₂.det : F) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₂.det.ne_zero)
  -- For every nonzero term `(r, q)`, `N(lam * 𝔟₂ * 𝔟₁⁻¹) ≥ 2`.
  have hterm_le (r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀)
      (q : Quotient (MulAction.orbitRel (eisUnits 𝔫 4) F)) :
      |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ (2 * m) * (N₁ / N₂) ^ (2 * m) *
          cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 m q ≤
        ((2 : ℝ) ^ (-(2 * m - 4 : ℤ))) *
          (|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ 4 * (N₁ / N₂) ^ 4 *
            cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 2 q) := by
    dsimp only [cuspLimTerm]; split_ifs with hq
    · let lam : F := Quotient.out q / (g₂.det : F)
      have hlam0 : lam ≠ 0 := div_ne_zero hq.1 g₂.det.ne_zero
      have hrow : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
          (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
          (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).1
          (mulRow (Quotient.out r).1 (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0, (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)).2
          (lam * -(g₂ : Matrix (Fin 2) (Fin 2) F) 1 0, lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0) := by
        simpa [mulRow_inv_zero, lam] using hq.2
      -- `lam * 𝔟₂ ≤ 𝔟₁` because `lam * x₂ ∈ 𝔟₁` and `lam * y₂ ∈ periodIdeal⁻¹ * 𝔟₁`.
      have hle_b : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam *
          (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) ≤
          (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
        have hpγ := mulRow_mem_of_mem_gamma (Quotient.out r).2 (row_g_mem_cuspB hg₁).1 (row_g_mem_cuspB hg₁).2
        have hL1_le : (((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
            ((periodIdeal P c₀)⁻¹ * cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
          have := mul_le_mul_of_nonneg_left (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
            (FractionalIdeal.zero_le ((periodIdeal P c₀)⁻¹ * cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F))
          rw [mul_one] at this; convert this using 1; simp only [Units.val_mul, FractionalIdeal.coe_mk0]; ring
        have hL2_le : ((FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩ :
            (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) ≤
            (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
          have := mul_le_mul_of_nonneg_right (FractionalIdeal.coeIdeal_le_one (I := 𝔫.1))
            (FractionalIdeal.zero_le (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F))
          rwa [one_mul] at this
        have hx2 : lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0 ∈
            (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
          have h := Submodule.add_mem _ (hL2_le hrow.2) hpγ.2; simpa using h
        have hy2 : lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
            (((periodIdeal P c₀)⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) *
              (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := by
          have h := Submodule.add_mem _ (hL1_le hrow.1) hpγ.1
          have h' := Submodule.neg_mem _ h
          rw [sub_add_cancel, mul_neg, neg_neg] at h'
          exact h'
        change FractionalIdeal.spanSingleton (𝓞 F)⁰ lam *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((g₂ : Matrix (Fin 2) (Fin 2) F) 0 0) ⊔
            FractionalIdeal.spanSingleton (𝓞 F)⁰ ((g₂ : Matrix (Fin 2) (Fin 2) F) 1 0) *
              (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)) ≤ _
        rw [FractionalIdeal.sup_eq_add, mul_add, ← FractionalIdeal.sup_eq_add]
        refine sup_le ?_ ?_
        · rw [← map_mul, FractionalIdeal.spanSingleton_le_iff_mem]; exact hx2
        · rw [← mul_assoc, ← map_mul, FractionalIdeal.mul_le]; intro a ha b hb
          rw [FractionalIdeal.mem_spanSingleton] at ha; obtain ⟨s, rfl⟩ := ha
          rw [Algebra.smul_def, mul_assoc]; refine Submodule.smul_mem _ s ?_
          have hm := FractionalIdeal.mul_mem_mul hy2 hb
          rw [Units.val_inv_eq_inv_val, mul_right_comm, inv_mul_cancel₀ (Units.ne_zero _), one_mul] at hm
          exact hm
      have hne_b : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam *
          (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) ≠
          (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := fun heq ↦
        hne (adelicCusp_eq_of_row_congr hg₁ hg₂ (Quotient.out r).2 hlam0 heq hrow)
      have hle1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam *
          (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) *
          (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_right hle_b bot_le).trans_eq (mul_inv_cancel₀ (Units.ne_zero _))
      obtain ⟨J, hJ⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hle1
      have hJ_ne_bot : J ≠ ⊥ := fun hb ↦ by
        rw [hb, FractionalIdeal.coeIdeal_bot] at hJ
        exact mul_ne_zero (mul_ne_zero (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hlam0)
          (Units.ne_zero _)) (inv_ne_zero (Units.ne_zero _)) hJ.symm
      have hJ_ne_top : J ≠ ⊤ := fun ht ↦ hne_b <| by
        rw [ht, FractionalIdeal.coeIdeal_top] at hJ
        have := congrArg (· * (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F)) hJ.symm
        simpa only [mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one, one_mul] using this
      have hJ_ge2 : (2 : ℝ) ≤ (Ideal.absNorm J : ℝ) := by
        have hpos : 0 < Ideal.absNorm J := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hJ_ne_bot)
        have hne1 : Ideal.absNorm J ≠ 1 := fun h1 ↦ hJ_ne_top (Ideal.absNorm_eq_one_iff.mp h1)
        exact_mod_cast (show 2 ≤ Ideal.absNorm J by omega)
      have hnormJ : (Ideal.absNorm J : ℝ) = |(Algebra.norm ℚ (Quotient.out q) : ℝ)| /
          |(Algebra.norm ℚ (g₂.det : F) : ℝ)| * (N₂ / N₁) := by
        have h1 : FractionalIdeal.absNorm (↑J : FractionalIdeal (𝓞 F)⁰ F) =
            FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ lam *
              (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) *
              (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := congrArg _ hJ
        rw [FractionalIdeal.coeIdeal_absNorm, map_mul, map_mul, FractionalIdeal.absNorm_span_singleton,
          map_inv₀] at h1
        have h1R : (Ideal.absNorm J : ℝ) = |(Algebra.norm ℚ lam : ℝ)| * N₂ * N₁⁻¹ := by
          simpa [N₁, N₂] using congrArg ((↑) : ℚ → ℝ) h1
        have hlam_norm : Algebra.norm ℚ lam =
            Algebra.norm ℚ (Quotient.out q) / Algebra.norm ℚ (g₂.det : F) := by
          have hdn : Algebra.norm ℚ (g₂.det : F) ≠ 0 :=
            (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₂.det.ne_zero
          rw [eq_div_iff hdn, ← map_mul, div_mul_cancel₀ _ g₂.det.ne_zero]
        rw [h1R, hlam_norm, Rat.cast_div, abs_div]; ring
      have hpow_eq (n : ℕ) : |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ (2 * n) * (N₁ / N₂) ^ (2 * n) *
          |(Algebra.norm ℚ (Quotient.out q) : ℝ)| ^ (-((2 * n : ℕ) : ℤ)) =
          ((Ideal.absNorm J : ℝ) ^ (2 * n))⁻¹ := by
        rw [hnormJ, zpow_neg, zpow_natCast, mul_pow, div_pow, div_pow, div_pow]
        have hq_neR : |(Algebra.norm ℚ (Quotient.out q) : ℝ)| ≠ 0 :=
          abs_ne_zero.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr hq.1)
        field_simp [hΔ2.ne', hN1.ne', hN2.ne', hq_neR]
      rw [hpow_eq m, show (4 : ℕ) = 2 * 2 from rfl, hpow_eq 2]
      have h2eq : (2 : ℝ) ^ (-(2 * m - 4 : ℤ)) = ((2 : ℝ) ^ (2 * m - 4))⁻¹ := by
        rw [show (-(2 * m - 4 : ℤ)) = -((2 * m - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast]
      rw [h2eq, ← mul_inv]
      refine inv_anti₀ (mul_pos (pow_pos (by norm_num) _) (pow_pos (by linarith) _)) ?_
      rw [show (2 * m : ℕ) = (2 * m - 4) + (2 * 2) by omega, pow_add]
      rw [show (2 * m - 4 + 2 * 2 - 4 : ℕ) = 2 * m - 4 by omega]
      gcongr
    · simp
  calc |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * (N₁ / N₂) ^ (2 * m) *
          gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m
      = ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
          ∑' q, |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ (2 * m) * (N₁ / N₂) ^ (2 * m) *
            cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 m q := by
        have hmul : |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * (N₁ / N₂) ^ (2 * m) *
            gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m =
            (|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ (2 * m) * (N₁ / N₂) ^ (2 * m)) *
              ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
                ∑' q, cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 m q := by
          rw [gammaCuspLim, two_mul, pow_add]; ring
        rw [hmul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ (tsum_mul_left).symm
    _ ≤ ∑ r : Gamma P 𝔫 c₀ ⧸ gammaPrincipalInGamma P 𝔫 c₀,
          ∑' q, ((2 : ℝ) ^ (-(2 * m - 4 : ℤ))) *
            (|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ 4 * (N₁ / N₂) ^ 4 *
              cuspLimTerm P 𝔫 c₀ hg₁ (g₂ := g₂) (Quotient.out r).1 2 q) :=
        Finset.sum_le_sum fun r _ ↦ Summable.tsum_le_tsum (hterm_le r)
          ((tendsto_slash_partialEis_vert P 𝔫 c₀ hg₁ hg₂ (Quotient.out r).2 hm).1.mul_left _)
          (((tendsto_slash_partialEis_vert P 𝔫 c₀ hg₁ hg₂ (Quotient.out r).2 le_rfl).1.mul_left _).mul_left _)
    _ = ((2 : ℝ) ^ (-(2 * m - 4 : ℤ))) *
          (|(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ 2 * (N₁ / N₂) ^ 4 *
            gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) 2) := by
        simp_rw [tsum_mul_left, ← Finset.mul_sum, gammaCuspLim]
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add]; ring

/-- Existence of separating `Gamma P 𝔫 c₀`-modular forms of weight `d * (2 * w₀)` for any two
distinct adelic cusps `g₁, g₂ ∈ GL₂⁺(F)`. -/
theorem exists_separating_gamma_forms (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    (hne : mkAdelicCusp 𝔫 (diagEmb g₁⁻¹ * componentRep P c₀) ≠
      mkAdelicCusp 𝔫 (diagEmb g₂⁻¹ * componentRep P c₀))
    {w₀ : ℕ} (hw₀ : 0 < w₀) :
    ∃ (d : ℕ) (F₁ F₀ : ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((d * (2 * w₀) : ℕ) : ℤ))
      (L₁₁ L₀₁ L₁₂ L₀₂ : ℂ),
      0 < d ∧
      Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₁ F₁.1 (vertRay n)) atTop (𝓝 L₁₁) ∧
      Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₁ F₀.1 (vertRay n)) atTop (𝓝 L₀₁) ∧
      Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₂ F₁.1 (vertRay n)) atTop (𝓝 L₁₂) ∧
      Tendsto (fun n ↦ slash ((d * (2 * w₀) : ℕ) : ℤ) g₂ F₀.1 (vertRay n)) atTop (𝓝 L₀₂) ∧
      L₀₁ ≠ 0 ∧ L₀₂ ≠ 0 ∧ L₁₁ / L₀₁ ≠ L₁₂ / L₀₂ := by
  let N₁ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  let N₂ : ℝ := (FractionalIdeal.absNorm (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) : ℚ)
  have hN1 : 0 < N₁ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _))))
  have hN2 : 0 < N₂ := Rat.cast_pos.mpr (lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
    (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _))))
  have hΔ1 : 0 < |(Algebra.norm ℚ (g₁.det : F) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₁.det.ne_zero)
  have hΔ2 : 0 < |(Algebra.norm ℚ (g₂.det : F) : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast (Algebra.norm_eq_zero_iff (R := ℚ)).not.mpr g₂.det.ne_zero)
  let C12 : ℝ := |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ 2 * (N₁ / N₂) ^ 4 * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) 2
  let C21 : ℝ := |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ 2 * (N₂ / N₁) ^ 4 * gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₁) 2
  have hC12 : 0 ≤ C12 := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₁ 2)
  have hC21 : 0 ≤ C21 := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₂ 2)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (C12 + C21 + 1))
  let d : ℕ := max 2 (N + 4)
  have hd_pos : 0 < d := by omega
  let m : ℕ := d * w₀
  have hm2 : 2 ≤ m := (le_max_left 2 (N + 4)).trans (Nat.le_mul_of_pos_right d hw₀)
  have h2m_gt : (4 * (C12 + C21 + 1)) < (2 : ℝ) ^ (2 * m - 4) := by
    have hd_ge : N + 4 ≤ d := le_max_right _ _
    have hm_ge : d ≤ m := Nat.le_mul_of_pos_right d hw₀
    have hge : N < 2 ^ (2 * m - 4) := lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
    exact hN.trans (by exact_mod_cast hge)
  have hdecay : (2 : ℝ) ^ (-(2 * m - 4 : ℤ)) * (C12 + C21 + 1) < 1 / 4 := by
    rw [show (-(2 * m - 4 : ℤ)) = -((2 * m - 4 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast,
      inv_mul_lt_iff₀ (pow_pos (by norm_num) _)]
    linarith
  have hwt_eq : ((d * (2 * w₀) : ℕ) : ℤ) = ((2 * m : ℕ) : ℤ) := by
    exact_mod_cast (show d * (2 * w₀) = 2 * m by dsimp [m]; ring)
  let F₁ : ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((d * (2 * w₀) : ℕ) : ℤ) :=
    ⟨((N₁ ^ (2 * m) : ℝ) : ℂ) • gammaPartialEis P 𝔫 c₀ hg₁ m, by
      rw [hwt_eq]
      exact (ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((2 * m : ℕ) : ℤ)).smul_mem _
        (gammaPartialEis_mem hF P 𝔫 c₀ hg₁ hm2)⟩
  let F₂ : ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((d * (2 * w₀) : ℕ) : ℤ) :=
    ⟨((N₂ ^ (2 * m) : ℝ) : ℂ) • gammaPartialEis P 𝔫 c₀ hg₂ m, by
      rw [hwt_eq]
      exact (ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((2 * m : ℕ) : ℤ)).smul_mem _
        (gammaPartialEis_mem hF P 𝔫 c₀ hg₂ hm2)⟩
  let F₀ : ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((d * (2 * w₀) : ℕ) : ℤ) := F₁ + F₂
  let a₁ : ℝ := N₁ ^ (2 * m) * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₁) m
  let b₁ : ℝ := N₂ ^ (2 * m) * gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₁) m
  let a₂ : ℝ := N₁ ^ (2 * m) * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m
  let b₂ : ℝ := N₂ ^ (2 * m) * gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₂) m
  refine ⟨d, F₁, F₀, (a₁ : ℂ), ((a₁ + b₁ : ℝ) : ℂ), (a₂ : ℂ), ((a₂ + b₂ : ℝ) : ℂ), hd_pos,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert ((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₁ hg₁ hm2).const_mul ((N₁ ^ (2 * m) : ℝ) : ℂ)) using 1
    · ext n; simp only [F₁, hwt_eq, slash, Pi.smul_apply, smul_eq_mul]; ring
    · simp [a₁]
  · convert (((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₁ hg₁ hm2).const_mul ((N₁ ^ (2 * m) : ℝ) : ℂ)).add
        ((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₂ hg₁ hm2).const_mul ((N₂ ^ (2 * m) : ℝ) : ℂ))) using 1
    · ext n; simp only [F₀, F₁, F₂, hwt_eq, slash, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp [a₁, b₁]
  · convert ((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₁ hg₂ hm2).const_mul ((N₁ ^ (2 * m) : ℝ) : ℂ)) using 1
    · ext n; simp only [F₁, hwt_eq, slash, Pi.smul_apply, smul_eq_mul]; ring
    · simp [a₂]
  · convert (((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₁ hg₂ hm2).const_mul ((N₁ ^ (2 * m) : ℝ) : ℂ)).add
        ((tendsto_slash_gammaPartialEis_vert P 𝔫 c₀ hg₂ hg₂ hm2).const_mul ((N₂ ^ (2 * m) : ℝ) : ℂ))) using 1
    · ext n; simp only [F₀, F₁, F₂, hwt_eq, slash, Submodule.coe_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp [a₂, b₂]
  · have ha₁_pos : 0 < a₁ := by
      have h1 := self_gammaCuspLim_ge_one P 𝔫 c₀ hg₁ hm2
      have hlim_pos : 0 < gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₁) m := by nlinarith [pow_pos hΔ1 m]
      exact mul_pos (pow_pos hN1 _) hlim_pos
    have hb₁_nn : 0 ≤ b₁ := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₂ m)
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · have hb₂_pos : 0 < b₂ := by
      have h1 := self_gammaCuspLim_ge_one P 𝔫 c₀ hg₂ hm2
      have hlim_pos : 0 < gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₂) m := by nlinarith [pow_pos hΔ2 m]
      exact mul_pos (pow_pos hN2 _) hlim_pos
    have ha₂_nn : 0 ≤ a₂ := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₁ m)
    exact Complex.ofReal_ne_zero.mpr (by linarith)
  · intro heq
    have hR : a₁ / (a₁ + b₁) = a₂ / (a₂ + b₂) := by
      exact_mod_cast (by simpa only [← Complex.ofReal_div] using heq : ((a₁ / (a₁ + b₁) : ℝ) : ℂ) = ((a₂ / (a₂ + b₂) : ℝ) : ℂ))
    have h1_ge : 1 ≤ |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * N₁ ^ (-((2 * m : ℕ) : ℤ)) * a₁ := by
      have := self_gammaCuspLim_ge_one P 𝔫 c₀ hg₁ hm2
      have heq1 : |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * N₁ ^ (-((2 * m : ℕ) : ℤ)) * a₁ =
          |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₁) m := by
        dsimp only [a₁]; rw [zpow_neg, zpow_natCast]; field_simp [hN1.ne']
      linarith
    have h1_le : |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * N₁ ^ (-((2 * m : ℕ) : ℤ)) * b₁ < 1 / 4 := by
      have hle := other_gammaCuspLim_le P 𝔫 c₀ hg₂ hg₁ hne.symm hm2
      have heq1 : |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * N₁ ^ (-((2 * m : ℕ) : ℤ)) * b₁ =
          |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * (N₂ / N₁) ^ (2 * m) *
            gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₁) m := by
        dsimp only [b₁]; rw [zpow_neg, zpow_natCast, div_pow]; field_simp [hN1.ne']
      rw [heq1]
      exact hle.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : C21 ≤ C12 + C21 + 1)
        (by positivity)) hdecay)
    have h2_ge : 1 ≤ |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * N₂ ^ (-((2 * m : ℕ) : ℤ)) * b₂ := by
      have := self_gammaCuspLim_ge_one P 𝔫 c₀ hg₂ hm2
      have heq2 : |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * N₂ ^ (-((2 * m : ℕ) : ℤ)) * b₂ =
          |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * gammaCuspLim P 𝔫 c₀ hg₂ (g₂ := g₂) m := by
        dsimp only [b₂]; rw [zpow_neg, zpow_natCast]; field_simp [hN2.ne']
      linarith
    have h2_le : |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * N₂ ^ (-((2 * m : ℕ) : ℤ)) * a₂ < 1 / 4 := by
      have hle := other_gammaCuspLim_le P 𝔫 c₀ hg₁ hg₂ hne hm2
      have heq2 : |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * N₂ ^ (-((2 * m : ℕ) : ℤ)) * a₂ =
          |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * (N₁ / N₂) ^ (2 * m) *
            gammaCuspLim P 𝔫 c₀ hg₁ (g₂ := g₂) m := by
        dsimp only [a₂]; rw [zpow_neg, zpow_natCast, div_pow]; field_simp [hN2.ne']
      rw [heq2]
      exact hle.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : C12 ≤ C12 + C21 + 1)
        (by positivity)) hdecay)
    have hs1 : 0 < |(Algebra.norm ℚ (g₁.det : F) : ℝ)| ^ m * N₁ ^ (-((2 * m : ℕ) : ℤ)) := by positivity
    have hs2 : 0 < |(Algebra.norm ℚ (g₂.det : F) : ℝ)| ^ m * N₂ ^ (-((2 * m : ℕ) : ℤ)) := by positivity
    have hlt1 : 4 * b₁ < a₁ := by nlinarith
    have hlt2 : 4 * a₂ < b₂ := by nlinarith
    have ha₂_nn : 0 ≤ a₂ := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₁ m)
    have hb₁_nn : 0 ≤ b₁ := mul_nonneg (by positivity) (gammaCuspLim_nonneg P 𝔫 c₀ hg₂ m)
    have hgt : (4 : ℝ) / 5 < a₁ / (a₁ + b₁) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
    have hlt : a₂ / (a₂ + b₂) < (4 : ℝ) / 5 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith

end CuspSepPartialEis

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
