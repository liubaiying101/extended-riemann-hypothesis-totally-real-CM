module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaDualBallSep
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaVerticalLimits
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWitnessEq
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaAsymptotics
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.Coherent.Basic

/-!
# Step C Witness Extraction via Vandermonde Asymptotics (`ThetaWitness`)

Uses `ThetaWitnessEq.step_c_poisson_identity`, `ThetaDualBallSep`, and `ThetaVerticalLimits`
to prove `step_c_exists_dual_witness`.
-/

@[expose] public section

noncomputable section

open Complex Filter Module NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section WitnessC

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Step C analytic dual-lattice witness for `γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀` with `γ 1 0 ≠ 0`. -/
theorem step_c_exists_dual_witness (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) :
    let ep := ep_fn P 𝔫 cl
    let N₂ : ℕ := extEvenLevel F 𝔫
    let a : F := (γ : Matrix (Fin 2) (Fin 2) F) 0 0
    let c : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    let u : F := (γ.det : F)
    ∃ (M_c : ℕ) (_ : 0 < M_c) (_ : Fintype (𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)}))
      (ξ₀ : ((FractionalIdeal.dual ℤ ℚ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) :
        FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)),
      (4 * ep.e * (M_c : F) * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (4 * ep.e * (M_c : F) * (N₂ : F)⁻¹ * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (2 * ep.e * (M_c : F) ^ 2 * (a / c) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) ∧
      (∑ q : 𝓞 F ⧸ Ideal.span {(M_c : 𝓞 F)},
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (((4 : ℝ) * realEmb w ep.e : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ) ^ 2 * (realEmb w (a / c) : ℂ) +
            2 * (realEmb w (ξ₀ : F) : ℂ) *
              (realEmb w ((Quotient.out q : 𝓞 F) + (N₂ : F)⁻¹) : ℂ)))) ≠ 0 ∧
      ∀ w : InfinitePlace F,
        ((realEmb w c / (4 * realEmb w ep.e)) ^ 2 / realEmb w u) * (realEmb w (ξ₀ : F)) ^ 2 =
          1 / (N₂ : ℝ) ^ 2 := by
  intro ep N₂ a c u
  let d : F := (γ : Matrix (Fin 2) (Fin 2) F) 1 1
  let A₁ : InfinitePlace F → ℝ := fun w ↦ (realEmb w c / (4 * realEmb w ep.e)) ^ 2 / realEmb w u
  let φ₁ : InfinitePlace F → ℝ := fun w ↦
    (realEmb w c * realEmb w d) / (4 * realEmb w ep.e * realEmb w u)
  obtain ⟨M_c, hM_c, hFin, K_pre, c_γ, C_ξ, hKpre_ne, hc_ne, hCξ_bdd, hM1, hM2, hM4, hCξ_eq, hmain_eq⟩ :=
    step_c_poisson_identity hF P 𝔫 cl hγ hc
  let _ := hFin
  have hN2_pos : 0 < N₂ := Nat.pos_of_ne_zero (extEvenLevel_ne_zero F 𝔫)
  have hN2_2 : 2 ≤ N₂ := by
    have hd1 : 1 ≤ (NumberField.discr F).natAbs :=
      Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F))
    have hn1 : 1 ≤ Ideal.absNorm 𝔫.1 :=
      Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp
        (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2))
    have h2g : 1 ≤ 2 ^ Module.finrank ℚ F := Nat.one_le_two_pow
    have hdn1 : 1 ≤ 2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1) :=
      Nat.mul_pos h2g (Nat.mul_pos hd1 hn1)
    have h64 : 64 ≤ 64 * (2 ^ Module.finrank ℚ F * ((NumberField.discr F).natAbs * Ideal.absNorm 𝔫.1)) :=
      Nat.le_mul_of_pos_right 64 hdn1
    have h2 : 2 ≤ 64 := by norm_num
    exact h2.trans (h64.trans_eq (by dsimp only [N₂, extEvenLevel]; ring))
  have hu_pos : NumberField.IsTotallyPositive u := mem_GL2Plus_iff.mp ((pkg_fn hF P 𝔫 cl).hΓ₀G hγ).1
  have hc_w (w : InfinitePlace F) : realEmb w c ≠ 0 := mt (map_eq_zero (realEmb w)).mp hc
  have hu_w (w : InfinitePlace F) : 0 < realEmb w u :=
    NumberField.isTotallyPositive_iff.mp hu_pos w (IsTotallyReal.isReal w)
  have he_w (w : InfinitePlace F) : 0 < realEmb w ep.e :=
    NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)
  have hA1 (w : InfinitePlace F) : 0 < A₁ w :=
    div_pos (sq_pos_iff.mpr (div_ne_zero (hc_w w) (by linarith [he_w w]))) (hu_w w)
  have hJ_ne : FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hM_c.ne')
  let J := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ (M_c : F)) hJ_ne
  let Jdual := Units.mk0 (FractionalIdeal.dual ℤ ℚ (J : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ J.ne_zero)
  let Ball := {ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) //
    ∑ w : InfinitePlace F, A₁ w * (realEmb w (ξ : F)) ^ 2 ≤
      4 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2}
  let _ : Finite Ball := finite_ball_ideal Jdual hA1 _
  let _ : Fintype Ball := Fintype.ofFinite _
  let S₀ : Finset ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
    (Finset.univ : Finset Ball).image Subtype.val
  have hS₀_out (ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) (hξ : ξ ∉ S₀) :
      4 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 <
        ∑ w : InfinitePlace F, A₁ w * (realEmb w (ξ : F)) ^ 2 := by
    by_contra hle; push Not at hle
    exact hξ (Finset.mem_image.mpr ⟨⟨ξ, hle⟩, Finset.mem_univ _, rfl⟩)
  let α_fun : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) →
      (InfinitePlace F → ℝ) := fun ξ w ↦ A₁ w * (realEmb w (ξ : F)) ^ 2
  let α₀ : InfinitePlace F → ℝ := fun _ ↦ 1 / (N₂ : ℝ) ^ 2
  let S_vec : Finset (InfinitePlace F → ℝ) := S₀.image α_fun ∪ {α₀}
  obtain ⟨t, ht, ht_inj⟩ := exists_vandermonde_weights S_vec
  let L_t : (InfinitePlace F → ℝ) → ℝ := fun v ↦ ∑ w : InfinitePlace F, t w * v w
  let L₀ : ℝ := ∑ w : InfinitePlace F, t w / (N₂ : ℝ) ^ 2
  have hL0_eq : L₀ = L_t α₀ := Finset.sum_congr rfl fun w _ ↦ by simp [α₀, div_eq_mul_inv]
  have hL0_lt_tail : L₀ < 2 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 := by
    have h1 : L₀ < ∑ _w : InfinitePlace F, 1 / (N₂ : ℝ) ^ 2 :=
      Finset.sum_lt_sum (fun w _ ↦ div_le_div_of_nonneg_right (ht w).2.le (by positivity))
        ⟨Classical.arbitrary _, Finset.mem_univ _,
          div_lt_div_of_pos_right (ht _).2 (by positivity)⟩
    have h2 : ∑ _w : InfinitePlace F, 1 / (N₂ : ℝ) ^ 2 =
        (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hg_pos : (0 : ℝ) < (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 := by
      have : 0 < Fintype.card (InfinitePlace F) := by
        rw [card_infinitePlace_eq_finrank_w]; exact Module.finrank_pos
      positivity
    linarith [show 2 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 =
      (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 +
        (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 by ring]
  let N_pow : ℕ := 4 * 2 ^ Module.finrank ℚ F
  let P_sum (y : ℝ) : ℂ := ∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
    C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))
  let B_vec : (InfinitePlace F → ℝ) → ℂ := fun α_v ↦
    ∑ ξ ∈ S₀.filter (fun ξ ↦ α_fun ξ = α_v), C_ξ ξ
  let phase : (InfinitePlace F → ℝ) → ℂ := fun α_v ↦
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((α_v w / A₁ w : ℝ) : ℂ) * (φ₁ w : ℂ))
  have hphase_ne (α_v) : phase α_v ≠ 0 := Complex.exp_ne_zero _
  have hP_split (y : ℝ) (hy : 0 < y) :
      P_sum y = (∑ α_v ∈ S_vec, B_vec α_v * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v))) +
        (∑' ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
          if ξ ∈ S₀ then 0 else C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))) := by
    have hA_im (w : InfinitePlace F) :
        0 < (-Complex.I * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ))).re := by
      have hp : 0 < A₁ w * t w * y := mul_pos (mul_pos (hA1 w) (by linarith [(ht w).1])) hy
      simpa [Complex.mul_re, Complex.mul_im] using hp
    have hsum_exp : Summable (fun ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))) := by
      simpa only [Pi.zero_apply, zero_mul, add_zero] using summable_dual_gaussian Jdual hA_im 0
    obtain ⟨B, hB⟩ := hCξ_bdd
    have hsum_full : Summable (fun ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
        C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))) :=
      (hsum_exp.norm.mul_left (max B 0)).of_norm_bounded fun ξ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hB ξ).trans (le_max_left _ _)) (norm_nonneg _)
    let g := fun ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) ↦
      C_ξ ξ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (ξ : F) : ℂ) ^ 2 * ((A₁ w : ℂ) * t w * Complex.I * y + (φ₁ w : ℂ)))
    have h1 : Summable (fun ξ ↦ if ξ ∈ S₀ then g ξ else 0) :=
      summable_of_ne_finset_zero (s := S₀) fun ξ hξ ↦ by simp [hξ]
    have h2 : Summable (fun ξ ↦ if ξ ∈ S₀ then 0 else g ξ) :=
      hsum_full.norm.of_norm_bounded fun ξ ↦ by split_ifs; simp; exact le_rfl
    have hsum_add : P_sum y = (∑' ξ, if ξ ∈ S₀ then g ξ else 0) + (∑' ξ, if ξ ∈ S₀ then 0 else g ξ) :=
      (tsum_congr fun ξ ↦ by split_ifs <;> simp [g]).trans (h1.tsum_add h2)
    have hfin_eq : (∑' ξ, if ξ ∈ S₀ then g ξ else 0) = ∑ ξ ∈ S₀, g ξ :=
      (tsum_eq_sum (s := S₀) fun ξ hξ ↦ by simp [hξ]).trans
        (Finset.sum_congr rfl fun ξ hξ ↦ by simp [hξ])
    have hterm (ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) :
        g ξ = C_ξ ξ * phase (α_fun ξ) * Complex.exp (-(Real.pi * y * L_t (α_fun ξ))) := by
      dsimp only [g]; rw [mul_assoc (C_ξ ξ)]; congr 1
      dsimp only [phase, L_t, α_fun]; rw [← Complex.exp_add]; congr 1
      have harg : -(Real.pi * (y : ℂ) * ((∑ w : InfinitePlace F, t w * (A₁ w * (realEmb w (ξ : F)) ^ 2) : ℝ) : ℂ)) =
          ∑ w : InfinitePlace F, -(Real.pi * (y : ℂ) * (t w : ℂ) * ((A₁ w * (realEmb w (ξ : F)) ^ 2 : ℝ) : ℂ)) := by
        push_cast; rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun w _ ↦ by ring
      rw [harg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hA1w : (A₁ w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hA1 w).ne'
      push_cast; field_simp [hA1w]
      linear_combination ((realEmb w (ξ : F) : ℂ) ^ 2 * (A₁ w : ℂ) * (t w : ℂ) * (y : ℂ)) * Complex.I_sq
    have hS0_eq : ∑ ξ ∈ S₀, g ξ =
        ∑ α_v ∈ S_vec, B_vec α_v * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v)) := by
      simp_rw [hterm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := α_fun)
        (fun ξ hξ ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hξ))]
      refine Finset.sum_congr rfl fun α_v _ ↦ ?_
      have hBmul : B_vec α_v * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v)) =
          ∑ ξ ∈ S₀ with α_fun ξ = α_v,
            C_ξ ⟨ξ.1, ξ.2⟩ * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v)) := by
        dsimp only [B_vec]
        change (∑ ξ ∈ S₀ with α_fun ξ = α_v, C_ξ ⟨ξ.1, ξ.2⟩) * phase α_v *
            Complex.exp (-(Real.pi * y * L_t α_v)) = _
        rw [Finset.sum_mul, Finset.sum_mul]
      rw [hBmul]
      refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
      have hαv : α_fun ξ = α_v := (Finset.mem_filter.mp hξ).2
      rw [hαv]; rfl
    rw [hsum_add, hfin_eq, hS0_eq]
  have hAt (w : InfinitePlace F) : 0 < A₁ w * t w := mul_pos (hA1 w) (by linarith [(ht w).1])
  have hS0_tail (ξ : ((Jdual : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) (hξ : ξ ∉ S₀) :
      2 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 ≤
        ∑ w : InfinitePlace F, (A₁ w * t w) * (realEmb w (ξ : F)) ^ 2 := by
    have h1 : 1 / 2 * ∑ w : InfinitePlace F, A₁ w * (realEmb w (ξ : F)) ^ 2 ≤
        ∑ w : InfinitePlace F, (A₁ w * t w) * (realEmb w (ξ : F)) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun w _ ↦ ?_
      have := mul_le_mul_of_nonneg_right (ht w).1.le (mul_nonneg (hA1 w).le (sq_nonneg (realEmb w (ξ : F))))
      linarith
    have h2 := hS₀_out ξ hξ
    linarith [show 4 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2 =
      2 * (2 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2) by ring]
  have hP_tendsto (α_targ : InfinitePlace F → ℝ) (hα_mem : α_targ ∈ S_vec)
      (hL_lt : L_t α_targ < 2 * (Fintype.card (InfinitePlace F) : ℝ) / (N₂ : ℝ) ^ 2)
      (hL_ge : ∀ α_v ∈ S_vec, B_vec α_v ≠ 0 → L_t α_targ ≤ L_t α_v) :
      Tendsto (fun y : ℝ ↦ P_sum y * Complex.exp (Real.pi * y * L_t α_targ))
        atTop (𝓝 (B_vec α_targ * phase α_targ)) := by
    have htail := tendsto_dual_tail_zero Jdual C_ξ hCξ_bdd (φ := φ₁) hAt S₀ hL_lt hS0_tail
    have hterm_lim (α_v : InfinitePlace F → ℝ) (hαv : α_v ∈ S_vec) :
        Tendsto (fun y : ℝ ↦ B_vec α_v * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v)) *
            Complex.exp (Real.pi * y * L_t α_targ))
          atTop (𝓝 (if α_v = α_targ then B_vec α_targ * phase α_targ else 0)) := by
      by_cases heq : α_v = α_targ
      · subst heq; simp only [↓reduceIte]
        refine tendsto_const_nhds.congr fun y ↦ ?_
        rw [mul_assoc (B_vec α_v * phase α_v), ← Complex.exp_add]; simp
      · simp only [heq, ↓reduceIte]
        rcases lt_trichotomy (L_t α_v) (L_t α_targ) with hlt | heqL | hgt
        · have hB0 : B_vec α_v = 0 := by_contra fun hnz ↦ absurd (hL_ge α_v hαv hnz) (not_le.mpr hlt)
          simp [hB0]
        · exact absurd (ht_inj hαv hα_mem heqL) heq
        · have hδ : 0 < Real.pi * (L_t α_v - L_t α_targ) := mul_pos Real.pi_pos (sub_pos.mpr hgt)
          have h0 := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ))
          have h0C : Tendsto (fun y : ℝ ↦ (B_vec α_v * phase α_v) *
              ((Real.exp (-(Real.pi * (L_t α_v - L_t α_targ)) * y) : ℝ) : ℂ)) atTop (𝓝 0) := by
            have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).const_mul
              (B_vec α_v * phase α_v)
            rw [Complex.ofReal_zero, mul_zero] at h; exact h
          refine h0C.congr fun y ↦ ?_
          rw [mul_assoc (B_vec α_v * phase α_v), ← Complex.exp_add, Complex.ofReal_exp]; congr 2; push_cast; ring
    have hfin : Tendsto (fun y : ℝ ↦ ∑ α_v ∈ S_vec,
        B_vec α_v * phase α_v * Complex.exp (-(Real.pi * y * L_t α_v)) *
          Complex.exp (Real.pi * y * L_t α_targ))
        atTop (𝓝 (∑ α_v ∈ S_vec, if α_v = α_targ then B_vec α_targ * phase α_targ else 0)) := by
      revert hterm_lim
      refine Finset.induction_on S_vec (fun _ ↦ by simp) (fun a s ha ih hlim ↦ ?_)
      simp only [Finset.sum_insert ha]
      exact (hlim a (Finset.mem_insert_self a s)).add
        (ih fun α_v hαv ↦ hlim α_v (Finset.mem_insert_of_mem hαv))
    have hsum_all := hfin.add htail
    rw [Finset.sum_ite_eq'] at hsum_all
    simp only [hα_mem, ↓reduceIte, add_zero] at hsum_all
    refine hsum_all.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
    dsimp only; rw [hP_split y hy, add_mul, Finset.sum_mul]; simp_rw [Complex.ofReal_mul]
  let τ_ty (y : ℝ) (hy : 0 < y) : HilbertHalfSpace F := fun w ↦
    ⟨(y * t w / (4 * realEmb w ep.e)) * Complex.I, by
      simp only [Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, add_zero, mul_one]
      have hpos : (0 : ℝ) < 4 * realEmb w ep.e := by linarith [he_w w]
      rw [show ((y : ℂ) * (t w : ℂ) / (4 * (realEmb w ep.e : ℂ))).re =
        y * t w / (4 * realEmb w ep.e) from by norm_cast]
      exact div_pos (mul_pos hy (by linarith [(ht w).1])) hpos⟩
  have hB_ge : ∀ α_v ∈ S_vec, B_vec α_v ≠ 0 → L₀ ≤ L_t α_v := by
    by_contra hlt_ex; push Not at hlt_ex
    let T := S_vec.filter (fun α_v ↦ B_vec α_v ≠ 0 ∧ L_t α_v < L₀)
    have hT_ne : T.Nonempty := by obtain ⟨α₁, h1, h2, h3⟩ := hlt_ex; exact ⟨α₁, Finset.mem_filter.mpr ⟨h1, h2, h3⟩⟩
    obtain ⟨α_min, hαm_mem, hαm_min⟩ := T.exists_min_image L_t hT_ne
    have hαm_f := Finset.mem_filter.mp hαm_mem
    have hLimL := ((hP_tendsto α_min hαm_f.1 (hαm_f.2.2.trans hL0_lt_tail) fun α_v hαv hBnz ↦ by
      by_cases hlt : L_t α_v < L₀
      · exact hαm_min α_v (Finset.mem_filter.mpr ⟨hαv, hBnz, hlt⟩)
      · exact hαm_f.2.2.le.trans (not_lt.mp hlt)).pow N_pow).const_mul K_pre
    have hLimR : Tendsto (fun y : ℝ ↦ if hy : 0 < y then c_γ * (rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0
        (τ_ty y hy) * Complex.exp (Real.pi * y * L_t α_min)) ^ N_pow else 0) atTop (𝓝 0) := by
      have h1 := tendsto_rmThetaAb_u0_inv_N ep.he.2.1 hN2_2 (hN_gap_extEvenLevel P 𝔫) ht
      have hδ : 0 < Real.pi * (L₀ - L_t α_min) := mul_pos Real.pi_pos (sub_pos.mpr hαm_f.2.2)
      have h2 := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)))
      have h12 := (((h1.mul h2).pow N_pow).const_mul c_γ)
      simp only [Complex.ofReal_zero, mul_zero, zero_pow (by positivity : N_pow ≠ 0)] at h12
      refine h12.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun y hy ↦ ?_)
      simp only [hy, ↓reduceDIte]; congr 2
      dsimp only [Function.comp_def, id]
      rw [Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]; congr 2
      dsimp only [L₀]; push_cast; simp only [div_eq_mul_inv]; ring
    have heq_ev : (fun y : ℝ ↦ K_pre * (P_sum y * Complex.exp (Real.pi * y * L_t α_min)) ^ N_pow) =ᶠ[atTop]
        (fun y : ℝ ↦ if hy : 0 < y then c_γ * (rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (τ_ty y hy) *
          Complex.exp (Real.pi * y * L_t α_min)) ^ N_pow else 0) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hm := hmain_eq t ht y hy
      change K_pre * P_sum y ^ N_pow =
        c_γ * rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (τ_ty y hy) ^ N_pow at hm
      simp only [hy, ↓reduceDIte, mul_pow, ← mul_assoc]; rw [hm]
    exact mul_ne_zero hKpre_ne (pow_ne_zero _ (mul_ne_zero hαm_f.2.1 (hphase_ne α_min)))
      (tendsto_nhds_unique (hLimL.congr' heq_ev) hLimR)
  have hB0_ne : B_vec α₀ ≠ 0 := by
    have hLimL := ((hP_tendsto α₀ (Finset.mem_union_right _ (Finset.mem_singleton_self α₀))
      (hL0_eq ▸ hL0_lt_tail) fun α_v hαv hBnz ↦ hL0_eq ▸ hB_ge α_v hαv hBnz).pow N_pow).const_mul K_pre
    have hLimR := ((tendsto_rmThetaAb_u0_inv_N ep.he.2.1 hN2_2 (hN_gap_extEvenLevel P 𝔫) ht).pow N_pow).const_mul c_γ
    simp only [one_pow, mul_one] at hLimR
    have heq_ev : (fun y : ℝ ↦ K_pre * (P_sum y * Complex.exp (Real.pi * y * L_t α₀)) ^ N_pow) =ᶠ[atTop]
        (fun y : ℝ ↦ c_γ * (if hy : 0 < y then rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (τ_ty y hy) *
          Complex.exp (Real.pi * y * L₀) else 0) ^ N_pow) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hm := hmain_eq t ht y hy
      change K_pre * P_sum y ^ N_pow =
        c_γ * rmThetaAb ep.e 4 (N₂ : F)⁻¹ 0 (τ_ty y hy) ^ N_pow at hm
      simp only [hy, ↓reduceDIte, hL0_eq, mul_pow, ← mul_assoc]; rw [hm]
    have hne := tendsto_nhds_unique (hLimL.congr' heq_ev) hLimR
    intro h0; rw [h0, zero_mul, zero_pow (by positivity), mul_zero] at hne; exact hc_ne hne.symm
  obtain ⟨ξ₀, hξ₀_mem, hξ₀_ne⟩ : ∃ ξ ∈ S₀.filter (fun ξ ↦ α_fun ξ = α₀), C_ξ ξ ≠ 0 := by
    by_contra h0; push Not at h0; exact hB0_ne (Finset.sum_eq_zero h0)
  have hα_ξ := (Finset.mem_filter.mp hξ₀_mem).2
  exact ⟨M_c, hM_c, hFin, ⟨ξ₀.1, ξ₀.2⟩, hM1, hM2, hM4,
    (hCξ_eq ⟨ξ₀.1, ξ₀.2⟩).symm ▸ hξ₀_ne,
    fun w ↦ by simpa [α_fun, α₀] using congrFun hα_ξ w⟩

end WitnessC

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
