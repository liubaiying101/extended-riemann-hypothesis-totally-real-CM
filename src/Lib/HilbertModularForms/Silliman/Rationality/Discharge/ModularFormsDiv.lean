module

public import Lib.HilbertModularForms.Analytic.Forms
import Lib.HilbertModularForms.Analytic.Components
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDiv
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.HolomorphicDivAux
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma

/-!
# Modular & Cusp Form Descent via Holomorphic Quotients (`ModularFormsDiv`)

Upgrades componentwise `G_cl^W = Fw_cl * H_cl^W` with `Gamma P 𝔫 cl`-invariance of `G_cl` and
`Fw ∈ M_{W*k}(K1 𝔫)` (resp. `S_{W*k}(K1 𝔫)`) to `f ∈ M_k(K1 𝔫)` (resp. `S_k(K1 𝔫)`) satisfying
`component P cl (mulFn f H) = G_cl`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section ModularFormsDiv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma slash_component_eq_of_mem_GL2Plus (P : PolarizationData F) {K_wt : ℤ}
    {𝔫 : (Ideal (𝓞 F))⁰} {Fw : AdelicFn F} (hFw : Fw ∈ ModularForms K_wt (K1 𝔫))
    (cl : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) :
    slash K_wt γ (component P cl Fw) =
      fun τ ↦ Fw τ (diagEmb γ⁻¹ * componentRep P cl * 1) := funext fun τ ↦ by
  have h := apply_eq_slash_inv_component P hFw (c := cl) (inv_mem hγ) (one_mem (K1 𝔫))
    (g := diagEmb γ⁻¹ * componentRep P cl * 1) rfl τ
  rw [inv_inv] at h; exact h.symm

private lemma component_quot_of_pow_eq (P : PolarizationData F) {k w_sh : ℤ}
    {W : ℕ} (hW : 1 ≤ W) {𝔫 : (Ideal (𝓞 F))⁰}
    {G : NarrowClassGroup F → HilbertHalfSpace F → ℂ} {H Fw : AdelicFn F}
    (hH : H ∈ ModularForms w_sh (K1 𝔫)) (hFw : Fw ∈ ModularForms (W * k) (K1 𝔫))
    (hH_ne : ∀ cl, ∃ τ₀, component P cl H τ₀ ≠ 0)
    (hG_inv : ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash (k + w_sh) γ (G cl) = G cl)
    (hG_hol : ∀ cl, IsHolomorphic (G cl))
    (hpow : ∀ cl τ, G cl τ ^ W = component P cl Fw τ * component P cl H τ ^ W) :
    ∃ f_cl : NarrowClassGroup F → HilbertHalfSpace F → ℂ,
      (∀ cl, IsHolomorphic (f_cl cl)) ∧
      (∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash k γ (f_cl cl) = f_cl cl) ∧
      (∀ cl τ, f_cl cl τ * component P cl H τ = G cl τ) ∧
      (∀ cl τ, f_cl cl τ ^ W = component P cl Fw τ) := by
  have hex (cl : NarrowClassGroup F) := isHolomorphic_div_of_pow_eq (hG_hol cl)
    (component_isHolomorphic P cl hH) (component_isHolomorphic P cl hFw) (hH_ne cl) hW (hpow cl)
  refine ⟨fun cl ↦ (hex cl).choose, fun cl ↦ (hex cl).choose_spec.1, fun cl γ hγ ↦ ?_,
    fun cl ↦ (hex cl).choose_spec.2.1, fun cl ↦ (hex cl).choose_spec.2.2⟩
  refine holomorphic_eq_of_eqOn_ne_zero (component_isHolomorphic P cl hH) (hH_ne cl)
    ((hex cl).choose_spec.1.slash k hγ.1) (hex cl).choose_spec.1 fun τ hτ ↦ ?_
  have hslH : slash w_sh γ (component P cl H) τ = component P cl H τ :=
    congr_fun (component_slash_eq P hH hγ) τ
  have hslG : slash (k + w_sh) γ (G cl) τ = G cl τ := congr_fun (hG_inv cl γ hγ) τ
  have hmul : slash (k + w_sh) γ (fun z ↦ (hex cl).choose z * component P cl H z) τ =
      slash k γ (hex cl).choose τ * slash w_sh γ (component P cl H) τ :=
    congr_fun (slash_add_weight k w_sh γ (hex cl).choose (component P cl H)) τ
  have hGeq : (fun z ↦ (hex cl).choose z * component P cl H z) = G cl :=
    funext (hex cl).choose_spec.2.1
  rw [hGeq, hslG, hslH] at hmul
  exact mul_right_cancel₀ hτ (hmul.symm.trans ((hex cl).choose_spec.2.1 τ).symm)

theorem mem_ModularForms_of_mul_eq (P : PolarizationData F) {k w_sh : ℤ}
    {W : ℕ} (hW : 1 ≤ W) {𝔫 : (Ideal (𝓞 F))⁰}
    {G : NarrowClassGroup F → HilbertHalfSpace F → ℂ} {H Fw : AdelicFn F}
    (hH : H ∈ ModularForms w_sh (K1 𝔫)) (hFw : Fw ∈ ModularForms (W * k) (K1 𝔫))
    (hH_ne : ∀ cl, ∃ τ₀, component P cl H τ₀ ≠ 0)
    (hG_inv : ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash (k + w_sh) γ (G cl) = G cl)
    (hG_hol : ∀ cl, IsHolomorphic (G cl))
    (hpow : ∀ cl τ, G cl τ ^ W = component P cl Fw τ * component P cl H τ ^ W) :
    ∃ f ∈ ModularForms k (K1 𝔫), ∀ cl, component P cl (mulFn f H) = G cl := by
  obtain ⟨f_cl, hf_hol, hf_inv, hf_mul, hf_pow⟩ :=
    component_quot_of_pow_eq P hW hH hFw hH_ne hG_inv hG_hol hpow
  refine ⟨ofComponents P k 𝔫 f_cl, ofComponents_mem_ModularForms P hf_inv hf_hol fun cl γ hγ ↦ ?_,
    fun cl ↦ funext fun τ ↦ ?_⟩
  · have hFw_bd : slash ((W : ℤ) * k) γ (component P cl Fw) =O[atImInfty] fun _ ↦ (1 : ℂ) := by
      simpa only [slash_component_eq_of_mem_GL2Plus P hFw cl hγ] using hFw.2 (diagEmb γ⁻¹ * componentRep P cl * 1)
    obtain ⟨C, hC⟩ := hFw_bd.bound
    rw [isBigO_iff]; refine ⟨max 1 C, ?_⟩
    filter_upwards [hC] with τ hτ
    have hsp : (slash k γ (f_cl cl) τ) ^ W = slash ((W : ℤ) * k) γ (component P cl Fw) τ := by
      have h1 := congr_fun (slash_pow k γ (f_cl cl) W) τ
      rw [show (fun z ↦ f_cl cl z ^ W) = component P cl Fw from funext (hf_pow cl)] at h1
      exact h1.symm
    have hnorm : ‖slash k γ (f_cl cl) τ‖ ^ W ≤ max 1 C := by
      rw [← norm_pow, hsp]
      exact (hτ.trans (by simp)).trans (le_max_right _ _)
    by_cases h1 : ‖slash k γ (f_cl cl) τ‖ ≤ 1
    · simpa using h1.trans (le_max_left _ _)
    · push Not at h1
      simpa using (le_self_pow₀ h1.le (Nat.one_le_iff_ne_zero.mp hW)).trans hnorm
  · change ofComponents P k 𝔫 f_cl τ (componentRep P cl) * H τ (componentRep P cl) = G cl τ
    rw [show ofComponents P k 𝔫 f_cl τ (componentRep P cl) = component P cl (ofComponents P k 𝔫 f_cl) τ from rfl,
      component_ofComponents P hf_inv cl]
    exact hf_mul cl τ

theorem mem_CuspForms_of_mul_eq (P : PolarizationData F) {k w_sh : ℤ}
    {W : ℕ} (hW : 1 ≤ W) {𝔫 : (Ideal (𝓞 F))⁰}
    {G : NarrowClassGroup F → HilbertHalfSpace F → ℂ} {H Fw : AdelicFn F}
    (hH : H ∈ ModularForms w_sh (K1 𝔫)) (hFw : Fw ∈ CuspForms (W * k) (K1 𝔫))
    (hH_ne : ∀ cl, ∃ τ₀, component P cl H τ₀ ≠ 0)
    (hG_inv : ∀ cl, ∀ γ ∈ Gamma P 𝔫 cl, slash (k + w_sh) γ (G cl) = G cl)
    (hG_hol : ∀ cl, IsHolomorphic (G cl))
    (hpow : ∀ cl τ, G cl τ ^ W = component P cl Fw τ * component P cl H τ ^ W) :
    ∃ f ∈ CuspForms k (K1 𝔫), ∀ cl, component P cl (mulFn f H) = G cl := by
  obtain ⟨f_cl, hf_hol, hf_inv, hf_mul, hf_pow⟩ :=
    component_quot_of_pow_eq P hW hH hFw.1 hH_ne hG_inv hG_hol hpow
  refine ⟨ofComponents P k 𝔫 f_cl, ofComponents_mem_CuspForms P hf_inv hf_hol fun cl γ hγ ↦ ?_,
    fun cl ↦ funext fun τ ↦ ?_⟩
  · have hFw_z : Tendsto (slash ((W : ℤ) * k) γ (component P cl Fw)) atImInfty (𝓝 0) := by
      simpa only [slash_component_eq_of_mem_GL2Plus P hFw.1 cl hγ] using hFw.2 (diagEmb γ⁻¹ * componentRep P cl * 1)
    rw [tendsto_zero_iff_norm_tendsto_zero] at hFw_z ⊢
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hεW : 0 < min 1 ε ^ W := pow_pos (lt_min one_pos hε) W
    filter_upwards [hFw_z.eventually (Metric.ball_mem_nhds 0 hεW)] with τ hτ
    have hsp : ‖slash k γ (f_cl cl) τ‖ ^ W = ‖slash ((W : ℤ) * k) γ (component P cl Fw) τ‖ := by
      have h1 := congr_fun (slash_pow k γ (f_cl cl) W) τ
      rw [show (fun z ↦ f_cl cl z ^ W) = component P cl Fw from funext (hf_pow cl)] at h1
      rw [← norm_pow, h1]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hτ ⊢
    by_contra hge; push Not at hge
    have hlt : min 1 ε ^ W ≤ ‖slash k γ (f_cl cl) τ‖ ^ W :=
      pow_le_pow_left₀ (le_min zero_le_one hε.le) ((min_le_right _ _).trans hge) W
    linarith
  · change ofComponents P k 𝔫 f_cl τ (componentRep P cl) * H τ (componentRep P cl) = G cl τ
    rw [show ofComponents P k 𝔫 f_cl τ (componentRep P cl) = component P cl (ofComponents P k 𝔫 f_cl) τ from rfl,
      component_ofComponents P hf_inv cl]
    exact hf_mul cl τ

end ModularFormsDiv

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
