module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSheetPackage
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SubgroupKoecher
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.DimensionEq
import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
import Lib.HilbertModularForms.Silliman.Rationality.SubgroupModularRing
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# `Γ₀`-Invariance of `f₀^I` and Global Polynomial Growth of `F / f₀^D` (`OrbitFormGrowth`)

1. `orbitIndexInOne` & `slash_f0_pow_of_mem_Γ₀`: for any `γ ∈ pkg.Γ₀`, `slash wS γ f₀ = c_γ • f₀`
   with `c_γ ^ I = 1`, hence `slash (I * wS) γ (f₀ ^ I) = f₀ ^ I`.
2. `exists_form_div_f0_pow_bound`: for any `F ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) (D * wS)`,
   `∃ C ≥ 0, ∀ τ, ‖F τ‖ ≤ C * (‖f₀ τ‖ + ∑ k, ‖fb k τ‖)^D` via Siegel sequential compactness and
   nonvanishing of `f₀` at every cusp ray (`pkg.nn.hL_f0`).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField NumberField.InfinitePlace TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Normal-core index of `orbitΓ₁ M 𝔫 c₀` inside `GammaPrincipal P 1 c₀`. -/
def orbitIndexInOne (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : ℕ :=
  ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).normalCore.index

lemma orbitIndexInOne_pos (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : 0 < orbitIndexInOne M 𝔫 c₀ := by
  have : ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
    finiteIndex_orbitΓ₁_in_one M 𝔫 c₀
  exact Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero

lemma pow_orbitIndexInOne_mem (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) {γ : GL (Fin 2) F} (hγ : γ ∈ GammaPrincipal P 1 c₀) :
    γ ^ orbitIndexInOne M 𝔫 c₀ ∈ orbitΓ₁ M 𝔫 c₀ := by
  let N := ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).normalCore
  have hmem : (⟨γ, hγ⟩ : GammaPrincipal P 1 c₀) ^ N.index ∈ N := Subgroup.pow_index_mem N ⟨γ, hγ⟩
  exact ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).normalCore_le hmem

omit [NumberField.IsTotallyReal F] in
private lemma holomorphic_eq_of_eqOn_ne_zero {f g h : HolomorphicHalfSpaceRing F} (hh : h ≠ 0)
    (heq : ∀ τ, h.1 τ ≠ 0 → f.1 τ = g.1 τ) : f = g :=
  mul_right_cancel₀ hh <| Subtype.ext <| funext fun τ ↦ by
    change f.1 τ * h.1 τ = g.1 τ * h.1 τ
    by_cases hτ : h.1 τ = 0
    · simp [hτ]
    · rw [heq τ hτ]

/-- Every `γ ∈ pkg.Γ₀` scales `pkg.nn.f₀` by an `orbitIndexInOne`-th root of unity. -/
theorem exists_slash_f0_const_of_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (pkg : OrbitSheetPackage M 𝔫 c₀) {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ₀) :
    ∃ c_γ : ℂ, c_γ ^ orbitIndexInOne M 𝔫 c₀ = 1 ∧
      ∀ τ, slash ((segreWeight M 𝔫 c₀ : ℕ) : ℤ) γ pkg.nn.f₀.1 τ = c_γ * pkg.nn.f₀.1 τ := by
  let wS : ℤ := ((segreWeight M 𝔫 c₀ : ℕ) : ℤ)
  have hγG : γ ∈ Gamma P 𝔫 c₀ := pkg.hΓ₀G hγ
  have hγ_pos : γ ∈ GL2Plus F := hγG.1
  let sf₀ := gl2SlashHol wS γ hγ_pos pkg.nn.f₀
  let sfb := fun k ↦ gl2SlashHol wS γ hγ_pos (pkg.nn.fb k)
  have hrel (k : Fin (Fintype.card (InfinitePlace F))) :
      sfb k * pkg.nn.f₀ = sf₀ * pkg.nn.fb k := by
    refine holomorphic_eq_of_eqOn_ne_zero pkg.nn.hf₀_ne fun τ hτ ↦ ?_
    have hinv := pkg.hinv γ hγ τ hτ
    have haf := automorphyFactor_ne_zero_of_gl wS γ τ
    have hsf₀ : sf₀.1 τ ≠ 0 := mul_ne_zero haf hinv.1
    have hr : (sfb k).1 τ / sf₀.1 τ = (pkg.nn.fb k).1 τ / pkg.nn.f₀.1 τ := by
      change automorphyFactor wS γ τ * (pkg.nn.fb k).1 (γ • τ) /
          (automorphyFactor wS γ τ * pkg.nn.f₀.1 (γ • τ)) = _
      rw [mul_div_mul_left _ _ haf]; exact hinv.2.1 k
    exact ((div_eq_div_iff hsf₀ hτ).mp hr).trans (mul_comm _ _)
  have hrel_kk (k₁ k₂) : sfb k₁ * pkg.nn.fb k₂ = sfb k₂ * pkg.nn.fb k₁ :=
    mul_right_cancel₀ pkg.nn.hf₀_ne <| calc
      sfb k₁ * pkg.nn.fb k₂ * pkg.nn.f₀ = (sfb k₁ * pkg.nn.f₀) * pkg.nn.fb k₂ := by ring
      _ = (sf₀ * pkg.nn.fb k₁) * pkg.nn.fb k₂ := by rw [hrel k₁]
      _ = (sf₀ * pkg.nn.fb k₂) * pkg.nn.fb k₁ := by ring
      _ = (sfb k₂ * pkg.nn.f₀) * pkg.nn.fb k₁ := by rw [← hrel k₂]
      _ = sfb k₂ * pkg.nn.fb k₁ * pkg.nn.f₀ := by ring
  have hnc : ∀ τ, pkg.nn.f₀.1 τ ≠ 0 ∨ ∃ k, (pkg.nn.fb k).1 τ ≠ 0 := pkg.nn.hno_common
  let φ_fun (τ : HilbertHalfSpace F) : ℂ :=
    if h₀ : pkg.nn.f₀.1 τ ≠ 0 then sf₀.1 τ / pkg.nn.f₀.1 τ
    else let k := Classical.choose ((hnc τ).resolve_left h₀)
      (sfb k).1 τ / (pkg.nn.fb k).1 τ
  have hφ_f₀ {τ} (h : pkg.nn.f₀.1 τ ≠ 0) : φ_fun τ = sf₀.1 τ / pkg.nn.f₀.1 τ := by
    dsimp only [φ_fun]; split_ifs; rfl
  have hφ_fk {k τ} (hk : (pkg.nn.fb k).1 τ ≠ 0) : φ_fun τ = (sfb k).1 τ / (pkg.nn.fb k).1 τ := by
    by_cases h₀ : pkg.nn.f₀.1 τ ≠ 0
    · rw [hφ_f₀ h₀, div_eq_div_iff h₀ hk]
      exact congrFun (congrArg Subtype.val (hrel k).symm) τ
    · dsimp only [φ_fun]; split_ifs
      let k' := Classical.choose ((hnc τ).resolve_left h₀)
      have hk' : (pkg.nn.fb k').1 τ ≠ 0 := Classical.choose_spec ((hnc τ).resolve_left h₀)
      rw [div_eq_div_iff hk' hk]
      exact congrFun (congrArg Subtype.val (hrel_kk k' k)) τ
  have hφ_hol_at (u v : HolomorphicHalfSpaceRing F) {z₀} (hz₀ : z₀ ∈ halfSpaceSet F)
      (hv₀ : v.1 (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) ≠ 0)
      (heq : ∀ {τ}, v.1 τ ≠ 0 → φ_fun τ = u.1 τ / v.1 τ) :
      DifferentiableWithinAt ℂ (fun z ↦ φ_fun (fun w ↦ UpperHalfPlane.ofComplex (z w)))
        (halfSpaceSet F) z₀ := by
    let fn1 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ u.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))
    let fn2 : (InfinitePlace F → ℂ) → ℂ := fun z ↦ v.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))
    have hcont : ContinuousAt fn2 z₀ :=
      ((v.2 z₀ hz₀).differentiableAt (isOpen_halfSpaceSet.mem_nhds hz₀)).continuousAt
    have hdiff : DifferentiableWithinAt ℂ (fun z ↦ fn1 z * (fn2 z)⁻¹) (halfSpaceSet F) z₀ :=
      (u.2 z₀ hz₀ : DifferentiableWithinAt ℂ fn1 _ z₀).mul
        ((v.2 z₀ hz₀ : DifferentiableWithinAt ℂ fn2 _ z₀).inv hv₀)
    refine hdiff.congr_of_eventuallyEq (nhdsWithin_le_nhds ?_) (by rw [heq hv₀, div_eq_mul_inv])
    filter_upwards [hcont.eventually_ne hv₀] with z hz; rw [heq hz, div_eq_mul_inv]
  have hφ_hol : IsHolomorphic φ_fun := fun z₀ hz₀ ↦ by
    rcases pkg.nn.hno_common (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) with h₀ | ⟨k, hk⟩
    · exact hφ_hol_at sf₀ pkg.nn.f₀ hz₀ h₀ hφ_f₀
    · exact hφ_hol_at (sfb k) (pkg.nn.fb k) hz₀ hk hφ_fk
  have hf₀_mem := pkg.nn.hf₀_mem hF
  have hφ_inv : ∀ γ' ∈ orbitΓ₁ M 𝔫 c₀, slash 0 γ' φ_fun = φ_fun := fun γ' hγ' ↦ by
    have hγ'_pos : γ' ∈ GL2Plus F := (orbitΓ₁_le_gamma M 𝔫 c₀ hγ').1
    let φR : HolomorphicHalfSpaceRing F := ⟨φ_fun, hφ_hol⟩
    refine congrArg Subtype.val (holomorphic_eq_of_eqOn_ne_zero
      (f := gl2SlashHol 0 γ' hγ'_pos φR) (g := φR) pkg.nn.hf₀_ne fun τ hτ ↦ ?_)
    have hconj : γ * γ' * γ⁻¹ ∈ orbitΓ₁ M 𝔫 c₀ := conj_mem_orbitΓ₁ M 𝔫 c₀ hγG hγ'
    have hτ' : pkg.nn.f₀.1 τ ≠ 0 := hτ
    have hf0_sl : slash wS γ' pkg.nn.f₀.1 τ = pkg.nn.f₀.1 τ :=
      congrFun ((mem_classicalSubgroupForms_iff.mp hf₀_mem).1 γ' hγ') τ
    have hconj_sl : slash wS (γ * γ' * γ⁻¹) pkg.nn.f₀.1 = pkg.nn.f₀.1 :=
      (mem_classicalSubgroupForms_iff.mp hf₀_mem).1 _ hconj
    have hne' : pkg.nn.f₀.1 (γ' • τ) ≠ 0 := fun h0 ↦ hτ' (by rw [← hf0_sl]; simp [slash, h0])
    have hsf_sl : slash wS γ' sf₀.1 = sf₀.1 := by
      change slash wS γ' (slash wS γ pkg.nn.f₀.1) = slash wS γ pkg.nn.f₀.1
      rw [← slash_mul wS hγ_pos hγ'_pos, show γ * γ' = (γ * γ' * γ⁻¹) * γ by group,
        slash_mul wS (orbitΓ₁_le_gamma M 𝔫 c₀ hconj).1 hγ_pos, hconj_sl]
    change slash 0 γ' φ_fun τ = φ_fun τ
    have hzero : slash 0 γ' φ_fun τ = φ_fun (γ' • τ) := by
      simp [slash, automorphyFactor, detNormFactor]
    rw [hzero, hφ_f₀ hne', hφ_f₀ hτ', ← mul_div_mul_left _ _ (automorphyFactor_ne_zero_of_gl wS γ' τ)]
    change slash wS γ' sf₀.1 τ / slash wS γ' pkg.nn.f₀.1 τ = _
    rw [congrFun hsf_sl τ, hf0_sl]
  have hφ_form : φ_fun ∈ ClassicalSubgroupForms (orbitΓ₁ M 𝔫 c₀) 0 :=
    koecher_mem_classicalSubgroupForms_of_finiteIndex hF P c₀
      ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀))
      (finiteIndex_orbitΓ₁_in_one M 𝔫 c₀) hφ_hol hφ_inv
  have : FiniteDimensional ℂ (ClassicalSubgroupForms (orbitΓ₁ M 𝔫 c₀) 0) :=
    (hasSubpolyGrowth_orbitΓ₁ M 𝔫 c₀).finiteDim 0
  obtain ⟨c_γ, hc_γ⟩ := exists_eq_const_of_mem_classicalSubgroupForms_zero hφ_form
  have hf₀_sl : sf₀ = c_γ • pkg.nn.f₀ := holomorphic_eq_of_eqOn_ne_zero pkg.nn.hf₀_ne fun τ hτ ↦ by
    have h1 := hφ_f₀ hτ; rw [hc_γ] at h1; exact (div_eq_iff hτ).mp h1.symm
  have hpow_sl : ∀ n : ℕ, slash wS (γ ^ n) pkg.nn.f₀.1 = (c_γ ^ n) • pkg.nn.f₀.1 := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero, one_smul]; exact slash_one _ _
    | succ n ih =>
      rw [pow_succ, slash_mul wS (pow_mem hγ_pos n) hγ_pos, ih]
      change slashLinear wS γ ((c_γ ^ n) • pkg.nn.f₀.1) = _
      rw [map_smul, slashLinear_apply, show slash wS γ pkg.nn.f₀.1 = c_γ • pkg.nn.f₀.1 from
        congrArg Subtype.val hf₀_sl, smul_smul, pow_succ]
  have hI_mem : γ ^ orbitIndexInOne M 𝔫 c₀ ∈ orbitΓ₁ M 𝔫 c₀ :=
    pow_orbitIndexInOne_mem M 𝔫 c₀ (gamma_le_gammaPrincipal_one P 𝔫 c₀ hγG)
  have hI_eq : (c_γ ^ orbitIndexInOne M 𝔫 c₀) • pkg.nn.f₀.1 = pkg.nn.f₀.1 :=
    (hpow_sl _).symm.trans ((mem_classicalSubgroupForms_iff.mp hf₀_mem).1 _ hI_mem)
  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero_of_ne_zero pkg.nn.hf₀_ne
  have hc_pow : c_γ ^ orbitIndexInOne M 𝔫 c₀ = 1 :=
    mul_right_cancel₀ hτ₀ ((congrFun hI_eq τ₀).trans (one_mul _).symm)
  exact ⟨c_γ, hc_pow, fun τ ↦ congrFun (congrArg Subtype.val hf₀_sl) τ⟩

/-- For any `d : ℕ`, `pkg.nn.f₀ ^ (d * I)` is `slash (d * I * wS)`-invariant under `pkg.Γ₀`. -/
theorem slash_f0_pow_of_mem_Γ₀ (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (pkg : OrbitSheetPackage M 𝔫 c₀) (d : ℕ) {γ : GL (Fin 2) F} (hγ : γ ∈ pkg.Γ₀) :
    let D := d * orbitIndexInOne M 𝔫 c₀
    slash ((D * segreWeight M 𝔫 c₀ : ℕ) : ℤ) γ (pkg.nn.f₀ ^ D).1 = (pkg.nn.f₀ ^ D).1 := by
  intro D
  obtain ⟨c_γ, hc_pow, hc_sl⟩ := exists_slash_f0_const_of_mem_Γ₀ hF pkg hγ
  have hfn : (pkg.nn.f₀ ^ D).1 = fun τ ↦ pkg.nn.f₀.1 τ ^ D :=
    funext fun τ ↦ by rw [SubmonoidClass.coe_pow, Pi.pow_apply]
  rw [hfn, Nat.cast_mul, slash_pow]
  funext τ; rw [hc_sl τ, mul_pow]
  have hcD : c_γ ^ D = 1 := by
    dsimp only [D]; rw [mul_comm, pow_mul, hc_pow, one_pow]
  rw [hcD, one_mul]

private lemma norm_automorphyFactor_mul_nat (D : ℕ) (w : ℤ) (g : GL (Fin 2) F)
    (τ : HilbertHalfSpace F) :
    ‖automorphyFactor ((D : ℤ) * w) g τ‖ = ‖automorphyFactor w g τ‖ ^ D := by
  have h := congrFun (slash_pow w g (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) D) τ
  simp only [slash, one_pow, mul_one] at h
  rw [h, norm_pow]

/-- Global polynomial bound for any `Gamma P 𝔫 c₀`-form of weight `D * wS` relative to the
sheared Segre Noether basis `(f₀, fb)`. -/
theorem exists_form_div_f0_pow_bound (hF : 2 ≤ Module.finrank ℚ F)
    {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F}
    [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (nn : OrbitSegreNoether M 𝔫 c₀) (D : ℕ)
    {φ : HilbertHalfSpace F → ℂ}
    (hφ : φ ∈ ClassicalSubgroupForms (Gamma P 𝔫 c₀) ((D * segreWeight M 𝔫 c₀ : ℕ) : ℤ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : HilbertHalfSpace F, nn.f₀.1 τ ≠ 0 →
      ‖φ τ / nn.f₀.1 τ ^ D‖ ≤ C * (1 + ∑ k, ‖(nn.fb k).1 τ / nn.f₀.1 τ‖) ^ D := by
  let wS : ℕ := segreWeight M 𝔫 c₀
  let den (τ : HilbertHalfSpace F) : ℝ := ‖nn.f₀.1 τ‖ + ∑ k, ‖(nn.fb k).1 τ‖
  have hden_pos (τ : HilbertHalfSpace F) : 0 < den τ := by
    rcases nn.hno_common τ with h0 | ⟨k, hk⟩
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h0)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    · have hk' : (nn.fb k).1 τ ≠ 0 := hk
      exact add_pos_of_nonneg_of_pos (norm_nonneg _)
        (lt_of_lt_of_le (norm_pos_iff.mpr hk')
          (Finset.single_le_sum (f := fun i ↦ ‖(nn.fb i).1 τ‖)
            (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ k)))
  suffices hhom : ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, ‖φ τ‖ / den τ ^ D ≤ C by
    obtain ⟨C, hC, hbd⟩ := hhom
    refine ⟨C, hC, fun τ hτ ↦ ?_⟩
    have hf0p : 0 < ‖nn.f₀.1 τ‖ := norm_pos_iff.mpr hτ
    have h1 : ‖φ τ‖ ≤ C * den τ ^ D := (div_le_iff₀ (pow_pos (hden_pos τ) D)).mp (hbd τ)
    have hden_eq : den τ = ‖nn.f₀.1 τ‖ * (1 + ∑ k, ‖(nn.fb k).1 τ / nn.f₀.1 τ‖) := by
      simp only [den, norm_div, mul_add, mul_one, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ (mul_div_cancel₀ _ hf0p.ne').symm
    rw [norm_div, norm_pow, div_le_iff₀ (pow_pos hf0p D)]
    rw [hden_eq, mul_pow] at h1; linarith
  by_contra! hnot
  have hseq (n : ℕ) : ∃ τ : HilbertHalfSpace F, (n : ℝ) < ‖φ τ‖ / den τ ^ D :=
    hnot (n : ℝ) (Nat.cast_nonneg n)
  choose τ hτ using hseq
  have : ((orbitΓ₁ M 𝔫 c₀).subgroupOf (GammaPrincipal P 1 c₀)).FiniteIndex :=
    finiteIndex_orbitΓ₁_in_one M 𝔫 c₀
  obtain ⟨σ, δ, γ, hσ_mono, hδ, hγ, hcases⟩ := exists_subseq_compact_or_cusp_escape P 1 c₀
    ((orbitΓ₁_le_gamma M 𝔫 c₀).trans (gamma_le_gammaPrincipal_one P 𝔫 c₀)) τ
  let z (n : ℕ) : HilbertHalfSpace F := (δ * γ n) • τ (σ n)
  let sl_den (u : HilbertHalfSpace F) : ℝ :=
    ‖slash (wS : ℤ) δ⁻¹ nn.f₀.1 u‖ + ∑ k, ‖slash (wS : ℤ) δ⁻¹ (nn.fb k).1 u‖
  have hratio (n : ℕ) :
      ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z n)‖ / sl_den (z n) ^ D =
        ‖φ (τ (σ n))‖ / den (τ (σ n)) ^ D := by
    have hγ_inv : ‖φ (γ n • τ (σ n))‖ / den (γ n • τ (σ n)) ^ D =
        ‖φ (τ (σ n))‖ / den (τ (σ n)) ^ D := by
      have haf : 0 < ‖automorphyFactor (wS : ℤ) (γ n) (τ (σ n))‖ :=
        norm_pos_iff.mpr (automorphyFactor_ne_zero_of_gl _ _ _)
      have hφ_eq : ‖automorphyFactor (wS : ℤ) (γ n) (τ (σ n))‖ ^ D * ‖φ (γ n • τ (σ n))‖ =
          ‖φ (τ (σ n))‖ := by
        rw [← norm_automorphyFactor_mul_nat D (wS : ℤ), ← Nat.cast_mul, ← norm_mul]
        exact congrArg norm
          (congrFun ((mem_classicalSubgroupForms_iff.mp hφ).1 _ (orbitΓ₁_le_gamma M 𝔫 c₀ (hγ n))) _)
      have hd_eq : ‖automorphyFactor (wS : ℤ) (γ n) (τ (σ n))‖ * den (γ n • τ (σ n)) =
          den (τ (σ n)) := by
        simp only [den, mul_add, Finset.mul_sum, ← norm_mul]
        congr 1
        · exact congrArg norm
            (congrFun ((mem_classicalSubgroupForms_iff.mp (nn.hf₀_mem hF)).1 _ (hγ n)) _)
        · exact Finset.sum_congr rfl fun k _ ↦ congrArg norm
            (congrFun ((mem_classicalSubgroupForms_iff.mp (nn.hfb_mem hF k)).1 _ (hγ n)) _)
      rw [← hφ_eq, ← hd_eq, mul_pow, mul_div_mul_left _ _ (pow_ne_zero D haf.ne')]
    have hδz : δ⁻¹ • z n = γ n • τ (σ n) := by simp [z, mul_smul]
    have haf : 0 < ‖automorphyFactor (wS : ℤ) δ⁻¹ (z n)‖ :=
      norm_pos_iff.mpr (automorphyFactor_ne_zero_of_gl _ _ _)
    have hnum : ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z n)‖ =
        ‖automorphyFactor (wS : ℤ) δ⁻¹ (z n)‖ ^ D * ‖φ (γ n • τ (σ n))‖ := by
      change ‖automorphyFactor _ δ⁻¹ (z n) * φ (δ⁻¹ • z n)‖ = _
      rw [norm_mul, Nat.cast_mul, norm_automorphyFactor_mul_nat, hδz]
    have hd : sl_den (z n) = ‖automorphyFactor (wS : ℤ) δ⁻¹ (z n)‖ * den (γ n • τ (σ n)) := by
      simp only [sl_den, den, slash, norm_mul, hδz, mul_add, Finset.mul_sum]
    rw [hnum, hd, mul_pow, mul_div_mul_left _ _ (pow_ne_zero D haf.ne'), hγ_inv]
  have hgt (n : ℕ) : (n : ℝ) < ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z n)‖ / sl_den (z n) ^ D := by
    rw [hratio n]
    exact lt_of_le_of_lt (Nat.cast_le.mpr (hσ_mono.id_le n)) (hτ (σ n))
  have hδ_inv : δ⁻¹ ∈ GL2Plus F := inv_mem hδ
  rcases hcases with ⟨z_lim, hz_lim⟩ | hz_inf
  · have hφ_hol : IsHolomorphic φ := (mem_classicalSubgroupForms_iff.mp hφ).2.1
    have hcont_num : Continuous (fun u ↦ ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ u‖) :=
      (continuous_of_holomorphicHalfSpaceRing ⟨_, hφ_hol.slash _ hδ_inv⟩).norm
    have hcsum : ∀ S : Finset (Fin (Fintype.card (InfinitePlace F))),
        Continuous (fun u ↦ ∑ k ∈ S, ‖slash (wS : ℤ) δ⁻¹ (nn.fb k).1 u‖) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (continuous_of_holomorphicHalfSpaceRing (gl2SlashHol (wS : ℤ) δ⁻¹ hδ_inv (nn.fb a))).norm.add ih
    have hcont_den : Continuous sl_den :=
      (continuous_of_holomorphicHalfSpaceRing (gl2SlashHol (wS : ℤ) δ⁻¹ hδ_inv nn.f₀)).norm.add
        (hcsum Finset.univ)
    have hden_lim_ne : sl_den z_lim ^ D ≠ 0 := by
      have hd : sl_den z_lim = ‖automorphyFactor (wS : ℤ) δ⁻¹ z_lim‖ * den (δ⁻¹ • z_lim) := by
        simp only [sl_den, den, slash, norm_mul, mul_add, Finset.mul_sum]
      rw [hd]
      exact pow_ne_zero D (mul_pos (norm_pos_iff.mpr (automorphyFactor_ne_zero_of_gl _ _ _))
        (hden_pos _)).ne'
    have htend : Tendsto (fun n ↦ ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z n)‖ / sl_den (z n) ^ D) atTop
        (𝓝 (‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ z_lim‖ / sl_den z_lim ^ D)) :=
      (hcont_num.continuousAt.tendsto.comp hz_lim).div
        ((hcont_den.continuousAt.tendsto.comp hz_lim).pow D) hden_lim_ne
    have hbdd := htend.eventually (gt_mem_nhds (lt_add_one _))
    obtain ⟨N, hN⟩ := (eventually_atTop.mp hbdd)
    let M0 := Nat.ceil (‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ z_lim‖ / sl_den z_lim ^ D + 1)
    have := (hgt (max N M0)).trans (hN (max N M0) (le_max_left _ _))
    have : ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ z_lim‖ / sl_den z_lim ^ D + 1 ≤ (max N M0 : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith
  · have hO := (mem_classicalSubgroupForms_iff.mp hφ).2.2 δ⁻¹ hδ_inv
    obtain ⟨K0, hK0⟩ := hO.bound
    obtain ⟨ν, c, hc, hL⟩ := nn.slash_lin_tendsto hδ_inv
    have hL0_pos : 0 < ‖c * ∑ s, nn.Λ 0 s * nn.L ν s‖ :=
      norm_pos_iff.mpr (mul_ne_zero hc (nn.hL_f0 ν))
    let ε := ‖c * ∑ s, nn.Λ 0 s * nn.L ν s‖ / 2
    have hε_pos : 0 < ε := half_pos hL0_pos
    have hden_ev : ∀ᶠ n in atTop, ε ≤ sl_den (z n) := by
      filter_upwards [((hL 0).comp hz_inf).norm.eventually (lt_mem_nhds (half_lt_self hL0_pos))]
        with n hn
      exact hn.le.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    have hnum_ev : ∀ᶠ n in atTop, ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z n)‖ ≤ K0 := by
      filter_upwards [hz_inf.eventually hK0] with n hn; simpa using hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hden_ev.and hnum_ev)
    let M0 := Nat.ceil (max K0 0 / ε ^ D)
    obtain ⟨hdenN, hnumN⟩ := hN (max N M0) (le_max_left _ _)
    have hle : ‖slash ((D * wS : ℕ) : ℤ) δ⁻¹ φ (z (max N M0))‖ / sl_den (z (max N M0)) ^ D ≤
        max K0 0 / ε ^ D :=
      (div_le_div_of_nonneg_right (hnumN.trans (le_max_left _ _))
        (pow_nonneg (hε_pos.le.trans hdenN) D)).trans
        (div_le_div_of_nonneg_left (le_max_right _ _) (pow_pos hε_pos D)
          (pow_le_pow_left₀ hε_pos.le hdenN D))
    have hM0 : max K0 0 / ε ^ D ≤ (max N M0 : ℕ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
    linarith [hgt (max N M0)]

lemma hol_eq_zero_of_sheet_vanish {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} [Fintype (OrbitBaseSegreCoord M 𝔫 c₀)]
    (pkg : OrbitSheetPackage M 𝔫 c₀)
    {x₀ : Fin (Fintype.card (InfinitePlace F)) → ℂ}
    {W : Set (Fin (Fintype.card (InfinitePlace F)) → ℂ)} (hW : W ∈ 𝓝 x₀)
    {τ' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → (InfinitePlace F → ℂ)}
    (hτ'_diff : DifferentiableOn ℂ τ' W)
    (hτ'_hs : ∀ x ∈ W, τ' x ∈ halfSpaceSet F)
    (hτ'_f0 : pkg.nn.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x₀ w)) ≠ 0)
    (hτ'_x : ∀ x ∈ W, (fun k ↦ (pkg.nn.fb k).1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x w)) /
      pkg.nn.f₀.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x w))) = x)
    (hB_imm_x₀ : MvPolynomial.eval x₀ pkg.nn.B_imm ≠ 0)
    {H : HolomorphicHalfSpaceRing F}
    (hH_zero : ∀ x ∈ W, H.1 (fun w ↦ UpperHalfPlane.ofComplex (τ' x w)) = 0) :
    H = 0 := by
  let g := Fintype.card (InfinitePlace F)
  let eF : InfinitePlace F ≃ Fin g := Fintype.equivFin (InfinitePlace F)
  let toFin : (InfinitePlace F → ℂ) → (Fin g → ℂ) := fun z k ↦ z (eF.symm k)
  let ψ : (Fin g → ℂ) → (Fin g → ℂ) := fun x ↦ toFin (τ' x)
  have hhs_ψ (x) : halfSpaceOfFin (ψ x) = fun w ↦ UpperHalfPlane.ofComplex (τ' x w) := by
    funext w; simp [halfSpaceOfFin, ψ, toFin, eF]
  let τ₀ : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ' x₀ w)
  have hx₀W : x₀ ∈ W := mem_of_mem_nhds hW
  have hfin_τ₀ : finOfHalfSpace τ₀ = ψ x₀ := funext fun k ↦ by
    simp only [finOfHalfSpace, τ₀, ψ, toFin, eF]
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hτ'_hs x₀ hx₀W _))
  have hψ_diff : DifferentiableOn ℂ ψ W := fun x hx ↦
    differentiableWithinAt_pi.mpr fun k ↦ (differentiableWithinAt_pi.mp (hτ'_diff x hx)) (eF.symm k)
  have hψ_an : AnalyticAt ℂ ψ x₀ := hψ_diff.analyticAt_of_finiteDimensional hW
  have hψ_str : HasStrictFDerivAt ψ (fderiv ℂ ψ x₀) x₀ :=
    (hψ_an.contDiffAt (n := (1 : ℕ∞))).hasStrictFDerivAt hψ_an.differentiableAt.hasFDerivAt one_ne_zero
  let x_fin : (Fin g → ℂ) → (Fin g → ℂ) := fun z k ↦
    (pkg.nn.fb k).1 (halfSpaceOfFin z) / pkg.nn.f₀.1 (halfSpaceOfFin z)
  obtain ⟨_, D_inv, hD_inv⟩ := pkg.nn.himm τ₀ hτ'_f0 ((hτ'_x x₀ hx₀W).symm ▸ hB_imm_x₀)
  rw [hfin_τ₀] at hD_inv
  have hcomp_id : x_fin ∘ ψ =ᶠ[𝓝 x₀] id := by
    filter_upwards [hW] with x hx
    change (fun k ↦ (pkg.nn.fb k).1 (halfSpaceOfFin (ψ x)) / pkg.nn.f₀.1 (halfSpaceOfFin (ψ x))) = x
    rw [hhs_ψ x]; exact hτ'_x x hx
  have hderiv_comp : (D_inv : _ →L[ℂ] _).comp (fderiv ℂ ψ x₀) = ContinuousLinearMap.id ℂ _ :=
    (hD_inv.comp x₀ hψ_str.hasFDerivAt).unique ((hasFDerivAt_id x₀).congr_of_eventuallyEq hcomp_id)
  have hderiv_eq : fderiv ℂ ψ x₀ = (D_inv.symm : _ →L[ℂ] _) := by
    have := congrArg (D_inv.symm.toContinuousLinearMap.comp ·) hderiv_comp
    simpa [← ContinuousLinearMap.comp_assoc] using this
  have hψ_str' : HasStrictFDerivAt ψ (D_inv.symm : _ →L[ℂ] _) x₀ := hderiv_eq ▸ hψ_str
  have himg : ψ '' W ∈ 𝓝 (ψ x₀) := hψ_str'.map_nhds_eq_of_equiv ▸ Filter.image_mem_map hW
  have htoFin_cont : Continuous toFin := continuous_pi fun k ↦ continuous_apply (eF.symm k)
  have hτ₀_coe : (fun w ↦ (τ₀ w : ℂ)) = τ' x₀ := funext fun w ↦
    congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hτ'_hs x₀ hx₀W w))
  refine holomorphic_eq_zero_of_nhd (τ₀ := τ₀) ?_
  rw [hτ₀_coe]
  filter_upwards [htoFin_cont.continuousAt.preimage_mem_nhds himg] with z hz
  obtain ⟨x, hxW, hzx⟩ := hz
  have hzeq : z = τ' x := funext fun w ↦ by
    have := congrFun hzx (eF w); simpa [ψ, toFin] using this.symm
  rw [hzeq]; exact hH_zero x hxW

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
