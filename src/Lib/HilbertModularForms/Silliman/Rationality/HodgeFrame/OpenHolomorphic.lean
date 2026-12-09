module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Geometry.Engine.GAGASheetBridge
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Open-Domain Holomorphic Functions & Codimension-1 Regularity on `ℍ^F`

Generalizes `HolomorphicHalfSpaceRing F` and `CodimOneCurveReg.dvd_of_codimOne_halfSpace_eval`
from global holomorphic functions on all of `ℍ^F` to functions holomorphic on an arbitrary open
domain `V ⊆ halfSpaceSet F` (such as `η⁻¹(U_j ∩ U_ab)` for an affine chart `U_j` of `Y`):

1. `HolomorphicOnOpen F V`: `ℂ`-algebra of functions `V → ℂ` differentiable on `V`.
2. `dvd_of_codimOne_open_eval`: on a normal Noetherian `ℂ`-domain `B` with `ev : B →ₐ[ℂ]
   HolomorphicOnOpen F V` satisfying local ball nonvanishing `hev_loc` and height-1 divisor
   witnessing `hdiv`, `ev a = ev b * f` (`b ≠ 0`) implies `b ∣ a` in `B`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

section OpenHolomorphicAlg

/-- Extension by zero outside `V ⊆ (InfinitePlace F → ℂ)`. -/
def extendZero (F : Type) [Field F] (V : Set (InfinitePlace F → ℂ)) (f : V → ℂ)
    (z : InfinitePlace F → ℂ) : ℂ :=
  if hz : z ∈ V then f ⟨z, hz⟩ else 0

@[simp]
theorem extendZero_apply_of_mem {F : Type} [Field F] (V : Set (InfinitePlace F → ℂ))
    {f : V → ℂ} {z : InfinitePlace F → ℂ} (hz : z ∈ V) :
    extendZero F V f z = f ⟨z, hz⟩ := by
  simp [extendZero, hz]

/-- `ℂ`-subalgebra of functions `V → ℂ` holomorphic on `V ⊆ (InfinitePlace F → ℂ)`. -/
def openHolomorphicSubalgebra (F : Type) [Field F] [NumberField F]
    (V : Set (InfinitePlace F → ℂ)) : Subalgebra ℂ (V → ℂ) where
  carrier := {f | DifferentiableOn ℂ (extendZero F V f) V}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun _ hz ↦ by
    change extendZero F V (fun x ↦ f x * g x) _ = extendZero F V f _ * extendZero F V g _
    rw [extendZero_apply_of_mem V hz, extendZero_apply_of_mem V hz,
      extendZero_apply_of_mem V hz]
  one_mem' := (differentiableOn_const (1 : ℂ)).congr fun _ hz ↦
    extendZero_apply_of_mem V hz
  add_mem' {f g} hf hg := (hf.add hg).congr fun _ hz ↦ by
    change extendZero F V (fun x ↦ f x + g x) _ = extendZero F V f _ + extendZero F V g _
    rw [extendZero_apply_of_mem V hz, extendZero_apply_of_mem V hz,
      extendZero_apply_of_mem V hz]
  zero_mem' := (differentiableOn_const (0 : ℂ)).congr fun _ hz ↦
    extendZero_apply_of_mem V hz
  algebraMap_mem' c := (differentiableOn_const c).congr fun _ hz ↦
    extendZero_apply_of_mem V hz

/-- Ring of holomorphic functions on an open subset `V ⊆ (InfinitePlace F → ℂ)`. -/
abbrev HolomorphicOnOpen (F : Type) [Field F] [NumberField F]
    (V : Set (InfinitePlace F → ℂ)) : Type :=
  openHolomorphicSubalgebra F V

variable {F : Type} [Field F] [NumberField F] {V : Set (InfinitePlace F → ℂ)}

/-- Value of `f : HolomorphicOnOpen F V` at `z ∈ V`. -/
def HolomorphicOnOpen.eval (f : HolomorphicOnOpen F V) {z : InfinitePlace F → ℂ} (hz : z ∈ V) : ℂ :=
  f.1 ⟨z, hz⟩

/-- Zero-extended underlying map `(InfinitePlace F → ℂ) → ℂ` of `f : HolomorphicOnOpen F V`. -/
def HolomorphicOnOpen.toFun (f : HolomorphicOnOpen F V) : (InfinitePlace F → ℂ) → ℂ :=
  extendZero F V f.1

@[simp]
theorem HolomorphicOnOpen.toFun_of_mem {f : HolomorphicOnOpen F V} {z : InfinitePlace F → ℂ}
    (hz : z ∈ V) : f.toFun z = f.eval hz :=
  extendZero_apply_of_mem V hz

@[ext]
theorem HolomorphicOnOpen.ext {f g : HolomorphicOnOpen F V}
    (h : ∀ (z : InfinitePlace F → ℂ) (hz : z ∈ V), f.eval hz = g.eval hz) : f = g :=
  Subtype.ext (funext fun ⟨z, hz⟩ ↦ h z hz)

@[simp]
theorem HolomorphicOnOpen.eval_add (f g : HolomorphicOnOpen F V) {z : InfinitePlace F → ℂ}
    (hz : z ∈ V) : (f + g).eval hz = f.eval hz + g.eval hz := rfl

@[simp]
theorem HolomorphicOnOpen.eval_mul (f g : HolomorphicOnOpen F V) {z : InfinitePlace F → ℂ}
    (hz : z ∈ V) : (f * g).eval hz = f.eval hz * g.eval hz := rfl

@[simp]
theorem HolomorphicOnOpen.eval_pow (f : HolomorphicOnOpen F V) (n : ℕ)
    {z : InfinitePlace F → ℂ} (hz : z ∈ V) : (f ^ n).eval hz = f.eval hz ^ n := by
  change (f.1 ^ n) ⟨z, hz⟩ = (f.1 ⟨z, hz⟩) ^ n
  simp [Pi.pow_apply]

@[simp]
theorem HolomorphicOnOpen.eval_one {z : InfinitePlace F → ℂ} (hz : z ∈ V) :
    (1 : HolomorphicOnOpen F V).eval hz = 1 := rfl

@[simp]
theorem HolomorphicOnOpen.eval_zero {z : InfinitePlace F → ℂ} (hz : z ∈ V) :
    (0 : HolomorphicOnOpen F V).eval hz = 0 := rfl

/-- Restriction of a global `HolomorphicHalfSpaceRing F` function to `V ⊆ halfSpaceSet F`. -/
def HolomorphicOnOpen.ofHalfSpace (hV_sub : V ⊆ halfSpaceSet F) :
    HolomorphicHalfSpaceRing F →ₐ[ℂ] HolomorphicOnOpen F V where
  toFun f := ⟨fun z ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (z.1 w)),
    ((f.2 : DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦
      f.1 (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F)).mono hV_sub).congr
      fun _ hz ↦ extendZero_apply_of_mem V hz⟩
  map_one' := by ext z; rfl
  map_mul' f g := by ext z; rfl
  map_zero' := by ext z; rfl
  map_add' f g := by ext z; rfl
  commutes' c := by ext z; rfl

end OpenHolomorphicAlg

section OpenLine

variable {F : Type} [Field F] [NumberField F]

/-- Linear complex path `z ↦ (1 - z) • z₀ + z • z₁` in `InfinitePlace F → ℂ`. -/
def openLineVec (z₀ z₁ : InfinitePlace F → ℂ) (t : ℂ) : InfinitePlace F → ℂ :=
  (1 - t) • z₀ + t • z₁

omit [NumberField F] in
private lemma openLineVec_zero (z₀ z₁ : InfinitePlace F → ℂ) :
    openLineVec z₀ z₁ 0 = z₀ := by
  simp [openLineVec]

omit [NumberField F] in
private lemma openLineVec_one (z₀ z₁ : InfinitePlace F → ℂ) :
    openLineVec z₀ z₁ 1 = z₁ := by
  simp [openLineVec]

private lemma openLineVec_differentiable (z₀ z₁ : InfinitePlace F → ℂ) :
    Differentiable ℂ (openLineVec z₀ z₁) :=
  ((differentiable_const (1 : ℂ)).sub differentiable_id).smul_const z₀ |>.add
    (differentiable_id.smul_const z₁)

private lemma openLineVec_mem_ball {z₀ z₁ : InfinitePlace F → ℂ} {ε : ℝ}
    (_hz₁ : z₁ ∈ Metric.ball z₀ ε) (hne : z₁ ≠ z₀) {t : ℂ}
    (ht : t ∈ Metric.ball (0 : ℂ) (ε / ‖z₁ - z₀‖)) :
    openLineVec z₀ z₁ t ∈ Metric.ball z₀ ε := by
  have hpos : 0 < ‖z₁ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hsub : openLineVec z₀ z₁ t - z₀ = t • (z₁ - z₀) := by
    simp only [openLineVec, sub_smul, one_smul, smul_sub]
    abel
  rw [Metric.mem_ball, dist_eq_norm, hsub, norm_smul]
  have ht_lt : ‖t‖ < ε / ‖z₁ - z₀‖ := by simpa [Metric.mem_ball, dist_zero_right] using ht
  exact (lt_div_iff₀ hpos).mp ht_lt

/-- Restriction of `f : HolomorphicOnOpen F V` to `openLineVec z₀ z₁`. -/
def restrictLineOpen (V : Set (InfinitePlace F → ℂ)) (z₀ z₁ : InfinitePlace F → ℂ)
    (f : HolomorphicOnOpen F V) (t : ℂ) : ℂ :=
  f.toFun (openLineVec z₀ z₁ t)

private lemma restrictLineOpen_analyticOnNhd {V : Set (InfinitePlace F → ℂ)}
    (hV_open : IsOpen V) {z₀ z₁ : InfinitePlace F → ℂ} {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : ∀ t ∈ Ω, openLineVec z₀ z₁ t ∈ V) (f : HolomorphicOnOpen F V) :
    AnalyticOnNhd ℂ (restrictLineOpen V z₀ z₁ f) Ω := by
  have hdiff : DifferentiableOn ℂ (restrictLineOpen V z₀ z₁ f) Ω := fun t ht ↦ by
    have hf_diff : DifferentiableOn ℂ f.toFun V := f.2
    have hf_at : DifferentiableAt ℂ f.toFun (openLineVec z₀ z₁ t) :=
      (hf_diff (openLineVec z₀ z₁ t) (hΩ_sub t ht)).differentiableAt
        (hV_open.mem_nhds (hΩ_sub t ht))
    exact (hf_at.comp t (openLineVec_differentiable z₀ z₁ t)).differentiableWithinAt
  exact hdiff.analyticOnNhd hΩ_open

end OpenLine

section CodimOneOpenDivisibility

variable {F : Type} [Field F] [NumberField F]

/-- **Open-Domain Convex-Ball Codimension-1 Regularity Criterion:**
on a normal Noetherian `ℂ`-domain `B` equipped with `ev : B →ₐ[ℂ] HolomorphicOnOpen F V`
for an open set `V ⊆ (InfinitePlace F → ℂ)` satisfying local ball nonvanishing (`hev_loc`) and
height-1 divisor witnessing (`hdiv`), `ev a = ev b * f` (`b ≠ 0`) implies `b ∣ a` in `B`. -/
theorem dvd_of_codimOne_open_eval {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra ℂ B]
    {V : Set (InfinitePlace F → ℂ)} (hV_open : IsOpen V)
    (ev : B →ₐ[ℂ] HolomorphicOnOpen F V)
    (hev_loc : ∀ x : B, x ≠ 0 → ∀ z₀ ∈ V, ∀ ε > 0,
      ∃ z₁ ∈ Metric.ball z₀ ε, ∃ hz₁ : z₁ ∈ V, (ev x).eval hz₁ ≠ 0)
    {a b : B} (hb : b ≠ 0) (f : HolomorphicOnOpen F V) (heq : ev a = ev b * f)
    (hdiv : ∀ (P' : Ideal B) [P'.IsPrime], P'.height = 1 → b ∈ P' →
      ∀ t_el : B, t_el ∉ P' →
        ∃ (z₀ : InfinitePlace F → ℂ) (hz₀ : z₀ ∈ V),
          (∀ p ∈ P', (ev p).eval hz₀ = 0) ∧ (ev t_el).eval hz₀ ≠ 0) :
    b ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact dvd_zero b
  refine dvd_of_codimOne_regular hb fun P' hP' hht ↦ ?_
  have : P'.IsPrime := hP'
  by_cases hbP : b ∈ P'
  · let B_P := Localization.AtPrime P'
    have : IsDomain B_P := IsLocalization.isDomain_localization P'.primeCompl_le_nonZeroDivisors
    have : IsLocalRing B_P := IsLocalization.AtPrime.isLocalRing B_P P'
    have : IsDiscreteValuationRing B_P :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hht B_P
    obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible B_P
    obtain ⟨⟨π, sπ⟩, hsπ⟩ := IsLocalization.surj P'.primeCompl π₀
    have hπ_max : algebraMap B B_P π ∈ IsLocalRing.maximalIdeal B_P := by
      have hπ₀_max : π₀ ∈ IsLocalRing.maximalIdeal B_P :=
        (IsLocalRing.mem_maximalIdeal π₀).mpr hπ₀.not_isUnit
      rw [← hsπ]
      exact (IsLocalRing.maximalIdeal B_P).mul_mem_right _ hπ₀_max
    have hπ_P : π ∈ P' := by
      by_contra hnot
      exact (IsLocalRing.mem_maximalIdeal _).mp hπ_max
        (IsLocalization.map_units B_P (⟨π, hnot⟩ : P'.primeCompl))
    have hπ_irr : Irreducible (algebraMap B B_P π) := by
      rw [← hsπ]
      exact Associated.irreducible ⟨(IsLocalization.map_units B_P sπ).unit, rfl⟩ hπ₀
    have hπ_ne : π ≠ 0 := fun h0 ↦ hπ_irr.ne_zero (by simp [h0])
    have ha_loc : algebraMap B B_P a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors)).mpr ha
    have hb_loc : algebraMap B B_P b ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors)).mpr hb
    obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_loc hπ_irr
    obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_loc hπ_irr
    obtain ⟨⟨ua_num, sa⟩, hsa⟩ := IsLocalization.surj P'.primeCompl (ua : B_P)
    obtain ⟨⟨ub_num, sb⟩, hsb⟩ := IsLocalization.surj P'.primeCompl (ub : B_P)
    have h_notP {u : B_Pˣ} {num : B} {s : P'.primeCompl}
        (hs : (u : B_P) * algebraMap B B_P s.1 = algebraMap B B_P num) : num ∉ P' := by
      intro hmem
      have hmax : algebraMap B B_P num ∈ IsLocalRing.maximalIdeal B_P := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P' B_P]
        exact Ideal.mem_map_of_mem _ hmem
      rw [← hs] at hmax
      exact (IsLocalRing.mem_maximalIdeal _).mp hmax
        ((Units.isUnit u).mul (IsLocalization.map_units B_P s))
    have ha_rel : sa.1 * a = ua_num * π ^ m := by
      apply IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, map_pow, hua]
      linear_combination (algebraMap B B_P π ^ m) * hsa
    have hb_rel : sb.1 * b = ub_num * π ^ n := by
      apply IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors
      rw [map_mul, map_mul, map_pow, hub]
      linear_combination (algebraMap B B_P π ^ n) * hsb
    let t_el : B := sa.1 * sb.1 * ua_num * ub_num
    have ht_notP : t_el ∉ P' :=
      P'.primeCompl.mul_mem
        (P'.primeCompl.mul_mem (P'.primeCompl.mul_mem sa.2 sb.2) (h_notP hsa)) (h_notP hsb)
    obtain ⟨z₀, hz₀, hz₀_P, hz₀_t⟩ := hdiv P' hht hbP t_el ht_notP
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀
    obtain ⟨z₁, hz₁_ball, hz₁, hz₁_π⟩ := hev_loc π hπ_ne z₀ hz₀ ε hε
    have hne : z₁ ≠ z₀ := fun h ↦ by
      subst h
      exact hz₁_π (hz₀_P π hπ_P)
    let r : ℝ := ε / ‖z₁ - z₀‖
    have hr_one : 1 < r := by
      have hdist : ‖z₁ - z₀‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁_ball
      have hpos : 0 < ‖z₁ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      exact (one_lt_div hpos).mpr hdist
    let Ω : Set ℂ := Metric.ball (0 : ℂ) r
    have hΩ_open : IsOpen Ω := Metric.isOpen_ball
    have hΩ_pre : IsPreconnected Ω := (convex_ball (0 : ℂ) r).isPreconnected
    have h0Ω : (0 : ℂ) ∈ Ω := Metric.mem_ball_self (zero_lt_one.trans hr_one)
    have h1Ω : (1 : ℂ) ∈ Ω := by simpa [Ω, Metric.mem_ball, dist_zero_right] using hr_one
    have hΩ_sub : ∀ t ∈ Ω, openLineVec z₀ z₁ t ∈ V := fun t ht ↦
      hball_sub (openLineVec_mem_ball hz₁_ball hne ht)
    have han (g : HolomorphicOnOpen F V) : AnalyticAt ℂ (restrictLineOpen V z₀ z₁ g) 0 :=
      restrictLineOpen_analyticOnNhd hV_open hΩ_open hΩ_sub g 0 h0Ω
    have hline_mul (g h : HolomorphicOnOpen F V) :
        restrictLineOpen V z₀ z₁ (g * h) =ᶠ[𝓝 (0 : ℂ)]
          restrictLineOpen V z₀ z₁ g * restrictLineOpen V z₀ z₁ h := by
      filter_upwards [hΩ_open.mem_nhds h0Ω] with t ht
      have hmem := hΩ_sub t ht
      change (g * h).toFun (openLineVec z₀ z₁ t) =
        g.toFun (openLineVec z₀ z₁ t) * h.toFun (openLineVec z₀ z₁ t)
      rw [HolomorphicOnOpen.toFun_of_mem hmem, HolomorphicOnOpen.toFun_of_mem hmem,
        HolomorphicOnOpen.toFun_of_mem hmem, HolomorphicOnOpen.eval_mul]
    have hline_pow (g : HolomorphicOnOpen F V) (k : ℕ) :
        restrictLineOpen V z₀ z₁ (g ^ k) =ᶠ[𝓝 (0 : ℂ)]
          (restrictLineOpen V z₀ z₁ g) ^ k := by
      filter_upwards [hΩ_open.mem_nhds h0Ω] with t ht
      have hmem := hΩ_sub t ht
      change (g ^ k).toFun (openLineVec z₀ z₁ t) = (g.toFun (openLineVec z₀ z₁ t)) ^ k
      rw [HolomorphicOnOpen.toFun_of_mem hmem, HolomorphicOnOpen.toFun_of_mem hmem,
        HolomorphicOnOpen.eval_pow]
    have hord_zero {x : B} (hx : (ev x).eval hz₀ ≠ 0) :
        analyticOrderAt (restrictLineOpen V z₀ z₁ (ev x)) 0 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (by
        simpa [restrictLineOpen, openLineVec_zero, HolomorphicOnOpen.toFun_of_mem hz₀] using hx))
    have ht_vals : (ev sa.1).eval hz₀ ≠ 0 ∧ (ev sb.1).eval hz₀ ≠ 0 ∧
        (ev ua_num).eval hz₀ ≠ 0 ∧ (ev ub_num).eval hz₀ ≠ 0 := by
      have hmul : (ev sa.1).eval hz₀ * (ev sb.1).eval hz₀ *
          (ev ua_num).eval hz₀ * (ev ub_num).eval hz₀ ≠ 0 := by
        simpa [t_el, map_mul] using hz₀_t
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hmul
    have hπ_anOn : AnalyticOnNhd ℂ (restrictLineOpen V z₀ z₁ (ev π)) Ω :=
      restrictLineOpen_analyticOnNhd hV_open hΩ_open hΩ_sub (ev π)
    have hπ_ne_top : analyticOrderAt (restrictLineOpen V z₀ z₁ (ev π)) 0 ≠ ⊤ := fun htop ↦
      hz₁_π <| by
        have hval := hπ_anOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre h0Ω
          (analyticOrderAt_eq_top.mp htop) h1Ω
        simpa [restrictLineOpen, openLineVec_one, HolomorphicOnOpen.toFun_of_mem hz₁] using hval
    have hπ_ne_zero : analyticOrderAt (restrictLineOpen V z₀ z₁ (ev π)) 0 ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨han (ev π), by
        simpa [restrictLineOpen, openLineVec_zero, HolomorphicOnOpen.toFun_of_mem hz₀] using
          hz₀_P π hπ_P⟩
    let kπ : ℕ := (analyticOrderAt (restrictLineOpen V z₀ z₁ (ev π)) 0).toNat
    have hkπ_eq : (kπ : ℕ∞) = analyticOrderAt (restrictLineOpen V z₀ z₁ (ev π)) 0 :=
      ENat.natCast_toNat hπ_ne_top
    have hkπ_pos : 0 < kπ := by
      by_contra h0
      have hk0 : kπ = 0 := by omega
      rw [hk0, Nat.cast_zero] at hkπ_eq
      exact hπ_ne_zero hkπ_eq.symm
    have hord_a : analyticOrderAt (restrictLineOpen V z₀ z₁ (ev a)) 0 = (m * kπ : ℕ) := by
      have h1 : restrictLineOpen V z₀ z₁ (ev sa.1) * restrictLineOpen V z₀ z₁ (ev a) =ᶠ[𝓝 0]
          restrictLineOpen V z₀ z₁ (ev ua_num) * (restrictLineOpen V z₀ z₁ (ev π)) ^ m := by
        have hsa_mul := hline_mul (ev sa.1) (ev a)
        have hua_mul := hline_mul (ev ua_num) (ev π ^ m)
        have hpow_m := hline_pow (ev π) m
        filter_upwards [hsa_mul, hua_mul, hpow_m] with t h1t h2t h3t
        have hmul_eq : ev sa.1 * ev a = ev ua_num * (ev π) ^ m := by
          rw [← map_mul, ha_rel, map_mul, map_pow]
        change (restrictLineOpen V z₀ z₁ (ev sa.1) * restrictLineOpen V z₀ z₁ (ev a)) t =
          (restrictLineOpen V z₀ z₁ (ev ua_num) * (restrictLineOpen V z₀ z₁ (ev π)) ^ m) t
        rw [← h1t, hmul_eq, h2t]
        exact congrArg (restrictLineOpen V z₀ z₁ (ev ua_num) t * ·) h3t
      have h2 := analyticOrderAt_congr h1
      rw [analyticOrderAt_mul (han _) (han _),
        analyticOrderAt_mul (han _) ((han _).pow m),
        analyticOrderAt_pow (han _),
        hord_zero ht_vals.1, hord_zero ht_vals.2.2.1, zero_add, zero_add, ← hkπ_eq] at h2
      simpa [Nat.cast_mul] using h2
    have hord_b : analyticOrderAt (restrictLineOpen V z₀ z₁ (ev b)) 0 = (n * kπ : ℕ) := by
      have h1 : restrictLineOpen V z₀ z₁ (ev sb.1) * restrictLineOpen V z₀ z₁ (ev b) =ᶠ[𝓝 0]
          restrictLineOpen V z₀ z₁ (ev ub_num) * (restrictLineOpen V z₀ z₁ (ev π)) ^ n := by
        have hsb_mul := hline_mul (ev sb.1) (ev b)
        have hub_mul := hline_mul (ev ub_num) (ev π ^ n)
        have hpow_n := hline_pow (ev π) n
        filter_upwards [hsb_mul, hub_mul, hpow_n] with t h1t h2t h3t
        have hmul_eq : ev sb.1 * ev b = ev ub_num * (ev π) ^ n := by
          rw [← map_mul, hb_rel, map_mul, map_pow]
        change (restrictLineOpen V z₀ z₁ (ev sb.1) * restrictLineOpen V z₀ z₁ (ev b)) t =
          (restrictLineOpen V z₀ z₁ (ev ub_num) * (restrictLineOpen V z₀ z₁ (ev π)) ^ n) t
        rw [← h1t, hmul_eq, h2t]
        exact congrArg (restrictLineOpen V z₀ z₁ (ev ub_num) t * ·) h3t
      have h2 := analyticOrderAt_congr h1
      rw [analyticOrderAt_mul (han _) (han _),
        analyticOrderAt_mul (han _) ((han _).pow n),
        analyticOrderAt_pow (han _),
        hord_zero ht_vals.2.1, hord_zero ht_vals.2.2.2, zero_add, zero_add, ← hkπ_eq] at h2
      simpa [Nat.cast_mul] using h2
    have hle_ord : analyticOrderAt (restrictLineOpen V z₀ z₁ (ev b)) 0 ≤
        analyticOrderAt (restrictLineOpen V z₀ z₁ (ev a)) 0 := by
      have h1 : restrictLineOpen V z₀ z₁ (ev a) =ᶠ[𝓝 0]
          restrictLineOpen V z₀ z₁ (ev b) * restrictLineOpen V z₀ z₁ f := by
        filter_upwards [hline_mul (ev b) f] with t ht
        rw [heq]
        exact ht
      rw [analyticOrderAt_congr h1, analyticOrderAt_mul (han _) (han _)]
      exact le_self_add
    rw [hord_b, hord_a, Nat.cast_le] at hle_ord
    have hnm : n ≤ m := Nat.le_of_mul_le_mul_right hle_ord hkπ_pos
    have hdiv_loc : algebraMap B B_P b ∣ algebraMap B B_P a := by
      refine ⟨(ua * ub⁻¹ : B_Pˣ) * (algebraMap B B_P π) ^ (m - n), ?_⟩
      rw [hua, hub, show (algebraMap B B_P π) ^ m =
        (algebraMap B B_P π) ^ n * (algebraMap B B_P π) ^ (m - n) by
        rw [← pow_add, Nat.add_sub_cancel' hnm]]
      have hinv : (ub : B_P) * ((ub⁻¹ : B_Pˣ) : B_P) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (ua : B_P) * ((algebraMap B B_P π) ^ n * (algebraMap B B_P π) ^ (m - n))
          = (ua : B_P) * ((ub : B_P) * ((ub⁻¹ : B_Pˣ) : B_P)) *
              ((algebraMap B B_P π) ^ n * (algebraMap B B_P π) ^ (m - n)) := by rw [hinv, mul_one]
        _ = (ub : B_P) * (algebraMap B B_P π) ^ n *
              ((ua * ub⁻¹ : B_Pˣ) * (algebraMap B B_P π) ^ (m - n)) := by
            push_cast; ring
    rcases hdiv_loc with ⟨q, hq⟩
    obtain ⟨⟨r_num, s⟩, hrs⟩ := IsLocalization.surj P'.primeCompl q
    refine ⟨s.1, s.2, r_num, IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors ?_⟩
    rw [map_mul, map_mul, hq, mul_left_comm, mul_comm (algebraMap B B_P s.1) q, hrs]
  · exact ⟨b, hbP, a, rfl⟩

end CodimOneOpenDivisibility

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
