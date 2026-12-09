module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
import Lib.HilbertModularForms.Geometry.Engine.GAGASheetBridge
import Mathlib.Analysis.Analytic.Order
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Codimension-1 Convex Straight-Line Analytic Regularity (`dvd_of_codimOne_halfSpace_eval`)

Proves the straight-line analytic divisibility criterion on any normal Noetherian `ℂ`-domain `B`
equipped with an injective holomorphic evaluation `ev : B →ₐ[ℂ] HolomorphicHalfSpaceRing F`:
if `ev a = ev b * f` and every height-1 prime `P' ⊂ B` containing `b` admits a complex half-space
point `τ₀ ∈ ℍ^F` vanishing on `P'` and nonvanishing on any prescribed `t ∉ P'`, then `b ∣ a` in
`B`.

Using convexity of `halfSpaceSet F`, the 1-variable complex line `z ↦ (1 - z) • τ₀ + z • τ₁`
connecting `τ₀` to a point `τ₁` where `ev π ≠ 0` stays inside `halfSpaceSet F` on a connected open
neighborhood of `[0, 1] ⊂ ℂ`; comparing `analyticOrderAt` at `z = 0` yields `n ≤ m` in the DVR
`Localization.AtPrime P'` without needing smoothness of `V(P')`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

section HalfSpaceLine

variable {F : Type} [Field F] [NumberField F]

/-- Linear complex path `z ↦ (1 - z) • τ₀ + z • τ₁` in `InfinitePlace F → ℂ`. -/
def halfSpaceLine (τ₀ τ₁ : HilbertHalfSpace F) (z : ℂ) : InfinitePlace F → ℂ :=
  fun w ↦ (1 - z) * (τ₀ w : ℂ) + z * (τ₁ w : ℂ)

private lemma halfSpaceLine_zero (τ₀ τ₁ : HilbertHalfSpace F) :
    halfSpaceLine τ₀ τ₁ 0 = fun w ↦ (τ₀ w : ℂ) := by
  ext w; simp [halfSpaceLine]

private lemma halfSpaceLine_one (τ₀ τ₁ : HilbertHalfSpace F) :
    halfSpaceLine τ₀ τ₁ 1 = fun w ↦ (τ₁ w : ℂ) := by
  ext w; simp [halfSpaceLine]

private lemma halfSpaceLine_differentiable (τ₀ τ₁ : HilbertHalfSpace F) :
    Differentiable ℂ (halfSpaceLine τ₀ τ₁) :=
  differentiable_pi.mpr fun w ↦
    ((differentiable_const (1 : ℂ)).sub differentiable_id).mul_const (τ₀ w : ℂ) |>.add
      (differentiable_id.mul_const (τ₁ w : ℂ))

private lemma halfSpaceLine_mem_of_unitInterval (τ₀ τ₁ : HilbertHalfSpace F)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    halfSpaceLine τ₀ τ₁ (t : ℂ) ∈ halfSpaceSet F := by
  intro w
  have him : (halfSpaceLine τ₀ τ₁ (t : ℂ) w).im = (1 - t) * (τ₀ w).im + t * (τ₁ w).im := by
    simp only [halfSpaceLine, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul,
      add_zero, UpperHalfPlane.coe_im]
  rw [him]
  have h0 : 0 < (τ₀ w).im := (τ₀ w).im_pos
  have h1 : 0 < (τ₁ w).im := (τ₁ w).im_pos
  rcases eq_or_lt_of_le ht0 with rfl | hpos
  · linarith
  · have hnonneg : 0 ≤ (1 - t) * (τ₀ w).im := mul_nonneg (sub_nonneg.mpr ht1) h0.le
    linarith [mul_pos hpos h1]

private lemma exists_connected_open_halfSpaceLine (τ₀ τ₁ : HilbertHalfSpace F) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : ℂ) ∈ Ω ∧ (1 : ℂ) ∈ Ω ∧
      ∀ z ∈ Ω, halfSpaceLine τ₀ τ₁ z ∈ halfSpaceSet F := by
  let S : Set ℂ := halfSpaceLine τ₀ τ₁ ⁻¹' halfSpaceSet F
  have hS_open : IsOpen S := isOpen_halfSpaceSet.preimage (halfSpaceLine_differentiable τ₀ τ₁).continuous
  let I : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc (0 : ℝ) 1
  have hI_sub : I ⊆ S := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact halfSpaceLine_mem_of_unitInterval τ₀ τ₁ ht0 ht1
  have hI_conn : IsConnected I :=
    isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1) |>.image _ Complex.continuous_ofReal.continuousOn
  have h0I : (0 : ℂ) ∈ I := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1I : (1 : ℂ) ∈ I := ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let Ω : Set ℂ := connectedComponentIn S (0 : ℂ)
  have hΩ_open : IsOpen Ω := hS_open.connectedComponentIn
  have hΩ_pre : IsPreconnected Ω := isPreconnected_connectedComponentIn
  have hI_le_Ω : I ⊆ Ω :=
    hI_conn.isPreconnected.subset_connectedComponentIn h0I hI_sub
  exact ⟨Ω, hΩ_open, hΩ_pre, hI_le_Ω h0I, hI_le_Ω h1I, fun z hz ↦ connectedComponentIn_subset S _ hz⟩

/-- Restriction of a holomorphic function `f : HolomorphicHalfSpaceRing F` to `halfSpaceLine τ₀ τ₁`. -/
def restrictLine (τ₀ τ₁ : HilbertHalfSpace F) (f : HolomorphicHalfSpaceRing F) (z : ℂ) : ℂ :=
  f.1 (fun w ↦ UpperHalfPlane.ofComplex (halfSpaceLine τ₀ τ₁ z w))

private lemma restrictLine_zero (τ₀ τ₁ : HilbertHalfSpace F) (f : HolomorphicHalfSpaceRing F) :
    restrictLine τ₀ τ₁ f 0 = f.1 τ₀ := by
  simp only [restrictLine, halfSpaceLine_zero]
  exact congrArg f.1 (funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos)

private lemma restrictLine_one (τ₀ τ₁ : HilbertHalfSpace F) (f : HolomorphicHalfSpaceRing F) :
    restrictLine τ₀ τ₁ f 1 = f.1 τ₁ := by
  simp only [restrictLine, halfSpaceLine_one]
  exact congrArg f.1 (funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos)

private lemma restrictLine_mul (τ₀ τ₁ : HilbertHalfSpace F) (f g : HolomorphicHalfSpaceRing F) :
    restrictLine τ₀ τ₁ (f * g) = restrictLine τ₀ τ₁ f * restrictLine τ₀ τ₁ g :=
  rfl

private lemma restrictLine_pow (τ₀ τ₁ : HilbertHalfSpace F) (f : HolomorphicHalfSpaceRing F)
    (n : ℕ) :
    restrictLine τ₀ τ₁ (f ^ n) = (restrictLine τ₀ τ₁ f) ^ n := by
  induction n with
  | zero => ext z; simp [restrictLine]
  | succ n ih => rw [pow_succ, pow_succ, restrictLine_mul, ih]

private lemma restrictLine_analyticOnNhd (τ₀ τ₁ : HilbertHalfSpace F)
    (f : HolomorphicHalfSpaceRing F) {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_sub : ∀ z ∈ Ω, halfSpaceLine τ₀ τ₁ z ∈ halfSpaceSet F) :
    AnalyticOnNhd ℂ (restrictLine τ₀ τ₁ f) Ω := by
  have hdiff : DifferentiableOn ℂ (restrictLine τ₀ τ₁ f) Ω := by
    intro z hz
    have hf_at : DifferentiableWithinAt ℂ
        (fun u : InfinitePlace F → ℂ ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (u w)))
        (halfSpaceSet F) (halfSpaceLine τ₀ τ₁ z) :=
      f.2 (halfSpaceLine τ₀ τ₁ z) (hΩ_sub z hz)
    have hf_diff : DifferentiableAt ℂ
        (fun u : InfinitePlace F → ℂ ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (u w)))
        (halfSpaceLine τ₀ τ₁ z) :=
      hf_at.differentiableAt (isOpen_halfSpaceSet.mem_nhds (hΩ_sub z hz))
    exact (hf_diff.comp z (halfSpaceLine_differentiable τ₀ τ₁ z)).differentiableWithinAt
  exact hdiff.analyticOnNhd hΩ_open

end HalfSpaceLine

section CodimOneDivisibility

variable {F : Type} [Field F] [NumberField F]

/-- **Convex Straight-Line Codimension-1 Regularity Criterion:**
on a normal Noetherian `ℂ`-domain `B` with an injective holomorphic evaluation
`ev : B →ₐ[ℂ] HolomorphicHalfSpaceRing F`, if `ev a = ev b * f` (`b ≠ 0`) and every height-1 prime
`P' ⊂ B` containing `b` admits a point `τ₀ ∈ ℍ^F` vanishing on `P'` and nonvanishing on any given
`t ∉ P'`, then `b ∣ a` in `B`. -/
theorem dvd_of_codimOne_halfSpace_eval {B : Type*} [CommRing B] [IsDomain B]
    [IsNoetherianRing B] [IsIntegrallyClosed B] [Algebra ℂ B]
    (ev : B →ₐ[ℂ] HolomorphicHalfSpaceRing F) (hev_inj : Function.Injective ev)
    {a b : B} (hb : b ≠ 0) (f : HolomorphicHalfSpaceRing F) (heq : ev a = ev b * f)
    (hdiv : ∀ (P' : Ideal B) [P'.IsPrime], P'.height = 1 → b ∈ P' →
      ∀ t : B, t ∉ P' →
        ∃ τ₀ : HilbertHalfSpace F, (∀ p ∈ P', (ev p).1 τ₀ = 0) ∧ (ev t).1 τ₀ ≠ 0) :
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
      have hu : IsUnit (algebraMap B B_P sπ.1) := IsLocalization.map_units B_P sπ
      exact Associated.irreducible ⟨hu.unit, rfl⟩ hπ₀
    have hπ_ne : π ≠ 0 := fun h0 ↦ hπ_irr.ne_zero (by simp [h0])
    have ha_loc : algebraMap B B_P a ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors)).mpr ha
    have hb_loc : algebraMap B B_P b ≠ 0 :=
      (map_ne_zero_iff _ (IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors)).mpr hb
    obtain ⟨m, ua, hua⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha_loc hπ_irr
    obtain ⟨n, ub, hub⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_loc hπ_irr
    obtain ⟨⟨ua_num, sa⟩, hsa⟩ := IsLocalization.surj P'.primeCompl (ua : B_P)
    obtain ⟨⟨ub_num, sb⟩, hsb⟩ := IsLocalization.surj P'.primeCompl (ub : B_P)
    have hua_notP : ua_num ∉ P' := by
      intro hmem
      have hmax : algebraMap B B_P ua_num ∈ IsLocalRing.maximalIdeal B_P := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P' B_P]
        exact Ideal.mem_map_of_mem _ hmem
      rw [← hsa] at hmax
      exact (IsLocalRing.mem_maximalIdeal _).mp hmax
        ((Units.isUnit ua).mul (IsLocalization.map_units B_P sa))
    have hub_notP : ub_num ∉ P' := by
      intro hmem
      have hmax : algebraMap B B_P ub_num ∈ IsLocalRing.maximalIdeal B_P := by
        rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P' B_P]
        exact Ideal.mem_map_of_mem _ hmem
      rw [← hsb] at hmax
      exact (IsLocalRing.mem_maximalIdeal _).mp hmax
        ((Units.isUnit ub).mul (IsLocalization.map_units B_P sb))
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
        (P'.primeCompl.mul_mem (P'.primeCompl.mul_mem sa.2 sb.2) hua_notP) hub_notP
    obtain ⟨τ₀, hτ₀_P, hτ₀_t⟩ := hdiv P' hht hbP t_el ht_notP
    have hπ_ev_ne : ev π ≠ 0 := fun h0 ↦ hπ_ne (hev_inj (h0.trans (map_zero ev).symm))
    have hex_τ₁ : ∃ τ₁ : HilbertHalfSpace F, (ev π).1 τ₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hπ_ev_ne (Subtype.ext (funext h))
    obtain ⟨τ₁, hτ₁_ne⟩ := hex_τ₁
    obtain ⟨Ω, hΩ_open, hΩ_pre, h0Ω, h1Ω, hΩ_sub⟩ := exists_connected_open_halfSpaceLine τ₀ τ₁
    have han (g : HolomorphicHalfSpaceRing F) : AnalyticAt ℂ (restrictLine τ₀ τ₁ g) 0 :=
      restrictLine_analyticOnNhd τ₀ τ₁ g hΩ_open hΩ_sub 0 h0Ω
    have hord_ne_zero_of_val {x : B} (hx : (ev x).1 τ₀ ≠ 0) :
        analyticOrderAt (restrictLine τ₀ τ₁ (ev x)) 0 = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (by rwa [restrictLine_zero]))
    have ht_vals : (ev sa.1).1 τ₀ ≠ 0 ∧ (ev sb.1).1 τ₀ ≠ 0 ∧
        (ev ua_num).1 τ₀ ≠ 0 ∧ (ev ub_num).1 τ₀ ≠ 0 := by
      have hmul : (ev sa.1).1 τ₀ * (ev sb.1).1 τ₀ * (ev ua_num).1 τ₀ * (ev ub_num).1 τ₀ ≠ 0 := by
        simpa [t_el, map_mul] using hτ₀_t
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h0 <;> simp [h0] at hmul
    have hπ_anOn : AnalyticOnNhd ℂ (restrictLine τ₀ τ₁ (ev π)) Ω :=
      restrictLine_analyticOnNhd τ₀ τ₁ (ev π) hΩ_open hΩ_sub
    have hπ_ne_top : analyticOrderAt (restrictLine τ₀ τ₁ (ev π)) 0 ≠ ⊤ := fun htop ↦
      hτ₁_ne <| by
        rw [← restrictLine_one τ₀ τ₁ (ev π)]
        exact hπ_anOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre h0Ω
          (analyticOrderAt_eq_top.mp htop) h1Ω
    have hπ_ne_zero : analyticOrderAt (restrictLine τ₀ τ₁ (ev π)) 0 ≠ 0 :=
      analyticOrderAt_ne_zero.mpr ⟨han (ev π), by rw [restrictLine_zero]; exact hτ₀_P π hπ_P⟩
    let kπ : ℕ := (analyticOrderAt (restrictLine τ₀ τ₁ (ev π)) 0).toNat
    have hkπ_eq : (kπ : ℕ∞) = analyticOrderAt (restrictLine τ₀ τ₁ (ev π)) 0 :=
      ENat.natCast_toNat hπ_ne_top
    have hkπ_pos : 0 < kπ := by
      by_contra h0
      have hk0 : kπ = 0 := by omega
      rw [hk0, Nat.cast_zero] at hkπ_eq
      exact hπ_ne_zero hkπ_eq.symm
    have hord_a : analyticOrderAt (restrictLine τ₀ τ₁ (ev a)) 0 = (m * kπ : ℕ) := by
      have h1 : restrictLine τ₀ τ₁ (ev sa.1) * restrictLine τ₀ τ₁ (ev a) =
          restrictLine τ₀ τ₁ (ev ua_num) * (restrictLine τ₀ τ₁ (ev π)) ^ m := by
        rw [← restrictLine_mul, ← map_mul, ha_rel, map_mul, map_pow, restrictLine_mul,
          restrictLine_pow]
      have h2 := congrArg (fun g ↦ analyticOrderAt g 0) h1
      rw [analyticOrderAt_mul (han _) (han _),
        analyticOrderAt_mul (han _) ((han _).pow m),
        analyticOrderAt_pow (han _),
        hord_ne_zero_of_val ht_vals.1, hord_ne_zero_of_val ht_vals.2.2.1,
        zero_add, zero_add, ← hkπ_eq] at h2
      simpa [Nat.cast_mul] using h2
    have hord_b : analyticOrderAt (restrictLine τ₀ τ₁ (ev b)) 0 = (n * kπ : ℕ) := by
      have h1 : restrictLine τ₀ τ₁ (ev sb.1) * restrictLine τ₀ τ₁ (ev b) =
          restrictLine τ₀ τ₁ (ev ub_num) * (restrictLine τ₀ τ₁ (ev π)) ^ n := by
        rw [← restrictLine_mul, ← map_mul, hb_rel, map_mul, map_pow, restrictLine_mul,
          restrictLine_pow]
      have h2 := congrArg (fun g ↦ analyticOrderAt g 0) h1
      rw [analyticOrderAt_mul (han _) (han _),
        analyticOrderAt_mul (han _) ((han _).pow n),
        analyticOrderAt_pow (han _),
        hord_ne_zero_of_val ht_vals.2.1, hord_ne_zero_of_val ht_vals.2.2.2,
        zero_add, zero_add, ← hkπ_eq] at h2
      simpa [Nat.cast_mul] using h2
    have hle_ord : analyticOrderAt (restrictLine τ₀ τ₁ (ev b)) 0 ≤
        analyticOrderAt (restrictLine τ₀ τ₁ (ev a)) 0 := by
      have h1 : restrictLine τ₀ τ₁ (ev a) =
          restrictLine τ₀ τ₁ (ev b) * restrictLine τ₀ τ₁ f := by
        rw [heq, restrictLine_mul]
      rw [h1, analyticOrderAt_mul (han _) (han _)]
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
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj P'.primeCompl q
    refine ⟨s.1, s.2, r, IsLocalization.injective B_P P'.primeCompl_le_nonZeroDivisors ?_⟩
    rw [map_mul, map_mul, hq, mul_left_comm, mul_comm (algebraMap B B_P s.1) q, hrs]
  · exact ⟨b, hbP, a, rfl⟩

end CodimOneDivisibility

end Lib.HilbertModularForms.Silliman.Rationality
