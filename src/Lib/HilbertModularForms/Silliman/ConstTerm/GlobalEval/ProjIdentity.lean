module

public import Lib.HilbertModularForms.Analytic.HalfSpace
public import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Projective Identity Principle for Holomorphic Families (`GlobalEval/ProjIdentity`)

1. `isPreconnected_halfSpaceSet`: `halfSpaceSet F` is convex, hence preconnected.
2. `eqOn_of_holomorphicAt_isProjEmbedding`: two holomorphic families into a projectively embedded
   scheme over a preconnected open `Ω ⊆ (InfinitePlace F → ℂ)` with matching base projection that
   agree near one point agree everywhere on `Ω`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace Topology
open Lib.HilbertModularForms New New.LineBundle
open scoped Classical Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section ProjectiveIdentityPrinciple

variable {F : Type} [Field F] [NumberField F]

/-- `halfSpaceSet F` is convex, hence preconnected. -/
theorem isPreconnected_halfSpaceSet : IsPreconnected (halfSpaceSet F) := by
  have hconv : Convex ℝ (halfSpaceSet F) := fun x hx y hy a b ha hb hab w ↦ by
    change 0 < (a • x w + b • y w).im
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using hy w
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx w)) (mul_nonneg hb (hy w).le)
  exact hconv.isPreconnected

/-- Identity principle for holomorphic families into a projectively embedded scheme: if two
holomorphic families `φ₁, φ₂` over a preconnected open `Ω ⊆ (InfinitePlace F → ℂ)` share the same
base image and agree near one point `z₀ ∈ Ω`, they agree everywhere on `Ω`. -/
theorem eqOn_of_holomorphicAt_isProjEmbedding {X S : Scheme.{0}} {ι : Type} [Finite ι]
    {L : LineBundle X ι} {s : X ⟶ S} (hL : L.IsProjEmbedding s)
    {Ω : Set (InfinitePlace F → ℂ)} (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    {φ₁ φ₂ : (InfinitePlace F → ℂ) → (Spec (.of ℂ) ⟶ X)}
    (hφ₁ : ∀ z ∈ Ω, New.HolomorphicAt φ₁ z) (hφ₂ : ∀ z ∈ Ω, New.HolomorphicAt φ₂ z)
    (h_base : ∀ z ∈ Ω, φ₁ z ≫ s = φ₂ z ≫ s)
    {z₀ : InfinitePlace F → ℂ} (hz₀ : z₀ ∈ Ω) (h_ev : ∀ᶠ z in 𝓝 z₀, φ₁ z = φ₂ z) :
    ∀ z ∈ Ω, φ₁ z = φ₂ z := by
  let T : Set (InfinitePlace F → ℂ) := {z ∈ Ω | ∀ᶠ w in 𝓝 z, φ₁ w = φ₂ w}
  have hT_open : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    intro z ⟨hzΩ, hz_ev⟩
    filter_upwards [hΩ_open.mem_nhds hzΩ, eventually_eventually_nhds.mpr hz_ev] with w hwΩ hw_ev
    exact ⟨hwΩ, hw_ev⟩
  have hT_closed_in_Ω : Ω ∩ closure T ⊆ T := by
    rintro z₁ ⟨hz₁Ω, hz₁_cl⟩
    obtain ⟨p₁, hp₁_an, hp₁_hc⟩ := (hφ₁ z₁ hz₁Ω).exists_isHomogeneousCoords hL.isLinearSystem
    obtain ⟨p₂, hp₂_an, hp₂_hc⟩ := (hφ₂ z₁ hz₁Ω).exists_isHomogeneousCoords hL.isLinearSystem
    have h_all : ∀ᶠ w in 𝓝 z₁, w ∈ Ω ∧
        (∀ i, AnalyticAt ℂ (p₁ · i) w) ∧ (∀ i, AnalyticAt ℂ (p₂ · i) w) ∧
        L.IsHomogeneousCoords (φ₁ w) (p₁ w) ∧ L.IsHomogeneousCoords (φ₂ w) (p₂ w) := by
      filter_upwards [hΩ_open.mem_nhds hz₁Ω,
        eventually_all.mpr fun i ↦ (hp₁_an i).eventually_analyticAt,
        eventually_all.mpr fun i ↦ (hp₂_an i).eventually_analyticAt,
        hp₁_hc, hp₂_hc] with w hwΩ h1 h2 hc1 hc2
      exact ⟨hwΩ, h1, h2, hc1, hc2⟩
    obtain ⟨ε, hε_pos, hε⟩ := Metric.eventually_nhds_iff.mp h_all
    obtain ⟨z₂, hz₂T, hdist⟩ := Metric.mem_closure_iff.mp hz₁_cl ε hε_pos
    have hz₂_ball : z₂ ∈ Metric.ball z₁ ε := by rw [Metric.mem_ball, dist_comm]; exact hdist
    have hcross : ∀ (i j : ι) (w : InfinitePlace F → ℂ), w ∈ Metric.ball z₁ ε →
        p₁ w i * p₂ w j - p₁ w j * p₂ w i = 0 := by
      intro i j
      have hAn : AnalyticOnNhd ℂ (fun w ↦ p₁ w i * p₂ w j - p₁ w j * p₂ w i) (Metric.ball z₁ ε) :=
        fun w hw ↦
          (((hε hw).2.1 i).mul ((hε hw).2.2.1 j)).sub (((hε hw).2.1 j).mul ((hε hw).2.2.1 i))
      have hev_z₂ : (fun w ↦ p₁ w i * p₂ w j - p₁ w j * p₂ w i) =ᶠ[𝓝 z₂] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz₂_ball, hz₂T.2] with w hw heq
        have hc1 := (hε hw).2.2.2.1
        have hc2 : L.IsHomogeneousCoords (φ₁ w) (p₂ w) := heq ▸ (hε hw).2.2.2.2
        obtain ⟨k, hk1⟩ := hc1.exists_ne_zero
        have hL_k : LandsIn (φ₁ w) (L.opens k) := (hc1.landsIn_iff_isUnit k).mpr hk1.isUnit
        have hk2 : p₂ w k ≠ 0 := ((hc2.landsIn_iff_isUnit k).mp hL_k).ne_zero
        have hi : p₁ w i * (p₁ w k)⁻¹ = p₂ w i * (p₂ w k)⁻¹ := by
          have h1 := hc1.transition_eq_mul_inverse (j := k) hk1.isUnit i
          have h2 := hc2.transition_eq_mul_inverse (j := k) hk2.isUnit i
          rw [Ring.inverse_eq_inv'] at h1 h2; exact h1.symm.trans h2
        have hj : p₁ w j * (p₁ w k)⁻¹ = p₂ w j * (p₂ w k)⁻¹ := by
          have h1 := hc1.transition_eq_mul_inverse (j := k) hk1.isUnit j
          have h2 := hc2.transition_eq_mul_inverse (j := k) hk2.isUnit j
          rw [Ring.inverse_eq_inv'] at h1 h2; exact h1.symm.trans h2
        have hpi := congrArg (· * p₁ w k * p₂ w k) hi
        have hpj := congrArg (· * p₁ w k * p₂ w k) hj
        field_simp [hk1, hk2] at hpi hpj
        have hmul : (p₁ w i * p₂ w j - p₁ w j * p₂ w i) * (p₁ w k * p₂ w k) = 0 := by
          linear_combination p₂ w j * p₁ w k * hpi - p₂ w i * p₁ w k * hpj
        exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hk1 hk2)
      exact hAn.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball z₁ ε).isPreconnected
        hz₂_ball hev_z₂
    refine ⟨hz₁Ω, ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε_pos)] with w hw
    have hc1 := (hε hw).2.2.2.1
    have hc2 := (hε hw).2.2.2.2
    obtain ⟨k, hk1⟩ := hc1.exists_ne_zero
    obtain ⟨l, hl2⟩ := hc2.exists_ne_zero
    have hk2 : p₂ w k ≠ 0 := by
      intro hk0
      have h0 := hcross k l w hw
      rw [hk0, mul_zero, sub_zero] at h0
      exact mul_ne_zero hk1 hl2 h0
    have hsmul : (p₁ w k * (p₂ w k)⁻¹) • p₂ w = p₁ w := by
      funext i
      have h0 := sub_eq_zero.mp (hcross i k w hw)
      change p₁ w k * (p₂ w k)⁻¹ * p₂ w i = p₁ w i
      field_simp [hk2]
      linear_combination -h0
    have hc2' : L.IsHomogeneousCoords (φ₂ w) (p₁ w) := by
      rw [← hsmul]
      exact hc2.smul (mul_ne_zero hk1 (inv_ne_zero hk2)).isUnit
    exact hL.eq_of_isHomogeneousCoords (h_base w (hε hw).1) hc1 hc2'
      ⟨k, (hc1.landsIn_iff_isUnit k).mpr hk1.isUnit⟩
  have hΩ_sub : Ω ⊆ T ∪ (closure T)ᶜ := fun z hz ↦ by
    by_cases h : z ∈ closure T
    · exact Or.inl (hT_closed_in_Ω ⟨hz, h⟩)
    · exact Or.inr h
  have hsubT : Ω ⊆ T :=
    hΩ_conn.subset_left_of_subset_union hT_open isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun z hzT hzn ↦ hzn (subset_closure hzT))
      hΩ_sub ⟨z₀, hz₀, hz₀, h_ev⟩
  exact fun z hz ↦ (hsubT hz).2.self_of_nhds

end ProjectiveIdentityPrinciple

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
