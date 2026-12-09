module

public import Lib.HilbertModularForms.Geometry.Compactification.LagrangeSturmGAGA
public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipal

/-!
# Holomorphic Half-Space Integral Domain & `GradedModularRing` for `ClassicalPrincipalForms`

Constructs the integral domain `HolomorphicHalfSpaceRing F` of holomorphic functions on `ℍ^F`
(proving zero-divisor-freeness via 1D complex-line analytic uniqueness), proves `ClassicalPrincipalForms`
is closed under `1` and multiplication of weights, assembles a concrete `GradedModularRing` from
`SturmPrincipal.finrank_classicalPrincipalForms_isLittleO`, and instantiates algebraic dependence
for elementary Lagrange–Sturm GAGA.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open scoped nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F]

/-- The `ℂ`-subalgebra of holomorphic functions on the Hilbert upper half-space `ℍ^F`. -/
def holomorphicHalfSpaceSubalgebra (F : Type) [Field F] [NumberField F] :
    Subalgebra ℂ (HilbertHalfSpace F → ℂ) where
  carrier := {φ | IsHolomorphic φ}
  mul_mem' hφ hψ := hφ.mul hψ
  one_mem' := isHolomorphic_const 1
  add_mem' hφ hψ := hφ.add hψ
  zero_mem' := isHolomorphic_zero
  algebraMap_mem' c := isHolomorphic_const c

/-- The commutative `ℂ`-algebra of holomorphic functions on `ℍ^F`. -/
abbrev HolomorphicHalfSpaceRing (F : Type) [Field F] [NumberField F] : Type :=
  holomorphicHalfSpaceSubalgebra F

/-- `ClassicalPrincipalForms P k 𝔪 c` embedded as a `ℂ`-submodule of `HolomorphicHalfSpaceRing F`. -/
def classicalPrincipalSubmodule [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Submodule ℂ (HolomorphicHalfSpaceRing F) :=
  (ClassicalPrincipalForms P k 𝔪 c).comap (holomorphicHalfSpaceSubalgebra F).val.toLinearMap

private def classicalPrincipalEquiv [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    classicalPrincipalSubmodule P k 𝔪 c ≃ₗ[ℂ] ClassicalPrincipalForms P k 𝔪 c where
  toFun x := ⟨x.1.1, x.2⟩
  invFun y := ⟨⟨y.1, y.2.1.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mul_eq_zero_of_isHolomorphic {φ ψ : HilbertHalfSpace F → ℂ}
    (hφ : IsHolomorphic φ) (hψ : IsHolomorphic ψ) (h : ∀ z, φ z * ψ z = 0) :
    φ = 0 ∨ ψ = 0 := by
  by_contra! hne
  rcases hne with ⟨hφ0, hψ0⟩
  have hφ0' : ∃ z₀, φ z₀ ≠ 0 := by
    by_contra! hz
    exact hφ0 (funext hz)
  have hψ0' : ∃ z₁, ψ z₁ ≠ 0 := by
    by_contra! hz
    exact hψ0 (funext hz)
  rcases hφ0' with ⟨z₀, hz₀⟩
  rcases hψ0' with ⟨z₁, hz₁⟩
  let p₀ : InfinitePlace F → ℂ := fun w ↦ (z₀ w : ℂ)
  let p₁ : InfinitePlace F → ℂ := fun w ↦ (z₁ w : ℂ)
  let γ : ℂ → (InfinitePlace F → ℂ) := fun t w ↦ (1 - t) * p₀ w + t * p₁ w
  let U : Set ℂ := γ ⁻¹' halfSpaceSet F
  have hγ_cont : Continuous γ :=
    continuous_pi fun w ↦
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun w ↦
      (((differentiable_const 1).sub differentiable_id).mul_const _).add
        (differentiable_id.mul_const _)
  have hU_open : IsOpen U := isOpen_halfSpaceSet.preimage hγ_cont
  let seg : Set ℂ := (fun t : ℝ ↦ (t : ℂ)) '' Set.Icc 0 1
  have hseg_sub : seg ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩ w
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have him : (γ (t : ℂ) w).im = (1 - t) * (z₀ w).im + t * (z₁ w).im := by
      simp [γ, p₀, p₁]
    rw [him]
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simpa using (z₀ w).im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t (z₀ w).im_pos.le)
        (mul_pos ht_pos (z₁ w).im_pos)
  have hseg_conn : IsPreconnected seg :=
    isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  let W : Set ℂ := connectedComponentIn U 0
  have hW_open : IsOpen W := hU_open.connectedComponentIn
  have hW_conn : IsPreconnected W := isPreconnected_connectedComponentIn
  have hseg_W : seg ⊆ W :=
    hseg_conn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
  have h0W : (0 : ℂ) ∈ W := hseg_W ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1W : (1 : ℂ) ∈ W := hseg_W ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let f : ℂ → ℂ := fun t ↦ φ fun w ↦ UpperHalfPlane.ofComplex (γ t w)
  let g : ℂ → ℂ := fun t ↦ ψ fun w ↦ UpperHalfPlane.ofComplex (γ t w)
  have hf_diff : DifferentiableOn ℂ f W :=
    hφ.comp hγ_diff.differentiableOn (fun _ ht ↦ connectedComponentIn_subset U 0 ht)
  have hg_diff : DifferentiableOn ℂ g W :=
    hψ.comp hγ_diff.differentiableOn (fun _ ht ↦ connectedComponentIn_subset U 0 ht)
  have hg_an : AnalyticOnNhd ℂ g W := hg_diff.analyticOnNhd hW_open
  have hf0 : f 0 ≠ 0 := by
    have hγ0 : (fun w ↦ UpperHalfPlane.ofComplex (γ 0 w)) = z₀ := by
      funext w
      apply UpperHalfPlane.ext
      simp [γ, p₀, UpperHalfPlane.ofComplex_apply_of_im_pos (z₀ w).im_pos]
    simpa [f, hγ0] using hz₀
  have hg1 : g 1 ≠ 0 := by
    have hγ1 : (fun w ↦ UpperHalfPlane.ofComplex (γ 1 w)) = z₁ := by
      funext w
      apply UpperHalfPlane.ext
      simp [γ, p₁, UpperHalfPlane.ofComplex_apply_of_im_pos (z₁ w).im_pos]
    simpa [g, hγ1] using hz₁
  have hf_cont : ContinuousAt f 0 := hf_diff.continuousOn.continuousAt (hW_open.mem_nhds h0W)
  have hg_ev : g =ᶠ[𝓝 0] 0 := by
    filter_upwards [hf_cont.eventually_ne hf0] with t ht
    exact (mul_eq_zero.mp (h _)).resolve_left ht
  exact hg1 (hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hW_conn h0W hg_ev h1W)

theorem isDomain_holomorphicHalfSpaceRing : IsDomain (HolomorphicHalfSpaceRing F) := by
  have hnt : Nontrivial (HolomorphicHalfSpaceRing F) :=
    ⟨⟨1, 0, fun h ↦ by
      have h10 := congr_fun (congrArg Subtype.val h) (fun _ ↦ UpperHalfPlane.I)
      exact one_ne_zero h10⟩⟩
  have hnz : NoZeroDivisors (HolomorphicHalfSpaceRing F) :=
    ⟨fun {a b} hab ↦ by
      rcases mul_eq_zero_of_isHolomorphic a.2 b.2
        (fun z ↦ congr_fun (congrArg Subtype.val hab) z) with ha | hb
      · exact Or.inl (Subtype.ext ha)
      · exact Or.inr (Subtype.ext hb)⟩
  have hcmz : IsCancelMulZero (HolomorphicHalfSpaceRing F) :=
    @NoZeroDivisors.to_isCancelMulZero _ _ hnz
  exact { toIsCancelMulZero := hcmz, toNontrivial := hnt }

theorem classicalPrincipalForms_one_mem [NumberField.IsTotallyReal F] (P : PolarizationData F)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    (fun _ : HilbertHalfSpace F ↦ (1 : ℂ)) ∈ ClassicalPrincipalForms P 0 𝔪 c := by
  have hslash : ∀ γ : GL (Fin 2) F, slash (F := F) 0 γ (fun _ ↦ (1 : ℂ)) = fun _ ↦ 1 := fun γ ↦ by
    ext z
    simp [slash, automorphyFactor, detNormFactor]
  rw [ClassicalPrincipalForms, Submodule.mem_inf, Submodule.mem_inf]
  refine ⟨⟨?_, isHolomorphic_const 1⟩, fun γ _ ↦ ?_⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      slashLinear_apply, sub_eq_zero]
    intro γ _
    exact hslash γ
  · rw [hslash γ]

theorem classicalPrincipalForms_mul_mem [NumberField.IsTotallyReal F] (P : PolarizationData F)
    {a b : ℤ} {𝔪 : (Ideal (𝓞 F))⁰} {c : NarrowClassGroup F}
    {φ ψ : HilbertHalfSpace F → ℂ}
    (hφ : φ ∈ ClassicalPrincipalForms P a 𝔪 c) (hψ : ψ ∈ ClassicalPrincipalForms P b 𝔪 c) :
    (fun z ↦ φ z * ψ z) ∈ ClassicalPrincipalForms P (a + b) 𝔪 c := by
  rw [ClassicalPrincipalForms, Submodule.mem_inf, Submodule.mem_inf] at hφ hψ ⊢
  refine ⟨⟨?_, hφ.1.2.mul hψ.1.2⟩, fun γ hγ ↦ ?_⟩
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      slashLinear_apply, sub_eq_zero]
    intro γ hγ
    have hφγ := hφ.1.1
    have hψγ := hψ.1.1
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
      slashLinear_apply, sub_eq_zero] at hφγ hψγ
    rw [slash_add_weight, hφγ γ hγ, hψγ γ hγ]
  · rw [slash_add_weight]
    simpa using (hφ.2 γ hγ).mul (hψ.2 γ hγ)

theorem finrank_classicalPrincipalSubmodule_eq [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (k : ℤ) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    Module.finrank ℂ (classicalPrincipalSubmodule P k 𝔪 c) =
      Module.finrank ℂ (ClassicalPrincipalForms P k 𝔪 c) :=
  (classicalPrincipalEquiv P k 𝔪 c).finrank_eq

theorem exists_classicalPrincipalGradedModularRing [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ∃ G : GradedModularRing (Fintype.card (InfinitePlace F)),
      ∃ e : G.Ring ≃+* HolomorphicHalfSpaceRing F,
        ∀ (k : ℤ) (x : G.Ring), x ∈ G.M k ↔ e x ∈ classicalPrincipalSubmodule P k 𝔪 c := by
  let G : GradedModularRing (Fintype.card (InfinitePlace F)) :=
    { Ring := HolomorphicHalfSpaceRing F
      isDomain := isDomain_holomorphicHalfSpaceRing
      M := fun k ↦ classicalPrincipalSubmodule P k 𝔪 c
      one_mem := classicalPrincipalForms_one_mem P 𝔪 c
      mul_mem := fun hx hy ↦ classicalPrincipalForms_mul_mem P hx hy
      finiteDim := fun N ↦
        have := finiteDimensional_classicalPrincipalForms P (N : ℤ) 𝔪 c
        (classicalPrincipalEquiv P (N : ℤ) 𝔪 c).symm.finiteDimensional
      dim_subpoly := by
        simpa [finrank_classicalPrincipalSubmodule_eq] using
          finrank_classicalPrincipalForms_isLittleO P 𝔪 c }
  exact ⟨G, RingEquiv.refl _, fun _ _ ↦ Iff.rfl⟩

end Lib.HilbertModularForms.Geometry.Engine
