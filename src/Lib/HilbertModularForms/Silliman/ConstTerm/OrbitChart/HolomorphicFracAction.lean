module

public import Lib.HilbertModularForms.Geometry.Engine.RMThetaModularity
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Instances
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitGroupInvariance
import Mathlib.Tactic.Ext

/-!
# `GL₂⁺(F)` Action on Holomorphic Functions and `Frac(HolomorphicHalfSpaceRing F)`

Provides the identity theorem on `ℍ^F` (`holomorphic_eq_zero_of_nhd`), holomorphic Möbius
pullback `gl2SmulHol`, and its induced field automorphism `gl2SmulFracℂ` on
`FractionRing (HolomorphicHalfSpaceRing F)`.
-/

@[expose] public section

noncomputable section

open Complex Filter NumberField NumberField.InfinitePlace Topology UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global `IsDomain` instance for `HolomorphicHalfSpaceRing F`. -/
instance instIsDomainHolomorphicHalfSpaceRing : IsDomain (HolomorphicHalfSpaceRing F) :=
  isDomain_holomorphicHalfSpaceRing

section HolomorphicHelpers

omit [IsTotallyReal F] in
/-- Identity theorem on `ℍ^F`: a holomorphic function vanishing on a neighborhood of `τ₀` is `0`. -/
theorem holomorphic_eq_zero_of_nhd {f : HolomorphicHalfSpaceRing F} {τ₀ : HilbertHalfSpace F}
    (hev : ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      f.1 (fun w ↦ UpperHalfPlane.ofComplex (z w)) = 0) : f = 0 := by
  apply Subtype.ext; funext τ₁
  let p₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  let p₁ : InfinitePlace F → ℂ := fun w ↦ (τ₁ w : ℂ)
  let γ : ℂ → (InfinitePlace F → ℂ) := fun t w ↦ (1 - t) * p₀ w + t * p₁ w
  have hγ_diff : Differentiable ℂ γ :=
    differentiable_pi.mpr fun w ↦
      ((differentiable_const (1 : ℂ)).sub differentiable_id).mul_const (p₀ w) |>.add
        (differentiable_id.mul_const (p₁ w))
  let U : Set ℂ := γ ⁻¹' halfSpaceSet F
  have hU_open : IsOpen U := isOpen_halfSpaceSet.preimage hγ_diff.continuous
  let seg : Set ℂ := (fun r : ℝ ↦ (r : ℂ)) '' Set.Icc 0 1
  have hseg_sub : seg ⊆ U := by
    rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩ w
    have him : (γ (r : ℂ) w).im = (1 - r) * (τ₀ w).im + r * (τ₁ w).im := by
      simp [γ, p₀, p₁, Complex.add_im, Complex.mul_im]
    rw [him]
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · simpa using (τ₀ w).im_pos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr1) (τ₀ w).im_pos.le)
        (mul_pos hr_pos (τ₁ w).im_pos)
  let W : Set ℂ := connectedComponentIn U 0
  have hW_open : IsOpen W := hU_open.connectedComponentIn
  have hseg_W : seg ⊆ W :=
    (isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ hseg_sub
  have h0W : (0 : ℂ) ∈ W := hseg_W ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  have h1W : (1 : ℂ) ∈ W := hseg_W ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
  let g : ℂ → ℂ := fun t ↦ f.1 (fun w ↦ UpperHalfPlane.ofComplex (γ t w))
  have hg_an : AnalyticOnNhd ℂ g W :=
    (f.2.comp hγ_diff.differentiableOn fun _ ht ↦ connectedComponentIn_subset U 0 ht).analyticOnNhd hW_open
  have hγ0 : γ 0 = p₀ := funext fun w ↦ by simp [γ]
  have hg_ev : g =ᶠ[𝓝 (0 : ℂ)] 0 := (hγ_diff.continuous.continuousAt.tendsto.mono_right
    (by rw [hγ0])).eventually hev
  have h1 := hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_connectedComponentIn h0W hg_ev h1W
  have hγ1 : (fun w ↦ UpperHalfPlane.ofComplex (γ 1 w)) = τ₁ := funext fun w ↦ by
    have hgw : γ 1 w = (τ₁ w : ℂ) := by simp [γ, p₁]
    rw [hgw]; exact UpperHalfPlane.ofComplex_apply_of_im_pos (τ₁ w).im_pos
  exact (by simpa only [g, hγ1, Pi.zero_apply] using h1 : f.1 τ₁ = 0)

/-- Möbius map `z ↦ g • z` on `halfSpaceSet F` is holomorphic and preserves `halfSpaceSet F`. -/
theorem differentiableOn_gl2Smul_map {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    DifferentiableOn ℂ (fun z : InfinitePlace F → ℂ ↦ fun w ↦
      ((g • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ)) (halfSpaceSet F) ∧
    Set.MapsTo (fun z : InfinitePlace F → ℂ ↦ fun w ↦
      ((g • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w : ℂ)) (halfSpaceSet F) (halfSpaceSet F) := by
  refine ⟨fun z hz ↦ ?_, fun z _ w ↦ (g • (fun v ↦ UpperHalfPlane.ofComplex (z v)) : HilbertHalfSpace F) w |>.im_pos⟩
  have heq : Set.EqOn
      (fun u : InfinitePlace F → ℂ ↦ fun w ↦ ((g • (fun v ↦ UpperHalfPlane.ofComplex (u v))) w : ℂ))
      (fun u : InfinitePlace F → ℂ ↦ fun w ↦
        ((realEmb w (g 0 0) : ℂ) * u w + (realEmb w (g 0 1) : ℂ)) /
          ((realEmb w (g 1 0) : ℂ) * u w + (realEmb w (g 1 1) : ℂ)))
      (halfSpaceSet F) := by
    intro u hu; funext w; dsimp only
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hg w)]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, toGLReal,
      UpperHalfPlane.ofComplex_apply_of_im_pos (hu w)]
  refine (DifferentiableWithinAt.congr ?_ heq (heq hz))
  refine differentiableWithinAt_pi.mpr fun w ↦ ?_
  have hnum : DifferentiableWithinAt ℂ (fun x : InfinitePlace F → ℂ ↦
      (realEmb w (g 0 0) : ℂ) * x w + (realEmb w (g 0 1) : ℂ)) (halfSpaceSet F) z :=
    ((differentiableWithinAt_const _).mul (differentiableAt_apply w z).differentiableWithinAt).add
      (differentiableWithinAt_const _)
  have hden : DifferentiableWithinAt ℂ (fun x : InfinitePlace F → ℂ ↦
      (realEmb w (g 1 0) : ℂ) * x w + (realEmb w (g 1 1) : ℂ)) (halfSpaceSet F) z :=
    ((differentiableWithinAt_const _).mul (differentiableAt_apply w z).differentiableWithinAt).add
      (differentiableWithinAt_const _)
  have hne : (realEmb w (g 1 0) : ℂ) * z w + (realEmb w (g 1 1) : ℂ) ≠ 0 := by
    have hd := UpperHalfPlane.denom_ne_zero (toGLReal w g) (UpperHalfPlane.ofComplex (z w))
    simpa [UpperHalfPlane.denom, toGLReal, UpperHalfPlane.ofComplex_apply_of_im_pos (hz w)] using hd
  simp_rw [div_eq_mul_inv]
  exact hnum.mul ((differentiableAt_inv hne).differentiableWithinAt.comp z hden (Set.mapsTo_univ _ _))

/-- Pullback of a holomorphic function on `ℍ^F` by `g ∈ GL₂⁺(F)` is holomorphic. -/
theorem isHolomorphic_comp_gl2Smul {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    {φ : HilbertHalfSpace F → ℂ} (hφ : IsHolomorphic φ) :
    IsHolomorphic (fun τ ↦ φ (g • τ)) := by
  obtain ⟨hd, hm⟩ := differentiableOn_gl2Smul_map hg
  refine (hφ.comp hd hm).congr fun z _ ↦ ?_
  dsimp only [Function.comp_def]; congr 1; funext w
  exact (UpperHalfPlane.ofComplex_apply_of_im_pos
    ((g • (fun v ↦ UpperHalfPlane.ofComplex (z v))) w).im_pos).symm

/-- Ring automorphism of `HolomorphicHalfSpaceRing F` sending `f ↦ (τ ↦ f (g • τ))`. -/
def gl2SmulHol {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    HolomorphicHalfSpaceRing F ≃+* HolomorphicHalfSpaceRing F where
  toFun f := ⟨fun τ ↦ f.1 (g • τ), isHolomorphic_comp_gl2Smul hg f.2⟩
  invFun f := ⟨fun τ ↦ f.1 (g⁻¹ • τ), isHolomorphic_comp_gl2Smul (inv_mem hg) f.2⟩
  left_inv f := Subtype.ext <| funext fun τ ↦ congrArg f.1 (by rw [← gl2_mul_smul, mul_inv_cancel, one_smul])
  right_inv f := Subtype.ext <| funext fun τ ↦ congrArg f.1 (by rw [← gl2_mul_smul, inv_mul_cancel, one_smul])
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Field automorphism of `FractionRing (HolomorphicHalfSpaceRing F)` induced by `g ∈ GL2Plus F`. -/
def gl2SmulFracℂ {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    FractionRing (HolomorphicHalfSpaceRing F) ≃+* FractionRing (HolomorphicHalfSpaceRing F) :=
  IsLocalization.ringEquivOfRingEquiv (M := (HolomorphicHalfSpaceRing F)⁰)
    (T := (HolomorphicHalfSpaceRing F)⁰) (FractionRing (HolomorphicHalfSpaceRing F))
    (FractionRing (HolomorphicHalfSpaceRing F)) (gl2SmulHol hg) (by
      ext x; constructor
      · rintro ⟨a, ha, rfl⟩
        exact mem_nonZeroDivisors_iff_ne_zero.mpr
          ((map_ne_zero_iff _ (gl2SmulHol hg).injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp ha))
      · intro hx
        refine ⟨(gl2SmulHol hg).symm x, mem_nonZeroDivisors_iff_ne_zero.mpr
          ((map_ne_zero_iff _ (gl2SmulHol hg).symm.injective).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hx)),
          (gl2SmulHol hg).apply_symm_apply x⟩)

theorem gl2SmulFracℂ_algebraMap {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F)
    (f : HolomorphicHalfSpaceRing F) :
    gl2SmulFracℂ hg (algebraMap (HolomorphicHalfSpaceRing F) _ f) =
      algebraMap (HolomorphicHalfSpaceRing F) _ (gl2SmulHol hg f) :=
  IsLocalization.ringEquivOfRingEquiv_eq _ _

theorem gl2SmulFracℂ_complex {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) (c : ℂ) :
    gl2SmulFracℂ hg (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) c) =
      algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) c := by
  have h1 : algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) c =
      algebraMap (HolomorphicHalfSpaceRing F) _ (algebraMap ℂ (HolomorphicHalfSpaceRing F) c) := rfl
  rw [h1, gl2SmulFracℂ_algebraMap]; rfl

end HolomorphicHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
