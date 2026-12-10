module

public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Ratio Stabilisers and Orbit Refinement (`RatioStabilizer`)

The theta model only sees `ℍ^F` through the ratios `h_a / f₀` of finitely many weight-`w` forms.
This file introduces the exact invariance group of these ratios inside an ambient group `G₁`
(in the application `G₁ = GammaPrincipal P 1 c`, the full lattice stabiliser) and refines
`G₁`-orbits to orbits of this group away from an explicit algebraic bad locus:

1. `IsRatioInvariant w h f₀ γ`: `(h_a ∣ γ) * f₀ = h_a * (f₀ ∣ γ)` for all `a`.
2. `ratioStabilizer G₁ hG₁ w h f₀ hf₀_ne`: the subgroup of ratio-invariant `γ ∈ G₁`.
3. `IsRatioInvariant.apply_smul`, `IsRatioInvariant.ne_zero_smul`: pointwise invariance of the
   ratios and of the non-vanishing locus of `f₀`.
4. `exists_orbit_refinement_poly`: a nonzero polynomial `B` in `x = f_basis / f₀` such that two
   points with equal ratios lying in one `G₁`-orbit, with `B(x(τ₁)) ≠ 0`, lie in one
   `ratioStabilizer`-orbit (the finitely many non-trivial cosets are eliminated by
   `exists_badLocus_poly_classicalSubgroup`).
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField Polynomial
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section SlashHelpers

theorem automorphyFactor_ne_zero_of_gl (k : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor k γ z ≠ 0 := by
  have hnorm_ne : (Algebra.norm ℚ (γ.det : F) : ℝ) ≠ 0 := by
    rw [Rat.cast_ne_zero]
    exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr γ.det.ne_zero
  have hdet_ne : detNormFactor k γ ≠ 0 := by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne'
  exact mul_ne_zero hdet_ne (Finset.prod_ne_zero_iff.mpr fun w _ ↦
    zpow_ne_zero (-k) (UpperHalfPlane.denom_ne_zero _ _))

theorem slash_inv_slash (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (φ : HilbertHalfSpace F → ℂ) : slash k γ⁻¹ (slash k γ φ) = φ := by
  rw [← slash_mul k hγ (inv_mem hγ), mul_inv_cancel, slash_one]

theorem slash_ne_zero (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    {φ : HilbertHalfSpace F → ℂ} (hφ : φ ≠ 0) : slash k γ φ ≠ 0 := fun h0 ↦
  hφ (by rw [← slash_inv_slash k hγ φ, h0]; exact (slashLinear k γ⁻¹).map_zero)

end SlashHelpers

section RatioStabilizer

variable {ι : Type}

/-- `γ` preserves all ratios `h_a / f₀`: `(h_a ∣_w γ) * f₀ = h_a * (f₀ ∣_w γ)` on `ℍ^F`. -/
def IsRatioInvariant (w : ℤ) (h : ι → HolomorphicHalfSpaceRing F)
    (f₀ : HolomorphicHalfSpaceRing F) (γ : GL (Fin 2) F) : Prop :=
  ∀ (a : ι) (τ : HilbertHalfSpace F),
    slash w γ (h a).1 τ * f₀.1 τ = (h a).1 τ * slash w γ f₀.1 τ

theorem isRatioInvariant_one (w : ℤ) (h : ι → HolomorphicHalfSpaceRing F)
    (f₀ : HolomorphicHalfSpaceRing F) : IsRatioInvariant w h f₀ 1 := fun a τ ↦ by
  rw [slash_one, slash_one]

theorem IsRatioInvariant.inv {w : ℤ} {h : ι → HolomorphicHalfSpaceRing F}
    {f₀ : HolomorphicHalfSpaceRing F} {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (hC : IsRatioInvariant w h f₀ γ) : IsRatioInvariant w h f₀ γ⁻¹ := fun a τ ↦ by
  have h1 := congrArg (slash (w + w) γ⁻¹) (funext (hC a))
  rw [slash_add_weight, slash_add_weight, slash_inv_slash w hγ, slash_inv_slash w hγ] at h1
  exact (congrFun h1 τ).symm

theorem IsRatioInvariant.mul {w : ℤ} {h : ι → HolomorphicHalfSpaceRing F}
    {f₀ : HolomorphicHalfSpaceRing F} (hf₀_ne : f₀ ≠ 0) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (hC₁ : IsRatioInvariant w h f₀ γ₁)
    (hC₂ : IsRatioInvariant w h f₀ γ₂) : IsRatioInvariant w h f₀ (γ₁ * γ₂) := fun a τ ↦ by
  rw [slash_mul w hγ₁ hγ₂, slash_mul w hγ₁ hγ₂]
  have hnm := congrArg (slash (w + w) γ₂) (funext (hC₁ a))
  rw [slash_add_weight, slash_add_weight] at hnm
  have hf₀_fun : f₀.1 ≠ 0 := fun h0 ↦ hf₀_ne (Subtype.ext h0)
  have hm₀_ne : slash w γ₂ f₀.1 ≠ 0 := slash_ne_zero w hγ₂ hf₀_fun
  have hm₀_hol : IsHolomorphic (slash w γ₂ f₀.1) := f₀.2.slash w hγ₂
  have hD_hol : IsHolomorphic
      ((fun z ↦ slash w γ₂ (slash w γ₁ (h a).1) z * f₀.1 z) +
        (-1 : ℂ) • fun z ↦ (h a).1 z * slash w γ₂ (slash w γ₁ f₀.1) z) :=
    ((((h a).2.slash w hγ₁).slash w hγ₂).mul f₀.2).add
      (((h a).2.mul ((f₀.2.slash w hγ₁).slash w hγ₂)).smul (-1))
  have hprod (z : HilbertHalfSpace F) :
      ((fun z ↦ slash w γ₂ (slash w γ₁ (h a).1) z * f₀.1 z) +
        (-1 : ℂ) • fun z ↦ (h a).1 z * slash w γ₂ (slash w γ₁ f₀.1) z) z *
          slash w γ₂ f₀.1 z = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination f₀.1 z * congrFun hnm z + slash w γ₂ (slash w γ₁ f₀.1) z * hC₂ a z
  rcases mul_eq_zero_of_isHolomorphic hD_hol hm₀_hol hprod with h0 | h0
  · have := congrFun h0 τ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    linear_combination this
  · exact (hm₀_ne h0).elim

/-- The subgroup of `γ ∈ G₁` preserving all ratios `h_a / f₀`. -/
def ratioStabilizer (G₁ : Subgroup (GL (Fin 2) F)) (hG₁ : G₁ ≤ GL2Plus F) (w : ℤ)
    (h : ι → HolomorphicHalfSpaceRing F) (f₀ : HolomorphicHalfSpaceRing F) (hf₀_ne : f₀ ≠ 0) :
    Subgroup (GL (Fin 2) F) where
  carrier := {γ | γ ∈ G₁ ∧ IsRatioInvariant w h f₀ γ}
  one_mem' := ⟨G₁.one_mem, isRatioInvariant_one w h f₀⟩
  mul_mem' := fun h₁ h₂ ↦
    ⟨G₁.mul_mem h₁.1 h₂.1, h₁.2.mul hf₀_ne (hG₁ h₁.1) (hG₁ h₂.1) h₂.2⟩
  inv_mem' := fun h₁ ↦ ⟨G₁.inv_mem h₁.1, h₁.2.inv (hG₁ h₁.1)⟩

theorem mem_ratioStabilizer_iff {G₁ : Subgroup (GL (Fin 2) F)} {hG₁ : G₁ ≤ GL2Plus F} {w : ℤ}
    {h : ι → HolomorphicHalfSpaceRing F} {f₀ : HolomorphicHalfSpaceRing F} {hf₀_ne : f₀ ≠ 0}
    {γ : GL (Fin 2) F} :
    γ ∈ ratioStabilizer G₁ hG₁ w h f₀ hf₀_ne ↔ γ ∈ G₁ ∧ IsRatioInvariant w h f₀ γ :=
  Iff.rfl

theorem ratioStabilizer_le {G₁ : Subgroup (GL (Fin 2) F)} {hG₁ : G₁ ≤ GL2Plus F} {w : ℤ}
    {h : ι → HolomorphicHalfSpaceRing F} {f₀ : HolomorphicHalfSpaceRing F} {hf₀_ne : f₀ ≠ 0} :
    ratioStabilizer G₁ hG₁ w h f₀ hf₀_ne ≤ G₁ := fun _ hγ ↦ hγ.1

/-- Any subgroup of `G₁` leaving `f₀` and all `h_a` invariant lies in the ratio stabiliser. -/
theorem le_ratioStabilizer {G₁ Γ₁ : Subgroup (GL (Fin 2) F)} {hG₁ : G₁ ≤ GL2Plus F} {w : ℤ}
    {h : ι → HolomorphicHalfSpaceRing F} {f₀ : HolomorphicHalfSpaceRing F} {hf₀_ne : f₀ ≠ 0}
    (hΓ₁ : Γ₁ ≤ G₁) (hh : ∀ a, h a ∈ classicalSubgroupSubmodule Γ₁ w)
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ₁ w) :
    Γ₁ ≤ ratioStabilizer G₁ hG₁ w h f₀ hf₀_ne := fun γ hγ ↦ ⟨hΓ₁ hγ, fun a τ ↦ by
    have e1 : slash w γ (h a).1 = (h a).1 := (mem_classicalSubgroupForms_iff.mp (hh a)).1 γ hγ
    have e2 : slash w γ f₀.1 = f₀.1 := (mem_classicalSubgroupForms_iff.mp hf₀).1 γ hγ
    rw [e1, e2]⟩

/-- Pointwise form of ratio invariance: `h_a(γτ) f₀(τ) = h_a(τ) f₀(γτ)`. -/
theorem IsRatioInvariant.apply_smul {w : ℤ} {h : ι → HolomorphicHalfSpaceRing F}
    {f₀ : HolomorphicHalfSpaceRing F} {γ : GL (Fin 2) F} (hC : IsRatioInvariant w h f₀ γ)
    (a : ι) (τ : HilbertHalfSpace F) :
    (h a).1 (γ • τ) * f₀.1 τ = (h a).1 τ * f₀.1 (γ • τ) := by
  have h1 := hC a τ
  simp only [slash] at h1
  exact mul_left_cancel₀ (automorphyFactor_ne_zero_of_gl w γ τ) (by linear_combination h1)

/-- A ratio-invariant `γ` preserves the non-vanishing locus of `f₀`, provided the `h_a` have no
common zero. -/
theorem IsRatioInvariant.ne_zero_smul {w : ℤ} {h : ι → HolomorphicHalfSpaceRing F}
    {f₀ : HolomorphicHalfSpaceRing F} {γ : GL (Fin 2) F} (hC : IsRatioInvariant w h f₀ γ)
    (hnc : ∀ τ : HilbertHalfSpace F, ∃ a, (h a).1 τ ≠ 0) {τ : HilbertHalfSpace F}
    (hτ : f₀.1 τ ≠ 0) : f₀.1 (γ • τ) ≠ 0 := fun h0 ↦ by
  obtain ⟨a, ha⟩ := hnc (γ • τ)
  have h1 := hC.apply_smul a τ
  rw [h0, mul_zero] at h1
  exact ha ((mul_eq_zero.mp h1).resolve_right hτ)

end RatioStabilizer

section OrbitRefinement

variable {ι : Type}

/-- **Orbit refinement away from an algebraic bad locus:** let `Γ₁ ≤ G₁` be a finite-index
subgroup normalised by `G₁` with sub-polynomial growth, and `f₀, f_basis, h_a` weight-`w`
`Γ₁`-forms without common zero. There is a nonzero polynomial `B` in `x = f_basis / f₀` such that
whenever `τ₂ ∈ G₁ • τ₁`, all ratios `h_a / f₀` agree at `τ₁, τ₂`, and `B(x(τ₁)) ≠ 0`, then
`τ₂ ∈ ratioStabilizer • τ₁`. -/
theorem exists_orbit_refinement_poly {Γ₁ G₁ : Subgroup (GL (Fin 2) F)}
    (hgrowth : HasSubpolyGrowth Γ₁) (hG₁ : G₁ ≤ GL2Plus F) (hΓ₁ : Γ₁ ≤ G₁)
    [(Γ₁.subgroupOf G₁).FiniteIndex] (hnorm : ∀ g ∈ G₁, ∀ γ ∈ Γ₁, g * γ * g⁻¹ ∈ Γ₁)
    {w : ℕ} (hw : 0 < w) (h : ι → HolomorphicHalfSpaceRing F)
    (hh : ∀ a, h a ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    {f₀ : HolomorphicHalfSpaceRing F} (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hf₀_ne : f₀ ≠ 0)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (hf : ∀ k, f_basis k ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) :
    ∃ B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ, B ≠ 0 ∧
      ∀ τ₁ τ₂ : HilbertHalfSpace F, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
        MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) B ≠ 0 →
        (∀ a, (h a).1 τ₁ / f₀.1 τ₁ = (h a).1 τ₂ / f₀.1 τ₂) →
        (∃ γ ∈ G₁, γ • τ₁ = τ₂) →
        ∃ γ ∈ ratioStabilizer G₁ hG₁ (w : ℤ) h f₀ hf₀_ne, γ • τ₁ = τ₂ := by
  set Γ₀ := ratioStabilizer G₁ hG₁ (w : ℤ) h f₀ hf₀_ne with hΓ₀
  have hΓ₁Γ₀ : Γ₁ ≤ Γ₀ := le_ratioStabilizer hΓ₁ hh hf₀
  have hfi : (Γ₀.subgroupOf G₁).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Γ₁.subgroupOf G₁) fun g hg ↦
      Subgroup.mem_subgroupOf.mpr (hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp hg))
  let _ : Fintype (G₁ ⧸ Γ₀.subgroupOf G₁) := Fintype.ofFinite _
  -- One bad-locus polynomial per coset representative `ρ = (out q)⁻¹`.
  have hB_ex (q : G₁ ⧸ Γ₀.subgroupOf G₁) :
      ∃ B : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ, B ≠ 0 ∧
        (((Quotient.out q : G₁) : GL (Fin 2) F)⁻¹ ∉ Γ₀ → ∀ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 →
          (∀ a, (h a).1 (((Quotient.out q : G₁) : GL (Fin 2) F)⁻¹ • τ) * f₀.1 τ =
            (h a).1 τ * f₀.1 (((Quotient.out q : G₁) : GL (Fin 2) F)⁻¹ • τ)) →
          MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B = 0) := by
    set ρ : GL (Fin 2) F := ((Quotient.out q : G₁) : GL (Fin 2) F)⁻¹ with hρ
    have hρG : ρ ∈ G₁ := G₁.inv_mem (Quotient.out q).2
    by_cases hρΓ : ρ ∈ Γ₀
    · exact ⟨1, one_ne_zero, fun hn ↦ (hn hρΓ).elim⟩
    have hnot : ¬ IsRatioInvariant (w : ℤ) h f₀ ρ := fun hC ↦ hρΓ ⟨hρG, hC⟩
    simp only [IsRatioInvariant, not_forall] at hnot
    obtain ⟨a, τ', hτ'⟩ := hnot
    have hslash_mem (x : HolomorphicHalfSpaceRing F)
        (hx : x ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) :
        slash (w : ℤ) ρ x.1 ∈ ClassicalSubgroupForms Γ₁ (w : ℤ) :=
      slash_mem_classicalSubgroupForms (hΓ₁.trans hG₁) (hG₁ hρG) (hnorm ρ hρG) hx
    have hδ_mem : (fun τ ↦ slash (w : ℤ) ρ (h a).1 τ * f₀.1 τ) -
        (fun τ ↦ (h a).1 τ * slash (w : ℤ) ρ f₀.1 τ) ∈
          ClassicalSubgroupForms Γ₁ (((2 * w : ℕ) : ℤ)) := by
      rw [show (((2 * w : ℕ) : ℤ)) = (w : ℤ) + (w : ℤ) by push_cast; ring]
      exact Submodule.sub_mem _ (classicalSubgroupForms_mul_mem (hslash_mem (h a) (hh a)) hf₀)
        (classicalSubgroupForms_mul_mem (hh a) (hslash_mem f₀ hf₀))
    let δ : HolomorphicHalfSpaceRing F :=
      ⟨_, (mem_classicalSubgroupForms_iff.mp hδ_mem).2.1⟩
    have hδ_ne : δ ≠ 0 := fun h0 ↦ hτ' (sub_eq_zero.mp (congrFun (congrArg Subtype.val h0) τ'))
    obtain ⟨B, hB_ne, hB⟩ := exists_badLocus_poly_classicalSubgroup hgrowth hw two_pos hf₀
      hf₀_ne f_basis hf (δ := δ) hδ_mem hδ_ne
    refine ⟨B, hB_ne, fun _ τ hτ hid ↦ hB τ hτ ?_⟩
    change slash (w : ℤ) ρ (h a).1 τ * f₀.1 τ - (h a).1 τ * slash (w : ℤ) ρ f₀.1 τ = 0
    simp only [slash]
    linear_combination automorphyFactor (w : ℤ) ρ τ * hid a
  choose B hB_ne hB using hB_ex
  refine ⟨∏ q, B q, Finset.prod_ne_zero_iff.mpr fun q _ ↦ hB_ne q,
    fun τ₁ τ₂ hτ₁ hτ₂ hBτ₁ hratio ⟨γ, hγG, hγτ⟩ ↦ ?_⟩
  let γG : G₁ := ⟨γ, hγG⟩
  let q : G₁ ⧸ Γ₀.subgroupOf G₁ := QuotientGroup.mk γG⁻¹
  have hrel : (Quotient.out q)⁻¹ * γG⁻¹ ∈ Γ₀.subgroupOf G₁ :=
    QuotientGroup.leftRel_apply.mp (Quotient.exact (Quotient.out_eq q))
  have hη : γ * ((Quotient.out q : G₁) : GL (Fin 2) F) ∈ Γ₀ := by
    have hinv := Γ₀.inv_mem (Subgroup.mem_subgroupOf.mp hrel)
    simpa [γG, mul_inv_rev] using hinv
  set ρ : GL (Fin 2) F := ((Quotient.out q : G₁) : GL (Fin 2) F)⁻¹ with hρ
  have hγ_eq : γ = (γ * ((Quotient.out q : G₁) : GL (Fin 2) F)) * ρ := by rw [hρ]; group
  by_cases hρΓ : ρ ∈ Γ₀
  · exact ⟨γ, by rw [hγ_eq]; exact Γ₀.mul_mem hη hρΓ, hγτ⟩
  exfalso
  refine hBτ₁ ?_
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ q) (hB q hρΓ τ₁ hτ₁ fun a ↦ ?_)
  change (h a).1 (ρ • τ₁) * f₀.1 τ₁ = (h a).1 τ₁ * f₀.1 (ρ • τ₁)
  have hτ₂_eq : (γ * ((Quotient.out q : G₁) : GL (Fin 2) F)) • (ρ • τ₁) = τ₂ := by
    rw [← mul_smul, ← hγ_eq, hγτ]
  have h1 := hη.2.apply_smul a (ρ • τ₁)
  rw [hτ₂_eq] at h1
  have h2 : (h a).1 τ₁ * f₀.1 τ₂ = (h a).1 τ₂ * f₀.1 τ₁ :=
    (div_eq_div_iff hτ₁ hτ₂).mp (hratio a)
  exact mul_right_cancel₀ hτ₂ (by linear_combination -f₀.1 τ₁ * h1 - f₀.1 (ρ • τ₁) * h2)

end OrbitRefinement

end Lib.HilbertModularForms.Silliman.Rationality
