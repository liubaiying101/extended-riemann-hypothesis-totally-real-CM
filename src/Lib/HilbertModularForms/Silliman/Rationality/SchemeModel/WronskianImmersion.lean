module

public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianDeriv
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.WronskianSlash
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
import Mathlib.Tactic.Ring

/-!
# Local Biholomorphy of the Ratio Map off a Polynomial Bad Locus (`WronskianImmersion`)

The ratio map `x = f_basis / f₀ : ℍ^F → ℂ^g` of weight-`w` forms is a local biholomorphism off a
polynomial bad locus as soon as its Jacobian is invertible at one point (the `himm` input of
`exists_sheet_lifts_of_immersion_and_cusp_escape`).

1. `exists_immersion_badLocus_of_wronskian`: for a subgroup `Γ` with sub-polynomial growth, given
   that the ratio Wronskian is a `Γ`-form of weight `2 g w + 2`.
2. `exists_immersion_badLocus_aug`: for `augThetaLevelGroup`, where the Wronskian's membership
   follows from `slash_ratioWronskian` and Koecher's principle.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
  NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Geometry.RMModuli TauCeti TauCeti.HilbertModular
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Local biholomorphy off a polynomial bad locus (subgroup version):** for weight-`w`
`Γ`-forms `f₀ ≠ 0, f_basis` whose ratio Wronskian is a `Γ`-form of weight `2 g w + 2`, if the ratio
map `x = f_basis / f₀` has an invertible derivative at one point `τ₁` with `f₀(τ₁) ≠ 0`, then there
is a nonzero polynomial `B_imm` such that `x` is analytic with invertible derivative at every `τ`
with `f₀(τ) ≠ 0` and `B_imm(x(τ)) ≠ 0`. -/
theorem exists_immersion_badLocus_of_wronskian {Γ : Subgroup (GL (Fin 2) F)}
    (hgrowth : HasSubpolyGrowth Γ) {w : ℕ} (hw : 0 < w) {f₀ : HolomorphicHalfSpaceRing F}
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ (w : ℤ)) (hf₀_ne : f₀ ≠ 0)
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf : ∀ k, f_basis k ∈ classicalSubgroupSubmodule Γ (w : ℤ))
    (hW : ratioWronskian f₀ f_basis ∈
      classicalSubgroupSubmodule Γ ((2 * Fintype.card (InfinitePlace F) * w + 2 : ℕ) : ℤ))
    (hJ : ∃ τ₁ : HilbertHalfSpace F, f₀.1 τ₁ ≠ 0 ∧
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ₁)) :
    ∃ B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ, B_imm ≠ 0 ∧
      ∀ τ, f₀.1 τ ≠ 0 →
        MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B_imm ≠ 0 →
        AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (finOfHalfSpace τ) ∧
          ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
              (Fin (Fintype.card (InfinitePlace F)) → ℂ),
            HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
              (D : _ →L[ℂ] _) (finOfHalfSpace τ) := by
  obtain ⟨τ₁, hτ₁, hD₁⟩ := hJ
  have hW₁ : (ratioWronskian f₀ f_basis).1 τ₁ ≠ 0 :=
    (ratioWronskian_ne_zero_iff f₀ f_basis hτ₁).mpr hD₁
  have hpow_apply (τ : HilbertHalfSpace F) :
      (ratioWronskian f₀ f_basis ^ w).1 τ = (ratioWronskian f₀ f_basis).1 τ ^ w := by
    rw [SubmonoidClass.coe_pow, Pi.pow_apply]
  have hδ : ratioWronskian f₀ f_basis ^ w ∈ classicalSubgroupSubmodule Γ
      (((2 * Fintype.card (InfinitePlace F) * w + 2) * w : ℕ) : ℤ) := by
    have h := classicalSubgroupForms_pow_mem (mem_classicalSubgroupSubmodule_iff.mp hW) w
    have hcast : (((2 * Fintype.card (InfinitePlace F) * w + 2) * w : ℕ) : ℤ) =
        (w : ℤ) * ((2 * Fintype.card (InfinitePlace F) * w + 2 : ℕ) : ℤ) := by
      push_cast; ring
    rw [mem_classicalSubgroupSubmodule_iff, hcast]
    exact (funext hpow_apply : (ratioWronskian f₀ f_basis ^ w).1 = _) ▸ h
  have hδ_ne : ratioWronskian f₀ f_basis ^ w ≠ 0 := fun h0 ↦
    pow_ne_zero w hW₁ (by rw [← hpow_apply, h0]; rfl)
  obtain ⟨B, hB, hBz⟩ := exists_badLocus_poly_classicalSubgroup hgrowth hw
    (r := 2 * Fintype.card (InfinitePlace F) * w + 2) (by omega) hf₀ hf₀_ne f_basis hf hδ hδ_ne
  refine ⟨B, hB, fun τ hτ hBτ ↦ ⟨analyticAt_ratio f₀ f_basis hτ, ?_⟩⟩
  refine (ratioWronskian_ne_zero_iff f₀ f_basis hτ).mp fun hW0 ↦ hBτ (hBz τ hτ ?_)
  rw [hpow_apply, hW0, zero_pow hw.ne']

/-- **Local biholomorphy off a polynomial bad locus for `augThetaLevelGroup`:** for holomorphic
`f₀ ≠ 0, f_basis` invariant of weight `w` under `rmThetaCongSubgroup` (and `2 ≤ [F : ℚ]`), if the
ratio map `x = f_basis / f₀` has an invertible derivative at one point, then it is a local
biholomorphism off a polynomial bad locus. -/
theorem exists_immersion_badLocus_aug (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {e : F} {n r : ℕ}
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0) {w : ℕ} (hw : 0 < w)
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf₀_inv : ∀ γ ∈ rmThetaCongSubgroup (P.t cl) e n r, slash (w : ℤ) γ f₀.1 = f₀.1)
    (hf_inv : ∀ k, ∀ γ ∈ rmThetaCongSubgroup (P.t cl) e n r,
      slash (w : ℤ) γ (f_basis k).1 = (f_basis k).1)
    (hf₀_ne : f₀ ≠ 0)
    (hJ : ∃ τ₁ : HilbertHalfSpace F, f₀.1 τ₁ ≠ 0 ∧
      ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
          (Fin (Fintype.card (InfinitePlace F)) → ℂ),
        HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (D : _ →L[ℂ] _) (finOfHalfSpace τ₁)) :
    ∃ B_imm : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ, B_imm ≠ 0 ∧
      ∀ τ, f₀.1 τ ≠ 0 →
        MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) B_imm ≠ 0 →
        AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (finOfHalfSpace τ) ∧
          ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
              (Fin (Fintype.card (InfinitePlace F)) → ℂ),
            HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
              (D : _ →L[ℂ] _) (finOfHalfSpace τ) := by
  refine exists_immersion_badLocus_of_wronskian
    (hasSubpolyGrowth_augThetaLevelGroup P cl e n r hM) hw
    (mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM f₀.2 hf₀_inv) hf₀_ne
    (fun k ↦ mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM (f_basis k).2
      (hf_inv k))
    (mem_classicalSubgroupForms_of_rmThetaCongSubgroup hF P cl hM
      (ratioWronskian f₀ f_basis).2 fun γ hγ ↦ ?_) hJ
  have h := slash_ratioWronskian (w : ℤ) (isThetaCongruence_mem_GL2Plus hγ) (hf₀_inv γ hγ)
    (fun i ↦ hf_inv i γ hγ)
  have hcast : ((2 * Fintype.card (InfinitePlace F) * w + 2 : ℕ) : ℤ) =
      2 * (Fintype.card (InfinitePlace F) : ℤ) * (w : ℤ) + 2 := by
    push_cast; ring
  rw [hcast]
  exact h

end Lib.HilbertModularForms.Silliman.Rationality
