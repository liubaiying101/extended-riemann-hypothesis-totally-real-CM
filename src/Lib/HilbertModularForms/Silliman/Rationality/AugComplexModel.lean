module

public import Lib.HilbertModularForms.Silliman.Rationality.ComplexSheetSurjectivity
public import Lib.HilbertModularForms.Silliman.Rationality.GammaPrincipalLevels
public import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
public import Lib.HilbertModularForms.Silliman.Rationality.SubgroupAlgDep
public import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Lib.HilbertModularForms.Silliman.Rationality.SheetedCoverConstruction
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Analytic Sheet Package for Subgroup Forms (`AugComplexModel`)

Assembly of the analytic half of the complex model for a finite-index subgroup
`Γ₁ ≤ GammaPrincipal P 1 cl` (in the application `augThetaLevelGroup`): given weight-`w`
`Γ₁`-forms `f₀, f_basis` without common zero, a primitive coordinate `α = A / f₀^m` with `A` a
weight-`m w` `Γ₁`-form, and its monic irreducible polynomial `R`, the sheet lifts of
`ComplexSheetSurjectivity` exist for the **exact invariance group**
`Γ₀ = ratioStabilizer (GammaPrincipal P 1 cl) …` of the ratios `(x, α)`:

1. `analyticAt_comp_halfSpaceOfFin`: holomorphic functions are analytic in `Fin`-coordinates.
2. `exists_eval_ne_zero_of_algIndep`: the image of `x = f_basis / f₀` is Zariski dense.
3. `HasSheetLifts`: the conclusion of `exists_sheet_lifts_of_immersion_and_cusp_escape`.
4. `exists_ratioStabilizer_sheet_lifts`: the assembly. The remaining scheme-side inputs are the
   explicit hypotheses `hR_ann` (minimal polynomial of `α`), `himm` (local biholomorphy of `x` off
   the bad locus), `hsep` (`(x, α)` separates `GammaPrincipal P 1 cl`-orbits off the bad locus,
   supplied by `UniformisationOrbit` once `(x, α)` determines the moduli point) and `hcusp`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section Analytic

/-- A holomorphic function on `ℍ^F` is analytic in the coordinates
`Fin (card (InfinitePlace F)) → ℂ`. -/
theorem analyticAt_comp_halfSpaceOfFin (f : HolomorphicHalfSpaceRing F)
    {z₀ : Fin (Fintype.card (InfinitePlace F)) → ℂ} (hz₀ : z₀ ∈ halfSpaceFinSet F) :
    AnalyticAt ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) z₀ := by
  let L : (Fin (Fintype.card (InfinitePlace F)) → ℂ) →L[ℂ] (InfinitePlace F → ℂ) :=
    ContinuousLinearMap.pi fun w ↦
      ContinuousLinearMap.proj (R := ℂ) (Fintype.equivFin (InfinitePlace F) w)
  have hmaps : Set.MapsTo L (halfSpaceFinSet F) (halfSpaceSet F) := fun z hz w ↦ hz _
  have hf : DifferentiableOn ℂ
      (fun z : InfinitePlace F → ℂ ↦ f.1 fun w ↦ UpperHalfPlane.ofComplex (z w))
      (halfSpaceSet F) := f.2
  have hd : DifferentiableOn ℂ (fun z ↦ f.1 (halfSpaceOfFin z)) (halfSpaceFinSet F) :=
    (hf.comp L.differentiableOn hmaps).congr fun z _ ↦ rfl
  exact hd.analyticAt_of_finiteDimensional (isOpen_halfSpaceFinSet.mem_nhds hz₀)

omit [NumberField.IsTotallyReal F] in
/-- Algebraic independence of the ratios `x = f_basis / f₀` makes their image Zariski dense:
every nonzero polynomial is nonzero at `x(τ)` for some `τ` with `f₀(τ) ≠ 0`. -/
theorem exists_eval_ne_zero_of_algIndep {g : ℕ} {f₀ : HolomorphicHalfSpaceRing F}
    (hf₀_ne : f₀ ≠ 0) {f_basis : Fin g → HolomorphicHalfSpaceRing F}
    (hx_indep :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {Q : MvPolynomial (Fin g) ℂ} (hQ : Q ≠ 0) :
    ∃ τ : HilbertHalfSpace F, f₀.1 τ ≠ 0 ∧
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) Q ≠ 0 := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  obtain ⟨num, halg, hev⟩ :=
    mvPoly_clear_denom_eval_halfSpace Q f₀ f_basis hf₀_ne Q.totalDegree le_rfl
  have hnum_ne : num ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at halg
    exact mul_ne_zero (fun hφ ↦ hQ (hx_indep (hφ.trans (map_zero _).symm)))
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (pow_ne_zero _ hf₀_ne)) halg.symm
  obtain ⟨τ, hτ⟩ : ∃ τ, num.1 τ * f₀.1 τ ≠ 0 := by
    by_contra! hall
    exact mul_ne_zero hnum_ne hf₀_ne (Subtype.ext (funext hall))
  have hf₀τ := right_ne_zero_of_mul hτ
  refine ⟨τ, hf₀τ, fun h0 ↦ left_ne_zero_of_mul hτ ?_⟩
  rw [hev τ _ hf₀τ (fun k ↦ (div_mul_cancel₀ _ hf₀τ).symm), h0, zero_mul]

end Analytic

section Assembly

/-- The analytic sheet package of `S3ComplexModelData`: all `e` sheet lifts `αSheet, τSheet` over
`ℂ^g \ V(Δ · B_bad)` with local holomorphic inverses up to `Γ₀` (conclusion of
`exists_sheet_lifts_of_immersion_and_cusp_escape`). -/
def HasSheetLifts (Γ₀ : Subgroup (GL (Fin 2) F)) (f₀ : HolomorphicHalfSpaceRing F)
    (f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F)
    (α_holo : HilbertHalfSpace F → ℂ) (e : ℕ)
    (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
    (B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) : Prop :=
  monicDiscriminant R e * B_bad ≠ 0 ∧
    ∃ (αSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ)
      (τSheet : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → HilbertHalfSpace F),
      (∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
        R.map (MvPolynomial.eval x) = ∏ j : Fin e, (Polynomial.X - Polynomial.C (αSheet x j))) ∧
      (∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 → ∀ (j : Fin e)
        (k : Fin (Fintype.card (InfinitePlace F))),
        f₀.1 (τSheet x j) ≠ 0 ∧ (f_basis k).1 (τSheet x j) = x k * f₀.1 (τSheet x j) ∧
        α_holo (τSheet x j) = αSheet x j) ∧
      (∀ x₀, MvPolynomial.eval x₀ (monicDiscriminant R e * B_bad) ≠ 0 →
        (∀ i j : Fin e, i ≠ j → αSheet x₀ i ≠ αSheet x₀ j) →
        ∃ W ∈ 𝓝 x₀, ∃ (α' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → ℂ)
          (τ' : (Fin (Fintype.card (InfinitePlace F)) → ℂ) → Fin e → (InfinitePlace F → ℂ)),
          (∀ j, DifferentiableOn ℂ (fun x ↦ α' x j) W ∧
            DifferentiableOn ℂ (fun x ↦ τ' x j) W ∧
            ∀ x ∈ W, τ' x j ∈ halfSpaceSet F) ∧
          ∀ x ∈ W, ∃ σ : Equiv.Perm (Fin e), ∀ j,
            α' x j = αSheet x (σ j) ∧
            ∃ γ ∈ Γ₀,
              γ • (fun w ↦ UpperHalfPlane.ofComplex (τ' x j w)) = τSheet x (σ j))

/-- **Analytic sheet package for the exact invariance group of `(x, α)`:** for a finite-index
`Γ₁ ≤ GammaPrincipal P 1 cl` normalised by `GammaPrincipal P 1 cl` with sub-polynomial growth,
weight-`w` `Γ₁`-forms `f₀, f_basis` without common zero and algebraically independent ratios, and
a weight-`m w` `Γ₁`-form `A` whose ratio `α = A / f₀^m` is a root of the monic irreducible `R`:
if `x` is locally biholomorphic off the bad locus (`himm`), `(x, α)` separates
`GammaPrincipal P 1 cl`-orbits off the bad locus (`hsep`), and the cusps escape (`hcusp`), then
all sheet lifts exist for `Γ₀ = ratioStabilizer` of `(x, α)`, after enlarging the bad locus by an
orbit-refinement polynomial `B_orb`. -/
theorem exists_ratioStabilizer_sheet_lifts (P : PolarizationData F) (cl : NarrowClassGroup F)
    {Γ₁ : Subgroup (GL (Fin 2) F)} (hgrowth : HasSubpolyGrowth Γ₁)
    (hΓ₁ : Γ₁ ≤ GammaPrincipal P 1 cl) [(Γ₁.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex]
    (hnorm : ∀ g ∈ GammaPrincipal P 1 cl, ∀ γ ∈ Γ₁, g * γ * g⁻¹ ∈ Γ₁)
    {w m : ℕ} (hw : 0 < w) (hm : 0 < m) {f₀ : HolomorphicHalfSpaceRing F}
    (hf₀ : f₀ ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) (hf₀_ne : f₀ ≠ 0)
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf : ∀ k, f_basis k ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
    (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    (hx_indep :
      letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      Function.Injective (MvPolynomial.eval₂Hom
        (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
        (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
          algebraMap (HolomorphicHalfSpaceRing F) _ f₀)))
    {A : HolomorphicHalfSpaceRing F}
    (hA : A ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ))
    {e : ℕ} (he_pos : 0 < e) (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
    (hR_monic : R.Monic) (hR_deg : R.natDegree = e)
    (hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))))
    (B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (hB_bad : B_bad ≠ 0)
    (hR_ann : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
        (A.1 τ / f₀.1 τ ^ m) = 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R e * B_bad) ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
            (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    (hsep : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (monicDiscriminant R e * B_bad) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      A.1 τ₁ / f₀.1 τ₁ ^ m = A.1 τ₂ / f₀.1 τ₂ ^ m →
      ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₁ = τ₂)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    ∃ (Γ₀ : Subgroup (GL (Fin 2) F))
      (B_orb : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
      Γ₁ ≤ Γ₀ ∧ Γ₀ ≤ GammaPrincipal P 1 cl ∧ B_orb ≠ 0 ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) e R (B_bad * B_orb) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hG₁ : GammaPrincipal P 1 cl ≤ GL2Plus F := inf_le_left
  -- The weight-`m w` family `f_basis^m`, `f_basis * f₀^(m-1)`, `A` over `f₀^m`.
  have hW : (((m * w : ℕ)) : ℤ) = (m : ℤ) * (w : ℤ) := Nat.cast_mul m w
  have hpow_mem {x : HolomorphicHalfSpaceRing F} (hx : x ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ))
      (n : ℕ) : x ^ n ∈ classicalSubgroupSubmodule Γ₁ ((n : ℤ) * (w : ℤ)) :=
    classicalSubgroupForms_pow_mem hx n
  have hf₀m : f₀ ^ m ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ) := by
    rw [hW]; exact hpow_mem hf₀ m
  have hf₀m_ne : f₀ ^ m ≠ 0 := pow_ne_zero m hf₀_ne
  have hmix {x : HolomorphicHalfSpaceRing F} (hx : x ∈ classicalSubgroupSubmodule Γ₁ (w : ℤ)) :
      x * f₀ ^ (m - 1) ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ) := by
    have h := classicalSubgroupSubmodule_mul_mem hx (hpow_mem hf₀ (m - 1))
    rwa [show (w : ℤ) + ((m - 1 : ℕ) : ℤ) * (w : ℤ) = ((m * w : ℕ) : ℤ) by
      rw [Nat.cast_sub hm]; push_cast; ring] at h
  let h' : Fin (Fintype.card (InfinitePlace F)) ⊕ Fin (Fintype.card (InfinitePlace F)) ⊕ Unit →
      HolomorphicHalfSpaceRing F :=
    Sum.elim (fun k ↦ f_basis k ^ m) (Sum.elim (fun k ↦ f_basis k * f₀ ^ (m - 1)) fun _ ↦ A)
  have hh' : ∀ a, h' a ∈ classicalSubgroupSubmodule Γ₁ ((m * w : ℕ) : ℤ) := by
    rintro (k | k | u)
    · change f_basis k ^ m ∈ _
      rw [hW]; exact hpow_mem (hf k) m
    · exact hmix (hf k)
    · exact hA
  obtain ⟨B_orb, hB_orb_ne, hB_orb⟩ := exists_orbit_refinement_poly hgrowth hG₁ hΓ₁ hnorm
    (Nat.mul_pos hm hw) h' hh' hf₀m hf₀m_ne (fun k ↦ f_basis k * f₀ ^ (m - 1))
    (fun k ↦ hmix (hf k))
  have hΓ₁Γ₀ : Γ₁ ≤ ratioStabilizer (GammaPrincipal P 1 cl) hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m)
      hf₀m_ne := le_ratioStabilizer hΓ₁ hh' hf₀m
  have hfi : ((ratioStabilizer (GammaPrincipal P 1 cl) hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m)
      hf₀m_ne).subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Γ₁.subgroupOf (GammaPrincipal P 1 cl)) fun g hg ↦
      Subgroup.mem_subgroupOf.mpr (hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp hg))
  have hsplit (b : ℂ) : b ^ m = b ^ (m - 1) * b := (pow_sub_one_mul hm.ne' b).symm
  -- Pointwise invariance of the non-vanishing locus, of `x` and of `α`.
  have hinv (γ : GL (Fin 2) F)
      (hγ : γ ∈ ratioStabilizer (GammaPrincipal P 1 cl) hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne)
      (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) : f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m := by
    have hC := hγ.2
    have hne : f₀.1 (γ • τ) ≠ 0 := fun h0 ↦ by
      have hk (k : Fin (Fintype.card (InfinitePlace F))) : (f_basis k).1 (γ • τ) = 0 := by
        have h1 := hC.apply_smul (Sum.inl k) τ
        change (f_basis k).1 (γ • τ) ^ m * f₀.1 τ ^ m =
          (f_basis k).1 τ ^ m * f₀.1 (γ • τ) ^ m at h1
        rw [h0, zero_pow hm.ne', mul_zero] at h1
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h1).resolve_right (pow_ne_zero m hτ))
      rcases hno_common (γ • τ) with h | ⟨k, hk'⟩
      · exact h h0
      · exact hk' (hk k)
    refine ⟨hne, fun k ↦ ?_, ?_⟩
    · have h1 := hC.apply_smul (Sum.inr (Sum.inl k)) τ
      change (f_basis k).1 (γ • τ) * f₀.1 (γ • τ) ^ (m - 1) * f₀.1 τ ^ m =
        (f_basis k).1 τ * f₀.1 τ ^ (m - 1) * f₀.1 (γ • τ) ^ m at h1
      rw [hsplit (f₀.1 τ), hsplit (f₀.1 (γ • τ))] at h1
      rw [div_eq_div_iff hne hτ]
      have hc : f₀.1 (γ • τ) ^ (m - 1) * f₀.1 τ ^ (m - 1) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hτ)
      exact mul_left_cancel₀ hc (by linear_combination h1)
    · have h1 := hC.apply_smul (Sum.inr (Sum.inr ())) τ
      change A.1 (γ • τ) * f₀.1 τ ^ m = A.1 τ * f₀.1 (γ • τ) ^ m at h1
      rw [div_eq_div_iff (pow_ne_zero m hne) (pow_ne_zero m hτ)]
      exact h1
  -- Continuity and analyticity of `α = A / f₀^m` on `f₀ ≠ 0`.
  have hα_cont (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) :
      ContinuousAt (fun τ ↦ A.1 τ / f₀.1 τ ^ m) τ :=
    (continuous_of_holomorphicHalfSpaceRing A).continuousAt.div
      ((continuous_of_holomorphicHalfSpaceRing f₀).continuousAt.pow m) (pow_ne_zero m hτ)
  have hα_an (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) :
      AnalyticAt ℂ (fun z ↦ A.1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z) ^ m)
        (finOfHalfSpace τ) := by
    refine (analyticAt_comp_halfSpaceOfFin A (finOfHalfSpace_mem τ)).div
      ((analyticAt_comp_halfSpaceOfFin f₀ (finOfHalfSpace_mem τ)).pow m) ?_
    rw [halfSpaceOfFin_finOfHalfSpace]; exact pow_ne_zero m hτ
  -- The enlarged bad locus.
  have hgood_of {x : Fin (Fintype.card (InfinitePlace F)) → ℂ}
      (hx : MvPolynomial.eval x (monicDiscriminant R e * (B_bad * B_orb)) ≠ 0) :
      MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 ∧
        MvPolynomial.eval x B_orb ≠ 0 := by
    simp only [map_mul, mul_ne_zero_iff] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  have hx' (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) :
      (fun k ↦ (f_basis k * f₀ ^ (m - 1)).1 τ / (f₀ ^ m).1 τ) =
        fun k ↦ (f_basis k).1 τ / f₀.1 τ := by
    funext k
    change (f_basis k).1 τ * f₀.1 τ ^ (m - 1) / f₀.1 τ ^ m = _
    rw [hsplit, mul_comm ((f_basis k).1 τ), mul_div_mul_left _ _ (pow_ne_zero _ hτ)]
  have hsep' : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁)
        (monicDiscriminant R e * (B_bad * B_orb)) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      A.1 τ₁ / f₀.1 τ₁ ^ m = A.1 τ₂ / f₀.1 τ₂ ^ m →
      ∃ γ ∈ ratioStabilizer (GammaPrincipal P 1 cl) hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne,
        γ • τ₁ = τ₂ := by
    intro τ₁ τ₂ h₁ h₂ hgood hxeq hαeq
    obtain ⟨hg1, hg2⟩ := hgood_of hgood
    refine hB_orb τ₁ τ₂ (pow_ne_zero m h₁) (pow_ne_zero m h₂) (by rw [hx' τ₁ h₁]; exact hg2) ?_
      (hsep τ₁ τ₂ h₁ h₂ hg1 hxeq hαeq)
    rintro (k | k | u)
    · change (f_basis k).1 τ₁ ^ m / f₀.1 τ₁ ^ m = (f_basis k).1 τ₂ ^ m / f₀.1 τ₂ ^ m
      rw [← div_pow, ← div_pow, congrFun hxeq k]
    · exact (congrFun (hx' τ₁ h₁) k).trans ((congrFun hxeq k).trans (congrFun (hx' τ₂ h₂) k).symm)
    · exact hαeq
  have hne := exists_eval_ne_zero_of_algIndep hf₀_ne hx_indep
    (mul_ne_zero (monicDiscriminant_ne_zero_of_separable hR_monic hR_deg hR_irred.separable)
      (mul_ne_zero hB_bad hB_orb_ne))
  exact ⟨_, B_orb, hΓ₁Γ₀, ratioStabilizer_le, hB_orb_ne, hinv,
    exists_sheet_lifts_of_immersion_and_cusp_escape P 1 cl ratioStabilizer_le hno_common
      (fun γ hγ τ hτ ↦ ⟨(hinv γ hγ τ hτ).1, (hinv γ hγ τ hτ).2.1⟩)
      (fun τ ↦ A.1 τ / f₀.1 τ ^ m) hα_cont hα_an (fun γ hγ τ hτ ↦ (hinv γ hγ τ hτ).2.2)
      he_pos R hR_monic hR_deg hR_irred (B_bad * B_orb) (mul_ne_zero hB_bad hB_orb_ne)
      (fun τ hτ hg ↦ hR_ann τ hτ (hgood_of hg).1) (fun τ hτ hg ↦ himm τ hτ (hgood_of hg).1)
      hsep' hne (fun δ hδ z hz x hx ↦ hcusp δ hδ z hz x (hgood_of hx).1)⟩

end Assembly

end Lib.HilbertModularForms.Silliman.Rationality
