module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
public import Lib.HilbertModularForms.Silliman.Rationality.AugThetaForms
import Lib.HilbertModularForms.Silliman.Rationality.NoetherNormCover
import Mathlib.Tactic.HaveI

/-!
# Sheet Lifts for the Augmented Theta Model

Constructs sheet lifts for the augmented theta coordinates `rmAugNullForm` and their
invariance group `augThetaLevelGroup`:

* `exists_aug_sheet_lifts`: let `Λ'` be a cone Noether normalization of the augmented theta
  coordinates of dimension `g = [F : ℚ]` satisfying the cusp-escape conclusions of
  `exists_aug_cusp_escape`, with `f₀ = Λ'₀ · θ`, `f_k = Λ'_{k+1} · θ`. Given a primitive
  coordinate `α = A / f₀^m` (`A` a weight-`m · 2 · 2^g` form) with monic irreducible `R`,
  local biholomorphy of `x = f / f₀` off the discriminant locus, and separation of
  `GammaPrincipal P 1 cl`-orbits by `(x, α)`, all sheet lifts exist for the exact invariance
  group `Γ₀` of `(x, α)`, with `augThetaLevelGroup ≤ Γ₀ ≤ GammaPrincipal P 1 cl`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Sheet lifts for the augmented theta model**, parameterized by the scheme-side seam
(`hA`, `R`, `hR_ann`, `himm`, `hsep`). -/
theorem exists_aug_sheet_lifts (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (cl : NarrowClassGroup F) {p0 : ℕ} {e : F} (he : IsOddPolChoice (P.t cl) p0 e) {n r : ℕ}
    (hn : Odd n) (hr : Odd r) (hr1 : 1 < r)
    (hM : 8 * (r * r * n) * polDegree (P.t cl) e ≠ 0)
    [Fintype (RMLevelIndex (P.t cl) e (r * r * n))]
    {Λ' : Fin (Fintype.card (InfinitePlace F) + 1) →
      RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ}
    (hNN : letI : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
      TauCeti.IsNoetherNormalization.{0} ℂ Λ'
        (fun i ↦ algebraMap (HolomorphicHalfSpaceRing F)
          (FractionRing (HolomorphicHalfSpaceRing F)) (rmAugNullForm P cl he hn hr i)))
    {f₀ : HolomorphicHalfSpaceRing F}
    {f_basis : Fin (Fintype.card (InfinitePlace F)) → HolomorphicHalfSpaceRing F}
    (hf₀_def : f₀ = ∑ i, Λ' 0 i • rmAugNullForm P cl he hn hr i)
    (hf_def : ∀ k, f_basis k = ∑ i, Λ' k.succ i • rmAugNullForm P cl he hn hr i)
    (hf₀_ne : f₀ ≠ 0) (hno_common : ∀ τ, f₀.1 τ ≠ 0 ∨ ∃ k, (f_basis k).1 τ ≠ 0)
    {B_cusp : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ} (hB_cusp : B_cusp ≠ 0)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x : Fin (Fintype.card (InfinitePlace F)) → ℂ, MvPolynomial.eval x B_cusp ≠ 0 →
        ¬ ((∀ j, f₀.1 (δ⁻¹ • z j) ≠ 0) ∧
          Tendsto (fun j k ↦ (f_basis k).1 (δ⁻¹ • z j) / f₀.1 (δ⁻¹ • z j)) atTop (𝓝 x)))
    {m : ℕ} (hm : 0 < m) {A : HolomorphicHalfSpaceRing F}
    (hA : A ∈ classicalSubgroupSubmodule (augThetaLevelGroup P cl e n r hM)
      ((m * (2 * 2 ^ Module.finrank ℚ F) : ℕ) : ℤ))
    {d : ℕ} (hd_pos : 0 < d) (R : (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)[X])
    (hR_monic : R.Monic) (hR_deg : R.natDegree = d)
    (hR_irred : Irreducible (R.map (algebraMap (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)
      (FractionRing (MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ)))))
    (B_bad : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ) (hB_bad : B_bad ≠ 0)
    (hR_ann : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R d * B_bad) ≠ 0 →
      (R.map (MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ))).eval
        (A.1 τ / f₀.1 τ ^ m) = 0)
    (himm : ∀ τ, f₀.1 τ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ / f₀.1 τ) (monicDiscriminant R d * B_bad) ≠ 0 →
      AnalyticAt ℂ (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
          (finOfHalfSpace τ) ∧
        ∃ D : (Fin (Fintype.card (InfinitePlace F)) → ℂ) ≃L[ℂ]
            (Fin (Fintype.card (InfinitePlace F)) → ℂ),
          HasFDerivAt (fun z k ↦ (f_basis k).1 (halfSpaceOfFin z) / f₀.1 (halfSpaceOfFin z))
            (D : _ →L[ℂ] _) (finOfHalfSpace τ))
    (hsep : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) (monicDiscriminant R d * B_bad) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      A.1 τ₁ / f₀.1 τ₁ ^ m = A.1 τ₂ / f₀.1 τ₂ ^ m →
      ∃ γ ∈ GammaPrincipal P 1 cl, γ • τ₁ = τ₂) :
    ∃ (Γ₀ : Subgroup (GL (Fin 2) F))
      (B_orb : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
      augThetaLevelGroup P cl e n r hM ≤ Γ₀ ∧ Γ₀ ≤ GammaPrincipal P 1 cl ∧ B_orb ≠ 0 ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) d R (B_bad * B_cusp * B_orb) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hθ_mem := rmAugNullForm_mem P cl he hn hr hF hr1 hM
  have hmem (a : RMLevelIndex (P.t cl) e (r * r * n) ⊕ Unit → ℂ) :
      ∑ i, a i • rmAugNullForm P cl he hn hr i ∈
        classicalSubgroupSubmodule (augThetaLevelGroup P cl e n r hM)
          (((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hθ_mem i)
  -- Algebraic independence of the ratios from the Noether normalization.
  let emb : HolomorphicHalfSpaceRing F →ₐ[ℂ] FractionRing (HolomorphicHalfSpaceRing F) :=
    IsScalarTower.toAlgHom ℂ _ _
  have hlin (j : Fin (Fintype.card (InfinitePlace F) + 1)) :
      ∑ i, Λ' j i • emb (rmAugNullForm P cl he hn hr i) =
        emb (∑ i, Λ' j i • rmAugNullForm P cl he hn hr i) := by
    simp [map_sum, map_smul]
  have hy0 : ∑ i, Λ' 0 i • emb (rmAugNullForm P cl he hn hr i) ≠ 0 := by
    rw [hlin 0, ← hf₀_def]
    exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hf₀_ne
  have hEq : (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F)
        (FractionRing (HolomorphicHalfSpaceRing F)) (f_basis k) /
        algebraMap (HolomorphicHalfSpaceRing F) _ f₀) =
      fun j : Fin (Fintype.card (InfinitePlace F)) ↦
        (∑ i, Λ' j.succ i • emb (rmAugNullForm P cl he hn hr i)) /
          (∑ i, Λ' 0 i • emb (rmAugNullForm P cl he hn hr i)) := funext fun k ↦ by
    have h1 := hlin k.succ
    have h0 := hlin 0
    rw [← hf_def k] at h1
    rw [← hf₀_def] at h0
    exact (congrArg₂ (· / ·) h1 h0).symm
  have hind : Function.Injective (MvPolynomial.eval₂Hom
      (algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)))
      (fun k ↦ algebraMap (HolomorphicHalfSpaceRing F) _ (f_basis k) /
        algebraMap (HolomorphicHalfSpaceRing F) _ f₀)) := by
    rw [hEq]
    exact algIndep_ratios_of_isNoetherNormalization hNN hy0
  have hgood_of {x : Fin (Fintype.card (InfinitePlace F)) → ℂ}
      (hx : MvPolynomial.eval x (monicDiscriminant R d * (B_bad * B_cusp)) ≠ 0) :
      MvPolynomial.eval x (monicDiscriminant R d * B_bad) ≠ 0 ∧
        MvPolynomial.eval x B_cusp ≠ 0 := by
    simp only [map_mul, mul_ne_zero_iff] at hx ⊢
    exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  exact exists_ratioStabilizer_sheet_lifts P cl (hasSubpolyGrowth_augThetaLevelGroup P cl e n r hM)
    (augThetaLevelGroup_le_one P cl e n r hM)
    (fun g hg γ hγ ↦ conj_mem_augThetaLevelGroup P cl e n r hM hg hγ)
    (Nat.mul_pos two_pos (pow_pos two_pos _)) hm (hf₀_def ▸ hmem (Λ' 0)) hf₀_ne
    (fun k ↦ hf_def k ▸ hmem (Λ' k.succ)) hno_common hind hA hd_pos R hR_monic hR_deg hR_irred
    (B_bad * B_cusp) (mul_ne_zero hB_bad hB_cusp)
    (fun τ hτ hg ↦ hR_ann τ hτ (hgood_of hg).1) (fun τ hτ hg ↦ himm τ hτ (hgood_of hg).1)
    (fun τ₁ τ₂ h₁ h₂ hg ↦ hsep τ₁ τ₂ h₁ h₂ (hgood_of hg).1)
    (fun δ hδ z hz x hx ↦ hcusp δ hδ z hz x (hgood_of hx).2)

end Lib.HilbertModularForms.Silliman.Rationality
