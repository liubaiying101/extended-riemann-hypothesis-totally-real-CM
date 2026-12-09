module

public import Lib.HilbertModularForms.Silliman.Rationality.AugComplexModel
public import Lib.HilbertModularForms.Silliman.Rationality.SchemeModel.SheetLiftsLe
import Lib.HilbertModularForms.Silliman.Rationality.RatioStabilizer
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Orbit Separation Upgrade for `exists_ratioStabilizer_sheet_lifts_le` (`ExtSheetSep`)

Identical to `SheetLiftsLe.exists_ratioStabilizer_sheet_lifts_le`, additionally exporting the
already-proved `Γ₀`-orbit separation `hsep'` on `{Δ · B_bad · B_orb ≠ 0}` alongside `HasSheetLifts`.
-/

@[expose] public section

noncomputable section

open Complex Filter MvPolynomial NumberField NumberField.InfinitePlace Polynomial Topology
  UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `exists_ratioStabilizer_sheet_lifts_le` with the `Γ₀`-orbit separation `hsep'` exported. -/
theorem exists_ratioStabilizer_sheet_lifts_le_sep (P : PolarizationData F) (cl : NarrowClassGroup F)
    {Γ₁ G : Subgroup (GL (Fin 2) F)} (hgrowth : HasSubpolyGrowth Γ₁)
    (hΓ₁G : Γ₁ ≤ G) (hG : G ≤ GammaPrincipal P 1 cl)
    [(Γ₁.subgroupOf (GammaPrincipal P 1 cl)).FiniteIndex]
    (hnorm : ∀ g ∈ G, ∀ γ ∈ Γ₁, g * γ * g⁻¹ ∈ Γ₁)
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
      ∃ γ ∈ G, γ • τ₁ = τ₂)
    (hcusp : ∀ δ ∈ GL2Plus F, ∀ z : ℕ → HilbertHalfSpace F, Tendsto z atTop (atImInfty (F := F)) →
      ∀ x, MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 →
        ¬ ((∀ n, f₀.1 (δ⁻¹ • z n) ≠ 0) ∧
          Tendsto (fun n k ↦ (f_basis k).1 (δ⁻¹ • z n) / f₀.1 (δ⁻¹ • z n)) atTop (𝓝 x))) :
    ∃ (Γ₀ : Subgroup (GL (Fin 2) F))
      (B_orb : MvPolynomial (Fin (Fintype.card (InfinitePlace F))) ℂ),
      Γ₁ ≤ Γ₀ ∧ Γ₀ ≤ G ∧ B_orb ≠ 0 ∧
      (∀ γ ∈ Γ₀, ∀ τ, f₀.1 τ ≠ 0 → f₀.1 (γ • τ) ≠ 0 ∧
        (∀ k, (f_basis k).1 (γ • τ) / f₀.1 (γ • τ) = (f_basis k).1 τ / f₀.1 τ) ∧
        A.1 (γ • τ) / f₀.1 (γ • τ) ^ m = A.1 τ / f₀.1 τ ^ m) ∧
      HasSheetLifts Γ₀ f₀ f_basis (fun τ ↦ A.1 τ / f₀.1 τ ^ m) e R (B_bad * B_orb) ∧
      (∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
        MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁)
          (monicDiscriminant R e * (B_bad * B_orb)) ≠ 0 →
        (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
        A.1 τ₁ / f₀.1 τ₁ ^ m = A.1 τ₂ / f₀.1 τ₂ ^ m →
        ∃ γ ∈ Γ₀, γ • τ₁ = τ₂) := by
  let _ : IsDomain (HolomorphicHalfSpaceRing F) := isDomain_holomorphicHalfSpaceRing
  have hG₁ : G ≤ GL2Plus F := hG.trans inf_le_left
  have hfiG : (Γ₁.subgroupOf G).FiniteIndex := by
    refine ⟨?_⟩
    change Γ₁.relIndex G ≠ 0
    have h1 : Γ₁.relIndex (GammaPrincipal P 1 cl) ≠ 0 :=
      Subgroup.FiniteIndex.index_ne_zero (H := Γ₁.subgroupOf (GammaPrincipal P 1 cl))
    rw [← Subgroup.relIndex_mul_relIndex Γ₁ G (GammaPrincipal P 1 cl) hΓ₁G hG] at h1
    exact left_ne_zero_of_mul h1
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
    · change f_basis k ^ m ∈ _; rw [hW]; exact hpow_mem (hf k) m
    · exact hmix (hf k)
    · exact hA
  obtain ⟨B_orb, hB_orb_ne, hB_orb⟩ := exists_orbit_refinement_poly hgrowth hG₁ hΓ₁G hnorm
    (Nat.mul_pos hm hw) h' hh' hf₀m hf₀m_ne (fun k ↦ f_basis k * f₀ ^ (m - 1)) (fun k ↦ hmix (hf k))
  have hΓ₁Γ₀ : Γ₁ ≤ ratioStabilizer G hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne :=
    le_ratioStabilizer hΓ₁G hh' hf₀m
  have hfi : ((ratioStabilizer G hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne).subgroupOf
      (GammaPrincipal P 1 cl)).FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Γ₁.subgroupOf (GammaPrincipal P 1 cl)) fun g hg ↦
      Subgroup.mem_subgroupOf.mpr (hΓ₁Γ₀ (Subgroup.mem_subgroupOf.mp hg))
  have hsplit (b : ℂ) : b ^ m = b ^ (m - 1) * b := (pow_sub_one_mul hm.ne' b).symm
  have hinv (γ : GL (Fin 2) F)
      (hγ : γ ∈ ratioStabilizer G hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne)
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
      exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ hτ))
        (by linear_combination h1)
    · have h1 := hC.apply_smul (Sum.inr (Sum.inr ())) τ
      change A.1 (γ • τ) * f₀.1 τ ^ m = A.1 τ * f₀.1 (γ • τ) ^ m at h1
      rwa [div_eq_div_iff (pow_ne_zero m hne) (pow_ne_zero m hτ)]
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
  have hgood_of {x : Fin (Fintype.card (InfinitePlace F)) → ℂ}
      (hx : MvPolynomial.eval x (monicDiscriminant R e * (B_bad * B_orb)) ≠ 0) :
      MvPolynomial.eval x (monicDiscriminant R e * B_bad) ≠ 0 ∧ MvPolynomial.eval x B_orb ≠ 0 := by
    simp only [map_mul, mul_ne_zero_iff] at hx ⊢; exact ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  have hx' (τ : HilbertHalfSpace F) (hτ : f₀.1 τ ≠ 0) :
      (fun k ↦ (f_basis k * f₀ ^ (m - 1)).1 τ / (f₀ ^ m).1 τ) =
        fun k ↦ (f_basis k).1 τ / f₀.1 τ := funext fun k ↦ by
    change (f_basis k).1 τ * f₀.1 τ ^ (m - 1) / f₀.1 τ ^ m = _
    rw [hsplit, mul_comm ((f_basis k).1 τ), mul_div_mul_left _ _ (pow_ne_zero _ hτ)]
  have hsep' : ∀ τ₁ τ₂, f₀.1 τ₁ ≠ 0 → f₀.1 τ₂ ≠ 0 →
      MvPolynomial.eval (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁)
        (monicDiscriminant R e * (B_bad * B_orb)) ≠ 0 →
      (fun k ↦ (f_basis k).1 τ₁ / f₀.1 τ₁) = (fun k ↦ (f_basis k).1 τ₂ / f₀.1 τ₂) →
      A.1 τ₁ / f₀.1 τ₁ ^ m = A.1 τ₂ / f₀.1 τ₂ ^ m →
      ∃ γ ∈ ratioStabilizer G hG₁ ((m * w : ℕ) : ℤ) h' (f₀ ^ m) hf₀m_ne, γ • τ₁ = τ₂ := by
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
    exists_sheet_lifts_of_immersion_and_cusp_escape P 1 cl (ratioStabilizer_le.trans hG)
      hno_common (fun γ hγ τ hτ ↦ ⟨(hinv γ hγ τ hτ).1, (hinv γ hγ τ hτ).2.1⟩)
      (fun τ ↦ A.1 τ / f₀.1 τ ^ m) hα_cont hα_an (fun γ hγ τ hτ ↦ (hinv γ hγ τ hτ).2.2)
      he_pos R hR_monic hR_deg hR_irred (B_bad * B_orb) (mul_ne_zero hB_bad hB_orb_ne)
      (fun τ hτ hg ↦ hR_ann τ hτ (hgood_of hg).1) (fun τ hτ hg ↦ himm τ hτ (hgood_of hg).1)
      hsep' hne (fun δ hδ z hz x hx ↦ hcusp δ hδ z hz x (hgood_of hx).1),
    hsep'⟩

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
