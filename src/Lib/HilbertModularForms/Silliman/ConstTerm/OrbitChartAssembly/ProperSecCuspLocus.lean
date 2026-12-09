module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ProperChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocusTame
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocusHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.CuspDichotomy
import Mathlib.Tactic.HaveI

/-!
# Generic-Point Cusp-Locus Membership on Proper `yOrbUnr` Charts

1. `constCoeffHom_formalRingQ0LatOfLeUnitLe`: `constCoeffHom` compatibility along lattice/unit inclusions.
2. `yOrbActμ_comp_factor` & `mem_rmAugCuspLocus_of_yOrbUnrAct`: `yOrbUnrAct` preserves
   `rmAugCuspLocus` membership across all factors via `yOrbμ_cusp_dichotomy`.
3. `mem_rmAugCuspCharLocus_of_fst_eq`: re-exported from `ProperSecCuspLocusTame`.
4. `standardCuspChart_yOrbUnr_of_proper_sec_mem_cuspLocus`: the section of
   `standardCuspChart_yOrbUnr_of_proper` sends `genericPoint (Spec U.S.OUnr)` into `rmAugCuspLocus`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence New New.Variety.ThetaNull
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section ProperSecCuspLocus

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

theorem constCoeffHom_formalRingQ0LatOfLeUnitLe
    {L₀ L₁ : Submodule ℤ F} {M_hi₀ M_hi₁ : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL₀ : L₀ ≤ ((M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {hL₁ : L₁ ≤ ((M_hi₁ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : L₀ ≤ L₁) (hM_le : (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi₁)
    {U₀ U₁ : Subgroup (𝓞 F)ˣ} (hU_le : U₁ ≤ U₀)
    {hU₀ : U₀ ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL₀ : ∀ u ∈ U₀, ∀ ν ∈ L₀, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₀}
    {hUL₁ : ∀ u ∈ U₁, ∀ ν ∈ L₁, ((u : (𝓞 F)ˣ) : F) * ν ∈ L₁}
    (R : Type*) [CommRing R]
    (x : FormalRingQ0Lat L₀ M_hi₀ hL₀ U₀ hU₀ hUL₀ R) :
    FormalRingQ0Lat.constCoeffHom R
        (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := hL₀) (hL₁ := hL₁)
          (hU₀ := hU₀) (hUL₀ := hUL₀) (hUL₁ := hUL₁) R x) =
      FormalRingQ0Lat.constCoeffHom R x := by
  classical
  have h0 : (PosSupport.zero M_hi₁ : F) ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.zero_mem _
  change (if h : (PosSupport.zero M_hi₁ : F) ∈ (M_hi₀ : FractionalIdeal (𝓞 F)⁰ F) then
      x.1.1.coeff ⟨(PosSupport.zero M_hi₁ : F), h, (PosSupport.zero M_hi₁).2.2⟩
    else 0) = x.1.1.coeff (PosSupport.zero M_hi₀)
  rw [dite_eq_left h0]
  exact congrArg x.1.1.coeff (Subtype.ext rfl)

theorem yOrbActμ_comp_factor (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (h : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    (yOrbActμ M 𝔫 c₀ h).asIso.hom ≫ yOrbFactorμ M 𝔫 c₀ j = yOrbFactorμ M 𝔫 c₀ (j.1 * h, j.2) := by
  change yOrbActHomOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h ≫
      (yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left) =
    yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) ≫
      ((orbitBaseClosure M 𝔫 c₀).proj (j.1 * h, j.2)).left
  rw [← Category.assoc, yOrbActHomOfField_toBase, Category.assoc]
  exact congrArg (yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) ≫ Over.Hom.left ·)
    (orbitBaseActOver_proj M 𝔫 c₀ h j)

/-- If `sec₁ (genericPoint _)` lands in `rmAugCuspLocus` on some factor `j₁`, then for ANY
`ho : o₁ = o₂`, `h : OrbitG0`, and factor `j₂`, the `yOrbUnrAct`-translate of `sec₁` lands in
`rmAugCuspLocus` on factor `j₂`. -/
theorem mem_rmAugCuspLocus_of_yOrbUnrAct (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {o₁ o₂ : OrbitIndex 𝔫} (ho : o₁ = o₂)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o₁))
    (sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 o₁)
    (j₁ : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o₁) × OrbitQ 𝔫)
    (hcusp : (sec₁ ≫ yOrbUnrToGlobal U 𝔫 o₁ ≫
        yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) j₁) (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o₁) j₁.2)))
    (j₂ : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o₂) × OrbitQ 𝔫) :
    ((sec₁ ≫ (yOrbUnrAct U 𝔫 o₁ h).asIso.hom ≫ eqToHom (congrArg (yOrbUnr U 𝔫) ho)) ≫
        yOrbUnrToGlobal U 𝔫 o₂ ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o₂) j₂)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o₂) j₂.2)) := by
  subst ho
  rw [eqToHom_refl, Category.comp_id]
  have hact_fst : (yOrbUnrAct U 𝔫 o₁ h).asIso.hom ≫ yOrbUnrToGlobal U 𝔫 o₁ =
      yOrbUnrToGlobal U 𝔫 o₁ ≫ (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) h).asIso.hom :=
    pullback.lift_fst _ _ _
  have hcomp : (sec₁ ≫ (yOrbUnrAct U 𝔫 o₁ h).asIso.hom) ≫ yOrbUnrToGlobal U 𝔫 o₁ ≫
        yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) j₂ =
      sec₁ ≫ yOrbUnrToGlobal U 𝔫 o₁ ≫
        yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) (j₂.1 * h, j₂.2) := by
    rw [Category.assoc, ← Category.assoc ((yOrbUnrAct U 𝔫 o₁ h).asIso.hom), hact_fst,
      Category.assoc, yOrbActμ_comp_factor]
  rw [hcomp]
  let x : yOrbμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) :=
    yOrbUnrToGlobal U 𝔫 o₁ (sec₁ (genericPoint (Spec (.of U.S.OUnr))))
  have hx1 : yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o₁) j₁ x ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o₁) j₁.2)) := hcusp
  exact (yOrbμ_cusp_dichotomy U.G 𝔫 (orbitBaseClass 𝔫 o₁) x).resolve_right
    (fun hnot ↦ hnot j₁ hx1) (j₂.1 * h, j₂.2)

/-- The section of `standardCuspChart_yOrbUnr_of_proper` (with `ι_T := formalRingQ0LatOfLeUnitLe ...`)
maps `genericPoint (Spec U.S.OUnr)` into `rmAugCuspLocus` on factor `j`. -/
theorem standardCuspChart_yOrbUnr_of_proper_sec_mem_cuspLocus
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'} [U'.FiniteIndex]
    (hL_le : (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).L ≤ L')
    (hM_le : ((standardCuspChart_Y_tame_unr_cusp U hg
        (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    (hU_le : U' ≤ (standardCuspChart_Y_tame_unr_cusp U hg
      (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U)
    (hι_int :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL') U.S.OUnr).IsIntegral)
    (qExpK :
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
      (yOrbUnr U 𝔫 o).functionField →+*
        FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr))
    (hqExpK : ∀ b : Γ(Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2),
        (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).W),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      letI : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
        isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
      let D_Z := standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      have : Nonempty (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W : (yOrbUnr U 𝔫 o).Opens) := by
        obtain ⟨y, hy⟩ := surjective_yOrbUnrToTame U 𝔫 o j D_Z.c
        exact ⟨⟨y, show yOrbUnrToTame U 𝔫 o j y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK ((yOrbUnr U 𝔫 o).germToFunctionField (yOrbUnrToTame U 𝔫 o j ⁻¹ᵁ D_Z.W)
          ((yOrbUnrToTame U 𝔫 o j).app D_Z.W b)) =
        algebraMap _ _ (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL') U.S.OUnr
          (D_Z.φ b))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D_orb := standardCuspChart_yOrbUnr_of_proper U hg 𝔫 o j
      (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL') U.S.OUnr)
      (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le U.S.OUnr) hι_int
      (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le U.S.OUnr) qExpK hqExpK
    (D_orb.section_ ≫ yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) := by
  intro D_orb
  have : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let c := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let D_Z := standardCuspChart_Y_tame_unr_cusp U hg c
  let ι_T : D_Z.T →+* FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' U.S.OUnr :=
    formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') U.S.OUnr
  have : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
    isIntegral_yOrbUnr_of_constants U 𝔫 o (orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o))
  have : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  have : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  have : IsLocallyNoetherian (Y_tame_unr U c) := isLocallyNoetherian_Y_tame_unr U c
  have : IsProper (yOrbUnrToTame U 𝔫 o j) := isProper_yOrbUnrToTame U 𝔫 o j
  have : CharZero U.S.OUnr := U.S.charZero_oUnr
  have hsec_comp : D_orb.section_ ≫ yOrbUnrToTame U 𝔫 o j = D_Z.section_ :=
    ofProperFiniteFibre_section_comp D_Z
      (ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp U hg c)
      (isGRing_stalk_yOrbUnr U 𝔫 o) (yOrbUnrToTame U 𝔫 o j) (yOrbUnrToTame_base U 𝔫 o j)
      (surjective_yOrbUnrToTame U 𝔫 o j)
      (finite_preimage_yOrbUnrToTame_of_cusp U 𝔫 o j
        (standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus U hg c))
      ι_T (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le U.S.OUnr) hι_int
      (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le U.S.OUnr)
      qExpK (fun b ↦ hqExpK b)
      (constCoeffHom_formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le U.S.OUnr)
  have hcomp_C0 : D_orb.section_ ≫ yOrbUnrToGlobal U 𝔫 o ≫
        yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j =
      D_Z.section_ ≫ prY_tame_unr U c ≫ rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) := by
    rw [← yOrbμToMinCompact_toNull U.G 𝔫 (orbitBaseClass 𝔫 o) j,
      ← Category.assoc (yOrbUnrToGlobal U 𝔫 o), ← yOrbUnrToTame_toGlobal U 𝔫 o j,
      ← Category.assoc, ← Category.assoc, hsec_comp, Category.assoc]
  rw [hcomp_C0]
  exact tameCusp_sec_mem_cuspLocus U hg c

end ProperSecCuspLocus
end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
