module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap.AugIdealTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp.ProperChartTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp.ModPCuspSep
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.TameCuspAugIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormScheme
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperChartAugIdeal
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly.ProperSecCuspLocus
import Mathlib.Tactic.HaveI

/-!
# Augmentation Ideal Prime Containment on Same-Orbit `yOrbUnr` Charts

Proves `haug_same_orb` for `TrueOrbitCuspChartInput`:
1. `augIdeal_le_prime_of_standardCuspChart_yOrbUnr_of_proper`: transfers `augIdeal ≤ Q` onto
   `standardCuspChart_yOrbUnr_of_proper` whenever `sec (genericPoint _)` lands in
   `rmAugCuspLocus`.
2. `haug_same_orb_of_cuspLocus`: constructs `TrueOrbitCuspChartInput.haug_same_orb`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField TauCeti
  TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly

section AugIdealSameOrb

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private theorem augIdeal_le_prime_of_properFiniteFibre_gen
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [CharZero O]
    {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
    [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
    {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
    (D_Z : FormalCuspChartData (F := F) O toZBase)
    (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
    (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
    (toZ : Y ⟶ Z) [IsProper toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
    (hsurj : Function.Surjective toZ) (hfin : (toZ ⁻¹' {D_Z.c}).Finite)
    {L' : Submodule ℤ F} {M_hi' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL' : L' ≤ ((M_hi' : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    (hL_le : D_Z.L ≤ L') (hM_le : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi')
    {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ L', (d_lat : ℤ) • ν ∈ D_Z.L)
    {U' : Subgroup (𝓞 F)ˣ} {hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    (hU_le : U' ≤ D_Z.U)
    {hUL' : ∀ u ∈ U', ∀ ν ∈ L', ((u : (𝓞 F)ˣ) : F) * ν ∈ L'}
    [(U'.subgroupOf D_Z.U).FiniteIndex] [U'.FiniteIndex]
    (hι_int : (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
      (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O).IsIntegral)
    (qExpK : Y.functionField →+* FractionRing (FormalRingQ0Lat L' M_hi' hL' U' hU' hUL' O))
    (hqExpK : ∀ b : Γ(Z, D_Z.W),
      have : Nonempty (toZ ⁻¹ᵁ D_Z.W : Y.Opens) := by
        obtain ⟨y, hy⟩ := hsurj D_Z.c
        exact ⟨⟨y, show toZ y ∈ D_Z.W by rw [hy]; exact D_Z.hc_mem⟩⟩
      qExpK (Y.germToFunctionField (toZ ⁻¹ᵁ D_Z.W) (toZ.app D_Z.W b)) =
        algebraMap _ _ (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL)
          (hL₁ := hL') (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O (D_Z.φ b)))
    (sec₂ : Spec (.of O) ⟶ Y)
    (haug_Z : ∀ (hptZ : (sec₂ ≫ toZ) (closedPoint O) = D_Z.c) (Q_Z : Ideal D_Z.T), Q_Z.IsPrime →
      Q_Z.comap (formalRingQ0LatAdicLiftHom D_Z.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_Z (sec₂ ≫ toZ) hptZ) →
      FormalRingQ0Lat.augIdeal O ≤ Q_Z) :
    let D_orb := D_Z.ofProperFiniteFibre hdim_Z hGR_Y toZ htoZ_over hsurj hfin
      (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hL₀ := D_Z.hL) (hL₁ := hL')
        (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := hUL') O)
      (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le O) hι_int
      (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le O)
      qExpK hqExpK
    ∀ (hpt : sec₂ (closedPoint O) = D_orb.c) (Q : Ideal D_orb.T), Q.IsPrime →
      Q.comap (formalRingQ0LatAdicLiftHom D_orb.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_orb sec₂ hpt) →
      FormalRingQ0Lat.augIdeal O ≤ Q := by
  intro D_orb hpt Q hQp hQ
  have _ : Q.IsPrime := hQp
  exact augIdeal_le_prime_of_properFiniteFibre D_Z hdim_Z hGR_Y toZ htoZ_over hsurj hfin
    hL_le hM_le hd hd_mem hU_le hι_int qExpK hqExpK sec₂ hpt haug_Z Q hQ

/-- Transfers `augIdeal ≤ Q` onto `standardCuspChart_yOrbUnr_of_proper` (with
`ι_T := formalRingQ0LatOfLeUnitLe ...`) from `rmAugCuspLocus` membership of `sec (genericPoint _)`. -/
theorem augIdeal_le_prime_of_standardCuspChart_yOrbUnr_of_proper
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
    {d_lat : ℕ} (hd : 0 < d_lat)
    (hd_mem : ∀ ν ∈ L', (d_lat : ℤ) • ν ∈
      (standardCuspChart_Y_tame_unr_cusp U hg (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).L)
    (hU_le : U' ≤ (standardCuspChart_Y_tame_unr_cusp U hg
      (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U)
    [(U'.subgroupOf (standardCuspChart_Y_tame_unr_cusp U hg
      (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U).FiniteIndex]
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
          (D_Z.φ b)))
    (sec : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 o)
    (hcusp : (sec ≫ yOrbUnrToGlobal U 𝔫 o ≫ yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j)
        (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    let D_orb := standardCuspChart_yOrbUnr_of_proper U hg 𝔫 o j
      (formalRingQ0LatOfLeUnitLe hL_le hM_le hU_le (hUL₁ := hUL') U.S.OUnr)
      (formalRingQ0LatOfLeUnitLe_injective hL_le hM_le hU_le U.S.OUnr) hι_int
      (formalRingQ0LatOfLeUnitLe_constHom hL_le hM_le hU_le U.S.OUnr)
      qExpK hqExpK
    ∀ (hpt : sec (closedPoint U.S.OUnr) = D_orb.c)
      (Q_id : Ideal D_orb.T), Q_id.IsPrime →
      Q_id.comap (formalRingQ0LatAdicLiftHom D_orb.ψ) =
        RingHom.ker (sectionCompletedEvalHom D_orb sec hpt) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id := by
  let : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let c := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let hConst := orbitK1ConstantsPropμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  let : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) :=
    isIntegral_yOrbUnr_of_constants U 𝔫 o hConst
  let : IsNormalScheme (yOrbUnr U 𝔫 o) := isNormalScheme_yOrbUnr U 𝔫 o
  let : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let : IsLocallyNoetherian (Y_tame_unr U c) := isLocallyNoetherian_Y_tame_unr U c
  let : IsProper (yOrbUnrToTame U 𝔫 o j) := isProper_yOrbUnrToTame U 𝔫 o j
  have : CharZero U.S.OUnr := U.S.charZero_oUnr
  have hcusp_Z : ((sec ≫ yOrbUnrToTame U 𝔫 o j) ≫ prY_tame_unr U c ≫
        rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)) (genericPoint (Spec (.of U.S.OUnr))) ∈
      rmAugCuspLocus (U.G.C0_aug c) := by
    rw [Category.assoc sec, ← Category.assoc (yOrbUnrToTame U 𝔫 o j), yOrbUnrToTame_toGlobal,
      Category.assoc (yOrbUnrToGlobal U 𝔫 o), yOrbμToMinCompact_toNull]
    exact hcusp
  exact augIdeal_le_prime_of_properFiniteFibre_gen (standardCuspChart_Y_tame_unr_cusp U hg c)
    (ringKrullDim_stalk_le_standardCuspChart_Y_tame_unr_cusp U hg c)
    (isGRing_stalk_yOrbUnr U 𝔫 o) (yOrbUnrToTame U 𝔫 o j) (yOrbUnrToTame_base U 𝔫 o j)
    (surjective_yOrbUnrToTame U 𝔫 o j)
    (finite_preimage_yOrbUnrToTame_of_cusp U 𝔫 o j
      (standardCuspChart_Y_tame_unr_cusp_c_mem_cuspLocus U hg c))
    hL_le hM_le hd hd_mem hU_le hι_int qExpK (fun b ↦ hqExpK b) sec
    (fun hptZ Q_Z hQ_Zp hQ_Z ↦
      haveI := hQ_Zp
      augIdeal_le_prime_of_tame_cusp U hg c (sec ≫ yOrbUnrToTame U 𝔫 o j) hptZ hcusp_Z Q_Z hQ_Z)

/-- Assembles `TrueOrbitCuspChartInput.haug_same_orb` from per-orbit `rmAugCuspLocus` membership
and `augIdeal_le_prime` on `rmAugCuspLocus` sections. -/
theorem haug_same_orb_of_cuspLocus (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (orbIdx : Quotient (cuspDiaSetoid p 𝔫) → OrbitIndex 𝔫)
    (chartOrb : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      FormalCuspChartData (F := F) U.S.OUnr (yOrbUnrBase U 𝔫 (orbIdx q)))
    (hsec_cusp : ∀ q : Quotient (cuspDiaSetoid p 𝔫),
      ∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) × OrbitQ 𝔫,
        ((chartOrb q).section_ ≫ yOrbUnrToGlobal U 𝔫 (orbIdx q) ≫
            yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) j)
          (genericPoint (Spec (.of U.S.OUnr))) ∈
          rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) j.2)))
    (haug_locus : ∀ (q : Quotient (cuspDiaSetoid p 𝔫))
      (sec : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx q)),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      ∀ (hpt : sec (closedPoint U.S.OUnr) = (chartOrb q).c),
        (∃ j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) × OrbitQ 𝔫,
          (sec ≫ yOrbUnrToGlobal U 𝔫 (orbIdx q) ≫
              yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) j)
            (genericPoint (Spec (.of U.S.OUnr))) ∈
            rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 (orbIdx q)) j.2))) →
        ∀ Q_id : Ideal (chartOrb q).T, Q_id.IsPrime →
          Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrb q).ψ) =
            RingHom.ker (sectionCompletedEvalHom (chartOrb q) sec hpt) →
          FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id) :
    ∀ (q₁ q₂ : Quotient (cuspDiaSetoid p 𝔫)) (ho : orbIdx q₁ = orbIdx q₂)
      (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 (orbIdx q₁))),
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let sec₁ : Spec (.of U.S.OUnr) ⟶ yOrbUnr U 𝔫 (orbIdx q₂) :=
        (chartOrb q₁).section_ ≫ (yOrbUnrAct U 𝔫 (orbIdx q₁) h).asIso.hom ≫
          eqToHom (congrArg (yOrbUnr U 𝔫) ho)
      ∀ (hpt : sec₁ (closedPoint U.S.OUnr) = (chartOrb q₂).c)
        (Q_id : Ideal (chartOrb q₂).T), Q_id.IsPrime →
        Q_id.comap (formalRingQ0LatAdicLiftHom (chartOrb q₂).ψ) =
          RingHom.ker (sectionCompletedEvalHom (chartOrb q₂) sec₁ hpt) →
        FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q_id := by
  intro q₁ q₂ ho h sec₁ hpt Q_id hQp hQ
  obtain ⟨j₁, hj₁⟩ := hsec_cusp q₁
  obtain ⟨j₂, hj₂⟩ := hsec_cusp q₂
  refine haug_locus q₂ sec₁ hpt ⟨j₂, ?_⟩ Q_id hQp hQ
  exact mem_rmAugCuspLocus_of_yOrbUnrAct U 𝔫 ho h (chartOrb q₁).section_ j₁ hj₁ j₂

end AugIdealSameOrb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
