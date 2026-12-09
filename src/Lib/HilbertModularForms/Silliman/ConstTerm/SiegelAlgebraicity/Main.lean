module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrCuspChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CompleteLocalDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicity
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrStdCompat
import Mathlib.Tactic.HaveI

/-!
# All-`p` Completed-Stalk Fraction-Field Surjectivity at Cusps

Public entry points combining `CompleteLocalDescent`, `TangentSurj`, and `SiegelAlgebraicity`:
1. `hfrac_closed_of_exactStabilizer`: closed-point fraction-field surjectivity (`hfrac`) for
   `FormalCuspChartData` in all characteristics (`p = 2` included).
2. `cuspCompletedStalkEquiv_of_exactStabilizer`: returns `CompletedStalkHFracBundle D`
   (`e_cl`, `he_cl_lift`, `e_gen`, `he_gen_lift`, `he_gen_O`, `he_gen_const`), together with
   punctured-cusp morphisms (`puncturedClosedMor`/`puncturedGenericMor`) and completed-stalk
   reflexive pushforward equivalences (`pushforwardEquivClosed`/`Generic`).
3. `cuspCompletedStalkEquiv_yOrbUnr`: specialization to `canonCuspChart_yOrbUnr U hg 𝔫 o j hpr`
   on `yOrbUnr U 𝔫 o`, supplying normality, Noetherianity, G-ring stalks,
   finite-index unit subgroup, nontrivial lattice, and the `g + 1` Krull-dimension bound.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Order
open TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Geometry.RMModuli
open Lib.HilbertModularForms.Silliman.ConstTerm
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section GeneralEntryPoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- **Unconditional All-`p` Closed-Point `hfrac`:**
For any `D : FormalCuspChartData O' toBase` on a normal locally-Noetherian `O'`-scheme `Y` with
G-ring closed cusp stalk, `haug_locus`, and `SiegelCuspAlgebraicityData`, the completed-stalk map
`Ô_{Y, D.c} →+* D.T` is surjective on fraction fields. -/
theorem hfrac_closed_of_exactStabilizer (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ)
    {Γ : Subgroup (GL (Fin 2) F)}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (A : SiegelCuspAlgebraicityData D φ Γ B_ℂ) :
    ∀ s : D.T,
      ∃ a b : AdicCompletion (maximalIdeal (Y.presheaf.stalk D.c)) (Y.presheaf.stalk D.c),
        b ≠ 0 ∧ formalRingQ0LatAdicLiftHom D.ψ b * s = formalRingQ0LatAdicLiftHom D.ψ a :=
  hfrac_closed_of_cotangent_surj hg hnorm D hL_ne hgring_c haug_locus φ
    (cotangent_surj_of_siegelCuspAlgebraicity hg hnorm D hL_ne haug_locus φ A)

/-- **Master Public Entry Point (`cuspCompletedStalkEquiv_of_exactStabilizer`):**
Constructs the complete `CompletedStalkHFracBundle D` (`e_cl`, `he_cl_lift`, `e_gen`,
`he_gen_lift`, `he_gen_O`, `he_gen_const`), valid for ALL primes `p` including `p = 2`.
Use `.puncturedClosedMor`, `.puncturedClosedMor_comp`, `.puncturedGenericMor`,
`.puncturedGenericMor_comp`, `.pushforwardEquivClosed`, and `.pushforwardEquivGeneric`
to extract `ι_cl`, `hι_cl`, `ι_gen`, `hι_gen`, and both completed-stalk pushforward equivalences. -/
def cuspCompletedStalkEquiv_of_exactStabilizer (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (hgring_c : IsGRing (Y.presheaf.stalk D.c))
    (hgring_η : IsGRing (Y.presheaf.stalk D.genericPoint))
    (hdim_c : ringKrullDim (Y.presheaf.stalk D.c) ≤ (Module.finrank ℚ F : WithBot ℕ∞) + 1)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ)
    {Γ : Subgroup (GL (Fin 2) F)}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (A : SiegelCuspAlgebraicityData D φ Γ B_ℂ) :
    CompletedStalkHFracBundle D :=
  completedStalkHFracBundle_of_cotangent_surj hg hnorm D hL_ne hgring_c hgring_η hdim_c
    haug_locus φ (cotangent_surj_of_siegelCuspAlgebraicity hg hnorm D hL_ne haug_locus φ A)

end GeneralEntryPoint

section YOrbUnrSpecialization

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma ringKrullDim_stalk_le_canonYTameUnrChart_finrank_add_one
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((Y_tame_unr U c).presheaf.stalk (canonYTameUnrChart U hg c).c) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) + 1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  have _ : IsLocallyNoetherian (tamePkgOfSetup U hg c).Y_unr :=
    have : IsProper (tamePkgOfSetup U hg c).toBase_unr := (tamePkgOfSetup U hg c).h_proper
    LocallyOfFiniteType.isLocallyNoetherian (tamePkgOfSetup U hg c).toBase_unr
  have h1 := ringKrullDim_stalk_chartOfOpenImmersion (canonYTamePkgChartU U hg c)
    (canonYTameUnrIso U hg c (canonYTameGlobalIso U c)).hom
    (canonYTameUnrIso_hom_snd U hg c (canonYTameGlobalIso U c))
  refine h1.le.trans ?_
  exact ringKrullDim_stalk_le_finrank_add_one (tamePkgOfSetup U hg c)
    (IsPullback.of_hasPullback _ _) (canonYTamePkgCuspData U hg c).d

/-- Unconditional Krull-dimension bound `≤ [F : ℚ] + 1` at the closed cusp stalk of
`canonCuspChart_yOrbUnr U hg 𝔫 o j hpr`. -/
theorem ringKrullDim_stalk_le_canonCuspChart_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    ringKrullDim ((yOrbUnr U 𝔫 o).presheaf.stalk
        (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr).c) ≤
      (Module.finrank ℚ F : WithBot ℕ∞) + 1 := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let D_Z := canonYTameUnrChart U hg c_q
  let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr
  let toZ := yOrbUnrToTame U 𝔫 o j
  have _ : IsFinite toZ := isFinite_yOrbUnrToTame_of_global U 𝔫 o j
  let ref := yOrbUnrChartRefine U 𝔫 o j
  let cp := yOrbUnrStdCuspParams U 𝔫 o j
  have hL_le : rmLevelTorsionQSubmodule (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q) ≤
      yOrbUnrChartL U 𝔫 o j := fun ν hν ↦ ref.hM₀_le hν
  let ι_T : D_Z.T →+* YOrbUnrChartT U 𝔫 o j :=
    formalRingQ0LatOfLeUnitLe hL_le ref.hM₀_le inf_le_left U.S.OUnr
  have hφ_comp (b : Γ(Y_tame_unr U c_q, D_Z.W)) : D.φ (toZ.app D_Z.W b) = ι_T (D_Z.φ b) := by
    let _ : Nonempty (toZ ⁻¹ᵁ D_Z.W) := ⟨⟨D.c, D.hc_mem⟩⟩
    let _ : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    let _ : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
    apply Subtype.ext; apply Subtype.ext
    apply IsFractionRing.injective (FormalQSeries F ref.M_hi U.S.OUnr)
      (FractionRing (FormalQSeries F ref.M_hi U.S.OUnr))
    exact (canonCuspChart_yOrbUnr_φ_spec U hg 𝔫 o j hpr (toZ.app D_Z.W b)).trans
      (yOrbUnrQExpO_comp_yOrbUnrToTame U hg 𝔫 o j (yOrbUnrStdTwistedQExp U 𝔫 o j hpr)
        ref.hM₁_le ref.hM₀_le b)
  have hc_Z_mem : toZ D.c ∈ D_Z.W := D.hc_mem
  have htoZ_c : toZ D.c = D_Z.c := by
    let _ : IsLocalRing D_Z.T := isLocalRing_formalRingQ0Lat
    let _ : IsLocalRing (YOrbUnrChartT U 𝔫 o j) := isLocalRing_formalRingQ0Lat
    have _ : IsLocalHom ι_T := by
      refine isLocalHom_of_map_le ι_T (Ideal.map_le_iff_le_comap.mpr fun t ht ↦ ?_)
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constCoeff_formalRingQ0Lat]
      have hconst : (ι_T t).1.1.coeff (PosSupport.zero (yOrbUnrChartRefine U 𝔫 o j).M_hi) =
          t.1.1.coeff (PosSupport.zero D_Z.M_hi) := by
        change (if h : (0 : F) ∈ (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) then
          t.1.1.coeff ⟨0, h, Or.inl rfl⟩ else 0) = _
        have h0 : (0 : F) ∈ (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) := (PosSupport.zero D_Z.M_hi).2.1
        rw [dite_eq_left h0]; rfl
      rw [hconst]
      exact (isUnit_iff_constCoeff_formalRingQ0Lat t).not.mp ((mem_maximalIdeal _).mp ht)
    have hp_eq : D_Z.hW.primeIdealOf ⟨toZ D.c, hc_Z_mem⟩ = D_Z.hW.primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩ := by
      rw [D_Z.primeIdeal_eq]; refine PrimeSpectrum.ext (Ideal.ext fun b ↦ ?_)
      rw [mem_primeIdealOf_iff_not_isUnit_germ D_Z.hW hc_Z_mem b, Ideal.mem_comap, mem_maximalIdeal,
        mem_nonunits_iff]
      have h1 : IsUnit ((Y_tame_unr U c_q).presheaf.germ D_Z.W (toZ D.c) hc_Z_mem b) ↔
          IsUnit ((yOrbUnr U 𝔫 o).presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D.c hc_Z_mem (toZ.app D_Z.W b)) := by
        rw [← Scheme.Hom.germ_stalkMap_apply toZ D_Z.W D.c hc_Z_mem b]
        exact ⟨fun h ↦ h.map (toZ.stalkMap D.c).hom,
          fun h ↦ isUnit_of_map_unit (toZ.stalkMap D.c).hom _ h⟩
      have h2 : IsUnit ((yOrbUnr U 𝔫 o).presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D.c hc_Z_mem (toZ.app D_Z.W b)) ↔
          IsUnit (ι_T (D_Z.φ b)) := by
        have hψb : D.ψ ((yOrbUnr U 𝔫 o).presheaf.germ (toZ ⁻¹ᵁ D_Z.W) D.c hc_Z_mem (toZ.app D_Z.W b)) =
            ι_T (D_Z.φ b) := (D.hψ_germ (toZ.app D_Z.W b)).trans (hφ_comp b)
        rw [← hψb]
        exact ⟨fun h ↦ h.map D.ψ, fun h ↦ isUnit_of_map_unit D.ψ _ h⟩
      have h3 : IsUnit (ι_T (D_Z.φ b)) ↔ IsUnit (D_Z.evalHom b) := by
        rw [show IsUnit (ι_T (D_Z.φ b)) ↔ IsUnit (D_Z.φ b) from
            ⟨fun h ↦ isUnit_of_map_unit ι_T _ h, fun h ↦ h.map ι_T⟩,
          isUnit_iff_constCoeff_formalRingQ0Lat]; rfl
      rw [h1, h2, h3]
    have hpt := congrArg D_Z.hW.fromSpec hp_eq
    rwa [D_Z.hW.fromSpec_primeIdealOf ⟨toZ D.c, hc_Z_mem⟩,
      D_Z.hW.fromSpec_primeIdealOf ⟨D_Z.c, D_Z.hc_mem⟩] at hpt
  have hfin_dim := ringKrullDim_stalk_le_of_finite toZ D_Z.hW D.hc_mem
  rw [htoZ_c] at hfin_dim
  exact hfin_dim.trans (ringKrullDim_stalk_le_canonYTameUnrChart_finrank_add_one U hg c_q)

/-- **Specialization to `yOrbUnr U 𝔫 o` (all primes `p`, including `p = 2`):**
Builds `CompletedStalkHFracBundle (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr)` with all
scheme-theoretic hypotheses (`IsLocallyNoetherian`, `IsNormalScheme`, `IsGRing`,
`[D.U.FiniteIndex]`, `D.L ≠ ⊥`, and `ringKrullDim ≤ [F : ℚ] + 1`) discharged automatically. -/
def cuspCompletedStalkEquiv_yOrbUnr
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (hpr : primeToPNorm p 𝔫 ∣ orbitDGlob U.G)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)]
    (haug_locus :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) U.S.OUnr
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing U.S.OUnr →+* ℂ)
    {Γ : Subgroup (GL (Fin 2) F)}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (A :
      letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      SiegelCuspAlgebraicityData (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr) φ Γ B_ℂ) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    CompletedStalkHFracBundle (canonCuspChart_yOrbUnr U hg 𝔫 o j hpr) := by
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  haveI : IsProper (yOrbUnrBase U 𝔫 o) := isProper_yOrbUnrBase U 𝔫 o
  haveI : IsLocallyNoetherian (yOrbUnr U 𝔫 o) := isLocallyNoetherian_yOrbUnr U 𝔫 o
  let c_q := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  let D := canonCuspChart_yOrbUnr U hg 𝔫 o j hpr
  have _ : (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q)).FiniteIndex :=
    rmLevelTorsionUnitSubgroup_finiteIndex (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q) (U.G.i c_q)
  have _ : (sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex :=
    CuspCharts.sqCongUnitSubgroup_finiteIndex (F := F)
      (C := (yOrbUnrStdCuspParams U 𝔫 o j).C_unit) (yOrbUnrStdCuspParams U 𝔫 o j).hC_unit.ne'
  haveI : D.U.FiniteIndex := by
    change (rmLevelTorsionUnitSubgroup (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) (U.G.i c_q) ⊓
      sqCongUnitSubgroup (F := F) (yOrbUnrStdCuspParams U 𝔫 o j).C_unit).FiniteIndex
    infer_instance
  have hL_ne : D.L ≠ ⊥ := fun hbot ↦ by
    apply (yOrbUnrChartRefine U 𝔫 o j).M_hi.ne_zero
    apply FractionalIdeal.ext
    intro x
    have hx : x ∈ ((yOrbUnrChartRefine U 𝔫 o j).M_hi : FractionalIdeal (𝓞 F)⁰ F) ↔ x = 0 := by
      change x ∈ D.L ↔ x = 0; rw [hbot]; exact Submodule.mem_bot ℤ
    simpa [FractionalIdeal.mem_zero_iff] using hx
  exact cuspCompletedStalkEquiv_of_exactStabilizer hg (isNormalScheme_yOrbUnr U 𝔫 o) D hL_ne
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) D.c)
    (isGRing_stalk_of_locallyOfFiniteType_OUnr U (yOrbUnrBase U 𝔫 o) D.genericPoint)
    (ringKrullDim_stalk_le_canonCuspChart_yOrbUnr U hg 𝔫 o j hpr)
    haug_locus φ A

end YOrbUnrSpecialization

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
