module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSpeiserDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitTwistedQExpCompat
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.HolomorphicIdentity
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Pointwise Evaluation of `orbitTwistedToFracℂ` on `yOrbμ` Sections (`YOrbMuFracEval`)

1. `yOrbμFunctionFieldEquiv_eq_yOrbFuncFieldToL`: identifies the two canonical maps
   `K(yOrbμ M 𝔫 c₀) → OrbitTwistedField M 𝔫 c₀`.
2. `orbitTwistedToFracℂ_yOrbSecToL_eval`: equates `orbitTwistedToFracℂ (yOrbSecToL U_Z b) = fN / fD`
   with `fN.1 τ = fD.1 τ * ofSection b (.of ℂ) (yOrbComplexPt τ)` for every `τ` landing in `U_Z`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing NumberField
  NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section YOrbMuEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `yOrbμFunctionFieldEquiv` and `yOrbFuncFieldToL` coincide on `(yOrbμ M 𝔫 c₀).functionField`. -/
lemma yOrbμFunctionFieldEquiv_eq_yOrbFuncFieldToL (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    ∀ x : (yOrbμ M 𝔫 c₀).functionField,
      yOrbμFunctionFieldEquiv M 𝔫 c₀ x = (yOrbFuncFieldToL M 𝔫 c₀).hom x := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  have hhom : normFunctionFieldHom (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀) =
      yOrbFuncFieldToL M 𝔫 c₀ := by
    apply Spec.map_injective
    have hmono : Mono ((yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))) := inferInstance
    apply hmono.right_cancellation
    exact (specMap_normFunctionFieldHom_comp_fromSpecStalk
      (orbitBaseScheme M 𝔫 c₀) (OrbitTwistedField M 𝔫 c₀)).trans
      (specMap_yOrbFuncFieldToL M 𝔫 c₀).symm
  intro x
  exact ConcreteCategory.congr_hom hhom x

private lemma exists_hol_pair_of_locTensor (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {τ : HilbertHalfSpace F}
    (hτW : LandsIn (orbitK1Pt M 𝔫 c₀ τ) (stdBaseQD M 𝔫 c₀).ch.W_K1)
    (xA : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW
      OrbitK1LocRing M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW ⊗[M.KGlob] OrbitEcyc M 𝔫) :
    letI : Nonempty (stdBaseQD M 𝔫 c₀).ch.W_K1 := ⟨⟨_, landsIn_iff_mem.mp hτW⟩⟩
    ∃ gN gD : HolomorphicHalfSpaceRing F, gD.1 τ ≠ 0 ∧
      orbitCompToFracℂ M 𝔫 c₀
        (orbitK1LocTensorIncl M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1
          (stdBaseQD M 𝔫 c₀).ch.hW_K1_aff τ hτW xA) =
        algebraMap (HolomorphicHalfSpaceRing F) _ gN / algebraMap (HolomorphicHalfSpaceRing F) _ gD ∧
      gN.1 τ = gD.1 τ * orbitK1LocTensorEval M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW xA := by
  let qd := stdBaseQD M 𝔫 c₀; let W := qd.ch.W_K1; let hW := qd.ch.hW_K1_aff
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Nonempty W := ⟨⟨_, landsIn_iff_mem.mp hτW⟩⟩
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ W τ hτW) := orbitK1LocKGlobAlg M 𝔫 c₀ W τ hτW
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  induction xA using TensorProduct.inductionOn with
  | add u v hu hv =>
    obtain ⟨N₁, D₁, hD₁, hq₁, he₁⟩ := hu
    obtain ⟨N₂, D₂, hD₂, hq₂, he₂⟩ := hv
    have hD₁_ne : D₁ ≠ 0 := fun h0 ↦ hD₁ (by rw [h0]; rfl)
    have hD₂_ne : D₂ ≠ 0 := fun h0 ↦ hD₂ (by rw [h0]; rfl)
    refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_, ?_⟩
    · rw [map_add (orbitK1LocTensorIncl M 𝔫 c₀ W hW τ hτW), RingHom.map_add, hq₁, hq₂,
        div_add_div _ _ ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hD₁_ne)
          ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hD₂_ne),
        RingHom.map_add, RingHom.map_mul, RingHom.map_mul, RingHom.map_mul,
        mul_comm (ιH D₁) (ιH N₂)]
    · rw [map_add]; change N₁.1 τ * D₂.1 τ + N₂.1 τ * D₁.1 τ = (D₁.1 τ * D₂.1 τ) * (_ + _)
      rw [he₁, he₂]; ring
  | tmul a e =>
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.surj (orbitK1NonzeroSubmonoid M 𝔫 c₀ W τ hτW) a
    have hs_ev : ofSection s.1 (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) ≠ 0 := s.2
    have hloc_ev : orbitK1LocEval M 𝔫 c₀ W τ hτW a * ofSection s.1 (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) =
        ofSection c (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ) := by
      have h := congrArg (orbitK1LocEval M 𝔫 c₀ W τ hτW) hcs
      rwa [map_mul, orbitK1LocEval_algebraMap, orbitK1LocEval_algebraMap] at h
    have hloc_ff : orbitK1LocToFuncField M 𝔫 c₀ W hW τ hτW a *
        (orbitK1μ M 𝔫 c₀).germToFunctionField W s.1 =
        (orbitK1μ M 𝔫 c₀).germToFunctionField W c := by
      have h := congrArg (orbitK1LocToFuncField M 𝔫 c₀ W hW τ hτW) hcs
      rwa [map_mul, orbitK1LocToFuncField_algebraMap, orbitK1LocToFuncField_algebraMap] at h
    have hc := chartHol_eval M 𝔫 c₀ c τ hτW
    have hs := chartHol_eval M 𝔫 c₀ s.1 τ hτW
    have hNs_ne : (chartHolNum M 𝔫 c₀ s.1).1 τ ≠ 0 := by rw [hs.2]; exact mul_ne_zero hs.1 hs_ev
    have hNs_0 : chartHolNum M 𝔫 c₀ s.1 ≠ 0 := fun h0 ↦ hNs_ne (by rw [h0]; rfl)
    let eC : HolomorphicHalfSpaceRing F := algebraMap ℂ _ (orbitEcycToComplex M 𝔫 e)
    refine ⟨chartHolNum M 𝔫 c₀ c * chartHolDen M 𝔫 c₀ s.1 * eC,
      chartHolDen M 𝔫 c₀ c * chartHolNum M 𝔫 c₀ s.1, mul_ne_zero hc.1 hNs_ne, ?_, ?_⟩
    · have hinc : orbitK1LocTensorIncl M 𝔫 c₀ W hW τ hτW (a ⊗ₜ[M.KGlob] e) =
          orbitK1LocToFuncField M 𝔫 c₀ W hW τ hτW a ⊗ₜ[M.KGlob] e :=
        Algebra.TensorProduct.map_tmul _ _ a e
      rw [hinc, orbitCompToFracℂ_tmul]
      have hs_ch : orbitK1ChartToFracℂ M 𝔫 c₀ s.1 =
          ιH (chartHolNum M 𝔫 c₀ s.1) / ιH (chartHolDen M 𝔫 c₀ s.1) := rfl
      have hc_ch : orbitK1ChartToFracℂ M 𝔫 c₀ c =
          ιH (chartHolNum M 𝔫 c₀ c) / ιH (chartHolDen M 𝔫 c₀ c) := rfl
      have hfr : orbitK1ToFracℂ M 𝔫 c₀ (orbitK1LocToFuncField M 𝔫 c₀ W hW τ hτW a) =
          orbitK1ChartToFracℂ M 𝔫 c₀ c / orbitK1ChartToFracℂ M 𝔫 c₀ s.1 := by
        have hs_ne : orbitK1ChartToFracℂ M 𝔫 c₀ s.1 ≠ 0 := by
          rw [hs_ch]; exact div_ne_zero
            ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hNs_0)
            ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr (chartHolDen_ne_zero M 𝔫 c₀ s.1))
        refine eq_div_of_mul_eq hs_ne ?_
        have h := congrArg (orbitK1ToFracℂ M 𝔫 c₀) hloc_ff
        rwa [map_mul, orbitK1ToFracℂ_germ, orbitK1ToFracℂ_germ] at h
      rw [hfr, hc_ch, hs_ch, div_div_div_eq, ← map_mul, ← map_mul,
        show algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (orbitEcycToComplex M 𝔫 e) =
          ιH eC from rfl, div_mul_eq_mul_div, ← map_mul]
    · have hev : orbitK1LocTensorEval M 𝔫 c₀ W τ hτW (a ⊗ₜ[M.KGlob] e) =
          orbitK1LocEval M 𝔫 c₀ W τ hτW a * orbitEcycToComplex M 𝔫 e :=
        Algebra.TensorProduct.lift_tmul _ _ (fun _ _ ↦ Commute.all _ _) a e
      rw [hev]
      change (chartHolNum M 𝔫 c₀ c).1 τ * (chartHolDen M 𝔫 c₀ s.1).1 τ * orbitEcycToComplex M 𝔫 e =
        ((chartHolDen M 𝔫 c₀ c).1 τ * (chartHolNum M 𝔫 c₀ s.1).1 τ) *
          (orbitK1LocEval M 𝔫 c₀ W τ hτW a * orbitEcycToComplex M 𝔫 e)
      rw [hc.2, hs.2, ← hloc_ev]; ring

private lemma orbitCompToFracℂ_loc_eval (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {τ : HilbertHalfSpace F}
    (hτW : LandsIn (orbitK1Pt M 𝔫 c₀ τ) (stdBaseQD M 𝔫 c₀).ch.W_K1)
    (xA : letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      letI : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW) :=
        orbitK1LocKGlobAlg M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW
      OrbitK1LocRing M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW ⊗[M.KGlob] OrbitEcyc M 𝔫)
    {fN fD : HolomorphicHalfSpaceRing F} (hfD : fD ≠ 0)
    (heq : letI : Nonempty (stdBaseQD M 𝔫 c₀).ch.W_K1 := ⟨⟨_, landsIn_iff_mem.mp hτW⟩⟩
      orbitCompToFracℂ M 𝔫 c₀
        (orbitK1LocTensorIncl M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1
          (stdBaseQD M 𝔫 c₀).ch.hW_K1_aff τ hτW xA) =
        algebraMap (HolomorphicHalfSpaceRing F) _ fN / algebraMap (HolomorphicHalfSpaceRing F) _ fD) :
    fN.1 τ = fD.1 τ * orbitK1LocTensorEval M 𝔫 c₀ (stdBaseQD M 𝔫 c₀).ch.W_K1 τ hτW xA := by
  let ιH := algebraMap (HolomorphicHalfSpaceRing F) (FractionRing (HolomorphicHalfSpaceRing F))
  obtain ⟨gN, gD, hgD_τ, hq, he⟩ := exists_hol_pair_of_locTensor M 𝔫 c₀ hτW xA
  have hgD : gD ≠ 0 := fun h0 ↦ hgD_τ (by rw [h0]; rfl)
  have hdiv : ιH fN / ιH fD = ιH gN / ιH gD := heq.symm.trans hq
  rw [div_eq_div_iff ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hfD)
      ((map_ne_zero_iff ιH (IsFractionRing.injective _ _)).mpr hgD),
    ← map_mul, ← map_mul] at hdiv
  have hpt : fN.1 τ * gD.1 τ = gN.1 τ * fD.1 τ :=
    congrFun (congrArg Subtype.val (IsFractionRing.injective _ _ hdiv)) τ
  rw [he] at hpt; exact mul_right_cancel₀ hgD_τ (by linear_combination hpt)

private lemma genericPoint_mem_orbitK1_basicOpen (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {U_V : (orbitK1μ M 𝔫 c₀).Opens} [Nonempty U_V] (hU_V : IsAffineOpen U_V)
    {d : Γ(orbitK1μ M 𝔫 c₀, U_V)} (hd : d ≠ 0) :
    letI : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
    genericPoint (orbitK1μ M 𝔫 c₀) ∈ (orbitK1μ M 𝔫 c₀).basicOpen d := by
  let V := orbitK1μ M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral V := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have hηV : genericPoint V ∈ U_V := Scheme.genericPoint_mem U_V
  have hlands : LandsIn (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) U_V :=
    landsIn_iff_mem.mpr (by rw [orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]; exact hηV)
  have : IsFractionRing Γ(V, U_V) V.functionField := functionField_isFractionRing_of_isAffineOpen V U_V hU_V
  have hne : ofSection d (.of ℂ) (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) ≠ 0 := by
    rw [ofSection_eq_genericPtFieldMap (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀) hlands d]
    exact (map_ne_zero_iff _ (genericPtFieldMap (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
        (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)).hom.injective).mpr
      ((map_ne_zero_iff _ (IsFractionRing.injective Γ(V, U_V) V.functionField)).mpr hd)
  rw [← orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]
  exact landsIn_iff_mem.mp ((landsIn_basicOpen hlands d).mpr (Ne.isUnit hne))

/-- Pointwise evaluation of `orbitTwistedToFracℂ (yOrbSecToL U_Z b)` on `yOrbComplexPt τ`. -/
lemma orbitTwistedToFracℂ_yOrbSecToL_eval (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    {U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z))
    {fN fD : HolomorphicHalfSpaceRing F} (hfD : fD ≠ 0)
    (heq : orbitTwistedToFracℂ M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b) =
      algebraMap (HolomorphicHalfSpaceRing F) _ fN / algebraMap (HolomorphicHalfSpaceRing F) _ fD)
    {τ : HilbertHalfSpace F} (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z) :
    fN.1 τ = fD.1 τ * ofSection b (.of ℂ) (yOrbComplexPt M 𝔫 c₀ τ) := by
  let V := orbitK1μ M 𝔫 c₀; let qd := stdBaseQD M 𝔫 c₀; let W := qd.ch.W_K1
  let : AlgebraicGeometry.IsIntegral V := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : Nonempty W := ⟨⟨_, landsIn_iff_mem.mp qd.ch.hW_K1_pt⟩⟩
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
  obtain ⟨U₀, hU₀, hη₀, hU₀_le⟩ := exists_isAffineOpen_mem_and_subset (U := U_V ⊓ W)
    ⟨Scheme.genericPoint_mem U_V, Scheme.genericPoint_mem W⟩
  have : Nonempty U₀ := ⟨⟨_, hη₀⟩⟩
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b
  obtain ⟨dW, hdW, _, _, _, hclW⟩ := exists_clearDenom_orbitCompositum M 𝔫 c₀ W qd.ch.hW_K1_aff
    (orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b))
  obtain ⟨d₀, hd₀, _, _, _, hcl₀⟩ := exists_clearDenom_orbitCompositum M 𝔫 c₀ U₀ hU₀
    (orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b))
  let O : V.Opens := V.basicOpen ex.choose_spec.2.choose ⊓ V.basicOpen dW ⊓ V.basicOpen d₀
  have hηO : genericPoint V ∈ O :=
    ⟨⟨genericPoint_mem_orbitK1_basicOpen M 𝔫 c₀ hU_V ex.choose_spec.2.choose_spec.1,
      genericPoint_mem_orbitK1_basicOpen M 𝔫 c₀ qd.ch.hW_K1_aff hdW⟩,
     genericPoint_mem_orbitK1_basicOpen M 𝔫 c₀ hU₀ hd₀⟩
  let toH (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz₀_of : toH z₀ = τ := funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hz₀_Ω : z₀ ∈ orbitK1HalfSpaceDomain M 𝔫 c₀ U_V :=
    ⟨fun w ↦ (τ w).im_pos, by change LandsIn (orbitK1Pt M 𝔫 c₀ (toH z₀)) U_V; rwa [hz₀_of]⟩
  have hΩ_open := isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V
  have hΩ_nhd : orbitK1HalfSpaceDomain M 𝔫 c₀ U_V ∈ 𝓝 z₀ := hΩ_open.mem_nhds hz₀_Ω
  have hcL : ContinuousAt (fun z ↦ fN.1 (toH z)) z₀ :=
    fN.2.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hz₀_Ω.1)
  have hcR : ContinuousAt (fun z ↦ fD.1 (toH z) * ex.choose z) z₀ :=
    (fD.2.continuousOn.continuousAt (isOpen_halfSpaceSet.mem_nhds hz₀_Ω.1)).mul
      (ex.choose_spec.1.continuousOn.continuousAt hΩ_nhd)
  have hpt_eq : fN.1 (toH z₀) = fD.1 (toH z₀) * ex.choose z₀ := by
    refine tendsto_nhds_unique_of_frequently_eq hcL hcR (Filter.frequently_iff.mpr fun {S} hS ↦ ?_)
    obtain ⟨ε, hε, hεS⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hS hΩ_nhd)
    let z₁ : InfinitePlace F → ℂ := fun w ↦ (orbitTwistedTau M 𝔫 c₀ w : ℂ)
    have hz₁ : z₁ ∈ halfSpaceSet F := fun w ↦ (orbitTwistedTau M 𝔫 c₀ w).im_pos
    have hz₁_of : toH z₁ = orbitTwistedTau M 𝔫 c₀ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (orbitTwistedTau M 𝔫 c₀ w).im_pos
    have hz₁_not : orbitK1Pt M 𝔫 c₀ (toH z₁) (closedPoint ℂ) ∉ (O : Set V)ᶜ := by
      rw [Set.notMem_compl_iff]; change orbitK1Pt M 𝔫 c₀ (toH z₁) specCPt ∈ O
      rwa [hz₁_of, orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀]
    obtain ⟨z, ⟨⟨hz_b, hz_Ω⟩, -⟩, hz_not⟩ := dense_compl_preimage_isClosed_of_holomorphicAt
      isOpen_halfSpaceSet isConnected_halfSpaceSet
      (fun _ hz ↦ holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz)
      O.isOpen.isClosed_compl hz₁ hz₁_not
      (Metric.isOpen_ball.inter hΩ_open) hz₀_Ω.1 ⟨Metric.mem_ball_self hε, hz₀_Ω⟩
    refine ⟨z, (hεS hz_b).1, ?_⟩
    have hzO : orbitK1Pt M 𝔫 c₀ (toH z) specCPt ∈ O := not_not.mp hz_not
    have hL1 : LandsIn (orbitK1Pt M 𝔫 c₀ (toH z)) (V.basicOpen ex.choose_spec.2.choose) :=
      landsIn_iff_mem.mpr hzO.1.1
    have hLW : LandsIn (orbitK1Pt M 𝔫 c₀ (toH z)) (V.basicOpen dW) := landsIn_iff_mem.mpr hzO.1.2
    have hL0 : LandsIn (orbitK1Pt M 𝔫 c₀ (toH z)) (V.basicOpen d₀) := landsIn_iff_mem.mpr hzO.2
    have hτ'0 : LandsIn (orbitK1Pt M 𝔫 c₀ (toH z)) U₀ := hL0.mono (V.basicOpen_le d₀)
    have hτ'W : LandsIn (orbitK1Pt M 𝔫 c₀ (toH z)) W := hLW.mono (V.basicOpen_le dW)
    have hd1_ne := ((landsIn_basicOpen hz_Ω.2 _).mp hL1).ne_zero
    have hdW_ne := ((landsIn_basicOpen hτ'W dW).mp hLW).ne_zero
    have hd0_ne := ((landsIn_basicOpen hτ'0 d₀).mp hL0).ne_zero
    obtain ⟨xA₁, hx₁, he₁⟩ := ex.choose_spec.2.choose_spec.2 (toH z) hz_Ω.2 hd1_ne
    obtain ⟨xAW, hxW, -⟩ := hclW (toH z) hτ'W hdW_ne
    obtain ⟨xA₀, hx₀, -⟩ := hcl₀ (toH z) hτ'0 hd0_ne
    have hz_coe : (fun w ↦ (toH z w : ℂ)) = z :=
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz_Ω.1 w))
    rw [hz_coe] at he₁
    have h10 := orbitK1LocTensorEval_eq_of_le M 𝔫 c₀ hU₀ hU_V (hU₀_le.trans inf_le_left)
      hτ'0 xA₁ xA₀ (hx₁.trans hx₀.symm)
    have hW0 := orbitK1LocTensorEval_eq_of_le M 𝔫 c₀ hU₀ qd.ch.hW_K1_aff (hU₀_le.trans inf_le_right)
      hτ'0 xAW xA₀ (hxW.trans hx₀.symm)
    rw [he₁, h10, ← hW0]
    exact orbitCompToFracℂ_loc_eval M 𝔫 c₀ hτ'W xAW hfD (by rw [hxW]; exact heq)
  rw [hz₀_of] at hpt_eq
  rw [ofSection_yOrbComplexPt M 𝔫 c₀ hU_Z hτZ b]
  change fN.1 τ = fD.1 τ * yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ hτZ
  rwa [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV hτZ]

end YOrbMuEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
