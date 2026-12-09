module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitSecEvalRing
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLocCompat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

/-!
# Properties of `yOrbSecEvalHom` (`GlobalEval/OrbitSecEvalProps`)

Establishes five structural identities of `yOrbSecEvalHom`:
1. `yOrbSecEvalHom_res`: restriction compatibility across `U_Z' ≤ U_Z`.
2. `yOrbSecEvalHom_app`: pullback of base sections `yOrbToBaseμ.app U_Z a` equals `ofSection a (ptZ τ)`.
3. `yOrbSecEvalHom_at_tau`: at `orbitTwistedTau`, agrees with `ofSection b (yOrbPtμ M 𝔫 c₀)`.
4. `yOrbSecEvalHom_act`: `OrbitG0`-equivariance along `yOrbActμ h`.
5. `yOrbSecEvalHom_orbitCore`: invariance under `orbitCore M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter Limits NumberField NumberField.InfinitePlace
  Over TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OrbitSecEvalProps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-- Restriction compatibility of `yOrbSecEvalHom` across `U_Z' ≤ U_Z`. -/
theorem yOrbSecEvalHom_res {U_Z' U_Z : (orbitBaseScheme M 𝔫 c₀).Opens}
    [Nonempty U_Z'] [Nonempty U_Z] (hU_Z' : IsAffineOpen U_Z') (hU_Z : IsAffineOpen U_Z)
    (hle : U_Z' ≤ U_Z) {τ : HilbertHalfSpace F} (hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z')
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    yOrbSecEvalHom M 𝔫 c₀ U_Z' hU_Z' τ hτZ'
        ((yOrbμ M 𝔫 c₀).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (yOrbToBaseμ M 𝔫 c₀) hle)).op b) =
      yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ (hτZ'.mono hle) b := by
  obtain ⟨U_V, hU_V, hτV_mem, hUV'⟩ := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z')
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z' hτZ'))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
  have hUV : U_V ≤ (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z :=
    hUV'.trans (Scheme.Hom.preimage_mono _ hle)
  let b' := (yOrbμ M 𝔫 c₀).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (yOrbToBaseμ M 𝔫 c₀) hle)).op b
  change yOrbSecEval M 𝔫 c₀ U_Z' hU_Z' b' τ hτZ' = yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ (hτZ'.mono hle)
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z' hU_Z' U_V hU_V hUV' b' hτV hτZ',
    yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV (hτZ'.mono hle)]
  have h1 := (exists_yOrbSecEval_local M 𝔫 c₀ U_Z' hU_Z' U_V hU_V hUV' b').choose_spec
  have h2 := (exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b).choose_spec
  exact yOrbSecEvalLocal_eq M 𝔫 c₀ hU_V hU_V (yOrbSecToL_res M 𝔫 c₀ hle b) h1.1 h2.1
    h1.2.choose_spec.1 h2.2.choose_spec.1 h1.2.choose_spec.2 h2.2.choose_spec.2 hτV hτV

/-- Compatibility of `yOrbSecEvalHom` with base sections `yOrbToBaseμ.app U_Z a`. -/
theorem yOrbSecEvalHom_app (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (τ : HilbertHalfSpace F) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z)
    (a : Γ(orbitBaseScheme M 𝔫 c₀, U_Z)) :
    yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ hτZ ((yOrbToBaseμ M 𝔫 c₀).app U_Z a) =
      PointFn.ofSection a (.of ℂ) (orbitBasePt M 𝔫 c₀ τ) := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
  have : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let pV := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := pV ⁻¹ᵁ U_Z) (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
  change yOrbSecEval M 𝔫 c₀ U_Z hU_Z _ τ hτZ = _
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV _ hτV hτZ]
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV ((yOrbToBaseμ M 𝔫 c₀).app U_Z a)
  let aV : Γ(orbitK1μ M 𝔫 c₀, U_V) := pV.appLE U_Z U_V hUV a
  let g : (InfinitePlace F → ℂ) → ℂ := fun z ↦
    PointFn.ofSection aV (.of ℂ) (orbitK1Pt M 𝔫 c₀ (fun w ↦ UpperHalfPlane.ofComplex (z w)))
  have hg_cont : ContinuousOn g (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) := fun z hz ↦
    ((holomorphicAt_orbitK1Closure_point M 𝔫 c₀ (muLine P 𝔫) hz.1
      (isRegularOn_ofSection aV) hz.2).2).continuousAt.continuousWithinAt
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hz₀_eq : g z₀ = PointFn.ofSection a (.of ℂ) (orbitBasePt M 𝔫 c₀ τ) := by
    dsimp only [g, aV]
    rw [hz₀_of, PointFn.ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ) pV hUV a hτV]
    exact congrArg (PointFn.ofSection a (.of ℂ)) (congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) τ))
  rw [← hz₀_eq]
  exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V ex.choose_spec.2.choose_spec.1
    (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl ex.choose_spec.1.continuousOn hg_cont
    (fun z hz hdz ↦ by
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hτ'V : LandsIn (orbitK1Pt M 𝔫 c₀ τ') U_V := hz.2
      let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ' hτ'V
      obtain ⟨xA, hxA_inc, hxA_ev⟩ := ex.choose_spec.2.choose_spec.2 τ' hτ'V hdz
      have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
        funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
      rw [hz_eq] at hxA_ev
      let x₀ : OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V ⊗[M.KGlob] OrbitEcyc M 𝔫 :=
        algebraMap Γ(orbitK1μ M 𝔫 c₀, U_V) (OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V) aV ⊗ₜ[M.KGlob] 1
      have hx₀_inc : orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ' hτ'V x₀ =
          orbitTwistedValHom M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z ((yOrbToBaseμ M 𝔫 c₀).app U_Z a)) := by
        rw [yOrbSecToL_app M 𝔫 c₀ U_Z a]
        change orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ' hτ'V (algebraMap _ _ aV ⊗ₜ 1) =
          (dominantFunctionFieldMap pV ((orbitBaseScheme M 𝔫 c₀).germToFunctionField U_Z a)) ⊗ₜ 1
        rw [orbitK1LocTensorIncl, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
          orbitK1LocToFuncField_algebraMap]
        congr 1
        have hηV := TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_V
        have : Nonempty (pV ⁻¹ᵁ U_Z : (orbitK1μ M 𝔫 c₀).Opens) := ⟨⟨_, hUV hηV⟩⟩
        have hg := ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap pV U_Z) a
        have hres : (pV.appLE U_Z U_V hUV ≫ (orbitK1μ M 𝔫 c₀).germToFunctionField U_V) a =
            (pV.app U_Z ≫ (orbitK1μ M 𝔫 c₀).germToFunctionField (pV ⁻¹ᵁ U_Z)) a := by
          dsimp only [Scheme.Hom.appLE]
          rw [Category.assoc, Scheme.germToFunctionField, Scheme.germToFunctionField,
            (orbitK1μ M 𝔫 c₀).presheaf.germ_res]
        exact hres.trans hg.symm
      have hx_eq : xA = x₀ :=
        orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hτ'V (hxA_inc.trans hx₀_inc.symm)
      rw [hxA_ev, hx_eq]
      dsimp only [x₀, g]
      rw [orbitK1LocTensorEval, Algebra.TensorProduct.lift_tmul, orbitK1LocEval_algebraMap,
        map_one, mul_one]) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩

/-- At `orbitTwistedTau`, `yOrbSecEvalHom` recovers `yOrbPtμ M 𝔫 c₀`. -/
theorem yOrbSecEvalHom_at_tau (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z (orbitTwistedTau M 𝔫 c₀) hτZ b =
      PointFn.ofSection b (.of ℂ) (yOrbPtμ M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) U_V := landsIn_iff_mem.mpr hτV_mem
  change yOrbSecEval M 𝔫 c₀ U_Z hU_Z b _ hτZ = _
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV hτZ]
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b
  have hd_ne : PointFn.ofSection ex.choose_spec.2.choose (.of ℂ)
      (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀)) ≠ 0 := by
    rw [ofSection_eq_genericPtFieldMap (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀) hτV]
    have : IsFractionRing Γ(orbitK1μ M 𝔫 c₀, U_V) (orbitK1μ M 𝔫 c₀).functionField :=
      functionField_isFractionRing_of_isAffineOpen _ U_V hU_V
    have hgerm := (map_ne_zero_iff _ (IsFractionRing.injective Γ(orbitK1μ M 𝔫 c₀, U_V)
      (orbitK1μ M 𝔫 c₀).functionField)).mpr ex.choose_spec.2.choose_spec.1
    exact (map_ne_zero_iff _ (genericPtFieldMap (orbitK1Pt M 𝔫 c₀ (orbitTwistedTau M 𝔫 c₀))
      (orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀)).hom.injective).mpr hgerm
  obtain ⟨xA, hxA_inc, hxA_ev⟩ := ex.choose_spec.2.choose_spec.2 (orbitTwistedTau M 𝔫 c₀) hτV hd_ne
  rw [hxA_ev, orbitK1LocTensorEval_at_tau M 𝔫 c₀ U_V hU_V hτV xA, hxA_inc]
  exact orbitTwistedFieldEvalC_yOrbSecToL M 𝔫 c₀ U_Z b

/-- `OrbitG0`-equivariance of `yOrbSecEvalHom`. -/
theorem yOrbSecEvalHom_act (h : OrbitG0 M 𝔫 c₀) (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (hU_Z : IsAffineOpen U_Z) (τ : HilbertHalfSpace F)
    (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)) U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    let σZ := (orbitBaseAct M 𝔫 c₀ h).asIso.hom
    let U_Z' : (orbitBaseScheme M 𝔫 c₀).Opens := σZ ⁻¹ᵁ U_Z
    have hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z' := landsIn_iff_mem.mpr (by
      have hptZ : orbitBasePt M 𝔫 c₀ τ ≫ σZ =
          orbitBasePt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) :=
        congrArg Over.Hom.left (orbitBaseActOver_point M 𝔫 c₀ h τ)
      change σZ (orbitBasePt M 𝔫 c₀ τ specCPt) ∈ U_Z
      rw [← Scheme.Hom.comp_apply, hptZ]
      exact landsIn_iff_mem.mp hτZ)
    have hU_Z' : IsAffineOpen U_Z' := hU_Z.preimage_of_isIso σZ
    haveI : Nonempty U_Z' := ⟨⟨_, landsIn_iff_mem.mp hτZ'⟩⟩
    yOrbSecEvalHom M 𝔫 c₀ U_Z' hU_Z' τ hτZ'
        ((yOrbActμ M 𝔫 c₀ h).asIso.hom.appLE (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)
          (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z') (yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z) b) =
      yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) hτZ b := by
  intro σZ U_Z' hτZ' hU_Z'
  let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let σV := (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) h).asIso.hom
  let pV := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := pV ⁻¹ᵁ U_Z) (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ)) U_V :=
    landsIn_iff_mem.mpr hτV_mem
  let U_V' : (orbitK1μ M 𝔫 c₀).Opens := σV ⁻¹ᵁ U_V
  have hU_V' : IsAffineOpen U_V' := hU_V.preimage_of_isIso σV
  have hptV : ∀ τ' : HilbertHalfSpace F,
      orbitK1Pt M 𝔫 c₀ τ' ≫ σV = orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ') :=
    fun τ' ↦ congrArg Over.Hom.left (orbitK1ActOver_point M 𝔫 c₀ (muLine P 𝔫) h τ')
  have hτV' : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V' := landsIn_iff_mem.mpr (by
    change σV (orbitK1Pt M 𝔫 c₀ τ specCPt) ∈ U_V
    rw [← Scheme.Hom.comp_apply, hptV τ]; exact landsIn_iff_mem.mp hτV)
  have : Nonempty U_V' := ⟨⟨_, landsIn_iff_mem.mp hτV'⟩⟩
  have hUV' : U_V' ≤ pV ⁻¹ᵁ U_Z' := by
    intro x hx
    have hcomm : σV ≫ pV = pV ≫ σZ :=
      congrArg Over.Hom.left (orbitK1ActOver_toBase M 𝔫 c₀ (muLine P 𝔫) h)
    change σZ (pV x) ∈ U_Z
    rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]
    exact hUV hx
  change yOrbSecEval M 𝔫 c₀ U_Z' hU_Z' _ τ hτZ' = yOrbSecEval M 𝔫 c₀ U_Z hU_Z b _ hτZ
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z' hU_Z' U_V' hU_V' hUV' _ hτV' hτZ',
    yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV hτZ]
  set ex' := exists_yOrbSecEval_local M 𝔫 c₀ U_Z' hU_Z' U_V' hU_V' hUV'
    ((yOrbActμ M 𝔫 c₀ h).asIso.hom.appLE (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)
      (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z') (yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z) b)
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ (((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hmob_maps : Set.MapsTo mob (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V')
      (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) := fun z hz ↦ by
    let τ' : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hof : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ' :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ') w).im_pos
    refine ⟨fun w ↦ (((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ') w).im_pos, ?_⟩
    rw [hof, ← hptV τ']
    exact landsIn_iff_mem.mpr (by
      change (orbitK1Pt M 𝔫 c₀ τ' ≫ σV) specCPt ∈ U_V; rw [Scheme.Hom.comp_apply]; exact landsIn_iff_mem.mp hz.2)
  have hmob_cont : ContinuousOn mob (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V') := fun z hz ↦
    (analyticAt_gl2Plus_mobius (orbitG0Rep M 𝔫 c₀ h).2.1 hz.1).continuousAt.continuousWithinAt
  have hd_pull_ne : σV.app U_V ex.choose_spec.2.choose ≠ 0 := fun h0 ↦ by
    have : IsIso (σV.app U_V) := inferInstance
    have h1 := ConcreteCategory.congr_hom (asIso (σV.app U_V)).hom_inv_id ex.choose_spec.2.choose
    simp only [ConcreteCategory.comp_apply, asIso_hom, ConcreteCategory.id_apply] at h1
    rw [h0, map_zero] at h1; exact ex.choose_spec.2.choose_spec.1 h1.symm
  have hd_prod_ne := mul_ne_zero ex'.choose_spec.2.choose_spec.1 hd_pull_ne
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hmob_z₀ : mob z₀ = fun w ↦ (((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ) w : ℂ) := by
    funext w; dsimp only [mob]; rw [hz₀_of]
  rw [← hmob_z₀]
  exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V' hU_V' hd_prod_ne
    (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V') Set.Subset.rfl ex'.choose_spec.1.continuousOn
    (ex.choose_spec.1.continuousOn.comp hmob_cont hmob_maps) (fun z hz hdz ↦ by
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hτ'V' : LandsIn (orbitK1Pt M 𝔫 c₀ τ') U_V' := hz.2
      have hσ_app : σV.app U_V = σV.appLE U_V U_V' le_rfl := by
        dsimp only [Scheme.Hom.appLE]
        rw [Subsingleton.elim (homOfLE (le_rfl : U_V' ≤ σV ⁻¹ᵁ U_V)) (𝟙 _), op_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      have hmul : PointFn.ofSection (ex'.choose_spec.2.choose * σV.app U_V ex.choose_spec.2.choose)
            (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') =
          PointFn.ofSection ex'.choose_spec.2.choose (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') *
          PointFn.ofSection ex.choose_spec.2.choose (.of ℂ)
            (orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ')) := by
        rw [ofSection_eq hτ'V', map_mul, ← ofSection_eq hτ'V', ← ofSection_eq hτ'V',
          hσ_app, PointFn.ofSection_appLE (x := orbitK1Pt M 𝔫 c₀ τ') σV le_rfl _ hτ'V', hptV τ']
      rw [hmul] at hdz
      have hτ'V : LandsIn (orbitK1Pt M 𝔫 c₀ ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ')) U_V := by
        rw [← hptV τ']; exact landsIn_iff_mem.mpr (by
          change (orbitK1Pt M 𝔫 c₀ τ' ≫ σV) specCPt ∈ U_V; rw [Scheme.Hom.comp_apply]; exact landsIn_iff_mem.mp hτ'V')
      obtain ⟨xA', hxA'_inc, hxA'_ev⟩ := ex'.choose_spec.2.choose_spec.2 τ' hτ'V' (left_ne_zero_of_mul hdz)
      obtain ⟨xA, hxA_inc, hxA_ev⟩ :=
        ex.choose_spec.2.choose_spec.2 ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ') hτ'V (right_ne_zero_of_mul hdz)
      rw [show (fun w ↦ (τ' w : ℂ)) = z from
        funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))] at hxA'_ev
      change ex'.choose z = ex.choose (mob z)
      rw [show mob z = fun w ↦ (((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • τ') w : ℂ) from rfl, hxA'_ev, hxA_ev]
      exact orbitK1LocTensorEval_act M 𝔫 c₀ h U_V hU_V τ' hτ'V xA xA'
        (by rw [hxA'_inc, hxA_inc, yOrbSecToL_act M 𝔫 c₀ h U_Z b]; rfl))
    ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩

/-- Invariance of `yOrbSecEvalHom` under `orbitCore M 𝔫 c₀`. -/
theorem yOrbSecEvalHom_orbitCore {γ : diamondOrbitSubgroup P 𝔫 c₀} (hγ : γ ∈ orbitCore M 𝔫 c₀)
    (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z] (hU_Z : IsAffineOpen U_Z)
    (τ : HilbertHalfSpace F) (hτZ : LandsIn (orbitBasePt M 𝔫 c₀ τ) U_Z)
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    have hτZ' : LandsIn (orbitBasePt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ)) U_Z := by
      have hpt : orbitBasePt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) = orbitBasePt M 𝔫 c₀ τ := by
        have h1 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) ((γ : GL (Fin 2) F) • τ))
        have h2 := congrArg Over.Hom.left (orbitK1ToBase_point M 𝔫 c₀ (muLine P 𝔫) τ)
        change orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) ≫ _ = orbitBasePt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ) at h1
        change orbitK1Pt M 𝔫 c₀ τ ≫ _ = orbitBasePt M 𝔫 c₀ τ at h2
        rw [← h1, ← h2, orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ]
      rwa [hpt]
    yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z ((γ : GL (Fin 2) F) • τ) hτZ' b =
      yOrbSecEvalHom M 𝔫 c₀ U_Z hU_Z τ hτZ b := by
  intro hτZ'
  obtain ⟨U_V, hU_V, hτV_mem, hUV⟩ := exists_isAffineOpen_mem_and_subset
    (U := (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ⁻¹ᵁ U_Z)
    (landsIn_iff_mem.mp (landsIn_orbitK1ToBase_preimage M 𝔫 c₀ U_Z hτZ))
  have : Nonempty U_V := ⟨⟨_, hτV_mem⟩⟩
  have hτV : LandsIn (orbitK1Pt M 𝔫 c₀ τ) U_V := landsIn_iff_mem.mpr hτV_mem
  have hτV' : LandsIn (orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ)) U_V := by
    rwa [orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ]
  change yOrbSecEval M 𝔫 c₀ U_Z hU_Z b _ hτZ' = yOrbSecEval M 𝔫 c₀ U_Z hU_Z b τ hτZ
  rw [yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV' hτZ',
    yOrbSecEval_eq_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b hτV hτZ]
  set ex := exists_yOrbSecEval_local M 𝔫 c₀ U_Z hU_Z U_V hU_V hUV b
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ (((γ : GL (Fin 2) F) • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  have hmob_maps : Set.MapsTo mob (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V)
      (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) := fun z hz ↦ by
    let τ' : HilbertHalfSpace F := fun v ↦ UpperHalfPlane.ofComplex (z v)
    have hof : (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = (γ : GL (Fin 2) F) • τ' :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (((γ : GL (Fin 2) F) • τ') w).im_pos
    refine ⟨fun w ↦ (((γ : GL (Fin 2) F) • τ') w).im_pos, ?_⟩
    rw [hof, orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ']; exact hz.2
  have hmob_cont : ContinuousOn mob (orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) := fun z hz ↦
    (analyticAt_gl2Plus_mobius γ.2.1 hz.1).continuousAt.continuousWithinAt
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ w : ℂ)
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
  have hmob_z₀ : mob z₀ = fun w ↦ (((γ : GL (Fin 2) F) • τ) w : ℂ) := by
    funext w; dsimp only [mob]; rw [hz₀_of]
  rw [← hmob_z₀]
  exact eqOn_of_eqOn_section_ne_zero M 𝔫 c₀ U_V hU_V ex.choose_spec.2.choose_spec.1
    (isOpen_orbitK1HalfSpaceDomain M 𝔫 c₀ U_V) Set.Subset.rfl
    (ex.choose_spec.1.continuousOn.comp hmob_cont hmob_maps) ex.choose_spec.1.continuousOn
    (fun z hz hdz ↦ by
      let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
      have hτ'V : LandsIn (orbitK1Pt M 𝔫 c₀ τ') U_V := hz.2
      have hτ'V' : LandsIn (orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ')) U_V := by
        rwa [orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ']
      have hdz' : PointFn.ofSection ex.choose_spec.2.choose (.of ℂ)
          (orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ')) ≠ 0 := by
        rwa [orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ']
      obtain ⟨xA, hxA_inc, hxA_ev⟩ := ex.choose_spec.2.choose_spec.2 τ' hτ'V hdz
      obtain ⟨xA', hxA'_inc, hxA'_ev⟩ :=
        ex.choose_spec.2.choose_spec.2 ((γ : GL (Fin 2) F) • τ') hτ'V' hdz'
      have hz_eq : (fun w ↦ (τ' w : ℂ)) = z :=
        funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hz.1 w))
      rw [hz_eq] at hxA_ev
      change ex.choose (mob z) = ex.choose z
      have hmob_eq : mob z = fun w ↦ (((γ : GL (Fin 2) F) • τ') w : ℂ) := rfl
      rw [hmob_eq, hxA'_ev, hxA_ev]
      have hpt_eq : orbitK1Pt M 𝔫 c₀ ((γ : GL (Fin 2) F) • τ') = orbitK1Pt M 𝔫 c₀ τ' :=
        orbitK1Pt_orbitCore M 𝔫 c₀ hγ τ'
      let : IsDomain M.OGlob := M.isDomain_OGlob
      let : AlgebraicGeometry.IsIntegral (orbitK1μ M 𝔫 c₀) := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
      let : Algebra M.KGlob (orbitK1μ M 𝔫 c₀).functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
      let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
      let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V') :=
        orbitK1LocKGlobAlg M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V'
      let : Algebra M.KGlob (OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V) := orbitK1LocKGlobAlg M 𝔫 c₀ U_V τ' hτ'V
      let : Algebra M.KGlob ℂ := (orbitKGlobToComplex M).toAlgebra
      let fR : OrbitK1LocRing M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V' →+* OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V :=
        IsLocalization.map (M := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V')
          (T := orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V τ' hτ'V) (OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V)
          (RingHom.id _) fun y hy ↦ by
            change PointFn.ofSection y (.of ℂ) (orbitK1Pt M 𝔫 c₀ τ') ≠ 0; rw [← hpt_eq]; exact hy
      let fA : OrbitK1LocRing M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V' →ₐ[M.KGlob]
          OrbitK1LocRing M 𝔫 c₀ U_V τ' hτ'V :=
        { toRingHom := fR
          commutes' := fun k ↦ RingHom.congr_fun
            (IsLocalization.ringHom_ext (M := nonZeroDivisors M.OGlob)
              (j := fR.comp (algebraMap M.KGlob _)) (k := algebraMap M.KGlob _) (by
                ext r; change fR (IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)) =
                  IsLocalization.lift _ (algebraMap M.OGlob M.KGlob r)
                rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
                exact IsLocalization.map_eq _ (orbitK1BaseSecHom M 𝔫 c₀ U_V r))) k }
      let Fmap := Algebra.TensorProduct.map fA (AlgHom.id M.KGlob (OrbitEcyc M 𝔫))
      have hF_inc : orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ' hτ'V (Fmap xA') =
          orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V ((γ : GL (Fin 2) F) • τ') hτ'V' xA' := by
        have hcomp : (orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ' hτ'V).comp fA =
            orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V ((γ : GL (Fin 2) F) • τ') hτ'V' := by
          apply AlgHom.toRingHom_injective
          refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V _ hτ'V') ?_
          ext s; change orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V τ' hτ'V (fR (algebraMap _ _ s)) =
            orbitK1LocToFuncField M 𝔫 c₀ U_V hU_V ((γ : GL (Fin 2) F) • τ') hτ'V' (algebraMap _ _ s)
          rw [IsLocalization.map_eq, RingHom.id_apply, orbitK1LocToFuncField_algebraMap, orbitK1LocToFuncField_algebraMap]
        exact AlgHom.congr_fun (show (orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V τ' hτ'V).comp Fmap =
            orbitK1LocTensorIncl M 𝔫 c₀ U_V hU_V ((γ : GL (Fin 2) F) • τ') hτ'V' from by
          dsimp only [orbitK1LocTensorIncl, Fmap]
          rw [← Algebra.TensorProduct.map_comp, hcomp, AlgHom.id_comp]) xA'
      have hF_ev : ∀ y, orbitK1LocTensorEval M 𝔫 c₀ U_V τ' hτ'V (Fmap y) =
          orbitK1LocTensorEval M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V' y := by
        have hcomp : (orbitK1LocEval M 𝔫 c₀ U_V τ' hτ'V).comp fA =
            orbitK1LocEval M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V' := by
          apply AlgHom.toRingHom_injective
          refine IsLocalization.ringHom_ext (orbitK1NonzeroSubmonoid M 𝔫 c₀ U_V _ hτ'V') ?_
          ext s; change orbitK1LocEval M 𝔫 c₀ U_V τ' hτ'V (fR (algebraMap _ _ s)) =
            orbitK1LocEval M 𝔫 c₀ U_V ((γ : GL (Fin 2) F) • τ') hτ'V' (algebraMap _ _ s)
          rw [IsLocalization.map_eq, RingHom.id_apply, orbitK1LocEval_algebraMap, orbitK1LocEval_algebraMap, hpt_eq]
        intro y; induction y using TensorProduct.inductionOn with
        | add u v ihu ihv => rw [map_add, map_add, map_add, ihu, ihv]
        | tmul a e =>
          dsimp only [Fmap, orbitK1LocTensorEval]
          rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
          congr 1; exact AlgHom.congr_fun hcomp a
      rw [← hF_ev xA', orbitK1LocTensorIncl_injective M 𝔫 c₀ U_V hU_V τ' hτ'V
        (hF_inc.trans (hxA'_inc.trans hxA_inc.symm))]) ⟨fun w ↦ (τ w).im_pos, by rwa [hz₀_of]⟩

end OrbitSecEvalProps

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
