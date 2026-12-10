module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.YOrbOpen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-!
# Section-to-Function-Field Map on `yOrbμ` (`GlobalEval/OrbitSecToL`)

Constructs `yOrbFuncFieldToL` and `yOrbSecToL : Γ(yOrbμ, π⁻¹ U_Z) →+* OrbitTwistedField M 𝔫 c₀`
and proves its compatibility with `yOrbToBaseμ`, restriction, `yOrbActμ`, and `yOrbPtμ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  New New.PointFn
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section YOrbSecToL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

lemma yOrbToNorm_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
      isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
    (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization
        (IsLocalRing.closedPoint (OrbitTwistedField M 𝔫 c₀)) =
      genericPoint (yOrbμ M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  have : IsDominant (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization := inferInstance
  rw [Subsingleton.elim (IsLocalRing.closedPoint (OrbitTwistedField M 𝔫 c₀))
    (genericPoint (Spec (CommRingCat.of (OrbitTwistedField M 𝔫 c₀))))]
  exact genericPoint_map_of_isDominant _

/-- Canonical field map `K(yOrbμ M 𝔫 c₀) ⟶ OrbitTwistedField M 𝔫 c₀`. -/
def yOrbFuncFieldToL :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    (yOrbμ M 𝔫 c₀).functionField ⟶ CommRingCat.of (OrbitTwistedField M 𝔫 c₀) :=
  letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  genericPtFieldMap (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization
    (yOrbToNorm_genericPoint M 𝔫 c₀)

lemma specMap_yOrbFuncFieldToL :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
      isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
    Spec.map (yOrbFuncFieldToL M 𝔫 c₀) ≫ (yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀)) =
      (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization := by
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  exact specMap_genericPtFieldMap_fromSpecStalk _ _

lemma genericPoint_mem_yOrbToBaseμ_preimage (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z] :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    genericPoint (yOrbμ M 𝔫 c₀) ∈ yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsDominant (yOrbToBaseμ M 𝔫 c₀) := ⟨(surjective_yOrbToBaseμ M 𝔫 c₀).denseRange⟩
  change yOrbToBaseμ M 𝔫 c₀ (genericPoint (yOrbμ M 𝔫 c₀)) ∈ U_Z
  rw [genericPoint_map_of_isDominant]
  exact TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem U_Z

/-- Canonical ring map `Γ(yOrbμ, π⁻¹ U_Z) →+* OrbitTwistedField M 𝔫 c₀` for any nonempty open `U_Z`. -/
def yOrbSecToL (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z] :
    Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) →+* OrbitTwistedField M 𝔫 c₀ :=
  letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  haveI : Nonempty (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z : (yOrbμ M 𝔫 c₀).Opens) :=
    ⟨⟨_, genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ U_Z⟩⟩
  ((yOrbμ M 𝔫 c₀).germToFunctionField (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) ≫ yOrbFuncFieldToL M 𝔫 c₀).hom

lemma yOrbSecToL_app (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (a : Γ(orbitBaseScheme M 𝔫 c₀, U_Z)) :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    yOrbSecToL M 𝔫 c₀ U_Z ((yOrbToBaseμ M 𝔫 c₀).app U_Z a) =
      kZToTwistedField M 𝔫 c₀ ((orbitBaseScheme M 𝔫 c₀).germToFunctionField U_Z a) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  have : IsDominant (yOrbToBaseμ M 𝔫 c₀) := ⟨(surjective_yOrbToBaseμ M 𝔫 c₀).denseRange⟩
  have : Nonempty (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z : (yOrbμ M 𝔫 c₀).Opens) :=
    ⟨⟨_, genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ U_Z⟩⟩
  have hcomp : dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀) ≫ yOrbFuncFieldToL M 𝔫 c₀ =
      CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀) := by
    apply Spec.map_injective
    have hmono : Mono ((orbitBaseScheme M 𝔫 c₀).fromSpecStalk
        (genericPoint (orbitBaseScheme M 𝔫 c₀))) := inferInstance
    apply hmono.right_cancellation
    rw [Spec.map_comp, Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk,
      ← Category.assoc, specMap_yOrbFuncFieldToL]
    exact (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)).toNormalization_fromNormalization
  change ((yOrbToBaseμ M 𝔫 c₀).app U_Z ≫
      (yOrbμ M 𝔫 c₀).germToFunctionField (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) ≫ yOrbFuncFieldToL M 𝔫 c₀) a = _
  rw [← Category.assoc, ← germToFunctionField_comp_dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀) U_Z,
    Category.assoc, hcomp]
  rfl

lemma yOrbSecToL_res {U_Z' U_Z : (orbitBaseScheme M 𝔫 c₀).Opens} [Nonempty U_Z'] [Nonempty U_Z]
    (hle : U_Z' ≤ U_Z) (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    yOrbSecToL M 𝔫 c₀ U_Z' ((yOrbμ M 𝔫 c₀).presheaf.map
      (homOfLE (Scheme.Hom.preimage_mono (yOrbToBaseμ M 𝔫 c₀) hle)).op b) =
      yOrbSecToL M 𝔫 c₀ U_Z b := by
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have hη' := genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ U_Z'
  dsimp only [yOrbSecToL]
  change yOrbFuncFieldToL M 𝔫 c₀
    (((yOrbμ M 𝔫 c₀).presheaf.map (homOfLE (Scheme.Hom.preimage_mono (yOrbToBaseμ M 𝔫 c₀) hle)).op ≫
      (yOrbμ M 𝔫 c₀).presheaf.germ _ (genericPoint _) hη') b) =
    yOrbFuncFieldToL M 𝔫 c₀ ((yOrbμ M 𝔫 c₀).presheaf.germ _ (genericPoint _) _ b)
  rw [(yOrbμ M 𝔫 c₀).presheaf.germ_res]

lemma yOrbToBaseμ_act_preimage_le (h : OrbitG0 M 𝔫 c₀) (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) :
    yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z) ≤
      (yOrbActμ M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) := by
  rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage]
  change (yOrbToBaseμ M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom) ⁻¹ᵁ U_Z ≤
    (yOrbActHomOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h ≫ yOrbToBaseμ M 𝔫 c₀) ⁻¹ᵁ U_Z
  rw [yOrbActHomOfField_toBase]

lemma yOrbSecToL_act (h : OrbitG0 M 𝔫 c₀) (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    [Nonempty ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z : (orbitBaseScheme M 𝔫 c₀).Opens)]
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    yOrbSecToL M 𝔫 c₀ ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z)
        ((yOrbActμ M 𝔫 c₀ h).asIso.hom.appLE (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)
          (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z))
          (yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z) b) =
      orbitTwistedFieldAct M 𝔫 c₀ h (yOrbSecToL M 𝔫 c₀ U_Z b) := by
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  have : IsDominant (yOrbActμ M 𝔫 c₀ h).asIso.hom := inferInstance
  have hpre := yOrbToBaseμ_act_preimage_le M 𝔫 c₀ h U_Z
  have hη := genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ U_Z
  have hη' := genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z)
  have : Nonempty (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z : (yOrbμ M 𝔫 c₀).Opens) := ⟨⟨_, hη⟩⟩
  have : Nonempty ((yOrbActμ M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :
      (yOrbμ M 𝔫 c₀).Opens) := ⟨⟨_, hpre hη'⟩⟩
  have : Nonempty (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ ((orbitBaseAct M 𝔫 c₀ h).asIso.hom ⁻¹ᵁ U_Z) :
      (yOrbμ M 𝔫 c₀).Opens) := ⟨⟨_, hη'⟩⟩
  have hdom : dominantFunctionFieldMap (yOrbActμ M 𝔫 c₀ h).asIso.hom ≫ yOrbFuncFieldToL M 𝔫 c₀ =
      yOrbFuncFieldToL M 𝔫 c₀ ≫ CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ h).toRingHom := by
    apply Spec.map_injective
    have hmono : Mono ((yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))) := inferInstance
    apply hmono.right_cancellation
    rw [Spec.map_comp, Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk,
      ← Category.assoc, specMap_yOrbFuncFieldToL, Spec.map_comp, Category.assoc,
      specMap_yOrbFuncFieldToL]
    exact Scheme.Hom.toNormalization_normalizationDesc
      (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) _ _
      (yOrbSrcOfField_act_eq M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h)
  have hres : (yOrbActμ M 𝔫 c₀ h).asIso.hom.appLE _ _ hpre ≫
      (yOrbμ M 𝔫 c₀).germToFunctionField _ =
      (yOrbActμ M 𝔫 c₀ h).asIso.hom.app _ ≫ (yOrbμ M 𝔫 c₀).germToFunctionField _ := by
    rw [Scheme.Hom.appLE, Category.assoc, Scheme.germToFunctionField, Scheme.germToFunctionField,
      (yOrbμ M 𝔫 c₀).presheaf.germ_res]
  change ((yOrbActμ M 𝔫 c₀ h).asIso.hom.appLE _ _ hpre ≫
      (yOrbμ M 𝔫 c₀).germToFunctionField _ ≫ yOrbFuncFieldToL M 𝔫 c₀) b = _
  rw [← Category.assoc, hres, Category.assoc, ← Category.assoc,
    ← germToFunctionField_comp_dominantFunctionFieldMap (yOrbActμ M 𝔫 c₀ h).asIso.hom _,
    Category.assoc, hdom]
  rfl

lemma orbitTwistedFieldEvalC_yOrbSecToL (U_Z : (orbitBaseScheme M 𝔫 c₀).Opens) [Nonempty U_Z]
    (b : Γ(yOrbμ M 𝔫 c₀, yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z)) :
    orbitTwistedFieldEvalC M 𝔫 c₀ (yOrbSecToL M 𝔫 c₀ U_Z b) =
      PointFn.ofSection b (.of ℂ) (yOrbPtμ M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)) :=
    isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)
  have hη := genericPoint_mem_yOrbToBaseμ_preimage M 𝔫 c₀ U_Z
  have : Nonempty (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z : (yOrbμ M 𝔫 c₀).Opens) := ⟨⟨_, hη⟩⟩
  have hlands : LandsIn (yOrbPtμ M 𝔫 c₀) (yOrbToBaseμ M 𝔫 c₀ ⁻¹ᵁ U_Z) :=
    landsIn_iff_mem.mpr (by rw [yOrbPtμ_genericPoint M 𝔫 c₀]; exact hη)
  rw [ofSection_eq_genericPtFieldMap (yOrbPtμ_genericPoint M 𝔫 c₀) hlands b]
  have hfac : yOrbFuncFieldToL M 𝔫 c₀ ≫ CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀) =
      genericPtFieldMap (yOrbPtμ M 𝔫 c₀) (yOrbPtμ_genericPoint M 𝔫 c₀) := by
    apply Spec.map_injective
    have hmono : Mono ((yOrbμ M 𝔫 c₀).fromSpecStalk (genericPoint (yOrbμ M 𝔫 c₀))) := inferInstance
    apply hmono.right_cancellation
    rw [Spec.map_comp, Category.assoc, specMap_yOrbFuncFieldToL,
      specMap_genericPtFieldMap_fromSpecStalk]
    rfl
  exact ConcreteCategory.congr_hom hfac ((yOrbμ M 𝔫 c₀).germToFunctionField _ b)

end YOrbSecToL

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
