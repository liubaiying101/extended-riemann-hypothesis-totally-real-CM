module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.NormUnrBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrGeom
import Mathlib.Tactic.Convert
import Mathlib.Tactic.HaveI

/-!
# Normalized Orbit Base `orbitBaseNormUnr` and the Finite Cover `yOrbUnr ⟶ orbitBaseNormUnr`

1. `yOrbToBaseNorm : yOrbμ ⟶ selfNorm (orbitBaseScheme)` (via `normalizationDesc`), finite and
   surjective, with `yOrbToBaseNorm ≫ selfNormTo _ = yOrbToBaseμ`.
2. `orbitBaseNormUnr U o := normUnr U (orbitBaseBase ...)`: normal, integral (dominated by the
   integral `yOrbUnr U 𝔫 o`), locally Noetherian, proper over `Spec O_unr`.
3. `yOrbUnrToBaseNorm : yOrbUnr U 𝔫 o ⟶ orbitBaseNormUnr U 𝔫 o`, finite, surjective, over
   `Spec O_unr`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section OrbitBaseNorm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `yOrbμ ⟶ selfNorm (orbitBaseScheme)` from the universal property of normalization. -/
def yOrbToBaseNorm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    yOrbμ M 𝔫 c₀ ⟶ selfNorm (orbitBaseScheme M 𝔫 c₀) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isAffineHom_yOrbSrcμ M 𝔫 c₀
  letI := isIntegralHom_selfNormTo (orbitBaseScheme M 𝔫 c₀)
  (yOrbSrcμ M 𝔫 c₀).normalizationDesc
    (Spec.map (CommRingCat.ofHom (orbitFieldDataμ M 𝔫 c₀).fromBase) ≫
      selfNormGen (orbitBaseScheme M 𝔫 c₀))
    (selfNormTo (orbitBaseScheme M 𝔫 c₀))
    (by rw [Category.assoc, selfNormGen_selfNormTo]; rfl)

theorem yOrbToBaseNorm_selfNormTo (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    yOrbToBaseNorm M 𝔫 c₀ ≫ selfNormTo (orbitBaseScheme M 𝔫 c₀) = yOrbToBaseμ M 𝔫 c₀ := by
  have := isIntegral_orbitBaseScheme M 𝔫 c₀
  have := isAffineHom_yOrbSrcμ M 𝔫 c₀
  have := isIntegralHom_selfNormTo (orbitBaseScheme M 𝔫 c₀)
  exact Scheme.Hom.normalizationDesc_comp _ _ _ _

theorem isFinite_yOrbToBaseNorm (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) : IsFinite (yOrbToBaseNorm M 𝔫 c₀) := by
  have := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : IsFinite (yOrbToBaseμ M 𝔫 c₀) := isFinite_yOrbToBaseμ M 𝔫 c₀
  have : IsFinite (yOrbToBaseNorm M 𝔫 c₀ ≫ selfNormTo (orbitBaseScheme M 𝔫 c₀)) := by
    rw [yOrbToBaseNorm_selfNormTo]; infer_instance
  have := isIntegralHom_selfNormTo (orbitBaseScheme M 𝔫 c₀)
  exact IsFinite.of_comp _ (selfNormTo (orbitBaseScheme M 𝔫 c₀))

theorem surjective_yOrbToBaseNorm (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    Function.Surjective (yOrbToBaseNorm M 𝔫 c₀) := by
  have := isIntegral_orbitBaseScheme M 𝔫 c₀
  have := isIntegral_selfNorm (orbitBaseScheme M 𝔫 c₀)
  have := isIntegral_yOrbμ M 𝔫 c₀
  have := isFinite_yOrbToBaseNorm M 𝔫 c₀
  have hdom : IsDominant (yOrbToBaseNorm M 𝔫 c₀) := by
    have := isAffineHom_yOrbSrcμ M 𝔫 c₀
    have := isAffineHom_fromSpecStalk_genericPoint (orbitBaseScheme M 𝔫 c₀)
    have h1 : (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbToBaseNorm M 𝔫 c₀ =
        Spec.map (CommRingCat.ofHom (orbitFieldDataμ M 𝔫 c₀).fromBase) ≫
          selfNormGen (orbitBaseScheme M 𝔫 c₀) :=
      Scheme.Hom.toNormalization_normalizationDesc _ _ _ _
    have h2 : IsDominant (selfNormGen (orbitBaseScheme M 𝔫 c₀)) := by
      dsimp only [selfNormGen]; infer_instance
    have : IsDominant ((yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbToBaseNorm M 𝔫 c₀) := by
      rw [h1]
      exact ⟨h2.denseRange.comp (Function.Surjective.denseRange fun x ↦
        ⟨IsLocalRing.closedPoint _, Subsingleton.elim _ _⟩) (selfNormGen _).continuous⟩
    exact IsDominant.of_comp ((yOrbSrcμ M 𝔫 c₀).toNormalization) (yOrbToBaseNorm M 𝔫 c₀)
  have hcl : IsClosed (Set.range (yOrbToBaseNorm M 𝔫 c₀)) :=
    (yOrbToBaseNorm M 𝔫 c₀).isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← hcl.closure_eq]
  exact hdom.denseRange.closure_range

/-- `O_unr`-base change of the normalized orbit base. -/
abbrev orbitBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : Scheme.{0} :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  normUnr U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))

/-- Structure morphism `orbitBaseNormUnr ⟶ Spec O_unr`. -/
abbrev orbitBaseNormUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : orbitBaseNormUnr U 𝔫 o ⟶ Spec (.of U.S.OUnr) :=
  letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  normUnrBase U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))

theorem yOrbBaseμ_eq_norm (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    yOrbBaseμ M 𝔫 c₀ ≫ 𝟙 _ =
      yOrbToBaseNorm M 𝔫 c₀ ≫ (selfNormTo (orbitBaseScheme M 𝔫 c₀) ≫ orbitBaseBase M 𝔫 c₀) := by
  have := isIntegral_orbitBaseScheme M 𝔫 c₀
  rw [Category.comp_id, ← Category.assoc, yOrbToBaseNorm_selfNormTo]; rfl

/-- Base-changed finite cover `yOrbUnr ⟶ orbitBaseNormUnr`. -/
def yOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) : yOrbUnr U 𝔫 o ⟶ orbitBaseNormUnr U 𝔫 o :=
  pullback.map _ _ _ _ (yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o)) (𝟙 _) (𝟙 _)
    (yOrbBaseμ_eq_norm U.G 𝔫 (orbitBaseClass 𝔫 o)) (by rw [Category.comp_id, Category.id_comp])

theorem yOrbUnrToBaseNorm_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    yOrbUnrToBaseNorm U 𝔫 o ≫ orbitBaseNormUnrBase U 𝔫 o = yOrbUnrBase U 𝔫 o := by
  dsimp only [yOrbUnrToBaseNorm, orbitBaseNormUnrBase, normUnrBase]
  rw [pullback.lift_snd, Category.comp_id]

theorem isPullback_yOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
    IsPullback (yOrbUnrToGlobal U 𝔫 o) (yOrbUnrToBaseNorm U 𝔫 o)
      (yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o))
      (normUnrToNorm U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  let c₀ := orbitBaseClass 𝔫 o
  let g₁ := selfNormTo (orbitBaseScheme U.G 𝔫 c₀) ≫ orbitBaseBase U.G 𝔫 c₀
  have hbig : IsPullback (yOrbUnrBase U 𝔫 o) (yOrbUnrToGlobal U 𝔫 o) (gUnr U)
      (yOrbToBaseNorm U.G 𝔫 c₀ ≫ g₁) := by
    have h := (IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 c₀) (gUnr U)).flip
    convert h using 1
    rw [← Category.assoc, yOrbToBaseNorm_selfNormTo]; rfl
  have hright : IsPullback (normUnrBase U (orbitBaseBase U.G 𝔫 c₀))
      (normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀)) (gUnr U) g₁ :=
    (IsPullback.of_hasPullback g₁ (gUnr U)).flip
  have hsq : yOrbUnrToBaseNorm U 𝔫 o ≫ normUnrBase U (orbitBaseBase U.G 𝔫 c₀) =
      yOrbUnrBase U 𝔫 o := yOrbUnrToBaseNorm_base U 𝔫 o
  have hcomm : yOrbUnrToBaseNorm U 𝔫 o ≫ normUnrToNorm U (orbitBaseBase U.G 𝔫 c₀) =
      yOrbUnrToGlobal U 𝔫 o ≫ yOrbToBaseNorm U.G 𝔫 c₀ := by
    dsimp only [yOrbUnrToBaseNorm, normUnrToNorm]; rw [pullback.lift_fst]
  exact (IsPullback.of_right (hsq ▸ hbig) hcomm hright).flip

theorem isFinite_yOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) : IsFinite (yOrbUnrToBaseNorm U 𝔫 o) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  have := isFinite_yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o)
  exact MorphismProperty.of_isPullback (isPullback_yOrbUnrToBaseNorm U 𝔫 o) inferInstance

theorem surjective_yOrbUnrToBaseNorm (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    Function.Surjective (yOrbUnrToBaseNorm U 𝔫 o) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  have : Surjective (yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    ⟨surjective_yOrbToBaseNorm U.G 𝔫 (orbitBaseClass 𝔫 o)⟩
  exact (MorphismProperty.of_isPullback (P := @Surjective)
    (isPullback_yOrbUnrToBaseNorm U 𝔫 o) inferInstance).surj

theorem isIntegral_orbitBaseNormUnr (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    AlgebraicGeometry.IsIntegral (orbitBaseNormUnr U 𝔫 o) := by
  have := isIntegral_orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)
  have := isIntegral_yOrbUnr U 𝔫 o
  have : IsProper (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o)) :=
    isProper_orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o)
  have : IsNormalScheme (orbitBaseNormUnr U 𝔫 o) :=
    isNormalScheme_normUnr U (orbitBaseBase U.G 𝔫 (orbitBaseClass 𝔫 o))
  have hirr : IrreducibleSpace (orbitBaseNormUnr U 𝔫 o) := by
    have h_univ : IsIrreducible (Set.univ : Set (orbitBaseNormUnr U 𝔫 o)) := by
      have him := (IrreducibleSpace.isIrreducible_univ (yOrbUnr U 𝔫 o)).image
        (yOrbUnrToBaseNorm U 𝔫 o) (yOrbUnrToBaseNorm U 𝔫 o).continuous.continuousOn
      rwa [Set.image_univ, Set.range_eq_univ.mpr (surjective_yOrbUnrToBaseNorm U 𝔫 o)] at him
    exact @IrreducibleSpace.mk _ _ ⟨h_univ.isPreirreducible⟩ ⟨h_univ.nonempty.some⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end OrbitBaseNorm

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
