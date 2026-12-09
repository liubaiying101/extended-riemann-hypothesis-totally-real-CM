module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TameOrbitMap
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.ExplicitGlueIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeGlue
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.YTrueOpen
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

/-!
# Generic Complex Point and Factor Morphisms on `yOrbAbelianOpenμ`

Instantiates the open abelian base `W := (yOrbAbelianOpenμ M 𝔫 c₀).toScheme`, its `IsIntegral` /
`IsNormalScheme` / `IsLocallyNoetherian` instances, the `OrbitG0` action `σW`, the generic complex
point `yOrbAbelianPtμ` (and `Algebra ↥W.functionField ℂ` matching `genericComplexPt`), the factor
morphisms `orbToAug` and `orbToAbelian`, equivariance `(σW k).asIso.hom ≫ orbToAug o j =
orbToAug o (j.1 * k, j.2)`, and complex evaluations at `orbitElem M 𝔫 c₀ j.1 j.2 • yOrbTauμ M 𝔫 c₀`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  New New.Variety
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst

section OrbitGenericPoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `yOrbAbelianOpenμ M 𝔫 c₀` is nonempty. -/
instance nonempty_yOrbAbelianOpenμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    Nonempty (yOrbAbelianOpenμ M 𝔫 c₀) :=
  letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  ⟨⟨genericPoint (yOrbμ M 𝔫 c₀), genericPoint_mem_yOrbAbelianOpenOfField M 𝔫 c₀ _⟩⟩

/-- `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme` is integral. -/
instance isIntegral_yOrbAbelianOpenμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    AlgebraicGeometry.IsIntegral (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  isIntegral_of_isOpenImmersion (yOrbAbelianOpenμ M 𝔫 c₀).ι

/-- `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme` is normal. -/
instance isNormalScheme_yOrbAbelianOpenμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsNormalScheme (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  letI : IsNormalScheme (yOrbμ M 𝔫 c₀) := isNormalScheme_yOrbμ M 𝔫 c₀
  IsNormalScheme.of_isOpenImmersion (yOrbAbelianOpenμ M 𝔫 c₀).ι

/-- `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme` is locally Noetherian. -/
instance isLocallyNoetherian_yOrbAbelianOpenμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    IsLocallyNoetherian (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : LocallyOfFiniteType (yOrbBaseμ M 𝔫 c₀) := locallyOfFiniteType_yOrbBaseμ M 𝔫 c₀
  have : LocallyOfFiniteType ((yOrbAbelianOpenμ M 𝔫 c₀).ι ≫ yOrbBaseμ M 𝔫 c₀) := inferInstance
  LocallyOfFiniteType.isLocallyNoetherian ((yOrbAbelianOpenμ M 𝔫 c₀).ι ≫ yOrbBaseμ M 𝔫 c₀)

/-- Generic complex point lifted to `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme`. -/
def yOrbAbelianPtμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  IsOpenImmersion.lift (yOrbAbelianOpenμ M 𝔫 c₀).ι (yOrbPtμ M 𝔫 c₀) (by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι, Subsingleton.elim x specCPt,
      yOrbPtμ_genericPoint M 𝔫 c₀]
    exact genericPoint_mem_yOrbAbelianOpenOfField M 𝔫 c₀ _)

@[reassoc (attr := simp)]
theorem yOrbAbelianPtμ_comp_ι (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    yOrbAbelianPtμ M 𝔫 c₀ ≫ (yOrbAbelianOpenμ M 𝔫 c₀).ι = yOrbPtμ M 𝔫 c₀ :=
  IsOpenImmersion.lift_fac _ _ _

theorem yOrbAbelianPtμ_genericPoint (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    yOrbAbelianPtμ M 𝔫 c₀ specCPt =
      genericPoint (yOrbAbelianOpenμ M 𝔫 c₀).toScheme := by
  have hgen : (yOrbAbelianOpenμ M 𝔫 c₀).ι (genericPoint (yOrbAbelianOpenμ M 𝔫 c₀).toScheme) =
      genericPoint (yOrbμ M 𝔫 c₀) :=
    genericPoint_eq_of_isOpenImmersion (yOrbAbelianOpenμ M 𝔫 c₀).ι
  apply (yOrbAbelianOpenμ M 𝔫 c₀).ι.isOpenEmbedding.injective
  rw [← Scheme.Hom.comp_apply, yOrbAbelianPtμ_comp_ι, hgen]
  exact yOrbPtμ_genericPoint M 𝔫 c₀

/-- `OrbitG0` automorphism action on `(yOrbAbelianOpenμ M 𝔫 c₀).toScheme`. -/
def yOrbAbelianActμ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    OrbitG0 M 𝔫 c₀ →* Aut (yOrbAbelianOpenμ M 𝔫 c₀).toScheme :=
  restrictAction (yOrbActμ M 𝔫 c₀) (isInvariant_yOrbAbelianOpenμ M 𝔫 c₀)

/-- Factor morphism `(yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶ augMinCompactOpen`
for every `j : OrbitG0 × OrbitQ`. -/
def orbToAug (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶
      (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).toScheme :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  mkOrbToAug M c_j (yOrbμToMinCompact M 𝔫 c₀ j) (yOrbFactorμ M 𝔫 c₀ j)
    (yOrbμToMinCompact_toNull M 𝔫 c₀ j) (yOrbAbelianOpenμ M 𝔫 c₀)
    (yOrbAbelianOpenOfField_le_preimage M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) j)

theorem orbToAug_comp_ι (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    orbToAug M 𝔫 o j ≫
        (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).ι =
      (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
        yOrbμToMinCompact M 𝔫 (orbitBaseClass 𝔫 o) j := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  exact Scheme.Hom.resLE_comp_ι _ _

theorem orbToAug_toNull (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    orbToAug M 𝔫 o j ≫
        (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).ι ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) =
      (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
        yOrbFactorμ M 𝔫 (orbitBaseClass 𝔫 o) j :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  mkOrbToAug_toNull M _ (yOrbμToMinCompact M 𝔫 (orbitBaseClass 𝔫 o) j)
    (yOrbFactorμ M 𝔫 (orbitBaseClass 𝔫 o) j)
    (yOrbμToMinCompact_toNull M 𝔫 (orbitBaseClass 𝔫 o) j)
    (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o))
    (yOrbAbelianOpenOfField_le_preimage M 𝔫 (orbitBaseClass 𝔫 o) _ j)

/-- Factor morphism into `(M.X c_j).U_ab.toScheme` via `finiteToAbelianOfRmMinCompactAug`. -/
def orbToAbelian (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶
      (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).U_ab.toScheme :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  orbToAug M 𝔫 o j ≫ finiteToAbelianOfRmMinCompactAug (M.X c_j) (M.C_aug c_j) (M.hA3 c_j)

private lemma orbitTwistedFieldAct_kAug (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (k : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (z : letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      letI : AlgebraicGeometry.IsIntegral (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
        (rmAugMinCompactData (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))).integral_up
      (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left.functionField) :
    orbitTwistedFieldAct M 𝔫 c₀ k (kAugToTwistedField M 𝔫 c₀ j z) =
      kAugToTwistedField M 𝔫 c₀ (j.1 * k, j.2) z := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_j := orbitClass 𝔫 c₀ j.2
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_j).scheme.left :=
    (rmAugMinCompactData (M.X c_j) (M.C_aug c_j)).integral_up
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  let : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ (j.1 * k, j.2)) :=
    isDominant_orbitK1MuToAugLevel M 𝔫 c₀ (j.1 * k, j.2)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  apply OrbitTwistedField.ext
  change orbitCompositumG0Aut M 𝔫 c₀ k
      ((dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) z) ⊗ₜ[M.KGlob] 1) =
    (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ (j.1 * k, j.2)) z) ⊗ₜ[M.KGlob] 1
  simp only [orbitCompositumG0Aut, Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply,
    Algebra.TensorProduct.map_tmul]
  congr 1
  change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) ≫
      dominantFunctionFieldMap (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) k).asIso.hom) z =
    dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ (j.1 * k, j.2)) z
  have hcomm : (orbitK1Act M 𝔫 c₀ (muLine P 𝔫) k).asIso.hom ≫
        orbitK1MuToAugLevel M 𝔫 c₀ j = orbitK1MuToAugLevel M 𝔫 c₀ (j.1 * k, j.2) := by
    dsimp only [orbitK1MuToAugLevel]
    change ((orbitK1ActOver M 𝔫 c₀ (muLine P 𝔫) k).left ≫
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left) ≫ _ = _
    rw [← Over.comp_left, orbitK1ActOver_proj_inl]
  rw [← dominantFunctionFieldMap_comp, dominantFunctionFieldMap_congr' hcomm]

theorem yOrbActHomμ_comp_yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (k : OrbitG0 M 𝔫 c₀) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbActHomμ M 𝔫 c₀ k ≫ yOrbμToMinCompact M 𝔫 c₀ j =
      yOrbμToMinCompact M 𝔫 c₀ (j.1 * k, j.2) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let j' : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 := (j.1 * k, j.2)
  let c_j := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let p_j' := ((orbitBaseClosure M 𝔫 c₀).proj j').left
  let ν := rmMinCompactAugToNull (M.X c_j) (M.C_aug c_j)
  have : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_j) (M.C_aug c_j) (M.hA3 c_j)).1
  have : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  have : IsIntegralHom (pullback.fst p_j' ν) := inferInstance
  have : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  have hsqL : yOrbToBaseμ M 𝔫 c₀ ≫ p_j' =
      (yOrbActHomμ M 𝔫 c₀ k ≫ yOrbμToMinCompact M 𝔫 c₀ j) ≫ ν := by
    rw [Category.assoc, yOrbμToMinCompact_toNull, yOrbFactorμ, yOrbFactorOfField,
      ← Category.assoc, yOrbActHomμ_toBase, Category.assoc,
      show (orbitBaseAct M 𝔫 c₀ k).asIso.hom ≫ p_j = p_j' from
        congrArg Over.Hom.left (orbitBaseActOver_proj M 𝔫 c₀ k j)]
  have hsqR : yOrbToBaseμ M 𝔫 c₀ ≫ p_j' = yOrbμToMinCompact M 𝔫 c₀ j' ≫ ν := by
    have hp : yOrbToBaseμ M 𝔫 c₀ ≫ p_j' = yOrbFactorμ M 𝔫 c₀ j' := rfl
    rw [hp]; exact (yOrbμToMinCompact_toNull M 𝔫 c₀ j').symm
  let fL : yOrbμ M 𝔫 c₀ ⟶ pullback p_j' ν :=
    pullback.lift (yOrbToBaseμ M 𝔫 c₀) (yOrbActHomμ M 𝔫 c₀ k ≫ yOrbμToMinCompact M 𝔫 c₀ j) hsqL
  let fR : yOrbμ M 𝔫 c₀ ⟶ pullback p_j' ν :=
    pullback.lift (yOrbToBaseμ M 𝔫 c₀) (yOrbμToMinCompact M 𝔫 c₀ j') hsqR
  have hf_eq : fL = fR := by
    refine Scheme.Hom.normalization.hom_ext (yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀))
      fL fR (pullback.fst p_j' ν) ?_
      (pullback.lift_fst _ _ _) (pullback.lift_fst _ _ _)
    refine pullback.hom_ext ?_ ?_
    · dsimp only [fL, fR]; rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst]
    · dsimp only [fL, fR]; rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd]
      have hsrcL : (yOrbSrcμ M 𝔫 c₀).toNormalization ≫
          yOrbActHomμ M 𝔫 c₀ k ≫ yOrbμToMinCompact M 𝔫 c₀ j =
          Spec.map (CommRingCat.ofHom (orbitTwistedFieldAct M 𝔫 c₀ k).toRingHom) ≫
            yOrbμSpecToMinCompact M 𝔫 c₀ j := by
        erw [← Category.assoc (yOrbSrcμ M 𝔫 c₀).toNormalization, yOrbActHomμ, yOrbActHomOfField,
          Scheme.Hom.toNormalization_normalizationDesc, Category.assoc]
        congr 1
        dsimp only [yOrbμToMinCompact]
        erw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_snd]
      have hsrcR : (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact M 𝔫 c₀ j' =
          yOrbμSpecToMinCompact M 𝔫 c₀ j' := by
        dsimp only [yOrbμToMinCompact]
        erw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_snd]
      change (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbActHomμ M 𝔫 c₀ k ≫
          yOrbμToMinCompact M 𝔫 c₀ j =
        (yOrbSrcμ M 𝔫 c₀).toNormalization ≫ yOrbμToMinCompact M 𝔫 c₀ j'
      rw [hsrcL, hsrcR]
      dsimp only [yOrbμSpecToMinCompact]
      rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      apply CommRingCat.hom_ext; ext z
      exact orbitTwistedFieldAct_kAug M 𝔫 c₀ k j z
  have hret := congrArg (· ≫ pullback.snd p_j' ν) hf_eq
  dsimp only [fL, fR] at hret
  rw [pullback.lift_snd, pullback.lift_snd] at hret
  exact hret

theorem yOrbAbelianActμ_comp_orbToAug (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (k : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    (yOrbAbelianActμ M 𝔫 (orbitBaseClass 𝔫 o) k).asIso.hom ≫ orbToAug M 𝔫 o j =
      orbToAug M 𝔫 o (j.1 * k, j.2) := by
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  dsimp only [yOrbAbelianActμ]
  rw [← cancel_mono (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι, Category.assoc,
    orbToAug_comp_ι, orbToAug_comp_ι, ← Category.assoc,
    restrictAction_hom_ι (yOrbActμ M 𝔫 c₀) (isInvariant_yOrbAbelianOpenμ M 𝔫 c₀) k,
    Category.assoc]
  change (yOrbAbelianOpenμ M 𝔫 c₀).ι ≫
      (yOrbActHomμ M 𝔫 c₀ k ≫ yOrbμToMinCompact M 𝔫 c₀ j) =
    (yOrbAbelianOpenμ M 𝔫 c₀).ι ≫ yOrbμToMinCompact M 𝔫 c₀ (j.1 * k, j.2)
  rw [yOrbActHomμ_comp_yOrbμToMinCompact]

theorem yOrbAbelianActμ_comp_orbToAbelian (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (k : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o)) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    (yOrbAbelianActμ M 𝔫 (orbitBaseClass 𝔫 o) k).asIso.hom ≫ orbToAbelian M 𝔫 o j =
      orbToAbelian M 𝔫 o (j.1 * k, j.2) := by
  dsimp only [orbToAbelian]
  rw [← Category.assoc, yOrbAbelianActμ_comp_orbToAug]

theorem yOrbAbelianPtμ_comp_orbToAbelian (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbAbelianPtμ M 𝔫 (orbitBaseClass 𝔫 o) ≫ orbToAbelian M 𝔫 o j =
      (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
        (orbitElem M 𝔫 (orbitBaseClass 𝔫 o) j.1 j.2 • yOrbTauμ M 𝔫 (orbitBaseClass 𝔫 o)) := by
  have : IsDomain M.OGlob := M.isDomain_OGlob
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  have : AlgebraicGeometry.IsIntegral (M.C_aug c_j).scheme.left :=
    isIntegral_rmAugLevelClosure (M.X c_j) (M.C_aug c_j)
  have : IsProper (M.C_aug c_j).scheme.hom := isProper_rmAugLevelClosure (M.C_aug c_j)
  have : IsLocallyNoetherian (M.C_aug c_j).scheme.left :=
    LocallyOfFiniteType.isLocallyNoetherian (M.C_aug c_j).scheme.hom
  let D := rmAugMinCompactData (M.X c_j) (M.C_aug c_j)
  have : QuasiCompact D.genMap := inferInstance
  have : QuasiSeparated D.genMap := inferInstance
  have : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let ηK := ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (yOrbTauμ M 𝔫 c₀)).left
  have hηK : ηK specCPt = genericPoint (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    orbitK1_point_orbitTwistedTau_genericPoint M 𝔫 c₀
  let e_ev : Spec (.of ℂ) ⟶ Spec (CommRingCat.of (M.C_aug c_j).scheme.left.functionField) :=
    Spec.map (genericPtFieldMap ηK hηK) ≫
      Spec.map (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j))
  have hev_eval : Spec.map (CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀)) ≫
      Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) = e_ev := by
    dsimp only [e_ev]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1; apply CommRingCat.hom_ext; ext z
    change orbitTwistedFieldEvalC M 𝔫 c₀ (kAugToTwistedField M 𝔫 c₀ j z) = _
    dsimp only [orbitTwistedFieldEvalC, kAugToTwistedField]
    change orbitCompositumEvalC M 𝔫 c₀
        ((dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) z) ⊗ₜ[M.KGlob] 1) = _
    rw [orbitCompositumEvalC_tmul, map_one, mul_one]; rfl
  have hpt_norm : (yOrbAbelianPtμ M 𝔫 c₀ ≫ orbToAug M 𝔫 o j) ≫
        (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι =
      e_ev ≫ D.genMap.toNormalization := by
    rw [Category.assoc, orbToAug_comp_ι, ← Category.assoc, yOrbAbelianPtμ_comp_ι]
    change (Spec.map (CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀)) ≫
        (yOrbSrcμ M 𝔫 c₀).toNormalization) ≫ yOrbμToMinCompact M 𝔫 c₀ j = _
    dsimp only [yOrbμToMinCompact]
    erw [Category.assoc, ← Category.assoc (yOrbSrcμ M 𝔫 c₀).toNormalization,
      Scheme.Hom.toNormalization_normalizationDesc, pullback.lift_snd]
    change Spec.map (CommRingCat.ofHom (orbitTwistedFieldEvalC M 𝔫 c₀)) ≫
        Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫ rmAugGenToMinCompact M c_j = _
    rw [← Category.assoc, hev_eval]; rfl
  have : AlgebraicGeometry.IsIntegral (rmMinCompactAug (M.X c_j) (M.C_aug c_j)) :=
    isIntegral_rmMinCompactAug (M.X c_j) (M.C_aug c_j)
  have : Nonempty (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).toScheme :=
    ⟨(yOrbAbelianPtμ M 𝔫 c₀ ≫ orbToAug M 𝔫 o j) specCPt⟩
  have : AlgebraicGeometry.IsIntegral (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).toScheme :=
    isIntegral_of_isOpenImmersion (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι
  have hgen_mem : genericPoint (rmMinCompactAug (M.X c_j) (M.C_aug c_j)) ∈
      augMinCompactOpen (M.X c_j) (M.C_aug c_j) := by
    rw [← genericPoint_eq_of_isOpenImmersion (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι]
    exact (genericPoint (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).toScheme).2
  let f_gen : Spec (M.C_aug c_j).scheme.left.functionField ⟶
      rmMinCompactAug (M.X c_j) (M.C_aug c_j) := D.genMap.toNormalization
  have : IsDominant f_gen := by change IsDominant D.genMap.toNormalization; infer_instance
  have hgen_range : Set.range f_gen ⊆
      Set.range (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    rw [Subsingleton.elim x (genericPoint (Spec (M.C_aug c_j).scheme.left.functionField))]
    have hg_pt : f_gen
        (genericPoint (Spec (M.C_aug c_j).scheme.left.functionField)) =
        genericPoint (rmMinCompactAug (M.X c_j) (M.C_aug c_j)) :=
      Scheme.Hom.genericPoint_eq_of_isDominant _
    rw [hg_pt]; exact hgen_mem
  let g_gen : Spec (M.C_aug c_j).scheme.left.functionField ⟶
      (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).toScheme :=
    IsOpenImmersion.lift (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι f_gen hgen_range
  have hg_gen_ι : g_gen ≫ (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι =
      D.genMap.toNormalization := IsOpenImmersion.lift_fac _ _ _
  have hpt_aug : yOrbAbelianPtμ M 𝔫 c₀ ≫ orbToAug M 𝔫 o j = e_ev ≫ g_gen := by
    rw [← cancel_mono (augMinCompactOpen (M.X c_j) (M.C_aug c_j)).ι,
      Category.assoc, Category.assoc, hg_gen_ι]
    exact hpt_norm
  have hg_fin := finiteToAbelianOfRmMinCompactAug_comp_graphSection (M.X c_j) (M.C_aug c_j)
    (M.hA3 c_j) g_gen hg_gen_ι
  have hgraph : (yOrbAbelianPtμ M 𝔫 c₀ ≫ orbToAbelian M 𝔫 o j) ≫
      rmAugGraphSection (M.X c_j) (M.C_aug c_j) =
      (M.X c_j).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • yOrbTauμ M 𝔫 c₀) ≫
        rmAugGraphSection (M.X c_j) (M.C_aug c_j) := by
    dsimp only [orbToAbelian]
    rw [← Category.assoc (yOrbAbelianPtμ M 𝔫 c₀), hpt_aug, Category.assoc]
    change e_ev ≫ (g_gen ≫ finiteToAbelianOfRmMinCompactAug (M.X c_j) (M.C_aug c_j) (M.hA3 c_j) ≫
        rmAugGraphSection (M.X c_j) (M.C_aug c_j)) = _
    rw [hg_fin]
    dsimp only [e_ev]
    rw [Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk, ← Category.assoc,
      specMap_genericPtFieldMap_fromSpecStalk]
    dsimp only [ηK, orbitK1MuToAugLevel]
    rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]; rfl
  have hmono_gs : Mono (rmAugGraphSection (M.X c_j) (M.C_aug c_j)) := by
    have hfac : (rmAugOpenAbelianIso (M.X c_j) (M.C_aug c_j)).inv ≫
        (rmAugOpenAbelianLocus (M.X c_j) (M.C_aug c_j)).ι =
        rmAugGraphSection (M.X c_j) (M.C_aug c_j) := IsOpenImmersion.lift_fac _ _ _
    rw [← hfac]; exact mono_comp _ _
  exact (cancel_mono (rmAugGraphSection (M.X c_j) (M.C_aug c_j))).mp hgraph

end OrbitGenericPoint

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
