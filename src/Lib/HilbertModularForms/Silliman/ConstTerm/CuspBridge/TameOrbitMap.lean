module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitAbelianOpen
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Canonical Morphisms `yOrbμ ⟶ M.Y c_q` and `yOrbUnr ⟶ Y_tame_unr U c_q`

Constructs `yOrbμToMinCompact` (lifting `yOrbFactorμ` across `rmMinCompactAugToNull` via
`normalizationDesc`) and its `O_unr` base change `yOrbUnrToTame`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Limits NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel New New.Variety Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

/-! ### 2. Canonical Morphisms `yOrbμ ⟶ M.Y c_q` and `yOrbUnr ⟶ Y_tame_unr U c_q` -/

section YOrbToTame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Dominant morphism `U'_{c₀, muLine} ⟶ (M.C_aug c_q).scheme.left` on factor `j = (g, q)`. -/
def orbitK1MuToAugLevel (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫) ⟶ (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
  ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left ≫
    rmAugGraphSection (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))

theorem orbitK1MuToAugLevel_comp_projNull (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    orbitK1MuToAugLevel M 𝔫 c₀ j ≫ (rmAugProjNull (M.C_aug (orbitClass 𝔫 c₀ j.2))).left =
      (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  dsimp only [orbitK1MuToAugLevel]
  rw [Category.assoc, rmAugGraphSection_comp_projNull, ← orbitK1ToBase_proj M 𝔫 c₀ (muLine P 𝔫) j]
  rfl

theorem isDominant_orbitK1MuToAugLevel (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := by
  let c_q := orbitClass 𝔫 c₀ j.2
  refine ⟨dense_iff_closure_eq.mpr (Set.eq_univ_of_subset (closure_mono ?_)
    (M.C_aug c_q).isSeparatingFamily.2.closure_range)⟩
  rintro _ ⟨τ, rfl⟩
  let γ := orbitElem M 𝔫 c₀ j.1 j.2
  let τ' : HilbertHalfSpace F := γ⁻¹ • τ
  have hγτ : γ • τ' = τ := by
    dsimp only [τ']; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  let pt : Spec (.of ℂ) := closedPoint ℂ
  refine ⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ').left pt, ?_⟩
  rw [← Scheme.Hom.comp_apply]
  have hcomp : ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point τ').left ≫
        orbitK1MuToAugLevel M 𝔫 c₀ j = ((M.C_aug c_q).point τ).left := by
    dsimp only [orbitK1MuToAugLevel]
    rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    change (M.X c_q).ηU (γ • τ') ≫ rmAugGraphSection (M.X c_q) (M.C_aug c_q) = _
    rw [hγτ, rmAugGraphSection_comp_ηU]
  exact congrArg (fun f : Spec (.of ℂ) ⟶ _ ↦ f pt) hcomp

/-- Function-field embedding `K(M.C_aug c_q) →+* L^μ` on factor `j = (g, q)` (`orbitK1ScaleAct`
fixes `Sum.inl j`). -/
def kAugToTwistedField (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
      (rmAugMinCompactData (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))).integral_up
    (M.C_aug (orbitClass 𝔫 c₀ j.2)).scheme.left.functionField →+* OrbitTwistedField M 𝔫 c₀ :=
  letI : IsDomain M.OGlob := M.isDomain_OGlob
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  letI : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  letI : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  letI : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  { toFun := fun z ↦
      ⟨⟨(dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) z) ⊗ₜ[M.KGlob] 1,
        show ∀ σ : OrbitEcyc M 𝔫 ≃ₐ[M.KGlob] OrbitEcyc M 𝔫, orbitDiagGalAct M 𝔫 c₀ σ _ = _ from
        fun σ ↦ by
          simp only [orbitDiagGalAct, MonoidHom.coe_mk, OneHom.coe_mk,
            Algebra.TensorProduct.congr, AlgEquiv.ofAlgHom_apply, Algebra.TensorProduct.map_tmul,
            map_one]
          congr 1
          change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) ≫
            dominantFunctionFieldMap (orbitK1ScaleAct M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).asIso.hom) z = _
          have hinv : (orbitK1ScaleAct M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).asIso.hom ≫
                orbitK1MuToAugLevel M 𝔫 c₀ j = orbitK1MuToAugLevel M 𝔫 c₀ j := by
            dsimp only [orbitK1MuToAugLevel]
            change ((orbitK1ScaleActOver M 𝔫 c₀ (orbitCycChar M 𝔫 σ)).left ≫
                ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).proj (Sum.inl j)).left) ≫ _ = _
            rw [← Over.comp_left, orbitK1ScaleActOver_proj_inl]
          rw [← dominantFunctionFieldMap_comp, dominantFunctionFieldMap_congr' hinv]⟩⟩
    map_one' := OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) 1) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_one, map_one]; exact Algebra.TensorProduct.one_def.symm)
    map_mul' := fun x y ↦ OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) (x * y)) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_mul, map_mul]
      change _ = (_ ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫)) * (_ ⊗ₜ[M.KGlob] (1 : OrbitEcyc M 𝔫))
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      congr 1; exact (mul_one (1 : OrbitEcyc M 𝔫)).symm)
    map_zero' := OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) 0) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_zero, map_zero, TensorProduct.zero_tmul])
    map_add' := fun x y ↦ OrbitTwistedField.ext (by
      change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j) (x + y)) ⊗ₜ[M.KGlob]
          (1 : OrbitEcyc M 𝔫) = _
      rw [OrbitTwistedField.val_add, map_add, TensorProduct.add_tmul]) }

/-- Generic-point morphism `Spec L^μ ⟶ M.Y c_q` for factor `j = (g, q)`. -/
def yOrbμSpecToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    Spec (CommRingCat.of (OrbitTwistedField M 𝔫 c₀)) ⟶ M.Y (orbitClass 𝔫 c₀ j.2) :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  letI : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫ rmAugGenToMinCompact M c_q

theorem yOrbμSpecToMinCompact_comp_toNull (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbμSpecToMinCompact M 𝔫 c₀ j ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) =
      yOrbSrcμ M 𝔫 c₀ ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_up
  let : AlgebraicGeometry.IsIntegral (M.C0_aug c_q).scheme.left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).integral_lo
  let : IsDominant (rmAugProjNull (M.C_aug c_q)).left :=
    (rmAugMinCompactData (M.X c_q) (M.C_aug c_q)).dominant_π
  let : IsDominant ((orbitBaseClosure M 𝔫 c₀).proj j).left :=
    isDominant_orbitBaseClosure_proj M 𝔫 c₀ j
  let : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  have hcomp_ring : dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_q)).left ≫
        CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j) =
      dominantFunctionFieldMap ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
        CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀) := by
    apply CommRingCat.hom_ext; ext z
    apply OrbitTwistedField.ext
    change (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)
        (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_q)).left z)) ⊗ₜ[M.KGlob]
        (1 : OrbitEcyc M 𝔫) =
      (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left
        (dominantFunctionFieldMap ((orbitBaseClosure M 𝔫 c₀).proj j).left z)) ⊗ₜ[M.KGlob]
        (1 : OrbitEcyc M 𝔫)
    congr 1
    change (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_q)).left ≫
        dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)) z =
      (dominantFunctionFieldMap ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
        dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left) z
    rw [← dominantFunctionFieldMap_comp, ← dominantFunctionFieldMap_comp,
      dominantFunctionFieldMap_congr' (orbitK1MuToAugLevel_comp_projNull M 𝔫 c₀ j)]
  have hsp : Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫
        Spec.map (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_q)).left) =
      Spec.map (CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀)) ≫
        Spec.map (dominantFunctionFieldMap ((orbitBaseClosure M 𝔫 c₀).proj j).left) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map hcomp_ring
  calc yOrbμSpecToMinCompact M 𝔫 c₀ j ≫ rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
      = Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫
          rmAugGenToMinCompact M c_q ≫ rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q) :=
        Category.assoc _ _ _
    _ = Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫
          (M.C_aug c_q).scheme.left.fromSpecStalk (genericPoint (M.C_aug c_q).scheme.left) ≫
            (rmAugProjNull (M.C_aug c_q)).left := by
        rw [rmAugGenToMinCompact_comp_toNull M c_q]
    _ = (Spec.map (CommRingCat.ofHom (kAugToTwistedField M 𝔫 c₀ j)) ≫
          Spec.map (dominantFunctionFieldMap (rmAugProjNull (M.C_aug c_q)).left)) ≫
          (M.C0_aug c_q).scheme.left.fromSpecStalk (genericPoint (M.C0_aug c_q).scheme.left) := by
        rw [← specMap_dominantFunctionFieldMap_comp_fromSpecStalk (rmAugProjNull (M.C_aug c_q)).left,
          Category.assoc]
    _ = (Spec.map (CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀)) ≫
          Spec.map (dominantFunctionFieldMap ((orbitBaseClosure M 𝔫 c₀).proj j).left)) ≫
          (M.C0_aug c_q).scheme.left.fromSpecStalk (genericPoint (M.C0_aug c_q).scheme.left) := by
        rw [hsp]
    _ = Spec.map (CommRingCat.ofHom (kZToTwistedField M 𝔫 c₀)) ≫
          (orbitBaseScheme M 𝔫 c₀).fromSpecStalk (genericPoint (orbitBaseScheme M 𝔫 c₀)) ≫
            ((orbitBaseClosure M 𝔫 c₀).proj j).left := by
        rw [Category.assoc, specMap_dominantFunctionFieldMap_comp_fromSpecStalk]
    _ = yOrbSrcμ M 𝔫 c₀ ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left :=
        (Category.assoc _ _ _).symm

/-- Canonical morphism `yOrbμ M 𝔫 c₀ ⟶ M.Y c_q` lifting `yOrbFactorμ M 𝔫 c₀ j` across
`rmMinCompactAugToNull`. -/
def yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbμ M 𝔫 c₀ ⟶ M.Y (orbitClass 𝔫 c₀ j.2) :=
  letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let ν := rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
  letI : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  letI : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  letI : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  let hLift : Spec (CommRingCat.of (OrbitTwistedField M 𝔫 c₀)) ⟶ pullback p_j ν :=
    pullback.lift (yOrbSrcμ M 𝔫 c₀) (yOrbμSpecToMinCompact M 𝔫 c₀ j)
      (yOrbμSpecToMinCompact_comp_toNull M 𝔫 c₀ j).symm
  (yOrbSrcμ M 𝔫 c₀).normalizationDesc hLift (pullback.fst p_j ν) (pullback.lift_fst _ _ _).symm ≫
    pullback.snd p_j ν

theorem yOrbμToMinCompact_toNull (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbμToMinCompact M 𝔫 c₀ j ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2)) =
      yOrbFactorμ M 𝔫 c₀ j := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  let c_q := orbitClass 𝔫 c₀ j.2
  let p_j := ((orbitBaseClosure M 𝔫 c₀).proj j).left
  let ν := rmMinCompactAugToNull (M.X c_q) (M.C_aug c_q)
  have : IsFinite ν := (isFinite_and_isProper_rmMinCompactAug (M.X c_q) (M.C_aug c_q) (M.hA3 c_q)).1
  have : IsIntegralHom (pullback.fst p_j ν) := inferInstance
  have : IsAffineHom (yOrbSrcμ M 𝔫 c₀) := isAffineHom_yOrbSrcμ M 𝔫 c₀
  change ((yOrbSrcμ M 𝔫 c₀).normalizationDesc _ (pullback.fst p_j ν) _ ≫ pullback.snd p_j ν) ≫ ν = _
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, Scheme.Hom.normalizationDesc_comp]
  rfl

theorem yOrbμToMinCompact_base (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbμToMinCompact M 𝔫 c₀ j ≫ M.sY (orbitClass 𝔫 c₀ j.2) = yOrbBaseμ M 𝔫 c₀ := by
  change (yOrbμToMinCompact M 𝔫 c₀ j ≫
      rmMinCompactAugToNull (M.X (orbitClass 𝔫 c₀ j.2)) (M.C_aug (orbitClass 𝔫 c₀ j.2))) ≫
      (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.hom = _
  rw [yOrbμToMinCompact_toNull, yOrbFactorμ, yOrbFactorOfField, Category.assoc, Over.w]; rfl

theorem isProper_yOrbμToMinCompact (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    IsProper (yOrbμToMinCompact M 𝔫 c₀ j) := by
  let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
  have : IsProper (M.sY (orbitClass 𝔫 c₀ j.2)) :=
    (isFinite_and_isProper_rmMinCompactAug (M.X _) (M.C_aug _) (M.hA3 _)).2
  have : IsProper (yOrbμToMinCompact M 𝔫 c₀ j ≫ M.sY (orbitClass 𝔫 c₀ j.2)) := by
    rw [yOrbμToMinCompact_base]; exact isProper_yOrbBaseμ M 𝔫 c₀
  exact IsProper.of_comp (yOrbμToMinCompact M 𝔫 c₀ j) (M.sY (orbitClass 𝔫 c₀ j.2))

/-- Base-changed morphism `yOrbUnr U 𝔫 o ⟶ Y_tame_unr U c_q` over `Spec U.S.OUnr`. -/
def yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnr U 𝔫 o ⟶ Y_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) :=
  pullback.map (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)
    (U.G.sY (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) (gUnr U)
    (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j) (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, yOrbμToMinCompact_base]) (Category.comp_id _)

theorem yOrbUnrToTame_base (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnrToTame U 𝔫 o j ≫ sY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) =
      yOrbUnrBase U 𝔫 o := by
  dsimp only [yOrbUnrToTame]
  exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)

theorem yOrbUnrToTame_toGlobal (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    yOrbUnrToTame U 𝔫 o j ≫ prY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) =
      yOrbUnrToGlobal U 𝔫 o ≫ yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j :=
  pullback.lift_fst _ _ _

theorem isPullback_yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    IsPullback (yOrbUnrToGlobal U 𝔫 o) (yOrbUnrToTame U 𝔫 o j)
      (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)
      (prY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) := by
  have houter : IsPullback (yOrbUnrToGlobal U 𝔫 o)
      (yOrbUnrToTame U 𝔫 o j ≫ sY_tame_unr U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
      (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j ≫
        U.G.sY (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) (gUnr U) := by
    rw [yOrbUnrToTame_base, yOrbμToMinCompact_base]
    exact IsPullback.of_hasPullback (yOrbBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (gUnr U)
  exact IsPullback.of_bot houter (yOrbUnrToTame_toGlobal U 𝔫 o j).symm
    (IsPullback.of_hasPullback (U.G.sY (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) (gUnr U))

theorem isProper_yOrbUnrToTame (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    IsProper (yOrbUnrToTame U 𝔫 o j) :=
  MorphismProperty.of_isPullback (isPullback_yOrbUnrToTame U 𝔫 o j)
    (isProper_yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)

theorem isFinite_yOrbUnrToTame_of_global (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    [IsFinite (yOrbμToMinCompact U.G 𝔫 (orbitBaseClass 𝔫 o) j)] :
    IsFinite (yOrbUnrToTame U 𝔫 o j) :=
  MorphismProperty.of_isPullback (isPullback_yOrbUnrToTame U 𝔫 o j) inferInstance

end YOrbToTame

end Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
