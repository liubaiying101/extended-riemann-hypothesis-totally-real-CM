module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.OrbitIntegral
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSegreForms
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.OrbitSpeiserDescent
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Complex Meromorphic Embedding of `K(Z_{c₀})` & Segre Chart Preimages (`OrbitBaseFracEmb`)

1. `orbitBaseToFracℂ : (orbitBaseScheme M 𝔫 c₀).functionField →+* Frac(HolomorphicHalfSpaceRing F)`
   compatible with `orbitBaseConstHom`, `orbitTwistedToFracℂ ∘ kZToTwistedField`, and
   `yOrbμFunctionFieldEquiv`.
2. `orbitBaseBasicOpen`, `segreRatioSection`, `ofSection_awayToSection_comp_projMap`,
   `augFactorMap_preimage`, and `landsIn_orbitBaseBasicOpen_iff`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter HomogeneousLocalization Limits
  MvPolynomial NumberField NumberField.InfinitePlace Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields TauCeti.HilbertModular
  TauCeti.MvPolynomial Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

attribute [local instance] MvPolynomial.gradedAlgebra

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

section BaseFieldEmb

/-- Complex meromorphic embedding of `K(Z_{c₀})` via `orbitK1ToBase^*` and `orbitK1ToFracℂ`. -/
def orbitBaseToFracℂ (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    (orbitBaseScheme M 𝔫 c₀).functionField →+* FractionRing (HolomorphicHalfSpaceRing F) :=
  letI := isIntegral_orbitBaseScheme M 𝔫 c₀
  letI := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  letI := isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  (orbitK1ToFracℂ M 𝔫 c₀).comp (dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom

theorem orbitBaseToFracℂ_comp_constHom (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (k : M.KGlob) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    orbitBaseToFracℂ M 𝔫 c₀ (orbitBaseConstHom M 𝔫 c₀ k) =
      algebraMap ℂ (FractionRing (HolomorphicHalfSpaceRing F)) (orbitKGlobToComplex M k) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  change orbitK1ToFracℂ M 𝔫 c₀
    (((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom.comp
      (orbitBaseConstHom M 𝔫 c₀)) k) = _
  rw [orbitK1ToBase_comp_constHom M 𝔫 c₀ (muLine P 𝔫), orbitK1ToFracℂ_comp_constHom]

theorem orbitTwistedToFracℂ_comp_kZ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (z : letI := isIntegral_orbitBaseScheme M 𝔫 c₀; (orbitBaseScheme M 𝔫 c₀).functionField) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    orbitTwistedToFracℂ M 𝔫 c₀ (kZToTwistedField M 𝔫 c₀ z) = orbitBaseToFracℂ M 𝔫 c₀ z := by
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)) :=
    isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : IsDominant (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left :=
    isDominant_orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)).functionField :=
    kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  change orbitCompToFracℂ M 𝔫 c₀
    ((dominantFunctionFieldMap (orbitK1ToBase M 𝔫 c₀ (muLine P 𝔫)).left).hom z ⊗ₜ[M.KGlob]
      (1 : OrbitEcyc M 𝔫)) = _
  rw [orbitCompToFracℂ_tmul, map_one, map_one, mul_one]; rfl

theorem orbitTwistedToFracℂ_comp_yOrbμ (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (z : letI := isIntegral_orbitBaseScheme M 𝔫 c₀; (orbitBaseScheme M 𝔫 c₀).functionField) :
    letI := isIntegral_orbitBaseScheme M 𝔫 c₀
    letI := isIntegral_yOrbμ M 𝔫 c₀
    letI := isDominant_yOrbToBaseμ M 𝔫 c₀
    orbitTwistedToFracℂ M 𝔫 c₀
        (yOrbμFunctionFieldEquiv M 𝔫 c₀ ((dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom z)) =
      orbitBaseToFracℂ M 𝔫 c₀ z := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
  let : IsDominant (yOrbToBaseμ M 𝔫 c₀) := isDominant_yOrbToBaseμ M 𝔫 c₀
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (OrbitTwistedField M 𝔫 c₀) :=
    (kZToTwistedField M 𝔫 c₀).toAlgebra
  let : Algebra (orbitBaseScheme M 𝔫 c₀).functionField (yOrbμ M 𝔫 c₀).functionField :=
    (dominantFunctionFieldMap (yOrbToBaseμ M 𝔫 c₀)).hom.toAlgebra
  exact (congrArg (orbitTwistedToFracℂ M 𝔫 c₀) ((yOrbμFunctionFieldEquiv M 𝔫 c₀).commutes z)).trans
    (orbitTwistedToFracℂ_comp_kZ M 𝔫 c₀ z)

end BaseFieldEmb

section SegreChartHelpers

lemma ofSection_awayToSection_congr {A σ : Type} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {s₂ s₂' s₁ s₁' : A}
    (h₂ : s₂ = s₂') (h₁ : s₁ = s₁') (hs₂ : s₂ ∈ 𝒜 1) (hs₁ : s₁ ∈ 𝒜 1)
    {C : CommRingCat.{0}} (q : Spec C ⟶ Proj 𝒜) :
    New.PointFn.ofSection
        (Proj.awayToSection 𝒜 s₂ (HomogeneousLocalization.Away.isLocalizationElem hs₂ hs₁)) C q =
      New.PointFn.ofSection
        (Proj.awayToSection 𝒜 s₂'
          (HomogeneousLocalization.Away.isLocalizationElem (h₂ ▸ hs₂) (h₁ ▸ hs₁))) C q := by
  subst h₂ h₁; rfl

lemma ofSection_awayToSection_comp_projMap {A B σ τ : Type} [CommRing A] [CommRing B]
    [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
    {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f)
    {s₂ s₁ : A} (hs₂ : s₂ ∈ 𝒜 1) (hs₁ : s₁ ∈ 𝒜 1)
    {C : CommRingCat.{0}} (q : Spec C ⟶ Proj ℬ)
    (hq : New.LandsIn q (Proj.basicOpen ℬ (f s₂))) :
    New.PointFn.ofSection
        (Proj.awayToSection 𝒜 s₂ (HomogeneousLocalization.Away.isLocalizationElem hs₂ hs₁))
        C (q ≫ Proj.map f hf) =
      New.PointFn.ofSection
        (Proj.awayToSection ℬ (f s₂)
          (HomogeneousLocalization.Away.isLocalizationElem (f.map_mem hs₂) (f.map_mem hs₁)))
        C q := by
  let B := Proj.basicOpen ℬ (f s₂)
  let eB := Proj.basicOpenIsoSpec ℬ (f s₂) (f.map_mem hs₂) one_pos
  let q₀ : Spec C ⟶ B.toScheme := IsOpenImmersion.lift B.ι q (by
    rintro _ ⟨x, rfl⟩; rw [← Scheme.Hom.coe_opensRange, SetLike.mem_coe, B.opensRange_ι]
    exact hq trivial)
  let q_aff : Spec C ⟶ Spec (.of (Away ℬ (f s₂))) := q₀ ≫ eB.hom
  have hq_fac : q_aff ≫ Proj.awayι ℬ (f s₂) (f.map_mem hs₂) one_pos = q := by
    change q₀ ≫ eB.hom ≫ (eB.inv ≫ B.ι) = q
    rw [Iso.hom_inv_id_assoc]
    exact IsOpenImmersion.lift_fac B.ι q _
  have hq_map : q ≫ Proj.map f hf =
      (q_aff ≫ Spec.map (CommRingCat.ofHom (Away.map f s₂))) ≫ Proj.awayι 𝒜 s₂ hs₂ one_pos := by
    rw [← hq_fac, Category.assoc, Category.assoc, Proj.awayι_comp_map f hf one_pos s₂ hs₂]; rfl
  rw [hq_map, ofSection_awayToSection_comp_awayι, ← hq_fac, ofSection_awayToSection_comp_awayι]
  simp only [Scheme.Hom.comp_appTop, Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc]
  have hcomp : ∀ (g : CommRingCat.of (Away ℬ (f s₂)) ⟶ C) (r : Away 𝒜 s₂),
      (CommRingCat.ofHom (Away.map f s₂) ≫ g).hom r = g.hom (Away.map f s₂ r) := fun _ _ ↦ rfl
  rw [hcomp]
  congr 1
  simp only [Away.isLocalizationElem, pow_one]
  exact Away.map_mk f s₂ hs₂ 1 s₁ (by simpa using hs₁)

/-- Standard Segre basic open on `orbitBaseScheme M 𝔫 c₀`. -/
def orbitBaseBasicOpen (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀) :
    (orbitBaseScheme M 𝔫 c₀).Opens :=
  orbitBaseProjMap M 𝔫 c₀ ⁻¹ᵁ
    Proj.basicOpen (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) (X s)

/-- Pullback of `X s₁ / X s₂` from `Proj(M.OGlob[X_{OrbitBaseSegreCoord}])` to `Z_{c₀}`. -/
def segreRatioSection (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (s₂ s₁ : OrbitBaseSegreCoord M 𝔫 c₀) :
    Γ(orbitBaseScheme M 𝔫 c₀, orbitBaseBasicOpen M 𝔫 c₀ s₂) :=
  (orbitBaseProjMap M 𝔫 c₀).appLE
    (Proj.basicOpen (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) (X s₂))
    (orbitBaseBasicOpen M 𝔫 c₀ s₂) le_rfl
    (Proj.awayToSection (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) (X s₂)
      (Away.isLocalizationElem (mem_XI M.OGlob s₂) (mem_XI M.OGlob s₁)))

lemma haf_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    automorphyFactor ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) (orbitElem M 𝔫 c₀ j.1 j.2) τ ≠ 0 :=
  mul_ne_zero (by
    rw [detNormFactor, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
      ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
        (Matrix.GeneralLinearGroup.det (orbitElem M 𝔫 c₀ j.1 j.2)).ne_zero))) _).ne')
    (Finset.prod_ne_zero_iff.mpr fun w _ ↦ zpow_ne_zero _ (UpperHalfPlane.denom_ne_zero _ _))

lemma augFactorMap_eq (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F) :
    let c_j := orbitClass 𝔫 c₀ j.2
    let τ' := orbitElem M 𝔫 c₀ j.1 j.2 • τ
    let p_aug : Spec (.of ℂ) ⟶ ProjSpace (OrbitBaseFactorType M 𝔫 c₀ j.2) ⨯ Spec (.of M.OGlob) :=
      (rmAugNullCoordPoint (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
        (by have := M.hr3 c_j; omega) M.ιO τ').left
    let _ : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
    ((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
        orbitBaseFactorProjHom M 𝔫 c₀ j =
      p_aug ≫ (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom ≫
        projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 := by
  intro c_j τ' p_aug _
  have hp_eq : ((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
      ((M.C0_aug c_j).proj ()).left = p_aug := by
    rw [← Category.assoc, ← Over.comp_left, ReducedClosure.point_comp_proj]
    dsimp only [orbitBasePts]; rw [← Over.comp_left, ReducedClosure.point_comp_proj]
  dsimp only [orbitBaseFactorProjHom, c_j, τ', p_aug] at hp_eq ⊢
  simp only [← Category.assoc] at hp_eq ⊢
  rw [hp_eq]

lemma projSpaceProdSpecIsoProjMvPoly_preimage_basicOpen (R T : Type) [CommRing R] (t : T) :
    (projSpaceProdSpecIsoProjMvPoly R T).hom ⁻¹ᵁ
        Proj.basicOpen (homogeneousSubmodule T R) (X t) =
      (Limits.prod.fst : ProjSpace T ⨯ Spec (.of R) ⟶ ProjSpace T) ⁻¹ᵁ
        (ProjSpace.hyperplaneBundle T).opens t := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule.{0} T ℤ
  have hm_X : mvPolyBaseChangeGradedHomSymm R T (X t) = (1 : R) ⊗ₜ[ℤ] (X t : MvPolynomial T ℤ) := by
    apply (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).injective
    rw [show MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R
        (mvPolyBaseChangeGradedHomSymm R T (X t)) = X t from
      (MvPolynomial.algebraTensorAlgEquiv (σ := T) ℤ R).apply_symm_apply (X t),
      MvPolynomial.algebraTensorAlgEquiv_tmul, one_smul, MvPolynomial.map_X]
  let k := (isPullback_projSpace_prod_spec R T).isoPullback.hom ≫ (Proj.baseChangeIso 𝒜 R).inv
  have hk_fst : k ≫ Proj.baseChangeProjection 𝒜 R = prod.fst := by
    dsimp only [k]; rw [Category.assoc, ← Proj.baseChangeIso_hom_fst, Iso.inv_hom_id_assoc,
      (isPullback_projSpace_prod_spec R T).isoPullback_hom_fst]
  have he_eq : (projSpaceProdSpecIsoProjMvPoly R T).hom = k ≫ (mvPolyBaseChangeIso R T).hom := by
    dsimp only [projSpaceProdSpecIsoProjMvPoly, k, Iso.trans_hom, Iso.symm_hom]; rw [Category.assoc]
  rw [he_eq, Scheme.Hom.comp_preimage, mvPolyBaseChangeIso,
    Proj.mapIso_hom (mvPolyBaseChangeGradedHomSymm R T) (mvPolyBaseChangeGradedHom R T),
    Proj.map_preimage_basicOpen, hm_X, ← Proj.baseChangeProjection_preimage_basicOpen,
    ← Scheme.Hom.comp_preimage, hk_fst]; rfl

lemma augFactorMap_preimage (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (τ : HilbertHalfSpace F)
    (c : OrbitBaseFactorCoord M 𝔫 c₀) :
    New.LandsIn (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫
        ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ orbitBaseFactorProjHom M 𝔫 c₀ j)
      (Proj.basicOpen (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob) (X c)) ↔
      (factorAugForm M 𝔫 c₀ j c).1 τ ≠ 0 := by
  let c_j := orbitClass 𝔫 c₀ j.2
  let τ' := orbitElem M 𝔫 c₀ j.1 j.2 • τ
  let p_aug : Spec (.of ℂ) ⟶ ProjSpace (OrbitBaseFactorType M 𝔫 c₀ j.2) ⨯ Spec (.of M.OGlob) :=
    (rmAugNullCoordPoint (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
      (by have := M.hr3 c_j; omega) M.ιO τ').left
  let _ : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
  rw [augFactorMap_eq M 𝔫 c₀ j τ, ← landsIn_preimage, projSigmaCoordIncl, Scheme.Hom.comp_preimage,
    Proj.map_preimage_basicOpen,
    show projSigmaCoordGradedHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c) =
      projSigmaCoordAlgHom M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2 (X c) from rfl,
    projSigmaCoordAlgHom, MvPolynomial.aeval_X]
  dsimp only [factorAugForm]
  split_ifs with h
  · let t : OrbitBaseFactorType M 𝔫 c₀ j.2 := h ▸ c.2
    rw [projSpaceProdSpecIsoProjMvPoly_preimage_basicOpen]
    have hhc := (rmAugNullCoordPoint_isHomogeneousCoords (P.t c_j) (M.he c_j) odd_one (M.hr c_j)
      (by have := M.hr3 c_j; omega) M.ιO τ').landsIn_iff_isUnit t
    change New.LandsIn p_aug _ ↔ _ at hhc
    rw [LineBundle.pull_opens] at hhc
    rw [hhc, isUnit_iff_ne_zero]
    change _ ↔ automorphyFactor _ _ τ * rmAugNullCoords _ _ _ _ τ' t ≠ 0
    exact (mul_ne_zero_iff_left (haf_ne_zero M 𝔫 c₀ j τ)).symm
  · rw [Proj.basicOpen_zero]; constructor
    · intro hbot
      exact False.elim (show False from @hbot (IsLocalRing.closedPoint ℂ) trivial)
    · intro h0; exact (h0 rfl).elim

theorem landsIn_orbitBaseBasicOpen_iff (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (s : OrbitBaseSegreCoord M 𝔫 c₀)
    (τ : HilbertHalfSpace F) :
    New.LandsIn ((orbitBaseClosure M 𝔫 c₀).point τ).left (orbitBaseBasicOpen M 𝔫 c₀ s) ↔
      (segreThetaForm M 𝔫 c₀ s).1 τ ≠ 0 := by
  let _ : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let φ : orbitBaseScheme M 𝔫 c₀ ⟶
      (piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀)).left :=
    (Pi.lift fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j).left
  have hpi_j (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
      φ ≫ (Pi.π (fun _ ↦ Over.mk (Proj.toSpecCoeff
          (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob))) j).left =
        ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ orbitBaseFactorProjHom M 𝔫 c₀ j := by
    change ((Pi.lift fun j ↦ (orbitBaseClosure M 𝔫 c₀).proj j ≫ orbitBaseFactorProj M 𝔫 c₀ j) ≫
      Pi.π _ j).left = _
    simp [orbitBaseFactorProj]
  have hpre : orbitBaseBasicOpen M 𝔫 c₀ s = φ ⁻¹ᵁ piSegreChartOpen M.OGlob s := by
    rw [orbitBaseBasicOpen, orbitBaseProjMap]; change (φ ≫ piSegre _ _ _) ⁻¹ᵁ _ = _
    rw [Scheme.Hom.comp_preimage, piSegre_preimage_basicOpen]
  rw [hpre, landsIn_preimage]
  have hmem : New.LandsIn (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ φ) (piSegreChartOpen M.OGlob s) ↔
      ∀ j, New.LandsIn (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
        orbitBaseFactorProjHom M 𝔫 c₀ j)
        (Proj.basicOpen (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob) (X (s j))) := by
    refine ⟨fun h j x _ ↦ ?_, fun h x _ ↦ ?_⟩
    · rw [← hpi_j j, ← Category.assoc]
      exact (mem_piSegreChartOpen_iff M.OGlob s _).mp (h trivial) j
    · change (((orbitBaseClosure M 𝔫 c₀).point τ).left ≫ φ) x ∈ piSegreChartOpen M.OGlob s
      rw [mem_piSegreChartOpen_iff]; intro j
      rw [← Scheme.Hom.comp_apply, Category.assoc, hpi_j j]; exact h j trivial
  rw [hmem, segreThetaForm_apply, Finset.prod_ne_zero_iff]
  refine ⟨fun h j _ ↦ (augFactorMap_preimage M 𝔫 c₀ j τ (s j)).mp (h j),
    fun h j ↦ (augFactorMap_preimage M 𝔫 c₀ j τ (s j)).mpr (h j (mem_orbitSegreFinset M 𝔫 c₀ j))⟩

end SegreChartHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
