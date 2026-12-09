module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaBaseO
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeTheta.ProjPullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCodim.OrbitCodim
import Mathlib.Tactic.HaveI

/-!
# Hodge-Linearization Interface and Factor Pullbacks on `levelCoverTrueAbelianOpen`

1. Disjoint open cover `levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩` of `(levelCoverTrueAbelianOpen U 𝔫).toScheme`;
2. Hodge-linearization input structure `TrueCoverHodgeLinInput` (with `ofYOrb` constructor)
   capturing `(ω_glob, lin_glob)` and per-factor Hodge isomorphisms `π_j^* ω_{c_j} ≅ ω_glob`;
3. Base-changed factor maps `trueSubOpenToUnramified` matching both `unramifiedThetaLine` and
   `unramifiedHodgeLine`, decomposing `((levelCoverTrue U 𝔫).f_theta)^* [𝒪(1)]` on each component.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits NumberField Over
  TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.GAGA
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section TrueCoverDisjointOpenAndHodgeLin

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Restricted base-change projection from `(levelCoverTrueAbelianOpen U 𝔫).toScheme` to
`(yTrueAbelianOpenμ U.G 𝔫).toScheme`. -/
abbrev levelCoverTrueOpenProj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    (levelCoverTrueAbelianOpen U 𝔫).toScheme ⟶ (yTrueAbelianOpenμ U.G 𝔫).toScheme :=
  levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)

/-- Disjoint open cover of `(levelCoverTrueAbelianOpen U 𝔫).toScheme` pulled back from
`yTrueSubOpenμ U.G 𝔫`. -/
def levelCoverTrueSubOpen (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (idx : Σ _ : OrbitIndex 𝔫, OrbitQ 𝔫) : (levelCoverTrueAbelianOpen U 𝔫).toScheme.Opens :=
  levelCoverTrueOpenProj U 𝔫 ⁻¹ᵁ yTrueSubOpenμ U.G 𝔫 idx

theorem pairwise_disjoint_levelCoverTrueSubOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : Pairwise (Disjoint on levelCoverTrueSubOpen U 𝔫) := by
  intro idx₁ idx₂ hne
  change Disjoint (levelCoverTrueSubOpen U 𝔫 idx₁) (levelCoverTrueSubOpen U 𝔫 idx₂)
  rw [disjoint_iff]
  apply SetLike.ext; intro x
  have hd : Disjoint (yTrueSubOpenμ U.G 𝔫 idx₁) (yTrueSubOpenμ U.G 𝔫 idx₂) :=
    pairwise_disjoint_yTrueSubOpenμ U.G 𝔫 hne
  rw [disjoint_iff] at hd
  have hx := SetLike.ext_iff.mp hd (levelCoverTrueOpenProj U 𝔫 x)
  simpa only [levelCoverTrueSubOpen, Opens.mem_inf, Scheme.Hom.mem_preimage, Opens.mem_bot] using hx

theorem iSup_levelCoverTrueSubOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) : ⨆ idx, levelCoverTrueSubOpen U 𝔫 idx = ⊤ := by
  apply top_unique; intro x _
  have hx : levelCoverTrueOpenProj U 𝔫 x ∈ ⨆ idx, yTrueSubOpenμ U.G 𝔫 idx := by
    rw [iSup_yTrueSubOpenμ]; trivial
  obtain ⟨idx, hidx⟩ := Opens.mem_iSup.mp hx
  exact Opens.mem_iSup.mpr ⟨idx, hidx⟩

/-- **Minimal HodgeLin interface on `yTrueAbelianOpenμ M 𝔫`** (designed for Stage 4 output):
global linearized Hodge invertible sheaf `(ω_glob, lin_glob)` together with factor morphisms
to `augMinCompactOpen` lifting `yOrbFactorμ` and per-factor Hodge isomorphisms
`π_j^* ω_{c_j} ≅ ω_glob` on every component `(o, q)`. -/
structure TrueCoverHodgeLinInput (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) :
    Type 2 where
  ω_glob : InvertibleSheaf (yTrueAbelianOpenμ M 𝔫).toScheme
  lin_glob : SheafLinearization
    (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫)) ω_glob.obj
  factorToAugOpen : ∀ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    (yTrueSubOpenμ M 𝔫 ⟨o, q⟩).toScheme ⟶
      (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).toScheme
  factorToAugOpen_toNull : ∀ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    factorToAugOpen o q j ≫
        (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).ι ≫
        rmMinCompactAugToNull (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) =
      (yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).hom ≫
        (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
        yOrbFactorμ M 𝔫 (orbitBaseClass 𝔫 o) j
  factorHodgeIso : ∀ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    Nonempty (((InvertibleSheaf.pullback (factorToAugOpen o q j)).obj
        (augMinCompactHodgeOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.hA3 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
      ((InvertibleSheaf.pullback (yTrueSubOpenμ M 𝔫 ⟨o, q⟩).ι).obj ω_glob).obj)

/-- Smart constructor of `TrueCoverHodgeLinInput` from per-orbit factor maps and isomorphisms
defined directly on `(yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme`. -/
def TrueCoverHodgeLinInput.ofYOrb (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ M 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ M 𝔫) (isInvariant_yTrueAbelianOpenμ M 𝔫)) ω_glob.obj)
    (orbToAug : ∀ (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶
        (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
          (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).toScheme)
    (horbToNull : ∀ (o : OrbitIndex 𝔫) (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      orbToAug o j ≫
          (augMinCompactOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
            (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))).ι ≫
          rmMinCompactAugToNull (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
            (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) =
        (yOrbAbelianOpenμ M 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
          yOrbFactorμ M 𝔫 (orbitBaseClass 𝔫 o) j)
    (horbIso : ∀ (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
      (j : OrbitG0 M 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫),
      letI : IsDomain M.OGlob := M.isDomain_OGlob
      letI : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
      letI : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
      Nonempty (((InvertibleSheaf.pullback (orbToAug o j)).obj
          (augMinCompactHodgeOpen (M.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
            (M.C_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
            (M.hA3 (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)))).obj ≅
        ((InvertibleSheaf.pullback ((yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).inv ≫
          (yTrueSubOpenμ M 𝔫 ⟨o, q⟩).ι)).obj ω_glob).obj)) :
    TrueCoverHodgeLinInput M 𝔫 where
  ω_glob := ω_glob
  lin_glob := lin_glob
  factorToAugOpen o q j := (yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).hom ≫ orbToAug o j
  factorToAugOpen_toNull o q j := by
    let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    rw [Category.assoc, horbToNull o j]
  factorHodgeIso o q j := by
    let : IsDomain M.OGlob := M.isDomain_OGlob
    let : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
    let : TauCeti.Ring.IsUniversallyJapanese M.OGlob := M.isUniversallyJapanese_OGlob
    apply LineBundleClass.mk_eq_mk_iff.mp
    have h0 := congrArg (LineBundleClass.pullback (yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).hom)
      (LineBundleClass.mk_eq_mk_iff.mpr (horbIso o q j))
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      ← Category.assoc (yTrueSubOpenIsoμ M 𝔫 ⟨o, q⟩).hom, Iso.hom_inv_id, Category.id_comp] at h0
    simpa only [LineBundleClass.pullback_mk] using h0

/-- Restricted base-change projection on component `(o, q)`:
`(levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).toScheme`. -/
def levelCoverTrueSubOpenProj (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).toScheme :=
  (levelCoverTrueOpenProj U 𝔫).resLE (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩)
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩) le_rfl

/-- Canonical `O_unr`-morphism from the base-changed component open `(o, q)` to
`unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)`. -/
def trueSubOpenToUnramified (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).toScheme ⟶
      unramifiedCurve U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) :=
  letI : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  let c₀ := orbitBaseClass 𝔫 o
  let c_j := orbitClass 𝔫 c₀ j.2
  let s_unr : (levelCoverTrue U 𝔫).Y' ⟶ Spec (.of U.S.OUnr) := (levelCoverTrue U 𝔫).sY'
  pullback.lift
    (levelCoverTrueSubOpenProj U 𝔫 o q ≫ H_lin.factorToAugOpen o q j)
    ((levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ s_unr)
    (by
      dsimp only [rmMinCompactAugBase]
      have hnull : H_lin.factorToAugOpen o q j ≫
          (augMinCompactOpen (U.G.X c_j) (U.G.C_aug c_j)).ι ≫
          rmMinCompactAugToNull (U.G.X c_j) (U.G.C_aug c_j) =
          (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫
            (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yOrbFactorμ U.G 𝔫 c₀ j :=
        H_lin.factorToAugOpen_toNull o q j
      have hfac_base : yOrbFactorμ U.G 𝔫 c₀ j ≫ (U.G.C0_aug c_j).scheme.hom =
          yOrbBaseμ U.G 𝔫 c₀ := by
        rw [yOrbFactorμ, yOrbFactorOfField, Category.assoc, Over.w]; rfl
      rw [Category.assoc, Category.assoc, reassoc_of% hnull, hfac_base,
        ← yTrueιμ_base U.G 𝔫 o q, ← Category.assoc (yOrbAbelianOpenμ U.G 𝔫 c₀).ι,
        ← Category.assoc (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom, yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩,
        ← Category.assoc]
      have hres : levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι ≫
            (yTrueAbelianOpenμ U.G 𝔫).ι =
          (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
            levelCoverTrueToGlobal U 𝔫 := by
        rw [← Category.assoc,
          show levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
            (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 from
            Scheme.Hom.resLE_comp_ι _ _,
          Category.assoc,
          show levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
            (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 from
            Scheme.Hom.resLE_comp_ι _ _]
      have hcond : levelCoverTrueToGlobal U 𝔫 ≫ yTrueBaseμ U.G 𝔫 = s_unr ≫ unramifiedBaseMap U :=
        pullback.condition
      rw [hres, Category.assoc, Category.assoc, hcond, Category.assoc])

/-- `trueSubOpenToUnramified` pulls back `unramifiedThetaLine` to the exact `j`-th projective
factor of `f_theta^* 𝒪(1)`. -/
theorem pullback_trueSubOpenToUnramified_thetaLine (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    LineBundleClass.pullback (trueSubOpenToUnramified U 𝔫 H_lin o q j)
        (LineBundleClass.mk (unramifiedThetaLine U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) =
      LineBundleClass.pullback
        (levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫
          (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫
          yOrbFactorμ U.G 𝔫 (orbitBaseClass 𝔫 o) j ≫
          ((U.G.C0_aug (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).proj ()).left ≫ Limits.prod.fst)
        (LineBundleClass.mk (projSpaceTwistingSheafOne
          (OrbitBaseFactorType U.G 𝔫 (orbitBaseClass 𝔫 o) j.2))) := by
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  dsimp only [unramifiedThetaLine, augMinCompactThetaLine]
  rw [← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  congr 1
  have hfst : trueSubOpenToUnramified U 𝔫 H_lin o q j ≫ unramifiedToOpen U c_j =
      levelCoverTrueSubOpenProj U 𝔫 o q ≫ H_lin.factorToAugOpen o q j :=
    pullback.lift_fst _ _ _
  rw [Category.assoc, Category.assoc, reassoc_of% hfst,
    reassoc_of% (H_lin.factorToAugOpen_toNull o q j)]

/-- `trueSubOpenToUnramified` pulls back `unramifiedHodgeLine` to the restriction of
`ω_unr := (levelCoverTrueOpenProj U 𝔫)^* H_lin.ω_glob` on component `(o, q)`. -/
theorem pullback_trueSubOpenToUnramified_hodgeLine (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫) :
    LineBundleClass.pullback (trueSubOpenToUnramified U 𝔫 H_lin o q j)
        (LineBundleClass.mk (unramifiedHodgeLine U (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))) =
      LineBundleClass.pullback (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
        (LineBundleClass.mk ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj
          H_lin.ω_glob)) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
  rw [← LineBundleClass.mk_eq_mk_iff.mpr (unramifiedHodgeLine_iso_pullback U c_j),
    ← LineBundleClass.pullback_mk (unramifiedToOpen U c_j), LineBundleClass.pullback_comp]
  have hfst : trueSubOpenToUnramified U 𝔫 H_lin o q j ≫ unramifiedToOpen U c_j =
      levelCoverTrueSubOpenProj U 𝔫 o q ≫ H_lin.factorToAugOpen o q j :=
    pullback.lift_fst _ _ _
  rw [hfst, ← LineBundleClass.pullback_comp, LineBundleClass.pullback_mk,
    LineBundleClass.mk_eq_mk_iff.mpr (H_lin.factorHodgeIso o q j),
    ← LineBundleClass.pullback_mk (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι,
    LineBundleClass.pullback_comp, ← LineBundleClass.pullback_mk (levelCoverTrueOpenProj U 𝔫),
    LineBundleClass.pullback_comp]
  congr 1
  exact Scheme.Hom.resLE_comp_ι _ _

/-- On component `(o, q)` of `levelCoverTrueAbelianOpen U 𝔫`, pulling back
`mvProjTwistingOne U.S.OUnr (MuNGlobalCoord U.G 𝔫)` along `f_theta` equals the
`(orbitSegreMult U.G 𝔫 o)`-th power of the product over `j` of
`(trueSubOpenToUnramified U 𝔫 H_lin o q j)^* [unramifiedThetaLine]`. -/
theorem pullback_levelCoverTrueSubOpen_f_theta (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (H_lin : TrueCoverHodgeLinInput U.G 𝔫) (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : Fintype (OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
    LineBundleClass.pullback
        ((levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
          (levelCoverTrue U 𝔫).f_theta)
        (LineBundleClass.mk (mvProjTwistingOne (levelCoverTrue U 𝔫).E.O'
          (levelCoverTrue U 𝔫).σ)) =
      (∏ j : OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫,
        LineBundleClass.pullback (trueSubOpenToUnramified U 𝔫 H_lin o q j)
          (LineBundleClass.mk (unramifiedThetaLine U (orbitClass 𝔫 c₀ j.2)))) ^
        orbitSegreMult U.G 𝔫 o := by
  let c₀ := orbitBaseClass 𝔫 o
  let : Fintype (OrbitG0 U.G 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have hf_theta : LineBundleClass.pullback (levelCoverTrue U 𝔫).f_theta
        (LineBundleClass.mk (mvProjTwistingOne (levelCoverTrue U 𝔫).E.O'
          (levelCoverTrue U 𝔫).σ)) =
      LineBundleClass.pullback (levelCoverTrueToGlobal U 𝔫 ≫ yTrueToProjμ U.G 𝔫)
        (LineBundleClass.mk (mvProjTwistingOne U.G.OGlob (MuNGlobalCoord U.G 𝔫))) :=
    pullback_levelCoverOfGlobalCover_f_theta_mvProjTwistingOne U 𝔫 (trueGlobalCoverμ U.G 𝔫)
  rw [← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp, hf_theta,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, Category.assoc]
  have hcomm : (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
        levelCoverTrueToGlobal U 𝔫 =
      levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom ≫
        (yOrbAbelianOpenμ U.G 𝔫 c₀).ι ≫ yTrueιμ U.G 𝔫 o q := by
    rw [yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩, ← Category.assoc (levelCoverTrueSubOpenProj U 𝔫 o q),
      show levelCoverTrueSubOpenProj U 𝔫 o q ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι =
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι ≫ levelCoverTrueOpenProj U 𝔫 from
        Scheme.Hom.resLE_comp_ι _ _,
      Category.assoc,
      show levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
        (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 from
        Scheme.Hom.resLE_comp_ι _ _]
  rw [reassoc_of% hcomm, yTrueιμ_toProj U.G 𝔫 o q,
    ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp, pullback_yOrbToGlobalProjμ_mvProjTwistingOne U.G 𝔫 o,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    ← LineBundleClass.pullbackHom_apply (yOrbAbelianOpenμ U.G 𝔫 c₀).ι, map_prod,
    ← LineBundleClass.pullbackHom_apply (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).hom, map_prod,
    ← LineBundleClass.pullbackHom_apply (levelCoverTrueSubOpenProj U 𝔫 o q), map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  exact (pullback_trueSubOpenToUnramified_thetaLine U 𝔫 H_lin o q j).symm

end TrueCoverDisjointOpenAndHodgeLin

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
