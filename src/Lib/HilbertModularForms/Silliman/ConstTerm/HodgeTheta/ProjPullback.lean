module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FullCover.FullCoverHodgeTheta
public import Lib.HilbertModularForms.Silliman.ConstTerm.MuNExactCoverGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullback
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormBundlePullbackBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueGlobal
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.TrueLevelCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbPoint
import Mathlib.Tactic.HaveI

/-!
# Projective Twisting-Sheaf Pullbacks for `levelCoverTrue`

Decomposes the pullback of `mvProjTwistingOne _ _` across:
1. `projMvPolyBaseChangeIso` (`O_glob → O_unr` base change of projective space);
2. `(mkS7LevelCoverInputOfGlobalCover U 𝔫 C).f_theta`;
3. `segreDiagPow R σ d` (`d`-fold Segre diagonal);
4. `orbitBaseFactorProj`, `orbitBaseProjMap`, and `yOrbToGlobalProjμ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] MvPolynomial.gradedAlgebra

section ProjectiveTwistingPullbacks

/-- `projMvPolyBaseChangeIso O R' T` pulls back `mvProjTwistingOne R' T` to
`(pullback.fst _ _)^* [mvProjTwistingOne O T]`. -/
theorem pullback_projMvPolyBaseChangeIso_mvProjTwistingOne (O R' T : Type) [CommRing O]
    [CommRing R'] [Algebra O R'] :
    LineBundleClass.pullback (projMvPolyBaseChangeIso O R' T).hom
        (LineBundleClass.mk (mvProjTwistingOne R' T)) =
      LineBundleClass.pullback
        (pullback.fst (Proj.toSpecCoeff (homogeneousSubmodule T O))
          (Spec.map (CommRingCat.ofHom (algebraMap O R'))))
        (LineBundleClass.mk (mvProjTwistingOne O T)) := by
  rw [mvProjTwistingOne_eq_projSpacePullback R' T, mvProjTwistingOne_eq_projSpacePullback O T,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp, LineBundleClass.pullback_comp]
  congr 1
  dsimp only [projMvPolyBaseChangeIso, Iso.trans_hom, projSpaceProdSpecBaseChangeIso]
  rw [Category.assoc, Category.assoc, ← Category.assoc (projSpaceProdSpecIsoProjMvPoly R' T).hom,
    Iso.hom_inv_id, Category.id_comp, Limits.prod.lift_fst,
    ← Category.assoc _ (pullback.fst _ _), pullback.lift_fst, Category.assoc]

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- On `mkS7LevelCoverInputOfGlobalCover U 𝔫 C`, pulling back `mvProjTwistingOne U.S.OUnr C.σ`
along `f_theta` equals pulling back `mvProjTwistingOne U.G.OGlob C.σ` along
`pullback.fst C.sY' gUnr ≫ C.f_theta`. -/
theorem pullback_levelCoverOfGlobalCover_f_theta_mvProjTwistingOne
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (C : MuNGlobalCover U.G 𝔫) :
    letI : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
    LineBundleClass.pullback (mkS7LevelCoverInputOfGlobalCover U 𝔫 C).f_theta
        (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr C.σ)) =
      LineBundleClass.pullback
        (pullback.fst C.sY' (Spec.map (CommRingCat.ofHom (algebraMap U.G.OGlob U.S.OUnr))) ≫
          C.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne U.G.OGlob C.σ)) := by
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  change LineBundleClass.pullback
      (pullback.map C.sY' _ (Proj.toSpecCoeff (homogeneousSubmodule C.σ U.G.OGlob)) _
          C.f_theta (𝟙 _) (𝟙 _) _ _ ≫
        (projMvPolyBaseChangeIso U.G.OGlob U.S.OUnr C.σ).hom)
      (LineBundleClass.mk (mvProjTwistingOne U.S.OUnr C.σ)) = _
  rw [← LineBundleClass.pullback_comp, pullback_projMvPolyBaseChangeIso_mvProjTwistingOne,
    LineBundleClass.pullback_comp, pullback.lift_fst]

/-- The `d`-fold Segre diagonal `segreDiagPow R σ d` pulls back `𝒪(1)` to `𝒪(1)^d`. -/
theorem pullback_segreDiagPow_mvProjTwistingOne (R σ : Type) [CommRing R] (d : ℕ) :
    LineBundleClass.pullback (segreDiagPow R σ d)
        (LineBundleClass.mk (mvProjTwistingOne R (Fin d → σ))) =
      LineBundleClass.mk (mvProjTwistingOne R σ) ^ d := by
  dsimp only [segreDiagPow]
  rw [← LineBundleClass.pullback_comp, pullback_piSegre_mvProjTwistingOne R (Fin d) σ,
    ← LineBundleClass.pullbackHom_apply, map_prod]
  simp only [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  have hterm : ∀ i : Fin d,
      LineBundleClass.pullback
        ((Pi.lift (fun _ : Fin d ↦
            𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)))) :
          Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)) ⟶ piProj R (Fin d) σ).left ≫
          (Pi.π (fun _ : Fin d ↦ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R))) i).left)
        (LineBundleClass.mk (mvProjTwistingOne R σ)) =
      LineBundleClass.mk (mvProjTwistingOne R σ) := fun i ↦ by
    have hπ : (Pi.lift (fun _ : Fin d ↦
          𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)))) :
        Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)) ⟶ piProj R (Fin d) σ).left ≫
        (Pi.π (fun _ : Fin d ↦ Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R))) i).left =
        𝟙 _ := by
      change (Pi.lift (fun _ : Fin d ↦
        𝟙 (Over.mk (Proj.toSpecCoeff (homogeneousSubmodule σ R)))) ≫ Pi.π _ i).left = _
      simp
    rw [hπ, LineBundleClass.pullback_id]
  simp only [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Each factor immersion `orbitBaseFactorProj M 𝔫 c₀ j` pulls back `𝒪(1)` to the theta-null
twisting line `((M.C0_aug c_j).proj () ≫ prod.fst)^* 𝒪(1)`. -/
theorem pullback_orbitBaseFactorProj_mvProjTwistingOne (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    LineBundleClass.pullback (orbitBaseFactorProj M 𝔫 c₀ j).left
        (LineBundleClass.mk (mvProjTwistingOne M.OGlob (OrbitBaseFactorCoord M 𝔫 c₀))) =
      LineBundleClass.pullback
        (((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫ Limits.prod.fst)
        (LineBundleClass.mk (projSpaceTwistingSheafOne (OrbitBaseFactorType M 𝔫 c₀ j.2))) := by
  let : DecidableEq (OrbitQ 𝔫) := Classical.decEq _
  change LineBundleClass.pullback
      (((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫
        (projSpaceProdSpecIsoProjMvPoly M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2)).hom ≫
        projSigmaCoordIncl M.OGlob (OrbitBaseFactorType M 𝔫 c₀) j.2)
      (LineBundleClass.mk (mvProjTwistingOne M.OGlob (OrbitBaseFactorCoord M 𝔫 c₀))) = _
  rw [← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    pullback_projSigmaCoordIncl_mvProjTwistingOne,
    mvProjTwistingOne_eq_projSpacePullback M.OGlob (OrbitBaseFactorType M 𝔫 c₀ j.2),
    ← LineBundleClass.pullback_mk, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
    Category.assoc, ← Category.assoc (projSpaceProdSpecIsoProjMvPoly _ _).hom, Iso.hom_inv_id,
    Category.id_comp]

/-- `orbitBaseProjMap M 𝔫 c₀` pulls back `𝒪(1)` to the product over `j` of the factor
theta-null twisting lines. -/
theorem pullback_orbitBaseProjMap_mvProjTwistingOne (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F) :
    letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
    LineBundleClass.pullback (orbitBaseProjMap M 𝔫 c₀)
        (LineBundleClass.mk (mvProjTwistingOne M.OGlob (OrbitBaseSegreCoord M 𝔫 c₀))) =
      ∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        LineBundleClass.pullback
          (((orbitBaseClosure M 𝔫 c₀).proj j).left ≫
            ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫ Limits.prod.fst)
          (LineBundleClass.mk (projSpaceTwistingSheafOne (OrbitBaseFactorType M 𝔫 c₀ j.2))) := by
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  dsimp only [orbitBaseProjMap]
  rw [← LineBundleClass.pullback_comp,
    pullback_piSegre_mvProjTwistingOne M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
      (OrbitBaseFactorCoord M 𝔫 c₀),
    ← LineBundleClass.pullbackHom_apply, map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  have hπ : (Pi.lift (fun k ↦ (orbitBaseClosure M 𝔫 c₀).proj k ≫ orbitBaseFactorProj M 𝔫 c₀ k) :
        (orbitBaseClosure M 𝔫 c₀).scheme ⟶
          piProj M.OGlob (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (OrbitBaseFactorCoord M 𝔫 c₀)).left ≫
      (Pi.π (fun _ : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫 ↦
        Over.mk (Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseFactorCoord M 𝔫 c₀) M.OGlob)))
        j).left =
      ((orbitBaseClosure M 𝔫 c₀).proj j).left ≫ (orbitBaseFactorProj M 𝔫 c₀ j).left := by
    change (Pi.lift (fun k ↦ (orbitBaseClosure M 𝔫 c₀).proj k ≫ orbitBaseFactorProj M 𝔫 c₀ k) ≫
      Pi.π _ j).left = _
    simp
  rw [hπ, ← LineBundleClass.pullback_comp, pullback_orbitBaseFactorProj_mvProjTwistingOne,
    LineBundleClass.pullback_comp]

/-- On `yOrbμ M 𝔫 (orbitBaseClass 𝔫 o)`, `(yOrbToGlobalProjμ M 𝔫 o)^* [𝒪(1)]` is the
`(orbitSegreMult M 𝔫 o)`-th power of the product over `j` of the factor theta-null lines. -/
theorem pullback_yOrbToGlobalProjμ_mvProjTwistingOne (M : S7CommonGlobalModels P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) :
    let c₀ := orbitBaseClass 𝔫 o
    letI : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
    LineBundleClass.pullback (yOrbToGlobalProjμ M 𝔫 o)
        (LineBundleClass.mk (mvProjTwistingOne M.OGlob (MuNGlobalCoord M 𝔫))) =
      (∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫,
        LineBundleClass.pullback
          (yOrbFactorμ M 𝔫 c₀ j ≫
            ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).proj ()).left ≫ Limits.prod.fst)
          (LineBundleClass.mk (projSpaceTwistingSheafOne (OrbitBaseFactorType M 𝔫 c₀ j.2)))) ^
        orbitSegreMult M 𝔫 o := by
  let c₀ := orbitBaseClass 𝔫 o
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let : DecidableEq (OrbitIndex 𝔫) := Classical.decEq _
  dsimp only [yOrbToGlobalProjμ, yOrbToGlobalProjOfField, yOrbToProjOfField]
  rw [← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_comp,
    ← LineBundleClass.pullback_comp,
    pullback_projSigmaCoordIncl_mvProjTwistingOne,
    pullback_segreDiagPow_mvProjTwistingOne,
    LineBundleClass.pullback_pow, LineBundleClass.pullback_pow,
    pullback_orbitBaseProjMap_mvProjTwistingOne,
    ← LineBundleClass.pullbackHom_apply, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [LineBundleClass.pullbackHom_apply, LineBundleClass.pullback_comp]
  rfl

end ProjectiveTwistingPullbacks

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
