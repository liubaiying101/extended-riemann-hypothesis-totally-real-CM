module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompareAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaLift
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCoh
import Mathlib.Tactic.HaveI

/-!
# Fast Weight-1 Fiber Trivialization Identities at Standard `∞` (`StdHodgeCompareTriv`)

Defines `rmComplexFiberTriv` and proves `fiberTriv₁_of_lift_eq`, `rmComplexFiberTriv_eqToHom`,
`std_fiberTriv_lhs`, `std_fiberTriv_rhs`, and `std_dlog_at_triv` without introducing local `let`
bindings in headers or instantiating `transportUniformisation` on `mkTrueSetup`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section FiberTriv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

def rmComplexFiberTriv {P : PolarizationData F} {cl : NarrowClassGroup F}
    {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n}
    {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C) (τ : HilbertHalfSpace F) :
    (InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  let g := Module.finrank ℚ F
  letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU τ) ≪≫
    (hodgeLineComplexIso (X.u τ) (rmZeroSectionEq X τ) g (rmCardInfinitePlace F)).symm

private lemma fiberTriv₁_of_lift_eq (P : PolarizationData F) (cl : NarrowClassGroup F)
    {p0 : ℕ} {e : F} {he : IsOddPolChoice (P.t cl) p0 e} {n r : ℕ} {hn : Odd n}
    {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex (P.t cl) e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure (P.t cl) he hn hr hr1 i ιO}
    (X : RMConcreteFamily (P.t cl) he hn hr hr1 i ιO C)
    (Y : Scheme.{0}) [AlgebraicGeometry.IsIntegral Y] (U : Y.Opens) [Nonempty U]
    (sY : Y ⟶ Spec (.of ℂ)) (D : ComplexUniformisationData F Y U sY)
    (p_U : U.toScheme ⟶ X.U_ab.toScheme) (hp_η : ∀ τ, D.η τ ≫ p_U = X.ηU τ)
    {U' : Scheme.{0}} (ω : InvertibleSheaf U') (q : Y ⟶ U')
    (eω : (InvertibleSheaf.pullback (U.ι ≫ q)).obj ω ≅
      (InvertibleSheaf.pullback p_U).obj (rmHodgeLine X)) (τ : HilbertHalfSpace F) :
    (fiberTriv₁ ω (hodgePullbackFamily_of_lift P cl X Y U sY D p_U hp_η) q eω τ).hom =
      (InvertibleSheaf.pullbackComp (D.η τ) (U.ι ≫ q)).inv.app ω ≫
      (InvertibleSheaf.pullback (D.η τ)).map eω.hom ≫
      (InvertibleSheaf.pullbackComp (D.η τ) p_U).hom.app (rmHodgeLine X) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine X)) (hp_η τ)) ≫
      (rmComplexFiberTriv X τ).hom := by
  have htr := hodgeTriv_transport_eq X τ (hp_η τ)
    ((hodgePullbackFamily_of_lift P cl X Y U sY D p_U hp_η).h0 τ)
    ((hodgePullbackFamily_of_lift P cl X Y U sY D p_U hp_η).hg)
  exact congrArg (fun z ↦ _ ≫ _ ≫ _ ≫ z) htr

private lemma rmComplexFiberTriv_eqToHom (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    {W : Scheme.{0}} (η : Spec (.of ℂ) ⟶ W)
    (u₁ : W ⟶ ((mkTrueSetup P p 𝔫).G.X c₁).U_ab.toScheme)
    (u₂ : W ⟶ ((mkTrueSetup P p 𝔫).G.X c₂).U_ab.toScheme)
    (hu : u₁ ≫ eqToHom (congrArg (fun c' ↦ ((mkTrueSetup P p 𝔫).G.X c').U_ab.toScheme) hc) = u₂)
    (τ : HilbertHalfSpace F)
    (h₁ : η ≫ u₁ = ((mkTrueSetup P p 𝔫).G.X c₁).ηU τ)
    (h₂ : η ≫ u₂ = ((mkTrueSetup P p 𝔫).G.X c₂).ηU τ) :
    (InvertibleSheaf.pullback η).map (pullback_globalHodgeLine_eqToHom P p 𝔫 hc u₁).hom ≫
      (InvertibleSheaf.pullback η).map
        (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₂))) hu)) ≫
      (InvertibleSheaf.pullbackComp η u₂).hom.app (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₂)) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₂))) h₂) ≫
      (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X c₂) τ).hom =
    (InvertibleSheaf.pullbackComp η u₁).hom.app (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₁)) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₁))) h₁) ≫
      (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X c₁) τ).hom := by
  have aux : ∀ {S : Scheme.{0}} (L : InvertibleSheaf S) (v₁ v₂ : W ⟶ S) (hv : v₁ ≫ 𝟙 S = v₂)
      (e : (InvertibleSheaf.pullback v₁).obj L ⟶ (InvertibleSheaf.pullback (v₁ ≫ 𝟙 S)).obj L)
      (he : e = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (Category.comp_id v₁).symm))
      {w : Spec (.of ℂ) ⟶ S} (k₁ : η ≫ v₁ = w) (k₂ : η ≫ v₂ = w)
      (t : (InvertibleSheaf.pullback w).obj L ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))),
      (InvertibleSheaf.pullback η).map e ≫
        (InvertibleSheaf.pullback η).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hv)) ≫
        (InvertibleSheaf.pullbackComp η v₂).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) k₂) ≫ t =
      (InvertibleSheaf.pullbackComp η v₁).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) k₁) ≫ t := by
    intro S L v₁ v₂ hv e he w k₁ k₂ t
    have hv' : v₁ = v₂ := (Category.comp_id v₁).symm.trans hv
    subst hv'; subst he
    rw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp]
  subst hc
  have h := aux (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X c₁)) u₁ u₂ hu
    (pullback_globalHodgeLine_eqToHom P p 𝔫 rfl u₁).hom
    (by dsimp +instances only [pullback_globalHodgeLine_eqToHom, eqToIso, eqToHom_refl, rmHodgeLine])
    h₁ h₂ (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X c₁) τ).hom
  dsimp +instances only [rmHodgeLine, eqToHom_refl] at h ⊢
  with_reducible exact h

lemma std_fiberTriv_lhs (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (h1_u : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫
      (((famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) ≫
        orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)) =
      ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ) :
    (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (famUnres_trueSetup P p 𝔫 c)
        (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (trueCoverGluedHodgeSheaf P p 𝔫))
        ((congrArg ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ ·)
            (Category.assoc (famUnres_trueSetup P p 𝔫 c).U.ι
              (yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))
              ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
                (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)).symm).trans
          (Category.assoc _ _ _).symm)) ≫
      (InvertibleSheaf.pullbackComp
        ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))
        ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
          (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)).inv.app
        (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      (InvertibleSheaf.pullback
        ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))).map
        (eω_orb_trueSetup P p 𝔫 c).hom ≫
      (InvertibleSheaf.pullbackComp
        ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))
        (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c))).hom.app
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))))
        ((Category.assoc _ _ _).trans h1_u)) ≫
      (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ).hom := by
  have _ : Nonempty (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)).Opens) :=
    ⟨⟨yOrbComplexPtC (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)
      (orbitTwistedTau (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 (orbitIdxOfClass 𝔫 c))) specCPt, trivial⟩⟩
  have hlift := fiberTriv₁_of_lift_eq P c ((mkTrueSetup P p 𝔫).G.X c)
    (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) ⊤
    (yOrbComplexBase (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))
    (classUnifData P p 𝔫 c) (classPU P p 𝔫 c) (classUnifData_η_comp_pU P p 𝔫 c)
    (trueCoverGluedHodgeSheaf P p 𝔫) (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ
  have hp_eq : (((⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)).Opens).ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) ≫
        orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)) ≫
      eqToHom (congrArg (fun c' ↦ ((mkTrueSetup P p 𝔫).G.X c').U_ab.toScheme) (orbitClass_orbitIdx_orbitQ 𝔫 c)) =
      classPU P p 𝔫 c := (Category.assoc _ _ _).trans (Category.assoc _ _ _)
  have htail := rmComplexFiberTriv_eqToHom P p 𝔫 (orbitClass_orbitIdx_orbitQ 𝔫 c)
    ((classUnifData P p 𝔫 c).η τ) _ (classPU P p 𝔫 c) hp_eq τ h1_u (classUnifData_η_comp_pU P p 𝔫 c τ)
  have h_lhs := fiberTriv₁_lhs_aux ((classUnifData P p 𝔫 c).η τ)
    ((⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)).Opens).ι ≫
      q_glob_trueSetup P p 𝔫 c)
    ((⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)).Opens).ι ≫
      yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c))
    ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
      (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)
    (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c))
    (Category.assoc _ _ _).symm
    (trueCoverGluedHodgeSheaf P p 𝔫) (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
    (eω_orb_trueSetup P p 𝔫 c) _ _ _ h1_u
    (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ).hom htail
  refine hlift.trans ?_
  dsimp only [eω_glob_trueSetup, Iso.trans, Iso.symm, Iso.app, Functor.mapIso, eqToIso]
  exact h_lhs

lemma std_fiberTriv_rhs (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (η_τ : Spec (.of ℂ) ⟶ (stdThetaOpen P p 𝔫 c).toScheme)
    {u₀ : Spec (.of ℂ) ⟶ ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).U_ab.toScheme}
    (hη_pL : η_τ ≫ stdThetaToUab P p 𝔫 c = u₀)
    (t_q : (InvertibleSheaf.pullback u₀).obj (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :
    ((InvertibleSheaf.pullbackComp η_τ (stdThetaToTrueAb P p 𝔫 c)).symm.app (stdHodgeSheaf P p 𝔫) ≪≫
        (InvertibleSheaf.pullback η_τ).mapIso (stdHodgeIsoOnTheta P p 𝔫 c) ≪≫
        (InvertibleSheaf.pullbackComp η_τ (stdThetaToUab P p 𝔫 c)).app
          (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≪≫
        (eqToIso (congrArg (fun x ↦ (InvertibleSheaf.pullback x).obj
          (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))) hη_pL) ≪≫ t_q)).hom =
      (InvertibleSheaf.pullbackComp (η_τ ≫ stdThetaToTrueAb P p 𝔫 c)
        (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
          (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))).hom.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (trueCoverGluedHodgeSheaf P p 𝔫))
        ((Category.assoc η_τ (stdThetaToTrueAb P p 𝔫 c) _).trans
          ((congrArg (η_τ ≫ ·) (stdThetaToTrueAb_comp_proj P p 𝔫 c)).trans
            (Category.assoc η_τ (stdThetaToGlobAb P p 𝔫 c) _).symm))) ≫
      (InvertibleSheaf.pullbackComp (η_τ ≫ stdThetaToGlobAb P p 𝔫 c)
        ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
          (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)).inv.app
        (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      (InvertibleSheaf.pullback (η_τ ≫ stdThetaToGlobAb P p 𝔫 c)).map
        (eω_orb_trueSetup P p 𝔫 c).hom ≫
      (InvertibleSheaf.pullbackComp (η_τ ≫ stdThetaToGlobAb P p 𝔫 c)
        (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c))).hom.app
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))))
        ((Category.assoc η_τ (stdThetaToGlobAb P p 𝔫 c) _).trans
          ((congrArg (η_τ ≫ ·) (stdThetaToUab_eq P p 𝔫 c).symm).trans hη_pL))) ≫ t_q.hom := by
  have h_rhs := fiberTriv₁_rhs_aux η_τ (stdThetaToTrueAb P p 𝔫 c)
    (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
    (stdThetaToGlobAb P p 𝔫 c)
    ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
      (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)
    (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c))
    (stdThetaToUab P p 𝔫 c)
    (stdThetaToTrueAb_comp_proj P p 𝔫 c) (stdThetaToUab_eq P p 𝔫 c).symm
    (trueCoverGluedHodgeSheaf P p 𝔫) (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
    (eω_orb_trueSetup P p 𝔫 c) hη_pL t_q.hom
  dsimp only [stdHodgeIsoOnTheta, Iso.trans, Iso.symm, Iso.app, Functor.mapIso, eqToIso]
  exact h_rhs

lemma std_dlog_at_triv (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) :
    stdThetaZeroFn P p 𝔫 c τ ^ Module.finrank ℚ F *
        fromUnitSpecℂ ((rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ).hom.hom.app ⊤
          ((((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ).pullbackSectionsLE
            (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))).obj
            (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0) ⊤
            ((landsIn_iff_preimage_eq_top_gen _ _).mp
              (landsIn_rmThetaOpen_of_ne_zero (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) τ hθ)).ge
            (gluedLocalMinor ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0
              (stdVoronoiMinor (mkTrueSetup P p 𝔫) (stdClass 𝔫 c))))) =
      ((RMChartMinorCtx.rmCoordSign F : ℂ) * twoPiIPow F 1 *
        (rmThetaDualBasisMatrix (P.t (stdClass 𝔫 c))
          ((mkTrueSetup P p 𝔫).G.he (stdClass 𝔫 c))).det) * stdJacFn P p 𝔫 c τ := by
  have h := std_minor_dlog_gen (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) τ hθ
  dsimp only [stdThetaZeroFn, stdJacFn, rmComplexFiberTriv]
  with_reducible exact h

end FiberTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
