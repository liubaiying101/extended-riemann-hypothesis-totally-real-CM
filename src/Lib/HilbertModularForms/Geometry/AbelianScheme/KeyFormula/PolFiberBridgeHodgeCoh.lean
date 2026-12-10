module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeCohAux
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Exterior-Power Pullback Coherence for `hodgeLineToSheafExt`

Proves `hodgeLineToSheafExt_pullbackIso`, identifying the restriction isomorphism
`hodgeLinePullbackIso` with `pullbackExteriorPowerComparison` and `abelianHodgeSheaf` base change.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma ext_map_comp {S : Scheme.{0}} (g : ℕ) {M N P : S.Modules} (u : M ⟶ N) (v : N ⟶ P) :
    (SheafOfModules.exteriorPower S.sheaf g).map (u ≫ v) =
      (SheafOfModules.exteriorPower S.sheaf g).map u ≫
        (SheafOfModules.exteriorPower S.sheaf g).map v :=
  Functor.map_comp _ u v

private lemma ext_map_id {S : Scheme.{0}} (g : ℕ) (M : S.Modules) :
    (SheafOfModules.exteriorPower S.sheaf g).map (𝟙 M) = 𝟙 _ :=
  CategoryTheory.Functor.map_id _ M

private lemma hodgeLine_coh_step {S₁ S₂ B₁ B₂ : Scheme.{0}}
    (ρ : S₁ ⟶ S₂) (z₁ : S₂ ⟶ B₁) (z₂ : S₁ ⟶ B₂) (q_VU : B₂ ⟶ B₁)
    (hz : z₂ ≫ q_VU = ρ ≫ z₁) (Ω_U : B₁.Modules) (Ω_V : B₂.Modules)
    (α : (Scheme.Modules.pullback q_VU).obj Ω_U ⟶ Ω_V) (g : ℕ) :
    (Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullbackExteriorPowerComparison z₁ g).app Ω_U) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app ((Scheme.Modules.pullback z₁).obj Ω_U) ≫
        (SheafOfModules.exteriorPower S₁.sheaf g).map
          ((Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U ≫
            (Scheme.Modules.pullbackCongr hz.symm).hom.app Ω_U ≫
            (Scheme.Modules.pullbackComp z₂ q_VU).inv.app Ω_U ≫
            (Scheme.Modules.pullback z₂).map α) =
      (Scheme.Modules.pullbackComp ρ z₁).hom.app ((SheafOfModules.exteriorPower B₁.sheaf g).obj Ω_U) ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app ((SheafOfModules.exteriorPower B₁.sheaf g).obj Ω_U) ≫
        (Scheme.Modules.pullbackComp z₂ q_VU).inv.app ((SheafOfModules.exteriorPower B₁.sheaf g).obj Ω_U) ≫
        (Scheme.Modules.pullback z₂).map
          ((Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app Ω_U ≫
            (SheafOfModules.exteriorPower B₂.sheaf g).map α) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison z₂ g).app Ω_V := by
  have hcompL := (pullbackExteriorPowerComparison_comp_hom ρ z₁ g Ω_U).symm
  have hcongrL := (pullbackExteriorPowerComparison_congr hz.symm g Ω_U).symm
  have hcompR := pullbackExteriorPowerComparison_comp z₂ q_VU g Ω_U
  have hnatR := (Scheme.Modules.pullbackExteriorPowerComparison z₂ g).naturality α
  have hmap : (SheafOfModules.exteriorPower S₁.sheaf g).map
        ((Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U ≫
          (Scheme.Modules.pullbackCongr hz.symm).hom.app Ω_U ≫
          (Scheme.Modules.pullbackComp z₂ q_VU).inv.app Ω_U ≫
          (Scheme.Modules.pullback z₂).map α) =
      (SheafOfModules.exteriorPower S₁.sheaf g).map ((Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U) ≫
        (SheafOfModules.exteriorPower S₁.sheaf g).map ((Scheme.Modules.pullbackCongr hz.symm).hom.app Ω_U) ≫
        (SheafOfModules.exteriorPower S₁.sheaf g).map ((Scheme.Modules.pullbackComp z₂ q_VU).inv.app Ω_U) ≫
        (SheafOfModules.exteriorPower S₁.sheaf g).map ((Scheme.Modules.pullback z₂).map α) :=
    (ext_map_comp g _ _).trans
      (congrArg (_ ≫ ·) ((ext_map_comp g _ _).trans (congrArg (_ ≫ ·) (ext_map_comp g _ _))))
  have hmapR : (Scheme.Modules.pullback z₂).map
        ((Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app Ω_U ≫
          (SheafOfModules.exteriorPower B₂.sheaf g).map α) =
      (Scheme.Modules.pullback z₂).map ((Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app Ω_U) ≫
        (Scheme.Modules.pullback z₂).map ((SheafOfModules.exteriorPower B₂.sheaf g).map α) :=
    Functor.map_comp _ _ _
  have t0 := (congrArg ((Scheme.Modules.pullback ρ).map
      ((Scheme.Modules.pullbackExteriorPowerComparison z₁ g).app Ω_U) ≫
      (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app
        ((Scheme.Modules.pullback z₁).obj Ω_U) ≫ ·) hmap).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)
  have t1 := t0.trans ((congrArg (· ≫ _) hcompL).trans (Category.assoc _ _ _))
  have t2 := t1.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((congrArg (_ ≫ · ≫ _) hcongrL).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  have t3 := t2.trans ((congrArg (_ ≫ _ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((congrArg (_ ≫ _ ≫ · ≫ _) hcompR).trans
      (congrArg (_ ≫ _ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))
  refine t3.trans (congrArg (_ ≫ _ ≫ _ ≫ ·) ?_)
  refine (congrArg (_ ≫ ·) hnatR.symm).trans ?_
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hmapR.symm)

private lemma eqToHom_relativeDifferentials_algebra_congr {R R' : Type} [CommRing R]
    [CommRing R'] (a₁ a₂ : Algebra R R') (ha : a₁ = a₂)
    (X Y : Scheme.{0}) [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))] (g : Y ⟶ X)
    (H₁ : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ a₁))))
    (H₂ : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ a₂))))
    (M : X.Modules) (hm : M = @Scheme.relativeDifferentials R _ X _) :
    eqToHom (by rw [hm]) ≫
        (@relativeDifferentialsBaseChangeIso R R' _ _ a₁ X Y _ _ g H₁).hom =
      (Scheme.Modules.pullback g).map (eqToHom hm) ≫
        (@relativeDifferentialsBaseChangeIso R R' _ _ a₂ X Y _ _ g H₂).hom := by
  subst ha hm
  simp

private lemma eqToHom_det_assoc {𝒞 : Type*} [Category 𝒞]
    {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : 𝒞}
    (p0 : X₀ = X₁) (p1 : X₁ = X₂) (p2 : X₃ = X₄) (p3 : X₄ = X₅)
    (p4 : X₆ = X₇) (p5 : X₇ = X₆) (p6 : X₀ = X₂) (p7 : X₃ = X₅)
    (P : X₂ ⟶ X₃) (M : X₅ ⟶ X₆) (N : X₃ ⟶ X₆)
    (hM : eqToHom p7 ≫ M = N) :
    eqToHom p0 ≫ ((eqToHom p1 ≫ P ≫ eqToHom p2) ≫ (eqToHom p3 ≫ M ≫ eqToHom p4)) ≫ eqToHom p5 =
      eqToHom p6 ≫ P ≫ N := by
  subst p0 p1 p2 p3 p4
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hM ⊢
  rw [hM]

private lemma abelianTopDiff_coh_abs {X Y : Scheme.{0}} (q : Y ⟶ X) (g : ℕ)
    (E_X : FiniteLocallyFreeSheaf.FixedRank X g) (E_Y : FiniteLocallyFreeSheaf.FixedRank Y g)
    (Ω_X : X.Modules) (Ω_Y : Y.Modules)
    (hX : E_X.obj.obj = Ω_X) (hY : E_Y.obj.obj = Ω_Y)
    (α_fr : (FiniteLocallyFreeSheaf.FixedRank.pullback q).obj E_X ⟶ E_Y)
    (α_mod : (Scheme.Modules.pullback q).obj Ω_X ⟶ Ω_Y)
    (hα : eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj, hX]) ≫ α_fr.hom.hom =
      (Scheme.Modules.pullback q).map (eqToHom hX) ≫ α_mod ≫ eqToHom hY.symm) :
    let isoX : ((FiniteLocallyFreeSheaf.determinant X g).obj E_X).obj ≅
        (SheafOfModules.exteriorPower X.sheaf g).obj Ω_X :=
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E_X) ≪≫
        (SheafOfModules.exteriorPower X.sheaf g).mapIso (eqToIso hX)
    let isoY : ((FiniteLocallyFreeSheaf.determinant Y g).obj E_Y).obj ≅
        (SheafOfModules.exteriorPower Y.sheaf g).obj Ω_Y :=
      eqToIso (FiniteLocallyFreeSheaf.determinant_obj_obj E_Y) ≪≫
        (SheafOfModules.exteriorPower Y.sheaf g).mapIso (eqToIso hY)
    eqToHom (InvertibleSheaf.pullback_obj_obj q ((FiniteLocallyFreeSheaf.determinant X g).obj E_X)).symm ≫
        (((FiniteLocallyFreeSheaf.pullbackDeterminantIso q g).hom.app E_X).hom ≫
          ((FiniteLocallyFreeSheaf.determinant Y g).map α_fr).hom) ≫
        isoY.hom =
      (Scheme.Modules.pullback q).map isoX.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison q g).app Ω_X ≫
        (SheafOfModules.exteriorPower Y.sheaf g).map α_mod := by
  subst hX hY
  intro isoX isoY
  dsimp only [isoX, isoY, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom]
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp] at hα
  have hα_ext : (SheafOfModules.exteriorPower Y.sheaf g).map (eqToHom (by
        rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
          FiniteLocallyFreeSheaf.pullback_obj_obj]) ≫ α_fr.hom.hom) =
      (SheafOfModules.exteriorPower Y.sheaf g).map α_mod := congrArg _ hα
  erw [ext_map_comp, eqToHom_map] at hα_ext
  have hL : eqToHom (InvertibleSheaf.pullback_obj_obj q ((FiniteLocallyFreeSheaf.determinant X g).obj E_X)).symm ≫
        (((FiniteLocallyFreeSheaf.pullbackDeterminantIso q g).hom.app E_X).hom ≫
          ((FiniteLocallyFreeSheaf.determinant Y g).map α_fr).hom) ≫
        (eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj E_Y) ≫
          (SheafOfModules.exteriorPower Y.sheaf g).map (eqToHom rfl)) =
      (Scheme.Modules.pullback q).map (eqToHom (FiniteLocallyFreeSheaf.determinant_obj_obj E_X) ≫
          (SheafOfModules.exteriorPower X.sheaf g).map (eqToHom rfl)) ≫
        (Scheme.Modules.pullbackExteriorPowerComparison q g).app E_X.obj.obj ≫
        (SheafOfModules.exteriorPower Y.sheaf g).map α_mod := by
    erw [FiniteLocallyFreeSheaf.pullbackDeterminantIso_hom_app_hom,
      FiniteLocallyFreeSheaf.determinant_map_hom, eqToHom_refl,
      ext_map_id, ext_map_id, Category.comp_id, Category.comp_id, eqToHom_map]
    exact eqToHom_det_assoc (InvertibleSheaf.pullback_obj_obj q
        ((FiniteLocallyFreeSheaf.determinant X g).obj E_X)).symm
      _ _ _ _ _ _ _ _ _ _ hα_ext
  exact hL

private lemma abelianTopDiffMapIso_to_ext_spec {R R' : Type} [CommRing R] [CommRing R']
    (instAlg : Algebra R R') (ρ : Spec (.of R') ⟶ Spec (.of R))
    (hρ : ρ = Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ instAlg)))
    (A_U : AbelianScheme (Spec (.of R))) (A_V : AbelianScheme (Spec (.of R')))
    (q_VU : A_V.toScheme ⟶ A_U.toScheme) (g : ℕ)
    [SmoothOfRelativeDimension g A_U.toOver.hom]
    [SmoothOfRelativeDimension g A_V.toOver.hom]
    (H_qVU : IsPullback q_VU A_V.toOver.hom A_U.toOver.hom ρ) :
    let _ : Algebra R R' := instAlg
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : SmoothOfRelativeDimension g (A_U.toScheme ↘ Spec (.of R)) := ‹_›
    let _ : SmoothOfRelativeDimension g (A_V.toScheme ↘ Spec (.of R')) := ‹_›
    let H_qVU' : IsPullback q_VU (A_V.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ instAlg))) := hρ ▸ H_qVU
    eqToHom (InvertibleSheaf.pullback_obj_obj q_VU (abelianTopDiff R A_U g)).symm ≫
        (abelianTopDiffMapIso g ρ q_VU H_qVU).hom.hom ≫
        (abelianTopDiff_obj_iso R' A_V g).hom =
      (Scheme.Modules.pullback q_VU).map (abelianTopDiff_obj_iso R A_U g).hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app
          (A_U.toScheme.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower A_V.toScheme.sheaf g).map
          (relativeDifferentialsBaseChangeIso H_qVU').hom := by
  subst hρ
  let _ : Algebra R R' := instAlg
  let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
  let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
  let _ : SmoothOfRelativeDimension g (A_U.toScheme ↘ Spec (.of R)) := ‹_›
  let _ : SmoothOfRelativeDimension g (A_V.toScheme ↘ Spec (.of R')) := ‹_›
  let a_alg : Algebra R R' :=
    (Spec.preimage (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ instAlg)))).hom.toAlgebra
  have hpre : Spec.preimage (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ instAlg))) =
      CommRingCat.ofHom (@algebraMap R R' _ _ instAlg) :=
    Spec.preimage_map _
  have ha : a_alg = instAlg := by
    dsimp only [a_alg]
    rw [hpre]
    ext r s
    exact (@Algebra.smul_def R R' _ _ instAlg r s).symm
  have H_a : IsPullback q_VU (A_V.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (@algebraMap R R' _ _ a_alg))) := by
    rw [ha]; exact H_qVU
  have hα := eqToHom_relativeDifferentials_algebra_congr a_alg instAlg ha
    A_U.toScheme A_V.toScheme q_VU H_a H_qVU _
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A_U.toScheme g)
  have hfr : (fixedRankRelDiffIso a_alg A_U.toScheme A_V.toScheme g H_a).hom.hom.hom =
      eqToHom (by simp) ≫
        (@relativeDifferentialsBaseChangeIso R R' _ _ a_alg A_U.toScheme A_V.toScheme _ _
          q_VU H_a).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R' A_V.toScheme g).symm :=
    rfl
  have hα' : eqToHom (by rw [FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
        FiniteLocallyFreeSheaf.pullback_obj_obj,
        FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A_U.toScheme g]) ≫
      (fixedRankRelDiffIso a_alg A_U.toScheme A_V.toScheme g H_a).hom.hom.hom =
      (Scheme.Modules.pullback q_VU).map (eqToHom
        (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A_U.toScheme g)) ≫
        (@relativeDifferentialsBaseChangeIso R R' _ _ instAlg A_U.toScheme A_V.toScheme _ _
          q_VU H_qVU).hom ≫
        eqToHom (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R' A_V.toScheme g).symm := by
    rw [hfr, eqToHom_trans_assoc]
    exact (congrArg (· ≫ eqToHom _) hα).trans (Category.assoc _ _ _)
  have hc := abelianTopDiff_coh_abs q_VU g
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R A_U.toScheme g)
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials R' A_V.toScheme g)
    (A_U.toScheme.relativeDifferentials R) (A_V.toScheme.relativeDifferentials R')
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R A_U.toScheme g)
    (FiniteLocallyFreeSheaf.FixedRank.relativeDifferentials_obj_obj R' A_V.toScheme g)
    (fixedRankRelDiffIso a_alg A_U.toScheme A_V.toScheme g H_a).hom
    (@relativeDifferentialsBaseChangeIso R R' _ _ instAlg A_U.toScheme A_V.toScheme _ _
      q_VU H_qVU).hom hα'
  exact hc

private lemma abelianTopDiffMapIso_to_ext {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let ρ := affineRestrictSpec U V hVU
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let q_VU := affineBaseChangeLift A hVU
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
    let _ : SmoothOfRelativeDimension g A_V.toOver.hom := smooth_baseChange A g V.2.fromSpec
    let H_qVU : IsPullback q_VU A_V.toOver.hom A_U.toOver.hom ρ :=
      isPullback_affineBaseChangeLift A hVU
    let H_qVU' : IsPullback q_VU (A_V.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R R'))) := H_qVU
    eqToHom (InvertibleSheaf.pullback_obj_obj q_VU (abelianTopDiff R A_U g)).symm ≫
        (abelianTopDiffMapIso g ρ q_VU H_qVU).hom.hom ≫
        (abelianTopDiff_obj_iso R' A_V g).hom =
      (Scheme.Modules.pullback q_VU).map (abelianTopDiff_obj_iso R A_U g).hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app
          (A_U.toScheme.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower A_V.toScheme.sheaf g).map
          (relativeDifferentialsBaseChangeIso H_qVU').hom := by
  intro R R' instAlg ρ A_U A_V q_VU _ _ _ _ H_qVU H_qVU'
  exact abelianTopDiffMapIso_to_ext_spec instAlg ρ rfl A_U A_V q_VU g H_qVU

private lemma hodgeLine_ext_coh_abs {S₁ S₂ B₁ B₂ : Scheme.{0}}
    (ρ : S₁ ⟶ S₂) (z₁ : S₂ ⟶ B₁) (z₂ : S₁ ⟶ B₂) (q_VU : B₂ ⟶ B₁)
    (hz : z₂ ≫ q_VU = ρ ≫ z₁) (g : ℕ)
    (Ω_U : B₁.Modules) (Ω_V : B₂.Modules) (T_U : B₁.Modules) (T_V : B₂.Modules)
    (L_U : S₂.Modules) (L_V : S₁.Modules)
    (hLU : L_U = (Scheme.Modules.pullback z₁).obj T_U)
    (hLV : L_V = (Scheme.Modules.pullback z₂).obj T_V)
    (isoT_U : T_U ≅ (SheafOfModules.exteriorPower B₁.sheaf g).obj Ω_U)
    (isoT_V : T_V ≅ (SheafOfModules.exteriorPower B₂.sheaf g).obj Ω_V)
    (α_top : (Scheme.Modules.pullback q_VU).obj T_U ⟶ T_V)
    (α_rel : (Scheme.Modules.pullback q_VU).obj Ω_U ⟶ Ω_V)
    (htop : α_top ≫ isoT_V.hom =
      (Scheme.Modules.pullback q_VU).map isoT_U.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison q_VU g).app Ω_U ≫
        (SheafOfModules.exteriorPower B₂.sheaf g).map α_rel) :
    let toExtU : L_U ⟶ (SheafOfModules.exteriorPower S₂.sheaf g).obj ((Scheme.Modules.pullback z₁).obj Ω_U) :=
      eqToHom hLU ≫ (Scheme.Modules.pullback z₁).map isoT_U.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison z₁ g).app Ω_U
    let toExtV : L_V ⟶ (SheafOfModules.exteriorPower S₁.sheaf g).obj ((Scheme.Modules.pullback z₂).obj Ω_V) :=
      eqToHom hLV ≫ (Scheme.Modules.pullback z₂).map isoT_V.hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison z₂ g).app Ω_V
    (Scheme.Modules.pullback ρ).map toExtU ≫
        (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app ((Scheme.Modules.pullback z₁).obj Ω_U) ≫
        (SheafOfModules.exteriorPower S₁.sheaf g).map
          ((Scheme.Modules.pullbackComp ρ z₁).hom.app Ω_U ≫
            (Scheme.Modules.pullbackCongr hz.symm).hom.app Ω_U ≫
            (Scheme.Modules.pullbackComp z₂ q_VU).inv.app Ω_U ≫
            (Scheme.Modules.pullback z₂).map α_rel) =
      (Scheme.Modules.pullback ρ).map (eqToHom hLU) ≫
        (Scheme.Modules.pullbackComp ρ z₁).hom.app T_U ≫
        (Scheme.Modules.pullbackCongr hz.symm).hom.app T_U ≫
        (Scheme.Modules.pullbackComp z₂ q_VU).inv.app T_U ≫
        (Scheme.Modules.pullback z₂).map α_top ≫
        eqToHom hLV.symm ≫ toExtV := by
  subst hLU hLV
  intro toExtU toExtV
  dsimp only [toExtU, toExtV]
  repeat erw [eqToHom_refl]
  erw [CategoryTheory.Functor.map_id]
  repeat erw [Category.id_comp]
  erw [Functor.map_comp, Category.assoc, hodgeLine_coh_step ρ z₁ z₂ q_VU hz Ω_U Ω_V α_rel g]
  have hn1 := (Scheme.Modules.pullbackComp ρ z₁).hom.naturality isoT_U.hom
  have hn2 := (Scheme.Modules.pullbackCongr hz.symm).hom.naturality isoT_U.hom
  have hn3 := (Scheme.Modules.pullbackComp z₂ q_VU).inv.naturality isoT_U.hom
  erw [← Category.assoc ((Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullback z₁).map _)),
    hn1, Category.assoc, reassoc_of% hn2, reassoc_of% hn3,
    ← Functor.map_comp_assoc (Scheme.Modules.pullback z₂), ← htop,
    Functor.map_comp, Category.assoc]

lemma hodgeLineToSheafExt_pullbackIso {S : Scheme.{0}} (A : AbelianScheme S)
    {U V : S.affineOpens} (hVU : V.1 ≤ U.1) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let ρ := affineRestrictSpec U V hVU
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let A_UV := A_U.baseChange (resSpecMap hVU)
    let e := resAbelianIso A hVU
    let q_VU := affineBaseChangeLift A hVU
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : A_UV.toScheme.Over (Spec (.of R')) := ⟨A_UV.toOver.hom⟩
    let _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
    let _ : SmoothOfRelativeDimension g A_V.toOver.hom := smooth_baseChange A g V.2.fromSpec
    have hsnd := abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    have hzero := abelianBaseChangeIso_zeroSection A U.2.fromSpec V.2.fromSpec (resSpecMap hVU)
      (affineRestrictSpec_fromSpec U V hVU) q_VU
      (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
    (Scheme.Modules.pullback ρ).map (hodgeLineToSheafExt R A_U g).hom ≫
        (Scheme.Modules.pullbackExteriorPowerComparison ρ g).app (abelianHodgeSheaf R A_U) ≫
        (SheafOfModules.exteriorPower (Spec (.of R')).sheaf g).map
          ((abelianHodgeSheafBaseChangeIso R R' A_U).hom ≫
            (abelianHodgeSheafIsoOverId R' e hsnd hzero).hom) =
      eqToHom (InvertibleSheaf.pullback_obj_obj ρ (affineHodgeLine A g U)) ≫
        (hodgeLinePullbackIso A g U.2.fromSpec V.2.fromSpec ρ
          (affineRestrictSpec_fromSpec U V hVU)).hom.hom ≫
        (hodgeLineToSheafExt R' A_V g).hom := by
  intro R R' _ ρ A_U A_V A_UV e q_VU _ _ _ _ _ hsnd hzero
  have hab := abelianHodgeSheaf_baseChange_overId_eq A hVU
  dsimp only at hab
  erw [hab]
  let _ : A_V.toScheme.Over (Spec (.of R)) := ⟨A_V.toOver.hom ≫ ρ⟩
  let _ : q_VU.IsOver (Spec (.of R)) := ⟨affineBaseChangeLift_snd A hVU⟩
  have hz_qVU : A_V.zeroSection ≫ q_VU = ρ ≫ A_U.zeroSection :=
    zeroSection_baseChangeLift A U.2.fromSpec V.2.fromSpec ρ (affineRestrictSpec_fromSpec U V hVU)
  let H_qVU : IsPullback q_VU (A_V.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    isPullback_affineBaseChangeLift A hVU
  have htop := abelianTopDiffMapIso_to_ext A hVU g
  dsimp only at htop
  rw [← Category.assoc] at htop
  have hqlift : baseChangeLift A U.2.fromSpec V.2.fromSpec ρ
      (affineRestrictSpec_fromSpec U V hVU) = q_VU := rfl
  have hcoh := hodgeLine_ext_coh_abs ρ A_U.zeroSection A_V.zeroSection q_VU hz_qVU g
    (A_U.toScheme.relativeDifferentials R) (A_V.toScheme.relativeDifferentials R')
    (abelianTopDiff R A_U g).obj (abelianTopDiff R' A_V g).obj
    (affineHodgeLine A g U).obj (affineHodgeLine A g V).obj
    (hodgeLine_obj R A_U g) (hodgeLine_obj R' A_V g)
    (abelianTopDiff_obj_iso R A_U g) (abelianTopDiff_obj_iso R' A_V g)
    (eqToHom (InvertibleSheaf.pullback_obj_obj q_VU (abelianTopDiff R A_U g)).symm ≫
      (abelianTopDiffMapIso g ρ q_VU H_qVU).hom.hom)
    (relativeDifferentialsBaseChangeIso H_qVU).hom htop
  have hmap_eq : (hodgeLinePullbackIso A g U.2.fromSpec V.2.fromSpec ρ
        (affineRestrictSpec_fromSpec U V hVU)).hom.hom =
      (hodgeLineMapIso g ρ q_VU H_qVU hz_qVU).hom.hom :=
    congrArg (fun x ↦ x.hom.hom) (hodgeLineMapIso_congr g hqlift _ H_qVU _ hz_qVU)
  refine hcoh.trans ?_
  dsimp only [hodgeLinePullbackIso] at hmap_eq ⊢
  erw [hmap_eq, hodgeLineMapIso_hom_hom]
  dsimp only [hodgeLineToSheafExt, affineHodgeLine, Iso.trans_hom, eqToIso.hom,
    Functor.mapIso_hom, asIso_hom]
  erw [← Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
