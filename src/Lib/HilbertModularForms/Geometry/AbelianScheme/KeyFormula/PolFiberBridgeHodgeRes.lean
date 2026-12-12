module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.OpenImmersionCech
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeMap
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeCoh
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeExtRing
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeHodgeChern
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Lemma

/-!
# Affine-Open Restriction Compatibility of `polLieChern`

Proves `polLieChern_affine_res`: restriction compatibility of `polLieChern` on affine opens
`V ≤ U` along `affineBaseChangeLift A hVU`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section AffineRes

variable {S : Scheme.{0}} (A : AbelianScheme S) {U V : S.affineOpens} (hVU : V.1 ≤ U.1)

private lemma cohomologyPullback_comp_eq_open {W Y X : Scheme.{0}}
    (q : W ⟶ Y) (p : Y ⟶ X) (r : W ⟶ X) (hq : q ≫ p = r)
    [IsOpenImmersion q] [IsOpenImmersion p] [IsOpenImmersion r]
    (M : X.Modules) (n : ℕ) (x : Cohomology M n) :
    cohomologyMap (((Scheme.Modules.pullbackComp q p).app M ≪≫
        (Scheme.Modules.pullbackCongr hq).app M).hom) n
        (q.cohomologyPullback ((Scheme.Modules.pullback p).obj M) n (p.cohomologyPullback M n x)) =
      r.cohomologyPullback M n x := by
  let c := (Scheme.Modules.cohomologyOnTopIso M n).inv x
  have hc : (Scheme.Modules.cohomologyOnTopIso M n).hom c = x := Iso.inv_hom_id_apply _ _
  have h1 := cohomologyOnPullback_comp_eq q p r hq M n (le_refl (⊤ : X.Opens))
    p.preimage_top.ge r.preimage_top.ge c
  have hp : p.cohomologyPullback M n x =
      (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p).obj M) n).hom
        (cohomologyOnRes _ n p.preimage_top.ge (p.cohomologyOnPullback M n ⊤ c)) := by
    have h0 := p.cohomologyOnTopIso_hom_cohomologyOnPullback M n c
    rw [hc] at h0
    have hres : (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p).obj M) n).hom
          (cohomologyOnRes _ n p.preimage_top.ge (p.cohomologyOnPullback M n ⊤ c)) =
        (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback p).obj M) n).hom
          (p.cohomologyOnPullback M n ⊤ c) := by
      exact congrArg (Scheme.Modules.cohomologyOnTopIso _ n).hom
        (ConcreteCategory.congr_hom (Scheme.Modules.cohomologyOnRes_refl _ n ⊤) _)
    exact h0.symm.trans hres.symm
  have hr : r.cohomologyPullback M n x =
      (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback r).obj M) n).hom
        (cohomologyOnRes _ n r.preimage_top.ge
          (r.cohomologyOnPullback M n ⊤ (cohomologyOnRes M n le_rfl c))) := by
    have h0 := r.cohomologyOnTopIso_hom_cohomologyOnPullback M n c
    rw [hc] at h0
    have h0' : (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback r).obj M) n).hom
          (r.cohomologyOnPullback M n ⊤ c) =
        (Scheme.Modules.cohomologyOnTopIso ((Scheme.Modules.pullback r).obj M) n).hom
          (cohomologyOnRes _ n r.preimage_top.ge
            (r.cohomologyOnPullback M n ⊤ (cohomologyOnRes M n le_rfl c))) := by
      exact congrArg (Scheme.Modules.cohomologyOnTopIso _ n).hom
        ((ConcreteCategory.congr_hom (Scheme.Modules.cohomologyOnRes_refl _ n ⊤) _).trans
          (congrArg (r.cohomologyOnPullback M n ⊤)
            (ConcreteCategory.congr_hom (Scheme.Modules.cohomologyOnRes_refl M n ⊤) c))).symm
    exact h0.symm.trans h0'
  rw [hp, hr]
  exact h1

private lemma exposedCechPullbackHom_comp_affine
    (x : Cohomology (SheafOfModules.unit (A.baseChange U.2.fromSpec).toScheme.ringCatSheaf) 1) :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let f_VU := resSpecMap hVU
    let A_UV := A_U.baseChange f_VU
    let gpb : A_UV.toScheme ⟶ A_U.toScheme := pullback.fst A_U.toOver.hom f_VU
    let e := resAbelianIso A hVU
    let q_VU := affineBaseChangeLift A hVU
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_UV.toScheme.Over (Spec (.of R)) := ⟨A_UV.toOver.hom ≫ f_VU⟩
    let _ : A_UV.toScheme.Over (Spec (.of R')) := ⟨A_UV.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R)) := ⟨A_V.toOver.hom ≫ f_VU⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : gpb.IsOver (Spec (.of R)) := ⟨pullback.condition⟩
    let _ : e.hom.IsOver (Spec (.of R')) := ⟨abelianBaseChangeIso_hom_snd A _ _ _ _ _ _ _⟩
    let _ : q_VU.IsOver (Spec (.of R)) := ⟨affineBaseChangeLift_snd A hVU⟩
    let _ : CompactSpace A_U.toScheme := QuasiCompact.compactSpace_of_compactSpace A_U.toOver.hom
    let _ : CompactSpace A_UV.toScheme := QuasiCompact.compactSpace_of_compactSpace A_UV.toOver.hom
    let _ : CompactSpace A_V.toScheme := QuasiCompact.compactSpace_of_compactSpace A_V.toOver.hom
    let _ : IsSeparated (A_U.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A_U.toOver.hom)
    let _ : IsSeparated (A_UV.toScheme ↘ Spec (.of R)) := by
      change IsSeparated (A_UV.toOver.hom ≫ f_VU); infer_instance
    let _ : IsSeparated (A_UV.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A_UV.toOver.hom)
    let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R)) := by
      change IsSeparated (A_V.toOver.hom ≫ f_VU); infer_instance
    let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A_V.toOver.hom)
    let _ : IsAffineHom gpb := MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback A_U.toOver.hom f_VU).flip inferInstance
    let _ : IsAffineHom e.hom := inferInstance
    let _ : IsAffineHom q_VU := isAffineHom_affineBaseChangeLift A hVU
    exposedCechPullbackHom R q_VU 1 x =
      exposedCechPullbackHom R' e.hom 1 (exposedCechPullbackHom R gpb 1 x) := by
  intro R R' _ A_U A_V f_VU A_UV gpb e q_VU _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  have : IsOpenImmersion V.2.fromSpec := V.2.isOpenImmersion_fromSpec
  have hf_open : IsOpenImmersion f_VU := by
    have hc : f_VU ≫ U.2.fromSpec = V.2.fromSpec := affineRestrictSpec_fromSpec U V hVU
    exact @IsOpenImmersion.of_comp _ _ _ f_VU U.2.fromSpec _ (by rw [hc]; infer_instance)
  have : IsOpenImmersion gpb :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback A_U.toOver.hom f_VU).flip hf_open
  have : IsOpenImmersion e.hom := inferInstance
  have : IsOpenImmersion q_VU := isOpenImmersion_affineBaseChangeLift A hVU
  rw [← openImmersion_cohomologyPullback_eq_exposedCechPullbackHom R q_VU 1,
    ← openImmersion_cohomologyPullback_eq_exposedCechPullbackHom R' e.hom 1,
    ← openImmersion_cohomologyPullback_eq_exposedCechPullbackHom R gpb 1]
  have hfst : e.hom ≫ gpb = q_VU := abelianBaseChangeIso_hom_fst A _ _ _ _ _ _ _
  have hcomp := cohomologyPullback_comp_eq_open e.hom gpb q_VU hfst
    (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1 x
  have hunit := pullbackObjUnitIso_comp_congr e.hom gpb q_VU hfst
  have h1 := congrArg (cohomologyMap (Scheme.Modules.pullbackObjUnitIso q_VU).hom 1) hcomp
  have hL := (cohomologyMap_comp_apply
    ((Scheme.Modules.pullbackComp e.hom gpb).hom.app (SheafOfModules.unit A_U.toScheme.ringCatSheaf) ≫
      (Scheme.Modules.pullbackCongr hfst).hom.app
        (SheafOfModules.unit A_U.toScheme.ringCatSheaf))
    (Scheme.Modules.pullbackObjUnitIso q_VU).hom 1 _).trans h1
  have hunit_eq : cohomologyMap
        (((Scheme.Modules.pullbackComp e.hom gpb).hom.app (SheafOfModules.unit A_U.toScheme.ringCatSheaf) ≫
            (Scheme.Modules.pullbackCongr hfst).hom.app
              (SheafOfModules.unit A_U.toScheme.ringCatSheaf)) ≫
          (Scheme.Modules.pullbackObjUnitIso q_VU).hom) 1
        (e.hom.cohomologyPullback _ 1 (gpb.cohomologyPullback _ 1 x)) =
      cohomologyMap ((Scheme.Modules.pullback e.hom).map (Scheme.Modules.pullbackObjUnitIso gpb).hom ≫
          (Scheme.Modules.pullbackObjUnitIso e.hom).hom) 1
        (e.hom.cohomologyPullback _ 1 (gpb.cohomologyPullback _ 1 x)) :=
    congrArg (fun φ ↦ cohomologyMap φ 1 _) hunit
  have hR := (congrArg (cohomologyMap (Scheme.Modules.pullbackObjUnitIso e.hom).hom 1)
      (e.hom.cohomologyPullback_cohomologyMap (Scheme.Modules.pullbackObjUnitIso gpb).hom 1
        (gpb.cohomologyPullback _ 1 x))).trans
    (cohomologyMap_comp_apply ((Scheme.Modules.pullback e.hom).map
      (Scheme.Modules.pullbackObjUnitIso gpb).hom) (Scheme.Modules.pullbackObjUnitIso e.hom).hom 1 _).symm
  exact hL.symm.trans (hunit_eq.trans hR.symm)

/-- `polLieChern` compatibility under restriction `V ≤ U` of affine opens of `S`. -/
theorem polLieChern_affine_res {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (M : InvertibleSheaf A.toScheme)
    (v : lieAlg Γ(S, U.1) (A.baseChange U.2.fromSpec)) :
    let R := Γ(S, U.1)
    let R' := Γ(S, V.1)
    let _ : Algebra R R' := (S.presheaf.map (homOfLE hVU).op).hom.toAlgebra
    let A_U := A.baseChange U.2.fromSpec
    let A_V := A.baseChange V.2.fromSpec
    let q_VU := affineBaseChangeLift A hVU
    let M_U := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom U.2.fromSpec)).obj M
    let M_V := (InvertibleSheaf.pullback (pullback.fst A.toOver.hom V.2.fromSpec)).obj M
    let _ : A_U.toScheme.Over (Spec (.of R)) := ⟨A_U.toOver.hom⟩
    let _ : A_V.toScheme.Over (Spec (.of R)) := ⟨A_V.toOver.hom ≫ affineRestrictSpec U V hVU⟩
    let _ : A_V.toScheme.Over (Spec (.of R')) := ⟨A_V.toOver.hom⟩
    let _ : q_VU.IsOver (Spec (.of R)) := ⟨affineBaseChangeLift_snd A hVU⟩
    let _ : CompactSpace A_U.toScheme := QuasiCompact.compactSpace_of_compactSpace A_U.toOver.hom
    let _ : CompactSpace A_V.toScheme := QuasiCompact.compactSpace_of_compactSpace A_V.toOver.hom
    let _ : IsAffineHom q_VU := isAffineHom_affineBaseChangeLift A hVU
    let _ : IsSeparated (A_U.toScheme ↘ Spec (.of R)) := inferInstanceAs (IsSeparated A_U.toOver.hom)
    let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R)) := by
      change IsSeparated (A_V.toOver.hom ≫ affineRestrictSpec U V hVU); infer_instance
    let _ : IsSeparated (A_V.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A_V.toOver.hom)
    exposedCechPullbackHom R q_VU 1 (polLieChern R A_U M_U v) =
      polLieChern R' A_V M_V (affineLieAlgResEquiv A hVU g ((1 : R') ⊗ₜ[R] v)) := by
  intro R R' _ A_U A_V q_VU M_U M_V _ _ _ _ _ _ _ _ _ _
  let f_VU := resSpecMap hVU
  let A_UV := A_U.baseChange f_VU
  let gpb : A_UV.toScheme ⟶ A_U.toScheme := pullback.fst A_U.toOver.hom f_VU
  let e := resAbelianIso A hVU
  have _ : SmoothOfRelativeDimension g A_U.toOver.hom := smooth_baseChange A g U.2.fromSpec
  let _ : A_UV.toScheme.Over (Spec (.of R)) := ⟨A_UV.toOver.hom ≫ f_VU⟩
  let _ : A_UV.toScheme.Over (Spec (.of R')) := ⟨A_UV.toOver.hom⟩
  have _ : CompactSpace A_UV.toScheme := QuasiCompact.compactSpace_of_compactSpace A_UV.toOver.hom
  have _ : IsSeparated (A_UV.toScheme ↘ Spec (.of R)) := by
    change IsSeparated (A_UV.toOver.hom ≫ f_VU); infer_instance
  have _ : IsSeparated (A_UV.toScheme ↘ Spec (.of R')) := inferInstanceAs (IsSeparated A_UV.toOver.hom)
  have _ : e.hom.IsOver (Spec (.of R')) := ⟨abelianBaseChangeIso_hom_snd A _ _ _ _ _ _ _⟩
  have _ : IsAffineHom e.hom := inferInstance
  let H_A : IsPullback gpb (A_UV.toScheme ↘ Spec (.of R')) (A_U.toScheme ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))) :=
    IsPullback.of_hasPullback A_U.toOver.hom f_VU
  have _ : gpb.IsOver (Spec (.of R)) := ⟨pullback.condition⟩
  have _ : IsAffineHom gpb := MorphismProperty.of_isPullback H_A.flip inferInstance
  let _ : Module R (Cohomology (SheafOfModules.unit A_U.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule R A_U.toScheme _ 1
  let _ : Module R' (Cohomology (SheafOfModules.unit A_UV.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule R' A_UV.toScheme _ 1
  have hbc : exposedCechPullbackHom R gpb 1 (polLieChern R A_U M_U v) =
      polLieChern R' A_UV ((InvertibleSheaf.pullback gpb).obj M_U)
        (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v)) := by
    have h0 := LinearMap.congr_fun (polLieChern_baseChange R R' A_U g M_U) ((1 : R') ⊗ₜ[R] v)
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h0
    rw [LinearMap.baseChange_tmul] at h0
    exact (one_smul R' (exposedCechPullbackHom R gpb 1 (polLieChern R A_U M_U v))).symm.trans h0
  have hsnd := abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hzero := abelianBaseChangeIso_zeroSection A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hpfst := abelianBaseChangeProdHom_fst A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hpsnd := abelianBaseChangeProdHom_snd A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hmul := abelianBaseChangeIso_hom_mul A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hfst := abelianBaseChangeIso_hom_fst A U.2.fromSpec V.2.fromSpec f_VU
    (affineRestrictSpec_fromSpec U V hVU) q_VU
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)
  have hoid0 := polLieChern_overId (B₁ := A_V) (B₂ := A_UV) R' e hsnd hzero
    (resAbelianProdHom A hVU) (isPullback_resAbelianProdHom A hVU) hpfst hpsnd hmul
    ((InvertibleSheaf.pullback gpb).obj M_U)
    (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v))
  have hoid : exposedCechPullbackHom R' e.hom 1
        (polLieChern R' A_UV ((InvertibleSheaf.pullback gpb).obj M_U)
          (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v))) =
      polLieChern R' A_V ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback gpb).obj M_U))
        (lieAlgEquivOverId R' e hsnd hzero
          (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v))) := by
    convert hoid0
  let α : ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback gpb).obj M_U)).obj ≅
      M_V.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj _ _) ≪≫
      (Scheme.Modules.pullback e.hom).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)) ≪≫
      (Scheme.Modules.pullbackComp e.hom gpb).app M_U.obj ≪≫
      (Scheme.Modules.pullbackCongr hfst).app M_U.obj ≪≫
      (Scheme.Modules.pullback q_VU).mapIso (eqToIso (InvertibleSheaf.pullback_obj_obj _ _)) ≪≫
      (Scheme.Modules.pullbackComp q_VU (pullback.fst A.toOver.hom U.2.fromSpec)).app M.obj ≪≫
      (Scheme.Modules.pullbackCongr (affineBaseChangeLift_fst A hVU)).app M.obj ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm
  have _ : SheafOfModules.isInvertible A_V.toScheme M_V.obj := M_V.property
  have hcong : polLieChern R' A_V
        ((InvertibleSheaf.pullback e.hom).obj ((InvertibleSheaf.pullback gpb).obj M_U))
        (lieAlgEquivOverId R' e hsnd hzero
          (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v))) =
      polLieChern R' A_V M_V
        (lieAlgEquivOverId R' e hsnd hzero
          (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v))) :=
    exposedPolChern_congr R' A_V.toScheme α _
  have h1 : exposedCechPullbackHom R q_VU 1 (polLieChern R A_U M_U v) =
      exposedCechPullbackHom R' e.hom 1 (exposedCechPullbackHom R gpb 1 (polLieChern R A_U M_U v)) := by
    convert exposedCechPullbackHom_comp_affine A hVU (polLieChern R A_U M_U v)
    rfl
  have h2 := congrArg (exposedCechPullbackHom R' e.hom 1) hbc
  have harg : lieAlgEquivOverId R' e hsnd hzero
        (lieAlgBaseChangeEquiv R R' A_U g ((1 : R') ⊗ₜ[R] v)) =
      affineLieAlgResEquiv A hVU g ((1 : R') ⊗ₜ[R] v) := by
    convert (affineLieAlgResEquiv_apply A hVU g ((1 : R') ⊗ₜ[R] v)).symm
  have h3 := congrArg (polLieChern R' A_V M_V) harg
  exact h1.trans (h2.trans (hoid.trans (hcong.trans h3)))

end AffineRes

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
