module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamSheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import TauCeti.Topology.Sheaves.Presheaf
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TauCeti
namespace Lib.HilbertModularForms.Geometry.Crystalline
universe u
private noncomputable def affineChartFormsIso (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) (U : X.affineOpens) :
    letI : Algebra R Γ(X, U.val) := sectionsAlgebraOver R X U.val
    haveI : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).restrict
        U.property.fromSpec ≅
      tilde ((ModuleCat.of Γ(X, U.val) Ω[Γ(X, U.val)⁄R]).exteriorPower q) := by
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  let j := U.property.fromSpec
  letI : Algebra R Γ(X, U.val) := sectionsAlgebraOver R X U.val
  haveI : j.IsOver (Spec (.of R)) := TauCeti.AlgebraicGeometry.isOver_fromSpec R X U
  haveI : IsOpenImmersion j := IsAffineOpen.isOpenImmersion_fromSpec U.property
  haveI : IsIso (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R j q) := by
    rw [TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_def]
    have h1 : IsIso (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q)) :=
      (eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R X q)).isIso_hom
    have h2 : IsIso ((Scheme.Modules.pullback j).map
        (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q))) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ h1
    have h3 := Scheme.Modules.isIso_pullbackExteriorPowerComparison_app j q
      (X.relativeDifferentials R)
    have h4 : IsIso (TauCeti.AlgebraicGeometry.cotangentMap R j) :=
      TauCeti.AlgebraicGeometry.isIso_cotangentMap_of_isOpenImmersion R j
    have h5 : IsIso ((SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf q).map
        (TauCeti.AlgebraicGeometry.cotangentMap R j)) :=
      @Functor.map_isIso _ _ _ _ _ _ _ _ h4
    have h6 : IsIso (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
        (Spec Γ(X, U.val)) q).symm) :=
      (eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R
        (Spec Γ(X, U.val)) q).symm).isIso_hom
    have h56 : IsIso ((SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf q).map
        (TauCeti.AlgebraicGeometry.cotangentMap R j) ≫
        eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, U.val)) q).symm) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ h5 h6
    have h356 : IsIso ((Scheme.Modules.pullbackExteriorPowerComparison j q).app
        (X.relativeDifferentials R) ≫
        (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf q).map
          (TauCeti.AlgebraicGeometry.cotangentMap R j) ≫
        eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, U.val)) q).symm) :=
      @IsIso.comp_isIso _ _ _ _ _ _ _ h3 h56
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h356
  exact (Scheme.Modules.restrictFunctorIsoPullback j).app Mq ≪≫
    asIso (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R j q) ≪≫
    eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R (Spec Γ(X, U.val)) q) ≪≫
    (SheafOfModules.exteriorPower (Spec Γ(X, U.val)).sheaf q).mapIso
      (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R Γ(X, U.val)) ≪≫
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso q _).symm

lemma isQuasicoherent_differentialForms (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) :
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q).IsQuasicoherent := by
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  refine (Scheme.Modules.isQuasicoherent_iff_forall_affineOpens Mq).2 fun U ↦ ?_
  let : Algebra R Γ(X, U.val) := sectionsAlgebraOver R X U.val
  have : IsOpenImmersion U.property.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.property
  have hq : (Mq.restrict U.property.fromSpec).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec Γ(X, U.val)).ringCatSheaf).prop_of_iso
      (affineChartFormsIso R X q U).symm inferInstance
  have : IsOpenImmersion (U.property.isoSpec.hom ≫ U.property.fromSpec) := by
    rw [U.property.isoSpec_hom_fromSpec]; infer_instance
  have hcomp : Mq.restrict U.val.ι ≅
      (Mq.restrict U.property.fromSpec).restrict U.property.isoSpec.hom :=
    ((Scheme.Modules.restrictFunctorCongr U.property.isoSpec_hom_fromSpec).app Mq).symm ≪≫
      (Scheme.Modules.restrictFunctorComp U.property.isoSpec.hom U.property.fromSpec).app Mq
  exact (SheafOfModules.isQuasicoherent U.val.toScheme.ringCatSheaf).prop_of_iso hcomp.symm
    (Scheme.Modules.isQuasicoherent_restrictFunctor U.property.isoSpec.hom
      (Mq.restrict U.property.fromSpec))

noncomputable def affineUniversalDerivation (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (V : X.Opens) :
    letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
    letI := Scheme.Modules.sectionsBaseModule R (X.relativeDifferentials R) V
    Derivation R Γ(X, V) Γ(X.relativeDifferentials R, V) :=
  letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  letI := Scheme.Modules.sectionsBaseModule R (X.relativeDifferentials R) V
  letI : IsScalarTower R Γ(X, V) Γ(X.relativeDifferentials R, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  { toFun := (X.universalDerivation R).d (X := Opposite.op V)
    map_add' := map_add _
    map_smul' := fun r a ↦ by
      change (X.universalDerivation R).d (algebraMap R Γ(X, V) r * a) =
        algebraMap R Γ(X, V) r • (X.universalDerivation R).d a
      rw [(X.universalDerivation R).d_mul]
      have h0 : (X.universalDerivation R).d (X := Opposite.op V) (algebraMap R Γ(X, V) r) = 0 :=
        (X.universalDerivation R).d_app r
      rw [h0, smul_zero, add_zero]
    map_one_eq_zero' := by
      rw [← map_one (algebraMap R Γ(X, V))]; exact (X.universalDerivation R).d_app 1
    leibniz' := (X.universalDerivation R).d_mul }

noncomputable def affineDeRhamToFormsAlt (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) (V : X.Opens) :
    letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
    Ω[Γ(X, V)⁄R] [⋀^Fin q]→ₗ[Γ(X, V)]
      Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q, V) :=
  letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  letI := Scheme.Modules.sectionsBaseModule R (X.relativeDifferentials R) V
  letI : IsScalarTower R Γ(X, V) Γ(X.relativeDifferentials R, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  letI : Module (X.sheaf.obj.obj (Opposite.op V)) Ω[Γ(X, V)⁄R] :=
    inferInstanceAs (Module Γ(X, V) Ω[Γ(X, V)⁄R])
  letI : Module (X.sheaf.obj.obj (Opposite.op V)) Γ(X.relativeDifferentials R, V) :=
    inferInstanceAs (Module Γ(X, V) Γ(X.relativeDifferentials R, V))
  let αV : Ω[Γ(X, V)⁄R] →ₗ[X.sheaf.obj.obj (Opposite.op V)] Γ(X.relativeDifferentials R, V) :=
    (affineUniversalDerivation R X V).liftKaehlerDifferential
  let eDef : ((SheafOfModules.exteriorPower X.sheaf q).obj (X.relativeDifferentials R)).val.obj
      (Opposite.op V) ≃ₗ[Γ(X, V)] Γ(Mq, V) :=
    (SheafOfModules.evaluation X.ringCatSheaf (Opposite.op V) |>.mapIso
      (eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm)).toLinearEquiv
  eDef.toLinearMap.compAlternatingMap
    (((X.relativeDifferentials R).exteriorPowerAlternatingMap (R := X.sheaf) q
      (Opposite.op V)).compLinearMap αV)

def affineDeRhamToForms (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (q : ℕ) (V : X.Opens) :
    (affineDeRhamComplex R X V).X q ⟶
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q)).obj (Opposite.op V) :=
  letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  letI := Scheme.Modules.sectionsBaseModule R Mq V
  letI : IsScalarTower R Γ(X, V) Γ(Mq, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  ModuleCat.ofHom ((exteriorPower.alternatingMapLinearEquiv
    (affineDeRhamToFormsAlt R X q V)).restrictScalars R)

private lemma affineDeRhamToForms_elementary (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) (V : X.Opens) (c : Γ(X, V)) (v : Fin q → Γ(X, V)) :
    letI : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
    (affineDeRhamToForms R X q V).hom (TauCeti.DeRham.elementary R c v) =
      c • ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V)
          (fun i ↦ (X.universalDerivation R).d (X := Opposite.op V) (v i)))) := by
  let : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  have hlhs : (affineDeRhamToForms R X q V).hom (TauCeti.DeRham.elementary R c v) =
      (exteriorPower.alternatingMapLinearEquiv (affineDeRhamToFormsAlt R X q V))
        (c • exteriorPower.ιMulti Γ(X, V) q (fun i ↦ KaehlerDifferential.D R Γ(X, V) (v i))) := by
    rw [TauCeti.DeRham.elementary_def]; rfl
  have hsmul := (exteriorPower.alternatingMapLinearEquiv (affineDeRhamToFormsAlt R X q V)).map_smul c
    (exteriorPower.ιMulti Γ(X, V) q (fun i ↦ KaehlerDifferential.D R Γ(X, V) (v i)))
  refine hlhs.trans (hsmul.trans ?_)
  congr 1
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  dsimp only [affineDeRhamToFormsAlt]
  rw [LinearMap.compAlternatingMap_apply]
  let : Module (X.sheaf.obj.obj (Opposite.op V)) Ω[Γ(X, V)⁄R] :=
    inferInstanceAs (Module Γ(X, V) Ω[Γ(X, V)⁄R])
  let : Module R Γ(X.relativeDifferentials R, V) :=
    Scheme.Modules.sectionsBaseModule R (X.relativeDifferentials R) V
  let : IsScalarTower R Γ(X, V) Γ(X.relativeDifferentials R, V) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hd : (fun i ↦ (affineUniversalDerivation R X V).liftKaehlerDifferential
      (KaehlerDifferential.D R Γ(X, V) (v i))) =
      fun i ↦ (X.universalDerivation R).d (X := Opposite.op V) (v i) :=
    funext fun i ↦ Derivation.liftKaehlerDifferential_comp_D
      (affineUniversalDerivation R X V) (v i)
  have ha := SheafOfModules.exteriorPowerAlternatingMap_apply (R := X.sheaf)
    (X.relativeDifferentials R) q (Opposite.op V)
    (fun i ↦ (X.universalDerivation R).d (X := Opposite.op V) (v i))
  erw [AlternatingMap.compLinearMap_apply, hd, ha]
  rfl

lemma affineDeRhamToForms_naturality (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) {V V' : X.Opens} (h : V' ≤ V) :
    (affineDeRhamRestriction R X h).f q ≫ affineDeRhamToForms R X q V' =
      affineDeRhamToForms R X q V ≫
        ((Scheme.Modules.sectionsBasePresheafFunctor R).obj
          (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q)).map
          (homOfLE h).op := by
  let : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  let : Algebra R Γ(X, V') := sectionsAlgebraOver R X V'
  refine ModuleCat.hom_ext (TauCeti.DeRham.forms_hom_ext fun c v ↦ ?_)
  change (affineDeRhamToForms R X q V').hom
      (((affineDeRhamRestriction R X h).f q).hom (TauCeti.DeRham.elementary R c v)) =
    (((Scheme.Modules.sectionsBasePresheafFunctor R).obj _).map (homOfLE h).op).hom
      ((affineDeRhamToForms R X q V).hom (TauCeti.DeRham.elementary R c v))
  erw [TauCeti.DeRham.complexMap_f_apply, TauCeti.DeRham.pullback_elementary,
    affineDeRhamToForms_elementary, affineDeRhamToForms_elementary,
    Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply, PresheafOfModules.map_smul]
  congr 1
  have hnat := PresheafOfModules.naturality_apply
    (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).val (homOfLE h).op
    ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V)
      (fun i ↦ (X.universalDerivation R).d (X := Opposite.op V) (v i)))
  erw [← hnat]
  refine congrArg ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V') ?_
  erw [SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf) (X.relativeDifferentials R)
    (homOfLE h).op]
  refine congrArg _ (funext fun i ↦ ?_)
  exact (X.universalDerivation R).d_map (homOfLE h).op (v i)

lemma isIso_affineDeRhamToForms (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) {V : X.Opens} (hV : IsAffineOpen V) :
    IsIso (affineDeRhamToForms R X q V) := by
  let : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
  let Mq := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  let : Module R Γ(Mq, V) := Scheme.Modules.sectionsBaseModule R Mq V
  have : IsScalarTower R Γ(X, V) Γ(Mq, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  let U : X.affineOpens := ⟨V, hV⟩
  let j := hV.fromSpec
  have : j.IsOver (Spec (.of R)) := TauCeti.AlgebraicGeometry.isOver_fromSpec R X U
  have : IsOpenImmersion j := IsAffineOpen.isOpenImmersion_fromSpec hV
  let e1 : Γ(Mq, V) ≃ₗ[Γ(X, V)] Γ(Mq.restrict j, ⊤) := Mq.fromSpecSectionsEquiv hV
  let e2 : Γ(Mq.restrict j, ⊤) ≃ₗ[Γ(X, V)] TauCeti.DeRham.Forms R Γ(X, V) q :=
    (moduleSpecΓFunctor.mapIso (affineChartFormsIso R X q U) ≪≫
      (tilde.isoTop _).symm).toLinearEquiv
  let e : Γ(Mq, V) ≃ₗ[R] TauCeti.DeRham.Forms R Γ(X, V) q := (e1.trans e2).restrictScalars R
  let f : TauCeti.DeRham.Forms R Γ(X, V) q →ₗ[R] Γ(Mq, V) := (affineDeRhamToForms R X q V).hom
  have hcomp : e.toLinearMap.comp f = LinearMap.id := by
    refine TauCeti.DeRham.forms_hom_ext fun c v ↦ ?_
    change e ((affineDeRhamToForms R X q V).hom (TauCeti.DeRham.elementary R c v)) =
      TauCeti.DeRham.elementary R c v
    rw [affineDeRhamToForms_elementary]
    dsimp only [e]
    rw [LinearEquiv.restrictScalars_apply, LinearEquiv.trans_apply, map_smul, map_smul,
      TauCeti.DeRham.elementary_def]
    congr 1
    let m : Fin q → Γ(X.relativeDifferentials R, V) :=
      fun i ↦ (X.universalDerivation R).d (X := Opposite.op V) (v i)
    have h12 : ((Scheme.Modules.restrictFunctorIsoPullback j).hom.app Mq).app ⊤
          (e1 ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
            ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m))) =
        j.pullbackSectionsLE Mq V ⊤ (hV.fromSpec_preimage_self.ge)
          ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
            ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m)) := by
      rw [Scheme.Modules.fromSpecSectionsEquiv_apply,
        Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv,
        Scheme.Hom.pullbackSectionsLE_map]
    have hpull : j.pullbackSectionsLE Mq V ⊤ (hV.fromSpec_preimage_self.ge)
          ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
            ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m)) =
        ((Scheme.Modules.pullback j).map
          (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm)).app ⊤
          (j.pullbackSectionsLE _ V ⊤ (hV.fromSpec_preimage_self.ge)
            ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m)) := by
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
        ← Scheme.Hom.pullbackSections_naturality]
      exact (PresheafOfModules.naturality_apply
        (((Scheme.Modules.pullback j).map
          (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm)).val)
        (homOfLE (hV.fromSpec_preimage_self.ge)).op _).symm
    have h3 : (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R j q).app ⊤
          (((Scheme.Modules.pullback j).map
            (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm)).app ⊤
            (j.pullbackSectionsLE _ V ⊤ (hV.fromSpec_preimage_self.ge)
              ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m))) =
        (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, V)) q).symm).app ⊤
          (((Spec Γ(X, V)).relativeDifferentials R).exteriorPowerMk
            (R := (Spec Γ(X, V)).sheaf) (Opposite.op ⊤)
            (fun i ↦ ((Spec Γ(X, V)).universalDerivation R).d (X := Opposite.op ⊤)
              (algebraMap Γ(X, V) Γ(Spec Γ(X, V), ⊤) (v i)))) := by
      rw [TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_def]
      have hid : ∀ x, (((Scheme.Modules.pullback j).map
            (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q))).app ⊤
          (((Scheme.Modules.pullback j).map
            (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm)).app ⊤ x)) = x := by
        intro x
        have heq : (Scheme.Modules.pullback j).map
              (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm) ≫
            (Scheme.Modules.pullback j).map
              (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q)) = 𝟙 _ :=
          ((Scheme.Modules.pullback j).mapIso
            (eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R X q))).inv_hom_id
        exact congrArg (fun φ : (Scheme.Modules.pullback j).obj
            ((SheafOfModules.exteriorPower X.sheaf q).obj (X.relativeDifferentials R)) ⟶ _ ↦
          φ.app ⊤ x) heq
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hid]
      erw [Scheme.Hom.pullbackSectionsLE_apply]
      have hnat := PresheafOfModules.naturality_apply
        ((Scheme.Modules.pullbackExteriorPowerComparison j q).app (X.relativeDifferentials R) ≫
          (SheafOfModules.exteriorPower (Spec Γ(X, V)).sheaf q).map
            (TauCeti.AlgebraicGeometry.cotangentMap R j) ≫
          eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
            (Spec Γ(X, V)) q).symm).val
        (homOfLE (hV.fromSpec_preimage_self.ge)).op
        (j.pullbackSections _ V ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
          (Opposite.op V) m))
      change _ = _ at hnat
      erw [hnat]
      have hcomp_pb := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
        (Scheme.Modules.pullbackPushforwardAdjunction j) q (X.relativeDifferentials R)
        (Opposite.op V) m
      rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hcomp_pb
      have hsplit : ((Scheme.Modules.pullbackExteriorPowerComparison j q).app
            (X.relativeDifferentials R) ≫
            (SheafOfModules.exteriorPower (Spec Γ(X, V)).sheaf q).map
              (TauCeti.AlgebraicGeometry.cotangentMap R j) ≫
            eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
              (Spec Γ(X, V)) q).symm).val.app (Opposite.op (j ⁻¹ᵁ V))
          (j.pullbackSections _ V ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
            (Opposite.op V) m)) =
          (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
            (Spec Γ(X, V)) q).symm).val.app (Opposite.op (j ⁻¹ᵁ V))
            (((SheafOfModules.exteriorPower (Spec Γ(X, V)).sheaf q).map
              (TauCeti.AlgebraicGeometry.cotangentMap R j)).val.app (Opposite.op (j ⁻¹ᵁ V))
              (((Scheme.Modules.pullbackExteriorPowerComparison j q).app
                (X.relativeDifferentials R)).val.app (Opposite.op (j ⁻¹ᵁ V))
                (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
                  ((SheafOfModules.exteriorPower X.sheaf q).obj
                    (X.relativeDifferentials R))).val.app (Opposite.op V)
                  ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf)
                    (Opposite.op V) m)))) := by
        erw [Scheme.Hom.pullbackSections_apply]; rfl
      have hmk := SheafOfModules.exteriorPower_map_val_app_mk q
        (TauCeti.AlgebraicGeometry.cotangentMap R j) (Opposite.op (j ⁻¹ᵁ V))
        (fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
          (X.relativeDifferentials R)).val.app (Opposite.op V) (m i))
      rw [hsplit]
      erw [hcomp_pb, hmk]
      have hd : (fun i ↦ (TauCeti.AlgebraicGeometry.cotangentMap R j).val.app (Opposite.op (j ⁻¹ᵁ V))
            (((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app
              (X.relativeDifferentials R)).val.app (Opposite.op V) (m i))) =
          fun i ↦ ((Spec Γ(X, V)).universalDerivation R).d (X := Opposite.op (j ⁻¹ᵁ V))
            (j.app V (v i)) := funext fun i ↦ by
        erw [← Scheme.Hom.pullbackSections_apply]
        exact TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackSections_d R j V (v i)
      erw [hd]
      have hnat2 := PresheafOfModules.naturality_apply
        (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, V)) q).symm).val
        (homOfLE (hV.fromSpec_preimage_self.ge)).op
        (((Spec Γ(X, V)).relativeDifferentials R).exteriorPowerMk
          (R := (Spec Γ(X, V)).sheaf) (Opposite.op (j ⁻¹ᵁ V))
          (fun i ↦ ((Spec Γ(X, V)).universalDerivation R).d (X := Opposite.op (j ⁻¹ᵁ V))
            (j.app V (v i))))
      change _ = _ at hnat2
      erw [← hnat2]
      refine congrArg ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
        (Spec Γ(X, V)) q).symm).app ⊤) ?_
      erw [SheafOfModules.exteriorPower_obj_map_mk (R := (Spec Γ(X, V)).sheaf)
        ((Spec Γ(X, V)).relativeDifferentials R) (homOfLE (hV.fromSpec_preimage_self.ge)).op]
      congr 1; funext i
      rw [← ((Spec Γ(X, V)).universalDerivation R).d_map]
      congr 1
      have hap := hV.fromSpec_appLE_self (hV.fromSpec_preimage_self.ge)
      rw [Scheme.Hom.appLE] at hap
      exact congrArg (fun φ ↦ φ (v i)) hap
    change (tilde.isoTop _).inv.hom ((affineChartFormsIso R X q U).hom.app ⊤
      (e1 ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (Opposite.op V) m)))) = _
    dsimp only [U, affineChartFormsIso]
    simp only [Iso.trans_hom, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, asIso_hom]
    erw [h12, hpull, h3]
    erw [Iso.trans_hom, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply]
    have hcancel : ∀ z, (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, V)) q)).app ⊤
        ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
          (Spec Γ(X, V)) q).symm).app ⊤ z) = z := by
      intro z
      have heq : eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R
            (Spec Γ(X, V)) q).symm ≫
          eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R (Spec Γ(X, V)) q) = 𝟙 _ :=
        (eqToIso (TauCeti.AlgebraicGeometry.differentialForms_def R (Spec Γ(X, V)) q)).inv_hom_id
      exact congrArg (fun φ : ((SheafOfModules.exteriorPower (Spec Γ(X, V)).sheaf q).obj
          ((Spec Γ(X, V)).relativeDifferentials R)) ⟶ _ ↦ φ.val.app (Opposite.op ⊤) z) heq
    have hc2 := SheafOfModules.exteriorPower_map_val_app_mk q
      (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R Γ(X, V)).hom (Opposite.op ⊤)
      (fun i ↦ ((Spec Γ(X, V)).universalDerivation R).d (X := Opposite.op ⊤)
        (algebraMap Γ(X, V) Γ(Spec Γ(X, V), ⊤) (v i)))
    erw [hcancel, hc2]
    have hspec : (fun i ↦ (TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso R Γ(X, V)).hom.val.app
          (Opposite.op ⊤) (((Spec Γ(X, V)).universalDerivation R).d (X := Opposite.op ⊤)
            (algebraMap Γ(X, V) Γ(Spec Γ(X, V), ⊤) (v i)))) =
        fun i ↦ tilde.toOpen (ModuleCat.of Γ(X, V) Ω[Γ(X, V)⁄R]) ⊤
          (KaehlerDifferential.D R Γ(X, V) (v i)) := funext fun i ↦ by
      simpa using TauCeti.AlgebraicGeometry.relativeDifferentialsSpecIso_hom_app_d R Γ(X, V) ⊤ (v i)
    erw [hspec, TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_toOpen_mk]
    exact (tilde.isoTop _).hom_inv_id_apply _
  have hbij : Function.Bijective f := by
    have heq : f = e.symm.toLinearMap := by
      ext x
      exact (e.symm_apply_apply (f x)).symm.trans (congrArg e.symm (LinearMap.congr_fun hcomp x))
    rw [heq]; exact e.symm.bijective
  exact (ConcreteCategory.isIso_iff_bijective (affineDeRhamToForms R X q V)).mpr hbij


end Lib.HilbertModularForms.Geometry.Crystalline
