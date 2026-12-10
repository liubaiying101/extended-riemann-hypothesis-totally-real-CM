module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamAffineFormsIso
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for AbelianOmegaPullback (Part 3)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

lemma affineDeRhamToForms_elem (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] (q : ℕ) (V : X.Opens) (c : Γ(X, V)) (v : Fin q → Γ(X, V)) :
    let _ : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
    (affineDeRhamToForms R X q V).hom (TauCeti.DeRham.elementary R c v) =
      c • ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app V
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op V)
          (fun i ↦ (X.universalDerivation R).d (X := op V) (v i)))) := by
  let _ : Algebra R Γ(X, V) := sectionsAlgebraOver R X V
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
  let _ : Module (X.sheaf.obj.obj (op V)) Ω[Γ(X, V)⁄R] :=
    inferInstanceAs (Module Γ(X, V) Ω[Γ(X, V)⁄R])
  let _ : Module R Γ(X.relativeDifferentials R, V) :=
    Scheme.Modules.sectionsBaseModule R (X.relativeDifferentials R) V
  let _ : IsScalarTower R Γ(X, V) Γ(X.relativeDifferentials R, V) := .of_algebraMap_smul fun _ _ ↦ rfl
  have hd : (fun i ↦ (affineUniversalDerivation R X V).liftKaehlerDifferential
      (KaehlerDifferential.D R Γ(X, V) (v i))) =
      fun i ↦ (X.universalDerivation R).d (X := op V) (v i) :=
    funext fun i ↦ Derivation.liftKaehlerDifferential_comp_D _ _
  have ha := SheafOfModules.exteriorPowerAlternatingMap_apply (R := X.sheaf)
    (X.relativeDifferentials R) q (op V) (fun i ↦ (X.universalDerivation R).d (X := op V) (v i))
  erw [AlternatingMap.compLinearMap_apply, hd, ha]
  rfl

lemma affineDeRhamToForms_pullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (q : ℕ) {V : Y.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V)
    (ω : (affineDeRhamComplex R Y V).X q) :
    (affineDeRhamToForms R X q U).hom (((affineDeRhamPullback R f hUV).f q).hom ω) =
      (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q).app U
        (f.pullbackSectionsLE (TauCeti.AlgebraicGeometry.differentialForms R
          (Y ↘ Spec (.of R)) q) V U hUV ((affineDeRhamToForms R Y q V).hom ω)) := by
  let _ : Algebra R Γ(Y, V) := sectionsAlgebraOver R Y V
  let _ : Algebra R Γ(X, U) := sectionsAlgebraOver R X U
  let MqY := TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) q
  let MqX := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q
  let _ : Module R Γ(MqY, V) := Scheme.Modules.sectionsBaseModule R MqY V
  let _ : Module R Γ(MqX, U) := Scheme.Modules.sectionsBaseModule R MqX U
  let _ : Module R Γ((Scheme.Modules.pullback f).obj MqY, U) :=
    Scheme.Modules.sectionsBaseModule R ((Scheme.Modules.pullback f).obj MqY) U
  let pbL : Γ(MqY, V) →ₗ[R] Γ((Scheme.Modules.pullback f).obj MqY, U) :=
    { toFun := f.pullbackSectionsLE MqY V U hUV
      map_add' := _root_.map_add _
      map_smul' r s := by
        change f.pullbackSectionsLE MqY V U hUV
          ((Y.baseRingToStructurePresheaf R).app (op V) r • s) =
          (X.baseRingToStructurePresheaf R).app (op U) r • f.pullbackSectionsLE MqY V U hUV s
        rw [LinearMap.map_smulₛₗ]
        congr 1
        change X.presheaf.map (homOfLE hUV).op
          (f.app V ((Y.baseRingToStructurePresheaf R).app (op V) r)) = _
        rw [app_baseRingToStructurePresheaf, ← CommRingCat.comp_apply,
          ← (X.baseRingToStructurePresheaf R).naturality (homOfLE hUV).op]
        rfl }
  let φY : TauCeti.DeRham.Forms R Γ(Y, V) q →ₗ[R] Γ(MqY, V) := (affineDeRhamToForms R Y q V).hom
  let L₁ : TauCeti.DeRham.Forms R Γ(Y, V) q →ₗ[R] Γ(MqX, U) :=
    (affineDeRhamToForms R X q U).hom.comp ((affineDeRhamPullback R f hUV).f q).hom
  let L₂ : TauCeti.DeRham.Forms R Γ(Y, V) q →ₗ[R] Γ(MqX, U) :=
    { toFun α := (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q).app U (pbL (φY α))
      map_add' α β := by rw [φY.map_add, pbL.map_add, _root_.map_add]
      map_smul' r α := by
        rw [φY.map_smul, pbL.map_smul]
        exact Scheme.Modules.Hom.app_smul (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q)
          ((X.baseRingToStructurePresheaf R).app (op U) r) _ }
  change L₁ ω = L₂ ω
  refine LinearMap.congr_fun (TauCeti.DeRham.forms_hom_ext fun c v ↦ ?_) ω
  change (affineDeRhamToForms R X q U).hom (((affineDeRhamPullback R f hUV).f q).hom
      (TauCeti.DeRham.elementary R c v)) =
    (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q).app U
      (pbL ((affineDeRhamToForms R Y q V).hom (TauCeti.DeRham.elementary R c v)))
  erw [TauCeti.DeRham.complexMap_f_apply, TauCeti.DeRham.pullback_elementary]
  rw [affineDeRhamToForms_elem, affineDeRhamToForms_elem]
  dsimp only [pbL]
  rw [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
  change (f.appLE V U hUV).hom c • _ = (f.appLE V U hUV).hom c • _
  congr 1
  let mY : Fin q → Γ(Y.relativeDifferentials R, V) :=
    fun i ↦ (Y.universalDerivation R).d (X := op V) (v i)
  have hnat := PresheafOfModules.naturality_apply
    (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q).val (homOfLE hUV).op
    (f.pullbackSections MqY V ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q).symm).app V
      ((Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op V) mY)))
  change _ = _ at hnat
  erw [Scheme.Hom.pullbackSectionsLE_apply, hnat]
  have heq : (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f q).app (f ⁻¹ᵁ V)
      (f.pullbackSections MqY V ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q).symm).app V
        ((Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op V) mY))) =
      (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app (f ⁻¹ᵁ V)
        ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op (f ⁻¹ᵁ V))
          (fun i ↦ (X.universalDerivation R).d (X := op (f ⁻¹ᵁ V)) (f.app V (v i)))) := by
    rw [TauCeti.AlgebraicGeometry.differentialFormsPullbackHom_def]
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    let MY' : Y.Modules := (SheafOfModules.exteriorPower Y.sheaf q).obj (Y.relativeDifferentials R)
    have hnat_pb := Scheme.Hom.pullbackSections_naturality f MqY V
      (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q) : MqY ⟶ MY')
      ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q).symm).app V
        ((Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op V) mY))
    erw [hnat_pb]
    have hcan' : ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q) : MqY ⟶ MY').app V)
        (((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R Y q).symm).app V)
          ((Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op V) mY)) =
        (Y.relativeDifferentials R).exteriorPowerMk (R := Y.sheaf) (op V) mY :=
      ConcreteCategory.congr_hom
        (congrArg (fun φ : MY' ⟶ MY' ↦ φ.app V) (eqToHom_trans _ _)) _
    rw [hcan']
    have hcomp_pb := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
      (Scheme.Modules.pullbackPushforwardAdjunction f) q (Y.relativeDifferentials R) (op V) mY
    rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hcomp_pb
    have hmk := SheafOfModules.exteriorPower_map_val_app_mk q
      (TauCeti.AlgebraicGeometry.cotangentMap R f) (op (f ⁻¹ᵁ V))
      (fun i ↦ ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (Y.relativeDifferentials R)).val.app (op V) (mY i))
    erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSections_apply, hcomp_pb, hmk]
    refine congrArg ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app _)
      (congrArg _ (funext fun i ↦ ?_))
    erw [← Scheme.Hom.pullbackSections_apply]
    exact TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackSections_d R f V (v i)
  erw [heq]
  have hnat2 := PresheafOfModules.naturality_apply
    (eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).val (homOfLE hUV).op
    ((X.relativeDifferentials R).exteriorPowerMk (R := X.sheaf) (op (f ⁻¹ᵁ V))
      (fun i ↦ (X.universalDerivation R).d (X := op (f ⁻¹ᵁ V)) (f.app V (v i))))
  change _ = _ at hnat2
  erw [← hnat2]
  refine congrArg ((eqToHom (TauCeti.AlgebraicGeometry.differentialForms_def R X q).symm).app U) ?_
  erw [SheafOfModules.exteriorPower_obj_map_mk (R := X.sheaf) (X.relativeDifferentials R) (homOfLE hUV).op]
  refine congrArg _ (funext fun i ↦ ?_)
  erw [← (X.universalDerivation R).d_map (homOfLE hUV).op (f.app V (v i))]
  rfl

def extDerivGlobalLoc (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤))
    {V : X.Opens} (hV : IsAffineOpen V) :
    Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2, V) :=
  letI := isIso_affineDeRhamToForms R X 1 hV
  (affineDeRhamToForms R X 2 V).hom (((affineDeRhamComplex R X V).d 1 2).hom
    ((inv (affineDeRhamToForms R X 1 V)).hom
      ((TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1).presheaf.map
        V.leTop.op ω)))

lemma extDerivGlobalCompat (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤))
    (V₁ V₂ : X.affineOpens) :
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf.map
        (homOfLE (inf_le_left : V₁.val ⊓ V₂.val ≤ V₁.val)).op
        (extDerivGlobalLoc R X ω V₁.property) =
      (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf.map
        (homOfLE (inf_le_right : V₁.val ⊓ V₂.val ≤ V₂.val)).op
        (extDerivGlobalLoc R X ω V₂.property) := by
  let M1 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1
  let M2 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2
  let F2 : TopCat.Sheaf AddCommGrpCat X := ⟨M2.presheaf, M2.isSheaf⟩
  let J := {W : X.affineOpens // W.val ≤ V₁.val ⊓ V₂.val}
  have hcov : V₁.val ⊓ V₂.val ≤ ⨆ W : J, W.val.val := fun x hx ↦ by
    obtain ⟨W, hWa, hxW, hWle⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hWa⟩, hWle⟩, hxW⟩
  refine TopCat.Sheaf.eq_of_locally_eq' F2 (fun W : J ↦ W.val.val) (V₁.val ⊓ V₂.val)
    (fun W ↦ homOfLE W.property) hcov _ _ fun W ↦ ?_
  have hside (V : X.affineOpens) (hWV : W.val.val ≤ V.val) :
      F2.obj.map (homOfLE hWV).op (extDerivGlobalLoc R X ω V.property) =
        extDerivGlobalLoc R X ω W.val.property := by
    dsimp only [extDerivGlobalLoc, F2]
    have _ := isIso_affineDeRhamToForms R X 1 V.property
    have _ := isIso_affineDeRhamToForms R X 1 W.val.property
    have hnat2 := ConcreteCategory.congr_hom (affineDeRhamToForms_naturality R X 2 hWV)
      (((affineDeRhamComplex R X V.val).d 1 2).hom
        ((inv (affineDeRhamToForms R X 1 V.val)).hom (M1.presheaf.map V.val.leTop.op ω)))
    erw [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat2
    erw [← hnat2]
    have hcomm : ((affineDeRhamRestriction R X hWV).f 2).hom (((affineDeRhamComplex R X V.val).d 1 2).hom
        ((inv (affineDeRhamToForms R X 1 V.val)).hom (M1.presheaf.map V.val.leTop.op ω))) =
        ((affineDeRhamComplex R X W.val.val).d 1 2).hom (((affineDeRhamRestriction R X hWV).f 1).hom
          ((inv (affineDeRhamToForms R X 1 V.val)).hom (M1.presheaf.map V.val.leTop.op ω))) := by
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
        ConcreteCategory.congr_hom ((affineDeRhamRestriction R X hWV).comm 1 2).symm
          ((inv (affineDeRhamToForms R X 1 V.val)).hom (M1.presheaf.map V.val.leTop.op ω))
    erw [hcomm]
    have hinv : ((inv (affineDeRhamToForms R X 1 V.val)) ≫
        (affineDeRhamRestriction R X hWV).f 1).hom (M1.presheaf.map V.val.leTop.op ω) =
        (inv (affineDeRhamToForms R X 1 W.val.val)).hom (M1.presheaf.map W.val.val.leTop.op ω) := by
      apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 1 W.val.val)).1
      have h1 : inv (affineDeRhamToForms R X 1 V.val) ≫ (affineDeRhamRestriction R X hWV).f 1 ≫
          affineDeRhamToForms R X 1 W.val.val =
          inv (affineDeRhamToForms R X 1 V.val) ≫ affineDeRhamToForms R X 1 V.val ≫
            ((Scheme.Modules.sectionsBasePresheafFunctor R).obj M1).map (homOfLE hWV).op := by
        rw [affineDeRhamToForms_naturality R X 1 hWV]
      change (inv (affineDeRhamToForms R X 1 V.val) ≫ (affineDeRhamRestriction R X hWV).f 1 ≫
          affineDeRhamToForms R X 1 W.val.val).hom (M1.presheaf.map V.val.leTop.op ω) = _
      rw [h1, IsIso.inv_hom_id_assoc]
      erw [Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      have heq := ConcreteCategory.congr_hom (IsIso.inv_hom_id (affineDeRhamToForms R X 1 W.val.val))
        (M1.presheaf.map W.val.val.leTop.op ω)
      exact heq.symm ▸ rfl
    erw [ModuleCat.hom_comp, LinearMap.comp_apply] at hinv
    erw [hinv]
    rfl
  have hl' : F2.obj.map (homOfLE W.property).op (M2.presheaf.map (homOfLE inf_le_left).op
      (extDerivGlobalLoc R X ω V₁.property)) = M2.presheaf.map (homOfLE (W.property.trans inf_le_left)).op
      (extDerivGlobalLoc R X ω V₁.property) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hr' : F2.obj.map (homOfLE W.property).op (M2.presheaf.map (homOfLE inf_le_right).op
      (extDerivGlobalLoc R X ω V₂.property)) = M2.presheaf.map (homOfLE (W.property.trans inf_le_right)).op
      (extDerivGlobalLoc R X ω V₂.property) := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  rw [hl', hr', hside V₁ (W.property.trans inf_le_left), hside V₂ (W.property.trans inf_le_right)]

theorem extDerivGlobalGlue (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤)) :
    let F2 : TopCat.Sheaf AddCommGrpCat X :=
      ⟨(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf,
        (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).isSheaf⟩
    ∃! (g : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2, ⊤)),
      ∀ V : X.affineOpens, F2.obj.map V.val.leTop.op g = extDerivGlobalLoc R X ω V.property :=
  let F2 : TopCat.Sheaf AddCommGrpCat X :=
    ⟨(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf,
      (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).isSheaf⟩
  F2.existsUnique_gluing' (fun V : X.affineOpens ↦ V.val) ⊤
    (fun V ↦ V.val.leTop) (le_of_eq (iSup_affineOpens_eq_top X).symm)
    (fun V ↦ extDerivGlobalLoc R X ω V.property) (extDerivGlobalCompat R X ω)


def extDerivGlobal (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤) →+
      Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2, ⊤) where
  toFun ω := (extDerivGlobalGlue R X ω).exists.choose
  map_zero' := (extDerivGlobalGlue R X 0).unique
    (extDerivGlobalGlue R X 0).exists.choose_spec fun V ↦ by
      have _ := isIso_affineDeRhamToForms R X 1 V.property
      change (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf.map
          V.val.leTop.op 0 = extDerivGlobalLoc R X 0 V.property
      dsimp only [extDerivGlobalLoc]
      erw [_root_.map_zero, _root_.map_zero, _root_.map_zero, _root_.map_zero, _root_.map_zero]; rfl
  map_add' ω₁ ω₂ := (extDerivGlobalGlue R X (ω₁ + ω₂)).unique
    (extDerivGlobalGlue R X (ω₁ + ω₂)).exists.choose_spec fun V ↦ by
      let M1 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1
      let M2 := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2
      have hadd2 : M2.presheaf.map V.val.leTop.op ((extDerivGlobalGlue R X ω₁).exists.choose +
          (extDerivGlobalGlue R X ω₂).exists.choose) =
          M2.presheaf.map V.val.leTop.op (extDerivGlobalGlue R X ω₁).exists.choose +
          M2.presheaf.map V.val.leTop.op (extDerivGlobalGlue R X ω₂).exists.choose :=
        _root_.map_add _ _ _
      change M2.presheaf.map V.val.leTop.op ((extDerivGlobalGlue R X ω₁).exists.choose +
          (extDerivGlobalGlue R X ω₂).exists.choose) = extDerivGlobalLoc R X (ω₁ + ω₂) V.property
      rw [hadd2, (extDerivGlobalGlue R X ω₁).exists.choose_spec V,
        (extDerivGlobalGlue R X ω₂).exists.choose_spec V]
      dsimp only [extDerivGlobalLoc]
      have hadd1 : M1.presheaf.map V.val.leTop.op (ω₁ + ω₂) =
          M1.presheaf.map V.val.leTop.op ω₁ + M1.presheaf.map V.val.leTop.op ω₂ :=
        _root_.map_add _ _ _
      erw [hadd1, _root_.map_add, _root_.map_add, _root_.map_add]; rfl

lemma extDerivGlobal_spec (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1, ⊤))
    {V : X.Opens} (hV : IsAffineOpen V) :
    (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2).presheaf.map V.leTop.op
        (extDerivGlobal R X ω) = extDerivGlobalLoc R X ω hV :=
  (extDerivGlobalGlue R X ω).exists.choose_spec ⟨V, hV⟩

lemma pullbackSections_top_restrict_le {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules)
    {V : Y.Opens} {U : X.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map U.leTop.op (f.pullbackSections M ⊤ s) =
      f.pullbackSectionsLE M V U hUV (M.presheaf.map V.leTop.op s) := by
  rw [Scheme.Hom.pullbackSectionsLE_apply, ← Scheme.Hom.pullbackSections_restrict]
  have hm : U.leTop.op =
      ((TopologicalSpace.Opens.map f.base).map V.leTop).op ≫ (homOfLE hUV).op :=
    Subsingleton.elim _ _
  erw [hm, Functor.map_comp, ConcreteCategory.comp_apply]

lemma extDerivGlobal_pullback (R : Type u) [CommRing R] {X Y : Scheme.{u}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
    (ω : Γ(TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) 1, ⊤)) :
    TauCeti.AlgebraicGeometry.differentialFormsPullback R f 2 (extDerivGlobal R Y ω) =
      extDerivGlobal R X (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 1 ω) := by
  let M1Y := TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) 1
  let M2Y := TauCeti.AlgebraicGeometry.differentialForms R (Y ↘ Spec (.of R)) 2
  let M1X := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1
  let M2X := TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 2
  let F2X : TopCat.Sheaf AddCommGrpCat X := ⟨M2X.presheaf, M2X.isSheaf⟩
  let J := {UV : X.affineOpens × Y.affineOpens // UV.1.val ≤ f ⁻¹ᵁ UV.2.val}
  have hcov : ⊤ ≤ ⨆ p : J, p.val.1.val := fun x _ ↦ by
    obtain ⟨V, hxV⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (by rw [iSup_affineOpens_eq_top]; trivial : f x ∈ ⨆ V : Y.affineOpens, V.val)
    obtain ⟨U, hUa, hxU, hUle⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp
      X.isBasis_affineOpens (show x ∈ f ⁻¹ᵁ V.val from hxV)
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨(⟨U, hUa⟩, V), hUle⟩, hxU⟩
  refine TopCat.Sheaf.eq_of_locally_eq' F2X (fun p : J ↦ p.val.1.val) ⊤
    (fun p ↦ p.val.1.val.leTop) hcov _ _ fun ⟨⟨U, V⟩, hUV⟩ ↦ ?_
  have _ := isIso_affineDeRhamToForms R Y 1 V.property
  have _ := isIso_affineDeRhamToForms R X 1 U.property
  have hspecX := extDerivGlobal_spec R X (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 1 ω)
    U.property
  have hspecY := extDerivGlobal_spec R Y ω V.property
  change M2X.presheaf.map U.val.leTop.op (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 2
      (extDerivGlobal R Y ω)) = M2X.presheaf.map U.val.leTop.op (extDerivGlobal R X _)
  rw [hspecX]
  have hnat2 := PresheafOfModules.naturality_apply
    (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f 2).val U.val.leTop.op
    (f.pullbackSections M2Y ⊤ (extDerivGlobal R Y ω))
  have hres2 : M2X.presheaf.map U.val.leTop.op (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 2
      (extDerivGlobal R Y ω)) =
      (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f 2).app U.val
        (f.pullbackSectionsLE M2Y V.val U.val hUV (M2Y.presheaf.map V.val.leTop.op
          (extDerivGlobal R Y ω))) := by
    rw [TauCeti.AlgebraicGeometry.differentialFormsPullback_apply]
    erw [← hnat2]
    refine congrArg ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f 2).app U.val)
      (pullbackSections_top_restrict_le f M2Y hUV (extDerivGlobal R Y ω))
  rw [hres2, hspecY]
  dsimp only [extDerivGlobalLoc]
  rw [← affineDeRhamToForms_pullback R f 2 hUV]
  have hcomm : ((affineDeRhamPullback R f hUV).f 2).hom (((affineDeRhamComplex R Y V.val).d 1 2).hom
      ((inv (affineDeRhamToForms R Y 1 V.val)).hom (M1Y.presheaf.map V.val.leTop.op ω))) =
      ((affineDeRhamComplex R X U.val).d 1 2).hom (((affineDeRhamPullback R f hUV).f 1).hom
        ((inv (affineDeRhamToForms R Y 1 V.val)).hom (M1Y.presheaf.map V.val.leTop.op ω))) := by
    simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using
      ConcreteCategory.congr_hom ((affineDeRhamPullback R f hUV).comm 1 2).symm
        ((inv (affineDeRhamToForms R Y 1 V.val)).hom (M1Y.presheaf.map V.val.leTop.op ω))
  rw [hcomm]
  congr 2
  apply (ConcreteCategory.bijective_of_isIso (affineDeRhamToForms R X 1 U.val)).1
  rw [affineDeRhamToForms_pullback R f 1 hUV]
  have heq : (affineDeRhamToForms R Y 1 V.val).hom ((inv (affineDeRhamToForms R Y 1 V.val)).hom
      (M1Y.presheaf.map V.val.leTop.op ω)) = M1Y.presheaf.map V.val.leTop.op ω :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (affineDeRhamToForms R Y 1 V.val)) _
  rw [heq]
  have heq2 : (affineDeRhamToForms R X 1 U.val).hom ((inv (affineDeRhamToForms R X 1 U.val)).hom
      (M1X.presheaf.map U.val.leTop.op (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 1 ω))) =
      M1X.presheaf.map U.val.leTop.op (TauCeti.AlgebraicGeometry.differentialFormsPullback R f 1 ω) :=
    ConcreteCategory.congr_hom (IsIso.inv_hom_id (affineDeRhamToForms R X 1 U.val)) _
  rw [heq2, TauCeti.AlgebraicGeometry.differentialFormsPullback_apply]
  have hnat1 := PresheafOfModules.naturality_apply
    (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f 1).val U.val.leTop.op
    (f.pullbackSections M1Y ⊤ ω)
  erw [← hnat1]
  exact congrArg ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R f 1).app U.val)
    (pullbackSections_top_restrict_le f M1Y hUV ω).symm

end Lib.HilbertModularForms.Geometry.Crystalline
