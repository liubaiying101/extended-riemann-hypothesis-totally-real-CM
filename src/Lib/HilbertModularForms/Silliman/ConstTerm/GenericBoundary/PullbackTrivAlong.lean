module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.CocycleNaturality
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Abstract Pullback Naturality for `pullbackPowUnitIso` and `pullCuspSection`

Pure categorical/scheme-theoretic pullback lemmas over free scheme variables:
1. `pullbackTrivAlong`: pulls back a trivialization of `ι^* ω` along `p : Z' ⟶ Z` with `p ≫ ι = ι'`.
2. `pullbackPowUnitIso_pullbackTrivAlong` (and `_inv`): compatibility of `pullbackPowUnitIso` with
   `pullbackTrivAlong` for every tensor power `k : ℕ`.
3. `pullbackObjUnitIso_hom_pullbackSections_top` and `pullCuspSection_pullbackTrivAlong`:
   compatibility of `pullCuspSection` with `p.appTop`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing MonoidalCategory
  NumberField TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
open Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.HasseOdd
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary

section PullbackTrivAlong

/-- Pulls back a trivialization of `ι^* ω` along `p : Z' ⟶ Z` satisfying `p ≫ ι = ι'`. -/
def pullbackTrivAlong {U' Z Z' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (p : Z' ⟶ Z) (ι : Z ⟶ U') (ι' : Z' ⟶ U') (hp : p ≫ ι = ι')
    (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) :
    (InvertibleSheaf.pullback ι').obj ω ≅ InvertibleSheaf.trivial Z' :=
  let triv_unit : (Scheme.Modules.pullback ι).obj ω.obj ≅ 𝟙_ Z.Modules :=
    eqToIso (InvertibleSheaf.pullback_obj_obj ι ω).symm ≪≫
      (SheafOfModules.isInvertible Z).ι.mapIso (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
  ObjectProperty.isoMk _
    (eqToIso (InvertibleSheaf.pullback_obj_obj ι' ω) ≪≫
      (Scheme.Modules.pullbackCongr hp.symm).app ω.obj ≪≫
      (Scheme.Modules.pullbackComp p ι).symm.app ω.obj ≪≫
      (Scheme.Modules.pullback p).mapIso triv_unit ≪≫
      Scheme.Modules.pullbackObjUnitIso p ≪≫
      ((SheafOfModules.isInvertible Z').ι.mapIso (InvertibleSheaf.trivialIsoTensorUnit Z')).symm)

theorem pullbackPowUnitIso_zero_hom {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (ι : Z ⟶ U') (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) :
    (pullbackPowUnitIso ι triv 0).hom =
      (Scheme.Modules.pullback ι).map
          (eqToHom ((InvertibleSheaf.tensorPow_obj ω 0).trans (TauCeti.tensorPow_zero ω.obj))) ≫
        (Scheme.Modules.pullbackObjUnitIso ι).hom := by
  simp only [pullbackPowUnitIso, pullbackTensorPowObjIso, tensorPowUnitObjIso, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]

theorem pullbackPowUnitIso_succ_hom {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (ι : Z ⟶ U') (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) (k : ℕ) :
    let hsucc : (TauCeti.tensorPow ω (k + 1)).obj = ω.obj ⊗ (TauCeti.tensorPow ω k).obj :=
      (InvertibleSheaf.tensorPow_obj ω (k + 1)).trans
        ((TauCeti.tensorPow_succ ω.obj k).trans
          (congrArg (ω.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ω k).symm))
    let α : (Scheme.Modules.pullback ι).obj ω.obj ⟶ 𝟙_ Z.Modules :=
      eqToHom (InvertibleSheaf.pullback_obj_obj ι ω).symm ≫
        ((SheafOfModules.isInvertible Z).ι.mapIso
          (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom
    (pullbackPowUnitIso ι triv (k + 1)).hom =
      (Scheme.Modules.pullback ι).map (eqToHom hsucc) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) ω.obj (TauCeti.tensorPow ω k).obj ≫
        (α ⊗ₘ (pullbackPowUnitIso ι triv k).hom) ≫
        (λ_ (𝟙_ Z.Modules)).hom := by
  intro hsucc α
  simp only [pullbackPowUnitIso, pullbackTensorPowObjIso, tensorPowUnitObjIso, Iso.trans_hom,
    Functor.mapIso_hom, eqToIso.hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, tensorIso_hom,
    Category.assoc, eqToHom_refl, Category.id_comp, tensorHom_comp_tensorHom_assoc]
  rfl

private lemma pullbackTrivAlong_unit_hom {U' Z Z' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (p : Z' ⟶ Z) (ι : Z ⟶ U')
    (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) :
    eqToHom (InvertibleSheaf.pullback_obj_obj (p ≫ ι) ω).symm ≫
        ((SheafOfModules.isInvertible Z').ι.mapIso
          (pullbackTrivAlong p ι (p ≫ ι) rfl triv ≪≫
            InvertibleSheaf.trivialIsoTensorUnit Z')).hom =
      (Scheme.Modules.pullbackComp p ι).inv.app ω.obj ≫
        (Scheme.Modules.pullback p).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj ι ω).symm ≫
            ((SheafOfModules.isInvertible Z).ι.mapIso
              (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom) ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom := by
  let α := eqToHom (InvertibleSheaf.pullback_obj_obj ι ω).symm ≫
    ((SheafOfModules.isInvertible Z).ι.mapIso
      (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom
  change eqToHom (InvertibleSheaf.pullback_obj_obj (p ≫ ι) ω).symm ≫
      ((eqToHom (InvertibleSheaf.pullback_obj_obj (p ≫ ι) ω) ≫
        (Scheme.Modules.pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app ω.obj ≫
        (Scheme.Modules.pullbackComp p ι).inv.app ω.obj ≫
        (Scheme.Modules.pullback p).map α ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom ≫
        (InvertibleSheaf.trivialIsoTensorUnit Z').inv.hom) ≫
      (InvertibleSheaf.trivialIsoTensorUnit Z').hom.hom) = _
  have hcongr : (Scheme.Modules.pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app ω.obj = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  have htriv : (InvertibleSheaf.trivialIsoTensorUnit Z').inv.hom ≫
      (InvertibleSheaf.trivialIsoTensorUnit Z').hom.hom = 𝟙 _ :=
    congrArg (·.hom) (InvertibleSheaf.trivialIsoTensorUnit Z').inv_hom_id
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hcongr, htriv]
  rfl

/-- `pullbackPowUnitIso` for `pullbackTrivAlong` agrees with pulling back `pullbackPowUnitIso`
along `p`. -/
theorem pullbackPowUnitIso_pullbackTrivAlong {U' Z Z' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (p : Z' ⟶ Z) (ι : Z ⟶ U') (ι' : Z' ⟶ U') (hp : p ≫ ι = ι')
    (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) (k : ℕ) :
    (pullbackPowUnitIso ι' (pullbackTrivAlong p ι ι' hp triv) k).hom =
      (Scheme.Modules.pullbackCongr hp.symm).hom.app (TauCeti.tensorPow ω k).obj ≫
        (Scheme.Modules.pullbackComp p ι).inv.app (TauCeti.tensorPow ω k).obj ≫
        (Scheme.Modules.pullback p).map (pullbackPowUnitIso ι triv k).hom ≫
        (Scheme.Modules.pullbackObjUnitIso p).hom := by
  subst hp
  have hrefl : (Scheme.Modules.pullbackCongr (rfl : p ≫ ι = p ≫ ι)).hom.app
      (TauCeti.tensorPow ω k).obj = 𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
  rw [hrefl, Category.id_comp]
  clear hrefl
  induction k with
  | zero =>
    rw [pullbackPowUnitIso_zero_hom, pullbackPowUnitIso_zero_hom, Functor.map_comp, Category.assoc,
      ← Scheme.Modules.pullbackObjUnitIso_comp p ι]
    have hnat := (Scheme.Modules.pullbackComp p ι).inv.naturality
      (eqToHom ((InvertibleSheaf.tensorPow_obj ω 0).trans (TauCeti.tensorPow_zero ω.obj)))
    dsimp only [Functor.comp_map] at hnat
    rw [reassoc_of% hnat]
  | succ k ih =>
    rw [pullbackPowUnitIso_succ_hom, pullbackPowUnitIso_succ_hom, pullbackTrivAlong_unit_hom, ih]
    let hsucc : (TauCeti.tensorPow ω (k + 1)).obj = ω.obj ⊗ (TauCeti.tensorPow ω k).obj :=
      (InvertibleSheaf.tensorPow_obj ω (k + 1)).trans
        ((TauCeti.tensorPow_succ ω.obj k).trans
          (congrArg (ω.obj ⊗ ·) (InvertibleSheaf.tensorPow_obj ω k).symm))
    let α : (Scheme.Modules.pullback ι).obj ω.obj ⟶ 𝟙_ Z.Modules :=
      eqToHom (InvertibleSheaf.pullback_obj_obj ι ω).symm ≫
        ((SheafOfModules.isInvertible Z).ι.mapIso
          (triv ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom
    let β := (pullbackPowUnitIso ι triv k).hom
    have hnat := ((Scheme.Modules.pullbackComp p ι).inv.naturality (eqToHom hsucc)).symm
    dsimp only [Functor.comp_map] at hnat
    have hδ := Scheme.Modules.pullback_comp_δ p ι ω.obj (TauCeti.tensorPow ω k).obj
    have hunit : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback p) (𝟙_ Z.Modules) (𝟙_ Z.Modules) ≫
          ((Scheme.Modules.pullbackObjUnitIso p).hom ⊗ₘ (Scheme.Modules.pullbackObjUnitIso p).hom) ≫
          (λ_ (𝟙_ Z'.Modules)).hom =
        (Scheme.Modules.pullback p).map (λ_ (𝟙_ Z.Modules)).hom ≫
          (Scheme.Modules.pullbackObjUnitIso p).hom := by
      rw [show (Scheme.Modules.pullbackObjUnitIso p).hom =
          Functor.OplaxMonoidal.η (Scheme.Modules.pullback p) from
          (Scheme.Modules.pullback_η p).symm]
      let ηp := Functor.OplaxMonoidal.η (Scheme.Modules.pullback p)
      rw [show (ηp ⊗ₘ ηp) = (ηp ▷ _) ≫ (𝟙 _ ⊗ₘ ηp) from by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp],
        Category.assoc, id_tensorHom, leftUnitor_naturality,
        ← cancel_epi ((Scheme.Modules.pullback p).map (λ_ (𝟙_ Z.Modules)).inv)]
      have hlu := (Functor.OplaxMonoidal.left_unitality (Scheme.Modules.pullback p) (𝟙_ Z.Modules)).symm
      simp only [← Category.assoc] at hlu ⊢
      rw [hlu, Iso.inv_hom_id, Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id,
        (Scheme.Modules.pullback p).map_id, Category.id_comp]
    have hRHS : (Scheme.Modules.pullbackComp p ι).inv.app (TauCeti.tensorPow ω (k + 1)).obj ≫
          (Scheme.Modules.pullback p).map
            ((Scheme.Modules.pullback ι).map (eqToHom hsucc) ≫
              Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) ω.obj (TauCeti.tensorPow ω k).obj ≫
              (α ⊗ₘ β) ≫ (λ_ (𝟙_ Z.Modules)).hom) ≫
          (Scheme.Modules.pullbackObjUnitIso p).hom =
        (Scheme.Modules.pullback (p ≫ ι)).map (eqToHom hsucc) ≫
          (Scheme.Modules.pullbackComp p ι).inv.app (ω.obj ⊗ (TauCeti.tensorPow ω k).obj) ≫
          (Scheme.Modules.pullback p).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι) ω.obj (TauCeti.tensorPow ω k).obj) ≫
          (Scheme.Modules.pullback p).map (α ⊗ₘ β) ≫
          (Scheme.Modules.pullback p).map (λ_ (𝟙_ Z.Modules)).hom ≫
          (Scheme.Modules.pullbackObjUnitIso p).hom := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
      simp only [Category.assoc]
      exact (reassoc_of% hnat) _
    refine Eq.trans ?_ hRHS.symm
    change (Scheme.Modules.pullback (p ≫ ι)).map (eqToHom hsucc) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (p ≫ ι)) ω.obj (TauCeti.tensorPow ω k).obj ≫
        (((Scheme.Modules.pullbackComp p ι).inv.app ω.obj ≫
            (Scheme.Modules.pullback p).map α ≫ (Scheme.Modules.pullbackObjUnitIso p).hom) ⊗ₘ
          ((Scheme.Modules.pullbackComp p ι).inv.app (TauCeti.tensorPow ω k).obj ≫
            (Scheme.Modules.pullback p).map β ≫ (Scheme.Modules.pullbackObjUnitIso p).hom)) ≫
        (λ_ (𝟙_ Z'.Modules)).hom = _
    congr 1
    rw [hδ]
    simp only [Category.assoc]
    congr 2
    rw [tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
      ← tensorHom_comp_tensorHom_assoc,
      Functor.OplaxMonoidal.δ_natural_assoc, hunit]

theorem pullbackPowUnitIso_pullbackTrivAlong_inv {U' Z Z' : Scheme.{0}} {ω : InvertibleSheaf U'}
    (p : Z' ⟶ Z) (ι : Z ⟶ U') (ι' : Z' ⟶ U') (hp : p ≫ ι = ι')
    (triv : (InvertibleSheaf.pullback ι).obj ω ≅ InvertibleSheaf.trivial Z) (k : ℕ) :
    (pullbackPowUnitIso ι' (pullbackTrivAlong p ι ι' hp triv) k).inv =
      (Scheme.Modules.pullbackObjUnitIso p).inv ≫
        (Scheme.Modules.pullback p).map (pullbackPowUnitIso ι triv k).inv ≫
        (Scheme.Modules.pullbackComp p ι).hom.app (TauCeti.tensorPow ω k).obj ≫
        (Scheme.Modules.pullbackCongr hp.symm).inv.app (TauCeti.tensorPow ω k).obj := by
  rw [← cancel_mono (pullbackPowUnitIso ι' (pullbackTrivAlong p ι ι' hp triv) k).hom,
    Iso.inv_hom_id, pullbackPowUnitIso_pullbackTrivAlong p ι ι' hp triv k]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id]
  rw [(Scheme.Modules.pullback p).map_id, Category.id_comp, Iso.inv_hom_id]

theorem pullbackObjUnitIso_hom_pullbackSections_top {Z Z' : Scheme.{0}} (p : Z' ⟶ Z)
    (y : Γ(Z, ⊤)) :
    (Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤
        (p.pullbackSections (𝟙_ Z.Modules) ⊤ (y : Γ(𝟙_ Z.Modules, ⊤))) =
      p.appTop y := by
  let uZ : Γ(𝟙_ Z.Modules, ⊤) := (1 : Γ(Z, ⊤))
  let uZ' : Γ(𝟙_ Z'.Modules, ⊤) := (1 : Γ(Z', ⊤))
  let v : Γ((Scheme.Modules.pullback p).obj (𝟙_ Z.Modules), ⊤) :=
    p.pullbackSections (𝟙_ Z.Modules) ⊤ uZ
  have hps : (p.pullbackSections (𝟙_ Z.Modules) ⊤ (y : Γ(𝟙_ Z.Modules, ⊤)) :
      Γ((Scheme.Modules.pullback p).obj (𝟙_ Z.Modules), ⊤)) = p.appTop y • v := by
    have hy : (y : Γ(𝟙_ Z.Modules, ⊤)) = y • uZ := (mul_one y).symm
    exact (congrArg (p.pullbackSections (𝟙_ Z.Modules) ⊤) hy).trans
      ((p.pullbackSections (𝟙_ Z.Modules) ⊤).map_smulₛₗ y uZ)
  rw [hps, (Scheme.Modules.pullbackObjUnitIso p).hom.app_smul]
  have hone : (Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤ v = uZ' := by
    have hinv : (Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ uZ' = v :=
      Scheme.Hom.pullbackObjUnitIso_inv_app_one p
    rw [← hinv]
    exact congrArg (fun f : (𝟙_ Z'.Modules) ⟶ (𝟙_ Z'.Modules) ↦ f.app ⊤ uZ')
      (Scheme.Modules.pullbackObjUnitIso p).inv_hom_id
  rw [hone]
  exact mul_one (p.appTop y)

/-- Compatibility of `pullCuspSection` with `pullbackTrivAlong`. -/
theorem pullCuspSection_pullbackTrivAlong
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {p_pr : ℕ} [Fact p_pr.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p_pr F 𝔫} {Q : S7QuotientProjModel L} (H : S7HodgeSheafOData L Q)
    {z z' : L.Y'} {W : L.Y'.Opens} (hz : z ∈ W) (hz' : z' ∈ W)
    {T T' : Type} [CommRing T] [CommRing T'] {I : Ideal T} {I' : Ideal T'}
    (e : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z)) (L.Y'.presheaf.stalk z) ≃+* T)
    (e' : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z')) (L.Y'.presheaf.stalk z') ≃+* T')
    (ι : (formalPuncturedCusp T I).toScheme ⟶ H.U'.toScheme)
    (ι' : (formalPuncturedCusp T' I').toScheme ⟶ H.U'.toScheme)
    (hι : ι ≫ H.U'.ι =
      (formalPuncturedCusp T I).ι ≫
        Spec.map (CommRingCat.ofHom (e.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z) _))) ≫
        L.Y'.fromSpecStalk z)
    (hι' : ι' ≫ H.U'.ι =
      (formalPuncturedCusp T' I').ι ≫
        Spec.map (CommRingCat.ofHom (e'.toRingHom.comp (algebraMap (L.Y'.presheaf.stalk z') _))) ≫
        L.Y'.fromSpecStalk z')
    (p : (formalPuncturedCusp T' I').toScheme ⟶ (formalPuncturedCusp T I).toScheme)
    (hp : p ≫ ι = ι')
    (triv : (InvertibleSheaf.pullback ι).obj H.ω ≅ InvertibleSheaf.trivial _)
    (k : ℕ) (s : Γ((TauCeti.tensorPow H.ω k).obj, H.U'.ι ⁻¹ᵁ W)) :
    pullCuspSection H hz' e' ι' hι' (pullbackTrivAlong p ι ι' hp triv) k s =
      p.appTop (pullCuspSection H hz e ι hι triv k s) := by
  let W_U : H.U'.toScheme.Opens := H.U'.ι ⁻¹ᵁ W
  let ℳ := (TauCeti.tensorPow H.ω k).obj
  have hpre : (⊤ : (formalPuncturedCusp T I).toScheme.Opens) ≤ ι ⁻¹ᵁ W_U := fun u _ ↦ by
    have hc := congrArg (fun f : (formalPuncturedCusp T I).toScheme ⟶ L.Y' ↦ f u) hι
    change H.U'.ι (ι u) = _ at hc; change H.U'.ι (ι u) ∈ W; rw [hc]
    exact range_adicCompletion_fromSpecStalk_subset z W hz T e (formalPuncturedCusp T I).ι ⟨u, rfl⟩
  have hpre' : (⊤ : (formalPuncturedCusp T' I').toScheme.Opens) ≤ ι' ⁻¹ᵁ W_U := fun u _ ↦ by
    have hc := congrArg (fun f : (formalPuncturedCusp T' I').toScheme ⟶ L.Y' ↦ f u) hι'
    change H.U'.ι (ι' u) = _ at hc; change H.U'.ι (ι' u) ∈ W; rw [hc]
    exact range_adicCompletion_fromSpecStalk_subset z' W hz' T' e'
      (formalPuncturedCusp T' I').ι ⟨u, rfl⟩
  have hpre_p : (⊤ : (formalPuncturedCusp T' I').toScheme.Opens) ≤ p ⁻¹ᵁ ⊤ := by simp
  rw [pullCuspSection_eq_pullbackSectionsLE H hz' e' ι' hι' _ k hpre',
    pullCuspSection_eq_pullbackSectionsLE H hz e ι hι triv k hpre,
    pullbackPowUnitIso_pullbackTrivAlong p ι ι' hp triv k]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [Scheme.Hom.pullbackSectionsLE_congr ι' ℳ W_U ⊤ hpre' hp.symm,
    Scheme.Hom.pullbackSectionsLE_comp ι ℳ W_U p ⊤ hpre hpre_p,
    Scheme.Hom.pullbackSectionsLE_naturality,
    Scheme.Hom.pullbackSectionsLE_top]
  exact pullbackObjUnitIso_hom_pullbackSections_top p _

end PullbackTrivAlong

end Lib.HilbertModularForms.Silliman.ConstTerm.GenericBoundary
