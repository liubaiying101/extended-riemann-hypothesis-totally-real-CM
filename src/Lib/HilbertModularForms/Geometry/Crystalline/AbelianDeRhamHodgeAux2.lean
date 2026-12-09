module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux1
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1Bicomplex
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.AffineScheme.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 2)

Constructs the column base-change isomorphism `prodColIso` on `A ×_R A`, the bicomplex column
projection `biColProj`, and the group equivalence `cohToCechGrp`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

def prodColIso (R : Type u) [CommRing R] (A : AbelianScheme (Spec (.of R)))
    {N : ℕ} (U' : ULift.{u} (Fin N) → A.toScheme.Opens)
    (hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty → IsAffineOpen (s.inf U'))
    (h0 : letI : A.toScheme.Over (Spec (.of R)) := ⟨A.toOver.hom⟩
      letI : Module R (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0) :=
        cohomologyBaseModule R A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 0
      Nonempty (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 0 ≃ₗ[R] R))
    {W : A.toScheme.Opens} (hW : IsAffineOpen W) :
    let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
    let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
    let _ : X.Over (Spec (.of R)) := ⟨π⟩
    let _ : Algebra R Γ(X, W) := sectionsAlgebraOver R X W
    let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
    let F_P := (Scheme.Modules.toSheaf P).obj (unitMod P)
    let C_X := (cechComplexFunctor U').obj ((sectionsBasePresheafFunctor R).obj (unitMod X))
    let C_W := (cechComplexFunctor U₂).obj ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj)
    { eC : ((forget₂ (ModuleCat.{u} Γ(X, W)) AddCommGrpCat.{u}).mapHomologicalComplex (.up ℕ)).obj
        (((ModuleCat.extendScalars (algebraMap R Γ(X, W))).mapHomologicalComplex (.up ℕ)).obj C_X) ≅
          C_W //
      ∀ (q : ℕ) (b : Γ(X, W)) (x : C_X.X q) (c : Fin (q + 1) → ULift.{u} (Fin N)),
        (Pi.π (fun d : Fin (q + 1) → ULift.{u} (Fin N) ↦
            ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj).obj (op (∏ᶜ fun j ↦ U₂ (d j)))) c).hom
          ((cechXIso U₂ ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ F_P.obj) q).hom.hom
            ((eC.hom.f q).hom (b ⊗ₜ[R] x))) =
          P.presheaf.map (homOfLE (leOfHom Limits.prod.fst :
              (p₁ ⁻¹ᵁ W ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤ p₁ ⁻¹ᵁ W)).op
              (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl b) *
            P.presheaf.map (homOfLE ((leOfHom Limits.prod.snd).trans
                (p₂.preimage_finite_product fun j ↦ U' (c j)).ge :
                  (p₁ ⁻¹ᵁ W ⨯ (∏ᶜ fun j ↦ U₂ (c j))) ≤
                    p₂ ⁻¹ᵁ (∏ᶜ fun j ↦ U' (c j)))).op
              ((p₂.app (∏ᶜ fun j ↦ U' (c j))).hom
                ((Pi.π (fun d : Fin (q + 1) → ULift.{u} (Fin N) ↦
                  ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j)))) c).hom
                    ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) q).hom.hom x))) } := by
  let X := A.toScheme; let π := A.toOver.hom; let P := (A.prod A).toScheme
  let p₁ : P ⟶ X := pullback.fst π π; let p₂ : P ⟶ X := pullback.snd π π
  letI : X.Over (Spec (.of R)) := ⟨π⟩
  let B := Γ(X, W); letI : Algebra R B := sectionsAlgebraOver R X W
  let Y := (p₁ ⁻¹ᵁ W).toScheme; let g : Y ⟶ X := (p₁ ⁻¹ᵁ W).ι ≫ p₂
  let πY : Y ⟶ Spec (.of B) := p₁.resLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ hW.isoSpec.hom
  letI : Y.Over (Spec (.of B)) := ⟨πY⟩
  have hPb : IsPullback g (Y ↘ Spec (.of B)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))) := (prod_baseChange_open R A h0 hW).1
  let U₂ : ULift.{u} (Fin N) → P.Opens := fun j ↦ p₂ ⁻¹ᵁ U' j
  let G_B := forget₂ (ModuleCat.{u} B) AddCommGrpCat.{u}
  let e₁ := (G_B.mapHomologicalComplex (.up ℕ)).mapIso
    (TauCeti.AlgebraicGeometry.cechComplexBaseChangeIso hPb U' (unitMod X) hU')
  let e₂a := (cechComplexFunctorMapIso (fun j ↦ g ⁻¹ᵁ U' j) G_B).app
    ((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X)))
  let e₂b := (cechComplexFunctor fun j ↦ g ⁻¹ᵁ U' j).mapIso
    (sectionsForgetIso B ((Scheme.Modules.pullback g).obj (unitMod X)))
  let e₃Presheaf : ((Scheme.Modules.pullback g).obj (unitMod X)).presheaf ≅ (unitMod Y).presheaf :=
    NatIso.ofComponents
      (fun V ↦ AddEquiv.toAddCommGrpIso
        { toFun := ((pullbackObjUnitIso g).hom.app V.unop)
          invFun := ((pullbackObjUnitIso g).inv.app V.unop)
          left_inv := fun x ↦ congrArg (fun φ : (Scheme.Modules.pullback g).obj (unitMod X) ⟶
            (Scheme.Modules.pullback g).obj (unitMod X) ↦ φ.app V.unop x) (pullbackObjUnitIso g).hom_inv_id
          right_inv := fun x ↦ congrArg (fun φ : unitMod Y ⟶ unitMod Y ↦
            φ.app V.unop x) (pullbackObjUnitIso g).inv_hom_id
          map_add' := map_add _ })
      (fun {V₁ V₂} i ↦ by
        ext x
        change ((pullbackObjUnitIso g).hom.app V₂.unop)
            (((Scheme.Modules.pullback g).obj (unitMod X)).presheaf.map i x) =
          (unitMod Y).presheaf.map i (((pullbackObjUnitIso g).hom.app V₁.unop) x)
        exact PresheafOfModules.naturality_apply (pullbackObjUnitIso g).hom.val i x)
  let e₃ := (cechComplexFunctor fun j ↦ g ⁻¹ᵁ U' j).mapIso e₃Presheaf
  have hUV : (fun i ↦ (TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).obj (U₂ i)) =
      fun j ↦ g ⁻¹ᵁ U' j := rfl
  let e₄ : (cechComplexFunctor fun j ↦ g ⁻¹ᵁ U' j).obj (unitMod Y).presheaf ≅
      (cechComplexFunctor U₂).obj ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).op ⋙ (unitMod Y).presheaf) :=
    eqToIso (by rw [← hUV]) ≪≫
      cechComplexCompIso (TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base) U₂ (unitMod Y).presheaf
        (fun _ _ ↦ inferInstance)
  let PO (O : P.Opens) : P.Opens := (prod.functor.obj (p₁ ⁻¹ᵁ W)).obj O
  let e₅Presheaf : (TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).op ⋙ (unitMod Y).presheaf ≅
      (prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ ((Scheme.Modules.toSheaf P).obj (unitMod P)).obj :=
    NatIso.ofComponents
      (fun O ↦
        haveI := prodCol_ι_isIso (p₁ ⁻¹ᵁ W) O.unop
        let i := asIso ((p₁ ⁻¹ᵁ W).ι.appLE (PO O.unop)
          ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O.unop) (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O.unop ⟨x.2, hx⟩))
        AddEquiv.toAddCommGrpIso
          { toFun := i.inv.hom, invFun := i.hom.hom
            left_inv := fun x ↦ ConcreteCategory.congr_hom i.inv_hom_id x
            right_inv := fun x ↦ ConcreteCategory.congr_hom i.hom_inv_id x
            map_add' := map_add _ })
      (fun {O₁ O₂} f ↦ by
        ext x
        have h1_iso := prodCol_ι_isIso (p₁ ⁻¹ᵁ W) O₁.unop
        have h2_iso := prodCol_ι_isIso (p₁ ⁻¹ᵁ W) O₂.unop
        have hnat := appLE_nat (p₁ ⁻¹ᵁ W).ι
          (leOfHom (Limits.prod.lift (homOfLE (leOfHom Limits.prod.fst))
            (homOfLE ((leOfHom Limits.prod.snd).trans f.unop.le))) : PO O₂.unop ≤ PO O₁.unop)
          ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).map f.unop).le
          (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O₁.unop ⟨x.2, hx⟩)
          (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O₂.unop ⟨x.2, hx⟩)
        let h1 := @asIso _ _ _ _ ((p₁ ⁻¹ᵁ W).ι.appLE (PO O₁.unop)
          ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O₁.unop) (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O₁.unop ⟨x.2, hx⟩)) h1_iso
        let h2 := @asIso _ _ _ _ ((p₁ ⁻¹ᵁ W).ι.appLE (PO O₂.unop)
          ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O₂.unop) (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O₂.unop ⟨x.2, hx⟩)) h2_iso
        have hinv : h1.inv ≫ P.presheaf.map ((prod.functor.obj (p₁ ⁻¹ᵁ W)).map f.unop).op =
            Y.presheaf.map (homOfLE ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).map f.unop).le).op ≫ h2.inv := by
          rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]; exact hnat
        exact (ConcreteCategory.congr_hom hinv x).symm)
  let e₅ := (cechComplexFunctor U₂).mapIso e₅Presheaf
  refine ⟨e₁ ≪≫ e₂a ≪≫ e₂b ≪≫ e₃ ≪≫ e₄ ≪≫ e₅, fun q b x c ↦ ?_⟩
  let O : P.Opens := ∏ᶜ fun j ↦ U₂ (c j)
  let V₀ : X.Opens := ∏ᶜ fun j ↦ U' (c j)
  have hι := prodCol_ι_isIso (p₁ ⁻¹ᵁ W) O
  let ιApp := (p₁ ⁻¹ᵁ W).ι.appLE (PO O) ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O) (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O ⟨x.2, hx⟩)
  have := hι
  apply (ConcreteCategory.bijective_of_isIso ιApp).injective
  have hb_app : ((Y.baseRingToStructurePresheaf B).app (op ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O))).hom b =
      ιApp.hom (P.presheaf.map (homOfLE (leOfHom Limits.prod.fst : PO O ≤ p₁ ⁻¹ᵁ W)).op
        (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl b)) := by
    have hcomp : (Scheme.ΓSpecIso (.of B)).inv ≫ πY.appTop =
        p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ (p₁ ⁻¹ᵁ W).ι.appLE (p₁ ⁻¹ᵁ W) ⊤ (by simp) := by
      have h0' := Scheme.Hom.ΓSpecIso_inv_comp_resLE_isoSpec_appLE p₁ hW (p₁ ⁻¹ᵁ W) le_rfl ⊤
      have heq : (p₁.resLE W (p₁ ⁻¹ᵁ W) le_rfl ≫ hW.isoSpec.hom).appLE ⊤ ⊤ le_top = πY.appTop :=
        Scheme.Hom.appLE_eq_app _
      rw [heq] at h0'; exact h0'
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE]
    have hle_top : (p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O ≤ ⊤ := le_top
    have hπ_nat : (Y ↘ Spec (.of B)).appLE ⊤ ((p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O) hle_top =
        πY.appTop ≫ Y.presheaf.map (homOfLE hle_top).op := by
      dsimp only [Scheme.Hom.appLE, Scheme.Hom.appTop]; rfl
    rw [ConcreteCategory.comp_apply, hπ_nat, ← ConcreteCategory.comp_apply,
      ← Category.assoc, hcomp, Category.assoc, ConcreteCategory.comp_apply]
    have hnat := appLE_nat (p₁ ⁻¹ᵁ W).ι (leOfHom Limits.prod.fst : PO O ≤ p₁ ⁻¹ᵁ W) hle_top
      (fun x _ ↦ x.2) (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O ⟨x.2, hx⟩)
    exact (ConcreteCategory.congr_hom hnat (p₁.appLE W (p₁ ⁻¹ᵁ W) le_rfl b)).symm
  let s : Γ(X, V₀) := (Pi.π (fun d : Fin (q + 1) → ULift.{u} (Fin N) ↦
    ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (d j)))) c).hom
      ((cechXIso U' ((sectionsBasePresheafFunctor R).obj (unitMod X)) q).hom.hom x)
  have hle_gV : (p₁ ⁻¹ᵁ W).ι ⁻¹ᵁ O ≤ g ⁻¹ᵁ V₀ :=
    ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).map (homOfLE (p₂.preimage_finite_product
      fun j ↦ U' (c j)).ge)).le
  have hs_app : Y.presheaf.map (homOfLE hle_gV).op ((g.app V₀).hom s) =
      ιApp.hom (P.presheaf.map (homOfLE ((leOfHom Limits.prod.snd).trans
        (p₂.preimage_finite_product fun j ↦ U' (c j)).ge : PO O ≤ p₂ ⁻¹ᵁ V₀)).op
          ((p₂.app V₀).hom s)) := by
    have hnat := appLE_nat (p₁ ⁻¹ᵁ W).ι
      ((leOfHom Limits.prod.snd).trans (p₂.preimage_finite_product _).ge : PO O ≤ p₂ ⁻¹ᵁ V₀) hle_gV
      le_rfl (fun x hx ↦ prodCol_PO_le (p₁ ⁻¹ᵁ W) O ⟨x.2, hx⟩)
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.comp_appLE, ConcreteCategory.comp_apply]
    exact (ConcreteCategory.congr_hom hnat ((p₂.app V₀).hom s)).symm
  rw [map_mul, ← hb_app, ← hs_app]
  have hpi := cechComplexBaseChangeIso_hom_f_π hPb U' (unitMod X) hU' q c
  let _ := sectionsBaseModule R (unitMod X) V₀
  let _ := sectionsBaseModule B ((Scheme.Modules.pullback g).obj (unitMod X)) (g ⁻¹ᵁ V₀)
  let _ := sectionsBaseModule B (unitMod Y) (g ⁻¹ᵁ V₀)
  let s_mod : Γ(unitMod X, V₀) := Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor V₀) s
  have hb_ext : ((TauCeti.AlgebraicGeometry.sectionsPullbackExtend hPb.toCommSq (unitMod X)).app (op V₀)).hom
      (b ⊗ₜ[R] s_mod) = b • g.pullbackSections (unitMod X) V₀ s_mod := by
    have htmul : (b ⊗ₜ[R] s_mod :
        (ModuleCat.extendScalars (algebraMap R B)).obj (((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op V₀))) =
        b • ((1 : B) ⊗ₜ[R] s_mod) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]; rfl
    rw [htmul]
    exact (((TauCeti.AlgebraicGeometry.sectionsPullbackExtend hPb.toCommSq (unitMod X)).app
      (op V₀)).hom.map_smul b ((1 : B) ⊗ₜ[R] s_mod)).trans (congrArg (b • ·)
      (TauCeti.AlgebraicGeometry.extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply
        hPb.toCommSq (unitMod X) (op V₀) s_mod))
  let t_mod : Γ(unitMod Y, g ⁻¹ᵁ V₀) :=
    Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor (g ⁻¹ᵁ V₀)) ((g.app V₀).hom s)
  have hsmul : (pullbackObjUnitIso g).hom.app (g ⁻¹ᵁ V₀) (b • g.pullbackSections (unitMod X) V₀ s_mod) =
      b • t_mod := by
    have hlin := (((sectionsBasePresheafFunctor B).map (pullbackObjUnitIso g).hom).app
      (op (g ⁻¹ᵁ V₀))).hom.map_smul b (g.pullbackSections (𝟙_ X.Modules) V₀ s_mod)
    exact hlin.trans (congrArg (b • ·) (Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε g V₀ s))
  let ιGrp : ((prod.functor.obj (p₁ ⁻¹ᵁ W)).op ⋙ ((Scheme.Modules.toSheaf P).obj (unitMod P)).obj).obj (op O) ⟶
      ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).op ⋙ (unitMod Y).presheaf).obj (op O) :=
    AddCommGrpCat.ofHom ιApp.hom.toAddMonoidHom
  change ((e₁.hom.f q ≫ e₂a.hom.f q ≫ e₂b.hom.f q ≫ e₃.hom.f q ≫ e₄.hom.f q ≫ e₅.hom.f q) ≫
      (cechXIso U₂ _ q).hom ≫ Pi.π _ c ≫ ιGrp).hom (b ⊗ₜ[R] x) = _
  simp only [Category.assoc]
  dsimp only [e₅, Functor.mapIso_hom]
  rw [cechComplexFunctor_map_f_comp_cechXIso_hom_π_assoc]
  have hcancel : e₅Presheaf.hom.app (op O) ≫ ιGrp = 𝟙 _ := by
    ext z; exact ConcreteCategory.congr_hom (@asIso _ _ _ _ ιApp hι).inv_hom_id z
  rw [hcancel, Category.comp_id]
  have he3 := cechComplexFunctor_map_f_π (fun j ↦ g ⁻¹ᵁ U' j)
    ((Scheme.Modules.pullback g).obj (unitMod X)).presheaf e₃Presheaf.hom q c
  have he2b := cechComplexFunctor_map_f_π (fun j ↦ g ⁻¹ᵁ U' j) _
    (sectionsForgetIso B ((Scheme.Modules.pullback g).obj (unitMod X))).hom q c
  have he2a := cechComplexFunctorMapIso_hom_app_f_π (fun j ↦ g ⁻¹ᵁ U' j) G_B
    ((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))) q c
  let z₀ := (e₁.hom.f q).hom (b ⊗ₜ[R] x)
  let z₁ := (e₂a.hom.f q).hom z₀
  let z₂ := (e₂b.hom.f q).hom z₁
  let z₃ := (e₃.hom.f q).hom z₂
  have hz₃ : (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
        (unitMod Y).presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom
      ((cechXIso (fun j ↦ g ⁻¹ᵁ U' j) (unitMod Y).presheaf q).hom.hom z₃) =
      ((unitMod Y).presheaf.map (homOfLE (g.preimage_finite_product fun j ↦ U' (c j)).ge).op).hom
        (b • t_mod) := by
    have s4 : (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          (unitMod Y).presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom
        ((cechXIso (fun j ↦ g ⁻¹ᵁ U' j) (unitMod Y).presheaf q).hom.hom z₃) =
        (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          (unitMod Y).presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₃ :=
      ConcreteCategory.congr_hom (cechXIso_hom_π (fun j ↦ g ⁻¹ᵁ U' j) (unitMod Y).presheaf q c) z₃
    have s3 : (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          (unitMod Y).presheaf.obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₃ =
        (e₃Presheaf.hom.app (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (c j)))).hom
          ((Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
            ((Scheme.Modules.pullback g).obj (unitMod X)).presheaf.obj
              (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₂) :=
      ConcreteCategory.congr_hom he3 z₂
    have s2b : (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          ((Scheme.Modules.pullback g).obj (unitMod X)).presheaf.obj
            (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₂ =
        ((sectionsForgetIso B ((Scheme.Modules.pullback g).obj (unitMod X))).hom.app
          (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (c j)))).hom
          ((Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
            (((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))) ⋙
              forget₂ (ModuleCat B) Ab).obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₁) :=
      ConcreteCategory.congr_hom he2b z₁
    have s2a : (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          (((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))) ⋙
            forget₂ (ModuleCat B) Ab).obj (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c).hom z₁ =
        (G_B.map (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
          ((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))).obj
            (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c)).hom z₀ :=
      ConcreteCategory.congr_hom he2a z₀
    have s1 : (G_B.map (Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
        ((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))).obj
          (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (a j)))) c)).hom z₀ =
        (((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))).map
            (homOfLE (g.preimage_finite_product fun j ↦ U' (c j)).ge).op).hom
          (((TauCeti.AlgebraicGeometry.sectionsPullbackExtend hPb.toCommSq (unitMod X)).app
              (op (∏ᶜ fun j ↦ U' (c j)))).hom
            (((ModuleCat.extendScalars (algebraMap R B)).map
                (Pi.π (fun a ↦ ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (a j)))) c)).hom
              (b ⊗ₜ[R] x))) :=
      ConcreteCategory.congr_hom hpi (b ⊗ₜ[R] x)
    rw [s4, s3, s2b, s2a, s1]
    erw [LinearMap.lTensor_tmul]
    have hs' : ((Pi.π (fun a : Fin (q + 1) → ULift.{u} (Fin N) ↦
        ((sectionsBasePresheafFunctor R).obj (unitMod X)).obj (op (∏ᶜ fun j ↦ U' (a j)))) c).hom x) = s := by
      dsimp only [s]; erw [← ConcreteCategory.comp_apply, cechXIso_hom_π]; rfl
    have hb_ext' : ((TauCeti.AlgebraicGeometry.sectionsPullbackExtend hPb.toCommSq (unitMod X)).app
        (op (∏ᶜ fun j ↦ U' (c j)))).hom (b ⊗ₜ[R] s) = b • g.pullbackSections (unitMod X) V₀ s_mod := by
      have hs0 : s_mod = s := by dsimp only [s_mod]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
      dsimp only [V₀] at hb_ext; rw [← hs0]; exact hb_ext
    rw [hs']
    erw [hb_ext']
    have h_step : (e₃Presheaf.hom.app (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (c j)))).hom
          (((sectionsForgetIso B ((Scheme.Modules.pullback g).obj (unitMod X))).hom.app
            (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (c j)))).hom
            ((((sectionsBasePresheafFunctor B).obj ((Scheme.Modules.pullback g).obj (unitMod X))).map
              (homOfLE (g.preimage_finite_product fun j ↦ U' (c j)).ge).op).hom
              (b • g.pullbackSections (unitMod X) V₀ s_mod))) =
        ((pullbackObjUnitIso g).hom.val.app (op (∏ᶜ fun j ↦ g ⁻¹ᵁ U' (c j))))
          ((((Scheme.Modules.pullback g).obj (unitMod X)).val.map
            (homOfLE (g.preimage_finite_product fun j ↦ U' (c j)).ge).op)
            (b • g.pullbackSections (unitMod X) V₀ s_mod)) := rfl
    rw [h_step]
    erw [PresheafOfModules.naturality_apply ((pullbackObjUnitIso g).hom.val) _ _, hsmul]
    rfl
  change (ConcreteCategory.hom (Pi.π (fun d : Fin (q + 1) → ULift.{u} (Fin N) ↦
      ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).op ⋙ (unitMod Y).presheaf).obj
        (op (∏ᶜ fun j ↦ U₂ (d j)))) c))
    ((cechXIso U₂ ((TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base).op ⋙ (unitMod Y).presheaf) q).hom.hom
      ((e₄.hom.f q).hom z₃)) = _
  dsimp only [e₄]
  refine (cech_comp_iso_pi_apply (TopologicalSpace.Opens.map (p₁ ⁻¹ᵁ W).ι.base) U₂
    (fun _ _ ↦ inferInstance) (fun j ↦ g ⁻¹ᵁ U' j) hUV (unitMod Y).presheaf q c (g ⁻¹ᵁ V₀)
    (g.preimage_finite_product fun j ↦ U' (c j)).ge hle_gV z₃ (b • t_mod) hz₃).trans ?_
  have ht0 : t_mod = (g.app V₀).hom s := by
    dsimp only [t_mod]; rw [Scheme.Modules.sectionsFunctor_ε]; rfl
  have hunit : ((unitMod Y).presheaf.map (homOfLE hle_gV).op).hom (b • t_mod) =
      (Y.presheaf.map (homOfLE hle_gV).op).hom
        (((Y.baseRingToStructurePresheaf B).app (op (g ⁻¹ᵁ V₀))).hom b * (g.app V₀).hom s) := by
    rw [ht0]; rfl
  rw [hunit, map_mul]
  erw [← ConcreteCategory.congr_hom ((Y.baseRingToStructurePresheaf B).naturality (homOfLE hle_gV).op) b]
  rfl

noncomputable def biColProj {Z : TopCat.{u}} {κ₁ κ₂ : Type u} (U' : κ₁ → TopologicalSpace.Opens Z)
    (V' : κ₂ → TopologicalSpace.Opens Z) (N : (TopologicalSpace.Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{u})
    (p : ℕ) (a : Fin (p + 1) → κ₁) :
    (cechBi U' V' N).X p ⟶ (cechComplexFunctor V').obj ((prod.functor.obj (∏ᶜ fun i ↦ U' (a i))).op ⋙ N) where
  f q := (cechXIso U' ((presheafCechComplex V' N).X q) p).hom ≫ Pi.π _ a
  comm' q q' _ := by
    have h := cechComplexFunctor_map_f_comp_cechXIso_hom_π U'
      ((presheafCechComplex V' N).d q q') p a
    dsimp only [cechBi, HomologicalComplex₂.flip, presheafCechComplex,
      Functor.comp_obj, Functor.whiskerLeft_app, HomologicalComplex.dNatTrans_app] at h ⊢
    erw [h, Category.assoc]

def cohToCechIso (R : Type u) [CommRing R] (P : Scheme.{u}) [P.Over (Spec (.of R))]
    {κ : Type u} (V : κ → P.Opens) (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (hcovV : ⨆ k, V k = ⊤) :
    ((cechComplexFunctor V).obj (unitMod P).presheaf).homology 1 ≅
      AddCommGrpCat.of (Cohomology (unitMod P) 1) :=
  let isoPre : (unitMod P).presheaf ≅ (unitMod P).presheaf :=
    (sectionsForgetIso R (unitMod P)).symm ≪≫ sectionsBasePresheafCompForget₂Iso R (unitMod P)
  HomologicalComplex.homologyMapIso ((cechComplexFunctor V).mapIso isoPre) 1 ≪≫
    homologyCechComplexIsoCohomology V hV hcovV (unitMod P) 1

def cohToCechGrp (R : Type u) [CommRing R] (P : Scheme.{u}) [P.Over (Spec (.of R))]
    {κ : Type u} (V : κ → P.Opens) (hV : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf V))
    (hcovV : ⨆ k, V k = ⊤) :
    Cohomology (unitMod P) 1 ≃+ ((cechComplexFunctor V).obj (unitMod P).presheaf).homology 1 :=
  (cohToCechIso R P V hV hcovV).symm.addCommGroupIsoToAddEquiv

lemma glueRowQGen {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (hcover : ⨆ i, U i = ⊤) (q : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ : ∀ V : X.Opens, (affineDeRhamComplex R X V).X q →+ F.obj.obj (op V))
    (hφ : ∀ {V₁ V₂ : X.Opens} (h : V₂ ≤ V₁) x, φ V₂ (((affineDeRhamRestriction R X h).f q).hom x) = F.obj.map (homOfLE h).op (φ V₁ x))
    (c : (cechDeRhamCol R X U 0).X q) (hc : ((cechDeRhamDelta R X U 0).f q).hom c = 0) :
    ∃! g : F.obj.obj (op ⊤), ∀ i : Fin N, F.obj.map (U i).leTop.op g =
      F.obj.map (homOfLE (hσ₀ U i).ge).op (φ (tupleOpen U (σ₀ i)) ((colProj (U := U) 0 q (σ₀ i)).hom c)) := by
  let glueSec (i : Fin N) := F.obj.map (homOfLE (hσ₀ U i).ge).op (φ (tupleOpen U (σ₀ i)) ((colProj (U := U) 0 q (σ₀ i)).hom c))
  refine F.existsUnique_gluing' U ⊤ (fun i ↦ (U i).leTop) (le_of_eq hcover.symm) glueSec fun i j ↦ ?_
  have hlt (a b : Fin N) (hab : a < b) :
      F.obj.map (homOfLE (inf_le_left : U a ⊓ U b ≤ U a)).op (glueSec a) =
        F.obj.map (homOfLE (inf_le_right : U a ⊓ U b ≤ U b)).op (glueSec b) := by
    let τ : OrderedTuple N 1 := ⟨![a, b], fun x y hxy ↦ by fin_cases x <;> fin_cases y <;> simp_all⟩
    have hτ0 : tupleFace τ 0 = σ₀ b := by ext k; fin_cases k; rfl
    have hτ1 : tupleFace τ 1 = σ₀ a := by ext k; fin_cases k; rfl
    have hdz : ((cechDeRhamDelta R X U 0).f q ≫ colProj (U := U) 1 q τ).hom c = 0 := by
      change (colProj (U := U) 1 q τ).hom (((cechDeRhamDelta R X U 0).f q).hom c) = 0; rw [hc, map_zero]
    have hsub : ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 0)).f q).hom ((colProj (U := U) 0 q (tupleFace τ 0)).hom c) =
        ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ 1)).f q).hom ((colProj (U := U) 0 q (tupleFace τ 1)).hom c) :=
      sub_eq_zero.mp ((ConcreteCategory.congr_hom (cechDelta_zero_proj_q U q τ) c).symm.trans hdz)
    have heqτ : tupleOpen U τ = U a ⊓ U b := by ext x; simp [tupleOpen, τ, Fin.forall_fin_two]
    have hcast {σ₁ σ₂ : OrderedTuple N 0} (heq : σ₁ = σ₂) (h₁ : U a ⊓ U b ≤ tupleOpen U σ₁) (h₂ : U a ⊓ U b ≤ tupleOpen U σ₂) :
        F.obj.map (homOfLE h₁).op (φ (tupleOpen U σ₁) ((colProj (U := U) 0 q σ₁).hom c)) = F.obj.map (homOfLE h₂).op (φ (tupleOpen U σ₂) ((colProj (U := U) 0 q σ₂).hom c)) := by
      subst heq; exact ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F.obj.map (op ψ)) (Subsingleton.elim _ _)) _
    have hl (k : Fin 2) (m : Fin N) (hσ : tupleFace τ k = σ₀ m) (hinf : U a ⊓ U b ≤ U m) :
        F.obj.map (homOfLE hinf).op (glueSec m) = F.obj.map (homOfLE heqτ.ge).op (φ (tupleOpen U τ) (((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U τ k)).f q).hom ((colProj (U := U) 0 q (tupleFace τ k)).hom c))) := by
      rw [hφ]; dsimp only [glueSec]; erw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp, ← op_comp]
      rw [show homOfLE hinf ≫ homOfLE (hσ₀ U m).ge = homOfLE ((heqτ.ge.trans (tupleOpen_le_tupleFace U τ k)).trans (le_of_eq (congrArg (tupleOpen U) hσ))) from Subsingleton.elim _ _,
        show homOfLE heqτ.ge ≫ homOfLE (tupleOpen_le_tupleFace U τ k) = homOfLE (heqτ.ge.trans (tupleOpen_le_tupleFace U τ k)) from Subsingleton.elim _ _]
      exact hcast hσ.symm _ _
    exact (hl 1 a hτ1 inf_le_left).trans ((congrArg (fun x ↦ F.obj.map (homOfLE heqτ.ge).op (φ (tupleOpen U τ) x)) hsub.symm).trans (hl 0 b hτ0 inf_le_right).symm)
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact hlt i j hij
  · rfl
  · have h' := congrArg (F.obj.map (homOfLE (inf_comm (a := U i) (b := U j)).le).op) (hlt j i hij).symm
    rw [← ConcreteCategory.comp_apply (F.obj.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op), ← F.obj.map_comp, ← ConcreteCategory.comp_apply (F.obj.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op), ← F.obj.map_comp] at h'
    exact (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F.obj.map (op ψ)) (Subsingleton.elim _ _)) _).trans (h'.trans (ConcreteCategory.congr_hom (congrArg (fun ψ ↦ F.obj.map (op ψ)) (Subsingleton.elim _ _)) _))

lemma glueRowQGen_sigma {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (q : ℕ) (F : TopCat.Sheaf AddCommGrpCat.{u} X)
    (φ : ∀ V : X.Opens, (affineDeRhamComplex R X V).X q →+ F.obj.obj (op V)) (c : (cechDeRhamCol R X U 0).X q) (g : F.obj.obj (op ⊤))
    (hg : ∀ i : Fin N, F.obj.map (U i).leTop.op g = F.obj.map (homOfLE (hσ₀ U i).ge).op (φ (tupleOpen U (σ₀ i)) ((colProj (U := U) 0 q (σ₀ i)).hom c)))
    (σ : OrderedTuple N 0) : φ (tupleOpen U σ) ((colProj (U := U) 0 q σ).hom c) = F.obj.map (tupleOpen U σ).leTop.op g := by
  let i := σ.1 0; have hσeq : σ = σ₀ i := by ext k; fin_cases k; rfl
  have hL : F.obj.map (homOfLE (hσ₀ U i).le).op (F.obj.map (U i).leTop.op g) = F.obj.map (tupleOpen U (σ₀ i)).leTop.op g := by erw [← ConcreteCategory.comp_apply, ← F.obj.map_comp]; rfl
  have hR : F.obj.map (homOfLE (hσ₀ U i).le).op (F.obj.map (homOfLE (hσ₀ U i).ge).op (φ (tupleOpen U (σ₀ i)) ((colProj (U := U) 0 q (σ₀ i)).hom c))) = φ (tupleOpen U (σ₀ i)) ((colProj (U := U) 0 q (σ₀ i)).hom c) := by
    erw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← op_comp]; rw [show (homOfLE (hσ₀ U i).le ≫ homOfLE (hσ₀ U i).ge : _ ⟶ _) = 𝟙 _ from Subsingleton.elim _ _, op_id, F.obj.map_id, ConcreteCategory.id_apply]
  rw [hσeq]; exact hR.symm.trans ((congrArg (F.obj.map (homOfLE (hσ₀ U i).le).op) (hg i)).symm.trans hL)

end Lib.HilbertModularForms.Geometry.Crystalline
