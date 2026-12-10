module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechCup
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechComponentPi
import Mathlib.Tactic.Lemma

/-!
# Independence of the Exposed Čech Identification from the Base Ring (Link 7b)

`exposedCechEquiv_changeBase`: for a scheme `X` lying over two base rings `R₁`, `R₂`, an affine
cover `U`, and Čech cycles of `𝒪_X` over `R₁` and over `R₂` with equal components, the classes in
`Hⁿ(X, 𝒪_X)` given by `exposedCechEquiv R₁ X U` and `exposedCechEquiv R₂ X U` agree.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ChangeBase

variable (X : Scheme.{0}) {ι : Type} (U : ι → X.Opens)

private abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def algToUnitPresheafIso (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) ⋙
        forget₂ (ModuleCat.{0} R) Ab ≅
      (unitMod X).presheaf :=
  Functor.isoWhiskerRight (structureAlgPresheafForgetIso R X) (forget₂ (ModuleCat.{0} R) Ab) ≪≫
    exposedSectionsForgetIso R (unitMod X)

private def cechAlgToAbIso (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    ((forget₂ (ModuleCat.{0} R) Ab).mapHomologicalComplex _).obj
        (cechAlgebraComplex U (structureAlgPresheaf R X)) ≅
      (cechComplexFunctor U).obj (unitMod X).presheaf :=
  (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{0} R) Ab)).app _ ≪≫
    (cechComplexFunctor U).mapIso (algToUnitPresheafIso X R)

private lemma cechAlgToAbIso_hom_f_π (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (a : Fin (n + 1) → ι)
    (c : (cechAlgebraComplex U (structureAlgPresheaf R X)).X n) :
    (Pi.π (fun a : Fin (n + 1) → ι ↦
        (unitMod X).presheaf.obj (op (∏ᶜ fun j ↦ U (a j)))) a)
      (((cechAlgToAbIso X U R).hom.f n) c) =
        (cechComponent a c : Γ(X, ∏ᶜ fun j ↦ U (a j))) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  have h1 := ConcreteCategory.congr_hom
    (cechComplexFunctor_map_f_π U (P ⋙ G) (algToUnitPresheafIso X R).hom n a)
    ((((cechComplexFunctorMapIso U G).hom.app P).f n) c)
  have h2 := ConcreteCategory.congr_hom
    (cechComplexFunctorMapIso_hom_app_f_π U G P n a) c
  change (Pi.π (fun a : Fin (n + 1) → ι ↦
        (unitMod X).presheaf.obj (op (∏ᶜ fun j ↦ U (a j)))) a)
      ((((cechComplexFunctor U).map (algToUnitPresheafIso X R).hom).f n)
        ((((cechComplexFunctorMapIso U G).hom.app P).f n) c)) = _
  erw [h1]
  change ((algToUnitPresheafIso X R).hom.app _)
      ((Pi.π (fun a : Fin (n + 1) → ι ↦
          (P ⋙ G).obj (op (∏ᶜ fun j ↦ U (a j)))) a)
        ((((cechComplexFunctorMapIso U G).hom.app P).f n) c)) = _
  erw [h2]
  exact (cechComponent_eq_π U (structureAlgPresheaf R X) a c).symm

private def cechHomologyToAbEquiv (R : Type) [CommRing R] [X.Over (Spec (.of R))] (n : ℕ) :
    (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n ≃+
      ((cechComplexFunctor U).obj (unitMod X).presheaf).homology n :=
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex U (structureAlgPresheaf R X)
  ((K.sc n).mapHomologyIso G).symm.addCommGroupIsoToAddEquiv.trans
    (HomologicalComplex.homologyMapIso (cechAlgToAbIso X U R) n).addCommGroupIsoToAddEquiv

private lemma exposedCechEquiv_eq_ab (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcov : ⨆ i, U i = ⊤) (n : ℕ)
    (x : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n) :
    exposedCechEquiv R X U hU hcov n x =
      (homologyCechComplexIsoCohomology U hU hcov
        (unitMod X) n).hom (cechHomologyToAbEquiv X U R n x) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex U (structureAlgPresheaf R X)
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let P₂ := (sectionsBasePresheafFunctor R).obj (unitMod X)
  let e : P₁ ≅ P₂ := structureAlgPresheafForgetIso R X
  change exposedHomologyCechLinearEquiv U hU hcov
      (unitMod X) n ((HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n).hom x) = _
  rw [exposedHomologyCechLinearEquiv_apply]
  congr 1
  have hnat : G.map (HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n) ≫
      ((((cechComplexFunctor U).obj P₂).sc n).mapHomologyIso G).inv =
      ((K.sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map
        ((cechComplexFunctor U).map e.hom)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hcomp : (G.mapHomologicalComplex _).map ((cechComplexFunctor U).map e.hom) ≫
      (cechComplexFunctorMapIso U G).hom.app P₂ ≫
      (cechComplexFunctor U).map (exposedSectionsForgetIso R (unitMod X)).hom =
      (cechAlgToAbIso X U R).hom := by
    rw [← Category.assoc]
    erw [(cechComplexFunctorMapIso U G).hom.naturality e.hom]
    rw [Category.assoc]
    erw [← (cechComplexFunctor U).map_comp]
    rfl
  have hH : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map
        ((cechComplexFunctor U).map e.hom)) n ≫
      HomologicalComplex.homologyMap ((cechComplexFunctorMapIso U G).hom.app P₂ ≫
        (cechComplexFunctor U).map (exposedSectionsForgetIso R (unitMod X)).hom) n =
      HomologicalComplex.homologyMap (cechAlgToAbIso X U R).hom n := by
    rw [← HomologicalComplex.homologyMap_comp, hcomp]
  have hx := congrArg (fun φ ↦ (HomologicalComplex.homologyMap
    ((cechComplexFunctorMapIso U G).hom.app P₂ ≫
      (cechComplexFunctor U).map
        (exposedSectionsForgetIso R (unitMod X)).hom) n) (φ x)) hnat
  have hx2 := congrArg (fun φ ↦ φ (((K.sc n).mapHomologyIso G).inv x)) hH
  change _ = (HomologicalComplex.homologyMap (cechAlgToAbIso X U R).hom n)
    ((((K.sc n).mapHomologyIso G).inv) x)
  exact hx.trans (by
    simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using hx2)

private def toAbCycle (R : Type) [CommRing R] [X.Over (Spec (.of R))] (n : ℕ)
    (z : (cechAlgebraComplex U (structureAlgPresheaf R X)).cycles n) :
    ((cechComplexFunctor U).obj (unitMod X).presheaf).cycles n :=
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex U (structureAlgPresheaf R X)
  (HomologicalComplex.cyclesMap (cechAlgToAbIso X U R).hom n) (((K.sc n).mapCyclesIso G).inv z)

private lemma cechHomologyToAbEquiv_homologyπ (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (z : (cechAlgebraComplex U (structureAlgPresheaf R X)).cycles n) :
    cechHomologyToAbEquiv X U R n
      (((cechAlgebraComplex U (structureAlgPresheaf R X)).homologyπ n).hom z) =
      (((cechComplexFunctor U).obj (unitMod X).presheaf).homologyπ n)
        (toAbCycle X U R n z) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex U (structureAlgPresheaf R X)
  have h1 := ConcreteCategory.congr_hom
    (ShortComplex.map_homologyπ_comp_mapHomologyIso_inv (K.sc n) G) z
  have h2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (cechAlgToAbIso X U R).hom n)
    (((K.sc n).mapCyclesIso G).inv z)
  simp only [ConcreteCategory.comp_apply] at h1 h2
  change (HomologicalComplex.homologyMap (cechAlgToAbIso X U R).hom n)
    ((((K.sc n).mapHomologyIso G).inv) ((K.homologyπ n).hom z)) = _
  exact (congrArg _ h1).trans h2

private lemma iCycles_toAbCycle (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (z : (cechAlgebraComplex U (structureAlgPresheaf R X)).cycles n) :
    (((cechComplexFunctor U).obj (unitMod X).presheaf).iCycles n) (toAbCycle X U R n z) =
      ((cechAlgToAbIso X U R).hom.f n)
        (((cechAlgebraComplex U (structureAlgPresheaf R X)).iCycles n).hom z) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex U (structureAlgPresheaf R X)
  have h1 := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cechAlgToAbIso X U R).hom n) (((K.sc n).mapCyclesIso G).inv z)
  have h2eq : ((K.sc n).mapCyclesIso G).inv ≫ ((K.sc n).map G).iCycles = G.map (K.sc n).iCycles := by
    rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
  have h2 := ConcreteCategory.congr_hom h2eq z
  exact h1.trans (congrArg ((cechAlgToAbIso X U R).hom.f n) h2)

/-- The Čech complex of `𝒪_X` for the cover `U`, over the base ring `R`. -/
abbrev cechAlgOver (R : Type) [CommRing R] (h : X.Over (Spec (.of R))) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  letI := h
  cechAlgebraComplex U (structureAlgPresheaf R X)

private lemma cechAlgToAbIso_hom_f_eq_of_components (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂))) (n : ℕ)
    (c₁ : (cechAlgOver X U R₁ h₁).X n) (c₂ : (cechAlgOver X U R₂ h₂).X n)
    (h : ∀ a, (cechComponent a c₂ : Γ(X, ∏ᶜ fun j ↦ U (a j))) = cechComponent a c₁) :
    ((@cechAlgToAbIso X ι U R₂ _ h₂).hom.f n) c₂ =
      ((@cechAlgToAbIso X ι U R₁ _ h₁).hom.f n) c₁ := by
  let _ := h₁
  have hinv_hom : ((cechAlgToAbIso X U R₁).inv.f n) ≫ ((cechAlgToAbIso X U R₁).hom.f n) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun φ ↦ φ.f n) (cechAlgToAbIso X U R₁).inv_hom_id
  have hhom_inv : ((cechAlgToAbIso X U R₁).hom.f n) ≫ ((cechAlgToAbIso X U R₁).inv.f n) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun φ ↦ φ.f n) (cechAlgToAbIso X U R₁).hom_inv_id
  apply (ConcreteCategory.bijective_of_isIso ((cechAlgToAbIso X U R₁).inv.f n)).1
  have h1 : (((cechAlgToAbIso X U R₁).inv.f n) (((cechAlgToAbIso X U R₁).hom.f n) c₁)) = c₁ :=
    ConcreteCategory.congr_hom hhom_inv c₁
  rw [h1]
  apply cechCochain_ext
  intro a
  let c₂' : (cechAlgOver X U R₁ h₁).X n :=
    ((cechAlgToAbIso X U R₁).inv.f n) (((@cechAlgToAbIso X ι U R₂ _ h₂).hom.f n) c₂)
  change (cechComponent a c₂' : Γ(X, ∏ᶜ fun j ↦ U (a j))) = cechComponent a c₁
  rw [← cechAlgToAbIso_hom_f_π X U R₁ n a c₂']
  have h2 : ((cechAlgToAbIso X U R₁).hom.f n) c₂' = ((@cechAlgToAbIso X ι U R₂ _ h₂).hom.f n) c₂ :=
    ConcreteCategory.congr_hom hinv_hom _
  rw [h2, @cechAlgToAbIso_hom_f_π X ι U R₂ _ h₂ n a c₂]
  exact h a

private lemma toAbCycle_eq_of_components (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂))) (n : ℕ)
    (z₁ : (cechAlgOver X U R₁ h₁).cycles n) (z₂ : (cechAlgOver X U R₂ h₂).cycles n)
    (h : ∀ a, (cechComponent a (((cechAlgOver X U R₂ h₂).iCycles n).hom z₂) :
        Γ(X, ∏ᶜ fun j ↦ U (a j))) =
      cechComponent a (((cechAlgOver X U R₁ h₁).iCycles n).hom z₁)) :
    @toAbCycle X ι U R₂ _ h₂ n z₂ = @toAbCycle X ι U R₁ _ h₁ n z₁ := by
  apply (AddCommGrpCat.mono_iff_injective
    (((cechComplexFunctor U).obj (unitMod X).presheaf).iCycles n)).mp inferInstance
  show (((cechComplexFunctor U).obj (unitMod X).presheaf).iCycles n)
      (@toAbCycle X ι U R₂ _ h₂ n z₂) =
    (((cechComplexFunctor U).obj (unitMod X).presheaf).iCycles n)
      (@toAbCycle X ι U R₁ _ h₁ n z₁)
  rw [@iCycles_toAbCycle X ι U R₂ _ h₂, @iCycles_toAbCycle X ι U R₁ _ h₁]
  exact cechAlgToAbIso_hom_f_eq_of_components X U R₁ R₂ h₁ h₂ n _ _ h

/-- **Base-ring independence of the exposed Čech identification.** -/
theorem exposedCechEquiv_changeBase (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂)))
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcov : ⨆ i, U i = ⊤) (n : ℕ)
    (z₁ : (cechAlgOver X U R₁ h₁).cycles n) (z₂ : (cechAlgOver X U R₂ h₂).cycles n)
    (h : ∀ a, (cechComponent a (((cechAlgOver X U R₂ h₂).iCycles n).hom z₂) :
        Γ(X, ∏ᶜ fun j ↦ U (a j))) =
      cechComponent a (((cechAlgOver X U R₁ h₁).iCycles n).hom z₁)) :
    @exposedCechEquiv R₂ _ X h₂ ι U hU hcov n (((cechAlgOver X U R₂ h₂).homologyπ n).hom z₂) =
      @exposedCechEquiv R₁ _ X h₁ ι U hU hcov n
        (((cechAlgOver X U R₁ h₁).homologyπ n).hom z₁) := by
  rw [@exposedCechEquiv_eq_ab X ι U R₂ _ h₂ hU hcov n,
    @exposedCechEquiv_eq_ab X ι U R₁ _ h₁ hU hcov n]
  congr 1
  rw [@cechHomologyToAbEquiv_homologyπ X ι U R₂ _ h₂, @cechHomologyToAbEquiv_homologyπ X ι U R₁ _ h₁]
  congr 1
  exact toAbCycle_eq_of_components X U R₁ R₂ h₁ h₂ n z₁ z₂ h

end ChangeBase

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
