module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ExposedCechOps
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechComponentPi
import Mathlib.Tactic.Lemma

/-!
# Independence of Čech Cup Product from the Base Ring

Proves that `exposedCohomologyOne`, `exposedCohomologyCup`, and `exposedIterCupRing` on a scheme `X` depend only on
`X` and its structure sheaf `𝒪_X`, not on the choice of base ring `R` over which `X` lies:
1. `exposedCohomologyOne_changeBase`: `exposedCohomologyOne R₂ X = exposedCohomologyOne R₁ X`.
2. `exposedCohomologyCup_changeBase`: `exposedCohomologyCup R₂ X p q n h u v = exposedCohomologyCup R₁ X p q n h u v`.
3. `exposedIterCupRing_changeBase`: `exposedIterCupRing R₂ X d x = exposedIterCupRing R₁ X d x`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ChangeBase

variable (X : Scheme.{0}) [CompactSpace X]

private abbrev unitMod : X.Modules := SheafOfModules.unit X.ringCatSheaf

private def algToUnitPresheafIso (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) ⋙
        forget₂ (ModuleCat.{0} R) Ab ≅
      (unitMod X).presheaf :=
  Functor.isoWhiskerRight (structureAlgPresheafForgetIso R X) (forget₂ (ModuleCat.{0} R) Ab) ≪≫
    exposedSectionsForgetIso R (unitMod X)

private def cechAlgToAbIso (R : Type) [CommRing R] [X.Over (Spec (.of R))] :
    ((forget₂ (ModuleCat.{0} R) Ab).mapHomologicalComplex _).obj
        (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)) ≅
      (cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf :=
  (cechComplexFunctorMapIso (canonCover X) (forget₂ (ModuleCat.{0} R) Ab)).app _ ≪≫
    (cechComplexFunctor (canonCover X)).mapIso (algToUnitPresheafIso X R)

private lemma cechAlgToAbIso_hom_f_π (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (a : Fin (n + 1) → canonCoverIdx X)
    (c : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).X n) :
    (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
        (unitMod X).presheaf.obj (op (∏ᶜ fun j ↦ canonCover X (a j)))) a)
      (((cechAlgToAbIso X R).hom.f n) c) =
        (cechComponent a c : Γ(X, ∏ᶜ fun j ↦ canonCover X (a j))) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  have h1 := ConcreteCategory.congr_hom
    (cechComplexFunctor_map_f_π (canonCover X) (P ⋙ G) (algToUnitPresheafIso X R).hom n a)
    ((((cechComplexFunctorMapIso (canonCover X) G).hom.app P).f n) c)
  have h2 := ConcreteCategory.congr_hom
    (cechComplexFunctorMapIso_hom_app_f_π (canonCover X) G P n a) c
  change (Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
        (unitMod X).presheaf.obj (op (∏ᶜ fun j ↦ canonCover X (a j)))) a)
      ((((cechComplexFunctor (canonCover X)).map (algToUnitPresheafIso X R).hom).f n)
        ((((cechComplexFunctorMapIso (canonCover X) G).hom.app P).f n) c)) = _
  erw [h1]
  change ((algToUnitPresheafIso X R).hom.app _)
      ((Pi.π (fun a : Fin (n + 1) → canonCoverIdx X ↦
          (P ⋙ G).obj (op (∏ᶜ fun j ↦ canonCover X (a j)))) a)
        ((((cechComplexFunctorMapIso (canonCover X) G).hom.app P).f n) c)) = _
  erw [h2]
  exact (cechComponent_eq_π (canonCover X) (structureAlgPresheaf R X) a c).symm

private def cechHomologyToAbEquiv (R : Type) [CommRing R] [X.Over (Spec (.of R))] (n : ℕ) :
    (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).homology n ≃+
      ((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).homology n :=
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)
  ((K.sc n).mapHomologyIso G).symm.addCommGroupIsoToAddEquiv.trans
    (HomologicalComplex.homologyMapIso (cechAlgToAbIso X R) n).addCommGroupIsoToAddEquiv

private lemma exposedCechEquiv_eq_ab (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    [IsSeparated (X ↘ Spec (.of R))] (n : ℕ)
    (x : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).homology n) :
    exposedCechEquiv R X (canonCover X) (canonCover_affine R X) (canonCover_iSup X) n x =
      (homologyCechComplexIsoCohomology (canonCover X) (canonCover_affine R X) (canonCover_iSup X)
        (unitMod X) n).hom (cechHomologyToAbEquiv X R n x) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let P₂ := (sectionsBasePresheafFunctor R).obj (unitMod X)
  let e : P₁ ≅ P₂ := structureAlgPresheafForgetIso R X
  change exposedHomologyCechLinearEquiv (canonCover X) (canonCover_affine R X) (canonCover_iSup X)
      (unitMod X) n ((HomologicalComplex.homologyMap ((cechComplexFunctor (canonCover X)).map e.hom) n).hom x) = _
  rw [exposedHomologyCechLinearEquiv_apply]
  congr 1
  have hnat : G.map (HomologicalComplex.homologyMap ((cechComplexFunctor (canonCover X)).map e.hom) n) ≫
      ((((cechComplexFunctor (canonCover X)).obj P₂).sc n).mapHomologyIso G).inv =
      ((K.sc n).mapHomologyIso G).inv ≫
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map
        ((cechComplexFunctor (canonCover X)).map e.hom)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hcomp : (G.mapHomologicalComplex _).map ((cechComplexFunctor (canonCover X)).map e.hom) ≫
      (cechComplexFunctorMapIso (canonCover X) G).hom.app P₂ ≫
      (cechComplexFunctor (canonCover X)).map (exposedSectionsForgetIso R (unitMod X)).hom =
      (cechAlgToAbIso X R).hom := by
    rw [← Category.assoc]
    erw [(cechComplexFunctorMapIso (canonCover X) G).hom.naturality e.hom]
    rw [Category.assoc]
    erw [← (cechComplexFunctor (canonCover X)).map_comp]
    rfl
  have hH : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map
        ((cechComplexFunctor (canonCover X)).map e.hom)) n ≫
      HomologicalComplex.homologyMap ((cechComplexFunctorMapIso (canonCover X) G).hom.app P₂ ≫
        (cechComplexFunctor (canonCover X)).map (exposedSectionsForgetIso R (unitMod X)).hom) n =
      HomologicalComplex.homologyMap (cechAlgToAbIso X R).hom n := by
    rw [← HomologicalComplex.homologyMap_comp, hcomp]
  have hx := congrArg (fun φ ↦ (HomologicalComplex.homologyMap
    ((cechComplexFunctorMapIso (canonCover X) G).hom.app P₂ ≫
      (cechComplexFunctor (canonCover X)).map
        (exposedSectionsForgetIso R (unitMod X)).hom) n) (φ x)) hnat
  have hx2 := congrArg (fun φ ↦ φ (((K.sc n).mapHomologyIso G).inv x)) hH
  change _ = (HomologicalComplex.homologyMap (cechAlgToAbIso X R).hom n)
    ((((K.sc n).mapHomologyIso G).inv) x)
  exact hx.trans (by
    simpa only [HomologicalComplex.homologyMap_comp, ConcreteCategory.comp_apply] using hx2)

private def toAbCycle (R : Type) [CommRing R] [X.Over (Spec (.of R))] (n : ℕ)
    (z : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).cycles n) :
    ((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).cycles n :=
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)
  (HomologicalComplex.cyclesMap (cechAlgToAbIso X R).hom n) (((K.sc n).mapCyclesIso G).inv z)

private lemma cechHomologyToAbEquiv_homologyπ (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (z : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).cycles n) :
    cechHomologyToAbEquiv X R n
      (((cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).homologyπ n).hom z) =
      (((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).homologyπ n)
        (toAbCycle X R n z) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)
  have h1 := ConcreteCategory.congr_hom
    (ShortComplex.map_homologyπ_comp_mapHomologyIso_inv (K.sc n) G) z
  have h2 := ConcreteCategory.congr_hom
    (HomologicalComplex.homologyπ_naturality (cechAlgToAbIso X R).hom n)
    (((K.sc n).mapCyclesIso G).inv z)
  simp only [ConcreteCategory.comp_apply] at h1 h2
  change (HomologicalComplex.homologyMap (cechAlgToAbIso X R).hom n)
    ((((K.sc n).mapHomologyIso G).inv) ((K.homologyπ n).hom z)) = _
  exact (congrArg _ h1).trans h2

private lemma iCycles_toAbCycle (R : Type) [CommRing R] [X.Over (Spec (.of R))]
    (n : ℕ) (z : (cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).cycles n) :
    (((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).iCycles n) (toAbCycle X R n z) =
      ((cechAlgToAbIso X R).hom.f n)
        (((cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)).iCycles n).hom z) := by
  let G := forget₂ (ModuleCat.{0} R) Ab
  let K := cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)
  have h1 := ConcreteCategory.congr_hom
    (HomologicalComplex.cyclesMap_i (cechAlgToAbIso X R).hom n) (((K.sc n).mapCyclesIso G).inv z)
  have h2eq : ((K.sc n).mapCyclesIso G).inv ≫ ((K.sc n).map G).iCycles = G.map (K.sc n).iCycles := by
    rw [← ShortComplex.mapCyclesIso_hom_iCycles, Iso.inv_hom_id_assoc]
  have h2 := ConcreteCategory.congr_hom h2eq z
  exact h1.trans (congrArg ((cechAlgToAbIso X R).hom.f n) h2)

private abbrev cechAlgOver (R : Type) [CommRing R] (h : X.Over (Spec (.of R))) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  letI := h
  cechAlgebraComplex (canonCover X) (structureAlgPresheaf R X)

private lemma cechAlgToAbIso_hom_f_eq_of_components (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂))) (n : ℕ)
    (c₁ : (cechAlgOver X R₁ h₁).X n) (c₂ : (cechAlgOver X R₂ h₂).X n)
    (h : ∀ a, (cechComponent a c₂ : Γ(X, ∏ᶜ fun j ↦ canonCover X (a j))) = cechComponent a c₁) :
    ((@cechAlgToAbIso X _ R₂ _ h₂).hom.f n) c₂ =
      ((@cechAlgToAbIso X _ R₁ _ h₁).hom.f n) c₁ := by
  let _ := h₁
  have hinv_hom : ((cechAlgToAbIso X R₁).inv.f n) ≫ ((cechAlgToAbIso X R₁).hom.f n) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun φ ↦ φ.f n) (cechAlgToAbIso X R₁).inv_hom_id
  have hhom_inv : ((cechAlgToAbIso X R₁).hom.f n) ≫ ((cechAlgToAbIso X R₁).inv.f n) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun φ ↦ φ.f n) (cechAlgToAbIso X R₁).hom_inv_id
  apply (ConcreteCategory.bijective_of_isIso ((cechAlgToAbIso X R₁).inv.f n)).1
  have h1 : (((cechAlgToAbIso X R₁).inv.f n) (((cechAlgToAbIso X R₁).hom.f n) c₁)) = c₁ :=
    ConcreteCategory.congr_hom hhom_inv c₁
  rw [h1]
  apply cechCochain_ext
  intro a
  let c₂' : (cechAlgOver X R₁ h₁).X n :=
    ((cechAlgToAbIso X R₁).inv.f n) (((@cechAlgToAbIso X _ R₂ _ h₂).hom.f n) c₂)
  change (cechComponent a c₂' : Γ(X, ∏ᶜ fun j ↦ canonCover X (a j))) = cechComponent a c₁
  rw [← cechAlgToAbIso_hom_f_π X R₁ n a c₂']
  have h2 : ((cechAlgToAbIso X R₁).hom.f n) c₂' = ((@cechAlgToAbIso X _ R₂ _ h₂).hom.f n) c₂ :=
    ConcreteCategory.congr_hom hinv_hom _
  rw [h2, @cechAlgToAbIso_hom_f_π X _ R₂ _ h₂ n a c₂]
  exact h a

private lemma toAbCycle_eq_of_components (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂))) (n : ℕ)
    (z₁ : (cechAlgOver X R₁ h₁).cycles n) (z₂ : (cechAlgOver X R₂ h₂).cycles n)
    (h : ∀ a, (cechComponent a (((cechAlgOver X R₂ h₂).iCycles n).hom z₂) :
        Γ(X, ∏ᶜ fun j ↦ canonCover X (a j))) =
      cechComponent a (((cechAlgOver X R₁ h₁).iCycles n).hom z₁)) :
    @toAbCycle X _ R₂ _ h₂ n z₂ = @toAbCycle X _ R₁ _ h₁ n z₁ := by
  apply (AddCommGrpCat.mono_iff_injective
    (((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).iCycles n)).mp inferInstance
  show (((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).iCycles n)
      (@toAbCycle X _ R₂ _ h₂ n z₂) =
    (((cechComplexFunctor (canonCover X)).obj (unitMod X).presheaf).iCycles n)
      (@toAbCycle X _ R₁ _ h₁ n z₁)
  rw [@iCycles_toAbCycle X _ R₂ _ h₂, @iCycles_toAbCycle X _ R₁ _ h₁]
  exact cechAlgToAbIso_hom_f_eq_of_components X R₁ R₂ h₁ h₂ n _ _ h

/-- `exposedCohomologyOne` is independent of the base ring `R`. -/
theorem exposedCohomologyOne_changeBase (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂)))
    (hs₁ : @IsSeparated _ _ (X ↘ Spec (.of R₁))) (hs₂ : @IsSeparated _ _ (X ↘ Spec (.of R₂))) :
    @exposedCohomologyOne R₂ _ X h₂ _ hs₂ = @exposedCohomologyOne R₁ _ X h₁ _ hs₁ := by
  have ha₁ : ∀ s : Finset (canonCoverIdx X), s.Nonempty → IsAffineOpen (s.inf (canonCover X)) := by
    let _ := h₁; have _ := hs₁; exact canonCover_affine R₁ X
  have ha₂ : ∀ s : Finset (canonCoverIdx X), s.Nonempty → IsAffineOpen (s.inf (canonCover X)) := by
    let _ := h₂; have _ := hs₂; exact canonCover_affine R₂ X
  rw [@exposedCohomologyOne_eq R₂ _ X h₂ _ hs₂, @exposedCohomologyOne_eq R₁ _ X h₁ _ hs₁]
  change @exposedCechEquiv R₂ _ X h₂ _ (canonCover X) ha₂ (canonCover_iSup X) 0
      (cechOneHomology (canonCover X) (@structureAlgPresheaf R₂ _ X h₂)) =
    @exposedCechEquiv R₁ _ X h₁ _ (canonCover X) ha₁ (canonCover_iSup X) 0
      (cechOneHomology (canonCover X) (@structureAlgPresheaf R₁ _ X h₁))
  rw [@exposedCechEquiv_eq_ab X _ R₂ _ h₂ hs₂ 0,
    @exposedCechEquiv_eq_ab X _ R₁ _ h₁ hs₁ 0]
  congr 1
  simp only [cechOneHomology_def, @cechHomologyToAbEquiv_homologyπ X _ R₂ _ h₂,
    @cechHomologyToAbEquiv_homologyπ X _ R₁ _ h₁]
  congr 1
  refine toAbCycle_eq_of_components X R₁ R₂ h₁ h₂ 0 _ _ fun a ↦ ?_
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, cechComponent_cechOne]; rfl

/-- `exposedCohomologyCup` is independent of the base ring `R`. -/
theorem exposedCohomologyCup_changeBase (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂)))
    (hs₁ : @IsSeparated _ _ (X ↘ Spec (.of R₁))) (hs₂ : @IsSeparated _ _ (X ↘ Spec (.of R₂)))
    {p q n : ℕ} (h : p + q = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) q) :
    @exposedCohomologyCup R₂ _ X h₂ _ hs₂ p q n h u v = @exposedCohomologyCup R₁ _ X h₁ _ hs₁ p q n h u v := by
  have ha₁ : ∀ s : Finset (canonCoverIdx X), s.Nonempty → IsAffineOpen (s.inf (canonCover X)) := by
    let _ := h₁; have _ := hs₁; exact canonCover_affine R₁ X
  have ha₂ : ∀ s : Finset (canonCoverIdx X), s.Nonempty → IsAffineOpen (s.inf (canonCover X)) := by
    let _ := h₂; have _ := hs₂; exact canonCover_affine R₂ X
  let e₁ (k : ℕ) := @exposedCechEquiv R₁ _ X h₁ _ (canonCover X) ha₁ (canonCover_iSup X) k
  let e₂ (k : ℕ) := @exposedCechEquiv R₂ _ X h₂ _ (canonCover X) ha₂ (canonCover_iSup X) k
  let K₁ := cechAlgOver X R₁ h₁
  let K₂ := cechAlgOver X R₂ h₂
  have hinv_hom (k : ℕ) :
      ((@cechAlgToAbIso X _ R₁ _ h₁).inv.f k) ≫ ((@cechAlgToAbIso X _ R₁ _ h₁).hom.f k) = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun φ ↦ φ.f k) (@cechAlgToAbIso X _ R₁ _ h₁).inv_hom_id
  obtain ⟨zu, hzu⟩ := K₂.moduleCat_homologyπ_surjective p ((e₂ p).symm u)
  obtain ⟨zv, hzv⟩ := K₂.moduleCat_homologyπ_surjective q ((e₂ q).symm v)
  let cU₁ : K₁.X p := ((@cechAlgToAbIso X _ R₁ _ h₁).inv.f p)
    (((@cechAlgToAbIso X _ R₂ _ h₂).hom.f p) ((K₂.iCycles p).hom zu))
  let cV₁ : K₁.X q := ((@cechAlgToAbIso X _ R₁ _ h₁).inv.f q)
    (((@cechAlgToAbIso X _ R₂ _ h₂).hom.f q) ((K₂.iCycles q).hom zv))
  have hcU₁_d : (K₁.d p (p + 1)).hom cU₁ = 0 := by
    let e := (@cechAlgToAbIso X _ R₂ _ h₂).hom ≫ (@cechAlgToAbIso X _ R₁ _ h₁).inv
    have hcomm := ConcreteCategory.congr_hom (e.comm p (p + 1)) ((K₂.iCycles p).hom zu)
    change (K₁.d p (p + 1)).hom ((e.f p) ((K₂.iCycles p).hom zu)) =
      (e.f (p + 1)) ((K₂.d p (p + 1)).hom ((K₂.iCycles p).hom zu)) at hcomm
    rw [HomologicalComplex.moduleCat_d_iCycles_apply, map_zero] at hcomm
    exact hcomm
  have hcV₁_d : (K₁.d q (q + 1)).hom cV₁ = 0 := by
    let e := (@cechAlgToAbIso X _ R₂ _ h₂).hom ≫ (@cechAlgToAbIso X _ R₁ _ h₁).inv
    have hcomm := ConcreteCategory.congr_hom (e.comm q (q + 1)) ((K₂.iCycles q).hom zv)
    change (K₁.d q (q + 1)).hom ((e.f q) ((K₂.iCycles q).hom zv)) =
      (e.f (q + 1)) ((K₂.d q (q + 1)).hom ((K₂.iCycles q).hom zv)) at hcomm
    rw [HomologicalComplex.moduleCat_d_iCycles_apply, map_zero] at hcomm
    exact hcomm
  let zu₁ : K₁.cycles p := K₁.moduleCatCyclesMk cU₁ (p + 1) (by simp) hcU₁_d
  let zv₁ : K₁.cycles q := K₁.moduleCatCyclesMk cV₁ (q + 1) (by simp) hcV₁_d
  have hU_eq (b : Fin (p + 1) → canonCoverIdx X) :
      (cechComponent b ((K₂.iCycles p).hom zu) : Γ(X, ∏ᶜ fun j ↦ canonCover X (b j))) =
        cechComponent b ((K₁.iCycles p).hom zu₁) := by
    rw [show (K₁.iCycles p).hom zu₁ = cU₁ from HomologicalComplex.iCycles_moduleCatCyclesMk ..,
      ← @cechAlgToAbIso_hom_f_π X _ R₁ _ h₁ p b cU₁, ← @cechAlgToAbIso_hom_f_π X _ R₂ _ h₂ p b]
    congr 1
    exact (ConcreteCategory.congr_hom (hinv_hom p) _).symm
  have hV_eq (b : Fin (q + 1) → canonCoverIdx X) :
      (cechComponent b ((K₂.iCycles q).hom zv) : Γ(X, ∏ᶜ fun j ↦ canonCover X (b j))) =
        cechComponent b ((K₁.iCycles q).hom zv₁) := by
    rw [show (K₁.iCycles q).hom zv₁ = cV₁ from HomologicalComplex.iCycles_moduleCatCyclesMk ..,
      ← @cechAlgToAbIso_hom_f_π X _ R₁ _ h₁ q b cV₁, ← @cechAlgToAbIso_hom_f_π X _ R₂ _ h₂ q b]
    congr 1
    exact (ConcreteCategory.congr_hom (hinv_hom q) _).symm
  have hzu₁ : (K₁.homologyπ p).hom zu₁ = (e₁ p).symm u := by
    apply (e₁ p).injective; rw [(e₁ p).apply_symm_apply]
    rw [show u = e₂ p ((K₂.homologyπ p).hom zu) by rw [hzu, (e₂ p).apply_symm_apply]]
    rw [@exposedCechEquiv_eq_ab X _ R₁ _ h₁ hs₁ p,
      @exposedCechEquiv_eq_ab X _ R₂ _ h₂ hs₂ p]
    congr 1
    rw [@cechHomologyToAbEquiv_homologyπ X _ R₁ _ h₁ p zu₁,
      @cechHomologyToAbEquiv_homologyπ X _ R₂ _ h₂ p zu]
    congr 1
    exact (toAbCycle_eq_of_components X R₁ R₂ h₁ h₂ p zu₁ zu hU_eq).symm
  have hzv₁ : (K₁.homologyπ q).hom zv₁ = (e₁ q).symm v := by
    apply (e₁ q).injective; rw [(e₁ q).apply_symm_apply]
    rw [show v = e₂ q ((K₂.homologyπ q).hom zv) by rw [hzv, (e₂ q).apply_symm_apply]]
    rw [@exposedCechEquiv_eq_ab X _ R₁ _ h₁ hs₁ q,
      @exposedCechEquiv_eq_ab X _ R₂ _ h₂ hs₂ q]
    congr 1
    rw [@cechHomologyToAbEquiv_homologyπ X _ R₁ _ h₁ q zv₁,
      @cechHomologyToAbEquiv_homologyπ X _ R₂ _ h₂ q zv]
    congr 1
    exact (toAbCycle_eq_of_components X R₁ R₂ h₁ h₂ q zv₁ zv hV_eq).symm
  rw [@exposedCohomologyCup_eq R₂ _ X h₂ _ hs₂, @exposedCohomologyCup_eq R₁ _ X h₁ _ hs₁]
  change e₂ n (cechCupHomology (canonCover X) (@structureAlgPresheaf R₂ _ X h₂) p q n h
      ((e₂ p).symm u) ((e₂ q).symm v)) =
    e₁ n (cechCupHomology (canonCover X) (@structureAlgPresheaf R₁ _ X h₁) p q n h
      ((e₁ p).symm u) ((e₁ q).symm v))
  rw [← hzu, ← hzv, ← hzu₁, ← hzv₁, cechCupHomology_homologyπ, cechCupHomology_homologyπ]
  rw [@exposedCechEquiv_eq_ab X _ R₂ _ h₂ hs₂ n,
    @exposedCechEquiv_eq_ab X _ R₁ _ h₁ hs₁ n]
  congr 1
  rw [@cechHomologyToAbEquiv_homologyπ X _ R₂ _ h₂ n,
    @cechHomologyToAbEquiv_homologyπ X _ R₁ _ h₁ n]
  congr 1
  refine toAbCycle_eq_of_components X R₁ R₂ h₁ h₂ n _ _ fun a ↦ ?_
  simp only [HomologicalComplex.iCycles_moduleCatCyclesMk, cechComponent_cechCup, cechFace_apply]
  change (X.presheaf.map _).hom (cechComponent _ ((K₂.iCycles p).hom zu)) *
      (X.presheaf.map _).hom (cechComponent _ ((K₂.iCycles q).hom zv)) =
    (X.presheaf.map _).hom (cechComponent _ ((K₁.iCycles p).hom zu₁)) *
      (X.presheaf.map _).hom (cechComponent _ ((K₁.iCycles q).hom zv₁))
  rw [hU_eq, hV_eq]; rfl

/-- `exposedIterCupRing` is independent of the base ring `R`. -/
theorem exposedIterCupRing_changeBase (R₁ R₂ : Type) [CommRing R₁] [CommRing R₂]
    (h₁ : X.Over (Spec (.of R₁))) (h₂ : X.Over (Spec (.of R₂)))
    (hs₁ : @IsSeparated _ _ (X ↘ Spec (.of R₁))) (hs₂ : @IsSeparated _ _ (X ↘ Spec (.of R₂)))
    (d : ℕ) (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    @exposedIterCupRing R₂ _ X h₂ _ hs₂ d x = @exposedIterCupRing R₁ _ X h₁ _ hs₁ d x := by
  induction d with
  | zero => exact exposedCohomologyOne_changeBase X R₁ R₂ h₁ h₂ hs₁ hs₂
  | succ d ih =>
    rw [@exposedIterCupRing_succ R₂ _ X h₂ _ hs₂, @exposedIterCupRing_succ R₁ _ X h₁ _ hs₁,
      ih (x ∘ Fin.castSucc)]
    exact exposedCohomologyCup_changeBase X R₁ R₂ h₁ h₂ hs₁ hs₂ rfl _ _

end ChangeBase

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
