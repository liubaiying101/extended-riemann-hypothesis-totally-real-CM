module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechCup
import Mathlib.Tactic.Lemma

/-!
# Exposed Čech-to-Cohomology Linear Equivalence

TauCeti's `homologyCechComplexLinearEquiv` is built from the non-exposed identification
`sectionsBasePresheafCompForget₂Iso`, which cannot be evaluated on sections outside TauCeti.
This file rebuilds the same linear equivalence from the exposed identity identification
`exposedSectionsForgetIso`:

1. `exposedHomologyCechLinearEquiv`: `S`-linear Leray comparison for a quasi-coherent module.
2. `exposedCechEquiv`: its specialization to the structure sheaf and `cechAlgebraComplex`.
3. `exposedCechEquiv_refinement`: independence of the affine cover under refinement.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits TopologicalSpace AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section ExposedLeray

variable {S : Type} [CommRing S] {X : Scheme.{0}} [X.Over (Spec (.of S))] {ι : Type}
  (U : ι → X.Opens)
  (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)

variable (S) in
/-- Exposed identity identification of the abelian presheaf underlying the presheaf of
`S`-modules of sections of `M` with the presheaf of sections of `M`. -/
def exposedSectionsForgetIso (M : X.Modules) :
    (sectionsBasePresheafFunctor S).obj M ⋙ forget₂ (ModuleCat.{0} S) Ab ≅ M.presheaf :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦ rfl

variable (S) in
lemma exposedSectionsForgetIso_hom_naturality {M N : X.Modules} (f : M ⟶ N) :
    Functor.whiskerRight ((sectionsBasePresheafFunctor S).map f) (forget₂ (ModuleCat.{0} S) Ab) ≫
        (exposedSectionsForgetIso S N).hom =
      (exposedSectionsForgetIso S M).hom ≫ f.mapPresheaf := by
  ext W x
  rfl

/-- Forgetting the module structure commutes with forming Čech complexes (exposed version). -/
def exposedCechAbIso (M : X.Modules) :
    ((forget₂ (ModuleCat.{0} S) Ab).mapHomologicalComplex _).obj
        ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)) ≅
      (cechComplexFunctor U).obj M.presheaf :=
  (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{0} S) Ab)).app _ ≪≫
    (cechComplexFunctor U).mapIso (exposedSectionsForgetIso S M)

lemma exposedCechAbIso_hom_naturality {M N : X.Modules} (f : M ⟶ N) :
    ((forget₂ (ModuleCat.{0} S) Ab).mapHomologicalComplex _).map
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) ≫
        (exposedCechAbIso (S := S) U N).hom =
      (exposedCechAbIso (S := S) U M).hom ≫ (cechComplexFunctor U).map f.mapPresheaf := by
  unfold exposedCechAbIso
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom,
    Functor.mapIso_hom, ← Category.assoc,
    ← Functor.comp_map (cechComplexFunctor U) (Functor.mapHomologicalComplex _ _),
    (cechComplexFunctorMapIso U (forget₂ (ModuleCat.{0} S) Ab)).hom.naturality,
    Category.assoc, Functor.comp_map]
  have h' : ((Functor.whiskeringRight _ _ _).obj (forget₂ (ModuleCat.{0} S) Ab)).map
        ((sectionsBasePresheafFunctor S).map f) ≫ (exposedSectionsForgetIso S N).hom =
      (exposedSectionsForgetIso S M).hom ≫ f.mapPresheaf :=
    exposedSectionsForgetIso_hom_naturality S f
  rw [← Functor.map_comp (cechComplexFunctor U), h', Functor.map_comp]
  simp only [Category.assoc]

/-- Leray's comparison as an isomorphism of abelian groups (exposed version). -/
def exposedHomologyCechAddIso (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    (forget₂ (ModuleCat.{0} S) Ab).obj
        (((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) ≅
      AddCommGrpCat.of (Cohomology M n) :=
  ((((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).sc n).mapHomologyIso
      (forget₂ (ModuleCat.{0} S) Ab)).symm ≪≫
    HomologicalComplex.homologyMapIso (exposedCechAbIso (S := S) U M) n ≪≫
    homologyCechComplexIsoCohomology U hU hcover M n

lemma exposedHomologyCechAddIso_hom_naturality {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (f : M ⟶ N) (n : ℕ) :
    (forget₂ (ModuleCat.{0} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)) n) ≫
        (exposedHomologyCechAddIso (S := S) U hU hcover N n).hom =
      (exposedHomologyCechAddIso (S := S) U hU hcover M n).hom ≫
        (cohomologyFunctor X n).map f := by
  let G := forget₂ (ModuleCat.{0} S) Ab
  let KM := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)
  let KN := (cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj N)
  let φ : KM ⟶ KN := (cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map f)
  have h1 : G.map (HomologicalComplex.homologyMap φ n) ≫ ((KN.sc n).mapHomologyIso G).inv =
      ((KM.sc n).mapHomologyIso G).inv ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have h2 : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map φ) n ≫
        HomologicalComplex.homologyMap (exposedCechAbIso (S := S) U N).hom n =
      HomologicalComplex.homologyMap (exposedCechAbIso (S := S) U M).hom n ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor U).map f.mapPresheaf) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    exact congrArg (fun ψ ↦ HomologicalComplex.homologyMap ψ n)
      (exposedCechAbIso_hom_naturality U f)
  have h3 := homologyMap_comp_homologyCechComplexIsoCohomology_hom U hU hcover f n
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans ((Category.assoc _ _ _).trans
    ((whisker_eq _ ((Category.assoc _ _ _).symm.trans ((eq_whisker h2 _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ h3))))).trans
      ((whisker_eq _ (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))))

/-- **Exposed linear Leray comparison:** the same `S`-linear equivalence as TauCeti's
`homologyCechComplexLinearEquiv`, but built from `exposedSectionsForgetIso`. -/
def exposedHomologyCechLinearEquiv (M : X.Modules) [M.IsQuasicoherent] (n : ℕ) :
    ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n ≃ₗ[S]
      Cohomology M n where
  toAddEquiv := (exposedHomologyCechAddIso (S := S) U hU hcover M n).addCommGroupIsoToAddEquiv
  map_smul' s x := by
    have h := ConcreteCategory.congr_hom (exposedHomologyCechAddIso_hom_naturality U hU hcover
      (M.globalSectionsSmul (baseRingToGlobalSections S X s)) n) x
    have hx : (forget₂ (ModuleCat.{0} S) Ab).map (HomologicalComplex.homologyMap
        ((cechComplexFunctor U).map ((sectionsBasePresheafFunctor S).map
          (M.globalSectionsSmul (baseRingToGlobalSections S X s)))) n) x = s • x := by
      rw [sectionsBasePresheafFunctor_map_globalSectionsSmul, Functor.map_smul,
        CategoryTheory.Functor.map_id,
        HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]
      rfl
    change (exposedHomologyCechAddIso (S := S) U hU hcover M n).hom (s • x) =
      s • (exposedHomologyCechAddIso (S := S) U hU hcover M n).hom x
    rw [base_smul_cohomology, cohomology_smul, ← hx]
    exact h

lemma exposedHomologyCechLinearEquiv_apply (M : X.Modules) [M.IsQuasicoherent] (n : ℕ)
    (x : ((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).homology n) :
    exposedHomologyCechLinearEquiv (S := S) U hU hcover M n x =
      (homologyCechComplexIsoCohomology U hU hcover M n).hom
        (HomologicalComplex.homologyMap
          ((cechComplexFunctorMapIso U (forget₂ (ModuleCat.{0} S) Ab)).app _ ≪≫
            (cechComplexFunctor U).mapIso (exposedSectionsForgetIso S M)).hom n
          (((((cechComplexFunctor U).obj ((sectionsBasePresheafFunctor S).obj M)).sc
              n).mapHomologyIso (forget₂ (ModuleCat.{0} S) Ab)).inv x)) :=
  rfl

end ExposedLeray

section ExposedUnit

variable (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]

/-- Exposed `R`-linear equivalence between Čech cohomology of `structureAlgPresheaf R X` on an
affine cover `U` and `Cohomology (SheafOfModules.unit X.ringCatSheaf) n`. -/
def exposedCechEquiv {ι : Type} (U : ι → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤) (n : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
      cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) n
    (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n ≃ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) n :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) n) :=
    cohomologyBaseModule R X (SheafOfModules.unit X.ringCatSheaf) n
  let eC := (cechComplexFunctor U).mapIso (structureAlgPresheafForgetIso R X)
  (HomologicalComplex.homologyMapIso eC n).toLinearEquiv ≪≫ₗ
    exposedHomologyCechLinearEquiv U hU hcover (SheafOfModules.unit X.ringCatSheaf) n

lemma exposedCechEquiv_refinement {ι κ : Type}
    (U : ι → X.Opens) (W : κ → X.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hW : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (s.inf W))
    (hUcov : ⨆ i, U i = ⊤) (hWcov : ⨆ j, W j = ⊤)
    (φ : FormalCoproduct.mk _ W ⟶ FormalCoproduct.mk _ U) (n : ℕ)
    (x : (cechAlgebraComplex U (structureAlgPresheaf R X)).homology n) :
    exposedCechEquiv R X W hW hWcov n
      ((HomologicalComplex.homologyMap (cechComplexMap
        (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)) φ) n).hom x) =
      exposedCechEquiv R X U hU hUcov n x := by
  let P₁ := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{0} R) (ModuleCat.{0} R)
  let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P₂ := (sectionsBasePresheafFunctor R).obj M
  let e := structureAlgPresheafForgetIso R X
  let G := forget₂ (ModuleCat.{0} R) Ab
  have h1 : HomologicalComplex.homologyMap (cechComplexMap P₁ φ) n ≫
        HomologicalComplex.homologyMap ((cechComplexFunctor W).map e.hom) n =
      HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n ≫
        HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp]
    congr 1
    exact (TauCeti.CategoryTheory.cechComplexMap_naturality P₁ e.hom φ).symm
  have hL : exposedCechEquiv R X W hW hWcov n
      ((HomologicalComplex.homologyMap (cechComplexMap P₁ φ) n).hom x) =
      exposedHomologyCechLinearEquiv W hW hWcov M n
        ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom
          ((HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n).hom x)) := by
    have hx := congrArg (fun f ↦ exposedHomologyCechLinearEquiv W hW hWcov M n (f.hom x)) h1
    exact hx
  rw [hL]
  let y := (HomologicalComplex.homologyMap ((cechComplexFunctor U).map e.hom) n).hom x
  change exposedHomologyCechLinearEquiv W hW hWcov M n
      ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom y) =
    exposedHomologyCechLinearEquiv U hU hUcov M n y
  rw [exposedHomologyCechLinearEquiv_apply, exposedHomologyCechLinearEquiv_apply]
  let eW := (((cechComplexFunctor W).obj P₂).sc n).mapHomologyIso G
  let eU := (((cechComplexFunctor U).obj P₂).sc n).mapHomologyIso G
  let cW := (cechComplexFunctorMapIso W G).app P₂ ≪≫
    (cechComplexFunctor W).mapIso (exposedSectionsForgetIso R M)
  let cU := (cechComplexFunctorMapIso U G).app P₂ ≪≫
    (cechComplexFunctor U).mapIso (exposedSectionsForgetIso R M)
  have hA : G.map (HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n) ≫ eW.inv =
      eU.inv ≫ HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n :=
    ShortComplex.mapHomologyIso_inv_naturality _ _
  have hB : ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) ≫ cW.hom =
      cU.hom ≫ cechComplexMap M.presheaf φ := by
    rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Category.assoc,
      cechComplexFunctorMapIso_hom_app_comp_cechComplexMap W G P₂ φ,
      Category.assoc,
      ← TauCeti.CategoryTheory.cechComplexMap_naturality (P₂ ⋙ G)
        (exposedSectionsForgetIso R M).hom φ,
      ← Category.assoc]
  have hB' : HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n ≫
      HomologicalComplex.homologyMap cW.hom n =
      HomologicalComplex.homologyMap cU.hom n ≫ HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n := by
    rw [← HomologicalComplex.homologyMap_comp, hB, HomologicalComplex.homologyMap_comp]
  have hC : HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n ≫
        (homologyCechComplexIsoCohomology W hW hWcov M n).hom =
      (homologyCechComplexIsoCohomology U hU hUcov M n).hom := by
    rw [homologyCechComplexIsoCohomology_def W hW hWcov M
        (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen M (hW s hs) k) n,
      homologyCechComplexIsoCohomology_def U hU hUcov M
        (fun s hs k ↦ subsingleton_cohomologyOn_succ_of_isAffineOpen M (hU s hs) k) n]
    exact TauCeti.Topology.homologyMap_cechComplexMap_comp_homologyCechComplexIsoH_hom
      W hWcov U hUcov ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) _ _ φ n
  calc (homologyCechComplexIsoCohomology W hW hWcov M n).hom
        ((HomologicalComplex.homologyMap cW.hom n).hom
          (eW.inv.hom ((HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n).hom y)))
      = (homologyCechComplexIsoCohomology W hW hWcov M n).hom
          (((HomologicalComplex.homologyMap ((G.mapHomologicalComplex _).map (cechComplexMap P₂ φ)) n ≫
            HomologicalComplex.homologyMap cW.hom n).hom) (eU.inv.hom y)) := by
          change (homologyCechComplexIsoCohomology W hW hWcov M n).hom ((HomologicalComplex.homologyMap cW.hom n).hom
            ((G.map (HomologicalComplex.homologyMap (cechComplexMap P₂ φ) n) ≫ eW.inv).hom y)) = _
          rw [hA]; rfl
    _ = ((HomologicalComplex.homologyMap (cechComplexMap M.presheaf φ) n ≫
          (homologyCechComplexIsoCohomology W hW hWcov M n).hom).hom)
            ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y)) := by rw [hB']; rfl
    _ = (homologyCechComplexIsoCohomology U hU hUcov M n).hom
          ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y)) :=
        congrArg (fun f ↦ f.hom ((HomologicalComplex.homologyMap cU.hom n).hom (eU.inv.hom y))) hC

end ExposedUnit

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
