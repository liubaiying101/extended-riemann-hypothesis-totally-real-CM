module

public import Lib.HilbertModularForms.Geometry.Crystalline.CechDeRham
public import TauCeti.Algebra.Homology.TotalComplex.UpNat
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
import Mathlib.Tactic.Lemma

/-!
# Hodge Filtration and Hodge-to-de Rham Exact Sequence

Applies `HomologicalComplex₂.rowsSuccUpShortComplex` to `cechDeRhamBicomplex R X U`:
`F¹(Tot•) ⟶ Tot• Č(U, Ω•_{X/R}) ⟶ row₀(Č(U, Ω•_{X/R}))`, identifies `row 0` with
`orderedCechComplex R _ 𝒪_X`, constructs the concrete edge projection `hodgeEdgeMap`, and
proves exactness at `H¹_dR(X/R)` (`ker hodgeEdgeMap = hodgeFiltration1 R X U`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- The Hodge filtration short complex
`(F¹ Tot•) ⟶ Tot• Č(U, Ω•_{X/R}) ⟶ row₀(Č(U, Ω•_{X/R}))` of cochain complexes of `R`-modules. -/
def hodgeFiltrationShortComplex (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    ShortComplex (CochainComplex (ModuleCat.{u} R) ℕ) :=
  HomologicalComplex₂.rowsSuccUpShortComplex (cechDeRhamBicomplex R X U)

/-- The `F¹` Hodge subcomplex `Tot (rowsSuccUp (cechDeRhamBicomplex R X U))` shifted to
cohomological degree `1` (`(hodgeFiltrationShortComplex R X U).X₁`). -/
abbrev cechDeRhamFil1 (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    CochainComplex (ModuleCat.{u} R) ℕ :=
  (hodgeFiltrationShortComplex R X U).X₁

/-- Degree-1 Hodge filtration `F¹ H¹_dR(X/R) := range(H¹(F¹ Tot•) → H¹_dR(X/R))`. -/
def hodgeFiltration1 (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    Submodule R (DeRhamCohomology R X U 1) :=
  LinearMap.range
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X U).f).hom

private def rowZeroFactorIso (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (V : X.Opens) :
    (affineDeRhamComplex R X V).X 0 ≅
      ((AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj
        (SheafOfModules.unit X.ringCatSheaf)).obj (Opposite.op V) :=
  letI := sectionsAlgebraOver R X V
  letI := AlgebraicGeometry.Scheme.Modules.sectionsBaseModule R
    (SheafOfModules.unit X.ringCatSheaf) V
  let e := exteriorPower.zeroEquiv Γ(X, V) Ω[Γ(X, V)⁄R]
  LinearEquiv.toModuleIso
    { toFun := fun ω ↦ e ω
      invFun := fun b ↦ e.symm b
      left_inv := e.left_inv
      right_inv := e.right_inv
      map_add' := map_add e
      map_smul' := fun r ω ↦ by
        change e (r • ω) = ((X.baseRingToStructurePresheaf R).app (Opposite.op V)).hom r * e ω
        rw [← algebraMap_smul Γ(X, V) r ω, map_smul, smul_eq_mul]
        rfl }

private lemma rowZeroFactorIso_naturality (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {U V : X.Opens} (h : V ≤ U) :
    (rowZeroFactorIso R X U).hom ≫
        ((AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj
          (SheafOfModules.unit X.ringCatSheaf)).map (homOfLE h).op =
      (affineDeRhamRestriction R X h).f 0 ≫ (rowZeroFactorIso R X V).hom := by
  let _ := sectionsAlgebraOver R X U
  let _ := sectionsAlgebraOver R X V
  ext ω
  have hpb := TauCeti.DeRham.zeroEquiv_pullback (sectionsResAlgHom R X h) ω
  erw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  simp only [LinearMap.coe_comp, Function.comp_apply]
  dsimp only [rowZeroFactorIso, affineDeRhamRestriction]
  simp only [LinearEquiv.toModuleIso_hom]
  erw [AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor_obj_map_hom_apply,
    TauCeti.DeRham.complexMap_f_apply]
  exact hpb.symm

private abbrev orderedTupleULiftEquiv (N p : ℕ) :
    OrderedTuple N p ≃ {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} where
  toFun σ := ⟨fun j ↦ ⟨σ.1 j⟩, fun _ _ h ↦ σ.2 h⟩
  invFun a := ⟨fun j ↦ (a.1 j).down, fun _ _ h ↦ a.2 h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tupleOpen_eq_pi (X : Scheme.{u}) {N : ℕ} (U : Fin N → X.Opens) {p : ℕ}
    (σ : OrderedTuple N p) :
    (∏ᶜ fun j ↦ U ((orderedTupleULiftEquiv.{u} N p σ).1 j).down) = tupleOpen U σ := by
  classical
  rw [CompleteLattice.finite_product_eq_finset_image_inf (fun i : ULift.{u} (Fin N) ↦ U i.down)
    (orderedTupleULiftEquiv.{u} N p σ).1, Finset.inf_image]
  rfl

private def rowZeroComplexIso (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) :
    (hodgeFiltrationShortComplex R X U).X₃ ≅
      (TauCeti.CategoryTheory.strictMonoCechComplexFunctor
        (fun i : ULift.{u} (Fin N) ↦ U i.down)).obj
        ((AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj
          (SheafOfModules.unit X.ringCatSheaf)) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  let M₀ : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let P := (AlgebraicGeometry.Scheme.Modules.sectionsBasePresheafFunctor R).obj M₀
  change (hodgeFiltrationShortComplex R X U).X₃ ≅
    (TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P
  let eval0 := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) 0
  let F (p : ℕ) := Discrete.functor fun σ : OrderedTuple N p ↦
    affineDeRhamComplex R X (tupleOpen U σ)
  let hlim (p : ℕ) : IsLimit (eval0.mapCone (limit.cone (F p))) :=
    isLimitOfPreserves eval0 (limit.isLimit (F p))
  let piRow (p : ℕ) (σ : OrderedTuple N p) :
      (hodgeFiltrationShortComplex R X U).X₃.X p ⟶
        (affineDeRhamComplex R X (tupleOpen U σ)).X 0 :=
    (Pi.π (fun τ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U τ)) σ).f 0
  let factorIso (p : ℕ) (σ : OrderedTuple N p) :
      (affineDeRhamComplex R X (tupleOpen U σ)).X 0 ≅
        P.obj (Opposite.op (∏ᶜ fun j ↦ U' ((orderedTupleULiftEquiv.{u} N p σ).1 j))) :=
    rowZeroFactorIso R X (tupleOpen U σ) ≪≫
      P.mapIso (eqToIso (congrArg Opposite.op (tupleOpen_eq_pi X U σ).symm))
  let homX (p : ℕ) : (hodgeFiltrationShortComplex R X U).X₃.X p ⟶
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p :=
    TauCeti.CategoryTheory.strictMonoCechComplexLift U' P fun a ↦
      piRow p ((orderedTupleULiftEquiv.{u} N p).symm a) ≫
        (factorIso p ((orderedTupleULiftEquiv.{u} N p).symm a)).hom
  let invCone (p : ℕ) : Cone (F p ⋙ eval0) :=
    Cone.mk (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p)
      (Discrete.natTrans fun ⟨σ⟩ ↦
        TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (orderedTupleULiftEquiv.{u} N p σ) ≫
          (factorIso p σ).inv)
  let invX (p : ℕ) : ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p ⟶
      (hodgeFiltrationShortComplex R X U).X₃.X p :=
    (hlim p).lift (invCone p)
  have hfac (p : ℕ) (σ : OrderedTuple N p) :
      invX p ≫ piRow p σ =
        TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (orderedTupleULiftEquiv.{u} N p σ) ≫
          (factorIso p σ).inv :=
    (hlim p).fac (invCone p) ⟨σ⟩
  let compIso (p : ℕ) :
      (hodgeFiltrationShortComplex R X U).X₃.X p ≅
        ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p :=
    { hom := homX p
      inv := invX p
      hom_inv_id := by
        refine (hlim p).hom_ext fun ⟨σ⟩ ↦ ?_
        change (homX p ≫ invX p) ≫ piRow p σ = 𝟙 _ ≫ piRow p σ
        rw [Category.assoc, hfac p σ, ← Category.assoc, Category.id_comp]
        erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
        exact (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (factorIso p σ).hom_inv_id).trans (Category.comp_id _)
      inv_hom_id := by
        refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' P fun a ↦ ?_
        rw [Category.assoc]
        erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
        rw [Category.id_comp]
        have hcomp : invX p ≫ piRow p ((orderedTupleULiftEquiv.{u} N p).symm a) ≫
              (factorIso p ((orderedTupleULiftEquiv.{u} N p).symm a)).hom =
            (invX p ≫ piRow p ((orderedTupleULiftEquiv.{u} N p).symm a)) ≫
              (factorIso p ((orderedTupleULiftEquiv.{u} N p).symm a)).hom :=
          (Category.assoc _ _ _).symm
        rw [hcomp, hfac p ((orderedTupleULiftEquiv.{u} N p).symm a)]
        exact (Category.assoc _ _ _).trans <|
          (congrArg (_ ≫ ·) (factorIso p _).inv_hom_id).trans (Category.comp_id _) }
  refine HomologicalComplex.Hom.isoOfComponents compIso fun p q hpq ↦ ?_
  obtain rfl : q = p + 1 := hpq.symm
  refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' P fun k ↦ ?_
  obtain ⟨σ, rfl⟩ := (orderedTupleULiftEquiv.{u} N (p + 1)).surjective k
  dsimp only [compIso]
  rw [Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_d_comp_π,
    Preadditive.comp_sum, Category.assoc]
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  change (∑ m : Fin (p + 2), homX p ≫ ((-1 : ℤ) ^ (m : ℕ) •
      (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P
        ⟨(orderedTupleULiftEquiv.{u} N (p + 1) σ).val ∘ m.succAbove, _⟩ ≫ _))) =
    ((hodgeFiltrationShortComplex R X U).X₃.d p (p + 1) ≫ piRow (p + 1) σ) ≫
      (factorIso (p + 1) σ).hom
  have hdelta : (hodgeFiltrationShortComplex R X U).X₃.d p (p + 1) ≫ piRow (p + 1) σ =
      ∑ m : Fin (p + 2), (-1 : ℤ) ^ (m : ℕ) •
        (piRow p (tupleFace σ m) ≫
          (affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ m)).f 0) := by
    have hd : (hodgeFiltrationShortComplex R X U).X₃.d p (p + 1) =
        (cechDeRhamDelta R X U p).f 0 := by
      simp [hodgeFiltrationShortComplex, cechDeRhamBicomplex]
    erw [hd, ← HomologicalComplex.comp_f, cechDeRhamDelta, Pi.lift_comp_π,
      HomologicalComplex.sum_f]
    refine Finset.sum_congr rfl fun m _ ↦ rfl
  rw [hdelta, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.assoc]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [← Category.assoc]
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  change piRow p (tupleFace σ m) ≫ ((factorIso p (tupleFace σ m)).hom ≫ P.map _) =
    piRow p (tupleFace σ m) ≫
      ((affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ m)).f 0 ≫ (factorIso (p + 1) σ).hom)
  congr 1
  simp only [factorIso, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc]
  have hsq :
      P.map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U (tupleFace σ m)).symm)) ≫
          P.map (Pi.lift fun x ↦ Pi.π (fun j ↦ U' ((orderedTupleULiftEquiv.{u} N (p + 1) σ).1 j))
            (m.succAbove x)).op =
        P.map (homOfLE (tupleOpen_le_tupleFace U σ m)).op ≫
          P.map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U σ).symm)) := by
    erw [← P.map_comp, ← P.map_comp]
    congr 1
  rw [hsq, ← Category.assoc, rowZeroFactorIso_naturality R X (tupleOpen_le_tupleFace U σ m),
    Category.assoc]

/-- Identification of row `0` of `cechDeRhamBicomplex R X U` with `orderedCechComplex R _ 𝒪_X`. -/
theorem nonempty_rowZero_iso_orderedCechComplex (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    Nonempty (((hodgeFiltrationShortComplex R X U).X₃.extend ComplexShape.embeddingUpNat) ≅
      TauCeti.AlgebraicGeometry.orderedCechComplex R (fun i : ULift.{u} (Fin N) ↦ U i.down)
        (SheafOfModules.unit X.ringCatSheaf)) :=
  ⟨(ComplexShape.embeddingUpNat.extendFunctor (ModuleCat.{u} R)).mapIso
    (rowZeroComplexIso R X U)⟩

/-- Exactness of the Hodge-to-de Rham sequence at `H¹_dR(X/R)`:
`F¹ H¹_dR(X/R)` equals the kernel of the edge projection `H¹_dR(X/R) → H¹(row₀)`. -/
theorem hodgeFiltration1_eq_ker_edge (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    hodgeFiltration1 R X U =
      LinearMap.ker
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
          (hodgeFiltrationShortComplex R X U).g).hom :=
  ((HomologicalComplex₂.rowsSuccUpShortComplex_shortExact
    (cechDeRhamBicomplex R X U)).homology_exact₂ 1).moduleCat_range_eq_ker

/-- Concrete Hodge-to-de Rham edge morphism `H¹_dR(X/R) →ₗ[R] H¹(X, 𝒪_X)`. -/
def hodgeEdgeMap (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) :
    letI : Module R
        (AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule R X
        (SheafOfModules.unit X.ringCatSheaf) 1
    DeRhamCohomology R X U 1 →ₗ[R]
      AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1 :=
  letI : Module R
      (AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule R X
      (SheafOfModules.unit X.ringCatSheaf) 1
  let eRow := (nonempty_rowZero_iso_orderedCechComplex R X U).some
  let eExt := HomologicalComplex.extendHomologyIso
    (hodgeFiltrationShortComplex R X U).X₃ ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f 1)
  let hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty →
      IsAffineOpen (s.inf fun i ↦ U i.down) := fun s hs ↦ by
    have := hU (s.image ULift.down) (hs.image ULift.down)
    simpa [Finset.inf_image, Function.comp_def] using this
  let hcov' : ⨆ i : ULift.{u} (Fin N), U i.down = ⊤ :=
    le_antisymm le_top (hcover ▸ iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin N) ↦ U j.down)
      ⟨i⟩)
  let eCech := (TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_orderedCechComplex
    (R := R) (fun i : ULift.{u} (Fin N) ↦ U i.down)
    (SheafOfModules.unit X.ringCatSheaf) hU' hcov' 1).some
  eCech.toLinearMap ∘ₗ
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 1).map eRow.hom).hom ∘ₗ
    eExt.symm.hom.hom ∘ₗ
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X U).g).hom

/-- `hodgeEdgeMap` is surjective and has kernel `hodgeFiltration1 R X U` when the `g`-map on
`H¹` is surjective. -/
theorem hodgeEdgeMap_surjective_and_ker (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (hsurj : Function.Surjective
      ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
        (hodgeFiltrationShortComplex R X U).g)) :
    letI : Module R
        (AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule R X
        (SheafOfModules.unit X.ringCatSheaf) 1
    Function.Surjective (hodgeEdgeMap R X U hU hcover) ∧
      LinearMap.ker (hodgeEdgeMap R X U hU hcover) = hodgeFiltration1 R X U := by
  let : Module R
      (AlgebraicGeometry.Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    AlgebraicGeometry.Scheme.Modules.cohomologyBaseModule R X
      (SheafOfModules.unit X.ringCatSheaf) 1
  let eRow := (nonempty_rowZero_iso_orderedCechComplex R X U).some
  let eExt := HomologicalComplex.extendHomologyIso
    (hodgeFiltrationShortComplex R X U).X₃ ComplexShape.embeddingUpNat
    (ComplexShape.embeddingUpNat_f 1)
  let eRowH : _ ≃ₗ[R] _ :=
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) 1).mapIso
      eRow).toLinearEquiv
  let eExtL : _ ≃ₗ[R] _ := eExt.symm.toLinearEquiv
  let hU' : ∀ s : Finset (ULift.{u} (Fin N)), s.Nonempty →
      IsAffineOpen (s.inf fun i ↦ U i.down) := fun s hs ↦ by
    have := hU (s.image ULift.down) (hs.image ULift.down)
    simpa [Finset.inf_image, Function.comp_def] using this
  let hcov' : ⨆ i : ULift.{u} (Fin N), U i.down = ⊤ :=
    le_antisymm le_top (hcover ▸ iSup_le fun i ↦ le_iSup (fun j : ULift.{u} (Fin N) ↦ U j.down)
      ⟨i⟩)
  let eCech := (TauCeti.AlgebraicGeometry.nonempty_linearEquiv_homology_orderedCechComplex
    (R := R) (fun i : ULift.{u} (Fin N) ↦ U i.down)
    (SheafOfModules.unit X.ringCatSheaf) hU' hcov' 1).some
  let e := (eExtL.trans eRowH).trans eCech
  have hcomp : hodgeEdgeMap R X U hU hcover =
      e.toLinearMap ∘ₗ
        ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
          (hodgeFiltrationShortComplex R X U).g).hom := rfl
  rw [hcomp]
  refine ⟨e.surjective.comp hsurj, ?_⟩
  rw [hodgeFiltration1_eq_ker_edge]
  ext x
  change e (((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X U).g).hom x) = 0 ↔
    ((HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1).map
      (hodgeFiltrationShortComplex R X U).g).hom x = 0
  exact e.map_eq_zero_iff

end Lib.HilbertModularForms.Geometry.Crystalline
