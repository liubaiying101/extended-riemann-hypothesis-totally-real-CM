module

public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamPullbackBicomplex
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Coefficients
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv
import Mathlib.Tactic.Lemma
import TauCeti.CategoryTheory.Limits.Lattice

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

local instance (R : Type u) [CommRing R] :
    Limits.HasProducts.{u} (CochainComplex (ModuleCat.{u} R) ℕ) := {}

noncomputable def affineDeRhamPresheaf (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ where
  obj V := affineDeRhamComplex R X V.unop
  map f := affineDeRhamRestriction R X f.unop.le
  map_id _ := affineDeRhamRestriction_id R X _
  map_comp f g := affineDeRhamRestriction_comp R X f.unop.le g.unop.le

abbrev orderedTupleULiftEquiv (N p : ℕ) :
    OrderedTuple N p ≃ {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} where
  toFun σ := ⟨fun j ↦ ⟨σ.1 j⟩, fun _ _ h ↦ σ.2 h⟩
  invFun a := ⟨fun j ↦ (a.1 j).down, fun _ _ h ↦ a.2 h⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma tupleOpen_eq_pi (X : Scheme.{u}) {N : ℕ} (U : Fin N → X.Opens) {p : ℕ}
    (σ : OrderedTuple N p) :
    (∏ᶜ fun j ↦ U ((orderedTupleULiftEquiv.{u} N p σ).1 j).down) = tupleOpen U σ := by
  classical
  rw [CompleteLattice.finite_product_eq_finset_image_inf (fun i : ULift.{u} (Fin N) ↦ U i.down)
    (orderedTupleULiftEquiv.{u} N p σ).1, Finset.inf_image]
  rfl

noncomputable def cechDeRhamBicomplexIso (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) :
    cechDeRhamBicomplex R X U ≅
      (TauCeti.CategoryTheory.strictMonoCechComplexFunctor
        (fun i : ULift.{u} (Fin N) ↦ U i.down)).obj (affineDeRhamPresheaf R X) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  let P := affineDeRhamPresheaf R X
  let factorIso (p : ℕ) (σ : OrderedTuple N p) :
      affineDeRhamComplex R X (tupleOpen U σ) ≅
        P.obj (Opposite.op (∏ᶜ fun j ↦ U' ((orderedTupleULiftEquiv.{u} N p σ).1 j))) :=
    P.mapIso (eqToIso (congrArg Opposite.op (tupleOpen_eq_pi X U σ).symm))
  let homX (p : ℕ) : (∏ᶜ fun σ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U σ)) ⟶
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p :=
    TauCeti.CategoryTheory.strictMonoCechComplexLift U' P fun a ↦
      Pi.π (fun σ ↦ affineDeRhamComplex R X (tupleOpen U σ))
          ((orderedTupleULiftEquiv.{u} N p).symm a) ≫
        (factorIso p ((orderedTupleULiftEquiv.{u} N p).symm a)).hom
  let invX (p : ℕ) : ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p ⟶
      (∏ᶜ fun σ : OrderedTuple N p ↦ affineDeRhamComplex R X (tupleOpen U σ)) :=
    Pi.lift fun σ ↦
      TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (orderedTupleULiftEquiv.{u} N p σ) ≫
        (factorIso p σ).inv
  have hom_inv (p : ℕ) : homX p ≫ invX p = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun σ ↦ ?_
    rw [Category.assoc, Category.id_comp]
    dsimp only [invX]
    rw [Pi.lift_comp_π, ← Category.assoc]
    erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (factorIso p σ).hom_inv_id).trans (Category.comp_id _)
  have inv_hom (p : ℕ) : invX p ≫ homX p = 𝟙 _ := by
    refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' P fun a ↦ ?_
    rw [Category.assoc, Category.id_comp]
    dsimp only [homX]
    erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
    rw [← Category.assoc]
    dsimp only [invX]
    rw [Pi.lift_comp_π]
    exact (Category.assoc _ _ _).trans <|
      (congrArg (_ ≫ ·) (factorIso p _).inv_hom_id).trans (Category.comp_id _)
  let compIso (p : ℕ) : (cechDeRhamBicomplex R X U).X p ≅
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p :=
    { hom := homX p, inv := invX p, hom_inv_id := hom_inv p, inv_hom_id := inv_hom p }
  refine HomologicalComplex.Hom.isoOfComponents compIso fun p q hpq ↦ ?_
  obtain rfl : q = p + 1 := hpq.symm
  refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' P fun k ↦ ?_
  obtain ⟨σ, rfl⟩ := (orderedTupleULiftEquiv.{u} N (p + 1)).surjective k
  dsimp only [compIso]
  erw [Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_d_comp_π,
    Preadditive.comp_sum, Category.assoc]
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  erw [← Category.assoc]
  rw [show (cechDeRhamBicomplex R X U).d p (p + 1) = cechDeRhamDelta R X U p from CochainComplex.of_d _ _ p]
  erw [cechDeRhamDelta, Pi.lift_comp_π, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  erw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
  refine congrArg ((-1 : ℤ) ^ (m : ℕ) • ·) ?_
  erw [← Category.assoc, TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  let η : OrderedTuple N p := tupleFace σ m
  have hterm : (Pi.π (fun τ ↦ affineDeRhamComplex R X (tupleOpen U τ))
          ((orderedTupleULiftEquiv.{u} N p).symm
            ⟨((orderedTupleULiftEquiv.{u} N (p + 1)) σ).1 ∘ m.succAbove,
              ((orderedTupleULiftEquiv.{u} N (p + 1)) σ).2.comp m.strictMono_succAbove⟩) ≫
        (factorIso p ((orderedTupleULiftEquiv.{u} N p).symm
            ⟨((orderedTupleULiftEquiv.{u} N (p + 1)) σ).1 ∘ m.succAbove,
              ((orderedTupleULiftEquiv.{u} N (p + 1)) σ).2.comp m.strictMono_succAbove⟩)).hom) ≫
      P.map (Limits.Pi.lift fun x ↦ Limits.Pi.π (fun j ↦ U' (((orderedTupleULiftEquiv.{u} N (p + 1)) σ).1 j)) (m.succAbove x)).op =
    (Pi.π (fun τ ↦ affineDeRhamComplex R X (tupleOpen U τ)) η ≫
        affineDeRhamRestriction R X (tupleOpen_le_tupleFace U σ m)) ≫
      (factorIso (p + 1) σ).hom := by
    change (Pi.π (fun τ ↦ affineDeRhamComplex R X (tupleOpen U τ)) η ≫ (factorIso p η).hom) ≫ P.map _ = _
    rw [Category.assoc, Category.assoc]
    congr 1
    simp only [factorIso, Functor.mapIso_hom, eqToIso.hom, P]
    change P.map _ ≫ P.map _ = P.map (homOfLE (tupleOpen_le_tupleFace U σ m)).op ≫ P.map _
    erw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (Subsingleton.elim _ _)
  exact hterm

lemma cechDeRhamBicomplexIso_hom_f_π (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N : ℕ} (U : Fin N → X.Opens) (p : ℕ) (σ : OrderedTuple N p) :
    (cechDeRhamBicomplexIso R X U).hom.f p ≫
        TauCeti.CategoryTheory.strictMonoCechComplexπ (fun i : ULift.{u} (Fin N) ↦ U i.down)
          (affineDeRhamPresheaf R X) (orderedTupleULiftEquiv.{u} N p σ) =
      Pi.π (fun τ ↦ affineDeRhamComplex R X (tupleOpen U τ)) σ ≫
        (affineDeRhamPresheaf R X).map
          (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U σ).symm)) := by
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  rfl

private lemma affineDeRhamPullback_id_scheme (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {V W : X.Opens} (h : W ≤ (𝟙 X) ⁻¹ᵁ V) :
    affineDeRhamPullback R (𝟙 X) h = affineDeRhamRestriction R X (by simpa using h) := by
  let := sectionsAlgebraOver R X V
  let := sectionsAlgebraOver R X W
  have h1 : sectionsPullbackAlgHom R (𝟙 X) h = sectionsResAlgHom R X (by simpa using h) := by
    ext x
    change (Scheme.Hom.appLE (𝟙 X) V W h).hom x = (X.presheaf.map (homOfLE _).op).hom x
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]; rfl
  rw [affineDeRhamPullback, affineDeRhamRestriction, h1]

lemma cechDeRhamBicomplexIso_pullback (R : Type u) [CommRing R] (X : Scheme.{u})
    [X.Over (Spec (.of R))] {N M : ℕ} (U : Fin N → X.Opens) (W : Fin M → X.Opens)
    (τ : Fin M → Fin N) (hτ : ∀ j, W j ≤ (𝟙 X) ⁻¹ᵁ U (τ j)) :
    cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ ≫
        (cechDeRhamBicomplexIso R X W).hom =
      (cechDeRhamBicomplexIso R X U).hom ≫
        (TauCeti.CategoryTheory.fromStrictMonoCechComplex
          (fun i : ULift.{u} (Fin N) ↦ U i.down)).app (affineDeRhamPresheaf R X) ≫
          TauCeti.CategoryTheory.cechComplexMap (affineDeRhamPresheaf R X)
            (⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ j.down)⟩ :
              FormalCoproduct.mk _ (fun j : ULift.{u} (Fin M) ↦ W j.down) ⟶
                FormalCoproduct.mk _ (fun i : ULift.{u} (Fin N) ↦ U i.down)) ≫
            (TauCeti.CategoryTheory.toStrictMonoCechComplex
              (fun j : ULift.{u} (Fin M) ↦ W j.down)).app (affineDeRhamPresheaf R X) := by
  let U' : ULift.{u} (Fin N) → X.Opens := fun i ↦ U i.down
  let W' : ULift.{u} (Fin M) → X.Opens := fun j ↦ W j.down
  let P := affineDeRhamPresheaf R X
  let φ : FormalCoproduct.mk _ W' ⟶ FormalCoproduct.mk _ U' :=
    ⟨fun j ↦ ⟨τ j.down⟩, fun j ↦ homOfLE (hτ j.down)⟩
  ext p : 1
  refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext W' P fun a ↦ ?_
  obtain ⟨σ, rfl⟩ := (orderedTupleULiftEquiv.{u} M p).surjective a
  simp only [HomologicalComplex.comp_f, Category.assoc]
  rw [cechDeRhamBicomplexIso_hom_f_π]
  erw [TauCeti.CategoryTheory.toStrictMonoCechComplex_app_f_π,
    TauCeti.CategoryTheory.cechComplexMap_f_π]
  by_cases hσ : Function.Injective (τ ∘ σ.1)
  · have hb : Function.Injective (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) := fun i j hij ↦
      hσ (congrArg ULift.down hij)
    erw [TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_assoc U' P p hb]
    have hsort_eq : (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) ∘
          Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) =
        fun j ↦ ⟨(τ ∘ σ.1) (Tuple.sort (τ ∘ σ.1) j)⟩ := by
      have hsm : StrictMono (fun j ↦ (⟨(τ ∘ σ.1) (Tuple.sort (τ ∘ σ.1) j)⟩ :
          ULift.{u} (Fin N))) := fun i j hij ↦
        Tuple.strictMono_comp_sort hσ hij
      have hs := (Tuple.strictMono_comp_perm_iff_sort_eq hb (Tuple.sort (τ ∘ σ.1))).mp hsm
      rw [← hs]
      rfl
    have hinv : Finset.univ.inversions (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) =
        Finset.univ.inversions (τ ∘ σ.1) := by
      ext ⟨i, j⟩; simp [φ]
    let η : OrderedTuple N p :=
      ⟨(τ ∘ σ.1) ∘ Tuple.sort (τ ∘ σ.1), Tuple.strictMono_comp_sort hσ⟩
    let b0 : {a : Fin (p + 1) → ULift.{u} (Fin N) // StrictMono a} :=
      ⟨φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1 ∘
        Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1),
        Tuple.strictMono_comp_sort hb⟩
    have hb_eq : orderedTupleULiftEquiv.{u} N p η = b0 := by
      ext1; funext j; exact (congrFun hsort_eq j).symm
    let fη : (∏ᶜ fun j ↦ U' (φ.f ((orderedTupleULiftEquiv.{u} M p σ).1 j))) ⟶
        ∏ᶜ fun k ↦ U' ((orderedTupleULiftEquiv.{u} N p η).1 k) :=
      Limits.Pi.lift fun k ↦ homOfLE ((Limits.Pi.π (fun j ↦ U' (φ.f ((orderedTupleULiftEquiv.{u} M p σ).1 j)))
        (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) k)).le.trans_eq
        (congrArg U' (congrFun hsort_eq k)))
    have hLHS : (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ).f p ≫
          Pi.π (fun η' ↦ affineDeRhamComplex R X (tupleOpen W η')) σ ≫
            P.map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X W σ).symm)) =
        (-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
          (Pi.π (fun η' ↦ affineDeRhamComplex R X (tupleOpen U η')) η ≫
            P.map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U η).symm)) ≫
            P.map fη.op ≫
            P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op) := by
      dsimp only [cechDeRhamBicomplexPullback, cechDeRhamColPullback, cechDeRhamCol]
      erw [← Category.assoc, Pi.lift_comp_π]
      simp only [hσ, ↓reduceDIte]
      erw [Preadditive.zsmul_comp, Category.assoc]
      refine congrArg ((-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card • ·) ?_
      simp only [affineDeRhamPullback_id_scheme]
      rw [show affineDeRhamRestriction R X (by simpa using tupleOpen_le_preimage_sorted (𝟙 X) U W τ hτ σ hσ) =
          P.map (homOfLE (by simpa using tupleOpen_le_preimage_sorted (𝟙 X) U W τ hτ σ hσ)).op from rfl]
      congr 1
      erw [← P.map_comp, ← P.map_comp, ← P.map_comp]
      exact congrArg P.map (Subsingleton.elim _ _)
    have hR1 : (cechDeRhamBicomplexIso R X U).hom.f p ≫
          ((-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
            TauCeti.CategoryTheory.strictMonoCechComplexπ U' P b0 ≫
              P.map (Limits.Pi.lift fun j ↦ Limits.Pi.π (fun j ↦ U' ((φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j))
                (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j)).op) ≫
          P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op =
        (-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card •
          ((cechDeRhamBicomplexIso R X U).hom.f p ≫
            TauCeti.CategoryTheory.strictMonoCechComplexπ U' P b0 ≫
              P.map (Limits.Pi.lift fun j ↦ Limits.Pi.π (fun j ↦ U' ((φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j))
                (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j)).op ≫
            P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op) := by
      simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc]
    have hR2 : (cechDeRhamBicomplexIso R X U).hom.f p ≫
          TauCeti.CategoryTheory.strictMonoCechComplexπ U' P b0 ≫
            P.map (Limits.Pi.lift fun j ↦ Limits.Pi.π (fun j ↦ U' ((φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j))
              (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j)).op ≫
          P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op =
        Pi.π (fun η' ↦ affineDeRhamComplex R X (tupleOpen U η')) η ≫
          P.map (eqToHom (congrArg Opposite.op (tupleOpen_eq_pi X U η).symm)) ≫
          P.map fη.op ≫
          P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op := by
      have hsc := TauCeti.CategoryTheory.strictMonoCechComplexπ_comp_map_eq U' P hb_eq.symm
        (Limits.Pi.lift fun j ↦ Limits.Pi.π (fun j ↦ U' ((φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j))
          (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j)) fη
      have hpi := cechDeRhamBicomplexIso_hom_f_π R X U p η
      calc _ = ((cechDeRhamBicomplexIso R X U).hom.f p ≫
            (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P b0 ≫
              P.map (Limits.Pi.lift fun j ↦ Limits.Pi.π (fun j ↦ U' ((φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j))
                (Tuple.sort (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) j)).op)) ≫
            P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op := by
            simp only [Category.assoc]
        _ = ((cechDeRhamBicomplexIso R X U).hom.f p ≫
            TauCeti.CategoryTheory.strictMonoCechComplexπ U' P (orderedTupleULiftEquiv.{u} N p η)) ≫
            P.map fη.op ≫
            P.map (Limits.Pi.map fun j ↦ φ.φ ((orderedTupleULiftEquiv.{u} M p σ).1 j)).op := by
            erw [hsc, Category.assoc]
        _ = _ := by
            erw [hpi, Category.assoc]
    rw [hinv]
    exact hLHS.trans (hR1.trans (congrArg ((-1 : ℤ) ^ (Finset.univ.inversions (τ ∘ σ.1)).card • ·) hR2)).symm
  · have hb : ¬Function.Injective (φ.f ∘ (orderedTupleULiftEquiv.{u} M p σ).1) := fun h ↦
      hσ fun i j hij ↦ h (congrArg ULift.up hij)
    erw [TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective_assoc U' P p hb,
      Limits.zero_comp, Limits.comp_zero]
    have hpb : (cechDeRhamBicomplexPullback R (𝟙 X) U W τ hτ).f p ≫
          Pi.π (fun η ↦ affineDeRhamComplex R X (tupleOpen W η)) σ = 0 := by
      change cechDeRhamColPullback R (𝟙 X) U W τ hτ p ≫ Pi.π _ σ = 0
      dsimp only [cechDeRhamColPullback, cechDeRhamCol]
      rw [Pi.lift_comp_π]
      simp [hσ]; rfl
    erw [← Category.assoc, hpb, Limits.zero_comp]

noncomputable def evalStrictMonoIso {R : Type u} [CommRing R] {X : Scheme.{u}} {N : ℕ}
    (U' : ULift.{u} (Fin N) → X.Opens) (P : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P) ≅
      (TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj
        (P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q) := by
  let evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  let hlim (p : ℕ) : IsLimit (evalQ.mapCone (Limits.Fan.mk
      (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p)
      (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P))) :=
    isLimitOfPreserves evalQ (TauCeti.CategoryTheory.isLimitStrictMonoCechComplexFan U' P p)
  let homX (p : ℕ) :
      evalQ.obj (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p) ⟶
        ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj (P ⋙ evalQ)).X p :=
    TauCeti.CategoryTheory.strictMonoCechComplexLift U' (P ⋙ evalQ) fun a ↦
      evalQ.map (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P a)
  let invX (p : ℕ) :
      ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj (P ⋙ evalQ)).X p ⟶
        evalQ.obj (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p) :=
    (hlim p).lift {
      pt := ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj (P ⋙ evalQ)).X p
      π := Discrete.natTrans fun b ↦ TauCeti.CategoryTheory.strictMonoCechComplexπ U' (P ⋙ evalQ) b.as }
  have hfac (p : ℕ) (a) :
      invX p ≫ evalQ.map (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P a) =
        TauCeti.CategoryTheory.strictMonoCechComplexπ U' (P ⋙ evalQ) a :=
    (hlim p).fac _ ⟨a⟩
  let compIso (p : ℕ) :
      evalQ.obj (((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj P).X p) ≅
        ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U').obj (P ⋙ evalQ)).X p :=
    { hom := homX p
      inv := invX p
      hom_inv_id := by
        refine (hlim p).hom_ext fun ⟨a⟩ ↦ ?_
        erw [Category.assoc, hfac p a]
        rw [Category.id_comp]
        exact TauCeti.CategoryTheory.strictMonoCechComplexLift_π U' (P ⋙ evalQ) _ a
      inv_hom_id := by
        refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' (P ⋙ evalQ)
          fun a ↦ ?_
        rw [Category.assoc, Category.id_comp]
        erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
        exact hfac p a }
  refine HomologicalComplex.Hom.isoOfComponents compIso fun p r hpr ↦ ?_
  obtain rfl : r = p + 1 := hpr.symm
  refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' (P ⋙ evalQ)
    fun k ↦ ?_
  dsimp only [compIso]
  rw [Functor.mapHomologicalComplex_obj_d, Category.assoc,
    TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_d_comp_π, Preadditive.comp_sum,
    Category.assoc]
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  rw [← evalQ.map_comp,
    TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_d_comp_π, evalQ.map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Preadditive.comp_zsmul, evalQ.map_zsmul]
  refine congrArg ((-1 : ℤ) ^ (m : ℕ) • ·) ?_
  rw [evalQ.map_comp, ← Category.assoc]
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]
  rfl

lemma evalStrictMonoIso_hom_f_π {R : Type u} [CommRing R] {X : Scheme.{u}} {N : ℕ}
    (U' : ULift.{u} (Fin N) → X.Opens) (P : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (q p : ℕ) (a) :
    (evalStrictMonoIso U' P q).hom.f p ≫
        TauCeti.CategoryTheory.strictMonoCechComplexπ U'
          (P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q) a =
      (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q).map
        (TauCeti.CategoryTheory.strictMonoCechComplexπ U' P a) := by
  erw [TauCeti.CategoryTheory.strictMonoCechComplexLift_π]

lemma evalStrictMonoIso_from {R : Type u} [CommRing R] {X : Scheme.{u}} {N : ℕ}
    (U' : ULift.{u} (Fin N) → X.Opens) (P : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) :
    ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q).mapHomologicalComplex
        (ComplexShape.up ℕ)).map
        ((TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app P) ≫
        (TauCeti.CategoryTheory.cechComplexFunctorMapIso U'
          (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q)).hom.app P =
      (evalStrictMonoIso U' P q).hom ≫
        (TauCeti.CategoryTheory.fromStrictMonoCechComplex U').app
          (P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q) := by
  set evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  ext p : 1
  refine Limits.Pi.hom_ext _ _ fun (b : Fin (p + 1) → ULift.{u} (Fin N)) ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f]
  have hf := TauCeti.CategoryTheory.cechComplexFunctorMapIso_hom_app_f_π U' evalQ P p b
  erw [Category.assoc, hf, ← evalQ.map_comp]
  by_cases hb : Function.Injective b
  · erw [TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π U' P p hb,
      Category.assoc, TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π U' (P ⋙ evalQ) p hb]
    simp only [evalQ.map_zsmul, evalQ.map_comp]
    erw [Preadditive.comp_zsmul]
    refine congrArg ((-1 : ℤ) ^ (Finset.univ.inversions b).card • ·) ?_
    erw [← Category.assoc, evalStrictMonoIso_hom_f_π]
    rfl
  · erw [TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective U' P p hb,
      evalQ.map_zero, Category.assoc,
      TauCeti.CategoryTheory.fromStrictMonoCechComplex_app_f_π_of_not_injective U' (P ⋙ evalQ) p hb,
      Limits.comp_zero]; rfl

lemma evalStrictMonoIso_to {R : Type u} [CommRing R] {X : Scheme.{u}} {N : ℕ}
    (U' : ULift.{u} (Fin N) → X.Opens) (P : X.Opensᵒᵖ ⥤ CochainComplex (ModuleCat.{u} R) ℕ)
    (q : ℕ) :
    (TauCeti.CategoryTheory.cechComplexFunctorMapIso U'
        (HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q)).hom.app P ≫
        (TauCeti.CategoryTheory.toStrictMonoCechComplex U').app
          (P ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q) =
      ((HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q).mapHomologicalComplex
          (ComplexShape.up ℕ)).map
          ((TauCeti.CategoryTheory.toStrictMonoCechComplex U').app P) ≫
        (evalStrictMonoIso U' P q).hom := by
  set evalQ := HomologicalComplex.eval (ModuleCat.{u} R) (ComplexShape.up ℕ) q
  ext p : 1
  refine TauCeti.CategoryTheory.strictMonoCechComplexFunctor_obj_X_hom_ext U' (P ⋙ evalQ) fun a ↦ ?_
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f, Category.assoc]
  erw [TauCeti.CategoryTheory.toStrictMonoCechComplex_app_f_π]
  have hf := TauCeti.CategoryTheory.cechComplexFunctorMapIso_hom_app_f_π U' evalQ P p a.1
  erw [hf, evalStrictMonoIso_hom_f_π, ← evalQ.map_comp,
    TauCeti.CategoryTheory.toStrictMonoCechComplex_app_f_π]
  rfl


end Lib.HilbertModularForms.Geometry.Crystalline
