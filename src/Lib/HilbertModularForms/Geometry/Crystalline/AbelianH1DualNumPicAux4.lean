module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux3
public import TauCeti.Algebra.Homology.ModuleCat.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic
import Mathlib.Tactic.Lemma

/-!
# Dual Number Deformation Picard Kernel Helpers (4/6)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Limits Opposite DualNumber TrivSqZeroExt
open TauCeti TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section CechFrames

def cechTransitionUnit {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) {W : X.Opens} {a b : X.affineOpens}
    (ia : W ⟶ a.1) (ib : W ⟶ b.1) :
    Γ(dualNumberDeformationScheme K X, preU K X W)ˣ :=
  (existsUnique_unit_smul_frameSection L.obj (F.triv a) (preMap K X ia)
    (L.obj.presheaf.map (preMap K X ib).op (frameSection L.obj (F.triv b)))
    (bijective_smul_frameSection L.obj (F.triv b) (preMap K X ib))).choose

lemma cechTransitionUnit_spec {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) {W : X.Opens} {a b : X.affineOpens}
    (ia : W ⟶ a.1) (ib : W ⟶ b.1) :
    (cechTransitionUnit F ia ib : Γ(dualNumberDeformationScheme K X, preU K X W)) •
        L.obj.presheaf.map (preMap K X ia).op (frameSection L.obj (F.triv a)) =
      L.obj.presheaf.map (preMap K X ib).op (frameSection L.obj (F.triv b)) :=
  (existsUnique_unit_smul_frameSection L.obj (F.triv a) (preMap K X ia)
    (L.obj.presheaf.map (preMap K X ib).op (frameSection L.obj (F.triv b)))
    (bijective_smul_frameSection L.obj (F.triv b) (preMap K X ib))).choose_spec.1

lemma cechTransitionUnit_unique {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) {W : X.Opens} {a b : X.affineOpens}
    (ia : W ⟶ a.1) (ib : W ⟶ b.1)
    (u : Γ(dualNumberDeformationScheme K X, preU K X W)ˣ)
    (hu : (u : Γ(dualNumberDeformationScheme K X, preU K X W)) •
        L.obj.presheaf.map (preMap K X ia).op (frameSection L.obj (F.triv a)) =
      L.obj.presheaf.map (preMap K X ib).op (frameSection L.obj (F.triv b))) :
    u = cechTransitionUnit F ia ib :=
  (existsUnique_unit_smul_frameSection L.obj (F.triv a) (preMap K X ia)
    (L.obj.presheaf.map (preMap K X ib).op (frameSection L.obj (F.triv b)))
    (bijective_smul_frameSection L.obj (F.triv b) (preMap K X ib))).choose_spec.2 u hu

lemma appLE_incl_cechTransitionUnit {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) {W : X.Opens} {a b : X.affineOpens}
    (ia : W ⟶ a.1) (ib : W ⟶ b.1) :
    ((dualNumberIncl K X).appLE (preU K X W) W (le_preimage_preU K X W)).hom
      (cechTransitionUnit F ia ib : Γ(dualNumberDeformationScheme K X, preU K X W)) = 1 := by
  have hp := congrArg
    ((dualNumberIncl K X).pullbackSectionsLE L.obj (preU K X W) W (le_preimage_preU K X W))
    (cechTransitionUnit_spec F ia ib)
  rw [map_smulₛₗ, pullbackSectionsLE_normalized_restrict F ia,
    pullbackSectionsLE_normalized_restrict F ib] at hp
  have h1 := one_smul Γ(X, W) (α.hom.app W (unitOne X W))
  exact (bijective_smul_iso_one α W).1 (hp.trans h1.symm)

def cechCocycleEntry {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) (k : Fin 2 → X.affineOpens) : Γ(X, cechOpen X k) :=
  dualNumberSectionCoord K X (isAffineOpen_cechOpen X k)
    (cechTransitionUnit F (Pi.π (fun j ↦ coverU X (k j)) 0)
      (Pi.π (fun j ↦ coverU X (k j)) 1))

abbrev unitBasePresheaf (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] :
    X.Opensᵒᵖ ⥤ ModuleCat.{u} K :=
  (sectionsBasePresheafFunctor K).obj (SheafOfModules.unit X.ringCatSheaf)

def mkCech (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] {n : ℕ}
    (f : ∀ a : Fin (n + 1) → X.affineOpens, Γ(X, cechOpen X a)) :
    ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).X n :=
  ((Limits.Pi.lift fun a : Fin (n + 1) → X.affineOpens ↦
    letI := Scheme.Modules.sectionsBaseModule K (SheafOfModules.unit X.ringCatSheaf) (cechOpen X a)
    ModuleCat.ofHom (LinearMap.toSpanSingleton K
      ((unitBasePresheaf K X).obj (op (cechOpen X a))) (f a))) ≫
    (TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).inv).hom (1 : K)

@[simp]
lemma pi_mkCech (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] {n : ℕ}
    (f : ∀ a : Fin (n + 1) → X.affineOpens, Γ(X, cechOpen X a))
    (a : Fin (n + 1) → X.affineOpens) :
    ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom ≫
      Limits.Pi.π _ a) (mkCech K X f) = f a := by
  dsimp only [mkCech, cechOpen]
  erw [← ConcreteCategory.comp_apply, Category.assoc, Iso.inv_hom_id_assoc]
  rw [Limits.limit.lift_π]
  have h1 : ∀ {M : ModuleCat.{u} K} (m : M),
      (ModuleCat.ofHom (LinearMap.toSpanSingleton K M m)).hom (1 : K) = m :=
    fun m ↦ one_smul K m
  exact @h1 ((unitBasePresheaf K X).obj (op (∏ᶜ fun j ↦ coverU X (a j)))) (f a)

lemma cech_ext (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))] {n : ℕ}
    {x y : ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).X n}
    (h : ∀ a : Fin (n + 1) → X.affineOpens,
      ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom ≫
        Limits.Pi.π _ a) x =
      ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom ≫
        Limits.Pi.π _ a) y) :
    x = y := by
  let C := (cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)
  let φx : ModuleCat.of K K ⟶ C.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton K (C.X n) x)
  let φy : ModuleCat.of K K ⟶ C.X n := ModuleCat.ofHom (LinearMap.toSpanSingleton K (C.X n) y)
  have hφ : φx = φy :=
    (cancel_mono (TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom).1 <|
      Limits.Pi.hom_ext _ _ fun a ↦ ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
        simp only [Category.assoc]
        change ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom ≫
            Limits.Pi.π _ a) (r • x) =
          ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) n).hom ≫
            Limits.Pi.π _ a) (r • y)
        rw [_root_.map_smul, _root_.map_smul, h a])
  have hx := ConcreteCategory.congr_hom hφ (1 : K)
  change (1 : K) • x = (1 : K) • y at hx
  simpa using hx

lemma d_cech1_eq_zero {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) :
    ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).d 1 2
      (mkCech K X (cechCocycleEntry F)) = 0 := by
  refine cech_ext K X fun k ↦ ?_
  rw [map_zero, ← ConcreteCategory.comp_apply,
    TauCeti.CategoryTheory.cechComplexFunctor_obj_d_comp_cechXIso_hom_π
      (coverU X) (unitBasePresheaf K X) 1 k]
  simp only [ModuleCat.hom_sum, LinearMap.sum_apply, ModuleCat.hom_zsmul,
    LinearMap.smul_apply, ConcreteCategory.comp_apply]
  have hterm (m : Fin 3) :
      ((unitBasePresheaf K X).map
          (Limits.Pi.lift fun x ↦ Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove x)).op)
        ((Limits.Pi.π (fun a ↦ (unitBasePresheaf K X).obj (op (∏ᶜ fun j ↦ coverU X (a j))))
            (k ∘ m.succAbove))
          ((TauCeti.CategoryTheory.cechXIso (coverU X) (unitBasePresheaf K X) 1).hom
            (mkCech K X (cechCocycleEntry F)))) =
      X.presheaf.map
        (Limits.Pi.lift fun x ↦ Limits.Pi.π (fun j ↦ coverU X (k j)) (m.succAbove x)).op
        (cechCocycleEntry F (k ∘ m.succAbove)) := by
    have hp := pi_mkCech K X (cechCocycleEntry F) (k ∘ m.succAbove)
    rw [ConcreteCategory.comp_apply] at hp
    change ((unitBasePresheaf K X).map _).hom _ = _
    rw [hp]
    rfl
  rw [Fin.sum_univ_three]
  erw [hterm 0, hterm 1, hterm 2]
  simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, Fin.val_two, even_two,
    Even.neg_one_pow]
  let p0 : cechOpen X k ⟶ (k 0).1 := Pi.π (fun j ↦ coverU X (k j)) 0
  let p1 : cechOpen X k ⟶ (k 1).1 := Pi.π (fun j ↦ coverU X (k j)) 1
  let p2 : cechOpen X k ⟶ (k 2).1 := Pi.π (fun j ↦ coverU X (k j)) 2
  let r (m : Fin 3) : cechOpen X k ⟶ cechOpen X (k ∘ m.succAbove) :=
    Limits.Pi.lift fun x ↦ Pi.π (fun j ↦ coverU X (k j)) (m.succAbove x)
  let u01 := Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X (r 2)).op).hom.toMonoidHom
    (cechTransitionUnit F (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 2 j))) 0)
      (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 2 j))) 1))
  let u12 := Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X (r 0)).op).hom.toMonoidHom
    (cechTransitionUnit F (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 0 j))) 0)
      (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 0 j))) 1))
  let u02 := Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X (r 1)).op).hom.toMonoidHom
    (cechTransitionUnit F (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 1 j))) 0)
      (Pi.π (fun j ↦ coverU X (k (Fin.succAbove 1 j))) 1))
  have hrest_unit {a b : X.affineOpens} {W₁ : X.Opens} (ia : W₁ ⟶ a.1) (ib : W₁ ⟶ b.1)
      (g : cechOpen X k ⟶ W₁) :
      Units.map ((dualNumberDeformationScheme K X).presheaf.map (preMap K X g).op).hom.toMonoidHom
          (cechTransitionUnit F ia ib) =
        cechTransitionUnit F (g ≫ ia) (g ≫ ib) := by
    refine cechTransitionUnit_unique F (g ≫ ia) (g ≫ ib) _ ?_
    have hsp := congrArg (L.obj.presheaf.map (preMap K X g).op) (cechTransitionUnit_spec F ia ib)
    have hcomp {U₁ U₂ U₃ : (dualNumberDeformationScheme K X).Opens} (f₁ : U₁ ⟶ U₂) (f₂ : U₂ ⟶ U₃)
        (s : Γ(L.obj, U₃)) :
        L.obj.presheaf.map f₁.op (L.obj.presheaf.map f₂.op s) =
          L.obj.presheaf.map (f₁ ≫ f₂).op s := by
      rw [← ConcreteCategory.comp_apply, ← L.obj.presheaf.map_comp, op_comp]
    rw [Scheme.Modules.map_smul, hcomp, hcomp] at hsp
    exact hsp
  have hu01 : u01 = cechTransitionUnit F p0 p1 := hrest_unit _ _ (r 2)
  have hu12 : u12 = cechTransitionUnit F p1 p2 := hrest_unit _ _ (r 0)
  have hu02 : u02 = cechTransitionUnit F p0 p2 := hrest_unit _ _ (r 1)
  have hcoc_unit : u01 * u12 = u02 := by
    rw [hu01, hu12, hu02]
    refine cechTransitionUnit_unique F p0 p2 _ ?_
    rw [Units.val_mul, mul_comm, mul_smul, cechTransitionUnit_spec F p0 p1,
      cechTransitionUnit_spec F p1 p2]
  have hc01 : X.presheaf.map (r 2).op (cechCocycleEntry F (k ∘ (2 : Fin 3).succAbove)) =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) u01 :=
    (dualNumberSectionCoord_restrict K X (isAffineOpen_cechOpen X _) (isAffineOpen_cechOpen X k)
      (r 2) _ (appLE_incl_cechTransitionUnit F _ _) u01 rfl).symm
  have hc12 : X.presheaf.map (r 0).op (cechCocycleEntry F (k ∘ (0 : Fin 3).succAbove)) =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) u12 :=
    (dualNumberSectionCoord_restrict K X (isAffineOpen_cechOpen X _) (isAffineOpen_cechOpen X k)
      (r 0) _ (appLE_incl_cechTransitionUnit F _ _) u12 rfl).symm
  have hc02 : X.presheaf.map (r 1).op (cechCocycleEntry F (k ∘ (1 : Fin 3).succAbove)) =
      dualNumberSectionCoord K X (isAffineOpen_cechOpen X k) u02 :=
    (dualNumberSectionCoord_restrict K X (isAffineOpen_cechOpen X _) (isAffineOpen_cechOpen X k)
      (r 1) _ (appLE_incl_cechTransitionUnit F _ _) u02 rfl).symm
  have h1_01 : ((dualNumberIncl K X).appLE (preU K X (cechOpen X k)) (cechOpen X k)
      (le_preimage_preU K X (cechOpen X k))).hom
      (u01 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) = 1 := by
    rw [hu01]; exact appLE_incl_cechTransitionUnit F p0 p1
  have h1_12 : ((dualNumberIncl K X).appLE (preU K X (cechOpen X k)) (cechOpen X k)
      (le_preimage_preU K X (cechOpen X k))).hom
      (u12 : Γ(dualNumberDeformationScheme K X, preU K X (cechOpen X k))) = 1 := by
    rw [hu12]; exact appLE_incl_cechTransitionUnit F p1 p2
  erw [hc01, hc12, hc02]
  rw [← hcoc_unit,
    dualNumberSectionCoord_mul K X (isAffineOpen_cechOpen X k) u01 u12 h1_01 h1_12]
  abel

def cech1Cocycle {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] [X.IsSeparated]
    {L : InvertibleSheaf (dualNumberDeformationScheme K X)}
    {α : (𝟙_ X.Modules) ≅ (Scheme.Modules.pullback (dualNumberIncl K X)).obj L.obj}
    (F : NormalizedFrame K X L α) :
    ((cechComplexFunctor (coverU X)).obj (unitBasePresheaf K X)).cycles 1 :=
  HomologicalComplex.moduleCatCyclesMk _ (mkCech K X (cechCocycleEntry F)) 2 (by simp)
    (d_cech1_eq_zero F)


end CechFrames

end Lib.HilbertModularForms.Geometry.Crystalline
