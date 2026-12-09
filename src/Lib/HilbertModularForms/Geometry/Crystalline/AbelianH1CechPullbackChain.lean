module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechCup
public import TauCeti.Topology.Sheaves.Cech.Pullback
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Cech.Cup

/-!
# Cochain Pullback on Čech Complexes of the Structure Sheaf

Constructs `structureAlgComap` and `cechPullbackChain` for morphisms over `Spec (.of R)`, proves
compatibility with `cechCupHomology` and `cechOneHomology`, and proves identity and composition
identities at the cochain level.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace Lib.HilbertModularForms.Geometry.Crystalline

variable (R : Type u) [CommRing R]

/-- Pullback of sections of the structure sheaf along `f : X ⟶ Y` over `Spec (.of R)`. -/
@[expose] def structureAlgComap {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] :
    structureAlgPresheaf R Y ⟶
      (TopCat.Presheaf.pushforward (AlgCat.{u} R) f.base).obj (structureAlgPresheaf R X) where
  app W :=
    letI : Algebra R Γ(Y, W.unop) := ((Y.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    letI : Algebra R Γ(X, ((Opens.map f.base).op.obj W).unop) :=
      ((X.baseRingToStructurePresheaf R).app ((Opens.map f.base).op.obj W)).hom.toAlgebra
    AlgCat.ofHom
      { toFun := (f.app W.unop).hom
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun r ↦ app_baseRingToStructurePresheaf R f W.unop r }
  naturality {W V} i := by
    let : Algebra R Γ(Y, W.unop) := ((Y.baseRingToStructurePresheaf R).app W).hom.toAlgebra
    let : Algebra R Γ(X, ((Opens.map f.base).op.obj V).unop) :=
      ((X.baseRingToStructurePresheaf R).app ((Opens.map f.base).op.obj V)).hom.toAlgebra
    apply AlgCat.hom_ext; ext x
    exact ConcreteCategory.congr_hom (f.naturality i) x

/-- Underlying presheaf of `R`-modules morphism of `structureAlgComap`. -/
abbrev structureAlgComapMod {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] :
    (structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) ⟶
      (TopCat.Presheaf.pushforward (ModuleCat.{u} R) f.base).obj
        (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) :=
  Functor.whiskerRight (structureAlgComap R f) (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))

/-- Čech complex pullback along `f : X ⟶ Y` for a cover `U` of `Y`. -/
abbrev cechPullbackChain {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι : Type u}
    (U : ι → Y.Opens) :
    cechAlgebraComplex U (structureAlgPresheaf R Y) ⟶
      cechAlgebraComplex (fun i ↦ f ⁻¹ᵁ U i) (structureAlgPresheaf R X) :=
  f.base.cechComplexPullback U (structureAlgComapMod R f)

theorem homologyMap_cechPullbackChain_cup {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι : Type u} (U : ι → Y.Opens)
    {p q n : ℕ} (h : p + q = n) (a : (cechAlgebraComplex U (structureAlgPresheaf R Y)).homology p)
    (b : (cechAlgebraComplex U (structureAlgPresheaf R Y)).homology q) :
    (HomologicalComplex.homologyMap (cechPullbackChain R f U) n).hom
        (cechCupHomology U (structureAlgPresheaf R Y) p q n h a b) =
      cechCupHomology (fun i ↦ f ⁻¹ᵁ U i) (structureAlgPresheaf R X) p q n h
        ((HomologicalComplex.homologyMap (cechPullbackChain R f U) p).hom a)
        ((HomologicalComplex.homologyMap (cechPullbackChain R f U) q).hom b) := by
  obtain ⟨a₀, rfl⟩ :=
    (cechAlgebraComplex U (structureAlgPresheaf R Y)).moduleCat_homologyπ_surjective p a
  obtain ⟨b₀, rfl⟩ :=
    (cechAlgebraComplex U (structureAlgPresheaf R Y)).moduleCat_homologyπ_surjective q b
  simp only [cechCupHomology_homologyπ, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact f.base.cechComplexPullback_cechCup U (structureAlgComap R f) h _ _

theorem homologyMap_cechPullbackChain_one {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))] {ι : Type u} (U : ι → Y.Opens) :
    (HomologicalComplex.homologyMap (cechPullbackChain R f U) 0).hom
        (cechOneHomology U (structureAlgPresheaf R Y)) =
      cechOneHomology (fun i ↦ f ⁻¹ᵁ U i) (structureAlgPresheaf R X) := by
  rw [cechOneHomology_def, cechOneHomology_def, HomologicalComplex.moduleCat_homologyMap_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
    HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact f.base.cechComplexPullback_cechOne U (structureAlgComap R f)

lemma cechPullbackChain_id_comp_map {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {ι : Type u} (U : ι → X.Opens) :
    let φ : FormalCoproduct.mk _ U ⟶ FormalCoproduct.mk _ (fun i ↦ 𝟙 X ⁻¹ᵁ U i) :=
      ⟨id, fun _ ↦ homOfLE le_rfl⟩
    cechPullbackChain R (𝟙 X) U ≫
        cechComplexMap (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) φ =
      𝟙 _ := by
  intro φ
  let P := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  ext n : 1
  rw [← cancel_mono (cechXIso U P n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h1' : (cechComplexMap P φ).f n ≫ (cechXIso U P n).hom ≫ Pi.π _ a =
      (cechXIso (fun i ↦ (𝟙 X : X ⟶ X) ⁻¹ᵁ U i) P n).hom ≫ Pi.π _ a ≫
        P.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
    dsimp only [φ]
    exact (_ ≫= cechXIso_hom_π U P n a).trans ((cechComplexMap_f_π P φ n a).trans
      ((cechXIso_hom_π _ P n a).symm =≫ _))
  have h2' : (cechPullbackChain R (𝟙 X) U).f n ≫
      (cechXIso (fun i ↦ (𝟙 X : X ⟶ X) ⁻¹ᵁ U i) P n).hom ≫ Pi.π _ a =
      (cechXIso U P n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R (𝟙 X)).app _ ≫
        P.map (inv (piComparison (Opens.map (𝟙 X : X ⟶ X).base) (fun j ↦ U (a j)))).op :=
    (_ ≫= cechXIso_hom_π _ P n a).trans
      (((𝟙 X : X ⟶ X).base.cechComplexPullback_f_π U (structureAlgComapMod R (𝟙 X)) n a).trans
        ((cechXIso_hom_π U P n a).symm =≫ _))
  have hL : (cechPullbackChain R (𝟙 X) U ≫ cechComplexMap P φ).f n ≫ (cechXIso U P n).hom ≫ Pi.π _ a =
      (cechXIso U P n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R (𝟙 X)).app _ ≫
        P.map (inv (piComparison (Opens.map (𝟙 X : X ⟶ X).base) (fun j ↦ U (a j)))).op ≫
        P.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
    rw [HomologicalComplex.comp_f, Category.assoc, h1', reassoc_of% h2']
    exact _ ≫= (_ ≫= Category.assoc _ _ _)
  refine hL.trans ?_
  trans (cechXIso U P n).hom ≫ Pi.π _ a ≫ 𝟙 _
  · congr 2
    apply ModuleCat.hom_ext; ext x
    dsimp only [P, Functor.comp_obj, Functor.comp_map, structureAlgPresheaf, forget₂,
      ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_id,
      LinearMap.id_apply]
    let A : X.Opens := ∏ᶜ fun j ↦ U (a j)
    change ((𝟙 X : X ⟶ X).app A ≫ X.presheaf.map _ ≫ X.presheaf.map _) (show Γ(X, A) from x) =
      (𝟙 Γ(X, A)) (show Γ(X, A) from x)
    refine ConcreteCategory.congr_hom ?_ (show Γ(X, A) from x)
    rw [Scheme.Hom.id_app]
    erw [Category.id_comp, ← X.presheaf.map_comp, ← op_comp]
    exact (congrArg (fun k : A ⟶ A ↦ X.presheaf.map k.op)
      (Subsingleton.elim _ (𝟙 A))).trans (X.presheaf.map_id _)
  · simp

lemma cechPullbackChain_comp {X Y Z : Scheme.{u}} [X.Over (Spec (.of R))]
    [Y.Over (Spec (.of R))] [Z.Over (Spec (.of R))]
    (g : X ⟶ Y) (f : Y ⟶ Z) [g.IsOver (Spec (.of R))] [f.IsOver (Spec (.of R))]
    {ι : Type u} (U : ι → Z.Opens) :
    let φ : FormalCoproduct.mk _ (fun i ↦ (g ≫ f) ⁻¹ᵁ U i) ⟶
        FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ (f ⁻¹ᵁ U i)) :=
      ⟨id, fun _ ↦ homOfLE le_rfl⟩
    cechPullbackChain R (g ≫ f) U =
      cechPullbackChain R f U ≫ cechPullbackChain R g (fun i ↦ f ⁻¹ᵁ U i) ≫
        cechComplexMap (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) φ := by
  intro φ
  let PZ := structureAlgPresheaf R Z ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let PY := structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  let PX := structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)
  ext n : 1
  rw [← cancel_mono (cechXIso _ PX n).hom]
  refine Pi.hom_ext _ _ fun a ↦ ?_
  have h1' : (cechComplexMap PX φ).f n ≫ (cechXIso _ PX n).hom ≫ Pi.π _ a =
      (cechXIso (fun i ↦ g ⁻¹ᵁ (f ⁻¹ᵁ U i)) PX n).hom ≫ Pi.π _ a ≫
        PX.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
    dsimp only [φ]
    exact (_ ≫= cechXIso_hom_π _ PX n a).trans ((cechComplexMap_f_π PX φ n a).trans
      ((cechXIso_hom_π _ PX n a).symm =≫ _))
  have h2' : (cechPullbackChain R g (fun i ↦ f ⁻¹ᵁ U i)).f n ≫
      (cechXIso (fun i ↦ g ⁻¹ᵁ (f ⁻¹ᵁ U i)) PX n).hom ≫ Pi.π _ a =
      (cechXIso _ PY n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R g).app _ ≫
        PX.map (inv (piComparison (Opens.map g.base) (fun j ↦ f ⁻¹ᵁ U (a j)))).op :=
    (_ ≫= cechXIso_hom_π _ PX n a).trans
      ((g.base.cechComplexPullback_f_π _ (structureAlgComapMod R g) n a).trans
        ((cechXIso_hom_π _ PY n a).symm =≫ _))
  have h3' : (cechPullbackChain R f U).f n ≫ (cechXIso _ PY n).hom ≫ Pi.π _ a =
      (cechXIso U PZ n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R f).app _ ≫
        PY.map (inv (piComparison (Opens.map f.base) (fun j ↦ U (a j)))).op :=
    (_ ≫= cechXIso_hom_π _ PY n a).trans
      ((f.base.cechComplexPullback_f_π U (structureAlgComapMod R f) n a).trans
        ((cechXIso_hom_π U PZ n a).symm =≫ _))
  have h4' : (cechPullbackChain R (g ≫ f) U).f n ≫ (cechXIso _ PX n).hom ≫ Pi.π _ a =
      (cechXIso U PZ n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R (g ≫ f)).app _ ≫
        PX.map (inv (piComparison (Opens.map (g ≫ f).base) (fun j ↦ U (a j)))).op :=
    (_ ≫= cechXIso_hom_π _ PX n a).trans
      (((g ≫ f).base.cechComplexPullback_f_π U (structureAlgComapMod R (g ≫ f)) n a).trans
        ((cechXIso_hom_π U PZ n a).symm =≫ _))
  have hR : ((cechPullbackChain R f U ≫ cechPullbackChain R g (fun i ↦ f ⁻¹ᵁ U i) ≫
      cechComplexMap PX φ).f n) ≫ (cechXIso _ PX n).hom ≫ Pi.π _ a =
      (cechXIso U PZ n).hom ≫ Pi.π _ a ≫ (structureAlgComapMod R f).app _ ≫
        PY.map (inv (piComparison (Opens.map f.base) (fun j ↦ U (a j)))).op ≫
        (structureAlgComapMod R g).app _ ≫
        PX.map (inv (piComparison (Opens.map g.base) (fun j ↦ f ⁻¹ᵁ U (a j)))).op ≫
        PX.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op := by
    rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, Category.assoc, Category.assoc, h1',
      reassoc_of% h2']
    simpa only [Category.assoc] using h3' =≫
      ((structureAlgComapMod R g).app _ ≫
        PX.map (inv (piComparison (Opens.map g.base) (fun j ↦ f ⁻¹ᵁ U (a j)))).op ≫
        PX.map (Limits.Pi.map fun j ↦ φ.φ (a j)).op)
  refine h4'.trans (Eq.trans ?_ hR.symm)
  congr 2
  apply ModuleCat.hom_ext; ext x
  dsimp only [PZ, PY, PX, Functor.comp_obj, Functor.comp_map, structureAlgPresheaf, forget₂,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  let A : Z.Opens := ∏ᶜ fun j ↦ U (a j)
  let B : Y.Opens := ∏ᶜ fun j ↦ f ⁻¹ᵁ U (a j)
  let D : X.Opens := ∏ᶜ fun j ↦ (g ≫ f) ⁻¹ᵁ U (a j)
  have h1'' : D ≤ g ⁻¹ᵁ B :=
    (Limits.Pi.map fun j ↦ (φ.φ (a j) : (g ≫ f) ⁻¹ᵁ U (a j) ⟶ g ⁻¹ᵁ (f ⁻¹ᵁ U (a j)))).le.trans
      (inv (piComparison (Opens.map g.base) (fun j ↦ f ⁻¹ᵁ U (a j)))).le
  have h2'' : B ≤ f ⁻¹ᵁ A := (inv (piComparison (Opens.map f.base) (fun j ↦ U (a j)))).le
  have h12 : D ≤ (g ≫ f) ⁻¹ᵁ A := h1''.trans ((Opens.map g.base).map (homOfLE h2'')).le
  change ((g ≫ f).app A ≫ X.presheaf.map _) (show Γ(Z, A) from x) =
    (f.app A ≫ Y.presheaf.map _ ≫ g.app B ≫ X.presheaf.map _ ≫ X.presheaf.map _) (show Γ(Z, A) from x)
  refine ConcreteCategory.congr_hom ?_ (show Γ(Z, A) from x)
  have hcomp : f.appLE A B h2'' ≫ g.appLE B D h1'' = (g ≫ f).appLE A D h12 :=
    Scheme.Hom.appLE_comp_appLE g f A B D h2'' h1''
  simp only [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, ← Category.assoc]
  rw [← hcomp]

end Lib.HilbertModularForms.Geometry.Crystalline

end
