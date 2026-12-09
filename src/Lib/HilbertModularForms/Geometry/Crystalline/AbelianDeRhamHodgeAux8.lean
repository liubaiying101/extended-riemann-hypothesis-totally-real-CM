module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianDeRhamHodgeAux7
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
public import Lib.HilbertModularForms.Geometry.Crystalline.DeRhamAffineFormsIso
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Pullback
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianOmegaPullbackAux3
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Lemmas for Char-2-Safe Degree-1 Hodge Degeneration (Part 8)

Row-0 / row-1 comparison maps `eRow0Coh`, `row1ToCoh` into `H¹(X, 𝒪_X)`, their pullback
compatibilities (`row0_pullback_coh`, `row1_pullback_zero`, `row1_pullback_eq`), and the
splitting criterion `row1_sum_eq_zero`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules MonoidalCategory
open CartesianMonoidalCategory MonObj
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

def row0AlgIso (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    (affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0) ≅
      (structureAlgPresheaf R X ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) :=
  NatIso.ofComponents (fun V ↦ letI := sectionsAlgebraOver R X V.unop
    let e := exteriorPower.zeroEquiv Γ(X, V.unop) Ω[Γ(X, V.unop)⁄R]
    LinearEquiv.toModuleIso
      { toFun := fun ω ↦ e ω, invFun := fun b ↦ e.symm b, left_inv := e.left_inv, right_inv := e.right_inv,
        map_add' := map_add e, map_smul' := fun r ω ↦ by
          change e (r • ω) = ((X.baseRingToStructurePresheaf R).app V).hom r * e ω
          erw [e.map_smul]; rfl })
    fun {V₁ V₂} i ↦ by
      ext ω; let _ := sectionsAlgebraOver R X V₁.unop; let _ := sectionsAlgebraOver R X V₂.unop
      change (exteriorPower.zeroEquiv Γ(X, V₂.unop) Ω[Γ(X, V₂.unop)⁄R]) (((affineDeRhamRestriction R X i.unop.le).f 0).hom ω) =
        (X.presheaf.map i).hom ((exteriorPower.zeroEquiv Γ(X, V₁.unop) Ω[Γ(X, V₁.unop)⁄R]) ω)
      exact (congrArg (exteriorPower.zeroEquiv Γ(X, V₂.unop) Ω[Γ(X, V₂.unop)⁄R])
        (TauCeti.DeRham.complexMap_f_apply (sectionsResAlgHom R X i.unop.le) 0 ω)).trans
        (TauCeti.DeRham.zeroEquiv_pullback (sectionsResAlgHom R X i.unop.le) ω)

lemma row0AlgNat {R : Type u} [CommRing R] {X P : Scheme.{u}} [X.Over (Spec (.of R))]
    [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))] :
    evalPresheafPullback R g 0 ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) g.base).map (row0AlgIso R P).hom =
      (row0AlgIso R X).hom ≫ structureAlgComapMod R g := by
  ext V ω; let _ := sectionsAlgebraOver R X V.unop; let _ := sectionsAlgebraOver R P (g ⁻¹ᵁ V.unop)
  change (exteriorPower.zeroEquiv Γ(P, g ⁻¹ᵁ V.unop) Ω[Γ(P, g ⁻¹ᵁ V.unop)⁄R]) (((affineDeRhamPullback R g le_rfl).f 0).hom ω) =
    (g.app V.unop).hom ((exteriorPower.zeroEquiv Γ(X, V.unop) Ω[Γ(X, V.unop)⁄R]) ω)
  exact (congrArg (exteriorPower.zeroEquiv Γ(P, g ⁻¹ᵁ V.unop) Ω[Γ(P, g ⁻¹ᵁ V.unop)⁄R])
    (TauCeti.DeRham.complexMap_f_apply (sectionsPullbackAlgHom R g le_rfl) 0 ω)).trans
    ((TauCeti.DeRham.zeroEquiv_pullback (sectionsPullbackAlgHom R g le_rfl) ω).trans
      (congrArg (fun φ : Γ(X, V.unop) ⟶ Γ(P, g ⁻¹ᵁ V.unop) ↦ φ.hom _) (Scheme.Hom.appLE_eq_app g)))

def eRow0Coh (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) :
    letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
    ((hodgeFiltrationShortComplex R X U).X₃.homology 1) →ₗ[R] Cohomology (unitMod X) 1 :=
  letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  (cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1).toLinearMap ∘ₗ
    (HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map (row0AlgIso R X).hom) 1).hom ∘ₗ
    (HomologicalComplex.homologyMap (rowToCech R X U 0) 1).hom

lemma eRow0Coh_injective (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) :
    letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
    Function.Injective (eRow0Coh R X U hU hcover) := by
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  have h1 : IsIso (HomologicalComplex.homologyMap (rowToCech R X U 0) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).mp (QuasiIso.quasiIsoAt 1)
  have h2 : IsIso (HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map (row0AlgIso R X).hom) 1) :=
    inferInstance
  exact (cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1).injective.comp
    ((ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map (row0AlgIso R X).hom) 1)).1.comp
      (ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap (rowToCech R X U 0) 1)).1)

lemma row0_pullback_coh {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] [CompactSpace X] [CompactSpace P]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (P ↘ Spec (.of R))]
    (g : P ⟶ X) [g.IsOver (Spec (.of R))] {N L : ℕ} (U : Fin N → X.Opens) (W : Fin L → P.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ l, W l = ⊤)
    (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l))
    (x : (hodgeFiltrationShortComplex R X U).X₃.homology 1) :
    letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
    letI : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
    eRow0Coh R P W hW hWcov ((HomologicalComplex.homologyMap (((HomologicalComplex.eval
        (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1).hom x) =
      cechPullbackHom R g 1 (eRow0Coh R X U hU hcover x) := by
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let _ : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
  let φ : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ uCov U i) :=
    ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτ l.down)⟩
  have hcomp : HomologicalComplex.homologyMap (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 0).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1 ≫
      HomologicalComplex.homologyMap (rowToCech R P W 0) 1 ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor (uCov W)).map (row0AlgIso R P).hom) 1 =
      HomologicalComplex.homologyMap (rowToCech R X U 0) 1 ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map (row0AlgIso R X).hom) 1 ≫
      HomologicalComplex.homologyMap (cechPullbackChain R g (uCov U)) 1 ≫
      HomologicalComplex.homologyMap (cechComplexMap _ φ) 1 := by
    rw [← Category.assoc, rowToCech_pullback g U W τ hτ 0, Category.assoc, ← HomologicalComplex.homologyMap_comp,
      Category.assoc]
    erw [(TauCeti.CategoryTheory.cechComplexMap_naturality _ (row0AlgIso R P).hom φ).symm]
    rw [← Category.assoc (g.base.cechComplexPullback _ _)]
    erw [← TopCat.Hom.cechComplexPullback_naturality g.base (uCov U) _ _ (row0AlgIso R X).hom (row0AlgIso R P).hom
      (row0AlgNat g).symm]
    rw [Category.assoc, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  have hx := congrArg (fun f ↦ (cechCohomologyLinearEquiv R P (uCov W) (uCov_aff hW) (uCov_sup hWcov) 1) (f.hom x)) hcomp
  rw [cechPullbackHom_eq R g (uCov U) (uCov W) (uCov_aff hU) (uCov_aff hW) (uCov_sup hcover) (uCov_sup hWcov) φ 1]
  dsimp only [eRow0Coh, cechPullbackAlong]
  simp only [LinearEquiv.coe_coe, LinearMap.comp_apply, ModuleCat.hom_comp, LinearEquiv.symm_apply_apply] at hx ⊢
  exact hx

def affineDeRhamToFormsNat (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] (q : ℕ) :
    (affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) q) ⟶
      (sectionsBasePresheafFunctor R).obj (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) q) where
  app V := affineDeRhamToForms R X q V.unop
  naturality _ _ f := by have h := affineDeRhamToForms_naturality R X q f.unop.le; rwa [Subsingleton.elim (homOfLE f.unop.le).op f] at h

def row1ToCoh (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) (α : TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1 ⟶ unitMod X) :
    letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
    (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).obj
      (cechDeRhamBicomplex R X U)).homology 1 →ₗ[R] Cohomology (unitMod X) 1 :=
  letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  (cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1).toLinearMap ∘ₗ
    (HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map
      (affineDeRhamToFormsNat R X 1 ≫ (sectionsBasePresheafFunctor R).map α ≫
        (structureAlgPresheafForgetIso R X).inv)) 1).hom ∘ₗ
    (HomologicalComplex.homologyMap (rowToCech R X U 1) 1).hom

lemma row1_pullback_zero {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] (g : P ⟶ X) [g.IsOver (Spec (.of R))]
    {N L : ℕ} (U : Fin N → X.Opens) (W : Fin L → P.Opens)
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ l, W l = ⊤)
    (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l))
    (α_P : TauCeti.AlgebraicGeometry.differentialForms R (P ↘ Spec (.of R)) 1 ⟶ unitMod P)
    (h0 : TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ α_P = 0)
    (y : (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).obj
      (cechDeRhamBicomplex R X U)).homology 1) :
    letI : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
    row1ToCoh R P W hW hWcov α_P ((HomologicalComplex.homologyMap (((HomologicalComplex.eval
        (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1).hom y) = 0 := by
  let _ : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
  let φ : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ uCov U i) :=
    ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτ l.down)⟩
  let ηP := affineDeRhamToFormsNat R P 1 ≫ (sectionsBasePresheafFunctor R).map α_P ≫ (structureAlgPresheafForgetIso R P).inv
  have hcomp0 : evalPresheafPullback R g 1 ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) g.base).map ηP = 0 := by
    ext V ω
    have hpb := affineDeRhamToForms_pullback R g 1 (le_rfl : g ⁻¹ᵁ V.unop ≤ g ⁻¹ᵁ V.unop) ω
    have h0app : (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ α_P).app (g ⁻¹ᵁ V.unop) = 0 := by rw [h0]; rfl
    change ((structureAlgPresheafForgetIso R P).inv.app _).hom
        ((α_P.app _) ((affineDeRhamToForms R P 1 _).hom (((affineDeRhamPullback R g le_rfl).f 1).hom ω))) = 0
    rw [hpb]; change ((structureAlgPresheafForgetIso R P).inv.app _).hom
        ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ α_P).app (g ⁻¹ᵁ V.unop) _) = 0
    rw [h0app]; rfl
  have hcomp : HomologicalComplex.homologyMap (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1 ≫
      HomologicalComplex.homologyMap (rowToCech R P W 1) 1 ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor (uCov W)).map ηP) 1 = 0 := by
    rw [← Category.assoc, rowToCech_pullback g U W τ hτ 1, Category.assoc, ← HomologicalComplex.homologyMap_comp,
      Category.assoc]
    erw [(TauCeti.CategoryTheory.cechComplexMap_naturality _ ηP φ).symm]
    rw [← Category.assoc (g.base.cechComplexPullback _ _)]
    erw [← TopCat.Hom.cechComplexPullback_naturality g.base (uCov U) (evalPresheafPullback R g 1) 0 0 ηP
      (by simp [hcomp0])]
    have hzero : (cechComplexFunctor (uCov U)).map (0 : affineDeRhamPresheaf R X ⋙ HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1 ⟶
        g.base _* (structureAlgPresheaf R P ⋙ forget₂ (AlgCat R) (ModuleCat R))) = 0 := by
      ext p : 1; rw [TauCeti.CategoryTheory.cechComplexFunctor_map_f]; apply Limits.Pi.hom_ext; intro c
      erw [Limits.Pi.map_π, NatTrans.app_zero, Limits.zero_comp, Limits.comp_zero]
    rw [Category.assoc, hzero, Limits.zero_comp, HomologicalComplex.homologyMap_zero,
      Limits.comp_zero]
  have hy0 := congrArg (fun f ↦ (cechCohomologyLinearEquiv R P (uCov W) (uCov_aff hW) (uCov_sup hWcov) 1) (f.hom y)) hcomp
  dsimp only [row1ToCoh, LinearEquiv.coe_coe, LinearMap.comp_apply]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] using hy0

lemma row1_pullback_eq {R : Type u} [CommRing R] {X P : Scheme.{u}}
    [X.Over (Spec (.of R))] [P.Over (Spec (.of R))] [CompactSpace X] [CompactSpace P]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (P ↘ Spec (.of R))]
    (g : P ⟶ X) [g.IsOver (Spec (.of R))] {N L : ℕ} (U : Fin N → X.Opens) (W : Fin L → P.Opens)
    (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (hW : ∀ s : Finset (Fin L), s.Nonempty → IsAffineOpen (s.inf W)) (hWcov : ⨆ l, W l = ⊤)
    (τ : Fin L → Fin N) (hτ : ∀ l, W l ≤ g ⁻¹ᵁ U (τ l))
    (α_X : TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1 ⟶ unitMod X)
    (α_P : TauCeti.AlgebraicGeometry.differentialForms R (P ↘ Spec (.of R)) 1 ⟶ unitMod P)
    (heq : TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ α_P =
      (Scheme.Modules.pullback g).map α_X ≫ (pullbackObjUnitIso g).hom)
    (y : (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).obj
      (cechDeRhamBicomplex R X U)).homology 1) :
    letI : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
    letI : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
    row1ToCoh R P W hW hWcov α_P ((HomologicalComplex.homologyMap (((HomologicalComplex.eval
        (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1).hom y) =
      cechPullbackHom R g 1 (row1ToCoh R X U hU hcover α_X y) := by
  let _ : Module R (Cohomology (unitMod X) 1) := cohomologyBaseModule R X (unitMod X) 1
  let _ : Module R (Cohomology (unitMod P) 1) := cohomologyBaseModule R P (unitMod P) 1
  let φ : FormalCoproduct.mk _ (uCov W) ⟶ FormalCoproduct.mk _ (fun i ↦ g ⁻¹ᵁ uCov U i) :=
    ⟨fun l ↦ ⟨τ l.down⟩, fun l ↦ homOfLE (hτ l.down)⟩
  let ηX := affineDeRhamToFormsNat R X 1 ≫ (sectionsBasePresheafFunctor R).map α_X ≫ (structureAlgPresheafForgetIso R X).inv
  let ηP := affineDeRhamToFormsNat R P 1 ≫ (sectionsBasePresheafFunctor R).map α_P ≫ (structureAlgPresheafForgetIso R P).inv
  have hnat : evalPresheafPullback R g 1 ≫ (TopCat.Presheaf.pushforward (ModuleCat.{u} R) g.base).map ηP =
      ηX ≫ structureAlgComapMod R g := by
    ext V ω
    have hpb := affineDeRhamToForms_pullback R g 1 (le_rfl : g ⁻¹ᵁ V.unop ≤ g ⁻¹ᵁ V.unop) ω
    let r : Γ(X, V.unop) := (α_X.app V.unop) ((affineDeRhamToForms R X 1 V.unop).hom ω)
    have hsec : (α_P.app (g ⁻¹ᵁ V.unop)) ((TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1).app (g ⁻¹ᵁ V.unop)
          (g.pullbackSections _ V.unop ((affineDeRhamToForms R X 1 V.unop).hom ω))) = (g.app V.unop).hom r := by
      change (TauCeti.AlgebraicGeometry.differentialFormsPullbackHom R g 1 ≫ α_P).app (g ⁻¹ᵁ V.unop) _ = _
      rw [heq]; erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, Scheme.Hom.pullbackSections_naturality]
      have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε g V.unop r
      rw [Scheme.Modules.sectionsFunctor_ε, Scheme.Modules.sectionsFunctor_ε] at hε
      exact hε
    change ((structureAlgPresheafForgetIso R P).inv.app _).hom ((α_P.app _) ((affineDeRhamToForms R P 1 _).hom
        (((affineDeRhamPullback R g le_rfl).f 1).hom ω))) = _
    erw [hpb, Scheme.Hom.pullbackSectionsLE_self]; exact hsec
  have hcomp : HomologicalComplex.homologyMap (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).map
        (cechDeRhamBicomplexPullback R g U W τ hτ)) 1 ≫
      HomologicalComplex.homologyMap (rowToCech R P W 1) 1 ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor (uCov W)).map ηP) 1 =
      HomologicalComplex.homologyMap (rowToCech R X U 1) 1 ≫
      HomologicalComplex.homologyMap ((cechComplexFunctor (uCov U)).map ηX) 1 ≫
      HomologicalComplex.homologyMap (cechPullbackChain R g (uCov U)) 1 ≫
      HomologicalComplex.homologyMap (cechComplexMap _ φ) 1 := by
    rw [← Category.assoc, rowToCech_pullback g U W τ hτ 1, Category.assoc, ← HomologicalComplex.homologyMap_comp,
      Category.assoc]
    erw [(TauCeti.CategoryTheory.cechComplexMap_naturality _ ηP φ).symm]
    rw [← Category.assoc (g.base.cechComplexPullback _ _)]
    erw [← TopCat.Hom.cechComplexPullback_naturality g.base (uCov U) _ _ ηX ηP hnat.symm]
    rw [Category.assoc, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  have hx := congrArg (fun f ↦ (cechCohomologyLinearEquiv R P (uCov W) (uCov_aff hW) (uCov_sup hWcov) 1) (f.hom y)) hcomp
  rw [cechPullbackHom_eq R g (uCov U) (uCov W) (uCov_aff hU) (uCov_aff hW) (uCov_sup hcover) (uCov_sup hWcov) φ 1]
  dsimp only [row1ToCoh, cechPullbackAlong, LinearEquiv.coe_coe, LinearMap.comp_apply]
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, LinearEquiv.symm_apply_apply] using hx

lemma row1_sum_eq_zero {R : Type u} [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {N : ℕ} (U : Fin N → X.Opens) (hU : ∀ s : Finset (Fin N), s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤) {k : ℕ}
    (a : Fin k → (TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1 ⟶ unitMod X))
    (b : Fin k → (unitMod X ⟶ TauCeti.AlgebraicGeometry.differentialForms R (X ↘ Spec (.of R)) 1))
    (hab : ∑ j, a j ≫ b j = 𝟙 _)
    (y : (((HomologicalComplex.eval (ModuleCat.{u} R) (.up ℕ) 1).mapHomologicalComplex (.up ℕ)).obj
      (cechDeRhamBicomplex R X U)).homology 1)
    (hy : ∀ j, (letI := cohomologyBaseModule R X (unitMod X) 1; row1ToCoh R X U hU hcover (a j) y = 0)) :
    y = 0 := by
  let _ := cohomologyBaseModule R X (unitMod X) 1
  have hformsIso (p : ℕ) (c : Fin (p + 1) → ULift.{u} (Fin N)) :
      IsIso ((affineDeRhamToFormsNat R X 1).app (op (∏ᶜ fun j ↦ uCov U (c j)))) := by
    classical
    refine isIso_affineDeRhamToForms R X 1 ?_
    rw [CompleteLattice.finite_product_eq_finset_image_inf (uCov U) c]
    exact uCov_aff hU (Finset.univ.image c) ⟨c 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hnatIso : IsIso ((cechComplexFunctor (uCov U)).map (affineDeRhamToFormsNat R X 1)) := by
    have (p : ℕ) : IsIso (((cechComplexFunctor (uCov U)).map (affineDeRhamToFormsNat R X 1)).f p) := by
      rw [TauCeti.CategoryTheory.cechComplexFunctor_map_f]
      exact (Limits.Pi.mapIso fun c ↦ @asIso _ _ _ _ _ (hformsIso p c)).isIso_hom
    exact HomologicalComplex.Hom.isIso_of_components _
  have hrowIso : IsIso (HomologicalComplex.homologyMap (rowToCech R X U 1) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).mp (QuasiIso.quasiIsoAt 1)
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} R) (ComplexShape.up ℕ) 1
  let u := (H.map ((cechComplexFunctor (uCov U)).map (affineDeRhamToFormsNat R X 1))).hom
    ((H.map (rowToCech R X U 1)).hom y)
  have hu_j (j : Fin k) : (H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (a j)))).hom u = 0 := by
    have hhy := hy j; dsimp only [row1ToCoh, LinearMap.comp_apply] at hhy
    have : IsIso (H.map ((cechComplexFunctor (uCov U)).map (structureAlgPresheafForgetIso R X).inv)) := by
      rw [HomologicalComplex.homologyFunctor_map]; infer_instance
    have hrew : ((cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1)
        ((H.map ((cechComplexFunctor (uCov U)).map (structureAlgPresheafForgetIso R X).inv)).hom
          ((H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (a j)))).hom u))) = 0 := by
      dsimp only [u, H]
      simp only [HomologicalComplex.homologyFunctor_map, Functor.map_comp,
        HomologicalComplex.homologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply] at hhy ⊢
      exact hhy
    exact (ConcreteCategory.bijective_of_isIso (H.map ((cechComplexFunctor (uCov U)).map (structureAlgPresheafForgetIso R X).inv))).1
      ((cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1).injective
        (hrew.trans (LinearEquiv.map_zero (cechCohomologyLinearEquiv R X (uCov U) (uCov_aff hU) (uCov_sup hcover) 1)).symm) |>.trans
          (map_zero _).symm)
  have hmap_add {M₁ M₂ : X.Modules} (f g : M₁ ⟶ M₂) :
      (cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (f + g)) =
        (cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map f) +
        (cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map g) := by
    ext p : 1
    rw [HomologicalComplex.add_f_apply, TauCeti.CategoryTheory.cechComplexFunctor_map_f,
      TauCeti.CategoryTheory.cechComplexFunctor_map_f, TauCeti.CategoryTheory.cechComplexFunctor_map_f]
    apply Limits.Pi.hom_ext; intro c
    erw [Preadditive.add_comp, Limits.Pi.map_π, Limits.Pi.map_π, Limits.Pi.map_π, ← Preadditive.comp_add]; rfl
  have hmap_zero {M₁ M₂ : X.Modules} :
      (cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (0 : M₁ ⟶ M₂)) = 0 := by
    ext p : 1; rw [TauCeti.CategoryTheory.cechComplexFunctor_map_f]; apply Limits.Pi.hom_ext; intro c
    erw [Limits.Pi.map_π, HomologicalComplex.zero_f, Limits.zero_comp, Limits.comp_zero]
  have hsum_s : ∀ s : Finset (Fin k),
      H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (∑ j ∈ s, a j ≫ b j))) =
        ∑ j ∈ s, H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (a j ≫ b j))) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [hmap_zero]
    | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, hmap_add, H.map_add, ih]
  have hsum := hsum_s Finset.univ
  have hu0 : u = 0 := calc
    u = (H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (𝟙 _)))).hom u := by simp
    _ = ∑ j, (H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (b j)))).hom
          ((H.map ((cechComplexFunctor (uCov U)).map ((sectionsBasePresheafFunctor R).map (a j)))).hom u) := by
        rw [← hab, hsum, ModuleCat.hom_sum, LinearMap.sum_apply]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Functor.map_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
    _ = 0 := by simp [hu_j]
  have hrowIso' : IsIso (H.map (rowToCech R X U 1)) := by rw [HomologicalComplex.homologyFunctor_map]; exact hrowIso
  have hnatIso' : IsIso (H.map ((cechComplexFunctor (uCov U)).map (affineDeRhamToFormsNat R X 1))) :=
    inferInstance
  exact (ConcreteCategory.bijective_of_isIso (H.map (rowToCech R X U 1))).1
    ((ConcreteCategory.bijective_of_isIso (H.map ((cechComplexFunctor (uCov U)).map (affineDeRhamToFormsNat R X 1)))).1
      (by simpa [u] using hu0))

end Lib.HilbertModularForms.Geometry.Crystalline
