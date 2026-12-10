module

public import Lib.AlgebraicGeometry.AbelianVariety.Seesaw
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingDuality
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingInvertible
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.MiracleFlatProj
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjTopDualTwist
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
public import TauCeti.RingTheory.Coherent.Basic
public import TauCeti.RingTheory.LocalRing.Basic
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TopDual
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Presentation

/-!
# Auxiliary Lemmas for Triviality of `ω^!` on Abelian Varieties

Provides finiteness of top cohomology via finite projection to `ℙ^{n+1}_L`, `dim_L Hom(M, M) = 1`,
and automorphism invariance `α^* [ω^!] = [ω^!]` for `Spec L`-automorphisms `α` of `B`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra
open Lib.AlgebraicGeometry.AbelianVariety
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

lemma moduleFinite_cohomology_top_of_finite_proj {L : Type} [Field L] (n : ℕ)
    {B : TauCeti.AlgebraicGeometry.AbelianVariety L}
    (f : B.toScheme ⟶ projSpace L n) [f.IsOver (Spec (.of L))] [IsFinite f]
    (E : B.toScheme.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    Module.Finite L (Cohomology E (n + 1)) := by
  classical
  let P := projSpace L n
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  let F := (pushforward f).obj E
  have : F.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward E f
  have : F.IsFiniteType :=
    Scheme.Modules.isFiniteType_of_finite_sections _ fun U hU ↦ E.finite_sections_pushforward f U hU
  obtain ⟨r, J, _, π, hπ, hKfp⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf_kernel
    (_root_.SymmetricAlgebra.ι L (Fin (n + 2) → L)) (ι_mem_homogeneousSubmodule L _)
    (iSup_basicOpen_ι_eq_top L _ id (by simp)) F).exists
  let : Fintype J := Fintype.ofFinite J
  let S : P.Modules := (_root_.SheafOfModules.free (R := P.ringCatSheaf) J : P.Modules) ⊗
    Proj.twistingSheaf 𝒜 (-(r : ℤ))
  have : Epi π := hπ
  have : (kernel π).IsFinitePresentation := hKfp
  have hS := TauCeti.kernelSequence_shortExact π
  have hKvan : Subsingleton (Cohomology (kernel π) (n + 2)) :=
    (Pi.basisFun L (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le
      (kernel π) (n + 2) (by rw [Fintype.card_fin])
  have hsurj : Function.Surjective (cohomologyMapBaseLinear L P π (n + 1)) := by
    intro y
    obtain ⟨z, hz⟩ := cohomologyMap_surjective hS (n + 1) (n + 2) rfl hKvan y
    refine ⟨z, ?_⟩
    erw [cohomologyMapBaseLinear_apply, cohomologyFunctor_map]
    exact hz
  let Or : P.Modules := Proj.twistingSheaf 𝒜 (-(r : ℤ))
  have : Module.Finite L (Cohomology Or (n + 1)) := by
    rcases lt_or_ge (-((n + 2 : ℕ) : ℤ)) (-(r : ℤ)) with hm | hm
    · have : Subsingleton (Cohomology Or (n + 1)) :=
        (Pi.basisFun L (Fin (n + 2))).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
          (by simpa [Fintype.card_fin] using hm) (Nat.succ_pos n)
      exact Module.Finite.of_finite
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = -((n + 2 : ℕ) : ℤ) - (-(r : ℤ)) :=
        ⟨(-((n + 2 : ℕ) : ℤ) - (-(r : ℤ))).toNat, Int.toNat_of_nonneg (by omega)⟩
      obtain ⟨hCoh⟩ :=
        (Pi.basisFun L (Fin (n + 2))).nonempty_linearEquiv_cohomology_top_twistingSheaf_dual
          (-(r : ℤ)) (n := n) (j := j) (by rw [Fintype.card_fin])
          (by rw [Fintype.card_fin, hj]; ring)
      have : Module.Finite L (𝒜 j) := inferInstance
      exact Module.Finite.equiv hCoh.symm
  have : Module.Finite L (Cohomology S (n + 1)) := by
    let : SymmetricCategory P.Modules := AlgebraicGeometry.Scheme.Modules.instSymmetricCategory P
    let eS : S ≅ ⨁ (fun _ : J ↦ Or) :=
      ((Or.biproductConstIsoTensorFree J).trans
        (BraidedCategory.braiding Or (_root_.SheafOfModules.free J))).symm
    let eCoh := cohomologyBaseLinearEquivOfIso L eS (n + 1) ≪≫ₗ
      cohomologyBiproductLinearEquiv L (fun _ : J ↦ Or) (n + 1)
    exact Module.Finite.equiv eCoh.symm
  have : Module.Finite L (Cohomology F (n + 1)) := Module.Finite.of_surjective _ hsurj
  exact Module.Finite.equiv (f.cohomologyPushforwardBaseLinearEquivOfIsAffineHom L E (n + 1))

def unitHomEquivTopBaseLinear (L : Type) [Field L] (X : Scheme.{0})
    [X.Over (Spec (.of L))] (M : X.Modules) :
    (𝟙_ X.Modules ⟶ M) ≃ₗ[L] Γ(M, ⊤) where
  toFun := M.unitHomEquivTop
  invFun := M.unitHomEquivTop.symm
  left_inv := M.unitHomEquivTop.left_inv
  right_inv := M.unitHomEquivTop.right_inv
  map_add' φ₁ φ₂ := by
    let M' : _root_.SheafOfModules X.ringCatSheaf := M
    erw [Scheme.Modules.unitHomEquivTop_apply M', Scheme.Modules.unitHomEquivTop_apply M',
      Scheme.Modules.unitHomEquivTop_apply M']
    rfl
  map_smul' r φ := by
    let M' : _root_.SheafOfModules X.ringCatSheaf := M
    rw [RingHom.id_apply]
    erw [Scheme.Modules.unitHomEquivTop_apply M', Scheme.Modules.unitHomEquivTop_apply M']
    change (φ ≫ M.globalSectionsSmul (baseRingToGlobalSections L X r)).app ⊤ (1 : Γ(X, ⊤)) =
      baseRingToGlobalSections L X r • φ.app ⊤ (1 : Γ(X, ⊤))
    erw [Hom.comp_app, ConcreteCategory.comp_apply, globalSectionsSmul_app]
    change X.presheaf.map (Opens.leTop ⊤).op (baseRingToGlobalSections L X r) •
        φ.app ⊤ (1 : Γ(X, ⊤)) =
      baseRingToGlobalSections L X r • φ.app ⊤ (1 : Γ(X, ⊤))
    rw [Subsingleton.elim (Opens.leTop ⊤) (𝟙 ⊤), op_id, X.presheaf.map_id,
      ConcreteCategory.id_apply]

private lemma tensorRightDual_map_eq {X : Scheme.{0}} (M : InvertibleSheaf X)
    {A B : X.Modules} (φ : A ⟶ B) :
    let E := InvertibleSheaf.tensorRightDualEquivalence M
    have hF := InvertibleSheaf.tensorRightDualEquivalence_functor M
    (eqToIso (congrFun (congrArg Functor.obj hF) A)).hom ≫ (φ ▷ M.dual.obj) ≫
        (eqToIso (congrFun (congrArg Functor.obj hF) B)).inv =
      E.functor.map φ := by
  have hgen : ∀ (F : X.Modules ⥤ X.Modules) (hF : F = tensorRight M.dual.obj)
      (h1 : F.obj A = A ⊗ M.dual.obj) (h2 : F.obj B = B ⊗ M.dual.obj),
      (eqToIso h1).hom ≫ (φ ▷ M.dual.obj) ≫ (eqToIso h2).inv = F.map φ := by
    rintro _ rfl _ _
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact hgen _ (InvertibleSheaf.tensorRightDualEquivalence_functor M) _ _

private lemma tensorRightDual_rightInv {X : Scheme.{0}} (M N : InvertibleSheaf X)
    (e1 : 𝟙_ X.Modules ≅ M.obj ⊗ M.dual.obj) (e2 : (N.tensorProduct M.dual).obj ≅ N.obj ⊗ M.dual.obj)
    (ψ : 𝟙_ X.Modules ⟶ (N.tensorProduct M.dual).obj) :
    let E := InvertibleSheaf.tensorRightDualEquivalence M
    let hF := InvertibleSheaf.tensorRightDualEquivalence_functor M
    let f := E.functor.preimage ((eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫
      e1.inv ≫ ψ ≫ e2.hom ≫ (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv)
    e1.hom ≫ (f ▷ M.dual.obj) ≫ e2.inv = ψ := by
  intro E hF f
  have hm : E.functor.map f = (eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫
      e1.inv ≫ ψ ≫ e2.hom ≫ (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv :=
    E.functor.map_preimage _
  rw [← tensorRightDual_map_eq M f] at hm
  have h1 : (eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).inv ≫
      ((eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫ (f ▷ M.dual.obj) ≫
        (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv) ≫
      (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).hom =
      (eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).inv ≫
      ((eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫ e1.inv ≫ ψ ≫ e2.hom ≫
        (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv) ≫
      (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).hom :=
    congrArg (fun g ↦ (eqToIso _).inv ≫ g ≫ (eqToIso _).hom) hm
  have h2 : f ▷ M.dual.obj = e1.inv ≫ ψ ≫ e2.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using h1
  rw [h2]
  simp [Category.assoc]

private def homToUnitLinearEquiv {L : Type} [Field L] {X : Scheme.{0}} [X.Over (Spec (.of L))]
    (M N : InvertibleSheaf X) :
    (M.obj ⟶ N.obj) ≃ₗ[L] (𝟙_ X.Modules ⟶ (N.tensorProduct M.dual).obj) :=
  let E := InvertibleSheaf.tensorRightDualEquivalence M
  let hF := InvertibleSheaf.tensorRightDualEquivalence_functor M
  let e1 := (InvertibleSheaf.evaluationDualIso M).symm
  let e2 := InvertibleSheaf.tensorProductObjIso N M.dual
  let e (φ : M.obj ⟶ N.obj) : 𝟙_ X.Modules ⟶ (N.tensorProduct M.dual).obj :=
    e1.hom ≫ (φ ▷ M.dual.obj) ≫ e2.inv
  let inv (ψ : 𝟙_ X.Modules ⟶ (N.tensorProduct M.dual).obj) : M.obj ⟶ N.obj :=
    E.functor.preimage ((eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫
      e1.inv ≫ ψ ≫ e2.hom ≫ (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv)
  { toFun := e
    invFun := inv
    map_add' φ₁ φ₂ := by
      simp only [e, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
    map_smul' r φ := by
      rw [RingHom.id_apply]
      dsimp only [e]
      rw [baseHomModule_smul_def, comp_whiskerRight,
        globalSectionsSmul_whiskerRight N.obj M.dual.obj (baseRingToGlobalSections L X r),
        Category.assoc _ ((N.obj ⊗ M.dual.obj).globalSectionsSmul _),
        globalSectionsSmul_naturality e2.inv,
        ← Category.assoc, ← Category.assoc, baseHomModule_smul_def]
      simp only [Category.assoc]
    left_inv φ := by
      dsimp only [e, inv]
      have hcomp : (eqToIso (congrFun (congrArg Functor.obj hF) M.obj)).hom ≫
          e1.inv ≫ (e1.hom ≫ (φ ▷ M.dual.obj) ≫ e2.inv) ≫ e2.hom ≫
          (eqToIso (congrFun (congrArg Functor.obj hF) N.obj)).inv = E.functor.map φ := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        exact tensorRightDual_map_eq M φ
      rw [hcomp]
      exact E.functor.preimage_map φ
    right_inv ψ := tensorRightDual_rightInv M N e1 e2 ψ }

lemma finrank_hom_self_eq_one {L : Type} [Field L] (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    (M : InvertibleSheaf B.toScheme) :
    Module.finrank L (M.obj ⟶ M.obj) = 1 := by
  have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have hunit : M.tensorProduct M.dual ≅ InvertibleSheaf.trivial B.toScheme :=
    InvertibleSheaf.tensorDualIso M
  let e1 : (M.obj ⟶ M.obj) ≃ₗ[L] (𝟙_ B.toScheme.Modules ⟶ (M.tensorProduct M.dual).obj) :=
    homToUnitLinearEquiv M M
  let eIso : (M.tensorProduct M.dual).obj ≅ 𝟙_ B.toScheme.Modules :=
    ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B.toScheme).ι.mapIso hunit) ≪≫
      InvertibleSheaf.trivialObjIsoUnit B.toScheme
  let e2 : (𝟙_ B.toScheme.Modules ⟶ (M.tensorProduct M.dual).obj) ≃ₗ[L]
      (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) :=
    { toFun ψ := ψ ≫ eIso.hom
      invFun ψ := ψ ≫ eIso.inv
      map_add' _ _ := Preadditive.add_comp _ _ _ _ _ _
      map_smul' r ψ := by rw [RingHom.id_apply, baseHom_comp_right_smul]
      left_inv ψ := by simp [Category.assoc]
      right_inv ψ := by simp [Category.assoc] }
  let : Algebra L Γ(B.toScheme, ⊤) := B.toScheme.algebraOfOver L ⊤
  let e3 : (𝟙_ B.toScheme.Modules ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Γ(B.toScheme, ⊤) :=
    (unitHomEquivTopBaseLinear L B.toScheme (𝟙_ B.toScheme.Modules)).trans
      (Scheme.Modules.structureSheafSectionsBaseLinearEquiv L B.toScheme)
  let bLin : L →ₗ[L] Γ(B.toScheme, ⊤) :=
    { toFun := baseRingToGlobalSections L B.toScheme
      map_add' := map_add _
      map_smul' r x := by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, Algebra.smul_def,
          Scheme.algebraMap_eq_baseRingToStructurePresheaf_app]
        congr 1
        exact (ConcreteCategory.congr_hom (Scheme.baseRingToStructurePresheaf_app_top L B.toScheme) r).symm }
  let eL : Γ(B.toScheme, ⊤) ≃ₗ[L] L :=
    (LinearEquiv.ofBijective bLin
      (B.toScheme.baseRingToGlobalSections_bijective_of_geometricallyIntegral L)).symm
  rw [(e1.trans (e2.trans (e3.trans eL))).finrank_eq, Module.finrank_self]

private lemma finrank_hom_of_dualizing_eq_one {L : Type} [Field L] [IsAlgClosed L] (n : ℕ)
    {B : TauCeti.AlgebraicGeometry.AbelianVariety L}
    (f : B.toScheme ⟶ projSpace L n) [f.IsOver (Spec (.of L))] [IsFinite f] [Surjective f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    (α : B.toScheme ≅ B.toScheme) (hα : α.hom ≫ B.toOver.hom = B.toOver.hom) :
    let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
    let Ω : InvertibleSheaf B.toScheme := ⟨dualizingSheaf f ω, isInvertible_dualizingSheaf f ω⟩
    0 < Module.finrank L
      (Cohomology ((((InvertibleSheaf.pullback α.hom).obj Ω).dual).tensorProduct Ω).obj 0) := by
  intro ω Ω
  have : α.hom.IsOver (Spec (.of L)) := ⟨hα⟩
  let Ωα : InvertibleSheaf B.toScheme := (InvertibleSheaf.pullback α.hom).obj Ω
  let eDual := dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f Ωα.obj
  have : Module.Finite L (Cohomology Ωα.obj (n + 1)) :=
    moduleFinite_cohomology_top_of_finite_proj n f Ωα.obj
  have : Module.Finite L (Cohomology Ω.obj (n + 1)) :=
    moduleFinite_cohomology_top_of_finite_proj n f Ω.obj
  have h1 : Module.finrank L (Cohomology Ω.obj (n + 1)) = 1 := by
    let eΩ := dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f Ω.obj
    have hfin : Module.finrank L (Ω.obj ⟶ Ω.obj) = 1 := finrank_hom_self_eq_one B Ω
    rw [eΩ.finrank_eq, Subspace.dual_finrank_eq] at hfin
    exact hfin
  have Hα : IsPullback α.hom (B.toScheme ↘ Spec (.of L)) (B.toScheme ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L L))) := by
    have hid : Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 (Spec (.of L)) := by
      have hidRing : algebraMap L L = RingHom.id L := rfl
      rw [hidRing]; exact Spec.map_id _
    rw [hid]
    exact IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.comp_id]; exact hα))
  have hfinα : Module.finrank L (Cohomology Ωα.obj (n + 1)) = 1 :=
    (finrank_cohomology_pullback_eq_of_isPullback Hα Ω.obj (n + 1)).trans h1
  have hhom : Module.finrank L (Ωα.obj ⟶ Ω.obj) = 1 := by
    rw [eDual.finrank_eq, Subspace.dual_finrank_eq, hfinα]
  let eCoh : (Ωα.obj ⟶ Ω.obj) ≃ₗ[L] Cohomology ((Ω.tensorProduct Ωα.dual).obj) 0 :=
    (homToUnitLinearEquiv Ωα Ω).trans
      ((unitHomEquivTopBaseLinear L B.toScheme _).trans
        (cohomologyZeroBaseLinearEquiv L B.toScheme _).symm)
  let eSym : (Ω.tensorProduct Ωα.dual).obj ≅ (Ωα.dual.tensorProduct Ω).obj :=
    (InvertibleSheaf.tensorProductObjIso Ω Ωα.dual) ≪≫
      (β_ Ω.obj Ωα.dual.obj) ≪≫ (InvertibleSheaf.tensorProductObjIso Ωα.dual Ω).symm
  let eCoh' := cohomologyBaseLinearEquivOfIso L eSym 0
  change 0 < Module.finrank L (Cohomology (Ωα.dual.tensorProduct Ω).obj 0)
  rw [← (eCoh.trans eCoh').finrank_eq, hhom]
  exact Nat.one_pos

/-- Any `Spec L`-automorphism of `B` preserves the Picard class of `dualizingSheaf f (𝒪(-g-1))`. -/
theorem pullback_dualizing_eq_of_iso {L : Type} [Field L] [IsAlgClosed L] (n : ℕ)
    {B : TauCeti.AlgebraicGeometry.AbelianVariety L}
    (f : B.toScheme ⟶ projSpace L n) [f.IsOver (Spec (.of L))] [IsFinite f] [Surjective f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation]
    (α : B.toScheme ≅ B.toScheme) (hα : α.hom ≫ B.toOver.hom = B.toOver.hom) :
    let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
    let Ω : InvertibleSheaf B.toScheme := ⟨dualizingSheaf f ω, isInvertible_dualizingSheaf f ω⟩
    LineBundleClass.pullback α.hom (LineBundleClass.mk Ω) = LineBundleClass.mk Ω := by
  intro ω Ω
  have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have : α.hom.IsOver (Spec (.of L)) := ⟨hα⟩
  let M : InvertibleSheaf B.toScheme := ((InvertibleSheaf.pullback α.hom).obj Ω).dual.tensorProduct Ω
  have hpos1 : 0 < Module.finrank L (Cohomology M.obj 0) :=
    finrank_hom_of_dualizing_eq_one n f α hα
  have hα_inv : α.inv ≫ B.toOver.hom = B.toOver.hom := by
    rw [Iso.inv_comp_eq, hα]
  let N : InvertibleSheaf B.toScheme := ((InvertibleSheaf.pullback α.inv).obj Ω).dual.tensorProduct Ω
  have hpos2_N : 0 < Module.finrank L (Cohomology N.obj 0) :=
    finrank_hom_of_dualizing_eq_one n f α.symm hα_inv
  have Hα : IsPullback α.hom (B.toScheme ↘ Spec (.of L)) (B.toScheme ↘ Spec (.of L))
      (Spec.map (CommRingCat.ofHom (algebraMap L L))) := by
    have hid : Spec.map (CommRingCat.ofHom (algebraMap L L)) = 𝟙 (Spec (.of L)) := by
      have hidRing : algebraMap L L = RingHom.id L := rfl
      rw [hidRing]; exact Spec.map_id _
    rw [hid]
    exact IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.comp_id]; exact hα))
  have hclass : LineBundleClass.mk M.dual =
      LineBundleClass.mk ((InvertibleSheaf.pullback α.hom).obj N) := by
    dsimp only [M, N]
    rw [← LineBundleClass.inv_mk, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      ← LineBundleClass.pullback_mk α.hom Ω, mul_inv_rev, inv_inv,
      ← LineBundleClass.pullback_mk α.hom, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.inv_mk, ← LineBundleClass.pullback_mk α.inv Ω,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_comp, α.hom_inv_id, LineBundleClass.pullback_id, mul_comm]
  obtain ⟨eMD⟩ := LineBundleClass.mk_eq_mk_iff.mp hclass
  have hpos2 : 0 < Module.finrank L (Cohomology M.dual.obj 0) := by
    have he1 := (cohomologyBaseLinearEquivOfIso L eMD 0).finrank_eq
    have he2 := (cohomologyBaseLinearEquivOfIso L
      (eqToIso (InvertibleSheaf.pullback_obj_obj α.hom N)) 0).finrank_eq
    have he3 := finrank_cohomology_pullback_eq_of_isPullback Hα N.obj 0
    rw [he1, he2, he3]
    exact hpos2_N
  have hM1 : LineBundleClass.mk M = 1 :=
    (isIso_trivial_iff_finrank_pos (L := L) B.toScheme M).mpr ⟨hpos1, hpos2⟩
  have hM_eq : (LineBundleClass.pullback α.hom (LineBundleClass.mk Ω))⁻¹ *
      LineBundleClass.mk Ω = 1 := by
    simpa [M, LineBundleClass.mk_tensorProduct, ← LineBundleClass.inv_mk,
      LineBundleClass.pullback_mk] using hM1
  exact inv_mul_eq_one.mp hM_eq

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
