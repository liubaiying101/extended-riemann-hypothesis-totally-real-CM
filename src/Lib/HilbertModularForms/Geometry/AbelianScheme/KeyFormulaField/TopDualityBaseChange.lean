module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingTrivialBase
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Dual Evaluation Map, Base-Change Compatibility, and Dual-Map Linear Algebra

Defines `fieldKoszulEv`, `fieldKoszulDualEvalMap`, and `fieldPullbackSectionTuple` (matching
`KeyFormula.koszulDualEvalMap` / `KeyFormula.pullbackSectionTuple`), identifies
`fieldKoszulEv M s i` with `s i : Γ(M, ⊤)` under `dualHomUnitEquivBaseLinear`, proves pullback
compatibility `pullback_fieldKoszulDualEvalMap_comm`, and provides faithfully-flat field-extension
and finite-dimensional dual-map bijectivity descent lemmas.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open MonoidalClosed TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

/-- Evaluation morphism `M⁻¹ ⟶ 𝒪_X` induced by a global section `s i : Γ(M, ⊤)`. -/
def fieldKoszulEv {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤))
    (i : Fin d) : (InvertibleSheaf.dual M).obj ⟶ 𝟙_ X.Modules :=
  (λ_ (InvertibleSheaf.dual M).obj).inv ≫
    (M.obj.unitHomEquivTop.symm (s i) ▷ (InvertibleSheaf.dual M).obj) ≫
    (InvertibleSheaf.evaluationDualIso M).hom

/-- Dual evaluation map `M⁻¹ ⟶ ⨁_{Fin d} 𝒪_X` whose `i`-th component is `fieldKoszulEv M s i`. -/
def fieldKoszulDualEvalMap {X : Scheme.{0}} {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) :
    (InvertibleSheaf.dual M).obj ⟶ ⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules) :=
  biproduct.lift fun i : Fin d ↦ fieldKoszulEv M s i

/-- Pull back a `Fin d`-tuple of global sections of `M` along `p : Y ⟶ X`. -/
def fieldPullbackSectionTuple {X Y : Scheme.{0}} (p : Y ⟶ X) {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) : Fin d → Γ(((InvertibleSheaf.pullback p).obj M).obj, ⊤) :=
  fun i ↦ (eqToIso (InvertibleSheaf.pullback_obj_obj p M).symm).hom.app ⊤
    (p.pullbackSections M.obj ⊤ (s i))

/-- Over a `Spec L`-scheme `X`, `L`-linear equivalence `(M⁻¹ ⟶ 𝒪_X) ≃ₗ[L] Γ(M, ⊤)`. -/
def dualHomUnitEquivBaseLinear (L : Type) [Field L] (X : Scheme.{0}) [X.Over (Spec (.of L))]
    (M : InvertibleSheaf X) :
    ((InvertibleSheaf.dual M).obj ⟶ 𝟙_ X.Modules) ≃ₗ[L] Γ(M.obj, ⊤) :=
  let eD : (InvertibleSheaf.dual M).obj ≅ (ihom M.obj).obj (𝟙_ X.Modules) :=
    eqToIso (InvertibleSheaf.dual_obj M)
  let e1 : ((InvertibleSheaf.dual M).obj ⟶ 𝟙_ X.Modules) ≃ₗ[L]
      ((ihom M.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) :=
    { toFun φ := eD.inv ≫ φ
      invFun ψ := eD.hom ≫ ψ
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
      map_smul' r ψ := by rw [RingHom.id_apply, baseHom_comp_left_smul]
      left_inv φ := by simp
      right_inv ψ := by simp }
  let e2 : ((ihom M.obj).obj (𝟙_ X.Modules) ⟶ 𝟙_ X.Modules) ≃ₗ[L]
      (𝟙_ X.Modules ⟶ M.obj) :=
    { toFun := Scheme.Modules.dualHomUnitEquiv M.obj
      invFun := (Scheme.Modules.dualHomUnitEquiv M.obj).symm
      left_inv := (Scheme.Modules.dualHomUnitEquiv M.obj).left_inv
      right_inv := (Scheme.Modules.dualHomUnitEquiv M.obj).right_inv
      map_add' φ₁ φ₂ := by
        simp only [Scheme.Modules.dualHomUnitEquiv_apply,
          MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add]
      map_smul' r φ := by
        rw [RingHom.id_apply, baseHomModule_smul_def, baseHomModule_smul_def]
        exact Scheme.Modules.dualHomUnitEquiv_comp_globalSectionsSmul M.obj φ
          (baseRingToGlobalSections L X r) }
  (e1.trans e2).trans (unitHomEquivTopBaseLinear L X M.obj)

private lemma eqToIso_eval_symm {X : Scheme.{0}} {M : X.Modules}
    (D₁ D₂ : X.Modules) (hD : D₁ = D₂) (σ : 𝟙_ X.Modules ⟶ M)
    (ev : M ⊗ D₂ ⟶ 𝟙_ X.Modules) :
    (eqToIso hD).inv ≫ (λ_ D₁).inv ≫ (σ ▷ D₁) ≫
        (eqToIso (congrArg (M ⊗ ·) hD)).hom ≫ ev =
      (λ_ D₂).inv ≫ (σ ▷ D₂) ≫ ev := by
  subst hD; simp

lemma dualHomUnitEquivBaseLinear_fieldKoszulEv (L : Type) [Field L] (X : Scheme.{0})
    [X.Over (Spec (.of L))] {d : ℕ} (M : InvertibleSheaf X)
    (s : Fin d → Γ(M.obj, ⊤)) (i : Fin d) :
    dualHomUnitEquivBaseLinear L X M (fieldKoszulEv M s i) = s i := by
  dsimp only [dualHomUnitEquivBaseLinear, LinearEquiv.trans_apply]
  let σ : 𝟙_ X.Modules ⟶ M.obj := M.obj.unitHomEquivTop.symm (s i)
  have h1 : (eqToIso (InvertibleSheaf.dual_obj M)).inv ≫ fieldKoszulEv M s i =
      (Scheme.Modules.dualHomUnitEquiv M.obj).symm σ := by
    rw [Scheme.Modules.dualHomUnitEquiv_symm_apply]
    dsimp only [fieldKoszulEv]
    rw [InvertibleSheaf.evaluationDualIso_hom, InvertibleSheaf.evaluationDualIsoSheaf_hom]
    exact eqToIso_eval_symm (InvertibleSheaf.dual M).obj ((ihom M.obj).obj (𝟙_ X.Modules))
      (InvertibleSheaf.dual_obj M) σ ((ihom.ev M.obj).app (𝟙_ X.Modules))
  have h2 : M.obj.dualHomUnitEquiv
      ((eqToIso (InvertibleSheaf.dual_obj M)).inv ≫ fieldKoszulEv M s i) = σ :=
    (congrArg M.obj.dualHomUnitEquiv h1).trans (M.obj.dualHomUnitEquiv.apply_symm_apply σ)
  change (unitHomEquivTopBaseLinear L X M.obj)
    (M.obj.dualHomUnitEquiv
      ((eqToIso (InvertibleSheaf.dual_obj M)).inv ≫ fieldKoszulEv M s i)) = s i
  rw [h2]
  exact M.obj.unitHomEquivTop.apply_symm_apply (s i)

private lemma pullback_unitHomEquivTop_symm {X Y : Scheme.{0}} (p : Y ⟶ X)
    (M : X.Modules) (t : Γ(M, ⊤)) :
    (Scheme.Modules.pullbackObjUnitIso p).inv ≫
        (Scheme.Modules.pullback p).map (M.unitHomEquivTop.symm t) =
      ((Scheme.Modules.pullback p).obj M).unitHomEquivTop.symm (p.pullbackSections M ⊤ t) := by
  let PM : Y.Modules := (Scheme.Modules.pullback p).obj M
  apply PM.unitHomEquivTop.injective
  erw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_apply]
  change ((Scheme.Modules.pullback p).map (M.unitHomEquivTop.symm t)).app ⊤
      ((Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤))) =
    p.pullbackSections M ⊤ t
  have h1 : (Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤)) =
      p.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤)) := by
    apply (ConcreteCategory.bijective_of_isIso
      ((Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤)).injective
    have hinv : (Scheme.Modules.pullbackObjUnitIso p).hom.app ⊤
        ((Scheme.Modules.pullbackObjUnitIso p).inv.app ⊤ (1 : Γ(Y, ⊤))) = (1 : Γ(Y, ⊤)) :=
      congrArg (fun α : 𝟙_ Y.Modules ⟶ 𝟙_ Y.Modules ↦ α.app ⊤ (1 : Γ(Y, ⊤)))
        (Scheme.Modules.pullbackObjUnitIso p).inv_hom_id
    rw [hinv]
    have hε := p.pullbackObjUnitIso_hom_app_pullbackSections_ε (U := ⊤) (1 : Γ(X, ⊤))
    simp only [Scheme.Modules.sectionsFunctor_ε, map_one] at hε
    exact hε.symm
  rw [h1]
  let σ : 𝟙_ X.Modules ⟶ M := M.unitHomEquivTop.symm t
  have hnat : ((Scheme.Modules.pullback p).map σ).app ⊤
      (p.pullbackSections (𝟙_ X.Modules) ⊤ (1 : Γ(X, ⊤))) =
      p.pullbackSections M ⊤ (σ.app ⊤ (1 : Γ(X, ⊤))) :=
    p.pullbackSections_naturality (𝟙_ X.Modules) ⊤ σ (1 : Γ(X, ⊤))
  refine hnat.trans (congrArg (p.pullbackSections M ⊤) ?_)
  exact (M.unitHomEquivTop_apply σ).symm.trans (M.unitHomEquivTop.apply_symm_apply t)

/-- Pullback of `fieldKoszulDualEvalMap M s` along `p : Y ⟶ X` is conjugate via canonical isos
to `fieldKoszulDualEvalMap ((InvertibleSheaf.pullback p).obj M) (fieldPullbackSectionTuple p M s)`. -/
theorem pullback_fieldKoszulDualEvalMap_comm {X Y : Scheme.{0}} (p : Y ⟶ X) {d : ℕ}
    (M : InvertibleSheaf X) (s : Fin d → Γ(M.obj, ⊤)) :
    let M' := (InvertibleSheaf.pullback p).obj M
    let s' := fieldPullbackSectionTuple p M s
    ∃ (eSrc : (Scheme.Modules.pullback p).obj M.dual.obj ≅ M'.dual.obj)
      (eTgt : (Scheme.Modules.pullback p).obj (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅
        ⨁ (fun _ : Fin d ↦ 𝟙_ Y.Modules)),
      (Scheme.Modules.pullback p).map (fieldKoszulDualEvalMap M s) ≫ eTgt.hom =
        eSrc.hom ≫ fieldKoszulDualEvalMap M' s' := by
  intro M' s'
  let P := Scheme.Modules.pullback p
  have : P.Additive := P.additive_of_preserves_binary_products
  have hDualCl : LineBundleClass.mk ((InvertibleSheaf.pullback p).obj M.dual) =
      LineBundleClass.mk M'.dual := by
    rw [← LineBundleClass.pullback_mk, ← LineBundleClass.inv_mk, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_mk, LineBundleClass.inv_mk]
  obtain ⟨eDual0⟩ := LineBundleClass.mk_eq_mk_iff.mp hDualCl
  let eM : P.obj M.obj ≅ M'.obj := eqToIso (InvertibleSheaf.pullback_obj_obj p M).symm
  let eSrc : P.obj M.dual.obj ≅ M'.dual.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p M.dual).symm ≪≫ eDual0
  let eUnit : P.obj (𝟙_ X.Modules) ≅ 𝟙_ Y.Modules := Scheme.Modules.pullbackObjUnitIso p
  let μM : P.obj M.obj ⊗ P.obj M.dual.obj ≅ P.obj (M.obj ⊗ M.dual.obj) :=
    asIso (Functor.LaxMonoidal.μ P M.obj M.dual.obj)
  let u : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules :=
    (InvertibleSheaf.evaluationDualIso M').symm ≪≫ (eM.symm ⊗ᵢ eSrc.symm) ≪≫ μM ≪≫
      P.mapIso (InvertibleSheaf.evaluationDualIso M) ≪≫ eUnit
  let eTgt : P.obj (⨁ (fun _ : Fin d ↦ 𝟙_ X.Modules)) ≅ ⨁ (fun _ : Fin d ↦ 𝟙_ Y.Modules) :=
    P.mapBiproduct (fun _ : Fin d ↦ 𝟙_ X.Modules) ≪≫ biproduct.mapIso (fun _ ↦ eUnit ≪≫ u.symm)
  refine ⟨eSrc, eTgt, ?_⟩
  apply biproduct.hom_ext; intro i
  rw [Category.assoc, Category.assoc]
  have hπ : eTgt.hom ≫ biproduct.π (fun _ : Fin d ↦ 𝟙_ Y.Modules) i =
      P.map (biproduct.π (fun _ : Fin d ↦ 𝟙_ X.Modules) i) ≫ eUnit.hom ≫ u.inv := by
    dsimp only [eTgt]
    rw [Iso.trans_hom, Category.assoc, biproduct.mapIso_hom, biproduct.map_π, ← Category.assoc,
      Functor.mapBiproduct_hom]
    erw [biproduct.lift_π]; rfl
  rw [hπ, ← Category.assoc, ← P.map_comp, fieldKoszulDualEvalMap, fieldKoszulDualEvalMap,
    biproduct.lift_π, biproduct.lift_π, fieldKoszulEv, fieldKoszulEv]
  let σ : 𝟙_ X.Modules ⟶ M.obj := M.obj.unitHomEquivTop.symm (s i)
  let σ' : 𝟙_ Y.Modules ⟶ M'.obj := M'.obj.unitHomEquivTop.symm (s' i)
  change P.map ((λ_ M.dual.obj).inv ≫ (σ ▷ M.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M).hom) ≫
      eUnit.hom ≫ u.inv =
    eSrc.hom ≫ (λ_ M'.dual.obj).inv ≫ (σ' ▷ M'.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M').hom
  rw [P.map_comp, P.map_comp, Category.assoc, Category.assoc]
  have hσ : eUnit.inv ≫ P.map σ ≫ eM.hom = σ' := by
    rw [← Category.assoc, pullback_unitHomEquivTop_symm p M.obj (s i)]
    apply M'.obj.unitHomEquivTop.injective
    erw [Scheme.Modules.unitHomEquivTop_comp, Equiv.apply_symm_apply]
  have hμ1 : Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫ P.map (σ ▷ M.dual.obj) =
      (P.map σ ▷ P.obj M.dual.obj) ≫ μM.hom := by
    have hnat := Functor.LaxMonoidal.μ_natural P σ (𝟙 M.dual.obj)
    simpa only [tensorHom_id, CategoryTheory.Functor.map_id, μM, asIso_hom] using hnat.symm
  have hlu_inv : P.map (λ_ M.dual.obj).inv =
      (λ_ (P.obj M.dual.obj)).inv ≫ (eUnit.inv ▷ P.obj M.dual.obj) ≫
        Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj := by
    have hlu := Functor.LaxMonoidal.left_unitality P M.dual.obj
    have hε : Functor.LaxMonoidal.ε P = eUnit.inv := by
      have hη : Functor.OplaxMonoidal.η P = eUnit.hom := Scheme.Modules.pullback_η p
      apply (cancel_mono eUnit.hom).mp
      rw [Iso.inv_hom_id, ← hη, Functor.Monoidal.ε_η]
    rw [Iso.eq_inv_comp]
    calc (λ_ (P.obj M.dual.obj)).hom ≫ P.map (λ_ M.dual.obj).inv
        = (eUnit.inv ▷ P.obj M.dual.obj) ≫ Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫
            P.map (λ_ M.dual.obj).hom ≫ P.map (λ_ M.dual.obj).inv := by
          rw [hlu, hε, Category.assoc, Category.assoc]
      _ = (eUnit.inv ▷ P.obj M.dual.obj) ≫ Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj := by
          rw [← P.map_comp, Iso.hom_inv_id, P.map_id, Category.comp_id]
  have hev : μM.hom ≫ P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv =
      (eM.hom ⊗ₘ eSrc.hom) ≫ (InvertibleSheaf.evaluationDualIso M').hom := by
    dsimp only [u]
    simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.hom_inv_id_assoc]
    change μM.hom ≫ (P.mapIso (InvertibleSheaf.evaluationDualIso M)).hom ≫
        (P.mapIso (InvertibleSheaf.evaluationDualIso M)).inv ≫ μM.inv ≫
        (eM.symm ⊗ᵢ eSrc.symm).inv ≫ (InvertibleSheaf.evaluationDualIso M').hom = _
    rw [Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc, tensorIso_inv]; rfl
  calc P.map (λ_ M.dual.obj).inv ≫ P.map (σ ▷ M.dual.obj) ≫
        P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv
      = (λ_ (P.obj M.dual.obj)).inv ≫ (eUnit.inv ▷ P.obj M.dual.obj) ≫
          (Functor.LaxMonoidal.μ P (𝟙_ X.Modules) M.dual.obj ≫ P.map (σ ▷ M.dual.obj)) ≫
          P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv := by
        rw [hlu_inv]; simp only [Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫
          ((eUnit.inv ≫ P.map σ) ▷ P.obj M.dual.obj) ≫
          (μM.hom ≫ P.map (InvertibleSheaf.evaluationDualIso M).hom ≫ eUnit.hom ≫ u.inv) := by
        rw [hμ1]; simp only [comp_whiskerRight, Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫
          ((eUnit.inv ≫ P.map σ ≫ eM.hom) ⊗ₘ eSrc.hom) ≫
          (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [hev, ← tensorHom_id, ← Category.assoc ((eUnit.inv ≫ P.map σ) ⊗ₘ _),
          MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.assoc]
    _ = (λ_ (P.obj M.dual.obj)).inv ≫ (𝟙_ Y.Modules ◁ eSrc.hom) ≫
          (σ' ▷ M'.dual.obj) ≫ (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [hσ, tensorHom_def', Category.assoc]
    _ = eSrc.hom ≫ (λ_ M'.dual.obj).inv ≫ (σ' ▷ M'.dual.obj) ≫
          (InvertibleSheaf.evaluationDualIso M').hom := by
        rw [← leftUnitor_inv_naturality_assoc]

lemma bijective_of_bijective_baseChange {K L V W : Type*} [Field K] [Field L] [Algebra K L]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (φ : V →ₗ[K] W)
    (h : Function.Bijective (φ.baseChange L)) : Function.Bijective φ := by
  have : Module.FaithfullyFlat K L := inferInstance
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    have ht0 : φ.baseChange L (1 ⊗ₜ[K] v) = 0 := by
      rw [LinearMap.baseChange_tmul, hv, TensorProduct.tmul_zero]
    have htmul0 : (1 : L) ⊗ₜ[K] v = 0 := h.1 (ht0.trans (map_zero _).symm)
    exact (Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := L) V).eq_iff.mp
      (htmul0.trans (map_zero (TensorProduct.mk K L V 1)).symm)
  · intro w
    by_contra hw
    let q := (LinearMap.range φ).mkQ
    have hq_ne : q w ≠ 0 := fun hq0 ↦ hw ((Submodule.Quotient.mk_eq_zero _).mp hq0)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero K hq_ne
    let α : W →ₗ[K] K := ψ.comp q
    have hα_w : α w ≠ 0 := hψ
    have hα_φ : α.comp φ = 0 := by
      ext v
      simp only [α, LinearMap.comp_apply, LinearMap.zero_apply, q, Submodule.mkQ_apply]
      have hmem : φ v ∈ LinearMap.range φ := ⟨v, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    obtain ⟨z, hz⟩ := h.2 ((1 : L) ⊗ₜ[K] w)
    have h1 := congrArg (α.baseChange L) hz
    have hL : (α.baseChange L) ((φ.baseChange L) z) = 0 := by
      have hall : ∀ z' : TensorProduct K L V, (α.baseChange L) ((φ.baseChange L) z') = 0 := by
        intro z'
        induction z' using TensorProduct.inductionOn with
        | tmul r v =>
          simp only [LinearMap.baseChange_tmul]
          have hv0 : α (φ v) = 0 := LinearMap.congr_fun hα_φ v
          rw [hv0, TensorProduct.tmul_zero]
        | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
      exact hall z
    have hR : (α.baseChange L) ((1 : L) ⊗ₜ[K] w) = (1 : L) ⊗ₜ[K] (α w) :=
      LinearMap.baseChange_tmul α 1 w
    have htmul0 : (1 : L) ⊗ₜ[K] (α w) = 0 := hR.symm.trans (h1.symm.trans hL)
    have hα0 : α w = 0 :=
      (Module.FaithfullyFlat.tensorProduct_mk_injective (A := K) (B := L) K).eq_iff.mp
        (htmul0.trans (map_zero (TensorProduct.mk K L K 1)).symm)
    exact hα_w hα0

lemma bijective_of_dualMap_bijective {L V W : Type*} [Field L]
    [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
    (f : V →ₗ[L] W) (h : Function.Bijective f.dualMap) : Function.Bijective f := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hnz
    obtain ⟨α, hα⟩ := Module.Projective.exists_dual_ne_zero L hnz
    obtain ⟨β, hβ⟩ := h.2 α
    have h1 : β (f v) = α v := LinearMap.congr_fun hβ v
    rw [hv, map_zero] at h1
    exact hα h1.symm
  · intro w
    by_contra hw
    let q := (LinearMap.range f).mkQ
    have hq_ne : q w ≠ 0 := fun hq0 ↦ hw ((Submodule.Quotient.mk_eq_zero _).mp hq0)
    obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_ne_zero L hq_ne
    let β : Module.Dual L W := ψ.comp q
    have hβ_zero : f.dualMap β = 0 := by
      ext v
      simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearMap.zero_apply, β, q,
        Submodule.mkQ_apply]
      have hmem : f v ∈ LinearMap.range f := LinearMap.mem_range.mpr ⟨v, rfl⟩
      rw [(Submodule.Quotient.mk_eq_zero _).mpr hmem, map_zero]
    have hβ0 : β = 0 := h.1 (hβ_zero.trans (map_zero f.dualMap).symm)
    exact hψ (by simpa [β, q] using LinearMap.congr_fun hβ0 w)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
