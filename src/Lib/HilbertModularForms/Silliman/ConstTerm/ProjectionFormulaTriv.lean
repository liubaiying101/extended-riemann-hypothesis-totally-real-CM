module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectionFormulaBaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Sections

/-!
# Trivialization-Change Formula for `tensorPowPushforwardIso`

1. `trivAutUnit`: the global unit in `Γ(Z, ⊤)ˣ` associated to `α : trivial Z ≅ trivial Z`.
2. `leftUnitor_whiskerRight_app_top`: action of `(λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom` on `Γ(N, ⊤)`.
3. `tensorPowPushforwardIso_comp_trivAut`: changing the boundary trivialization `e0` by
   `uAut : trivial Z ≅ trivial Z` scales global sections by `(trivAutUnit uAut) ^ q`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section TrivializationChange

/-- Underlying monoidal-unit endomorphism of `α : trivial Z ≅ trivial Z`. -/
def trivIsoToUnitIso {Z : Scheme.{0}} (α : InvertibleSheaf.trivial Z ≅ InvertibleSheaf.trivial Z) :
    𝟙_ Z.Modules ≅ 𝟙_ Z.Modules :=
  (SheafOfModules.isInvertible Z).ι.mapIso
    ((InvertibleSheaf.trivialIsoTensorUnit Z).symm ≪≫ α ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)

/-- Scalar global function associated to `φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules`. -/
def unitEndScalar {Z : Scheme.{0}} (φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) : Γ(Z, ⊤) :=
  φ.val.app (op ⊤) (1 : Γ(Z, ⊤))

lemma unitEndScalar_id (Z : Scheme.{0}) :
    unitEndScalar (𝟙 (𝟙_ Z.Modules)) = (1 : Γ(Z, ⊤)) := rfl

lemma unitEndScalar_comp {Z : Scheme.{0}} (φ ψ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) :
    unitEndScalar (φ ≫ ψ) = unitEndScalar φ * unitEndScalar ψ := by
  dsimp only [unitEndScalar]
  let ψ₀ : SheafOfModules.unit Z.ringCatSheaf ⟶ 𝟙_ Z.Modules := ψ
  have hψ : ψ₀ = (𝟙_ Z.Modules).unitHomEquivTop.symm ((𝟙_ Z.Modules).unitHomEquivTop ψ₀) :=
    ((𝟙_ Z.Modules).unitHomEquivTop.symm_apply_apply ψ₀).symm
  have h1 : (𝟙_ Z.Modules).unitHomEquivTop ψ₀ = unitEndScalar ψ :=
    Scheme.Modules.unitHomEquivTop_apply (𝟙_ Z.Modules) ψ₀
  have hval : ((𝟙_ Z.Modules).unitHomEquivTop.symm ((𝟙_ Z.Modules).unitHomEquivTop ψ₀)).val.app (op ⊤)
      (unitEndScalar φ) =
      unitEndScalar φ • (𝟙_ Z.Modules).presheaf.map (⊤ : Z.Opens).leTop.op
        ((𝟙_ Z.Modules).unitHomEquivTop ψ₀) :=
    Scheme.Modules.unitHomEquivTop_symm_val_app (𝟙_ Z.Modules) _ ⊤ _
  have hle : (⊤ : Z.Opens).leTop.op = 𝟙 (op (⊤ : Z.Opens)) := rfl
  rw [← hψ, hle, (𝟙_ Z.Modules).presheaf.map_id] at hval
  simp only [ConcreteCategory.id_apply] at hval
  have hval' : ψ₀.val.app (op ⊤) (unitEndScalar φ) = unitEndScalar φ * unitEndScalar ψ := by
    rw [hval, h1]; rfl
  exact hval'

/-- Unit in `Γ(Z, ⊤)ˣ` associated to `α : trivial Z ≅ trivial Z`. -/
def trivAutUnit {Z : Scheme.{0}} (α : InvertibleSheaf.trivial Z ≅ InvertibleSheaf.trivial Z) :
    Γ(Z, ⊤)ˣ where
  val := unitEndScalar (trivIsoToUnitIso α).hom
  inv := unitEndScalar (trivIsoToUnitIso α).inv
  val_inv := by rw [← unitEndScalar_comp, Iso.hom_inv_id, unitEndScalar_id]
  inv_val := by rw [← unitEndScalar_comp, Iso.inv_hom_id, unitEndScalar_id]

/-- Action of `((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom)` on `Γ(N, ⊤)` is scaling by
`unitEndScalar φ`. -/
lemma leftUnitor_whiskerRight_app_top {Z : Scheme.{0}} (φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules)
    (N : Z.Modules) (s : Γ(N, ⊤)) :
    (((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom).app ⊤) s = unitEndScalar φ • s := by
  let f : SheafOfModules.unit Z.ringCatSheaf ⟶ N := N.unitHomEquivTop.symm s
  let f₀ : 𝟙_ Z.Modules ⟶ N := f
  have hunit : (λ_ (𝟙_ Z.Modules)).inv ≫ (φ ▷ 𝟙_ Z.Modules ≫ (λ_ (𝟙_ Z.Modules)).hom) = φ := by
    rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hcomp : f₀ ≫ (λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom = φ ≫ f₀ := by
    rw [leftUnitor_inv_naturality_assoc f₀, whisker_exchange_assoc, leftUnitor_naturality,
      ← Category.assoc _ _ f₀, ← Category.assoc _ _ f₀, hunit]
  have h1 : (((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom).app ⊤) s =
      N.unitHomEquivTop (f ≫ ((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom)) := by
    calc (((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom).app ⊤) s
        = (((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom).app ⊤) (N.unitHomEquivTop f) := by
            rw [Equiv.apply_symm_apply]
      _ = N.unitHomEquivTop (f ≫ ((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom)) :=
            (Scheme.Modules.unitHomEquivTop_comp N f _).symm
  rw [h1]
  have hcomp' : (f ≫ ((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom) :
      SheafOfModules.unit Z.ringCatSheaf ⟶ N) = φ ≫ f := hcomp
  rw [hcomp']
  erw [Scheme.Modules.unitHomEquivTop_apply]
  have h2 : ((φ ≫ f).val.app (op ⊤)) (1 : Γ(Z, ⊤)) = f.val.app (op ⊤) (unitEndScalar φ) := rfl
  have hle : (⊤ : Z.Opens).leTop.op = 𝟙 (op (⊤ : Z.Opens)) := rfl
  rw [h2, Scheme.Modules.unitHomEquivTop_symm_val_app, hle, N.presheaf.map_id]
  rfl

private def endPow {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | q + 1 => endPow f q ≫ f

private lemma endPow_unitEndScalar {Z : Scheme.{0}} (φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) (q : ℕ) :
    unitEndScalar (endPow φ q) = (unitEndScalar φ) ^ q := by
  induction q with
  | zero => dsimp only [endPow]; rw [unitEndScalar_id, pow_zero]
  | succ q ih => rw [endPow, unitEndScalar_comp, ih, pow_succ]

private lemma trivPowIso_conj_scalar {Z : Scheme.{0}}
    (α : InvertibleSheaf.trivial Z ≅ InvertibleSheaf.trivial Z) (q : ℕ) :
    let tri := (SheafOfModules.isInvertible Z).ι.mapIso
      (InvertibleSheaf.tensorPowTrivialIso Z q ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
    unitEndScalar (tri.inv ≫
        ((SheafOfModules.isInvertible Z).ι.mapIso (TauCeti.tensorPowMapIso α q)).hom ≫
        tri.hom) = (unitEndScalar (trivIsoToUnitIso α).hom) ^ q := by
  intro tri
  let α₀ : 𝟙_ (InvertibleSheaf Z) ≅ 𝟙_ (InvertibleSheaf Z) :=
    (InvertibleSheaf.trivialIsoTensorUnit Z).symm ≪≫ α ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z
  have hconj_inv : (InvertibleSheaf.tensorPowTrivialIso Z q ≪≫
        InvertibleSheaf.trivialIsoTensorUnit Z).inv ≫
      (TauCeti.tensorPowMapIso α q).hom ≫
      (InvertibleSheaf.tensorPowTrivialIso Z q ≪≫
        InvertibleSheaf.trivialIsoTensorUnit Z).hom =
      (TauCeti.tensorPowUnitIso q).inv ≫
        (TauCeti.tensorPowMapIso α₀ q).hom ≫ (TauCeti.tensorPowUnitIso q).hom := by
    rw [InvertibleSheaf.tensorPowTrivialIso_def]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Category.assoc]
    rw [Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hpow : (TauCeti.tensorPowMapIso α q).hom ≫
        (TauCeti.tensorPowMapIso (InvertibleSheaf.trivialIsoTensorUnit Z) q).hom =
        (TauCeti.tensorPowMapIso (InvertibleSheaf.trivialIsoTensorUnit Z) q).hom ≫
          (TauCeti.tensorPowMapIso α₀ q).hom := by
      simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp]
      congr 1; simp [α₀]
    rw [← Category.assoc _ (TauCeti.tensorPowMapIso (InvertibleSheaf.trivialIsoTensorUnit Z) q).hom,
      hpow, Category.assoc,
      ← Category.assoc (TauCeti.tensorPowMapIso (InvertibleSheaf.trivialIsoTensorUnit Z) q).inv,
      Iso.inv_hom_id, Category.id_comp]
  have hconj : tri.inv ≫
      ((SheafOfModules.isInvertible Z).ι.mapIso (TauCeti.tensorPowMapIso α q)).hom ≫ tri.hom =
      (SheafOfModules.isInvertible Z).ι.map ((TauCeti.tensorPowUnitIso q).inv ≫
        (TauCeti.tensorPowMapIso α₀ q).hom ≫ (TauCeti.tensorPowUnitIso q).hom) := by
    simp only [tri, Functor.mapIso_inv, Functor.mapIso_hom, ← Functor.map_comp]
    exact congrArg (SheafOfModules.isInvertible Z).ι.map hconj_inv
  have h_eq : ∀ n, (TauCeti.tensorPowUnitIso n).inv ≫
      (TauCeti.tensorPowMapIso α₀ n).hom ≫ (TauCeti.tensorPowUnitIso n).hom =
      endPow α₀.hom n := by
    intro n
    induction n with
    | zero =>
      simp only [TauCeti.tensorPowUnitIso_zero, TauCeti.tensorPowMapIso_hom,
        TauCeti.tensorPowMap_zero, Iso.refl_inv, Iso.refl_hom, Category.id_comp, endPow]
    | succ q ih =>
      simp only [TauCeti.tensorPowUnitIso_succ, TauCeti.tensorPowMapIso_hom,
        TauCeti.tensorPowMap_succ, Iso.trans_inv, Iso.trans_hom, Category.assoc]
      rw [leftUnitor_inv_naturality_assoc, ← leftUnitor_naturality]
      have h_inner : (λ_ (𝟙_ (InvertibleSheaf Z))).inv ≫
          (𝟙_ (InvertibleSheaf Z) ◁ (TauCeti.tensorPowUnitIso q).inv) ≫
          (α₀.hom ⊗ₘ TauCeti.tensorPowMap α₀.hom q) ≫
          (𝟙_ (InvertibleSheaf Z) ◁ (TauCeti.tensorPowUnitIso q).hom) ≫
          (λ_ (𝟙_ (InvertibleSheaf Z))).hom =
          (λ_ (𝟙_ (InvertibleSheaf Z))).inv ≫
          (α₀.hom ▷ (𝟙_ (InvertibleSheaf Z))) ≫
            (𝟙_ (InvertibleSheaf Z) ◁
              ((TauCeti.tensorPowUnitIso q).inv ≫ TauCeti.tensorPowMap α₀.hom q ≫
                (TauCeti.tensorPowUnitIso q).hom)) ≫
            (λ_ (𝟙_ (InvertibleSheaf Z))).hom := by
        congr 1
        rw [tensorHom_def, Category.assoc, whisker_exchange_assoc, whiskerLeft_comp_assoc,
          whiskerLeft_comp_assoc]
      rw [h_inner, ← TauCeti.tensorPowMapIso_hom, ih, leftUnitor_naturality,
        ← Category.assoc _ (_ ▷ _)]
      have h_unit : (λ_ (𝟙_ (InvertibleSheaf Z))).inv ≫
          (α₀.hom ▷ 𝟙_ (InvertibleSheaf Z)) ≫ (λ_ (𝟙_ (InvertibleSheaf Z))).hom = α₀.hom := by
        rw [unitors_inv_equal, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
      have hcomm : ∀ n, α₀.hom ≫ endPow α₀.hom n = endPow α₀.hom n ≫ α₀.hom := by
        intro n; induction n with
        | zero => simp [endPow]
        | succ n ihn => rw [endPow, ← Category.assoc, ihn, Category.assoc]
      rw [← Category.assoc _ _ (endPow α₀.hom q)]
      exact (congrArg (· ≫ endPow α₀.hom q) (by rw [Category.assoc, h_unit])).trans
        (by rw [hcomm, endPow])
  have h_map_pow : ∀ n, (SheafOfModules.isInvertible Z).ι.map (endPow α₀.hom n) =
      endPow (trivIsoToUnitIso α).hom n := by
    intro n; induction n with
    | zero => exact (SheafOfModules.isInvertible Z).ι.map_id _
    | succ n ihn => rw [endPow, Functor.map_comp, ihn]; rfl
  rw [hconj, h_eq q, h_map_pow, endPow_unitEndScalar]

/-- Changing the trivialization `e0` to `e0'` multiplies `(tensorPowPushforwardIso i ℒ e0 q).hom.app N`
by `(trivAutUnit (e0.symm ≪≫ e0')) ^ q` on global sections. -/
theorem tensorPowPushforwardIso_comp_trivAut {Z Y : Scheme.{0}} (i : Z ⟶ Y) (ℒ : InvertibleSheaf Y)
    (e0 e0' : (InvertibleSheaf.pullback i).obj ℒ ≅ InvertibleSheaf.trivial Z)
    (q : ℕ) (N : Z.Modules) :
    ∃ φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules,
      unitEndScalar φ = (trivAutUnit (e0.symm ≪≫ e0')).val ^ q ∧
      (tensorPowPushforwardIso i ℒ e0' q).hom.app N =
        (tensorPowPushforwardIso i ℒ e0 q).hom.app N ≫
          (pushforward i).map ((λ_ N).inv ≫ (φ ▷ N) ≫ (λ_ N).hom) := by
  let α := e0.symm ≪≫ e0'
  let triInv := InvertibleSheaf.tensorPowTrivialIso Z q ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z
  let tri := (SheafOfModules.isInvertible Z).ι.mapIso triInv
  let φ : 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules :=
    tri.inv ≫ ((SheafOfModules.isInvertible Z).ι.mapIso (TauCeti.tensorPowMapIso α q)).hom ≫
      tri.hom
  refine ⟨φ, trivPowIso_conj_scalar α q, ?_⟩
  apply ((pullbackPushforwardAdjunction i).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_naturality_right_symm, tensorPowPushforwardIso_adjunct,
    tensorPowPushforwardIso_adjunct]
  simp only [Category.assoc]
  congr 1
  have heq_triv : (pullbackTensorPowTrivialIso i ℒ e0' q).hom =
      (pullbackTensorPowTrivialIso i ℒ e0 q).hom ≫ φ := by
    have he0' : e0' = e0 ≪≫ α := by ext1; simp [α]
    have h_inv_eq : (TauCeti.tensorPowMapIso (e0 ≪≫ α) q).hom ≫
        ((InvertibleSheaf.tensorPowTrivialIso Z q).hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom) =
        (TauCeti.tensorPowMapIso e0 q).hom ≫
          ((InvertibleSheaf.tensorPowTrivialIso Z q).hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom) ≫
          (triInv.inv ≫ (TauCeti.tensorPowMapIso α q).hom ≫ triInv.hom) := by
      have hmap : (TauCeti.tensorPowMapIso (e0 ≪≫ α) q).hom =
          (TauCeti.tensorPowMapIso e0 q).hom ≫ (TauCeti.tensorPowMapIso α q).hom := by
        simp only [TauCeti.tensorPowMapIso_hom, ← TauCeti.tensorPowMap_comp]; rfl
      change _ ≫ triInv.hom = _ ≫ triInv.hom ≫ _
      rw [hmap, ← Category.assoc _ triInv.inv _, triInv.hom_inv_id, Category.id_comp, Category.assoc]
    rw [he0']
    simp only [pullbackTensorPowTrivialIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    have h1 := congrArg (SheafOfModules.isInvertible Z).ι.map h_inv_eq
    simp only [← Functor.map_comp]
    rw [h1]
    simp only [triInv, Iso.trans_hom, Iso.trans_inv, Functor.map_comp, Category.assoc]
    rfl
  let counitN : (pullback i).obj ((pushforward i).obj N) ⟶ N :=
    (pullbackPushforwardAdjunction i).counit.app N
  change ((pullbackTensorPowTrivialIso i ℒ e0' q).hom ⊗ₘ counitN) ≫ (λ_ N).hom =
    ((pullbackTensorPowTrivialIso i ℒ e0 q).hom ⊗ₘ counitN) ≫ (λ_ N).hom ≫
      (λ_ N).inv ≫ φ ▷ N ≫ (λ_ N).hom
  rw [heq_triv, tensorHom_def, Category.assoc, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc, Iso.hom_inv_id_assoc]
  rfl

end TrivializationChange

end Lib.HilbertModularForms.Silliman.ConstTerm
