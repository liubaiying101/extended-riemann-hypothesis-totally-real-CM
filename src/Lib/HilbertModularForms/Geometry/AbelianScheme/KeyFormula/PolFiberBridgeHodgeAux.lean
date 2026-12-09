module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridgeH1Aux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolHodgeLineModel
public import TauCeti.AlgebraicGeometry.AbelianScheme.Product
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolLieBaseChangeProd
import Mathlib.Tactic.Lemma

/-!
# Canonical Restriction Isomorphism of Affine Abelian Schemes

Constructs `affineAbelianIso : A_V ≅ (A_U)_{R'}` of abelian schemes over `Spec (.of Γ(S, V))`
for affine opens `V ≤ U`, together with projection, pullback-square, zero-section, and
group-multiplication compatibility (`affineAbelianIso_hom_mul`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section BaseChangeIso

/-- General isomorphism `A_{T₂} ≅ (A_{T₁})_{T₂}` along `φ ≫ p₁ = p₂` and `q : A_{T₂} ⟶ A_{T₁}`. -/
def abelianBaseChangeIso {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S)
    (p₂ : T₂ ⟶ S) (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂)
    (q : (A.baseChange p₂).toScheme ⟶ (A.baseChange p₁).toScheme)
    (hq₁ : q ≫ pullback.fst A.toOver.hom p₁ = pullback.fst A.toOver.hom p₂)
    (hq₂ : q ≫ (A.baseChange p₁).toOver.hom = (A.baseChange p₂).toOver.hom ≫ φ) :
    (A.baseChange p₂).toScheme ≅ ((A.baseChange p₁).baseChange φ).toScheme where
  hom := pullback.lift q (A.baseChange p₂).toOver.hom hq₂
  inv := pullback.lift
    (pullback.fst (A.baseChange p₁).toOver.hom φ ≫ pullback.fst A.toOver.hom p₁)
    ((A.baseChange p₁).baseChange φ).toOver.hom
    (by
      erw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        Category.assoc, hφ]
      rfl)
  hom_inv_id := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
        pullback.lift_fst, hq₁]
    · erw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact pullback.lift_snd _ _ _
  inv_hom_id := by
    apply pullback.hom_ext
    · erw [Category.assoc, pullback.lift_fst]
      apply pullback.hom_ext
      · erw [Category.assoc, hq₁, Category.id_comp]
        exact pullback.lift_fst _ _ _
      · erw [Category.assoc, hq₂, ← Category.assoc, pullback.lift_snd, Category.id_comp]
        exact (pullback.condition (f := (A.baseChange p₁).toOver.hom) (g := φ)).symm
    · erw [Category.assoc, pullback.lift_snd, Category.id_comp]
      exact pullback.lift_snd _ _ _

variable {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S) (p₂ : T₂ ⟶ S)
  (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂) (q : (A.baseChange p₂).toScheme ⟶ (A.baseChange p₁).toScheme)
  (hq₁ : q ≫ pullback.fst A.toOver.hom p₁ = pullback.fst A.toOver.hom p₂)
  (hq₂ : q ≫ (A.baseChange p₁).toOver.hom = (A.baseChange p₂).toOver.hom ≫ φ)

lemma abelianBaseChangeIso_hom_fst :
    (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom ≫
        pullback.fst (A.baseChange p₁).toOver.hom φ = q := by
  dsimp only [abelianBaseChangeIso]; exact pullback.lift_fst _ _ _

lemma abelianBaseChangeIso_hom_snd :
    (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom ≫
        ((A.baseChange p₁).baseChange φ).toOver.hom =
      (A.baseChange p₂).toOver.hom := by
  dsimp only [abelianBaseChangeIso]; exact pullback.lift_snd _ _ _

lemma abelianBaseChangeIso_inv_snd :
    (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).inv ≫ (A.baseChange p₂).toOver.hom =
      ((A.baseChange p₁).baseChange φ).toOver.hom := by
  dsimp only [abelianBaseChangeIso]; exact pullback.lift_snd _ _ _

lemma abelianBaseChangeIso_zeroSection :
    (A.baseChange p₂).zeroSection ≫ (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom =
      ((A.baseChange p₁).baseChange φ).zeroSection := by
  let A₁ := A.baseChange p₁
  let A₂ := A.baseChange p₂
  let A₁₂ := A₁.baseChange φ
  let e := abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂
  have hz₂ : A₂.zeroSection ≫ pullback.fst A.toOver.hom p₂ = p₂ ≫ A.zeroSection := by
    refine (congrArg (· ≫ pullback.fst A.toOver.hom p₂)
      (A.zeroSection_baseChange p₂)).trans ?_
    exact pullback.lift_fst _ _ _
  have hz₁ : A₁.zeroSection ≫ pullback.fst A.toOver.hom p₁ = p₁ ≫ A.zeroSection := by
    refine (congrArg (· ≫ pullback.fst A.toOver.hom p₁)
      (A.zeroSection_baseChange p₁)).trans ?_
    exact pullback.lift_fst _ _ _
  have hz₁₂ : A₁₂.zeroSection ≫ pullback.fst A₁.toOver.hom φ = φ ≫ A₁.zeroSection := by
    refine (congrArg (· ≫ pullback.fst A₁.toOver.hom φ)
      (A₁.zeroSection_baseChange φ)).trans ?_
    exact pullback.lift_fst _ _ _
  have hq_zero : A₂.zeroSection ≫ q = φ ≫ A₁.zeroSection := by
    apply pullback.hom_ext
    · calc (A₂.zeroSection ≫ q) ≫ pullback.fst A.toOver.hom p₁
          = A₂.zeroSection ≫ (q ≫ pullback.fst A.toOver.hom p₁) := Category.assoc _ _ _
        _ = A₂.zeroSection ≫ pullback.fst A.toOver.hom p₂ :=
            congrArg (A₂.zeroSection ≫ ·) hq₁
        _ = p₂ ≫ A.zeroSection := hz₂
        _ = (φ ≫ p₁) ≫ A.zeroSection := congrArg (· ≫ A.zeroSection) hφ.symm
        _ = φ ≫ (p₁ ≫ A.zeroSection) := Category.assoc _ _ _
        _ = φ ≫ (A₁.zeroSection ≫ pullback.fst A.toOver.hom p₁) := congrArg (φ ≫ ·) hz₁.symm
        _ = (φ ≫ A₁.zeroSection) ≫ pullback.fst A.toOver.hom p₁ := (Category.assoc _ _ _).symm
    · calc (A₂.zeroSection ≫ q) ≫ A₁.toOver.hom
          = A₂.zeroSection ≫ (q ≫ A₁.toOver.hom) := Category.assoc _ _ _
        _ = A₂.zeroSection ≫ (A₂.toOver.hom ≫ φ) := congrArg (A₂.zeroSection ≫ ·) hq₂
        _ = (A₂.zeroSection ≫ A₂.toOver.hom) ≫ φ := (Category.assoc _ _ _).symm
        _ = 𝟙 T₂ ≫ φ := congrArg (· ≫ φ) A₂.zeroSection_comp_toOver_hom
        _ = φ ≫ 𝟙 T₁ := (Category.id_comp φ).trans (Category.comp_id φ).symm
        _ = φ ≫ (A₁.zeroSection ≫ A₁.toOver.hom) :=
            congrArg (φ ≫ ·) A₁.zeroSection_comp_toOver_hom.symm
        _ = (φ ≫ A₁.zeroSection) ≫ A₁.toOver.hom := (Category.assoc _ _ _).symm
  apply pullback.hom_ext
  · calc (A₂.zeroSection ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ
        = A₂.zeroSection ≫ (e.hom ≫ pullback.fst A₁.toOver.hom φ) := Category.assoc _ _ _
      _ = A₂.zeroSection ≫ q :=
          congrArg (A₂.zeroSection ≫ ·) (abelianBaseChangeIso_hom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
      _ = φ ≫ A₁.zeroSection := hq_zero
      _ = A₁₂.zeroSection ≫ pullback.fst A₁.toOver.hom φ := hz₁₂.symm
  · calc (A₂.zeroSection ≫ e.hom) ≫ A₁₂.toOver.hom
        = A₂.zeroSection ≫ (e.hom ≫ A₁₂.toOver.hom) := Category.assoc _ _ _
      _ = A₂.zeroSection ≫ A₂.toOver.hom :=
          congrArg (A₂.zeroSection ≫ ·) (abelianBaseChangeIso_hom_snd A p₁ p₂ φ hφ q hq₁ hq₂)
      _ = 𝟙 T₂ := A₂.zeroSection_comp_toOver_hom
      _ = A₁₂.zeroSection ≫ A₁₂.toOver.hom := A₁₂.zeroSection_comp_toOver_hom.symm

/-- Product comparison `(A_{T₂} × A_{T₂}) ⟶ ((A_{T₁})_{T₂} × (A_{T₁})_{T₂})`. -/
def abelianBaseChangeProdHom {S T₁ T₂ : Scheme.{0}} (A : AbelianScheme S) (p₁ : T₁ ⟶ S)
    (p₂ : T₂ ⟶ S) (φ : T₂ ⟶ T₁) (hφ : φ ≫ p₁ = p₂)
    (q : (A.baseChange p₂).toScheme ⟶ (A.baseChange p₁).toScheme)
    (hq₁ : q ≫ pullback.fst A.toOver.hom p₁ = pullback.fst A.toOver.hom p₂)
    (hq₂ : q ≫ (A.baseChange p₁).toOver.hom = (A.baseChange p₂).toOver.hom ≫ φ) :
    ((A.baseChange p₂).prod (A.baseChange p₂)).toScheme ⟶
      (((A.baseChange p₁).baseChange φ).prod ((A.baseChange p₁).baseChange φ)).toScheme :=
  let A₂ := A.baseChange p₂
  let e := abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂
  pullback.lift
    (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ e.hom)
    (pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ e.hom)
    (by
      calc (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ e.hom) ≫
            ((A.baseChange p₁).baseChange φ).toOver.hom
          = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫
              (e.hom ≫ ((A.baseChange p₁).baseChange φ).toOver.hom) := Category.assoc _ _ _
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom :=
            congrArg (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ ·)
              (abelianBaseChangeIso_hom_snd A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom := pullback.condition
        _ = pullback.snd A₂.toOver.hom A₂.toOver.hom ≫
              (e.hom ≫ ((A.baseChange p₁).baseChange φ).toOver.hom) :=
            congrArg (pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ ·)
              (abelianBaseChangeIso_hom_snd A p₁ p₂ φ hφ q hq₁ hq₂).symm
        _ = (pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ e.hom) ≫
              ((A.baseChange p₁).baseChange φ).toOver.hom := (Category.assoc _ _ _).symm)

lemma abelianBaseChangeProdHom_fst :
    abelianBaseChangeProdHom A p₁ p₂ φ hφ q hq₁ hq₂ ≫
        pullback.fst ((A.baseChange p₁).baseChange φ).toOver.hom
          ((A.baseChange p₁).baseChange φ).toOver.hom =
      pullback.fst (A.baseChange p₂).toOver.hom (A.baseChange p₂).toOver.hom ≫
        (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom := by
  dsimp only [abelianBaseChangeProdHom]; exact pullback.lift_fst _ _ _

lemma abelianBaseChangeProdHom_snd :
    abelianBaseChangeProdHom A p₁ p₂ φ hφ q hq₁ hq₂ ≫
        pullback.snd ((A.baseChange p₁).baseChange φ).toOver.hom
          ((A.baseChange p₁).baseChange φ).toOver.hom =
      pullback.snd (A.baseChange p₂).toOver.hom (A.baseChange p₂).toOver.hom ≫
        (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom := by
  dsimp only [abelianBaseChangeProdHom]; exact pullback.lift_snd _ _ _

lemma abelianBaseChangeIso_hom_mul :
    abelianBaseChangeProdHom A p₁ p₂ φ hφ q hq₁ hq₂ ≫
        μ[((A.baseChange p₁).baseChange φ).toOver].left =
      μ[(A.baseChange p₂).toOver].left ≫ (abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂).hom := by
  let A₁ := A.baseChange p₁
  let A₂ := A.baseChange p₂
  let A₁₂ := A₁.baseChange φ
  let e := abelianBaseChangeIso A p₁ p₂ φ hφ q hq₁ hq₂
  let eProd := abelianBaseChangeProdHom A p₁ p₂ φ hφ q hq₁ hq₂
  have hprod_map : (eProd ≫ prodBaseChangeMap A₁ φ) ≫ prodBaseChangeMap A p₁ =
      prodBaseChangeMap A p₂ := by
    apply pullback.hom_ext
    · calc ((eProd ≫ prodBaseChangeMap A₁ φ) ≫ prodBaseChangeMap A p₁) ≫
            pullback.fst A.toOver.hom A.toOver.hom
        _ = eProd ≫ (prodBaseChangeMap A₁ φ ≫ pullback.fst A₁.toOver.hom A₁.toOver.hom) ≫
              pullback.fst A.toOver.hom p₁ := by
            rw [Category.assoc, Category.assoc, prodBaseChangeMap_comp_fst]
            exact congrArg (eProd ≫ ·) (Category.assoc _ _ _).symm
        _ = eProd ≫ (pullback.fst A₁₂.toOver.hom A₁₂.toOver.hom ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁ := congrArg (fun x ↦ eProd ≫ x ≫ _) (prodBaseChangeMap_comp_fst A₁ φ)
        _ = (eProd ≫ pullback.fst A₁₂.toOver.hom A₁₂.toOver.hom) ≫ pullback.fst A₁.toOver.hom φ ≫
              pullback.fst A.toOver.hom p₁ := (Category.assoc _ _ _).symm.trans (congrArg (eProd ≫ ·) (Category.assoc _ _ _))
        _ = (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ ≫
              pullback.fst A.toOver.hom p₁ := congrArg (· ≫ _) (abelianBaseChangeProdHom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ (e.hom ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁ := (Category.assoc _ _ _).trans (congrArg (pullback.fst _ _ ≫ ·) (Category.assoc _ _ _).symm)
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ q ≫ pullback.fst A.toOver.hom p₁ :=
            congrArg (fun x ↦ pullback.fst _ _ ≫ x ≫ _) (abelianBaseChangeIso_hom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ pullback.fst A.toOver.hom p₂ := congrArg (pullback.fst _ _ ≫ ·) hq₁
        _ = prodBaseChangeMap A p₂ ≫ pullback.fst A.toOver.hom A.toOver.hom := (prodBaseChangeMap_comp_fst A p₂).symm
    · calc ((eProd ≫ prodBaseChangeMap A₁ φ) ≫ prodBaseChangeMap A p₁) ≫
            pullback.snd A.toOver.hom A.toOver.hom
        _ = eProd ≫ (prodBaseChangeMap A₁ φ ≫ pullback.snd A₁.toOver.hom A₁.toOver.hom) ≫
              pullback.fst A.toOver.hom p₁ := by
            rw [Category.assoc, Category.assoc, prodBaseChangeMap_comp_snd]
            exact congrArg (eProd ≫ ·) (Category.assoc _ _ _).symm
        _ = eProd ≫ (pullback.snd A₁₂.toOver.hom A₁₂.toOver.hom ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁ := congrArg (fun x ↦ eProd ≫ x ≫ _) (prodBaseChangeMap_comp_snd A₁ φ)
        _ = (eProd ≫ pullback.snd A₁₂.toOver.hom A₁₂.toOver.hom) ≫ pullback.fst A₁.toOver.hom φ ≫
              pullback.fst A.toOver.hom p₁ := (Category.assoc _ _ _).symm.trans (congrArg (eProd ≫ ·) (Category.assoc _ _ _))
        _ = (pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ ≫
              pullback.fst A.toOver.hom p₁ := congrArg (· ≫ _) (abelianBaseChangeProdHom_snd A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ (e.hom ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁ := (Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (Category.assoc _ _ _).symm)
        _ = pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ q ≫ pullback.fst A.toOver.hom p₁ :=
            congrArg (fun x ↦ pullback.snd _ _ ≫ x ≫ _) (abelianBaseChangeIso_hom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.snd A₂.toOver.hom A₂.toOver.hom ≫ pullback.fst A.toOver.hom p₂ := congrArg (pullback.snd _ _ ≫ ·) hq₁
        _ = prodBaseChangeMap A p₂ ≫ pullback.snd A.toOver.hom A.toOver.hom := (prodBaseChangeMap_comp_snd A p₂).symm
  have hsnd_eq : (eProd ≫ μ[A₁₂.toOver].left) ≫ A₁₂.toOver.hom =
      (μ[A₂.toOver].left ≫ e.hom) ≫ A₁₂.toOver.hom := by
    have hL : (eProd ≫ μ[A₁₂.toOver].left) ≫ A₁₂.toOver.hom =
        pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom := by
      calc (eProd ≫ μ[A₁₂.toOver].left) ≫ A₁₂.toOver.hom
          = eProd ≫ (μ[A₁₂.toOver].left ≫ A₁₂.toOver.hom) := Category.assoc _ _ _
        _ = eProd ≫ (pullback.fst A₁₂.toOver.hom A₁₂.toOver.hom ≫ A₁₂.toOver.hom) :=
            congrArg (eProd ≫ ·) (Over.w μ[A₁₂.toOver])
        _ = (eProd ≫ pullback.fst A₁₂.toOver.hom A₁₂.toOver.hom) ≫ A₁₂.toOver.hom :=
            (Category.assoc _ _ _).symm
        _ = (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ e.hom) ≫ A₁₂.toOver.hom :=
            congrArg (· ≫ A₁₂.toOver.hom) (abelianBaseChangeProdHom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ (e.hom ≫ A₁₂.toOver.hom) :=
            Category.assoc _ _ _
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom :=
            congrArg (pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ ·)
              (abelianBaseChangeIso_hom_snd A p₁ p₂ φ hφ q hq₁ hq₂)
    have hR : (μ[A₂.toOver].left ≫ e.hom) ≫ A₁₂.toOver.hom =
        pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom := by
      calc (μ[A₂.toOver].left ≫ e.hom) ≫ A₁₂.toOver.hom
          = μ[A₂.toOver].left ≫ (e.hom ≫ A₁₂.toOver.hom) := Category.assoc _ _ _
        _ = μ[A₂.toOver].left ≫ A₂.toOver.hom :=
            congrArg (μ[A₂.toOver].left ≫ ·) (abelianBaseChangeIso_hom_snd A p₁ p₂ φ hφ q hq₁ hq₂)
        _ = pullback.fst A₂.toOver.hom A₂.toOver.hom ≫ A₂.toOver.hom := Over.w μ[A₂.toOver]
    exact hL.trans hR.symm
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hL : ((eProd ≫ μ[A₁₂.toOver].left) ≫ pullback.fst A₁.toOver.hom φ) ≫
          pullback.fst A.toOver.hom p₁ = prodBaseChangeMap A p₂ ≫ μ[A.toOver].left := by
        calc ((eProd ≫ μ[A₁₂.toOver].left) ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁
            = (eProd ≫ (μ[A₁₂.toOver].left ≫ pullback.fst A₁.toOver.hom φ)) ≫
                pullback.fst A.toOver.hom p₁ :=
              congrArg (· ≫ pullback.fst A.toOver.hom p₁) (Category.assoc _ _ _)
          _ = (eProd ≫ (prodBaseChangeMap A₁ φ ≫ μ[A₁.toOver].left)) ≫
                pullback.fst A.toOver.hom p₁ :=
              congrArg (fun x ↦ (eProd ≫ x) ≫ pullback.fst A.toOver.hom p₁)
                (prodBaseChangeMap_comp_mul A₁ φ).symm
          _ = ((eProd ≫ prodBaseChangeMap A₁ φ) ≫ μ[A₁.toOver].left) ≫
                pullback.fst A.toOver.hom p₁ :=
              congrArg (· ≫ pullback.fst A.toOver.hom p₁) (Category.assoc _ _ _).symm
          _ = (eProd ≫ prodBaseChangeMap A₁ φ) ≫
                (μ[A₁.toOver].left ≫ pullback.fst A.toOver.hom p₁) :=
              Category.assoc _ _ _
          _ = (eProd ≫ prodBaseChangeMap A₁ φ) ≫
                (prodBaseChangeMap A p₁ ≫ μ[A.toOver].left) :=
              congrArg ((eProd ≫ prodBaseChangeMap A₁ φ) ≫ ·)
                (prodBaseChangeMap_comp_mul A p₁).symm
          _ = ((eProd ≫ prodBaseChangeMap A₁ φ) ≫ prodBaseChangeMap A p₁) ≫ μ[A.toOver].left :=
              (Category.assoc _ _ _).symm
          _ = prodBaseChangeMap A p₂ ≫ μ[A.toOver].left :=
              congrArg (· ≫ μ[A.toOver].left) hprod_map
      have hR : ((μ[A₂.toOver].left ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ) ≫
          pullback.fst A.toOver.hom p₁ = prodBaseChangeMap A p₂ ≫ μ[A.toOver].left := by
        calc ((μ[A₂.toOver].left ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ) ≫
              pullback.fst A.toOver.hom p₁
            = (μ[A₂.toOver].left ≫ (e.hom ≫ pullback.fst A₁.toOver.hom φ)) ≫
                pullback.fst A.toOver.hom p₁ :=
              congrArg (· ≫ pullback.fst A.toOver.hom p₁) (Category.assoc _ _ _)
          _ = (μ[A₂.toOver].left ≫ q) ≫ pullback.fst A.toOver.hom p₁ :=
              congrArg (fun x ↦ (μ[A₂.toOver].left ≫ x) ≫ pullback.fst A.toOver.hom p₁)
                (abelianBaseChangeIso_hom_fst A p₁ p₂ φ hφ q hq₁ hq₂)
          _ = μ[A₂.toOver].left ≫ (q ≫ pullback.fst A.toOver.hom p₁) := Category.assoc _ _ _
          _ = μ[A₂.toOver].left ≫ pullback.fst A.toOver.hom p₂ :=
              congrArg (μ[A₂.toOver].left ≫ ·) hq₁
          _ = prodBaseChangeMap A p₂ ≫ μ[A.toOver].left :=
              (prodBaseChangeMap_comp_mul A p₂).symm
      exact hL.trans hR.symm
    · calc ((eProd ≫ μ[A₁₂.toOver].left) ≫ pullback.fst A₁.toOver.hom φ) ≫ A₁.toOver.hom
          = (eProd ≫ μ[A₁₂.toOver].left) ≫ pullback.fst A₁.toOver.hom φ ≫ A₁.toOver.hom :=
            Category.assoc _ _ _
        _ = (eProd ≫ μ[A₁₂.toOver].left) ≫ A₁₂.toOver.hom ≫ φ :=
            congrArg ((eProd ≫ μ[A₁₂.toOver].left) ≫ ·) pullback.condition
        _ = ((eProd ≫ μ[A₁₂.toOver].left) ≫ A₁₂.toOver.hom) ≫ φ := (Category.assoc _ _ _).symm
        _ = ((μ[A₂.toOver].left ≫ e.hom) ≫ A₁₂.toOver.hom) ≫ φ := congrArg (· ≫ φ) hsnd_eq
        _ = (μ[A₂.toOver].left ≫ e.hom) ≫ A₁₂.toOver.hom ≫ φ := Category.assoc _ _ _
        _ = (μ[A₂.toOver].left ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ ≫ A₁.toOver.hom :=
            congrArg ((μ[A₂.toOver].left ≫ e.hom) ≫ ·) pullback.condition.symm
        _ = ((μ[A₂.toOver].left ≫ e.hom) ≫ pullback.fst A₁.toOver.hom φ) ≫ A₁.toOver.hom :=
            (Category.assoc _ _ _).symm
  · exact hsnd_eq

end BaseChangeIso

section AffineAbelianIso

variable {S : Scheme.{0}} (A : AbelianScheme S) {U V : S.affineOpens} (hVU : V.1 ≤ U.1)

/-- Canonical isomorphism `A_V ≅ (A_U)_{R'}` of abelian schemes over `Spec (.of Γ(S, V.1))`
for affine opens `V ≤ U`. -/
def affineAbelianIso : (A.baseChange V.2.fromSpec).toScheme ≅
    ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toScheme :=
  abelianBaseChangeIso A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianIso_hom_fst : (affineAbelianIso A hVU).hom ≫
    pullback.fst (A.baseChange U.2.fromSpec).toOver.hom (affineRestrictSpec U V hVU) =
    affineBaseChangeLift A hVU :=
  abelianBaseChangeIso_hom_fst A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianIso_hom_snd : (affineAbelianIso A hVU).hom ≫
    ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom =
    (A.baseChange V.2.fromSpec).toOver.hom :=
  abelianBaseChangeIso_hom_snd A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianIso_inv_snd : (affineAbelianIso A hVU).inv ≫
    (A.baseChange V.2.fromSpec).toOver.hom =
    ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom :=
  abelianBaseChangeIso_inv_snd A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianIso_zeroSection : (A.baseChange V.2.fromSpec).zeroSection ≫
    (affineAbelianIso A hVU).hom =
    ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).zeroSection :=
  abelianBaseChangeIso_zeroSection A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

/-- Product comparison `(A_V × A_V) ⟶ ((A_U)_{R'} × (A_U)_{R'})` induced by `affineAbelianIso`. -/
def affineAbelianProdHom : ((A.baseChange V.2.fromSpec).prod (A.baseChange V.2.fromSpec)).toScheme ⟶
    (((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).prod
      ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU))).toScheme :=
  abelianBaseChangeProdHom A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianProdHom_fst : affineAbelianProdHom A hVU ≫ pullback.fst
      ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom
      ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom =
    pullback.fst (A.baseChange V.2.fromSpec).toOver.hom (A.baseChange V.2.fromSpec).toOver.hom ≫
      (affineAbelianIso A hVU).hom :=
  abelianBaseChangeProdHom_fst A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianProdHom_snd : affineAbelianProdHom A hVU ≫ pullback.snd
      ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom
      ((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver.hom =
    pullback.snd (A.baseChange V.2.fromSpec).toOver.hom (A.baseChange V.2.fromSpec).toOver.hom ≫
      (affineAbelianIso A hVU).hom :=
  abelianBaseChangeProdHom_snd A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

lemma affineAbelianIso_hom_mul : affineAbelianProdHom A hVU ≫
      μ[((A.baseChange U.2.fromSpec).baseChange (affineRestrictSpec U V hVU)).toOver].left =
    μ[(A.baseChange V.2.fromSpec).toOver].left ≫ (affineAbelianIso A hVU).hom :=
  abelianBaseChangeIso_hom_mul A U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
    (affineRestrictSpec_fromSpec U V hVU) (affineBaseChangeLift A hVU)
    (affineBaseChangeLift_fst A hVU) (affineBaseChangeLift_snd A hVU)

end AffineAbelianIso

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
