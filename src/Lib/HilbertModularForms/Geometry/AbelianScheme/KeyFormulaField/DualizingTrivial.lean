module

public import Lib.AlgebraicGeometry.AbelianVariety.Projective
public import Lib.AlgebraicGeometry.AbelianVariety.Seesaw
public import Lib.AlgebraicGeometry.AbelianVariety.Square
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.AbelianTopCohomologyNonzero
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingSheafBase
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingTrivialBase
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjNoetherNorm
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjTopDualTwist
public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Smooth
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.DualizingDuality
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.MiracleFlatProj
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.ByContra
import TauCeti.AlgebraicGeometry.AbelianScheme.AbelianVariety
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Affine.Picard
import TauCeti.AlgebraicGeometry.LineBundle.Dual
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent
import TauCeti.AlgebraicGeometry.Scheme.ConstantOnClosed
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Triviality of the Relative Dualizing Sheaf on Abelian Varieties (`ω^! ≅ 𝒪_B`)

For an abelian variety `B` of dimension `g = n + 1 ≥ 1` over an algebraically closed field `L`
and a finite surjective `Spec L`-morphism `f : B.toScheme ⟶ ℙ^{n+1}_L` with `f_* 𝒪_B` finite locally
free, proves that the invertible sheaf `Ω := dualizingSheaf f (𝒪(-g-1))` is trivial:
`Nonempty (dualizingSheaf f (𝒪(-g-1)) ≅ 𝟙_ B.toScheme.Modules)`.

Consequently, `B` admits a natural `L`-linear duality equivalence
`(E ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Module.Dual L (Cohomology E (n + 1))`
for every coherent `𝒪_B`-module `E`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open CartesianMonoidalCategory Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.SymmetricAlgebra
open Lib.AlgebraicGeometry.AbelianVariety
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

/-- For an abelian variety `B` of dimension `g = n + 1 ≥ 1` over an algebraically closed field `L`
and a finite surjective `Spec L`-morphism `f : B.toScheme ⟶ ℙ^{n+1}_L` with `f_* 𝒪_B` finite locally
free, the relative dualizing sheaf `dualizingSheaf f (𝒪(-g-1))` is trivial: `ω^! ≅ 𝒪_B`. -/
theorem isIso_dualizingSheaf_unit {L : Type} [Field L] [IsAlgClosed L] (n : ℕ)
    {B : TauCeti.AlgebraicGeometry.AbelianVariety L}
    [SmoothOfRelativeDimension (n + 1) B.toOver.hom]
    (f : B.toScheme ⟶ projSpace L n) [f.IsOver (Spec (.of L))] [IsFinite f] [Surjective f]
    [(pushℰ f).IsLocallyFree] [(pushℰ f).IsFinitePresentation] :
    let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
    Nonempty (dualizingSheaf f ω ≅ 𝟙_ B.toScheme.Modules) := by
  intro ω
  have : Smooth (projSpace L n ↘ Spec (.of L)) := by
    have := smoothOfRelativeDimension_projToSpec L (Pi.basisFun L (Fin (n + 2)))
    infer_instance
  let Ω : InvertibleSheaf B.toScheme := ⟨dualizingSheaf f ω, isInvertible_dualizingSheaf f ω⟩
  have : B.toScheme.IsProjectiveOver L := isProjectiveOver_of_abelianVariety B
  have : GeometricallyIntegral (B.toScheme ↘ Spec (.of L)) := B.geometricallyIntegral
  have : IsProper (B.toScheme ↘ Spec (.of L)) := B.isProper
  have : IsLocallyNoetherian B.toScheme := LocallyOfFiniteType.isLocallyNoetherian B.toOver.hom
  have : IsIntegral B.toScheme := GeometricallyIntegral.isIntegral_of_subsingleton B.toOver.hom
  have : AlgebraicGeometry.IsReduced B.toScheme := inferInstance
  have : JacobsonSpace B.toScheme := LocallyOfFiniteType.jacobsonSpace B.toOver.hom
  have hinv_neg : LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk Ω) =
      LineBundleClass.mk Ω := by
    let α : B.toScheme ≅ B.toScheme :=
      { hom := ι[B.toOver].left
        inv := ι[B.toOver].left
        hom_inv_id := by
          rw [← Over.comp_left, GrpObj.inv_eq_inv (G := B.toOver), GrpObj.comp_inv,
            Category.comp_id, inv_inv, Over.id_left]
        inv_hom_id := by
          rw [← Over.comp_left, GrpObj.inv_eq_inv (G := B.toOver), GrpObj.comp_inv,
            Category.comp_id, inv_inv, Over.id_left] }
    exact pullback_dualizing_eq_of_iso n f α (Over.w ι[B.toOver])
  have hinv_trans : ∀ x : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver,
      LineBundleClass.pullback (TauCeti.leftTranslation x).hom.left (LineBundleClass.mk Ω) =
        LineBundleClass.mk Ω := fun x ↦ by
    let α : B.toScheme ≅ B.toScheme :=
      { hom := (TauCeti.leftTranslation x).hom.left
        inv := (TauCeti.leftTranslation x).inv.left
        hom_inv_id := by
          rw [← Over.comp_left, (TauCeti.leftTranslation x).hom_inv_id, Over.id_left]
        inv_hom_id := by
          rw [← Over.comp_left, (TauCeti.leftTranslation x).inv_hom_id, Over.id_left] }
    exact pullback_dualizing_eq_of_iso n f α (Over.w (TauCeti.leftTranslation x).hom)
  let BB := pullback B.toOver.hom B.toOver.hom
  let p₁ : BB ⟶ B.toScheme := pullback.fst B.toOver.hom B.toOver.hom
  let p₂ : BB ⟶ B.toScheme := pullback.snd B.toOver.hom B.toOver.hom
  let m : BB ⟶ B.toScheme := (μ[B.toOver]).left
  let ℒ : InvertibleSheaf BB :=
    ((InvertibleSheaf.pullback m).obj Ω).tensorProduct
      (((InvertibleSheaf.pullback p₁).obj Ω.dual).tensorProduct
        ((InvertibleSheaf.pullback p₂).obj Ω.dual))
  have hℒ_cl : LineBundleClass.mk ℒ =
      LineBundleClass.pullback m (LineBundleClass.mk Ω) *
        (LineBundleClass.pullback p₁ (LineBundleClass.mk Ω))⁻¹ *
        (LineBundleClass.pullback p₂ (LineBundleClass.mk Ω))⁻¹ := by
    rw [LineBundleClass.mk_tensorProduct, LineBundleClass.mk_tensorProduct,
      ← LineBundleClass.pullback_mk m Ω, ← LineBundleClass.pullback_mk p₁ Ω.dual,
      ← LineBundleClass.pullback_mk p₂ Ω.dual, ← LineBundleClass.inv_mk Ω,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_inv, mul_assoc]
  have h_unit_cl : ∀ (S : Scheme.{0}) (u : S ⟶ Spec (.of L)) (v : Spec (.of L) ⟶ B.toScheme),
      LineBundleClass.pullback (u ≫ v) (LineBundleClass.mk Ω) = 1 := fun S u v ↦ by
    have : Subsingleton (LineBundleClass (Spec (.of L))) := inferInstance
    rw [← LineBundleClass.pullback_comp, Subsingleton.elim (LineBundleClass.pullback v _) 1,
      LineBundleClass.pullback_one]
  have h_pt_triv : ∀ x : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver,
      let σ : B.toScheme ⟶ BB := (CartesianMonoidalCategory.lift (𝟙 B.toOver) (toUnit B.toOver ≫ x)).left
      LineBundleClass.pullback σ (LineBundleClass.mk ℒ) = 1 := by
    intro x σ
    have hmσ : σ ≫ m = (TauCeti.leftTranslation x).hom.left := by
      dsimp only [σ, m]
      rw [← Over.comp_left]
      change (𝟙 B.toOver * (toUnit B.toOver ≫ x)).left = _
      rw [TauCeti.leftTranslation_hom]
      congr 1
      exact _root_.mul_comm (𝟙 B.toOver) (toUnit B.toOver ≫ x)
    have hp₁σ : σ ≫ p₁ = 𝟙 B.toScheme := by dsimp only [σ, p₁]; simp
    have hp₂σ : σ ≫ p₂ = B.toOver.hom ≫ x.left := by
      dsimp only [σ]
      change (CartesianMonoidalCategory.lift (𝟙 B.toOver) (toUnit B.toOver ≫ x)).left ≫
        (CartesianMonoidalCategory.snd B.toOver B.toOver).left = _
      rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd, Over.comp_left]; rfl
    rw [hℒ_cl, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      hmσ, hp₁σ, hp₂σ, hinv_trans x, LineBundleClass.pullback_id,
      h_unit_cl B.toScheme B.toOver.hom x.left, inv_one, mul_inv_cancel, mul_one]
  have hclosed := isClosed_trivialFiberLocus ℒ
  have hfib : ∀ y : B.toScheme, LineBundleClass.pullback (p₂.fiberι y) (LineBundleClass.mk ℒ) = 1 := by
    let Z : Set B.toScheme :=
      {y : B.toScheme | LineBundleClass.pullback (p₂.fiberι y) (LineBundleClass.mk ℒ) = 1}
    by_contra hnot
    push Not at hnot
    obtain ⟨y₀, hy₀⟩ := hnot
    obtain ⟨y, hy_mem, hy_cl⟩ :=
      nonempty_inter_closedPoints ⟨y₀, hy₀⟩ hclosed.isOpen_compl.isLocallyClosed
    have hy_closed : IsClosed {y} := mem_closedPoints_iff.mp hy_cl
    let x_hom : Spec (.of L) ⟶ B.toScheme := pointOfClosedPoint B.toOver.hom y hy_closed
    have hx_comp : x_hom ≫ B.toOver.hom = 𝟙 _ := pointOfClosedPoint_comp B.toOver.hom y hy_closed
    let x : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver := Over.homMk x_hom hx_comp
    let σ : B.toScheme ⟶ BB := (CartesianMonoidalCategory.lift (𝟙 B.toOver) (toUnit B.toOver ≫ x)).left
    let φ_fib : p₂.fiber y ⟶ B.toScheme := p₂.fiberι y ≫ p₁
    have hfac : φ_fib ≫ σ = p₂.fiberι y := by
      apply pullback.hom_ext
      · rw [Category.assoc, show σ ≫ p₁ = 𝟙 B.toScheme by dsimp only [σ, p₁]; simp, Category.comp_id]
      · rw [Category.assoc, show σ ≫ p₂ = B.toOver.hom ≫ x_hom by
          dsimp only [σ]
          change (CartesianMonoidalCategory.lift (𝟙 B.toOver) (toUnit B.toOver ≫ x)).left ≫
            (CartesianMonoidalCategory.snd B.toOver B.toOver).left = _
          rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd, Over.comp_left]; rfl]
        calc (p₂.fiberι y ≫ p₁) ≫ B.toOver.hom ≫ x_hom
            = p₂.fiberι y ≫ (p₁ ≫ B.toOver.hom) ≫ x_hom := by simp [Category.assoc]
          _ = p₂.fiberι y ≫ (p₂ ≫ B.toOver.hom) ≫ x_hom := by
                rw [pullback.condition (f := B.toOver.hom) (g := B.toOver.hom)]
          _ = (p₂.fiberToSpecResidueField y ≫ B.toScheme.fromSpecResidueField y) ≫
                B.toOver.hom ≫ x_hom := by
                rw [← Category.assoc (p₂.fiberι y) (p₂ ≫ B.toOver.hom) x_hom,
                  ← Category.assoc (p₂.fiberι y) p₂ B.toOver.hom]
                exact congrArg (· ≫ B.toOver.hom ≫ x_hom)
                  (pullback.condition (f := p₂) (g := B.toScheme.fromSpecResidueField y))
          _ = p₂.fiberToSpecResidueField y ≫
                (B.toScheme.fromSpecResidueField y ≫ B.toOver.hom) ≫ x_hom := by
                simp [Category.assoc]
          _ = p₂.fiberToSpecResidueField y ≫
                (Spec.map (residueFieldIsoBase B.toOver.hom y hy_closed).inv ≫ x_hom) := by
                rw [SpecMap_residueFieldIsoBase_inv]
          _ = p₂.fiberToSpecResidueField y ≫ B.toScheme.fromSpecResidueField y := by
                dsimp only [x_hom, pointOfClosedPoint]
                rw [← Category.assoc (Spec.map (residueFieldIsoBase B.toOver.hom y hy_closed).inv),
                  ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]
          _ = p₂.fiberι y ≫ p₂ :=
                (pullback.condition (f := p₂) (g := B.toScheme.fromSpecResidueField y)).symm
    have hy_triv : y ∈ Z := by
      change LineBundleClass.pullback (p₂.fiberι y) (LineBundleClass.mk ℒ) = 1
      rw [← hfac, ← LineBundleClass.pullback_comp, h_pt_triv x, LineBundleClass.pullback_one]
    exact hy_mem hy_triv
  have hrigid : LineBundleClass.pullback
      (pullback.lift (B.toOver.hom ≫ B.zeroSection) (𝟙 B.toScheme)
        (by rw [Category.assoc, B.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]))
      (LineBundleClass.mk ℒ) = 1 := by
    let σ₀ : B.toScheme ⟶ BB :=
      (CartesianMonoidalCategory.lift (1 : B.toOver ⟶ B.toOver) (𝟙 B.toOver)).left
    have hσ₀_eq : pullback.lift (B.toOver.hom ≫ B.zeroSection) (𝟙 B.toScheme)
        (by rw [Category.assoc, B.zeroSection_comp_toOver_hom, Category.comp_id, Category.id_comp]) = σ₀ := by
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        dsimp only [σ₀]
        change _ = ((CartesianMonoidalCategory.lift (toUnit B.toOver ≫ η[B.toOver])
          (𝟙 B.toOver)) ≫ CartesianMonoidalCategory.fst B.toOver B.toOver).left
        rw [CartesianMonoidalCategory.lift_fst, Over.comp_left]; rfl
      · rw [pullback.lift_snd]
        dsimp only [σ₀]
        change _ = (CartesianMonoidalCategory.lift _ (𝟙 B.toOver) ≫
          CartesianMonoidalCategory.snd B.toOver B.toOver).left
        rw [CartesianMonoidalCategory.lift_snd, Over.id_left]
    have hm₀ : σ₀ ≫ m = 𝟙 B.toScheme := by
      dsimp only [σ₀, m]
      rw [← Over.comp_left]
      change ((1 : B.toOver ⟶ B.toOver) * 𝟙 B.toOver).left = _
      rw [_root_.one_mul, Over.id_left]
    have hp₁₀ : σ₀ ≫ p₁ = B.toOver.hom ≫ B.zeroSection := by rw [← hσ₀_eq, pullback.lift_fst]
    have hp₂₀ : σ₀ ≫ p₂ = 𝟙 B.toScheme := by rw [← hσ₀_eq, pullback.lift_snd]
    rw [hσ₀_eq, hℒ_cl, LineBundleClass.pullback_mul, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      hm₀, hp₁₀, hp₂₀, LineBundleClass.pullback_id, h_unit_cl B.toScheme B.toOver.hom B.zeroSection,
      inv_one, mul_one, mul_inv_cancel]
  have hℒ_one : LineBundleClass.mk ℒ = 1 :=
    seesaw_rigidified B.zeroSection B.zeroSection_comp_toOver_hom ℒ hfib hrigid
  let δ : B.toScheme ⟶ BB := (CartesianMonoidalCategory.lift (𝟙 B.toOver) ι[B.toOver]).left
  have hmδ : δ ≫ m = B.toOver.hom ≫ B.zeroSection := by
    dsimp only [δ, m]
    rw [← Over.comp_left]
    change (𝟙 B.toOver * ι[B.toOver]).left = _
    rw [GrpObj.inv_eq_inv (G := B.toOver), mul_inv_cancel]; rfl
  have hp₁δ : δ ≫ p₁ = 𝟙 B.toScheme := by dsimp only [δ, p₁]; simp
  have hp₂δ : δ ≫ p₂ = ι[B.toOver].left := by dsimp only [δ, p₂]; simp
  have hsq_inv : (LineBundleClass.mk Ω)⁻¹ * (LineBundleClass.mk Ω)⁻¹ = 1 := by
    have h1 := congrArg (LineBundleClass.pullback δ) hℒ_one
    rw [LineBundleClass.pullback_one, hℒ_cl, LineBundleClass.pullback_mul,
      LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_inv,
      LineBundleClass.pullback_comp, LineBundleClass.pullback_comp, LineBundleClass.pullback_comp,
      hmδ, hp₁δ, hp₂δ, h_unit_cl B.toScheme B.toOver.hom B.zeroSection,
      LineBundleClass.pullback_id, hinv_neg, one_mul] at h1
    exact h1
  have hΩ_inv_eq : (LineBundleClass.mk Ω)⁻¹ = LineBundleClass.mk Ω :=
    mul_left_cancel (by rw [hsq_inv, inv_mul_cancel])
  have hpos_top : 0 < Module.finrank L (Cohomology Ω.obj 0) := by
    have : SmoothOfRelativeDimension (n + 1) (AbelianScheme.ofAbelianVariety B).toOver.hom := by
      change SmoothOfRelativeDimension (n + 1) B.toOver.hom; infer_instance
    have hnt : Nontrivial (Cohomology (𝟙_ B.toScheme.Modules) (n + 1)) :=
      nontrivial_cohomology_top_abelian_field L (AbelianScheme.ofAbelianVariety B) (n + 1)
    have : Module.Finite L (Cohomology (𝟙_ B.toScheme.Modules) (n + 1)) :=
      moduleFinite_cohomology_top_of_finite_proj n f (𝟙_ B.toScheme.Modules)
    let b := Module.finBasis L (Cohomology (𝟙_ B.toScheme.Modules) (n + 1))
    obtain ⟨v, hv⟩ := exists_ne (0 : Cohomology (𝟙_ B.toScheme.Modules) (n + 1))
    have hnz : ∃ i, b.coord i v ≠ 0 := by
      by_contra h; push Not at h; exact hv (b.ext_elem fun i ↦ by simpa using h i)
    obtain ⟨i, hi⟩ := hnz
    have hnt_dual : Nontrivial (Module.Dual L (Cohomology (𝟙_ B.toScheme.Modules) (n + 1))) :=
      ⟨⟨b.coord i, 0, fun h0 ↦ hi (by simpa using LinearMap.congr_fun h0 v)⟩⟩
    let eD := (dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f (𝟙_ B.toScheme.Modules)).symm
    let e0 : (𝟙_ B.toScheme.Modules ⟶ Ω.obj) ≃ₗ[L] Cohomology Ω.obj 0 :=
      (unitHomEquivTopBaseLinear L B.toScheme Ω.obj).trans
        (cohomologyZeroBaseLinearEquiv L B.toScheme Ω.obj).symm
    exact (Module.finrank_pos_iff (R := L) (M := Cohomology Ω.obj 0)).mpr
      (eD.trans e0).symm.toEquiv.nontrivial
  have hpos_dual : 0 < Module.finrank L (Cohomology Ω.dual.obj 0) := by
    have heq : LineBundleClass.mk Ω.dual = LineBundleClass.mk Ω := by
      rw [← LineBundleClass.inv_mk]; exact hΩ_inv_eq
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp heq
    rw [(cohomologyBaseLinearEquivOfIso L e 0).finrank_eq]
    exact hpos_top
  have hΩ1 : LineBundleClass.mk Ω = 1 :=
    (isIso_trivial_iff_finrank_pos (L := L) B.toScheme Ω).mpr ⟨hpos_top, hpos_dual⟩
  exact LineBundleClass.mk_eq_one_iff.mp hΩ1

/-- For any abelian variety `B` of dimension `g = n + 1 ≥ 1` over an algebraically closed field `L`,
`B` admits a natural `L`-linear duality `(E ⟶ 𝒪_B) ≃ₗ[L] (H^{n+1}(B, E))^*` for every coherent
`𝒪_B`-module `E`. -/
theorem exists_unitTopDualEquiv_of_abelianVariety {L : Type} [Field L] [IsAlgClosed L] (n : ℕ)
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    [SmoothOfRelativeDimension (n + 1) B.toOver.hom] :
    ∃ (iso : ∀ (E : B.toScheme.Modules) [E.IsQuasicoherent] [E.IsFiniteType],
        (E ⟶ 𝟙_ B.toScheme.Modules) ≃ₗ[L] Module.Dual L (Cohomology E (n + 1))),
      ∀ {E₁ E₂ : B.toScheme.Modules} [E₁.IsQuasicoherent] [E₁.IsFiniteType]
        [E₂.IsQuasicoherent] [E₂.IsFiniteType] (u : E₁ ⟶ E₂) (θ : E₂ ⟶ 𝟙_ B.toScheme.Modules),
        iso E₁ (u ≫ θ) = (iso E₂ θ).comp (cohomologyMapBaseLinear L B.toScheme u (n + 1)) := by
  obtain ⟨M, hM, _⟩ := exists_isAmple_symm_of_abelianVariety B
  obtain ⟨a, ha, f, hf_over, hf_fin, hf_surj, _⟩ :=
    exists_finite_surjective_proj_of_isAmple B M hM
  generalize hdim_v : Module.finrank L B.TangentSpace = d at f hf_over hf_fin hf_surj
  have hd : d = n + 1 := by
    have hkd : (d : WithBot ℕ∞) = (n + 1 : ℕ) := hdim_v ▸ B.finrank_tangentSpace_eq_dim.trans (by
      rw [B.dim_def, topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := n + 1) B.toOver.hom])
    exact_mod_cast hkd
  subst hd
  have : f.IsOver (Spec (.of L)) := hf_over
  have hflf : Scheme.Modules.isFiniteLocallyFree (projSpace L n) (pushℰ f) :=
    isFiniteLocallyFree_pushforward_of_isFinite_of_surjective B f hf_over
      (𝟙_ B.toScheme.Modules) ⟨inferInstance, inferInstance⟩
  have : (pushℰ f).IsLocallyFree := hflf.1
  have : (pushℰ f).IsFinitePresentation := hflf.2
  let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
  obtain ⟨eΩ⟩ := isIso_dualizingSheaf_unit n f
  refine ⟨fun E _ _ ↦
    { toFun φ := dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f E (φ ≫ eΩ.inv)
      invFun α := (dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f E).symm α ≫ eΩ.hom
      map_add' φ₁ φ₂ := by rw [Preadditive.add_comp, map_add]
      map_smul' r φ := by rw [RingHom.id_apply, baseHom_comp_right_smul, _root_.map_smul]
      left_inv φ := by
        dsimp only
        rw [LinearEquiv.symm_apply_apply, Category.assoc, eΩ.inv_hom_id, Category.comp_id]
      right_inv α := by
        dsimp only
        rw [Category.assoc, eΩ.hom_inv_id, Category.comp_id, LinearEquiv.apply_symm_apply] },
    fun {E₁ E₂} _ _ _ _ u θ ↦ ?_⟩
  change dualizingTopDualEquiv L n rfl HEq.rfl ω HEq.rfl f E₁ ((u ≫ θ) ≫ eΩ.inv) = _
  rw [Category.assoc, dualizingTopDualEquiv_naturality]
  rfl

/-- For any abelian variety `B` of dimension `g = n + 1 ≥ 1` over an algebraically closed field `L`
and any coherent `𝒪_B`-module `E`, `H^{n+1}(B, E)` is finite-dimensional over `L`. -/
theorem finite_cohomology_top_of_abelianVariety {L : Type} [Field L] [IsAlgClosed L] (n : ℕ)
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L)
    [SmoothOfRelativeDimension (n + 1) B.toOver.hom]
    (E : B.toScheme.Modules) [E.IsQuasicoherent] [E.IsFiniteType] :
    Module.Finite L (Cohomology E (n + 1)) := by
  obtain ⟨M, hM, _⟩ := exists_isAmple_symm_of_abelianVariety B
  obtain ⟨_, _, f, hf_over, hf_fin, _, _⟩ := exists_finite_surjective_proj_of_isAmple B M hM
  generalize hdim_v : Module.finrank L B.TangentSpace = d at f hf_over hf_fin
  have hd : d = n + 1 := by
    have hkd : (d : WithBot ℕ∞) = (n + 1 : ℕ) := hdim_v ▸ B.finrank_tangentSpace_eq_dim.trans (by
      rw [B.dim_def, topologicalKrullDim_eq_of_smoothOfRelativeDimension (n := n + 1) B.toOver.hom])
    exact_mod_cast hkd
  subst hd
  have : f.IsOver (Spec (.of L)) := hf_over
  exact moduleFinite_cohomology_top_of_finite_proj n f E

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
