module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.RMConcreteFamilyGoodArc
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionCover.ComplexArc
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionTransfer.ArcAt
import Lib.AlgebraicGeometry.AbelianVariety.MulByDegree
import Lib.AlgebraicGeometry.AbelianVariety.RegularFactorial
import Lib.HilbertModularForms.Geometry.Engine.Compactification.GoodReduction.ModelMetric
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Per-Factor Arc Lemmas for Orbit Good-Reduction Propagation

Fix a concrete RM family `X` with augmented level closure `C_aug`, a reduced scheme `Y` with a
complex point `η`, a morphism `g : Y ⟶ C_aug.scheme.left` with `η ≫ g = (C_aug.point τ).left`, and
a complete-DVR arc `a : SchemeComplexArc η y₀`.

1. `specializes_of_isDominant`: if `η` is dense and `g` dominant, `g ∘ η` specializes to every
   point (moving the base point of `X` to `τ`);
2. `rmArcGoodReduction_of_mem_U_ab'`: a generic arc centred in `X.U_ab` has abelian good
   reduction (the pulled-back abelian scheme);
3. `hasMultiplicativeNorm_of_mem_rmAugOpenAbelianLocus`: if `g y₀` lies in the augmented open
   abelian locus, then `rmLattice P τ` has the multiplicative-norm property for `a.v`;
4. `mem_rmAugOpenAbelianLocus_of_hasGoodReduction`: conversely, theta good reduction at `τ` for
   `a.v` forces `g y₀` into the augmented open abelian locus (`RMGoodReductionArcProp X`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.ThetaTori New.Variety
open TauCeti.AlgebraicGeometry
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] CategoryTheory.Functor.grpObjObj

/-- If `η` is a dense complex point of `Y` and `g : Y ⟶ Z` is dominant, then `g ∘ η` specializes
to every point of `Z`. -/
theorem specializes_of_isDominant {Y Z : Scheme.{0}} {η : Spec (CommRingCat.of ℂ) ⟶ Y}
    (hη : IsDenseFamily (fun _ : Unit ↦ η)) (g : Y ⟶ Z) [IsDominant g] (z : Z) :
    (η ≫ g) (IsLocalRing.closedPoint ℂ) ⤳ z := by
  rw [specializes_iff_mem_closure]
  have hsub : Set.range g ⊆ closure {(η ≫ g) (IsLocalRing.closedPoint ℂ)} := by
    rintro _ ⟨y, rfl⟩
    have hy : η (IsLocalRing.closedPoint ℂ) ⤳ y := by
      simpa [Set.range_const, ← specializes_iff_mem_closure] using hη y
    rw [← specializes_iff_mem_closure]
    exact hy.map g.continuous
  have hz : z ∈ closure (Set.range g) := by
    rw [g.denseRange.closure_range]
    exact Set.mem_univ z
  exact closure_minimal hsub isClosed_closure hz

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- A generic arc centred in `X.U_ab` has abelian good reduction (copy of the private
`rmArcGoodReduction_of_mem_U_ab` of `CuspCharts/HigherLevelJoinCuspLift.lean`). -/
theorem rmArcGoodReduction_of_mem_U_ab' (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {z₀ : C.scheme.left} (hz₀ : z₀ ∈ X.U_ab) (γ : RMGenericArc X z₀) :
    RMArcGoodReduction γ := by
  have h_mem (x : Spec (.of γ.V)) : γ.arc x ∈ Set.range X.U_ab.ι := by
    rw [X.U_ab.range_ι]
    exact ((IsLocalRing.specializes_closedPoint x).map γ.arc.continuous).mem_open X.U_ab.isOpen
      (γ.arc_closed.symm ▸ hz₀)
  let u : Spec (.of γ.V) ⟶ X.U_ab.toScheme :=
    IsOpenImmersion.lift X.U_ab.ι γ.arc (by rintro _ ⟨x, rfl⟩; exact h_mem x)
  have hu : u ≫ X.U_ab.ι = γ.arc := IsOpenImmersion.lift_fac _ _ _
  have hcomp : Spec.algebraMap γ.V γ.E ≫ u = γ.genPoint := (cancel_mono X.U_ab.ι).1 (by
    rw [Category.assoc, hu]; exact (RMGenericArc.genPoint_comp_ι γ).symm)
  let 𝒜 := X.abelianScheme.baseChange u
  refine ⟨γ.V, inferInstance, inferInstance, inferInstance, inferInstance, Algebra.id γ.V,
    inferInstance, inferInstance, inferInstance, γ.E, inferInstance, inferInstance, inferInstance,
    Algebra.id γ.E, inferInstance, inferInstance, inferInstance, 𝒜, ⟨?_⟩⟩
  let _ : GrpObj X.A_U := X.abelianScheme.grpObj
  let G0 : Grp (Over X.U_ab.toScheme) := Grp.mk X.A_U
  let g₁ := (Functor.mapGrpCompIso.symm ≪≫
    Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hcomp)).app G0
  have hid : Spec.algebraMap γ.E γ.E ≫ γ.genPoint = γ.genPoint := by
    change Spec.map (𝟙 _) ≫ γ.genPoint = γ.genPoint; rw [Spec.map_id, Category.id_comp]
  let g₂ := (Functor.mapGrpCompIso.symm ≪≫
    Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq hid)).app G0
  let g := g₁ ≪≫ g₂.symm
  let e_raw : (𝒜.baseChange (Spec.algebraMap γ.V γ.E)).toOver ≅
      (Over.pullback (Spec.algebraMap γ.E γ.E)).obj γ.abelianVariety.toOver :=
    (Grp.forget _).mapIso g
  have _ : IsMonHom e_raw.hom := g.hom.hom.isMonHom_hom
  let e_eq0 : (γ.abelianVariety.baseChange γ.E).toOver ≅
      (Over.pullback (Spec.algebraMap γ.E γ.E)).obj γ.abelianVariety.toOver :=
    eqToIso (γ.abelianVariety.baseChange_toOver γ.E)
  have _ : IsMonHom e_eq0.hom :=
    ⟨γ.abelianVariety.baseChange_one γ.E, γ.abelianVariety.baseChange_mul γ.E⟩
  have hmon : IsMonHom (e_raw ≪≫ e_eq0.symm).hom := by
    change IsMonHom (e_raw.hom ≫ e_eq0.inv); infer_instance
  exact @AbelianScheme.isoMk _ _ _ (e_raw ≪≫ e_eq0.symm) hmon

/-- `(C_aug.point τ).left ≫ rmAugProj1 = (C.point τ).left` at the level of schemes. -/
lemma rmAugPoint_left_comp_proj1 (C_aug : RMAugLevelClosure C C0) (τ : HilbertHalfSpace F) :
    (C_aug.point τ).left ≫ (rmAugProj1 C_aug).left = (C.point τ).left :=
  congrArg CommaMorphism.left (rmAugProj1_comp_point C_aug τ)

/-- Good factor: if the centre `g y₀` of the arc lies in the augmented open abelian locus and
`(C.point τ)` specializes to every `C.point τ'`, then `rmLattice P τ` has the multiplicative-norm
property for the arc valuation `a.v`. -/
theorem hasMultiplicativeNorm_of_mem_rmAugOpenAbelianLocus
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (C_aug : RMAugLevelClosure C C0)
    {Y : Scheme.{0}} {η : Spec (CommRingCat.of ℂ) ⟶ Y} {y₀ : Y} (a : SchemeComplexArc η y₀)
    (g : Y ⟶ C_aug.scheme.left) (τ : HilbertHalfSpace F) (hg : η ≫ g = (C_aug.point τ).left)
    (hgen : ∀ τ' : HilbertHalfSpace F,
      (C.point τ).left (IsLocalRing.closedPoint ℂ) ⤳ (C.point τ').left (IsLocalRing.closedPoint ℂ))
    (hab : g y₀ ∈ rmAugOpenAbelianLocus X C_aug) :
    HasMultiplicativeNorm a.v (rmLattice P τ) := by
  have h1 (τ' : HilbertHalfSpace F) :
      X.ηU τ (IsLocalRing.closedPoint ℂ) ⤳ X.ηU τ' (IsLocalRing.closedPoint ℂ) :=
    X.U_ab.ι.isOpenEmbedding.isInducing.specializes_iff.mp (by
      change (X.ηU τ ≫ X.U_ab.ι) (IsLocalRing.closedPoint ℂ) ⤳
        (X.ηU τ' ≫ X.U_ab.ι) (IsLocalRing.closedPoint ℂ)
      rw [X.ηU_eq, X.ηU_eq]
      exact hgen τ')
  have h2 : IsDenseFamily (fun _ : Unit ↦ X.ηU τ) :=
    X.τ₀_dense.of_specializes fun _ ↦ ⟨(), h1 X.τ₀⟩
  let X' := rmConcreteFamilyAt X τ h1 h2
  let g₁ : Y ⟶ C.scheme.left := g ≫ (rmAugProj1 C_aug).left
  have hg₁ : η ≫ g₁ = (C.point X'.τ₀).left := by
    change η ≫ g ≫ (rmAugProj1 C_aug).left = (C.point τ).left
    rw [← Category.assoc, hg, rmAugPoint_left_comp_proj1]
  let arc := a.toRMGenericArc X' g₁ hg₁
  have hz : g₁ y₀ ∈ X'.U_ab := hab
  have hgr := rmArcGoodReduction_of_mem_U_ab' X' hz arc
  exact hasMultiplicativeNorm_of_rmArcGoodReduction X' arc hgr
    (fun _ _ _ _ _ _ ↦
      Lib.AlgebraicGeometry.AbelianVariety.uniqueFactorizationMonoid_of_isRegularLocalRing)
    (fun k _ B ↦ Lib.AlgebraicGeometry.AbelianVariety.mulByDegree k B)

/-- Target factor: theta good reduction at `τ` for the arc valuation `a.v` (with
`a.v |RMLevelIndex P e (r * r * n)| = 1`) forces the centre `g y₀` into the augmented open abelian
locus, by the good-reduction-arc property of `X`. -/
theorem mem_rmAugOpenAbelianLocus_of_hasGoodReduction
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) (hX : RMGoodReductionArcProp X)
    (C_aug : RMAugLevelClosure C C0)
    {Y : Scheme.{0}} {η : Spec (CommRingCat.of ℂ) ⟶ Y} {y₀ : Y} (a : SchemeComplexArc η y₀)
    (g : Y ⟶ C_aug.scheme.left) (τ : HilbertHalfSpace F) (hg : η ≫ g = (C_aug.point τ).left)
    (hgr : HasGoodReduction (L := rmLattice P τ) (rmAutomorphyForm e (r * r * n) τ)
      (rmMultiplier e (r * r * n) τ) a.v r)
    (hT : a.v (Nat.card (RMLevelIndex P e (r * r * n))) = 1) :
    g y₀ ∈ rmAugOpenAbelianLocus X C_aug := by
  let α : Spec (CommRingCat.of a.v.valuationSubring) ⟶ C.scheme.left :=
    a.valArc ≫ g ≫ (rmAugProj1 C_aug).left
  have hα : specMap a.v.valuationSubring.subtype ≫ α = (C.point τ).left := by
    change specMap a.v.valuationSubring.subtype ≫ a.valArc ≫ g ≫ (rmAugProj1 C_aug).left = _
    rw [← Category.assoc, a.specMap_comp_valArc, ← Category.assoc, hg,
      rmAugPoint_left_comp_proj1]
  have hlands := hX τ hgr hT α hα
  have hpt := landsIn_iff_mem.mp hlands
  have hcl : α (IsLocalRing.closedPoint a.v.valuationSubring) =
      (rmAugProj1 C_aug).left (g y₀) := by
    change (rmAugProj1 C_aug).left (g (a.valArc (IsLocalRing.closedPoint _))) = _
    rw [a.valArc_closed]
  rw [hcl] at hpt
  exact hpt

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
