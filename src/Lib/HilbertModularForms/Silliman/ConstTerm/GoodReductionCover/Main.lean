module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonGlobalSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionCover.FactorArc
public import Lib.HilbertModularForms.Silliman.ConstTerm.GoodReductionCover.LatticeTransfer
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.AuxSetup
import Lib.RingTheory.Jacobson.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.TypeStar

/-!
# Propagation of Good Reduction Across All Factors of an Orbit Cover (`W = ∅`)

Abstract setting (independent of the concrete orbit cover): `M : S7CommonGlobalModels P p m_aux hpm`,
a reduced scheme `Y` locally of finite type over `Spec M.OGlob` with a dense complex point `ηY`, an
index type `J`, classes `c : J → NarrowClassGroup F`, matrices `γ j ∈ GL₂⁺(F)`, a base point `τ₁`,
and dominant morphisms `π j : Y ⟶ (M.C_aug (c j)).scheme.left` with
`ηY ≫ π j = ((M.C_aug (c j)).point (γ j • τ₁)).left`. Write `ρ j := π j ≫ rmAugProjNull`.

`forall_not_mem_cuspLocus_of_exists`: if `ρ j₁ y ∉ rmAugCuspLocus (M.C0_aug (c j₁))` for one `j₁`,
then `ρ j₀ y ∉ rmAugCuspLocus (M.C0_aug (c j₀))` for every `j₀`.

Proof sketch: a violating `y` may be taken closed (Jacobson). Through it runs a complete-DVR arc
with valuation `v` (`exists_schemeComplexArc_of_isClosed`). At factor `j₁`, `M.hA3` puts `π j₁ y` in
the open abelian locus, so `rmLattice (P.t (c j₁)) (γ j₁ • τ₁)` has the multiplicative-norm
property for `v`. Two-polarization Möbius transfer along `γ j₁ (γ j₀)⁻¹` gives theta good
reduction at `γ j₀ • τ₁` for `(P.t (c j₀), M.e (c j₀), M.r (c j₀))`. At factor `j₀`,
`M.hX (c j₀)` puts `π j₀ y` in the open abelian locus, which avoids the cusp locus.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New
open scoped NNReal nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **`W = ∅`.** Along an abstract orbit cover `Y` with dominant factor maps
`π j : Y ⟶ (M.C_aug (c j)).scheme.left` at the complex points `γ j • τ₁`, if one factor of `y`
avoids its cusp locus then every factor of `y` avoids its cusp locus. -/
theorem forall_not_mem_cuspLocus_of_exists (M : S7CommonGlobalModels P p m_aux hpm)
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (CommRingCat.of M.OGlob)) [LocallyOfFiniteType sY]
    [IsReduced Y] {ηY : Spec (CommRingCat.of ℂ) ⟶ Y} (hηY : IsDenseFamily (fun _ : Unit ↦ ηY))
    {J : Type*} (c : J → NarrowClassGroup F) (γ : J → GL (Fin 2) F)
    (hγ : ∀ j, γ j ∈ GL2Plus F) (τ₁ : HilbertHalfSpace F)
    (π : ∀ j, Y ⟶ (M.C_aug (c j)).scheme.left)
    (hπ : ∀ j, ηY ≫ π j = ((M.C_aug (c j)).point (γ j • τ₁)).left)
    (hdom : ∀ j, IsDominant (π j))
    (y : Y) (j₁ : J)
    (h₁ : (rmAugProjNull (M.C_aug (c j₁))).left (π j₁ y) ∉ rmAugCuspLocus (M.C0_aug (c j₁)))
    (j₀ : J) :
    (rmAugProjNull (M.C_aug (c j₀))).left (π j₀ y) ∉ rmAugCuspLocus (M.C0_aug (c j₀)) := by
  intro h₀
  have hftZ : @Algebra.FiniteType ℤ M.OGlob _ _ (Ring.toIntAlgebra M.OGlob) :=
    Lib.HilbertModularForms.Geometry.Engine.BaseChange.finiteType_int_cycAway_ringInt _ _
  have : IsNoetherianRing M.OGlob := M.isNoetherianRing_OGlob
  have : Countable M.OGlob := M.countable_OGlob
  -- Step 1: reduce to a closed point.
  let Z : Set Y :=
    (fun y ↦ (rmAugProjNull (M.C_aug (c j₁))).left (π j₁ y)) ⁻¹'
        (rmAugCuspLocus (M.C0_aug (c j₁)))ᶜ ∩
      (fun y ↦ (rmAugProjNull (M.C_aug (c j₀))).left (π j₀ y)) ⁻¹'
        rmAugCuspLocus (M.C0_aug (c j₀))
  have hZ : IsLocallyClosed Z := by
    refine IsLocallyClosed.inter (IsOpen.isLocallyClosed ?_) (IsClosed.isLocallyClosed ?_)
    · exact (isClosed_rmAugCuspLocus _).isOpen_compl.preimage
        ((π j₁ ≫ (rmAugProjNull (M.C_aug (c j₁))).left).continuous)
    · exact (isClosed_rmAugCuspLocus _).preimage
        ((π j₀ ≫ (rmAugProjNull (M.C_aug (c j₀))).left).continuous)
  obtain ⟨y₀, ⟨hy₀₁, hy₀₀⟩, hy₀_cl⟩ :=
    @Lib.RingTheory.Jacobson.exists_isClosed_singleton_mem_of_locallyClosed _ _ _ hftZ sY _ _ hZ
      ⟨y, h₁, h₀⟩
  -- Step 2: a complete-DVR arc through `y₀`.
  obtain ⟨a⟩ := @exists_schemeComplexArc_of_isClosed _ _ _ _ hftZ _ sY _ _
    ⟨inferInstance, hηY⟩ _ hy₀_cl
  let f : M.OGlob →+* a.v.valuationSubring := (a.baseHom sY).hom
  -- Step 3: factor `j₁` has good reduction.
  have hab₁ : π j₁ y₀ ∈ rmAugOpenAbelianLocus (M.X (c j₁)) (M.C_aug (c j₁)) := by
    by_contra hn
    exact hy₀₁ (M.hA3 (c j₁) _ hn)
  have : IsDominant (rmAugProj1 (M.C_aug (c j₁))).left := isDominant_rmAugProj1 _
  have : IsDominant (π j₁) := hdom j₁
  have hgen (τ' : HilbertHalfSpace F) :
      ((M.C (c j₁)).point (γ j₁ • τ₁)).left (IsLocalRing.closedPoint ℂ) ⤳
        ((M.C (c j₁)).point τ').left (IsLocalRing.closedPoint ℂ) := by
    have h := specializes_of_isDominant hηY (π j₁ ≫ (rmAugProj1 (M.C_aug (c j₁))).left)
      (((M.C (c j₁)).point τ').left (IsLocalRing.closedPoint ℂ))
    rwa [← Category.assoc, hπ j₁, rmAugPoint_left_comp_proj1] at h
  have hN := hasMultiplicativeNorm_of_mem_rmAugOpenAbelianLocus (M.X (c j₁)) (M.C_aug (c j₁)) a
    (π j₁) (γ j₁ • τ₁) (hπ j₁) hgen hab₁
  -- Step 4: Möbius transfer from `γ j₁ • τ₁` to `γ j₀ • τ₁`.
  have hγ' : γ j₁ * (γ j₀)⁻¹ ∈ GL2Plus F := (GL2Plus F).mul_mem (hγ j₁) ((GL2Plus F).inv_mem (hγ j₀))
  have hτ : (γ j₁ * (γ j₀)⁻¹) • (γ j₀ • τ₁) = γ j₁ • τ₁ := by
    rw [← mul_smul, inv_mul_cancel_right]
  rw [← hτ] at hN
  have hr1₀ : 1 < M.r (c j₀) := by have := M.hr3 (c j₀); omega
  have hgr₀ := rmHasGoodReduction_of_moebius₂ (P.t (c j₀)) (P.t (c j₁)) (M.he (c j₀)) odd_one
    (M.hr (c j₀)) hr1₀ hγ' (γ j₀ • τ₁) f (M.isUnit_card_base (c j₀)) hN
  -- Step 5: factor `j₀` has good reduction, hence avoids the cusp locus.
  have hab₀ := mem_rmAugOpenAbelianLocus_of_hasGoodReduction (M.X (c j₀)) (M.hX (c j₀))
    (M.C_aug (c j₀)) a (π j₀) (γ j₀ • τ₁) (hπ j₀) hgr₀
    (val_natCast_eq_one_of_isUnit f (M.isUnit_card_base (c j₀)))
  exact rmAugOpenAbelianLocus_le_preimage_cuspLocusCompl (M.X (c j₀)) (M.C_aug (c j₀)) hab₀ hy₀₀

/-- **`W = ∅`, dichotomy form.** For every `y : Y`, either every factor `ρ j y` lies in its cusp
locus, or none does. -/
theorem forall_mem_cuspLocus_or_forall_not_mem (M : S7CommonGlobalModels P p m_aux hpm)
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (CommRingCat.of M.OGlob)) [LocallyOfFiniteType sY]
    [IsReduced Y] {ηY : Spec (CommRingCat.of ℂ) ⟶ Y} (hηY : IsDenseFamily (fun _ : Unit ↦ ηY))
    {J : Type*} (c : J → NarrowClassGroup F) (γ : J → GL (Fin 2) F)
    (hγ : ∀ j, γ j ∈ GL2Plus F) (τ₁ : HilbertHalfSpace F)
    (π : ∀ j, Y ⟶ (M.C_aug (c j)).scheme.left)
    (hπ : ∀ j, ηY ≫ π j = ((M.C_aug (c j)).point (γ j • τ₁)).left)
    (hdom : ∀ j, IsDominant (π j)) (y : Y) :
    (∀ j, (rmAugProjNull (M.C_aug (c j))).left (π j y) ∈ rmAugCuspLocus (M.C0_aug (c j))) ∨
      (∀ j, (rmAugProjNull (M.C_aug (c j))).left (π j y) ∉ rmAugCuspLocus (M.C0_aug (c j))) := by
  by_cases h : ∃ j₁, (rmAugProjNull (M.C_aug (c j₁))).left (π j₁ y) ∉
      rmAugCuspLocus (M.C0_aug (c j₁))
  · obtain ⟨j₁, h₁⟩ := h
    exact Or.inr fun j₀ ↦ forall_not_mem_cuspLocus_of_exists M sY hηY c γ hγ τ₁ π hπ hdom y j₁ h₁ j₀
  · exact Or.inl fun j ↦ not_not.mp fun hj ↦ h ⟨j, hj⟩

/-- Variant of `forall_not_mem_cuspLocus_of_exists` for factor maps `ρ j` into the augmented null
closures `(M.C0_aug (c j)).scheme.left` which lift to dominant maps `π j` into the augmented level
closures. -/
theorem forall_not_mem_cuspLocus_of_exists_of_lift (M : S7CommonGlobalModels P p m_aux hpm)
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (CommRingCat.of M.OGlob)) [LocallyOfFiniteType sY]
    [IsReduced Y] {ηY : Spec (CommRingCat.of ℂ) ⟶ Y} (hηY : IsDenseFamily (fun _ : Unit ↦ ηY))
    {J : Type*} (c : J → NarrowClassGroup F) (γ : J → GL (Fin 2) F)
    (hγ : ∀ j, γ j ∈ GL2Plus F) (τ₁ : HilbertHalfSpace F)
    (ρ : ∀ j, Y ⟶ (M.C0_aug (c j)).scheme.left)
    (π : ∀ j, Y ⟶ (M.C_aug (c j)).scheme.left)
    (hπρ : ∀ j, π j ≫ (rmAugProjNull (M.C_aug (c j))).left = ρ j)
    (hπ : ∀ j, ηY ≫ π j = ((M.C_aug (c j)).point (γ j • τ₁)).left)
    (hdom : ∀ j, IsDominant (π j))
    (y : Y) (j₁ : J) (h₁ : ρ j₁ y ∉ rmAugCuspLocus (M.C0_aug (c j₁))) (j₀ : J) :
    ρ j₀ y ∉ rmAugCuspLocus (M.C0_aug (c j₀)) := by
  rw [← hπρ j₀, Scheme.Hom.comp_apply]
  rw [← hπρ j₁, Scheme.Hom.comp_apply] at h₁
  exact forall_not_mem_cuspLocus_of_exists M sY hηY c γ hγ τ₁ π hπ hdom y j₁ h₁ j₀

/-- Descent of the `W = ∅` property along a surjective morphism `q : Y' ⟶ Y`. -/
theorem forall_not_mem_of_surjective {Y Y' : Scheme.{0}} (q : Y' ⟶ Y) (hq : Function.Surjective q)
    {J : Type*} {T : J → Scheme.{0}} (ρ : ∀ j, Y ⟶ T j) (S : ∀ j, Set (T j))
    (h : ∀ (y' : Y') (j₁ : J), (q ≫ ρ j₁) y' ∉ S j₁ → ∀ j₀, (q ≫ ρ j₀) y' ∉ S j₀)
    (y : Y) (j₁ : J) (h₁ : ρ j₁ y ∉ S j₁) (j₀ : J) : ρ j₀ y ∉ S j₀ := by
  obtain ⟨y', rfl⟩ := hq y
  have := h y' j₁ (by rwa [Scheme.Hom.comp_apply]) j₀
  rwa [Scheme.Hom.comp_apply] at this

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
