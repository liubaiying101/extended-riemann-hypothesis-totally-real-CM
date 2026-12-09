module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrb
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Factor Maps, Generic Complex Point, and Finite Product Map of `Y_orb` / `Y_orb^μ` (`OrbitCover` 5)

Provides the `OfField` API for any `D : OrbitFieldData M 𝔫 c₀` plus both the generic-in-`T`
(`yOrb*`) and twisted `μ`-model (`yOrb*μ`) specializations:
1. `yOrbFactorOfField` (`π_j`), `yOrbToProdOfField` (`isFinite_yOrbToProdOfField`, `_π`);
2. `yOrbPtOfField : Spec ℂ ⟶ yOrbOfField M 𝔫 c₀ D`, with `yOrbPtOfField_toBase`,
   `yOrbPtOfField_factor`, `yOrbPtOfField_base`, `yOrbPtOfField_genericPoint`,
   `orbitBase_point_tau_genericPoint`;
3. `surjective_yOrbToBaseOfField` (hence `surjective_yOrbToBase` and `surjective_yOrbToBaseμ`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm New New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section YOrbPointOfField

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
  (D : OrbitFieldData M 𝔫 c₀)

/-- Component map `π_j : yOrbOfField M 𝔫 c₀ D ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left`. -/
def yOrbFactorOfField (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbOfField M 𝔫 c₀ D ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
  yOrbToBaseOfField M 𝔫 c₀ D ≫ ((orbitBaseClosure M 𝔫 c₀).proj j).left

/-- Combined map `yOrbOfField M 𝔫 c₀ D ⟶ ∏_j (M.C0_aug c_j).scheme` (over `Spec M.OGlob`). -/
def yOrbToProdOfField : yOrbOfField M 𝔫 c₀ D ⟶ (∏ᶜ orbitBaseTarget M 𝔫 c₀).left :=
  yOrbToBaseOfField M 𝔫 c₀ D ≫ (orbitBaseClosure M 𝔫 c₀).incl.left

theorem isFinite_yOrbToProdOfField : IsFinite (yOrbToProdOfField M 𝔫 c₀ D) := by
  have : IsFinite (yOrbToBaseOfField M 𝔫 c₀ D) := isFinite_yOrbToBaseOfField M 𝔫 c₀ D
  exact MorphismProperty.comp_mem @IsFinite _ _ inferInstance inferInstance

theorem yOrbToProdOfField_π (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbToProdOfField M 𝔫 c₀ D ≫ (Pi.π (orbitBaseTarget M 𝔫 c₀) j).left =
      yOrbFactorOfField M 𝔫 c₀ D j := by
  rw [yOrbToProdOfField, yOrbFactorOfField, Category.assoc, ← Over.comp_left]; rfl

/-- Generic complex point `Spec ℂ ⟶ yOrbOfField M 𝔫 c₀ D`. -/
def yOrbPtOfField : Spec (CommRingCat.of ℂ) ⟶ yOrbOfField M 𝔫 c₀ D :=
  letI : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  Spec.map (CommRingCat.ofHom D.evalC) ≫ (yOrbSrcOfField M 𝔫 c₀ D).toNormalization

theorem yOrbPtOfField_toBase :
    yOrbPtOfField M 𝔫 c₀ D ≫ yOrbToBaseOfField M 𝔫 c₀ D =
      ((orbitBaseClosure M 𝔫 c₀).point D.tau).left := by
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  rw [yOrbPtOfField, Category.assoc, Scheme.Hom.toNormalization_fromNormalization, yOrbSrcOfField]
  exact D.evalC_fromBase

theorem yOrbPtOfField_factor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbPtOfField M 𝔫 c₀ D ≫ yOrbFactorOfField M 𝔫 c₀ D j =
      ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).point (orbitElem M 𝔫 c₀ j.1 j.2 • D.tau)).left := by
  rw [yOrbFactorOfField, ← Category.assoc, yOrbPtOfField_toBase, ← Over.comp_left,
    ReducedClosure.point_comp_proj]; rfl

theorem yOrbPtOfField_base :
    yOrbPtOfField M 𝔫 c₀ D ≫ yOrbBaseOfField M 𝔫 c₀ D = Spec.map (CommRingCat.ofHom M.ιO) := by
  rw [yOrbBaseOfField, ← Category.assoc, yOrbPtOfField_toBase]
  exact Over.w ((orbitBaseClosure M 𝔫 c₀).point D.tau)

theorem orbitBase_point_tau_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    ((orbitBaseClosure M 𝔫 c₀).point D.tau).left specCPt =
      genericPoint (orbitBaseScheme M 𝔫 c₀) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  rw [← D.evalC_fromBase, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
    Subsingleton.elim ((Spec.map (CommRingCat.ofHom D.fromBase))
      ((Spec.map (CommRingCat.ofHom D.evalC)) specCPt))
      (IsLocalRing.closedPoint (orbitBaseScheme M 𝔫 c₀).functionField),
    Scheme.fromSpecStalk_closedPoint]

theorem yOrbPtOfField_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
    yOrbPtOfField M 𝔫 c₀ D specCPt = genericPoint (yOrbOfField M 𝔫 c₀ D) := by
  let : AlgebraicGeometry.IsIntegral (yOrbOfField M 𝔫 c₀ D) := isIntegral_yOrbOfField M 𝔫 c₀ D
  have : IsAffineHom (yOrbSrcOfField M 𝔫 c₀ D) := isAffineHom_yOrbSrcOfField M 𝔫 c₀ D
  have : IsDominant (yOrbSrcOfField M 𝔫 c₀ D).toNormalization := inferInstance
  rw [yOrbPtOfField, Scheme.Hom.comp_apply,
    Subsingleton.elim (Spec.map (CommRingCat.ofHom D.evalC) specCPt) (genericPoint _),
    genericPoint_map_of_isDominant]

theorem surjective_yOrbToBaseOfField : Function.Surjective (yOrbToBaseOfField M 𝔫 c₀ D) := by
  let : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
  have : IsFinite (yOrbToBaseOfField M 𝔫 c₀ D) := isFinite_yOrbToBaseOfField M 𝔫 c₀ D
  have hcl : IsClosed (Set.range (yOrbToBaseOfField M 𝔫 c₀ D)) :=
    (yOrbToBaseOfField M 𝔫 c₀ D).isClosedMap.isClosed_range
  have hη : genericPoint (orbitBaseScheme M 𝔫 c₀) ∈ Set.range (yOrbToBaseOfField M 𝔫 c₀ D) :=
    ⟨yOrbPtOfField M 𝔫 c₀ D specCPt, by
      rw [← Scheme.Hom.comp_apply, yOrbPtOfField_toBase, orbitBase_point_tau_genericPoint]⟩
  intro z
  exact hcl.closure_subset_iff.mpr (Set.singleton_subset_iff.mpr hη)
    ((genericPoint_spec (orbitBaseScheme M 𝔫 c₀)).specializes trivial).mem_closure

end YOrbPointOfField

section YOrbPoint

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-! ### Generic torsion family `T` (untwisted `K(U'_{c₀, T})`) -/

section UntwistedFam

variable (T : TorsFam P 𝔫)

/-- Component map `π_j : Y_orb(c₀, T) ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left`. -/
def yOrbFactor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrb M 𝔫 c₀ T ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
  yOrbFactorOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) j

/-- Combined map `Y_orb(c₀, T) ⟶ ∏_j (M.C0_aug c_j).scheme` (over `Spec M.OGlob`). -/
def yOrbToProd : yOrb M 𝔫 c₀ T ⟶ (∏ᶜ orbitBaseTarget M 𝔫 c₀).left :=
  yOrbToProdOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isFinite_yOrbToProd : IsFinite (yOrbToProd M 𝔫 c₀ T) :=
  isFinite_yOrbToProdOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbToProd_π (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbToProd M 𝔫 c₀ T ≫ (Pi.π (orbitBaseTarget M 𝔫 c₀) j).left = yOrbFactor M 𝔫 c₀ T j :=
  yOrbToProdOfField_π M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) j

/-- A generic parameter `τ₀` of `U'_{c₀, T}` (its complex point is dense). -/
def yOrbTau : HilbertHalfSpace F := (orbitFieldDataOfFam M 𝔫 c₀ T).tau

theorem orbitK1_point_yOrbTau_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    ((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left
        specCPt = genericPoint (orbitK1Scheme M 𝔫 c₀ T) := by
  let : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  have hd := (exists_generic_orbitK1Closure M 𝔫 c₀ T).choose_spec.2
  have h1 : closure (Set.range fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left specCPt) = Set.univ :=
    hd.closure_range
  have h_rng : Set.range (fun _ : Unit ↦
      ((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left specCPt) =
      {((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left specCPt} := by ext x; simp
  rw [h_rng] at h1
  exact ((genericPoint_spec (orbitK1Scheme M 𝔫 c₀ T)).eq
    (isGenericPoint_def.mpr (h1.trans Set.top_eq_univ.symm))).symm

/-- Evaluation embedding `K(U'_{c₀, T}) ↪ ℂ` at the generic parameter `yOrbTau`. -/
def yOrbFieldEval :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    (orbitK1Scheme M 𝔫 c₀ T).functionField ⟶ CommRingCat.of ℂ :=
  letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
  genericPtFieldMap ((orbitK1Closure M 𝔫 c₀ T).point (yOrbTau M 𝔫 c₀ T)).left
    (orbitK1_point_yOrbTau_genericPoint M 𝔫 c₀ T)

/-- Generic complex point `Spec ℂ ⟶ Y_orb(c₀, T)`. -/
def yOrbPt : Spec (CommRingCat.of ℂ) ⟶ yOrb M 𝔫 c₀ T :=
  yOrbPtOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbPt_toBase :
    yOrbPt M 𝔫 c₀ T ≫ yOrbToBase M 𝔫 c₀ T =
      ((orbitBaseClosure M 𝔫 c₀).point (yOrbTau M 𝔫 c₀ T)).left :=
  yOrbPtOfField_toBase M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbPt_factor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbPt M 𝔫 c₀ T ≫ yOrbFactor M 𝔫 c₀ T j =
      ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).point
        (orbitElem M 𝔫 c₀ j.1 j.2 • yOrbTau M 𝔫 c₀ T)).left :=
  yOrbPtOfField_factor M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) j

theorem yOrbPt_base :
    yOrbPt M 𝔫 c₀ T ≫ yOrbBase M 𝔫 c₀ T = Spec.map (CommRingCat.ofHom M.ιO) :=
  yOrbPtOfField_base M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem orbitBase_point_yOrbTau_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    ((orbitBaseClosure M 𝔫 c₀).point (yOrbTau M 𝔫 c₀ T)).left
        specCPt = genericPoint (orbitBaseScheme M 𝔫 c₀) :=
  orbitBase_point_tau_genericPoint M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbPt_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrb M 𝔫 c₀ T) := isIntegral_yOrb M 𝔫 c₀ T
    yOrbPt M 𝔫 c₀ T specCPt = genericPoint (yOrb M 𝔫 c₀ T) :=
  yOrbPtOfField_genericPoint M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem surjective_yOrbToBase : Function.Surjective (yOrbToBase M 𝔫 c₀ T) :=
  surjective_yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

end UntwistedFam

/-! ### Twisted `μ`-model per-orbit cover `Y_orb^μ(c₀) := Norm_{Z_{c₀}}(L^μ)` -/

/-- Component map `π_j : Y_orb^μ(c₀) ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left`. -/
abbrev yOrbFactorμ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbμ M 𝔫 c₀ ⟶ (M.C0_aug (orbitClass 𝔫 c₀ j.2)).scheme.left :=
  yOrbFactorOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) j

/-- Combined map `Y_orb^μ(c₀) ⟶ ∏_j (M.C0_aug c_j).scheme` (over `Spec M.OGlob`). -/
abbrev yOrbToProdμ : yOrbμ M 𝔫 c₀ ⟶ (∏ᶜ orbitBaseTarget M 𝔫 c₀).left :=
  yOrbToProdOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isFinite_yOrbToProdμ : IsFinite (yOrbToProdμ M 𝔫 c₀) :=
  isFinite_yOrbToProdOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbToProdμ_π (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbToProdμ M 𝔫 c₀ ≫ (Pi.π (orbitBaseTarget M 𝔫 c₀) j).left = yOrbFactorμ M 𝔫 c₀ j :=
  yOrbToProdOfField_π M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) j

/-- Generic parameter `τ₀` of `Y_orb^μ(c₀)`. -/
abbrev yOrbTauμ : HilbertHalfSpace F := orbitTwistedTau M 𝔫 c₀

/-- Generic complex point `Spec ℂ ⟶ Y_orb^μ(c₀)`. -/
abbrev yOrbPtμ : Spec (CommRingCat.of ℂ) ⟶ yOrbμ M 𝔫 c₀ :=
  yOrbPtOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbPtμ_toBase :
    yOrbPtμ M 𝔫 c₀ ≫ yOrbToBaseμ M 𝔫 c₀ =
      ((orbitBaseClosure M 𝔫 c₀).point (yOrbTauμ M 𝔫 c₀)).left :=
  yOrbPtOfField_toBase M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbPtμ_factor (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    yOrbPtμ M 𝔫 c₀ ≫ yOrbFactorμ M 𝔫 c₀ j =
      ((M.C0_aug (orbitClass 𝔫 c₀ j.2)).point
        (orbitElem M 𝔫 c₀ j.1 j.2 • yOrbTauμ M 𝔫 c₀)).left :=
  yOrbPtOfField_factor M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) j

theorem yOrbPtμ_base :
    yOrbPtμ M 𝔫 c₀ ≫ yOrbBaseμ M 𝔫 c₀ = Spec.map (CommRingCat.ofHom M.ιO) :=
  yOrbPtOfField_base M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem orbitBase_point_yOrbTauμ_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (orbitBaseScheme M 𝔫 c₀) := isIntegral_orbitBaseScheme M 𝔫 c₀
    ((orbitBaseClosure M 𝔫 c₀).point (yOrbTauμ M 𝔫 c₀)).left
        specCPt = genericPoint (orbitBaseScheme M 𝔫 c₀) :=
  orbitBase_point_tau_genericPoint M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbPtμ_genericPoint :
    letI : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) := isIntegral_yOrbμ M 𝔫 c₀
    yOrbPtμ M 𝔫 c₀ specCPt = genericPoint (yOrbμ M 𝔫 c₀) :=
  yOrbPtOfField_genericPoint M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem surjective_yOrbToBaseμ : Function.Surjective (yOrbToBaseμ M 𝔫 c₀) :=
  surjective_yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

end YOrbPoint

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
