module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.YOrbOfField
import Mathlib.Tactic.HaveI

/-!
# Per-Orbit Normal Covers `yOrb` (Untwisted `T`) and `yOrbμ` (Twisted `L^μ`)

Instantiates `YOrbOfField` for:
1. Any torsion family `T` (`yOrb M 𝔫 c₀ T := yOrbOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)`),
   preserving the generic-in-`T` API;
2. The twisted `μ`-model field `L^μ = OrbitTwistedField M 𝔫 c₀`
   (`yOrbμ M 𝔫 c₀ := yOrbOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)`), used by `levelCoverTrue`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial NumberField Over TauCeti
  TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

attribute [local instance] MvPolynomial.gradedAlgebra

section YOrb

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
  (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)

/-! ### Generic torsion family `T` (untwisted `K(U'_{c₀, T})`) -/

section UntwistedFam

variable (T : TorsFam P 𝔫)

/-- Generic-point morphism `Spec K(U'_{c₀, T}) ⟶ Z_{c₀}`. -/
def yOrbSrc :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    Spec (orbitK1Scheme M 𝔫 c₀ T).functionField ⟶ orbitBaseScheme M 𝔫 c₀ :=
  yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isAffineHom_yOrbSrc :
    letI : AlgebraicGeometry.IsIntegral (orbitK1Scheme M 𝔫 c₀ T) := isIntegral_orbitK1Scheme M 𝔫 c₀ T
    IsAffineHom (yOrbSrc M 𝔫 c₀ T) :=
  isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

/-- Per-orbit cover `Y_orb(c₀, T) := Norm_{Z_{c₀}}(K(U'_{c₀, T}))`. -/
abbrev yOrb : Scheme.{0} := yOrbOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

/-- Canonical finite morphism `Y_orb(c₀, T) ⟶ Z_{c₀}`. -/
abbrev yOrbToBase : yOrb M 𝔫 c₀ T ⟶ orbitBaseScheme M 𝔫 c₀ :=
  yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

/-- Structure morphism `Y_orb(c₀, T) ⟶ Spec M.OGlob`. -/
def yOrbBase : yOrb M 𝔫 c₀ T ⟶ Spec (.of M.OGlob) :=
  yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isNormalScheme_yOrb : IsNormalScheme (yOrb M 𝔫 c₀ T) :=
  isNormalScheme_yOrbOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isReduced_yOrb : IsReduced (yOrb M 𝔫 c₀ T) :=
  isReduced_yOrbOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isIntegral_yOrb : AlgebraicGeometry.IsIntegral (yOrb M 𝔫 c₀ T) :=
  isIntegral_yOrbOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isFinite_yOrbToBase : IsFinite (yOrbToBase M 𝔫 c₀ T) :=
  isFinite_yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isProper_yOrbBase : IsProper (yOrbBase M 𝔫 c₀ T) :=
  isProper_yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem locallyOfFiniteType_yOrbBase : LocallyOfFiniteType (yOrbBase M 𝔫 c₀ T) :=
  locallyOfFiniteType_yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

/-- Finite projective morphism `Y_orb(c₀, T) ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]`. -/
def yOrbToProj :
    yOrb M 𝔫 c₀ T ⟶ Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  yOrbToProjOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isFinite_yOrbToProj : IsFinite (yOrbToProj M 𝔫 c₀ T) :=
  isFinite_yOrbToProjOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbToProj_toSpecCoeff :
    yOrbToProj M 𝔫 c₀ T ≫
        Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) =
      yOrbBase M 𝔫 c₀ T :=
  yOrbToProjOfField_toSpecCoeff M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem isIntegralHom_yOrbToBase : IsIntegralHom (yOrbToBase M 𝔫 c₀ T) :=
  isIntegralHom_yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

/-- Induced endomorphism of `Y_orb(c₀, T)` from `h : OrbitG0 M 𝔫 c₀`. -/
def yOrbActHom (h : OrbitG0 M 𝔫 c₀) : yOrb M 𝔫 c₀ T ⟶ yOrb M 𝔫 c₀ T :=
  yOrbActHomOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) h

theorem yOrbActHom_toBase (h : OrbitG0 M 𝔫 c₀) :
    yOrbActHom M 𝔫 c₀ T h ≫ yOrbToBase M 𝔫 c₀ T =
      yOrbToBase M 𝔫 c₀ T ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom :=
  yOrbActHomOfField_toBase M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) h

theorem yOrbActHom_one : yOrbActHom M 𝔫 c₀ T 1 = 𝟙 (yOrb M 𝔫 c₀ T) :=
  yOrbActHomOfField_one M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbActHom_mul (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    yOrbActHom M 𝔫 c₀ T (h₁ * h₂) = yOrbActHom M 𝔫 c₀ T h₂ ≫ yOrbActHom M 𝔫 c₀ T h₁ :=
  yOrbActHomOfField_mul M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) h₁ h₂

/-- Left `OrbitG0 M 𝔫 c₀`-action on `Y_orb(c₀, T)` over `Spec M.OGlob`. -/
def yOrbAct : OrbitG0 M 𝔫 c₀ →* Aut (yOrb M 𝔫 c₀ T) :=
  yOrbActOfField M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T)

theorem yOrbAct_over (h : OrbitG0 M 𝔫 c₀) :
    (yOrbAct M 𝔫 c₀ T h).asIso.hom ≫ yOrbBase M 𝔫 c₀ T = yOrbBase M 𝔫 c₀ T :=
  yOrbActOfField_over M 𝔫 c₀ (orbitFieldDataOfFam M 𝔫 c₀ T) h

end UntwistedFam

/-! ### Twisted `μ`-model per-orbit cover `Y_orb^μ(c₀) := Norm_{Z_{c₀}}(L^μ)` -/

/-- Generic-point morphism `Spec L^μ ⟶ Z_{c₀}`. -/
abbrev yOrbSrcμ : Spec (CommRingCat.of (OrbitTwistedField M 𝔫 c₀)) ⟶ orbitBaseScheme M 𝔫 c₀ :=
  yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isAffineHom_yOrbSrcμ : IsAffineHom (yOrbSrcμ M 𝔫 c₀) :=
  isAffineHom_yOrbSrcOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

/-- **Twisted `μ`-model per-orbit cover** `Y_orb^μ(c₀) := Norm_{Z_{c₀}}(L^μ)`. -/
abbrev yOrbμ : Scheme.{0} := yOrbOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

/-- Canonical finite morphism `Y_orb^μ(c₀) ⟶ Z_{c₀}`. -/
abbrev yOrbToBaseμ : yOrbμ M 𝔫 c₀ ⟶ orbitBaseScheme M 𝔫 c₀ :=
  yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

/-- Structure morphism `Y_orb^μ(c₀) ⟶ Spec M.OGlob`. -/
abbrev yOrbBaseμ : yOrbμ M 𝔫 c₀ ⟶ Spec (.of M.OGlob) :=
  yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isNormalScheme_yOrbμ : IsNormalScheme (yOrbμ M 𝔫 c₀) :=
  isNormalScheme_yOrbOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isReduced_yOrbμ : IsReduced (yOrbμ M 𝔫 c₀) :=
  isReduced_yOrbOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isIntegral_yOrbμ : AlgebraicGeometry.IsIntegral (yOrbμ M 𝔫 c₀) :=
  isIntegral_yOrbOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isFinite_yOrbToBaseμ : IsFinite (yOrbToBaseμ M 𝔫 c₀) :=
  isFinite_yOrbToBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isProper_yOrbBaseμ : IsProper (yOrbBaseμ M 𝔫 c₀) :=
  isProper_yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem locallyOfFiniteType_yOrbBaseμ : LocallyOfFiniteType (yOrbBaseμ M 𝔫 c₀) :=
  locallyOfFiniteType_yOrbBaseOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

/-- Finite projective morphism `Y_orb^μ(c₀) ⟶ Proj M.OGlob[X_{OrbitBaseSegreCoord}]`. -/
abbrev yOrbToProjμ :
    yOrbμ M 𝔫 c₀ ⟶ Proj (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) :=
  yOrbToProjOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem isFinite_yOrbToProjμ : IsFinite (yOrbToProjμ M 𝔫 c₀) :=
  isFinite_yOrbToProjOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbToProjμ_toSpecCoeff :
    yOrbToProjμ M 𝔫 c₀ ≫
        Proj.toSpecCoeff (homogeneousSubmodule (OrbitBaseSegreCoord M 𝔫 c₀) M.OGlob) =
      yOrbBaseμ M 𝔫 c₀ :=
  yOrbToProjOfField_toSpecCoeff M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

/-- Induced endomorphism of `Y_orb^μ(c₀)` from `h : OrbitG0 M 𝔫 c₀`. -/
abbrev yOrbActHomμ (h : OrbitG0 M 𝔫 c₀) : yOrbμ M 𝔫 c₀ ⟶ yOrbμ M 𝔫 c₀ :=
  yOrbActHomOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h

theorem yOrbActHomμ_toBase (h : OrbitG0 M 𝔫 c₀) :
    yOrbActHomμ M 𝔫 c₀ h ≫ yOrbToBaseμ M 𝔫 c₀ =
      yOrbToBaseμ M 𝔫 c₀ ≫ (orbitBaseAct M 𝔫 c₀ h).asIso.hom :=
  yOrbActHomOfField_toBase M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h

theorem yOrbActHomμ_one : yOrbActHomμ M 𝔫 c₀ 1 = 𝟙 (yOrbμ M 𝔫 c₀) :=
  yOrbActHomOfField_one M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbActHomμ_mul (h₁ h₂ : OrbitG0 M 𝔫 c₀) :
    yOrbActHomμ M 𝔫 c₀ (h₁ * h₂) = yOrbActHomμ M 𝔫 c₀ h₂ ≫ yOrbActHomμ M 𝔫 c₀ h₁ :=
  yOrbActHomOfField_mul M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h₁ h₂

/-- Left `OrbitG0 M 𝔫 c₀`-action on `Y_orb^μ(c₀)` over `Spec M.OGlob`. -/
abbrev yOrbActμ : OrbitG0 M 𝔫 c₀ →* Aut (yOrbμ M 𝔫 c₀) :=
  yOrbActOfField M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀)

theorem yOrbActμ_over (h : OrbitG0 M 𝔫 c₀) :
    (yOrbActμ M 𝔫 c₀ h).asIso.hom ≫ yOrbBaseμ M 𝔫 c₀ = yOrbBaseμ M 𝔫 c₀ :=
  yOrbActOfField_over M 𝔫 c₀ (orbitFieldDataμ M 𝔫 c₀) h

end YOrb

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
