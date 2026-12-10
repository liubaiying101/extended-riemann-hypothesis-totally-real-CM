module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.RingTheory.UniversallyJapanese
import TauCeti.AlgebraicGeometry.Normalization.Finite
import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Normalization of Minimal Compactifications: Finiteness, Properness, and Ampleness

Packages the structural properties of relative normalizations `Y = f.normalization ⟶ X` (such as
`Y_ζ = X_𝒫(m, ζ)^{norm}`): finiteness over universally Japanese bases (including fields `ℂ`, `ℚ`,
`𝔽_q`), normality, local Noetherianity, properness, and pullback of ample invertible sheaves.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

theorem isFinite_normalization_over_field (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X]
    (g : X ⟶ Spec (.of k)) [LocallyOfFiniteType g] :
    IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
  isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType g

theorem isFinite_normalization_over_universallyJapanese (R : Type u) [CommRing R]
    [TauCeti.Ring.IsUniversallyJapanese R] {X : Scheme.{u}} [IsIntegral X]
    (g : X ⟶ Spec (.of R)) [LocallyOfFiniteType g] :
    IsFinite (X.fromSpecStalk (genericPoint X)).fromNormalization :=
  isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType g

theorem isNormalScheme_normalization_of_affine {U X : Scheme.{u}} (f : U ⟶ X)
    [IsAffineHom f] [IsLocallyNoetherian U] [IsNormalScheme U] :
    IsNormalScheme f.normalization :=
  inferInstance

theorem isLocallyNoetherian_normalization_of_isFinite {U X : Scheme.{u}} (f : U ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] [IsLocallyNoetherian X] [IsFinite f.fromNormalization] :
    IsLocallyNoetherian f.normalization :=
  LocallyOfFiniteType.isLocallyNoetherian f.fromNormalization

theorem isProper_normalization_of_isFinite {U X S : Scheme.{u}} (f : U ⟶ X) (g : X ⟶ S)
    [QuasiCompact f] [QuasiSeparated f] [IsFinite f.fromNormalization] [IsProper g] :
    IsProper (f.fromNormalization ≫ g) :=
  inferInstance

theorem isAmple_pullback_of_isFinite {Y X : Scheme.{u}} (ν : Y ⟶ X) [IsFinite ν]
    (ℒ : InvertibleSheaf X) (hℒ : (LineBundleClass.mk ℒ).IsAmple) :
    (LineBundleClass.mk ((InvertibleSheaf.pullback ν).obj ℒ)).IsAmple :=
  LineBundleClass.pullback_mk ν ℒ ▸ hℒ.pullback ν

theorem isIntegral_normalization_genericPoint {X : Scheme.{u}} [IsIntegral X]
    [IsLocallyNoetherian X] :
    IsIntegral (X.fromSpecStalk (genericPoint X)).normalization :=
  inferInstance

end Lib.HilbertModularForms.Geometry.Engine
