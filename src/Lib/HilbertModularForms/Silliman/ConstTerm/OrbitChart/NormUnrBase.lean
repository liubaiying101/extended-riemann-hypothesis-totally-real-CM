module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.UnramifiedOrbitCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.Setup
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.NormBase
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMOrbitNormalCover
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.SchemeBaseChangeNormality

/-!
# Self-Normalizations and Their `O_unr` Base Changes (`NormUnrBase`)

For an integral scheme `X`:
1. `selfNorm X := normScheme X K(X)` (normalization in `K(X)`), normal and
   integral, with `selfNormTo X : selfNorm X ⟶ X` finite over any universally Japanese base.
2. `selfNormMap f : selfNorm X ⟶ selfNorm Y` for any dominant `f : X ⟶ Y` of integral schemes
   (via `normalizationDesc` through `X ×_Y selfNorm Y`), with `selfNormMap f ≫ selfNormTo Y =
   selfNormTo X ≫ f`.
3. `normUnr U sX := selfNorm X ×_{Spec M.OGlob} Spec O_unr`: normal, locally Noetherian, proper over
   `Spec O_unr` when `sX` is, with G-ring stalks.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section SelfNorm

/-- Normalization of an integral scheme `X` in its own function field
(`NormScheme.normScheme X K(X)`). -/
abbrev selfNorm (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] : Scheme.{0} :=
  NormScheme.normScheme X X.functionField

/-- Canonical integral morphism `selfNorm X ⟶ X`. -/
abbrev selfNormTo (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] : selfNorm X ⟶ X :=
  NormScheme.normToBase X X.functionField

/-- Canonical dominant morphism `Spec K(X) ⟶ selfNorm X`. -/
abbrev selfNormGen (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    Spec X.functionField ⟶ selfNorm X :=
  (NormScheme.normSrc X X.functionField).toNormalization

theorem normSrc_self_eq (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    NormScheme.normSrc X X.functionField = X.fromSpecStalk (genericPoint X) := by
  rw [NormScheme.normSrc, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id,
    Category.id_comp]

theorem selfNormGen_selfNormTo (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    selfNormGen X ≫ selfNormTo X = X.fromSpecStalk (genericPoint X) :=
  ((NormScheme.normSrc X X.functionField).toNormalization_fromNormalization).trans
    (normSrc_self_eq X)

theorem isNormalScheme_selfNorm (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    IsNormalScheme (selfNorm X) := inferInstance

theorem isIntegral_selfNorm (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    AlgebraicGeometry.IsIntegral (selfNorm X) := inferInstance

theorem isIntegralHom_selfNormTo (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] :
    IsIntegralHom (selfNormTo X) := inferInstance

theorem isFinite_selfNormTo {R : Type} [CommRing R] [TauCeti.Ring.IsUniversallyJapanese R]
    (X : Scheme.{0}) [AlgebraicGeometry.IsIntegral X] (g : X ⟶ Spec (.of R))
    [LocallyOfFiniteType g] : IsFinite (selfNormTo X) :=
  NormScheme.isFinite_normToBase X X.functionField g

/-- Functoriality of self-normalization along a dominant morphism of integral schemes. -/
def selfNormMap {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] : selfNorm X ⟶ selfNorm Y :=
  let hLift : Spec X.functionField ⟶ pullback f (selfNormTo Y) :=
    pullback.lift (NormScheme.normSrc X X.functionField)
      (Spec.map f.functionFieldMap ≫ selfNormGen Y)
      (by
        rw [normSrc_self_eq, ← Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk f, Category.assoc,
          selfNormGen_selfNormTo])
  (NormScheme.normSrc X X.functionField).normalizationDesc hLift (pullback.fst f (selfNormTo Y))
      (pullback.lift_fst _ _ _).symm ≫ pullback.snd f (selfNormTo Y)

theorem selfNormMap_selfNormTo {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    selfNormMap f ≫ selfNormTo Y = selfNormTo X ≫ f := by
  rw [selfNormMap, Category.assoc, ← pullback.condition, ← Category.assoc,
    Scheme.Hom.normalizationDesc_comp]

theorem selfNormGen_selfNormMap {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] :
    selfNormGen X ≫ selfNormMap f = Spec.map f.functionFieldMap ≫ selfNormGen Y := by
  rw [selfNormMap, ← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc,
    pullback.lift_snd]

theorem isFinite_selfNormMap {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral Y] (f : X ⟶ Y) [IsDominant f] [IsFinite (selfNormTo X)]
    [IsFinite f] [IsSeparated (selfNormTo Y)] : IsFinite (selfNormMap f) := by
  have : IsFinite (selfNormMap f ≫ selfNormTo Y) := by
    rw [selfNormMap_selfNormTo]; infer_instance
  exact IsFinite.of_comp (selfNormMap f) (selfNormTo Y)

end SelfNorm

section NormUnr

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- `O_unr`-base change `selfNorm X ×_{Spec M.OGlob} Spec O_unr`. -/
abbrev normUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) : Scheme.{0} :=
  pullback (selfNormTo X ≫ sX) (gUnr U)

/-- Structure morphism `normUnr U sX ⟶ Spec O_unr`. -/
abbrev normUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) :
    normUnr U sX ⟶ Spec (.of U.S.OUnr) :=
  pullback.snd (selfNormTo X ≫ sX) (gUnr U)

/-- Projection `normUnr U sX ⟶ selfNorm X`. -/
abbrev normUnrToNorm (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) :
    normUnr U sX ⟶ selfNorm X :=
  pullback.fst (selfNormTo X ≫ sX) (gUnr U)

theorem locallyOfFiniteType_selfNorm_base (U : S7CommonUnramifiedSetup P p m_aux hpm)
    {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob))
    [LocallyOfFiniteType sX] : LocallyOfFiniteType (selfNormTo X ≫ sX) := by
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have := isFinite_selfNormTo X sX
  infer_instance

theorem isNormalScheme_normUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) [LocallyOfFiniteType sX] :
    IsNormalScheme (normUnr U sX) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : IsDedekindDomain U.G.OGlob := U.G.isDedekindDomain_OGlob
  let : CharZero U.G.OGlob := U.G.charZero_OGlob
  let : Algebra U.G.OGlob U.S.OUnr := U.S.toUnr.toAlgebra
  have : U.S.𝔭.IsPrime := U.S.h𝔭_prime
  have : IsNormalScheme (selfNorm X) := isNormalScheme_selfNorm X
  have := locallyOfFiniteType_selfNorm_base U sX
  exact isNormalScheme_pullback_dedekind_to_adicCompletion U.S.𝔭 U.S.h𝔭_ne_bot (selfNormTo X ≫ sX)

theorem isProper_normUnrBase (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) [IsProper sX] :
    IsProper (normUnrBase U sX) := by
  have : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  have := isFinite_selfNormTo X sX
  have : IsProper (selfNormTo X ≫ sX) := MorphismProperty.comp_mem @IsProper _ _ inferInstance inferInstance
  infer_instance

theorem isLocallyNoetherian_normUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) [IsProper sX] :
    IsLocallyNoetherian (normUnr U sX) := by
  have := isProper_normUnrBase U sX
  exact LocallyOfFiniteType.isLocallyNoetherian (normUnrBase U sX)

theorem isGRing_stalk_normUnr (U : S7CommonUnramifiedSetup P p m_aux hpm) {X : Scheme.{0}}
    [AlgebraicGeometry.IsIntegral X] (sX : X ⟶ Spec (.of U.G.OGlob)) [IsProper sX]
    (x : normUnr U sX) : IsGRing ((normUnr U sX).presheaf.stalk x) := by
  have := isProper_normUnrBase U sX
  exact isGRing_stalk_of_locallyOfFiniteType_OUnr U (normUnrBase U sX) x

end NormUnr

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
