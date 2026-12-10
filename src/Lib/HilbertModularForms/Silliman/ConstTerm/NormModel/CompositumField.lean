module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobL1Field
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.UnrTensorAct
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalQSeriesAlgClosed
import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.GlobLU1Finite
import Mathlib.Tactic.HaveI

/-!
# Unramified Compositum Field `L₁(c)` and Pure Deck `D_prin(𝔓)`-Action (`CompositumField`)

Constructs the base-changed function fields `L_u1 U c` and `L1 U c` (`K_Y1_mu U c`) over
`(Y_tame_unr U c).functionField` inside `Frac(FormalQSeries F (M_lev U c) (KUnr U))`,
proving finite dimensionality, algebraic closedness of `KUnr U` in `L1 U c`,
and transporting the pure Galois-deck actions `L1_dPrinAct` and `L_u1_unitAct`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section Design2Compositum

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Base-changed `U_1`-tower function field `L_u1(c)` over `(Y_tame_unr U c).functionField`. -/
def L_u1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    IntermediateField (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L_u1_glob U.G c) :=
    finiteDimensional_L_u1_glob U.G c
  unrCompositum U c (L_u1_glob U.G c)

/-- Base-changed `Y₁^p(𝔫)_μ` function field `L₁(c) := K_unr · L₁_glob(c)` over `(Y_tame_unr U c).functionField`. -/
def L1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    IntermediateField (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L1_glob U.G c) :=
    finiteDimensional_L1_glob U.G c
  unrCompositum U c (L1_glob U.G c)

/-- Alias for the `Y₁^p(𝔫)_μ` function field `L1 U c`. -/
abbrev K_Y1_mu := @L1

/-- Deck subgroup `H₁ := im((𝓞 F)ˣ_+ → (𝓞 F / 𝔓)ˣ)` of `L_u1(c) / L1(c)`. -/
abbrev H1_deck (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :=
  h1UnitSubgroup F (pPartIdeal p 𝔫)

lemma L1_le_L_u1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    L1 U c ≤ L_u1 U c := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L1_glob U.G c) :=
    finiteDimensional_L1_glob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L_u1_glob U.G c) :=
    finiteDimensional_L_u1_glob U.G c
  exact unrCompositum_mono U c (L1_glob_le_L_u1_glob U.G c)

theorem finiteDimensional_L_u1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    FiniteDimensional (Y_tame_unr U c).functionField ↥(L_u1 U c) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L_u1_glob U.G c) :=
    finiteDimensional_L_u1_glob U.G c
  exact finiteDimensional_unrCompositum U c (L_u1_glob U.G c)

theorem finiteDimensional_L1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    FiniteDimensional (Y_tame_unr U c).functionField ↥(L1 U c) := by
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  let : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  let : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L1_glob U.G c) :=
    finiteDimensional_L1_glob U.G c
  exact finiteDimensional_unrCompositum U c (L1_glob U.G c)

/-- Canonical `KUnr U`-algebra structure on `L1 U c` via `φK_tame_unr U c`. -/
@[instance_reducible]
def kUnrAlgL1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    Algebra (KUnr U) ↥(L1 U c) :=
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  ((algebraMap (Y_tame_unr U c).functionField ↥(L1 U c)).comp (φK_tame_unr U c)).toAlgebra

/-- `KUnr U` is algebraically closed in `L1 U c` (hence zero `ζ_{p^e}` enters `L1 U c`). -/
theorem isAlgClosedIn_L1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    letI : Algebra (KUnr U) ↥(L1 U c) := kUnrAlgL1 U c
    ∀ x : ↥(L1 U c), IsIntegral (KUnr U) x → x ∈ Set.range (algebraMap (KUnr U) ↥(L1 U c)) := by
  let : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  let : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  let : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  let : Algebra (KUnr U) ↥(L1 U c) := kUnrAlgL1 U c
  let : Algebra (KUnr U) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    ((algebraMap (FormalQSeries F (M_lev U c) (KUnr U)) _).comp FormalQSeries.constHom).toAlgebra
  intro x ⟨p_x, hp_monic, hp_eval⟩
  have hcompat (k : KUnr U) : (algebraMap (KUnr U) ↥(L1 U c) k).1 =
      algebraMap (KUnr U) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) k :=
    qExp_tame_unr_φK U c k
  let valHom : ↥(L1 U c) →+* FractionRing (FormalQSeries F (M_lev U c) (KUnr U)) :=
    (L1 U c).val.toRingHom
  have hcompat' : valHom.comp (algebraMap (KUnr U) ↥(L1 U c)) =
      algebraMap (KUnr U) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    RingHom.ext hcompat
  have hx_int : IsIntegral (KUnr U) x.1 := by
    refine ⟨p_x, hp_monic, ?_⟩
    change Polynomial.eval₂ (algebraMap (KUnr U) _) (valHom x) p_x = 0
    rw [← hcompat', ← Polynomial.hom_eval₂ p_x (algebraMap (KUnr U) ↥(L1 U c)) valHom x]
    exact (congrArg valHom hp_eval).trans (map_zero valHom)
  obtain ⟨k, hk⟩ := isAlgClosedIn_fractionRing_formalQSeries (M_lev U c) (KUnr U) x.1 hx_int
  exact ⟨k, Subtype.ext ((hcompat k).trans hk)⟩

/-- Pure Galois-deck action of `D_prin(𝔓)` on `L1 U c` over `(Y_tame_unr U c).functionField`. -/
def L1_dPrinAct (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (narrowRayToNarrowClass (pPartIdeal p 𝔫)).ker →*
      (↥(L1 U c) ≃ₐ[(Y_tame_unr U c).functionField] ↥(L1 U c)) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L1_glob U.G c) :=
    finiteDimensional_L1_glob U.G c
  (unrTransportActHom U c (L1_glob U.G c)).comp (L1_glob_dPrinAct U.G c)

/-- Pure Galois-deck action of `(𝓞 F / 𝔓)ˣ` on `L_u1 U c` over `(Y_tame_unr U c).functionField`. -/
def L_u1_unitAct (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
    letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
    letI : Algebra (Y_tame_unr U c).functionField
        (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
      tameUnrAlgFQUnr U c
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →*
      (↥(L_u1 U c) ≃ₐ[(Y_tame_unr U c).functionField] ↥(L_u1 U c)) :=
  letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  letI : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  letI : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  letI : IrreducibleSpace ↥(Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  letI : IsDomain (FormalQSeries F (M_lev U c) U.G.KGlob) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (U.G.Y c).functionField (FractionRing (FormalQSeries F (M_lev U c) U.G.KGlob)) :=
    yGlobAlgFQGlob U.G c
  letI : Algebra (Y_tame_unr U c).functionField
      (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  have : FiniteDimensional (U.G.Y c).functionField ↥(L_u1_glob U.G c) :=
    finiteDimensional_L_u1_glob U.G c
  (unrTransportActHom U c (L_u1_glob U.G c)).comp (L_u1_glob_unitAct U.G c)

end Design2Compositum

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
