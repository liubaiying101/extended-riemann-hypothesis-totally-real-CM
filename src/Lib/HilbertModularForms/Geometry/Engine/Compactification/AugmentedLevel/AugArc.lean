module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugClosures
import Mathlib.Tactic.Lemma

/-!
# Augmented Generic DVR Arc `RMGenericArcAug`

Defines `RMGenericArcAug`, the analogue of `RMGenericArc` targeting the augmented level closure
`C_aug.scheme.left`, together with its valuation-ring arc `valArc`, closed-point and generic-point
compatibility lemmas (`valArc_closed`, `specMap_comp_valArc`), and generic lift `genPoint` into
`rmAugOpenAbelianLocus X C_aug`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- A complete DVR arc into `C_aug.scheme.left` centred at `z₀` whose generic point lifts to the
generic complex point `(C_aug.point X.τ₀).left` compatibly with a complex valuation `v`. -/
structure RMGenericArcAug
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
    {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ}
    {C : RMLevelClosure P he hn hr hr1 i ιO}
    {C0 : RMAugNullClosure P he hn hr hr1 ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (C_aug : RMAugLevelClosure C C0)
    (z₀ : C_aug.scheme.left) : Type 1 where
  V : Type
  [cr : CommRing V]
  [dom : IsDomain V]
  [dvr : IsDiscreteValuationRing V]
  [fin : Finite (IsLocalRing.ResidueField V)]
  [complete : IsAdicComplete (IsLocalRing.maximalIdeal V) V]
  E : Type
  [fld : Field E]
  [alg : Algebra V E]
  [frac : IsFractionRing V E]
  [char0 : CharZero E]
  arc : Spec (CommRingCat.of V) ⟶ C_aug.scheme.left
  arc_closed : arc (IsLocalRing.closedPoint V) = z₀
  ι : E →+* ℂ
  v : Valuation ℂ NNReal
  ψ : V →+* v.valuationSubring
  ψ_eq : ∀ a, (ψ a : ℂ) = ι (algebraMap V E a)
  ψ_local : IsLocalHom ψ
  compat :
    Spec.map (CommRingCat.ofHom ι) ≫
      Spec.map (CommRingCat.ofHom (algebraMap V E)) ≫ arc =
    (C_aug.point X.τ₀).left

attribute [instance] RMGenericArcAug.cr RMGenericArcAug.dom RMGenericArcAug.dvr RMGenericArcAug.fin
  RMGenericArcAug.complete RMGenericArcAug.fld RMGenericArcAug.alg RMGenericArcAug.frac
  RMGenericArcAug.char0

section Helpers

variable {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
  {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r}
  {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO}
  {C0 : RMAugNullClosure P he hn hr hr1 ιO}

/-- The valuation-ring arc induced by `γ` along `γ.ψ : γ.V →+* γ.v.valuationSubring`. -/
def RMGenericArcAug.valArc {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    Spec (CommRingCat.of γ.v.valuationSubring) ⟶ C_aug.scheme.left :=
  Spec.map (CommRingCat.ofHom γ.ψ) ≫ γ.arc

/-- The closed point of `γ.valArc` maps to `z₀`. -/
lemma RMGenericArcAug.valArc_closed {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    γ.valArc (IsLocalRing.closedPoint γ.v.valuationSubring) = z₀ := by
  have : IsLocalHom γ.ψ := γ.ψ_local
  have hcp : Spec.map (CommRingCat.ofHom γ.ψ) (IsLocalRing.closedPoint γ.v.valuationSubring) =
      IsLocalRing.closedPoint γ.V :=
    PrimeSpectrum.ext (IsLocalRing.maximalIdeal_comap γ.ψ)
  change γ.arc (Spec.map (CommRingCat.ofHom γ.ψ) (IsLocalRing.closedPoint γ.v.valuationSubring)) = z₀
  rw [hcp, γ.arc_closed]

/-- The generic point of `γ.valArc` recovers `(C_aug.point X.τ₀).left`. -/
lemma RMGenericArcAug.specMap_comp_valArc {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    New.specMap γ.v.valuationSubring.subtype ≫ γ.valArc = (C_aug.point X.τ₀).left := by
  have hcomp : γ.v.valuationSubring.subtype.comp γ.ψ = γ.ι.comp (algebraMap γ.V γ.E) := by
    ext a
    exact γ.ψ_eq a
  rw [valArc, specMap, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hcomp,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
  exact γ.compat

/-- The generic point of `γ` lifted into the augmented open abelian locus
`rmAugOpenAbelianLocus X C_aug`. -/
def RMGenericArcAug.genPoint {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    Spec (CommRingCat.of γ.E) ⟶ (rmAugOpenAbelianLocus X C_aug).toScheme :=
  IsOpenImmersion.lift (rmAugOpenAbelianLocus X C_aug).ι
    (Spec.map (CommRingCat.ofHom (algebraMap γ.V γ.E)) ≫ γ.arc) <| by
    rintro _ ⟨x, rfl⟩
    let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
    have hx : x = Spec.map (CommRingCat.ofHom γ.ι) pt := Subsingleton.elim _ _
    rw [hx, ← Scheme.Hom.comp_apply (Spec.map (CommRingCat.ofHom γ.ι)) _ pt, γ.compat,
      ← rmAugEtaU_comp_ι X C_aug X.τ₀, Scheme.Hom.comp_apply]
    exact ⟨rmAugEtaU X C_aug X.τ₀ pt, rfl⟩

/-- `γ.genPoint` composes with `(rmAugOpenAbelianLocus X C_aug).ι` to the generic point of
`γ.arc`. -/
@[reassoc (attr := simp)]
lemma RMGenericArcAug.genPoint_comp_ι {X : RMConcreteFamily P he hn hr hr1 i ιO C}
    {C_aug : RMAugLevelClosure C C0} {z₀ : C_aug.scheme.left}
    (γ : RMGenericArcAug X C_aug z₀) :
    γ.genPoint ≫ (rmAugOpenAbelianLocus X C_aug).ι =
      Spec.map (CommRingCat.ofHom (algebraMap γ.V γ.E)) ≫ γ.arc :=
  IsOpenImmersion.lift_fac (rmAugOpenAbelianLocus X C_aug).ι _ _

end Helpers

end Lib.HilbertModularForms.Geometry.Engine
