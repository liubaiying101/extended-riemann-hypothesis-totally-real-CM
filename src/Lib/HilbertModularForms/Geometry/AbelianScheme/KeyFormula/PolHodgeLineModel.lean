module

public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
import Mathlib.Tactic.Lemma

/-!
# Section-Level Local Model of `globalHodgeLine` on Affine Opens (Link 7b interface)

`GlobalHodgeLineLocalModel S A g` is the statement consumed by the Link 7b assembly: for every
affine open `U ⊆ S` with `p_U := U.2.fromSpec : Spec Γ(S, U) ⟶ S`, sections of
`globalHodgeLine S A g` over `U` are identified, `Γ(S, U)`-linearly and bijectively, with global
sections of `hodgeLine Γ(S, U) (A.baseChange p_U) g` on `Spec Γ(S, U)`, compatibly with
restriction to affine opens `V ⊆ U`, where on the `hodgeLine` side restriction is pullback of
sections along `Spec Γ(S, V) ⟶ Spec Γ(S, U)` followed by `hodgeLinePullbackIso`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- The Hodge line `ω_{A_U}` of the restriction of `A` to an affine open `U ⊆ S`, as an invertible
sheaf on `Spec Γ(S, U)`. -/
def affineHodgeLine {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (U : S.affineOpens) :
    InvertibleSheaf (Spec Γ(S, U.1)) :=
  haveI := smooth_baseChange A g U.2.fromSpec
  hodgeLine Γ(S, U.1) (A.baseChange U.2.fromSpec) g

/-- The restriction morphism `Spec Γ(S, V) ⟶ Spec Γ(S, U)` for affine opens `V ⊆ U`. -/
def affineRestrictSpec {S : Scheme.{0}} (U V : S.affineOpens) (hVU : V.1 ≤ U.1) :
    Spec Γ(S, V.1) ⟶ Spec Γ(S, U.1) :=
  Spec.map (S.presheaf.map (homOfLE hVU).op)

lemma affineRestrictSpec_fromSpec {S : Scheme.{0}} (U V : S.affineOpens) (hVU : V.1 ≤ U.1) :
    affineRestrictSpec U V hVU ≫ U.2.fromSpec = V.2.fromSpec :=
  U.2.map_fromSpec V.2 (homOfLE hVU).op

/-- The restriction map `Γ(Spec Γ(S, U), ω_{A_U}) → Γ(Spec Γ(S, V), ω_{A_V})` on affine Hodge
lines: pullback of sections along `affineRestrictSpec` followed by `hodgeLinePullbackIso`. -/
def affineHodgeLineRestrict {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (U V : S.affineOpens) (hVU : V.1 ≤ U.1)
    (s : Γ((affineHodgeLine A g U).obj, ⊤)) : Γ((affineHodgeLine A g V).obj, ⊤) :=
  ((eqToHom (InvertibleSheaf.pullback_obj_obj (affineRestrictSpec U V hVU)
        (affineHodgeLine A g U)) ≫
      (hodgeLinePullbackIso A g U.2.fromSpec V.2.fromSpec (affineRestrictSpec U V hVU)
        (affineRestrictSpec_fromSpec U V hVU)).hom.hom).app ⊤)
    ((affineRestrictSpec U V hVU).pullbackSections (affineHodgeLine A g U).obj ⊤ s)

/-- **Section-level local model of `globalHodgeLine` on affine opens.** -/
def GlobalHodgeLineLocalModel (S : Scheme.{0}) (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] : Prop :=
  ∃ h : ∀ U : S.affineOpens,
      Γ((globalHodgeLine S A g).obj, U.1) →+ Γ((affineHodgeLine A g U).obj, ⊤),
    (∀ U, Function.Bijective (h U)) ∧
    (∀ (U : S.affineOpens) (r : Γ(S, U.1)) (s : Γ((globalHodgeLine S A g).obj, U.1)),
      h U (r • s) = (Scheme.ΓSpecIso Γ(S, U.1)).inv r • h U s) ∧
    (∀ (U V : S.affineOpens) (hVU : V.1 ≤ U.1) (s : Γ((globalHodgeLine S A g).obj, U.1)),
      h V ((globalHodgeLine S A g).obj.presheaf.map (homOfLE hVU).op s) =
        affineHodgeLineRestrict A g U V hVU (h U s))

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
