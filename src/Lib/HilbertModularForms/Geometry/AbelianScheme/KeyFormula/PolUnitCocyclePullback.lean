module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolUnitCocycleMaps
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullbackChain
import Mathlib.Tactic.Lemma

/-!
# Pullback of the `dlog` Čech Class Along a Morphism (Link 7b)

For `f : Y ⟶ X` over `Spec R`, a multiplicative Čech 1-cocycle `G` on a family `U` of opens of
`X`, and `f`-related derivations `D` on `X`, `D'` on `Y`:

* `cechPullbackChain_dlogCochain`: the Čech pullback of `dlogCochain D G` is
  `dlogCochain D' (G.pullback f)`;
* `homologyMap_cechPullbackChain_dlogClass`: the same statement on Čech cohomology classes.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open TauCeti TauCeti.CategoryTheory
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

namespace UnitCocycle

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] {ι : Type u} {U : ι → X.Opens}

/-- The factors of the Čech pullback along `f`: restricted to `f⁻¹(U (a 0) ⊓ ⋯ ⊓ U (a n))`, the
factor of the pullback indexed by `a` is `f^♯` of the factor indexed by `a`. -/
lemma cechComponent_cechPullbackChain (f : Y ⟶ X) [f.IsOver (Spec (.of R))] {n : ℕ}
    (a : Fin (n + 1) → ι) (c : (cechAlgebraComplex U (structureAlgPresheaf R X)).X n) :
    Y.presheaf.map (piComparison (Opens.map f.base) fun j ↦ U (a j)).op
        (cechComponent (U := fun i ↦ f ⁻¹ᵁ U i) (F := structureAlgPresheaf R Y) a
          (((cechPullbackChain R f U).f n).hom c)) =
      f.app (cechInter U a) (cechComponent (U := U) (F := structureAlgPresheaf R X) a c) := by
  have hG : ∀ (n : ℕ) (a : Fin (n + 1) → ι),
      IsIso (piComparison (Opens.map f.base) fun j ↦ U (a j)) := fun _ _ ↦ inferInstance
  let e := cechComplexCompIso (Opens.map f.base) U
    (structureAlgPresheaf R Y ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) hG
  let φ := (cechComplexFunctor U).map (structureAlgComapMod R f)
  have hc : ((cechPullbackChain R f U).f n).hom c = (e.inv.f n).hom ((φ.f n).hom c) :=
    congrArg (fun g ↦ (g.f n).hom c)
      (TopCat.Hom.cechComplexPullback_def f.base U (structureAlgComapMod R f))
  have h1 := cechComponent_cechComplexCompIso_hom (U := U) (Opens.map f.base)
    (Q := structureAlgPresheaf R Y) hG a (((cechPullbackChain R f U).f n).hom c)
  have h2 : (e.hom.f n).hom (((cechPullbackChain R f U).f n).hom c) = (φ.f n).hom c := by
    rw [hc]
    exact congrArg (fun g ↦ (g.f n).hom ((φ.f n).hom c)) e.inv_hom_id
  have h3 := cechComponent_cechComplexFunctor_map (U := U) (structureAlgComap R f) a c
  exact h1.symm.trans ((congrArg _ h2).trans h3)

/-- The Čech pullback of `dlogCochain D G` along `f` is `dlogCochain D' (G.pullback f)` for an
`f`-related derivation `D'`. -/
lemma cechPullbackChain_dlogCochain (f : Y ⟶ X) [f.IsOver (Spec (.of R))] (D : PolDer R X)
    (D' : PolDer R Y) (hD : PolDer.IsRelated f D D') (G : UnitCocycle U) :
    ((cechPullbackChain R f U).f 1).hom (dlogCochain D G) = dlogCochain D' (G.pullback f) := by
  refine cechCochain_ext fun a ↦ ?_
  have hiso : IsIso (piComparison (Opens.map f.base) fun j ↦ U (a j)) := inferInstance
  refine (ConcreteCategory.bijective_of_isIso
    (Y.presheaf.map (piComparison (Opens.map f.base) fun j ↦ U (a j)).op)).injective ?_
  refine (cechComponent_cechPullbackChain f a (dlogCochain D G)).trans ?_
  rw [cechComponent_dlogCochain, cechComponent_dlogCochain, ← hD.dlog]
  refine Eq.trans ?_ (D'.dlog_map (piComparison (Opens.map f.base) fun j ↦ U (a j)) _)
  refine congrArg _ ?_
  rw [(G.pullback f).map_g]
  refine ((G.pullback_g f (cechInter U a) (a 0) (a 1) (cechInter_le U a 0) (cechInter_le U a 1)
    (f ⁻¹ᵁ cechInter U a) le_rfl).trans ?_).symm
  rw [← Scheme.Hom.app_eq_appLE]

/-- `dlogClass` is compatible with Čech pullback along `f` for `f`-related derivations. -/
lemma homologyMap_cechPullbackChain_dlogClass (f : Y ⟶ X) [f.IsOver (Spec (.of R))]
    (D : PolDer R X) (D' : PolDer R Y) (hD : PolDer.IsRelated f D D') (G : UnitCocycle U) :
    (HomologicalComplex.homologyMap (cechPullbackChain R f U) 1).hom (dlogClass R G D) =
      dlogClass R (G.pullback f) D' := by
  rw [dlogClass_apply, dlogClass_apply]
  exact homologyMap_homologyπ_moduleCatCyclesMk _ 1 2 (by simp) _ _ _ _
    (cechPullbackChain_dlogCochain f D D' hD G)

end UnitCocycle

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
