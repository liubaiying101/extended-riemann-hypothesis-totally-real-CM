module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import Lib.AlgebraicGeometry.AbelianVariety.MulByDegree
import Lib.AlgebraicGeometry.AbelianVariety.Square
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.TraceSplit
import Mathlib.Tactic.Lemma

/-!
# `[n]`-Trace-Split Cohomology Vanishing for Symmetric Line Bundles

Over an algebraically closed field `L`, for an abelian variety `B`, a symmetric invertible sheaf
`M` (`[-1]^* [M] = [M]`), and any `n : ℕ` with `(n : L) ≠ 0`, `[n]` is finite étale of rank
`n^{2g}` and `[n]^* M ≅ M^{⊗ n²}`, so vanishing of `H^q(B, M^{⊗ n²})` implies vanishing of
`H^q(B, M)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.AlgebraicGeometry.AbelianVariety
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

/-- For an abelian variety `B` over an algebraically closed field `L`, a symmetric invertible
sheaf `M` (`[-1]^* [M] = [M]`), and `n : ℕ` with `(n : L) ≠ 0`, vanishing of `H^q(B, M^{⊗ n²})`
implies vanishing of `H^q(B, M)`. -/
theorem subsingleton_cohomology_of_mulBy_pow_symm {L : Type} [Field L] [IsAlgClosed L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (M : InvertibleSheaf B.toScheme)
    (hsym : LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk M) =
      LineBundleClass.mk M)
    {n : ℕ} (hn : (n : L) ≠ 0) (q : ℕ)
    [hsub : Subsingleton (Cohomology (TauCeti.tensorPow M (n ^ 2)).obj q)] :
    Subsingleton (Cohomology M.obj q) := by
  let f : B.toScheme ⟶ B.toScheme := (B.mulBy (n : ℤ)).hom.hom.hom.hom.left
  obtain ⟨hfin, het, hdeg⟩ := mulByDegree L B n hn
  have hfl : Flat f := inferInstance
  have hlfp : LocallyOfFinitePresentation f := inferInstance
  have hrank : ∀ y : B.toScheme,
      ((FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf B.toScheme))).rank y =
        n ^ (2 * Module.finrank L B.TangentSpace) := by
    intro y
    let E := (FiniteLocallyFreeSheaf.pushforward f).obj (𝟙_ (FiniteLocallyFreeSheaf B.toScheme))
    have hconn : PreconnectedSpace B.toScheme := inferInstance
    let s₀ : Spec (.of L) := IsLocalRing.closedPoint L
    have hconst : E.rank y = E.rank ((η[B.toOver]).left s₀) :=
      E.rank.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ y)
        (Set.mem_univ ((η[B.toOver]).left s₀))
    rw [hconst, FiniteLocallyFreeSheaf.rank_pushforward_unit_apply]
    have hdeg0 := hdeg s₀
    rw [TauCeti.GroupScheme.degree_eq_finrank] at hdeg0
    convert hdeg0
  have hN_unit : IsUnit ((n ^ (2 * Module.finrank L B.TangentSpace) : ℕ) : Γ(B.toScheme, ⊤)) := by
    have hk_unit : IsUnit ((n ^ (2 * Module.finrank L B.TangentSpace) : ℕ) : L) := by
      rw [Nat.cast_pow]; exact (Ne.isUnit hn).pow _
    have hmap : ((n ^ (2 * Module.finrank L B.TangentSpace) : ℕ) : Γ(B.toScheme, ⊤)) =
        B.toOver.hom.appTop ((Scheme.ΓSpecIso (.of L)).inv
          ((n ^ (2 * Module.finrank L B.TangentSpace) : ℕ) : L)) := by
      rw [map_natCast, map_natCast]
    rw [hmap]
    exact (hk_unit.map (Scheme.ΓSpecIso (.of L)).inv.hom).map B.toOver.hom.appTop.hom
  have hcls : LineBundleClass.mk ((InvertibleSheaf.pullback f).obj M) =
      LineBundleClass.mk (TauCeti.tensorPow M (n ^ 2)) := by
    rw [LineBundleClass.mk_tensorPow, ← LineBundleClass.pullback_mk]
    exact pullback_mulBy_nat_of_symm B (LineBundleClass.mk M) hsym n
  obtain ⟨eIso⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
  have hsubPull : Subsingleton (Cohomology ((Scheme.Modules.pullback f).obj
      ((InvertibleSheaf.toFiniteLocallyFree B.toScheme).obj M).obj) q) := by
    let e := (cohomologyFunctor B.toScheme q).mapIso eIso
    exact ⟨fun x y ↦ by
      have hxy : e.hom x = e.hom y := @Subsingleton.elim _ hsub _ _
      have hxy' := congrArg e.inv hxy
      have h1 : ∀ z, e.inv (e.hom z) = z := fun z ↦ ConcreteCategory.congr_hom e.hom_inv_id z
      erw [h1, h1] at hxy'; exact hxy'⟩
  exact subsingleton_cohomology_of_pullback_traceSplit f hrank hN_unit
    ((InvertibleSheaf.toFiniteLocallyFree B.toScheme).obj M) q

/-- If `M` is symmetric (`[-1]^* [M] = [M]`), then `M.dual` is also symmetric. -/
lemma pullback_inv_dual_eq_of_symm {L : Type} [Field L]
    (B : TauCeti.AlgebraicGeometry.AbelianVariety L) (M : InvertibleSheaf B.toScheme)
    (hsym : LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk M) =
      LineBundleClass.mk M) :
    LineBundleClass.pullback ι[B.toOver].left (LineBundleClass.mk M.dual) =
      LineBundleClass.mk M.dual := by
  rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv, hsym]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
