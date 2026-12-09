module

public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspMapBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.DirectAnalyticBridge
import Mathlib.Tactic.HaveI

/-!
# `O_unr`-Level Boundary Package

Packages the `O_unr`-level boundary inputs from which `bdryData` in
`S7DirectRouteCppFrontier` / `S7CommonRouteCppFrontier` is produced:

1. `s7ClosedBoundaryOfSections`: the closed boundary `Spec A_O ↪ Y_base = quotient L.σY'` built
   from a `G_dia`-invariant family of `O_unr`-sections `sec` (via `mkClosedBoundaryOfSections`).
2. `S7OLevelBoundaryData P L Q`: cusp sections, the `G`-linearized Hodge sheaf data
   `S7HodgeSheafOData L Q`, and the `O_unr`-level equivariant cusp maps `S7CuspMapOInput`.
3. `S7OLevelBoundaryData.toQuotientBoundarySheafData`: the resulting
   `S7QuotientBoundarySheafData P L Q` (flat base change to every `R' = extRing L.E R`).
4. `S7ClosedBoundaryO.fst_mem_iUnion_range_sec`: every boundary point of `Y_{R'}` lies over a point
   of one of the cusp sections of `Y_base`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsDedekindDomain
  IsDedekindDomain.FiniteAdeleRing Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing instAlgebra_R'_bdryExtRing

section BoundaryPoints

variable {F : Type} [Field F] [NumberField F]

/-- Every point of the base-changed boundary `Spec (A_O ⊗[O] R') ↪ Y_{R'}` maps, under the
projection `Y_{R'} ⟶ Y_O`, to a point of one of the cusp sections `sec c : Spec O ⟶ Y_O`. -/
theorem S7ClosedBoundaryO.fst_mem_iUnion_range_sec {O R' : Type} [CommRing O] [CommRing R']
    [Algebra O R'] {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)} {p : ℕ} {𝔫 : (Ideal (𝓞 F))⁰}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)} (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    {y' : ↥(pullback s_O (Spec.map (CommRingCat.ofHom (algebraMap O R'))))}
    (hy' : y' ∈ Set.range
      (baseChangeBoundaryImmersion (R' := R') CB.iBdry_O CB.hiBdry_O).base) :
    (pullback.fst s_O (Spec.map (CommRingCat.ofHom (algebraMap O R')))).base y' ∈
      ⋃ c : CuspPUnramFin p 𝔫, Set.range (sec c).base := by
  obtain ⟨z, rfl⟩ := hy'
  rw [← CB.hrange_iBdry_O]
  have h := congrArg
    (fun f : Spec (.of (bdryExtRing O CB.A_O R')) ⟶ Y_O ↦ f.base z)
    (isPullback_baseChangeBoundary (R' := R') CB).w
  exact ⟨_, h⟩

end BoundaryPoints

section OLevelBoundary

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Closed cusp boundary of `Y_base = quotient L.σY'` cut out by a `G_dia`-invariant family of
`O_unr`-sections, for any projective quotient model `Q`. -/
def s7ClosedBoundaryOfSections {p : ℕ} [Fact p.Prime] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} {L : S7LevelCoverInput p F 𝔫} (Q : S7QuotientProjModel L)
    (sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY'))
    (hsec_over : ∀ c, sec c ≫ Q.sBase = 𝟙 (Spec (.of L.E.O')))
    (hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
      (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        sec ⟨mkAdelicCusp 𝔫 g, hg⟩) :
    S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 sec :=
  letI : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  mkClosedBoundaryOfSections Q.j_Ver Q.hj_Ver_snd sec hsec_over hsec_dia

/-- `O_unr`-level boundary and sheaf inputs on `Y_base = quotient L.σY'`: `G_dia`-invariant cusp
sections, `G`-linearized Hodge sheaf data and equivariant cusp restriction maps. -/
structure S7OLevelBoundaryData {p : ℕ} [Fact p.Prime] (P : PolarizationData F)
    {𝔫 : (Ideal (𝓞 F))⁰} (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) :
    Type 2 where
  sec : CuspPUnramFin p 𝔫 → (Spec (.of L.E.O') ⟶ quotient L.σY')
  hsec_over : ∀ c, sec c ≫ Q.sBase = 𝟙 (Spec (.of L.E.O'))
  hsec_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F])
    (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
    (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
    sec ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ = sec ⟨mkAdelicCusp 𝔫 g, hg⟩
  hodge : S7HodgeSheafOData L Q
  cuspMap : S7CuspMapOInput (s7ClosedBoundaryOfSections P Q sec hsec_over hsec_dia) hodge

namespace S7OLevelBoundaryData

variable {p : ℕ} [Fact p.Prime] {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- The closed cusp boundary of `Y_base` underlying `D`. -/
def closedBoundary (D : S7OLevelBoundaryData P L Q) :
    S7ClosedBoundaryO L.E.O' Q.sBase p 𝔫 D.sec :=
  s7ClosedBoundaryOfSections P Q D.sec D.hsec_over D.hsec_dia

/-- Flat base change of the `O_unr`-level package to `S7QuotientBoundarySheafData P L Q`. -/
def toQuotientBoundarySheafData (D : S7OLevelBoundaryData P L Q) :
    S7QuotientBoundarySheafData P L Q :=
  D.cuspMap.toQuotientBoundarySheafData P

@[simp]
theorem toQuotientBoundarySheafData_m (D : S7OLevelBoundaryData P L Q) :
    D.toQuotientBoundarySheafData.m = D.hodge.m := rfl

theorem toQuotientBoundarySheafData_ℰ (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) (r : Fin D.hodge.m) :
    D.toQuotientBoundarySheafData.ℰ R hpos r = D.hodge.ℰ_R' (extRing L.E R) r := rfl

/-- Every boundary point of the base change `Y_{R'}` (`R' = extRing L.E R`) lies over a point of
one of the cusp sections `D.sec c` of `Y_base`. -/
theorem fst_mem_iUnion_range_sec (D : S7OLevelBoundaryData P L Q)
    (R : Type) [CommRing R] [IsReduced R] [Nontrivial R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F))
    (y' : (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).Y)
    (hy' : y' ∈ Set.range (D.toQuotientBoundarySheafData.toBaseChangeInput R hpos).iBdry.base) :
    (pullback.fst Q.sBase
        (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' (extRing L.E R))))).base y' ∈
      ⋃ c : CuspPUnramFin p 𝔫, Set.range (D.sec c).base :=
  D.closedBoundary.fst_mem_iUnion_range_sec hy'

end S7OLevelBoundaryData

end OLevelBoundary

end Lib.HilbertModularForms.Silliman.ConstTerm
