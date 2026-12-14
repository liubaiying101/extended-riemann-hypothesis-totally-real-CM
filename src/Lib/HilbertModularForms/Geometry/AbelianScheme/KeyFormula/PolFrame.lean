module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolUnitCocycleMaps
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux2
public import Lib.HilbertModularForms.Geometry.Engine.PolFrame
import Mathlib.Tactic.Lemma

/-!
# Transition Cocycles of Local Frames of a Line Bundle (Link 7b)

Re-exports `PolFrames` and its `UnitCocycle`-free API from `Geometry.Engine.PolFrame` and provides
the multiplicative transition cocycle constructions:
1. `PolFrames.cocycle`: the multiplicative transition cocycle `g_{ij} s_i = s_j`.
2. `PolFrames.cocycle_eq_twist`: two systems of frames on the same family have cocycles differing
   by a twist.
3. `PolFrames.cocycle_comap`: compatibility of `cocycle` with restriction to a refinement.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

lemma UnitCocycle.ext' {X : Scheme.{u}} {ι : Type u} {U : ι → X.Opens} {G G' : UnitCocycle U}
    (h : ∀ (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j),
      G.g W i j hi hj = G'.g W i j hi hj) : G = G' := by
  cases G; cases G'
  simp only [UnitCocycle.mk.injEq]
  funext W i j hi hj
  exact h W i j hi hj

namespace PolFrames

variable {X : Scheme.{u}} {M : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- The multiplicative transition cocycle of a system of frames. -/
def cocycle (F : PolFrames M U) : UnitCocycle U where
  g := F.unit
  map_g h i j hi hj := F.unit_unique _ i j _ _ _ (by
    rw [F.map_smul_sec i hi h, F.unit_smul, F.map_sec])
  g_mul W i j k hi hj hk := F.unit_unique W i k hi hk _ (by
    rw [Units.val_mul, mul_comm, mul_smul, F.unit_smul, F.unit_smul])

lemma changeUnit_smul (F F' : PolFrames M U) (i : ι) (W : X.Opens) (h : W ≤ U i) :
    ((resUnit h (F.changeUnit F' i) : Γ(X, W)ˣ) : Γ(X, W)) • F.sec i W h = F'.sec i W h := by
  have h0 : (F.changeUnit F' i : Γ(X, U i)) • F.sec i (U i) le_rfl = F'.sec i (U i) le_rfl :=
    (existsUnique_unit_smul_of_bijective M (F.sec i (U i) le_rfl) (F'.sec i (U i) le_rfl)
      (F.bij i (U i) le_rfl) (F'.bij i (U i) le_rfl)).choose_spec.1
  have h1 := F.map_smul_sec i le_rfl (homOfLE h) (F.changeUnit F' i)
  rw [h0, F'.map_sec] at h1
  exact h1

/-- Two systems of frames on the same family have cocycles differing by a twist. -/
lemma cocycle_eq_twist (F F' : PolFrames M U) :
    F'.cocycle = F.cocycle.twist (F.changeUnit F') := by
  refine UnitCocycle.ext' fun W i j hi hj ↦ (F'.unit_unique W i j hi hj _ ?_).symm
  change ((F.unit W i j hi hj * resUnit hj (F.changeUnit F' j) *
    (resUnit hi (F.changeUnit F' i))⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) • F'.sec i W hi = F'.sec j W hj
  rw [← F.changeUnit_smul F' i W hi, ← mul_smul, ← Units.val_mul, inv_mul_cancel_right,
    mul_comm, Units.val_mul, mul_smul, F.unit_smul, F.changeUnit_smul]

lemma cocycle_comap {κ : Type u} {W : κ → X.Opens} (F : PolFrames M U) (τ : κ → ι)
    (hle : ∀ k, W k ≤ U (τ k)) : (F.comap τ hle).cocycle = F.cocycle.comap τ hle := by
  refine UnitCocycle.ext' fun V k l hk hl ↦ ((F.comap τ hle).unit_unique V k l hk hl _ ?_).symm
  have h := F.unit_smul V (τ k) (τ l) (hk.trans (hle k)) (hl.trans (hle l))
  have e1 : (F.comap τ hle).sec k V hk = F.sec (τ k) V (hk.trans (hle k)) :=
    F.map_sec (τ k) (hle k) (homOfLE hk)
  have e2 : (F.comap τ hle).sec l V hl = F.sec (τ l) V (hl.trans (hle l)) :=
    F.map_sec (τ l) (hle l) (homOfLE hl)
  rw [e1, e2]
  exact h

end PolFrames

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
