module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolUnitCocycleMaps
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux2
import Mathlib.Tactic.Lemma

/-!
# Local Frames of a Line Bundle and Their Transition Cocycle (Link 7b)

For a sheaf of modules `M` on a scheme `X` and a family of opens `U : ι → X.Opens`:

1. `PolFrames M U`: local generators `s i ∈ Γ(M, U i)` (every restriction freely generates).
2. `PolFrames.cocycle`: the multiplicative transition cocycle `g_{ij} s_i = s_j`.
3. `PolFrames.cocycle_eq_twist`: two systems of frames on the same family have cocycles differing
   by a twist.
4. `PolFrames.comap` / `cocycle_comap`: restriction of frames to a refinement.
5. `PolFrames.ofTriv`: frames from local trivializations.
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

/-- Two free generators of the sections of `M` over `W` differ by a unique unit. -/
lemma existsUnique_unit_smul_of_bijective {X : Scheme.{u}} (M : X.Modules) {W : X.Opens}
    (a b : Γ(M, W)) (ha : Function.Bijective fun r : Γ(X, W) ↦ r • a)
    (hb : Function.Bijective fun r : Γ(X, W) ↦ r • b) :
    ∃! r : Γ(X, W)ˣ, (r : Γ(X, W)) • a = b := by
  obtain ⟨c, hc⟩ := ha.2 b
  obtain ⟨d, hd⟩ := hb.2 a
  dsimp only at hc hd
  have hdc : d * c = 1 := ha.1 (by
    dsimp only
    rw [mul_smul, hc, hd, one_smul])
  refine ⟨⟨c, d, mul_comm c d ▸ hdc, hdc⟩, hc, fun r hr ↦ Units.ext ?_⟩
  exact ha.1 (hr.trans hc.symm)

/-- A system of local frames of `M` for the family `U`: sections `s i ∈ Γ(M, U i)` whose
restriction to every open `W ⊆ U i` freely generates `Γ(M, W)`. -/
structure PolFrames {X : Scheme.{u}} (M : X.Modules) {ι : Type u} (U : ι → X.Opens) where
  /-- The frame on `U i`. -/
  s : ∀ i, Γ(M, U i)
  bij : ∀ (i : ι) (W : X.Opens) (h : W ≤ U i),
    Function.Bijective fun r : Γ(X, W) ↦ r • M.presheaf.map (homOfLE h).op (s i)

namespace PolFrames

variable {X : Scheme.{u}} {M : X.Modules} {ι : Type u} {U : ι → X.Opens}

/-- The restriction of the frame `s i` to `W ⊆ U i`. -/
def sec (F : PolFrames M U) (i : ι) (W : X.Opens) (h : W ≤ U i) : Γ(M, W) :=
  M.presheaf.map (homOfLE h).op (F.s i)

lemma map_sec (F : PolFrames M U) (i : ι) {W V : X.Opens} (h : W ≤ U i) (h' : V ⟶ W) :
    M.presheaf.map h'.op (F.sec i W h) = F.sec i V (h'.le.trans h) := by
  dsimp only [sec]
  rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
  rfl

/-- The transition unit `g_{ij}` on `W ⊆ U i ⊓ U j`: `g_{ij} s_i = s_j`. -/
def unit (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
    Γ(X, W)ˣ :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose

lemma unit_smul (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j) :
    (F.unit W i j hi hj : Γ(X, W)) • F.sec i W hi = F.sec j W hj :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose_spec.1

lemma unit_unique (F : PolFrames M U) (W : X.Opens) (i j : ι) (hi : W ≤ U i) (hj : W ≤ U j)
    (r : Γ(X, W)ˣ) (hr : (r : Γ(X, W)) • F.sec i W hi = F.sec j W hj) :
    r = F.unit W i j hi hj :=
  (existsUnique_unit_smul_of_bijective M (F.sec i W hi) (F.sec j W hj) (F.bij i W hi)
    (F.bij j W hj)).choose_spec.2 r hr

lemma map_smul_sec (F : PolFrames M U) (i : ι) {W V : X.Opens} (h : W ≤ U i) (h' : V ⟶ W)
    (r : Γ(X, W)ˣ) :
    ((Units.map (X.presheaf.map h'.op).hom.toMonoidHom r : Γ(X, V)ˣ) : Γ(X, V)) •
        F.sec i V (h'.le.trans h) =
      M.presheaf.map h'.op ((r : Γ(X, W)) • F.sec i W h) := by
  rw [Scheme.Modules.map_smul, F.map_sec]
  rfl

/-- The multiplicative transition cocycle of a system of frames. -/
def cocycle (F : PolFrames M U) : UnitCocycle U where
  g := F.unit
  map_g h i j hi hj := F.unit_unique _ i j _ _ _ (by
    rw [F.map_smul_sec i hi h, F.unit_smul, F.map_sec])
  g_mul W i j k hi hj hk := F.unit_unique W i k hi hk _ (by
    rw [Units.val_mul, mul_comm, mul_smul, F.unit_smul, F.unit_smul])

/-- The unit `u_i` on `U i` comparing two systems of frames: `u_i s_i = s'_i`. -/
def changeUnit (F F' : PolFrames M U) (i : ι) : Γ(X, U i)ˣ :=
  (existsUnique_unit_smul_of_bijective M (F.sec i (U i) le_rfl) (F'.sec i (U i) le_rfl)
    (F.bij i (U i) le_rfl) (F'.bij i (U i) le_rfl)).choose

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

/-- Restriction of a system of frames to a refinement `W k ⊆ U (τ k)`. -/
def comap {κ : Type u} {W : κ → X.Opens} (F : PolFrames M U) (τ : κ → ι)
    (hle : ∀ k, W k ≤ U (τ k)) : PolFrames M W where
  s k := F.sec (τ k) (W k) (hle k)
  bij k V h := by
    have h1 := F.bij (τ k) V (h.trans (hle k))
    have h2 : M.presheaf.map (homOfLE h).op (F.sec (τ k) (W k) (hle k)) =
        M.presheaf.map (homOfLE (h.trans (hle k))).op (F.s (τ k)) :=
      F.map_sec (τ k) (hle k) (homOfLE h)
    rw [h2]
    exact h1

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

/-- Frames from local trivializations of `M`. -/
def ofTriv (t : ∀ i, SheafOfModules.unit (U i).toScheme.ringCatSheaf ≅ M.restrict (U i).ι) :
    PolFrames M U where
  s i := frameSection M (t i)
  bij i _ h := bijective_smul_frameSection M (t i) (homOfLE h)

end PolFrames

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
