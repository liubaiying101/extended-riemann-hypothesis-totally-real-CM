module

public import Lib.General.Geometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Transition Cocycles of `New.LineBundle` as Scheme Sections

Extracts canonical transition sections `L.transSection i j : Γ(X, L.opens i ⊓ L.opens j)` from
`New.LineBundle.regular` via `New.PointFn.IsRegularOn.exists_ofSection`, proves injectivity of
`New.PointFn.ofSection` on `Γ(X, U)`, and establishes the cocycle laws and compatibility with
`one`, `mul`, `pull`, and `ProjSpace.hyperplaneBundle`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open New New.LineBundle New.PointFn New.ProjSpace

namespace Lib.HilbertModularForms.Geometry.Engine

/-- Two sections over an open `U` of a scheme agree if their induced `PointFn`s agree on all
ring-valued points landing in `U`. -/
theorem ofSection_injective_on {X : Scheme.{0}} {U : X.Opens} {s₁ s₂ : Γ(X, U)}
    (h : ∀ (A : CommRingCat.{0}) (t : Spec A ⟶ X),
      LandsIn t U → ofSection s₁ A t = ofSection s₂ A t) :
    s₁ = s₂ := by
  refine TopCat.Presheaf.section_ext X.sheaf _ _ _ fun x hx ↦ ?_
  change X.presheaf.germ U x hx s₁ = X.presheaf.germ U x hx s₂
  rw [← ofSection_fromSpecStalk hx, ← ofSection_fromSpecStalk hx]
  exact h _ _ (landsIn_fromSpecStalk hx)

/-- Canonical transition section `g_ij ∈ Γ(X, L.opens i ⊓ L.opens j)` representing `L.transition i j`. -/
def lineBundleTransSection {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i j : ι) :
    Γ(X, L.opens i ⊓ L.opens j) :=
  Classical.choose (L.regular i j).exists_ofSection

theorem ofSection_lineBundleTransSection {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι)
    (i j : ι) (A : CommRingCat.{0}) (t : Spec A ⟶ X)
    (ht : LandsIn t (L.opens i ⊓ L.opens j)) :
    ofSection (lineBundleTransSection L i j) A t = L.transition i j A t :=
  Classical.choose_spec (L.regular i j).exists_ofSection A t ht

theorem lineBundleTransSection_self {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι) (i : ι) :
    lineBundleTransSection L i i = 1 := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  rw [ofSection_lineBundleTransSection L i i A t ht,
    L.transition_self i A t (landsIn_inf.1 ht).1, ofSection_eq ht, map_one]

theorem lineBundleTransSection_trans {X : Scheme.{0}} {ι : Type} (L : LineBundle X ι)
    (i j k : ι) {U : X.Opens} (hi : U ≤ L.opens i) (hj : U ≤ L.opens j) (hk : U ≤ L.opens k) :
    X.presheaf.map (homOfLE (le_inf hi hj)).op (lineBundleTransSection L i j) *
      X.presheaf.map (homOfLE (le_inf hj hk)).op (lineBundleTransSection L j k) =
    X.presheaf.map (homOfLE (le_inf hi hk)).op (lineBundleTransSection L i k) := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  simp only [map_mul, Pi.mul_apply, ofSection_map _ _ ht]
  rw [ofSection_lineBundleTransSection L i j A t (ht.mono (le_inf hi hj)),
    ofSection_lineBundleTransSection L j k A t (ht.mono (le_inf hj hk)),
    ofSection_lineBundleTransSection L i k A t (ht.mono (le_inf hi hk))]
  exact L.transition_trans i j k A t (ht.mono hi) (ht.mono hj) (ht.mono hk)

theorem lineBundleTransSection_one {X : Scheme.{0}} (i j : Unit) :
    lineBundleTransSection (LineBundle.one (X := X)) i j = 1 := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  rw [ofSection_lineBundleTransSection _ i j A t ht, ofSection_eq ht, map_one]
  rfl

theorem lineBundleTransSection_mul {X : Scheme.{0}} {ι κ : Type}
    (L : LineBundle X ι) (M : LineBundle X κ) (i j : ι × κ) :
    lineBundleTransSection (L.mul M) i j =
      X.presheaf.map (homOfLE (inf_le_inf inf_le_left inf_le_left)).op
        (lineBundleTransSection L i.1 j.1) *
      X.presheaf.map (homOfLE (inf_le_inf inf_le_right inf_le_right)).op
        (lineBundleTransSection M i.2 j.2) := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  let s₁ : Γ(X, (L.mul M).opens i ⊓ (L.mul M).opens j) :=
    X.presheaf.map (homOfLE (show (L.mul M).opens i ⊓ (L.mul M).opens j ≤
      L.opens i.1 ⊓ L.opens j.1 from inf_le_inf inf_le_left inf_le_left)).op
      (lineBundleTransSection L i.1 j.1)
  let s₂ : Γ(X, (L.mul M).opens i ⊓ (L.mul M).opens j) :=
    X.presheaf.map (homOfLE (show (L.mul M).opens i ⊓ (L.mul M).opens j ≤
      M.opens i.2 ⊓ M.opens j.2 from inf_le_inf inf_le_right inf_le_right)).op
      (lineBundleTransSection M i.2 j.2)
  change ofSection (lineBundleTransSection (L.mul M) i j) A t = ofSection (s₁ * s₂) A t
  simp only [map_mul, Pi.mul_apply]
  dsimp only [s₁, s₂]
  rw [ofSection_map _ _ ht, ofSection_map _ _ ht,
    ofSection_lineBundleTransSection (L.mul M) i j A t ht,
    ofSection_lineBundleTransSection L i.1 j.1 A t (ht.mono (inf_le_inf inf_le_left inf_le_left)),
    ofSection_lineBundleTransSection M i.2 j.2 A t
      (ht.mono (inf_le_inf inf_le_right inf_le_right))]
  rfl

theorem lineBundleTransSection_pull {X Y : Scheme.{0}} {ι : Type}
    (L : LineBundle X ι) (p : Y ⟶ X) (i j : ι) :
    lineBundleTransSection (L.pull p) i j =
      p.appLE (L.opens i ⊓ L.opens j) ((L.pull p).opens i ⊓ (L.pull p).opens j)
        (by rw [Scheme.Hom.preimage_inf]; exact le_rfl)
        (lineBundleTransSection L i j) := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  rw [ofSection_lineBundleTransSection (L.pull p) i j A t ht, ofSection_appLE p _ _ ht]
  have htp : LandsIn (t ≫ p) (L.opens i ⊓ L.opens j) := by
    rw [landsIn_inf] at ht ⊢
    exact ⟨landsIn_preimage.1 ht.1, landsIn_preimage.1 ht.2⟩
  rw [ofSection_lineBundleTransSection L i j A (t ≫ p) htp]
  rfl

theorem lineBundleTransSection_hyperplaneBundle {T : Type} (i j : T) :
    lineBundleTransSection (ProjSpace.hyperplaneBundle T) i j =
      (ProjSpace T).presheaf.map (homOfLE inf_le_left).op (ProjSpace.coordSection i j) := by
  refine ofSection_injective_on fun A t ht ↦ ?_
  rw [ofSection_lineBundleTransSection _ i j A t ht]
  erw [ofSection_map (ProjSpace.coordSection i j) _ ht]
  rfl

end Lib.HilbertModularForms.Geometry.Engine
