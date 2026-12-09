module

public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
import Mathlib.Tactic.Lemma

/-!
# Global Derivations of the Structure Sheaf `PolDer R X` (Link 7b)

For a scheme `X` over `Spec R`:

1. `PolDer R X`: compatible families of `R`-linear derivations `Γ(X, W) → Γ(X, W)` over all opens
   `W ⊆ X`, i.e. global sections of the relative tangent sheaf `𝒯_{X/R}`.
2. The `R`-module structure on `PolDer R X`.
3. `PolDer.dlog`: the logarithmic derivative `u ↦ D(u) / u` of a unit, with its multiplicativity
   and restriction compatibility.
4. `PolDer.IsRelated f D D'`: the derivation `D'` on `Y` extends `D` along `f : Y ⟶ X`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

universe u

/-- The base ring map `R → Γ(X, W)` of a scheme `X` over `Spec R`. -/
abbrev baseSec (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    (W : X.Opens) : R →+* Γ(X, W) :=
  ((X.baseRingToStructurePresheaf R).app (op W)).hom

lemma map_baseSec (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    {W V : X.Opens} (i : V ⟶ W) (r : R) :
    X.presheaf.map i.op (baseSec R X W r) = baseSec R X V r :=
  (congrArg (fun φ ↦ φ.hom r) ((X.baseRingToStructurePresheaf R).naturality i.op)).symm

/-- A global `R`-derivation of the structure sheaf of a scheme `X` over `Spec R`: a compatible
family of `R`-linear derivations `Γ(X, W) → Γ(X, W)` for all opens `W ⊆ X`. -/
@[ext]
structure PolDer (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] where
  /-- The derivation on sections over `W`. -/
  d : ∀ W : X.Opens, Γ(X, W) →+ Γ(X, W)
  d_mul : ∀ (W : X.Opens) (a b : Γ(X, W)), d W (a * b) = a * d W b + b * d W a
  d_map : ∀ {W V : X.Opens} (i : V ⟶ W) (a : Γ(X, W)),
    d V (X.presheaf.map i.op a) = X.presheaf.map i.op (d W a)
  d_base : ∀ (W : X.Opens) (r : R), d W (baseSec R X W r) = 0

namespace PolDer

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

instance : Zero (PolDer R X) :=
  ⟨{ d := fun _ ↦ 0
     d_mul := fun _ _ _ ↦ by simp
     d_map := fun _ _ ↦ by simp
     d_base := fun _ _ ↦ rfl }⟩

instance : Add (PolDer R X) :=
  ⟨fun D E ↦
    { d := fun W ↦ D.d W + E.d W
      d_mul := fun W a b ↦ by
        simp only [AddMonoidHom.add_apply, D.d_mul, E.d_mul]; ring
      d_map := fun i a ↦ by
        simp only [AddMonoidHom.add_apply, D.d_map, E.d_map, map_add]
      d_base := fun W r ↦ by
        simp only [AddMonoidHom.add_apply, D.d_base, E.d_base, add_zero] }⟩

instance : Neg (PolDer R X) :=
  ⟨fun D ↦
    { d := fun W ↦ -D.d W
      d_mul := fun W a b ↦ by
        simp only [AddMonoidHom.neg_apply, D.d_mul]; ring
      d_map := fun i a ↦ by
        simp only [AddMonoidHom.neg_apply, D.d_map, map_neg]
      d_base := fun W r ↦ by
        simp only [AddMonoidHom.neg_apply, D.d_base, neg_zero] }⟩

instance : SMul R (PolDer R X) :=
  ⟨fun r D ↦
    { d := fun W ↦
        { toFun := fun a ↦ baseSec R X W r * D.d W a
          map_zero' := by rw [map_zero, mul_zero]
          map_add' := fun a b ↦ by rw [map_add, mul_add] }
      d_mul := fun W a b ↦ by
        change baseSec R X W r * D.d W (a * b) =
          a * (baseSec R X W r * D.d W b) + b * (baseSec R X W r * D.d W a)
        rw [D.d_mul]; ring
      d_map := fun {W V} i a ↦ by
        change baseSec R X V r * D.d V (X.presheaf.map i.op a) =
          X.presheaf.map i.op (baseSec R X W r * D.d W a)
        rw [D.d_map, map_mul, map_baseSec R X i r]
      d_base := fun W s ↦ by
        change baseSec R X W r * D.d W (baseSec R X W s) = 0
        rw [D.d_base, mul_zero] }⟩

@[simp] lemma zero_d (W : X.Opens) (a : Γ(X, W)) : (0 : PolDer R X).d W a = 0 := rfl

@[simp] lemma add_d (D E : PolDer R X) (W : X.Opens) (a : Γ(X, W)) :
    (D + E).d W a = D.d W a + E.d W a := rfl

@[simp] lemma neg_d (D : PolDer R X) (W : X.Opens) (a : Γ(X, W)) :
    (-D).d W a = -D.d W a := rfl

@[simp] lemma smul_d (r : R) (D : PolDer R X) (W : X.Opens) (a : Γ(X, W)) :
    (r • D).d W a = baseSec R X W r * D.d W a := rfl

lemma ext' {D E : PolDer R X} (h : ∀ (W : X.Opens) (a : Γ(X, W)), D.d W a = E.d W a) : D = E :=
  PolDer.ext (funext fun W ↦ AddMonoidHom.ext (h W))

instance : AddCommGroup (PolDer R X) where
  add_assoc D E F := ext' fun W a ↦ by simp only [add_d, add_assoc]
  zero_add D := ext' fun W a ↦ by simp only [add_d, zero_d, zero_add]
  add_zero D := ext' fun W a ↦ by simp only [add_d, zero_d, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel D := ext' fun W a ↦ by simp only [add_d, neg_d, zero_d, neg_add_cancel]
  add_comm D E := ext' fun W a ↦ by simp only [add_d, add_comm]

instance : Module R (PolDer R X) where
  one_smul D := ext' fun W a ↦ by simp only [smul_d, map_one, one_mul]
  mul_smul r s D := ext' fun W a ↦ by simp only [smul_d, map_mul, mul_assoc]
  smul_zero r := ext' fun W a ↦ by simp only [smul_d, zero_d, mul_zero]
  smul_add r D E := ext' fun W a ↦ by simp only [smul_d, add_d, mul_add]
  add_smul r s D := ext' fun W a ↦ by simp only [smul_d, add_d, map_add, add_mul]
  zero_smul D := ext' fun W a ↦ by simp only [smul_d, zero_d, map_zero, zero_mul]

lemma d_one (D : PolDer R X) (W : X.Opens) : D.d W 1 = 0 := by
  have h := D.d_mul W 1 1
  rw [mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The logarithmic derivative `D(u) / u` of a unit `u` on `W`. -/
def dlog (D : PolDer R X) (W : X.Opens) (u : Γ(X, W)ˣ) : Γ(X, W) :=
  D.d W (u : Γ(X, W)) * ((u⁻¹ : Γ(X, W)ˣ) : Γ(X, W))

lemma dlog_mul (D : PolDer R X) (W : X.Opens) (u v : Γ(X, W)ˣ) :
    D.dlog W (u * v) = D.dlog W u + D.dlog W v := by
  have hu : (u : Γ(X, W)) * ((u⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) = 1 := u.mul_inv
  have hv : (v : Γ(X, W)) * ((v⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) = 1 := v.mul_inv
  simp only [dlog, Units.val_mul, mul_inv_rev, D.d_mul]
  calc ((u : Γ(X, W)) * D.d W v + v * D.d W u) * (((v⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) * (u⁻¹ : Γ(X, W)ˣ))
      = ((u : Γ(X, W)) * (u⁻¹ : Γ(X, W)ˣ)) * (D.d W v * (v⁻¹ : Γ(X, W)ˣ)) +
        ((v : Γ(X, W)) * (v⁻¹ : Γ(X, W)ˣ)) * (D.d W u * (u⁻¹ : Γ(X, W)ˣ)) := by ring
    _ = D.d W u * (u⁻¹ : Γ(X, W)ˣ) + D.d W v * (v⁻¹ : Γ(X, W)ˣ) := by
      rw [hu, hv, one_mul, one_mul, add_comm]

lemma dlog_one (D : PolDer R X) (W : X.Opens) : D.dlog W 1 = 0 := by
  simp only [dlog, Units.val_one, D.d_one, zero_mul]

lemma dlog_inv (D : PolDer R X) (W : X.Opens) (u : Γ(X, W)ˣ) :
    D.dlog W u⁻¹ = -D.dlog W u := by
  have h := D.dlog_mul W u u⁻¹
  rw [mul_inv_cancel, dlog_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma dlog_map (D : PolDer R X) {W V : X.Opens} (i : V ⟶ W) (u : Γ(X, W)ˣ) :
    D.dlog V (Units.map (X.presheaf.map i.op).hom.toMonoidHom u) =
      X.presheaf.map i.op (D.dlog W u) := by
  simp only [dlog, map_mul, ← D.d_map]
  rfl

lemma dlog_add (D E : PolDer R X) (W : X.Opens) (u : Γ(X, W)ˣ) :
    (D + E).dlog W u = D.dlog W u + E.dlog W u := by
  simp only [dlog, add_d, add_mul]

lemma dlog_smul (r : R) (D : PolDer R X) (W : X.Opens) (u : Γ(X, W)ˣ) :
    (r • D).dlog W u = baseSec R X W r * D.dlog W u := by
  simp only [dlog, smul_d, mul_assoc]

/-- `D'` on `Y` extends `D` on `X` along `f : Y ⟶ X`: `D' (f^♯ a) = f^♯ (D a)`. -/
def IsRelated {R' : Type u} [CommRing R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    (f : Y ⟶ X) (D : PolDer R X) (D' : PolDer R' Y) : Prop :=
  ∀ (W : X.Opens) (a : Γ(X, W)), D'.d (f ⁻¹ᵁ W) (f.app W a) = f.app W (D.d W a)

lemma IsRelated.dlog {R' : Type u} [CommRing R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {f : Y ⟶ X} {D : PolDer R X} {D' : PolDer R' Y} (h : IsRelated f D D') (W : X.Opens)
    (u : Γ(X, W)ˣ) :
    D'.dlog (f ⁻¹ᵁ W) (Units.map (f.app W).hom.toMonoidHom u) = f.app W (D.dlog W u) := by
  simp only [PolDer.dlog, map_mul, ← h W]
  rfl

end PolDer

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
