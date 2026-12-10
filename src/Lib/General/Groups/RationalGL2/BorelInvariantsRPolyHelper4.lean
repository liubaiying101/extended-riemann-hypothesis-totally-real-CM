module

public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper3
import Mathlib.Tactic.Lemma

/-!
# Helper part 4 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

lemma rPolyInsert_comm₃ (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) (S₁ : Finset (Fin r₁)) (τ : Fin r₁)
    (j : ℤ) (a : gl2Fixed R (matrixCoordExtObj R R₀ r₂)) :
    (bTwistFunctor R j).map (embMulInvShortComplexHom R R₀ e S₁ τ a).τ₃ ≫
      (bTwistFunctor R j).map
        (eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁).symm)) =
    bTwistMap R (rPolyEmb R₀ R e (insert τ S₁) ≫ rPolyMulInv R₀ R ((insert τ S₁).map e) a) j := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  have h1 : ∀ (p : matrixCoordRing R₀ r₁) (d : charModule R j (-j)),
      ((bTwistFunctor R j).map (embMulInvShortComplexHom R R₀ e S₁ τ a).τ₃ ≫
        (bTwistFunctor R j).map
          (eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁).symm)))
          ((rPolyMk R₀ (insert τ S₁) p ⊗ₜ[R] d :
            rPolyBMod R R₀ r₁ (insert τ S₁) ⊗[R] charModule R j (-j)) :
            bTwist R (rPolyBMod R R₀ r₁ (insert τ S₁)) j) =
      (bTwistMap R (rPolyEmb R₀ R e (insert τ S₁) ≫
        rPolyMulInv R₀ R ((insert τ S₁).map e) a) j)
          ((rPolyMk R₀ (insert τ S₁) p ⊗ₜ[R] d :
            rPolyBMod R R₀ r₁ (insert τ S₁) ⊗[R] charModule R j (-j)) :
            bTwist R (rPolyBMod R R₀ r₁ (insert τ S₁)) j) := fun p d ↦ by
    let a' : matrixCoordRing R₀ r₂ := a.1
    let lhs₁ : rPolyRing R₀ r₂ (insert (e τ) (S₁.map e)) :=
      (eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁)))
        (rPolyMk R₀ ((insert τ S₁).map e) (matrixCoordEmbAlgHom R₀ e p))
    have hlhs₁ : lhs₁ = rPolyMk R₀ (insert (e τ) (S₁.map e)) (matrixCoordEmbAlgHom R₀ e p) :=
      rPolyBMod_eqToHom_mk R R₀ (Finset.map_insert e τ S₁) _
    let lhs₂ : rPolyRing R₀ r₂ ((insert τ S₁).map e) :=
      (eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁).symm))
        ((rPolyMk R₀ (insert (e τ) (S₁.map e)) a' * lhs₁ :
          rPolyRing R₀ r₂ (insert (e τ) (S₁.map e))) :
          rPolyBMod R R₀ r₂ (insert (e τ) (S₁.map e)))
    have hlhs₂ : lhs₂ =
        rPolyMk R₀ ((insert τ S₁).map e) (a' * matrixCoordEmbAlgHom R₀ e p) := by
      dsimp only [lhs₂]; rw [hlhs₁, ← map_mul]
      exact rPolyBMod_eqToHom_mk R R₀ (Finset.map_insert e τ S₁).symm _
    change (lhs₂ ⊗ₜ[R] d :
        rPolyBMod R R₀ r₂ ((insert τ S₁).map e) ⊗[R] charModule R j (-j)) =
      ((rPolyMk R₀ ((insert τ S₁).map e) a' *
        rPolyMk R₀ ((insert τ S₁).map e) (matrixCoordEmbAlgHom R₀ e p) :
        rPolyRing R₀ r₂ ((insert τ S₁).map e)) ⊗ₜ[R] d :
        rPolyBMod R R₀ r₂ ((insert τ S₁).map e) ⊗[R] charModule R j (-j))
    rw [hlhs₂, map_mul]
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => erw [map_add, map_add, hu, hv]
  | tmul u d =>
    induction u using Submodule.Quotient.induction_on with | _ p => exact h1 p d

noncomputable def h0TwistZeroIso (R : Type u) [CommRing R] (M : BMod R) :
    borelCohomology R (bTwist R M 0) 0 ≅ ModuleCat.of R (borelFixed R M) :=
  (borelCohomologyFunctor R 0).mapIso (bTwistZeroIso R M) ≪≫
    TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) M

lemma h0TwistZeroIso_nat (R : Type u) [CommRing R] {M N : BMod R} (g : M ⟶ N)
    (x : borelCohomology R (bTwist R M 0) 0) :
    (h0TwistZeroIso R N).hom (((borelCohomologyFunctor R 0).map (bTwistMap R g 0)).hom x) =
      g.fixedMap ((h0TwistZeroIso R M).hom x) := by
  have h1 := congrArg (fun φ : borelCohomology R (bTwist R M 0) 0 ⟶ _ ↦ φ.hom x)
    ((borelCohomologyFunctor R 0).congr_map (bTwistZeroIso_nat R g))
  have h2 := congrArg (fun φ : borelCohomology R M 0 ⟶ _ ↦
      φ.hom (((borelCohomologyFunctor R 0).map (bTwistZeroIso R M).hom).hom x))
    (TauCeti.Comodule.Cohomology.homologyMap_comp_cohomologyZeroIso_hom (R := R) (H := OB R) g)
  simp only [Functor.map_comp, ModuleCat.hom_comp] at h1 h2
  exact (congrArg (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OB R) N).hom.hom h1).trans h2

lemma rPolyBMod_eqToIso_inv_hom (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) (x : rPolyRing R₀ r A) :
    ((eqToIso (congrArg (rPolyBMod R R₀ r) h)).inv ((eqToIso (congrArg (rPolyBMod R R₀ r) h)).hom
      (x : rPolyBMod R R₀ r A))) = (x : rPolyBMod R R₀ r A) := by
  subst h; rfl

noncomputable def rPolyBMod_eqToIso_fixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B)
    (x : borelFixed R (rPolyBMod R R₀ r A)) : borelFixed R (rPolyBMod R R₀ r B) :=
  (eqToIso (congrArg (rPolyBMod R R₀ r) h)).hom.fixedMap x

noncomputable def rPolyPhi (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) :
    borelCohomology R (bTwist R (rPolyBMod R R₀ r B) 0) 0 →+ rPolyRing R₀ r A where
  toFun z := (eqToIso (congrArg (rPolyBMod R R₀ r) h)).inv ((h0TwistZeroIso R _).hom z).1
  map_zero' := by
    have hz : ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).hom (0 :
        borelCohomology R (bTwist R (rPolyBMod R R₀ r B) 0) 0)).1 =
        (0 : rPolyBMod R R₀ r B) := by
      rw [map_zero]; rfl
    rw [hz, map_zero]; rfl
  map_add' a b := by
    have ha : ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).hom (a + b)).1 =
        ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).hom a).1 +
          ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).hom b).1 := by
      rw [map_add]; rfl
    rw [ha, map_add]; rfl

lemma rPolyPhi_apply (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B)
    (z : borelCohomology R (bTwist R (rPolyBMod R R₀ r B) 0) 0) :
    rPolyPhi R R₀ h z =
      ((eqToIso (congrArg (rPolyBMod R R₀ r) h)).inv ((h0TwistZeroIso R _).hom z).1 :
        rPolyRing R₀ r A) := rfl

lemma rPolyPhi_apply_inv (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) (x : rPolyRing R₀ r A)
    (hx : (x : rPolyBMod R R₀ r A) ∈ borelFixed R (rPolyBMod R R₀ r A)) :
    rPolyPhi R R₀ h ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).inv
      (rPolyBMod_eqToIso_fixed R R₀ h ⟨x, hx⟩)) = x := by
  rw [rPolyPhi_apply]
  have hid : ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).hom
      ((h0TwistZeroIso R (rPolyBMod R R₀ r B)).inv
        (rPolyBMod_eqToIso_fixed R R₀ h ⟨x, hx⟩))).1 =
      (eqToIso (congrArg (rPolyBMod R R₀ r) h)).hom (x : rPolyBMod R R₀ r A) := by
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id, ModuleCat.id_apply]
    exact TauCeti.Comodule.Hom.fixedMap_apply _ _
  rw [hid]
  exact rPolyBMod_eqToIso_inv_hom R R₀ h x

lemma rPolyBMod_eqToIso_inv_mk (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) (p : matrixCoordRing R₀ r) :
    (eqToIso (congrArg (rPolyBMod R R₀ r) h)).inv (rPolyMk R₀ B p) = rPolyMk R₀ A p := by
  subst h; rfl

lemma rPolyPhi_eq_inv_fixedMap (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) {M : BMod R} (g : M ⟶ rPolyBMod R R₀ r B)
    (c : borelCohomology R (bTwist R M 0) 0) :
    rPolyPhi R R₀ h (((borelCohomologyFunctor R 0).map (bTwistMap R g 0)).hom c) =
      (eqToIso (congrArg (rPolyBMod R R₀ r) h)).inv (g ((h0TwistZeroIso R M).hom c).1) := by
  have hn := h0TwistZeroIso_nat R g c
  exact (rPolyPhi_apply R R₀ h _).trans (by rw [hn, TauCeti.Comodule.Hom.fixedMap_apply]; rfl)

lemma moduleIso_inv_hom_apply {R : Type u} [CommRing R] {M N : ModuleCat R}
    (e : M ≅ N) (x : M) : e.inv.hom (e.hom.hom x) = x := by
  rw [← ModuleCat.comp_apply, e.hom_inv_id, ModuleCat.id_apply]

lemma moduleIso_hom_inv_apply {R : Type u} [CommRing R] {M N : ModuleCat R}
    (e : M ≅ N) (y : N) : e.hom.hom (e.inv.hom y) = y := by
  rw [← ModuleCat.comp_apply, e.inv_hom_id, ModuleCat.id_apply]

lemma bTwistTwistIso_eqToHom_nat (R : Type u) [CommRing R] {M N : BMod R} (g : M ⟶ N)
    {k₁ k₂ : ℤ} (hk : 1 + k₁ = k₂) :
    bTwistMap R (bTwistMap R g 1) k₁ ≫
      ((bTwistTwistIso R N 1 k₁).trans (eqToIso (congrArg (bTwist R N) hk))).hom =
    ((bTwistTwistIso R M 1 k₁).trans (eqToIso (congrArg (bTwist R M) hk))).hom ≫
      bTwistMap R g k₂ := by
  rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, bTwistTwistIso_nat, Category.assoc,
    Category.assoc]
  congr 1
  subst hk
  simp

end

end BorelInvariantsRPolyHelper

end RationalGL2
