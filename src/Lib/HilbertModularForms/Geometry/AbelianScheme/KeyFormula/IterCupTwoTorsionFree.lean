module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechBaseChangeDef
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.CechCupChangeBase
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.AbelianTopCohomologyNonzero
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxVanishing
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1UpperBound
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Iterated Čech Cup Product for 2-Torsion-Free Top Cohomology

Generalizes `iterCupExt`, `exposedIterCupExt`, and residue-field base-change injectivity from
`IsUnit (2 : R)` to arbitrary commutative rings `R` where `H^d(X, 𝒪_X)` is 2-torsion-free
(`∀ y, y + y = 0 → y = 0`), requiring NO `IsUnit (2 : K)` on residue fields `K` (including char 2)!
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

attribute [local instance] unitCohModule

section SwapAndAlternating

variable (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]

/-- Swapping any two distinct coordinates negates `iterCupRing` (characteristic-free). -/
lemma iterCupRing_swap {d : ℕ} (i j : Fin d) (hij : i ≠ j)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupRing R X d (x ∘ Equiv.swap i j) = -iterCupRing R X d x := by
  suffices hlt : ∀ (dist : ℕ) (a b : Fin d)
      (y : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1),
      (a : ℕ) < (b : ℕ) → (b : ℕ) - (a : ℕ) = dist →
      iterCupRing R X d (y ∘ Equiv.swap a b) = -iterCupRing R X d y by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt ((j : ℕ) - (i : ℕ)) i j x h rfl
    · rw [Equiv.swap_comm]
      exact hlt ((i : ℕ) - (j : ℕ)) j i x h rfl
  intro dist
  induction dist with
  | zero => intro a b _ hlt hsub; omega
  | succ m ih =>
    intro a b y hlt hsub
    cases m with
    | zero =>
      have hb : (b : ℕ) = (a : ℕ) + 1 := by omega
      have hsw := iterCupRing_swap_adj R X (a : ℕ) (by omega) y
      have ha_eq : (⟨(a : ℕ), by omega⟩ : Fin d) = a := Fin.ext rfl
      have hb_eq : (⟨(a : ℕ) + 1, by omega⟩ : Fin d) = b := Fin.ext hb.symm
      rwa [ha_eq, hb_eq] at hsw
    | succ m' =>
      have ha1_lt : (a : ℕ) + 1 < d := by omega
      let a' : Fin d := ⟨(a : ℕ) + 1, ha1_lt⟩
      have hab_ne : a ≠ b := Fin.ne_of_lt hlt
      have ha'b_ne : a' ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega
      have haa'_ne : a ≠ a' := by intro h; have := congrArg Fin.val h; dsimp [a'] at this; omega
      have hcomp : y ∘ Equiv.swap a b =
          ((y ∘ Equiv.swap a a') ∘ Equiv.swap a' b) ∘ Equiv.swap a a' := by
        ext k
        simp only [Function.comp_apply]
        by_cases hka : k = a
        · subst hka
          rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hab_ne.symm ha'b_ne.symm]
        · by_cases hka' : k = a'
          · subst hka'
            rw [Equiv.swap_apply_of_ne_of_ne haa'_ne.symm ha'b_ne, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne haa'_ne hab_ne, Equiv.swap_apply_left]
          · by_cases hkb : k = b
            · subst hkb
              rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab_ne.symm ha'b_ne.symm,
                Equiv.swap_apply_right, Equiv.swap_apply_right]
            · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, Equiv.swap_apply_of_ne_of_ne hka hka',
                Equiv.swap_apply_of_ne_of_ne hka' hkb, Equiv.swap_apply_of_ne_of_ne hka hka']
      rw [hcomp]
      have h1 := iterCupRing_swap_adj R X (a : ℕ) ha1_lt ((y ∘ Equiv.swap a a') ∘ Equiv.swap a' b)
      have ha_eq : (⟨(a : ℕ), by omega⟩ : Fin d) = a := Fin.ext rfl
      rw [ha_eq] at h1
      change iterCupRing R X d (((y ∘ Equiv.swap a a') ∘ Equiv.swap a' b) ∘ Equiv.swap a a') = _ at h1
      rw [h1, ih a' b (y ∘ Equiv.swap a a') (by dsimp [a']; omega) (by dsimp [a']; omega)]
      have h2 := iterCupRing_swap_adj R X (a : ℕ) ha1_lt y
      rw [ha_eq] at h2
      change iterCupRing R X d (y ∘ Equiv.swap a a') = -iterCupRing R X d y at h2
      rw [h2, neg_neg]

/-- If `H^d(X, 𝒪_X)` is 2-torsion-free, `iterCupRing R X d` vanishes whenever two entries coincide. -/
lemma iterCupRing_eq_zero_of_eq_of_tf {d : ℕ}
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    {i j : Fin d} (hij : i ≠ j) (hx : x i = x j) :
    iterCupRing R X d x = 0 := by
  have hfix : x ∘ Equiv.swap i j = x := by
    ext k
    simp only [Function.comp_apply]
    by_cases hki : k = i
    · subst hki; rw [Equiv.swap_apply_left, hx]
    · by_cases hkj : k = j
      · subst hkj; rw [Equiv.swap_apply_right, hx]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hneg := iterCupRing_swap R X i j hij x
  rw [hfix] at hneg
  exact htf _ (add_eq_zero_iff_eq_neg.mpr hneg)

/-- Alternating `R`-multilinear iterated cup product when `H^d(X, 𝒪_X)` is 2-torsion-free. -/
def iterCupAltOfTF (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0) :
    AlternatingMap R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
      (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) (Fin d) where
  toFun := iterCupRing R X d
  map_update_add' := fun x i a b ↦ by convert iterCupRing_update_add R X d x i a b
  map_update_smul' := fun x i c a ↦ by convert iterCupRing_update_smul R X d x i c a
  map_eq_zero_of_eq' := fun x {_ _} hx hij ↦ iterCupRing_eq_zero_of_eq_of_tf R X htf x hij hx

/-- Induced `R`-linear map `⋀[R]^d H¹(X, 𝒪) →ₗ[R] H^d(X, 𝒪)` when `H^d(X, 𝒪)` is 2-torsion-free. -/
def iterCupExtOfTF (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0) :
    (⋀[R]^d (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)) →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) d :=
  exteriorPower.alternatingMapLinearEquiv (R := R) (n := d) (iterCupAltOfTF R X d htf)

@[simp]
lemma iterCupExtOfTF_ιMulti (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupExtOfTF R X d htf (exteriorPower.ιMulti R d x) = iterCupRing R X d x :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (iterCupAltOfTF R X d htf) x

/-- Exposed exterior iterated cup product `⋀[R]^d H¹(X, 𝒪) →ₗ[R] H^d(X, 𝒪)` when `H^d(X, 𝒪)` is
2-torsion-free. -/
def exposedIterCupExtOfTF (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0) :
    ⋀[R]^d (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) d :=
  (cohTwist R X d).toLinearMap ∘ₗ iterCupExtOfTF R X d htf ∘ₗ
    exteriorPower.map d (cohTwist R X 1).symm.toLinearMap

lemma exposedIterCupExtOfTF_ιMulti (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    exposedIterCupExtOfTF R X d htf (exteriorPower.ιMulti R d x) = exposedIterCupRing R X d x := by
  change cohTwist R X d (iterCupExtOfTF R X d htf
    (exteriorPower.map d (cohTwist R X 1).symm.toLinearMap (exteriorPower.ιMulti R d x))) = _
  rw [exteriorPower.map_apply_ιMulti, iterCupExtOfTF_ιMulti]
  rfl

end SwapAndAlternating

section PullbackAndBaseChange

lemma exposedCechPullbackHom_iterCupExtOfTF (R : Type) [CommRing R] {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (d : ℕ)
    (htfX : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0)
    (htfY : ∀ y : Cohomology (SheafOfModules.unit Y.ringCatSheaf) d, y + y = 0 → y = 0) :
    (exposedCechPullbackHom R f d).comp (exposedIterCupExtOfTF R Y d htfY) =
      (exposedIterCupExtOfTF R X d htfX).comp (exteriorPower.map d (exposedCechPullbackHom R f 1)) := by
  apply (exteriorPower.alternatingMapLinearEquiv (R := R)
    (M := Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1)
    (N := Cohomology (SheafOfModules.unit X.ringCatSheaf) d) (n := d)).symm.injective
  ext x
  simp only [exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
    LinearMap.comp_apply, exposedIterCupExtOfTF_ιMulti, exteriorPower.map_apply_ιMulti]
  exact exposedCechPullbackHom_iterCupRing R f d x

/-- Multilinear formula for `exposedIterCupRing` after base change — requires NO 2-torsion-freeness
on the target `R'` (valid over char 2 residue fields!). -/
theorem cechPullbackBaseChange_iterCupExtOfTF_ιMulti
    (R R' : Type) [CommRing R] [CommRing R'] [Algebra R R']
    {X Y : Scheme.{0}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R'))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R'))]
    (g : Y ⟶ X)
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (d : ℕ)
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) d, y + y = 0 → y = 0)
    (v : Fin d → R' ⊗[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    cechPullbackBaseChange R R' g H d
        (((exposedIterCupExtOfTF R X d htf).baseChange R')
          ((TauCeti.exteriorPower.equivBaseChange R' d) (exteriorPower.ιMulti R' d v))) =
      exposedIterCupRing R' Y d (fun i ↦ cechPullbackBaseChange R R' g H 1 (v i)) := by
  let M1 := Cohomology (SheafOfModules.unit X.ringCatSheaf) 1
  let Φ : ⋀[R']^d (R' ⊗[R] M1) →ₗ[R'] Cohomology (SheafOfModules.unit Y.ringCatSheaf) d :=
    (cechPullbackBaseChange R R' g H d).comp
      (((exposedIterCupExtOfTF R X d htf).baseChange R').comp
        (TauCeti.exteriorPower.equivBaseChange R' d).toLinearMap)
  let F₁ (w : Fin d → R' ⊗[R] M1) : Cohomology (SheafOfModules.unit Y.ringCatSheaf) d :=
    Φ (exteriorPower.ιMulti R' d w)
  let F₂ (w : Fin d → R' ⊗[R] M1) : Cohomology (SheafOfModules.unit Y.ringCatSheaf) d :=
    exposedIterCupRing R' Y d (fun i ↦ cechPullbackBaseChange R R' g H 1 (w i))
  have hF₁_add (w : Fin d → R' ⊗[R] M1) (i : Fin d) (a b : R' ⊗[R] M1) :
      F₁ (Function.update w i (a + b)) = F₁ (Function.update w i a) + F₁ (Function.update w i b) := by
    dsimp only [F₁]
    rw [AlternatingMap.map_update_add, map_add]
  have hF₁_smul (w : Fin d → R' ⊗[R] M1) (i : Fin d) (c : R') (a : R' ⊗[R] M1) :
      F₁ (Function.update w i (c • a)) = c • F₁ (Function.update w i a) := by
    dsimp only [F₁]
    rw [AlternatingMap.map_update_smul, _root_.map_smul]
  have hF₂_add (w : Fin d → R' ⊗[R] M1) (i : Fin d) (a b : R' ⊗[R] M1) :
      F₂ (Function.update w i (a + b)) = F₂ (Function.update w i a) + F₂ (Function.update w i b) := by
    have hcomp (z : R' ⊗[R] M1) :
        (fun k ↦ (cohTwist R' Y 1).symm
            (cechPullbackBaseChange R R' g H 1 (Function.update w i z k))) =
          Function.update
            (fun k ↦ (cohTwist R' Y 1).symm (cechPullbackBaseChange R R' g H 1 (w k))) i
            ((cohTwist R' Y 1).symm (cechPullbackBaseChange R R' g H 1 z)) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    dsimp only [F₂, exposedIterCupRing]
    rw [hcomp, hcomp, hcomp, map_add, map_add]
    exact (congrArg (cohTwist R' Y d) (iterCupRing_update_add R' Y d _ i _ _)).trans
      (map_add _ _ _)
  have hF₂_smul (w : Fin d → R' ⊗[R] M1) (i : Fin d) (c : R') (a : R' ⊗[R] M1) :
      F₂ (Function.update w i (c • a)) = c • F₂ (Function.update w i a) := by
    have hcomp (z : R' ⊗[R] M1) :
        (fun k ↦ (cohTwist R' Y 1).symm
            (cechPullbackBaseChange R R' g H 1 (Function.update w i z k))) =
          Function.update
            (fun k ↦ (cohTwist R' Y 1).symm (cechPullbackBaseChange R R' g H 1 (w k))) i
            ((cohTwist R' Y 1).symm (cechPullbackBaseChange R R' g H 1 z)) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    dsimp only [F₂, exposedIterCupRing]
    rw [hcomp, hcomp, _root_.map_smul, _root_.map_smul]
    exact (congrArg (cohTwist R' Y d) (iterCupRing_update_smul R' Y d _ i c _)).trans
      ((cohTwist R' Y d).map_smul c _)
  have hpure : ∀ x : Fin d → M1, F₁ (fun i ↦ (1 : R') ⊗ₜ[R] x i) = F₂ (fun i ↦ (1 : R') ⊗ₜ[R] x i) := by
    intro x
    change Φ (exteriorPower.ιMulti R' d (fun i ↦ (1 : R') ⊗ₜ[R] x i)) =
      exposedIterCupRing R' Y d (fun i ↦ cechPullbackBaseChange R R' g H 1 ((1 : R') ⊗ₜ[R] x i))
    have heqv : (TauCeti.exteriorPower.equivBaseChange R' d)
        (exteriorPower.ιMulti R' d (fun i ↦ (1 : R') ⊗ₜ[R] x i)) =
        (1 : R') ⊗ₜ[R] exteriorPower.ιMulti R d x := by
      apply (TauCeti.exteriorPower.equivBaseChange R' d).symm.injective
      rw [LinearEquiv.symm_apply_apply,
        TauCeti.exteriorPower.equivBaseChange_symm_tmul_ιMulti, one_smul]
    dsimp only [Φ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [heqv, LinearMap.baseChange_tmul, exposedIterCupExtOfTF_ιMulti, cechPullbackBaseChange_tmul,
      one_smul]
    have hpull : @exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
          (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) d
          (exposedIterCupRing R X d x) =
        @exposedIterCupRing R _ Y (overOfBaseChange R R' (Y := Y)) _
          (isSeparatedOfBaseChange R R' (Y := Y)) d
          (fun i ↦ @exposedCechPullbackHom R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
            (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) 1 (x i)) :=
      @exposedCechPullbackHom_iterCupRing R _ Y X (overOfBaseChange R R' (Y := Y)) _ _ _
        (isSeparatedOfBaseChange R R' (Y := Y)) _ g (isOverOfBaseChange R R' g H) d x
    rw [hpull, exposedIterCupRing_changeBase (X := Y) R R' (overOfBaseChange R R') inferInstance
      (isSeparatedOfBaseChange R R') inferInstance d]
    congr 1; ext i
    rw [cechPullbackBaseChange_tmul, one_smul]
  suffices hall : ∀ (k : ℕ) (w : Fin d → R' ⊗[R] M1),
      (∀ i : Fin d, k ≤ i.1 → ∃ x : M1, w i = (1 : R') ⊗ₜ[R] x) → F₁ w = F₂ w by
    exact hall d v (fun i hi ↦ absurd hi (not_le.mpr i.2))
  intro k
  induction k with
  | zero =>
    intro w hw
    choose x hx using fun i : Fin d ↦ hw i (Nat.zero_le _)
    have hweq : w = fun i ↦ (1 : R') ⊗ₜ[R] x i := funext hx
    rw [hweq]; exact hpure x
  | succ k ih =>
    intro w hw
    by_cases hk : k < d
    · let i₀ : Fin d := ⟨k, hk⟩
      have hupd_self : Function.update w i₀ (w i₀) = w := Function.update_eq_self i₀ w
      rw [← hupd_self]
      generalize w i₀ = z
      induction z using TensorProduct.inductionOn with
      | add a b ha hb => rw [hF₁_add, hF₂_add, ha, hb]
      | tmul r' m =>
        rw [show r' ⊗ₜ[R] m = r' • ((1 : R') ⊗ₜ[R] m) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one],
          hF₁_smul, hF₂_smul]
        congr 1
        refine ih (Function.update w i₀ ((1 : R') ⊗ₜ[R] m)) fun i hi ↦ ?_
        by_cases hEq : i = i₀
        · subst hEq; exact ⟨m, by simp⟩
        · have hlt : k + 1 ≤ i.1 := by
            have : i.1 ≠ k := fun h ↦ hEq (Fin.ext h)
            omega
          simpa [hEq] using hw i hlt
    · exact ih w fun i hi ↦ hw i (by omega)

private lemma iterCupRing_eq_iterCup (K : Type) [Field K] (X : Scheme.{0}) [X.Over (Spec (.of K))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of K))] (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupRing K X d x = iterCup K X d x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [iterCupRing, iterCup, ih]

/-- **Characteristic-free residue-field injectivity**: for any field `K` (EVEN `char K = 2`!), if
`Ap / Spec K` is an abelian scheme of relative dimension `g` pulling back `X / Spec R` along
`R →+* K`, and `H¹` satisfies base change, then `(exposedIterCupExtOfTF R X g htf).baseChange K`
is INJECTIVE! -/
theorem exposedIterCupExtOfTF_baseChange_injective_field
    (R K : Type) [CommRing R] [Field K] [Algebra R K]
    {X : Scheme.{0}} [X.Over (Spec (.of R))] [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]
    (Ap : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g Ap.toOver.hom]
    (g_p : Ap.toScheme ⟶ X)
    (Hp : letI : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
      IsPullback g_p (Ap.toScheme ↘ Spec (.of K)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R K))))
    (htf : ∀ y : Cohomology (SheafOfModules.unit X.ringCatSheaf) g, y + y = 0 → y = 0)
    (hb1 : letI : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
      have : CompactSpace Ap.toScheme := QuasiCompact.compactSpace_of_compactSpace Ap.toOver.hom
      have : IsSeparated (Ap.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated Ap.toOver.hom)
      Function.Bijective (cechPullbackBaseChange R K g_p Hp 1)) :
    Function.Injective ((exposedIterCupExtOfTF R X g htf).baseChange K) := by
  let _ : Ap.toScheme.Over (Spec (.of K)) := ⟨Ap.toOver.hom⟩
  have : CompactSpace Ap.toScheme := QuasiCompact.compactSpace_of_compactSpace Ap.toOver.hom
  have : IsSeparated (Ap.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated Ap.toOver.hom)
  let e1 : (K ⊗[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) ≃ₗ[K]
      Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1 :=
    LinearEquiv.ofBijective _ hb1
  have hdim : Module.finrank K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1) = g :=
    finrank_cohomology_one_abelian_field K Ap g
  have : Module.Finite K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1) :=
    (finite_and_finrank_cohomology_one_abelian_field_le K Ap g
      (subsingleton_cohomology_unit_abelian_of_gt_dim_field K Ap g)).1
  let bAp : Module.Basis (Fin g) K (Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) 1) :=
    Module.finBasisOfFinrankEq K _ hdim
  let b : Module.Basis (Fin g) K (K ⊗[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    bAp.map e1.symm
  let Φ : ⋀[K]^g (K ⊗[R] Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) →ₗ[K]
      Cohomology (SheafOfModules.unit Ap.toScheme.ringCatSheaf) g :=
    (cechPullbackBaseChange R K g_p Hp g).comp
      (((exposedIterCupExtOfTF R X g htf).baseChange K).comp
        (TauCeti.exteriorPower.equivBaseChange K g).toLinearMap)
  have hΦ_ne : Φ (exteriorPower.ιMulti K g b) ≠ 0 := by
    have heq := cechPullbackBaseChange_iterCupExtOfTF_ιMulti R K g_p Hp g htf b
    have hcb : (fun i ↦ cechPullbackBaseChange R K g_p Hp 1 (b i)) = bAp := by
      ext i; exact e1.apply_symm_apply (bAp i)
    change cechPullbackBaseChange R K g_p Hp g
        (((exposedIterCupExtOfTF R X g htf).baseChange K)
          ((TauCeti.exteriorPower.equivBaseChange K g) (exteriorPower.ιMulti K g b))) ≠ 0
    rw [heq, hcb]
    dsimp only [exposedIterCupRing]
    intro h0
    have h1 := (cohTwist K Ap.toScheme g).injective (h0.trans (map_zero _).symm)
    rw [iterCupRing_eq_iterCup] at h1
    have hli : LinearIndependent K (fun k ↦ (cohTwist K Ap.toScheme 1).symm (bAp k)) :=
      bAp.linearIndependent.map' (cohTwist K Ap.toScheme 1).symm.toLinearMap
        (cohTwist K Ap.toScheme 1).symm.ker
    exact KeyFormulaField.iterCup_ne_zero_of_linearIndependent K Ap g _ hli h1
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro ω hω
    let c : K := b.exteriorPowerTopEquiv ω
    have hω_eq : ω = c • exteriorPower.ιMulti K g b := by
      apply b.exteriorPowerTopEquiv.injective
      rw [_root_.map_smul, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, b.det_self,
        smul_eq_mul, mul_one]
    rw [hω_eq, _root_.map_smul] at hω
    have hc0 : c = 0 := (smul_eq_zero.mp hω).resolve_right hΦ_ne
    rw [hω_eq, hc0, zero_smul]
  have hcomp_inj : Function.Injective
      ((cechPullbackBaseChange R K g_p Hp g).comp ((exposedIterCupExtOfTF R X g htf).baseChange K)) := by
    intro u₁ u₂ hu
    apply (TauCeti.exteriorPower.equivBaseChange K g).symm.injective
    apply hΦ_inj
    change (cechPullbackBaseChange R K g_p Hp g)
        (((exposedIterCupExtOfTF R X g htf).baseChange K)
          ((TauCeti.exteriorPower.equivBaseChange K g)
            ((TauCeti.exteriorPower.equivBaseChange K g).symm u₁))) =
      (cechPullbackBaseChange R K g_p Hp g)
        (((exposedIterCupExtOfTF R X g htf).baseChange K)
          ((TauCeti.exteriorPower.equivBaseChange K g)
            ((TauCeti.exteriorPower.equivBaseChange K g).symm u₂)))
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact hu
  intro u₁ u₂ hu
  exact hcomp_inj (congrArg (cechPullbackBaseChange R K g_p Hp g) hu)

end PullbackAndBaseChange

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
