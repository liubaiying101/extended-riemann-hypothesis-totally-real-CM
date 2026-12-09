module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.Tactic.Lemma

/-!
# Iterated Čech Cup Product over Arbitrary Commutative Rings

1. `iterCupRing R X d`: iterated cup product `(Fin d → H¹(X, 𝒪)) → H^d(X, 𝒪)` over any
   `[CommRing R]` for compact separated `X` over `Spec (.of R)`.
2. `iterCupAlt` and `iterCupExt`: when `IsUnit (2 : R)`, `iterCupRing R X d` is alternating and
   induces an `R`-linear map `⋀[R]^d H¹(X, 𝒪) →ₗ[R] H^d(X, 𝒪)`.
3. `cechPullbackHom_iterCupRing` and `cechPullbackHom_iterCupExt`: naturality under pullback.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

section RingIterCup

variable (R : Type) [CommRing R] (X : Scheme.{0}) [X.Over (Spec (.of R))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of R))]

/-- Iterated cup product `x 0 ∪ x 1 ∪ ... ∪ x (d - 1) ∈ H^d(X, 𝒪_X)` over any commutative ring
`R`, with `1 ∈ H⁰(X, 𝒪_X)` for `d = 0`. -/
def iterCupRing : ∀ (d : ℕ),
    (Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) →
      Cohomology (SheafOfModules.unit X.ringCatSheaf) d
  | 0, _ => cohomologyOne R X
  | d + 1, x =>
      cohomologyCup R X d 1 (d + 1) rfl (iterCupRing d (x ∘ Fin.castSucc)) (x (Fin.last d))

lemma iterCupRing_update_add (d : ℕ) (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    (i : Fin d) (a b : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupRing R X d (Function.update x i (a + b)) =
      iterCupRing R X d (Function.update x i a) + iterCupRing R X d (Function.update x i b) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x (Fin.last d) v ∘ Fin.castSucc = x ∘ Fin.castSucc := by
        ext k; simp
      simp only [iterCupRing, hcast, Function.update_self, map_add]
    · have hcast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x j.castSucc v ∘ Fin.castSucc = Function.update (x ∘ Fin.castSucc) j v := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, (Fin.castSucc_injective d).ne hkj]
      have hlast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x j.castSucc v (Fin.last d) = x (Fin.last d) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' v x
      simp only [iterCupRing, hcast, hlast, ih, map_add, LinearMap.add_apply]

lemma iterCupRing_update_smul (d : ℕ) (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    (i : Fin d) (c : R) (a : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    iterCupRing R X d (Function.update x i (c • a)) =
      c • iterCupRing R X d (Function.update x i a) := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) (d + 1)) :=
      cohomologyBaseModule R X _ (d + 1)
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · have hcast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x (Fin.last d) v ∘ Fin.castSucc = x ∘ Fin.castSucc := by
        ext k; simp
      simp only [iterCupRing, hcast, Function.update_self, _root_.map_smul]
    · have hcast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x j.castSucc v ∘ Fin.castSucc = Function.update (x ∘ Fin.castSucc) j v := by
        ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [hkj, (Fin.castSucc_injective d).ne hkj]
      have hlast (v : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
          Function.update x j.castSucc v (Fin.last d) = x (Fin.last d) :=
        Function.update_of_ne (Fin.castSucc_lt_last j).ne' v x
      simp only [iterCupRing, hcast, hlast]
      rw [ih (x ∘ Fin.castSucc) j, _root_.map_smul, LinearMap.smul_apply]

lemma cohomologyCup_self_one_eq_zero (h2 : IsUnit (2 : R))
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    cohomologyCup R X 1 1 2 rfl u u = 0 := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 2) :=
    cohomologyBaseModule R X _ 2
  have hcomm := cohomologyCup_comm R X (rfl : 1 + 1 = 2) rfl u u
  simp only [Nat.mul_one, pow_one, neg_smul, one_smul] at hcomm
  have hsum : (2 : R) • cohomologyCup R X 1 1 2 rfl u u = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hcomm
  obtain ⟨u2, hu2⟩ := h2
  have h1 := congrArg ((u2⁻¹ : Rˣ) • ·) hsum
  rw [smul_zero, Units.smul_def, smul_smul, ← hu2, Units.inv_mul, one_smul] at h1
  exact h1

lemma iterCupRing_swap_adj {d : ℕ} (k : ℕ) (hk : k + 1 < d)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupRing R X d (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) =
      -iterCupRing R X d x := by
  induction d with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k + 1 < m
    · have hcast : (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) ∘ Fin.castSucc =
          (x ∘ Fin.castSucc) ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hkm⟩ := by
        ext j
        change x (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ j.castSucc) =
          x ((Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hkm⟩ j).castSucc)
        congr 1
        by_cases h1 : j = ⟨k, by omega⟩
        · subst h1; simp [Fin.castSucc]
        · by_cases h2 : j = ⟨k + 1, hkm⟩
          · subst h2; simp [Fin.castSucc]
          · have h1' : j.castSucc ≠ ⟨k, by omega⟩ := fun h ↦
              h1 (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))
            have h2' : j.castSucc ≠ ⟨k + 1, hk⟩ := fun h ↦
              h2 (Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val h))
            rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
      have hlast : (x ∘ Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩) (Fin.last m) = x (Fin.last m) := by
        change x (Equiv.swap ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Fin.last m)) = _
        rw [Equiv.swap_apply_of_ne_of_ne] <;>
          (intro h; have := congrArg Fin.val h; simp at this; omega)
      simp only [iterCupRing, hcast, hlast, ih hkm, map_neg, LinearMap.neg_apply]
    · cases m with
      | zero => omega
      | succ n =>
        have hkn : k = n := by omega
        subst k
        let sw := Equiv.swap (⟨n, by omega⟩ : Fin (n + 2)) ⟨n + 1, hk⟩
        have hcast2 : ((x ∘ sw) ∘ Fin.castSucc) ∘ Fin.castSucc =
            (x ∘ Fin.castSucc) ∘ Fin.castSucc := by
          ext j
          change x (sw j.castSucc.castSucc) = x j.castSucc.castSucc
          rw [Equiv.swap_apply_of_ne_of_ne] <;>
            (intro h; have := congrArg Fin.val h; simp at this; omega)
        have h1 : (x ∘ sw) (Fin.castSucc (Fin.last n)) = x (Fin.last (n + 1)) := by
          change x (sw ⟨n, by omega⟩) = x ⟨n + 1, hk⟩; simp [sw]
        have h2 : (x ∘ sw) (Fin.last (n + 1)) = x (Fin.castSucc (Fin.last n)) := by
          change x (sw ⟨n + 1, hk⟩) = x ⟨n, by omega⟩; simp [sw]
        change cohomologyCup R X (n + 1) 1 (n + 2) rfl
            (cohomologyCup R X n 1 (n + 1) rfl
              (iterCupRing R X n (((x ∘ sw) ∘ Fin.castSucc) ∘ Fin.castSucc))
              ((x ∘ sw) (Fin.castSucc (Fin.last n))))
            ((x ∘ sw) (Fin.last (n + 1))) =
          -(cohomologyCup R X (n + 1) 1 (n + 2) rfl
            (cohomologyCup R X n 1 (n + 1) rfl
              (iterCupRing R X n ((x ∘ Fin.castSucc) ∘ Fin.castSucc))
              (x (Fin.castSucc (Fin.last n))))
            (x (Fin.last (n + 1))))
        rw [hcast2, h1, h2, cohomologyCup_assoc R X rfl rfl (rfl : 1 + 1 = 2) rfl,
          cohomologyCup_comm R X (rfl : 1 + 1 = 2) rfl,
          show (-1 : ℤ) ^ (1 * 1) = -1 by norm_num, neg_smul, one_smul, map_neg,
          ← cohomologyCup_assoc R X rfl rfl (rfl : 1 + 1 = 2) rfl]

private lemma iterCupRing_eq_zero_of_adj (h2 : IsUnit (2 : R)) :
    ∀ {d : ℕ} (y : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
      (i j : Fin d), (j : ℕ) = (i : ℕ) + 1 → y i = y j → iterCupRing R X d y = 0 := by
  intro d
  induction d with
  | zero => intro _ i; exact Fin.elim0 i
  | succ n ihn =>
    intro y i j hj_eq hy
    by_cases hjn : (j : ℕ) < n
    · have hin : (i : ℕ) < n := by omega
      have h0 : iterCupRing R X n (y ∘ Fin.castSucc) = 0 :=
        ihn (y ∘ Fin.castSucc) ⟨i.1, hin⟩ ⟨j.1, hjn⟩ hj_eq hy
      simp only [iterCupRing, h0, map_zero, LinearMap.zero_apply]
    · cases n with
      | zero => omega
      | succ r =>
        have hjr : j = Fin.last (r + 1) := Fin.ext (by simp; omega)
        have hir : i = (Fin.last r).castSucc := Fin.ext (by simp; omega)
        rw [hir, hjr] at hy
        change cohomologyCup R X (r + 1) 1 (r + 2) rfl
            (cohomologyCup R X r 1 (r + 1) rfl
              (iterCupRing R X r ((y ∘ Fin.castSucc) ∘ Fin.castSucc))
              (y (Fin.last r).castSucc))
            (y (Fin.last (r + 1))) = 0
        rw [cohomologyCup_assoc R X rfl rfl (rfl : 1 + 1 = 2) rfl, hy,
          cohomologyCup_self_one_eq_zero R X h2, map_zero]

lemma iterCupRing_eq_zero_of_eq (h2 : IsUnit (2 : R)) {d : ℕ}
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    {i j : Fin d} (hij : i ≠ j) (hx : x i = x j) :
    iterCupRing R X d x = 0 := by
  suffices ∀ (dist : ℕ) (i j : Fin d)
      (y : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1),
      (i : ℕ) < (j : ℕ) → (j : ℕ) - (i : ℕ) = dist → y i = y j → iterCupRing R X d y = 0 by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact this ((j : ℕ) - (i : ℕ)) i j x hlt rfl hx
    · exact this ((i : ℕ) - (j : ℕ)) j i x hgt rfl hx.symm
  intro dist
  induction dist with
  | zero => intro i j _ hlt hsub _; omega
  | succ m ih =>
    intro i j y hlt hsub hy
    cases m with
    | zero => exact iterCupRing_eq_zero_of_adj R X h2 y i j (by omega) hy
    | succ m' =>
      have hi1_lt : (i : ℕ) + 1 < d := by omega
      let i' : Fin d := ⟨(i : ℕ) + 1, hi1_lt⟩
      let y' := y ∘ Equiv.swap i i'
      have hy' : y' i' = y' j := by
        have hij' : j ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
        have hi'j : j ≠ i' := fun h ↦ by have := congrArg Fin.val h; dsimp [i'] at this; omega
        change y (Equiv.swap i i' i') = y (Equiv.swap i i' j)
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hij' hi'j, hy]
      have h0 : iterCupRing R X d y' = 0 :=
        ih i' j y' (by dsimp [i']; omega) (by dsimp [i']; omega) hy'
      have hsw := iterCupRing_swap_adj R X (i : ℕ) hi1_lt y
      rw [show (⟨(i : ℕ), by omega⟩ : Fin d) = i from Fin.ext rfl] at hsw
      exact neg_eq_zero.mp (hsw.symm.trans h0)

/-- Alternating `R`-multilinear iterated cup product `(Fin d → H¹(X, 𝒪)) → H^d(X, 𝒪)`. -/
def iterCupAlt (h2 : IsUnit (2 : R)) (d : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    AlternatingMap R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
      (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) (Fin d) :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
    cohomologyBaseModule R X _ d
  { toFun := iterCupRing R X d
    map_update_add' := fun x i a b ↦ by convert iterCupRing_update_add R X d x i a b
    map_update_smul' := fun x i c a ↦ by convert iterCupRing_update_smul R X d x i c a
    map_eq_zero_of_eq' := fun x {i j} hx hij ↦ iterCupRing_eq_zero_of_eq R X h2 x hij hx }

/-- Induced `R`-linear map `⋀[R]^d H¹(X, 𝒪) →ₗ[R] H^d(X, 𝒪)`. -/
def iterCupExt (h2 : IsUnit (2 : R)) (d : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    (⋀[R]^d (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)) →ₗ[R]
      Cohomology (SheafOfModules.unit X.ringCatSheaf) d :=
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
    cohomologyBaseModule R X _ d
  exteriorPower.alternatingMapLinearEquiv (R := R)
    (M := Cohomology (SheafOfModules.unit X.ringCatSheaf) 1)
    (N := Cohomology (SheafOfModules.unit X.ringCatSheaf) d) (n := d) (iterCupAlt R X h2 d)

@[simp]
lemma iterCupExt_ιMulti (h2 : IsUnit (2 : R)) (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    iterCupExt R X h2 d (exteriorPower.ιMulti R d x) = iterCupRing R X d x := by
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
    cohomologyBaseModule R X _ d
  dsimp only [iterCupExt]
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (iterCupAlt R X h2 d) x

end RingIterCup

section PullbackCompat

variable (R : Type) [CommRing R]

lemma cechPullbackHom_iterCupRing {X Y : Scheme.{0}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :
    cechPullbackHom R f d (iterCupRing R Y d x) =
      iterCupRing R X d (fun k ↦ cechPullbackHom R f 1 (x k)) := by
  induction d with
  | zero => exact cechPullbackHom_one R f
  | succ d ih =>
    simp only [iterCupRing, Function.comp_def]
    rw [cechPullbackHom_cup, ih]

lemma cechPullbackHom_iterCupExt (h2 : IsUnit (2 : R)) {X Y : Scheme.{0}}
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [CompactSpace X] [CompactSpace Y] [IsSeparated (X ↘ Spec (.of R))] [IsSeparated (Y ↘ Spec (.of R))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of R))] (d : ℕ) :
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :=
      cohomologyBaseModule R Y _ 1
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
      cohomologyBaseModule R X _ 1
    letI : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
      cohomologyBaseModule R Y _ d
    letI : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
      cohomologyBaseModule R X _ d
    (cechPullbackHom R f d).comp (iterCupExt R Y h2 d) =
      (iterCupExt R X h2 d).comp (exteriorPower.map d (cechPullbackHom R f 1)) := by
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :=
    cohomologyBaseModule R Y _ 1
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :=
    cohomologyBaseModule R X _ 1
  let : Module R (Cohomology (SheafOfModules.unit Y.ringCatSheaf) d) :=
    cohomologyBaseModule R Y _ d
  let : Module R (Cohomology (SheafOfModules.unit X.ringCatSheaf) d) :=
    cohomologyBaseModule R X _ d
  apply (exteriorPower.alternatingMapLinearEquiv (R := R)
    (M := Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1)
    (N := Cohomology (SheafOfModules.unit X.ringCatSheaf) d) (n := d)).symm.injective
  ext x
  simp only [exteriorPower.alternatingMapLinearEquiv_symm_apply, LinearMap.compAlternatingMap_apply,
    LinearMap.comp_apply, iterCupExt_ιMulti, exteriorPower.map_apply_ιMulti]
  exact cechPullbackHom_iterCupRing R f d x

end PullbackCompat

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
