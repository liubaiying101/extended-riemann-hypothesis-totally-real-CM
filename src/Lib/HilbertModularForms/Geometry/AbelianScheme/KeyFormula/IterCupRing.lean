module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1CechPullback
import Mathlib.Tactic.Lemma

/-!
# Iterated Čech Cup Product over Arbitrary Commutative Rings

1. `iterCupRing R X d`: iterated cup product `(Fin d → H¹(X, 𝒪)) → H^d(X, 𝒪)` over any
   `[CommRing R]` for compact separated `X` over `Spec (.of R)`.
2. `iterCupRing_swap_adj` and `cechPullbackHom_iterCupRing`: swap-antisymmetry and naturality
   under pullback.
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

end PullbackCompat

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
