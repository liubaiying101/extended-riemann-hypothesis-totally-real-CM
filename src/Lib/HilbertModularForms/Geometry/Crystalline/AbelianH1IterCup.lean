module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1Kunneth
import Mathlib.Tactic.Lemma

/-!
# Iterated Cup Products and Künneth Higher-Weight Filtration

Provides:
- `iterCup`: iterated cup product `x 0 ∪ ... ∪ x (d - 1) ∈ H^d(X, 𝒪_X)` and pullback `cechPullbackHom_iterCup`.
- `kunnethProj`: projection `H^n(X ×_K Y, 𝒪) →ₗ[K] H^p(U, 𝒪_X) ⊗_K H^q(V, 𝒪_Y)` onto a Künneth summand.
- `IsHigher`: predicate that all `(p, q)` Künneth components with `q ≤ 1` vanish, preserved by
  addition, scalar multiplication, and right-cup with `p₁^*(y)` or `p₂^*(y)` for `y ∈ H¹`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open TauCeti TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section FinHelpers

theorem finSuccAbove_castSucc {m : ℕ} (k : Fin (m + 1)) (j : Fin m) :
    Fin.succAbove (Fin.castSucc k) (Fin.castSucc j) = (Fin.succAbove k j).castSucc := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def]
  split_ifs <;> simp_all

theorem finSuccAbove_castSucc_last {m : ℕ} (k : Fin (m + 1)) :
    Fin.succAbove (Fin.castSucc k) (Fin.last m) = Fin.last (m + 1) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.val_castSucc, Fin.lt_def, Fin.val_last]
  split_ifs with h
  · exact absurd h (not_lt.mpr (Nat.le_of_lt_succ k.isLt))
  · rfl

theorem finSuccAbove_last {n : ℕ} (j : Fin n) :
    Fin.succAbove (Fin.last n) j = j.castSucc := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_last, Fin.val_castSucc]
  split_ifs with h
  · rfl
  · exact absurd j.isLt h

end FinHelpers

section IterCup

variable (K : Type u) [Field K]

/-- Iterated cup product `x 0 ∪ x 1 ∪ ... ∪ x (d - 1) ∈ H^d(X, 𝒪_X)`, with `1 ∈ H⁰(X, 𝒪_X)`
for `d = 0`. -/
@[expose] def iterCup (X : Scheme.{u}) [X.Over (Spec (.of K))]
    [CompactSpace X] [IsSeparated (X ↘ Spec (.of K))] :
    ∀ (d : ℕ), (Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) →
      Cohomology (SheafOfModules.unit X.ringCatSheaf) d
  | 0, _ => cohomologyOne K X
  | d + 1, x =>
      cohomologyCup K X d 1 (d + 1) rfl (iterCup X d (x ∘ Fin.castSucc)) (x (Fin.last d))

theorem cechPullbackHom_iterCup {X Y : Scheme.{u}} [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
    [CompactSpace X] [CompactSpace Y]
    [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]
    (f : X ⟶ Y) [f.IsOver (Spec (.of K))] (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :
    cechPullbackHom K f d (iterCup K Y d x) =
      iterCup K X d (fun k ↦ cechPullbackHom K f 1 (x k)) := by
  induction d with
  | zero => exact cechPullbackHom_one K f
  | succ d ih =>
      simp only [iterCup, Function.comp_def]
      rw [cechPullbackHom_cup, ih]

end IterCup

section KunnethProjection

variable (K : Type u) [Field K] (X Y : Scheme.{u})
  [X.Over (Spec (.of K))] [Y.Over (Spec (.of K))]
  [CompactSpace X] [CompactSpace Y]
  [IsSeparated (X ↘ Spec (.of K))] [IsSeparated (Y ↘ Spec (.of K))]

/-- Projection from `H^n(X ×_K Y, 𝒪)` onto the `(p, q)` Künneth Čech summand
`H^p(U, 𝒪_X) ⊗_K H^q(V, 𝒪_Y)`. -/
@[expose] def kunnethProj (n p q : ℕ) (hpq : p + q = n) :
    letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
    letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
      cohomologyBaseModule K (prodScheme K X Y) _ n
    Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n →ₗ[K]
      ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology p) ⊗[K]
        ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology q) :=
  letI : CompactSpace (prodScheme K X Y) := compactSpace_prodScheme K X Y
  letI : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  (DirectSum.component K (Finset.antidiagonal n)
      (fun pq ↦
        ((cechAlgebraComplex (canonCover X) (structureAlgPresheaf K X)).homology pq.1.1) ⊗[K]
          ((cechAlgebraComplex (canonCover Y) (structureAlgPresheaf K Y)).homology pq.1.2))
      ⟨(p, q), Finset.mem_antidiagonal.mpr hpq⟩).comp
    (kunnethCechEquiv K X Y n).symm.toLinearMap

theorem kunnethProj_cup_self {n p q : ℕ} (hpq : p + q = n)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) p)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :
    letI : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
      cohomologyBaseModule K X _ p
    letI : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
      cohomologyBaseModule K Y _ q
    kunnethProj K X Y n p q hpq
      (cohomologyCup K (prodScheme K X Y) p q n hpq
        (cechPullbackHom K (prodFst K X Y) p u)
        (cechPullbackHom K (prodSnd K X Y) q v)) =
      (cechCohomologyLinearEquiv K X (canonCover X) (canonCover_affine K X)
          (canonCover_iSup X) p).symm u ⊗ₜ[K]
        (cechCohomologyLinearEquiv K Y (canonCover Y) (canonCover_affine K Y)
          (canonCover_iSup Y) q).symm v := by
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) p) :=
    cohomologyBaseModule K X _ p
  let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) q) :=
    cohomologyBaseModule K Y _ q
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  simp only [kunnethProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have htmul := kunnethCechEquiv_apply_of K X Y hpq u v
  rw [← DirectSum.lof_eq_of K] at htmul
  rw [← htmul, LinearEquiv.symm_apply_apply]
  exact DirectSum.component.lof_self K _ _

theorem kunnethProj_cup_ne {n a b p q : ℕ} (hab : a + b = n) (hpq : p + q = n)
    (hne : (a, b) ≠ (p, q))
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) a)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) b) :
    kunnethProj K X Y n p q hpq
      (cohomologyCup K (prodScheme K X Y) a b n hab
        (cechPullbackHom K (prodFst K X Y) a u)
        (cechPullbackHom K (prodSnd K X Y) b v)) = 0 := by
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) a) :=
    cohomologyBaseModule K X _ a
  let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) b) :=
    cohomologyBaseModule K Y _ b
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  simp only [kunnethProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  have htmul := kunnethCechEquiv_apply_of K X Y hab u v
  rw [← DirectSum.lof_eq_of K] at htmul
  rw [← htmul, LinearEquiv.symm_apply_apply, DirectSum.component.of]
  rw [dite_eq_right]
  intro heq
  exact absurd (congrArg Subtype.val heq) hne

/-- Predicate asserting that all `(p, q)` Künneth components with `q ≤ 1` vanish. -/
@[expose] def IsHigher (n : ℕ)
    (r : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) : Prop :=
  ∀ p q (hpq : p + q = n), q ≤ 1 → kunnethProj K X Y n p q hpq r = 0

theorem isHigher_zero (n : ℕ) : IsHigher K X Y n 0 :=
  fun _ _ _ _ ↦ map_zero _

theorem isHigher_add {n : ℕ} {r₁ r₂ :
    Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n}
    (h₁ : IsHigher K X Y n r₁) (h₂ : IsHigher K X Y n r₂) :
    IsHigher K X Y n (r₁ + r₂) :=
  fun p q hpq hq ↦ by rw [map_add, h₁ p q hpq hq, h₂ p q hpq hq, add_zero]

theorem isHigher_zsmul {n : ℕ} (c : ℤ)
    {r : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n}
    (hr : IsHigher K X Y n r) :
    IsHigher K X Y n (c • r) := by
  intro p q hpq hq
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  rw [map_zsmul, hr p q hpq hq, smul_zero]

theorem isHigher_of_b_ge_two {n a b : ℕ} (hab : a + b = n) (hb : 2 ≤ b)
    (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) a)
    (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) b) :
    IsHigher K X Y n (cohomologyCup K (prodScheme K X Y) a b n hab
      (cechPullbackHom K (prodFst K X Y) a u)
      (cechPullbackHom K (prodSnd K X Y) b v)) := by
  intro p q hpq hq
  refine kunnethProj_cup_ne K X Y hab hpq ?_ u v
  intro heq
  have := (Prod.ext_iff.mp heq).2
  omega

private lemma isHigher_cup_right {n : ℕ}
    {r : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n}
    (hr : IsHigher K X Y n r)
    (z : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) 1)
    (hbasis : ∀ a b : ℕ, ∀ (hab : a + b = n), 2 ≤ b →
      ∀ (u : Cohomology (SheafOfModules.unit X.ringCatSheaf) a)
        (v : Cohomology (SheafOfModules.unit Y.ringCatSheaf) b),
        IsHigher K X Y (n + 1)
          (cohomologyCup K (prodScheme K X Y) n 1 (n + 1) rfl
            (cohomologyCup K (prodScheme K X Y) a b n hab
              (cechPullbackHom K (prodFst K X Y) a u)
              (cechPullbackHom K (prodSnd K X Y) b v)) z)) :
    IsHigher K X Y (n + 1) (cohomologyCup K (prodScheme K X Y) n 1 (n + 1) rfl r z) := by
  classical
  have := compactSpace_prodScheme K X Y
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n) :=
    cohomologyBaseModule K (prodScheme K X Y) _ n
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) 1) :=
    cohomologyBaseModule K (prodScheme K X Y) _ 1
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) (n + 1)) :=
    cohomologyBaseModule K (prodScheme K X Y) _ (n + 1)
  let w := (kunnethCechEquiv K X Y n).symm r
  have hrw : r = ∑ ab ∈ w.support, kunnethCechEquiv K X Y n
      (DirectSum.lof K (Finset.antidiagonal n) _ ab (w ab)) := by
    conv_lhs => rw [← (kunnethCechEquiv K X Y n).apply_symm_apply r]
    change kunnethCechEquiv K X Y n w = _
    conv_lhs => rw [← DFinsupp.sum_single (f := w)]
    simp only [DFinsupp.sum, map_sum, DirectSum.lof_eq_of]; rfl
  rw [hrw]
  simp only [map_sum, LinearMap.sum_apply]
  have heach : ∀ ab ∈ w.support, IsHigher K X Y (n + 1)
      (cohomologyCup K (prodScheme K X Y) n 1 (n + 1) rfl
        (kunnethCechEquiv K X Y n (DirectSum.lof K (Finset.antidiagonal n) _ ab (w ab))) z) := by
    rintro ⟨⟨a, b⟩, hab⟩ hmem
    have hab' : a + b = n := Finset.mem_antidiagonal.mp hab
    by_cases hb : b ≤ 1
    · have hw0 : w ⟨(a, b), hab⟩ = 0 := hr a b hab' hb
      exact absurd hw0 (DFinsupp.mem_support_iff.mp hmem)
    · have hb2 : 2 ≤ b := by omega
      let : Module K (Cohomology (SheafOfModules.unit X.ringCatSheaf) a) :=
        cohomologyBaseModule K X _ a
      let : Module K (Cohomology (SheafOfModules.unit Y.ringCatSheaf) b) :=
        cohomologyBaseModule K Y _ b
      induction w ⟨(a, b), hab⟩ using TensorProduct.inductionOn with
      | tmul a' b' =>
          have htmul := kunnethCechEquiv_apply_tmul K X Y hab' a' b'
          rw [← DirectSum.lof_eq_of K] at htmul
          rw [htmul]
          exact hbasis a b hab' hb2 _ _
      | add z₁ z₂ h₁ h₂ =>
          simp only [map_add, LinearMap.add_apply]
          exact isHigher_add K X Y h₁ h₂
  exact Finset.sum_induction _ (fun t ↦ IsHigher K X Y (n + 1) t)
    (fun _ _ h₁ h₂ ↦ isHigher_add K X Y h₁ h₂) (isHigher_zero K X Y (n + 1)) heach

theorem isHigher_cup_fst {n : ℕ}
    {r : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n}
    (hr : IsHigher K X Y n r) (y : Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    IsHigher K X Y (n + 1) (cohomologyCup K (prodScheme K X Y) n 1 (n + 1) rfl r
      (cechPullbackHom K (prodFst K X Y) 1 y)) := by
  refine isHigher_cup_right K X Y hr _ fun a b hab hb2 u v ↦ ?_
  rw [cohomologyCup_assoc K (prodScheme K X Y) hab rfl (rfl : b + 1 = b + 1) (by omega),
    cohomologyCup_comm K (prodScheme K X Y) (Nat.add_comm 1 b) (rfl : b + 1 = b + 1),
    map_zsmul]
  refine isHigher_zsmul K X Y _ ?_
  rw [← cohomologyCup_assoc K (prodScheme K X Y) (rfl : a + 1 = a + 1) (by omega)
    (Nat.add_comm 1 b) (by omega), ← cechPullbackHom_cup]
  exact isHigher_of_b_ge_two K X Y (by omega) hb2 _ v

theorem isHigher_cup_snd {n : ℕ}
    {r : Cohomology (SheafOfModules.unit (prodScheme K X Y).ringCatSheaf) n}
    (hr : IsHigher K X Y n r) (y : Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1) :
    IsHigher K X Y (n + 1) (cohomologyCup K (prodScheme K X Y) n 1 (n + 1) rfl r
      (cechPullbackHom K (prodSnd K X Y) 1 y)) := by
  refine isHigher_cup_right K X Y hr _ fun a b hab hb2 u v ↦ ?_
  rw [cohomologyCup_assoc K (prodScheme K X Y) hab rfl (rfl : b + 1 = b + 1) (by omega),
    ← cechPullbackHom_cup]
  exact isHigher_of_b_ge_two K X Y (by omega) (by omega) u _

end KunnethProjection

end Lib.HilbertModularForms.Geometry.Crystalline