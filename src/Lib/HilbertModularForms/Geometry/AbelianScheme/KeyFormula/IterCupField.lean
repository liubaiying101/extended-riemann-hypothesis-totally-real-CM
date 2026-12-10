module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupRing
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AbelianKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1IterCup
public import Mathlib.AlgebraicGeometry.QuasiAffine
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxVanishing
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1UpperBound
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Basis

/-!
# Field-Fiber Injectivity of Iterated Cup Product `⋀^g H¹(A_K, 𝒪) → H^g(A_K, 𝒪)`

1. `iterCup_ne_zero_of_linearIndependent`: for an abelian variety `A` over a field `K` and any
   linearly independent `x : Fin d → H¹(A, 𝒪_A)`, `iterCup K A d x ≠ 0`.
2. `iterCupExt_injective_field`: when `IsUnit (2 : K)` and `SmoothOfRelativeDimension g A.toOver.hom`,
   `iterCupExt K A.toScheme h2 g : ⋀[K]^g H¹(A, 𝒪_A) →ₗ[K] H^g(A, 𝒪_A)` is injective.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

private lemma tensor_sum_eq_zero_of_linearIndependent {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    {d : ℕ} {x : Fin d → V} (hx : LinearIndependent K x) {c : Fin d → W}
    (hsum : ∑ k : Fin d, c k ⊗ₜ[K] x k = 0) (k : Fin d) : c k = 0 := by
  let S : Submodule K V := Submodule.span K (Set.range x)
  let b : Module.Basis (Fin d) K S := Module.Basis.span hx
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let f : V →ₗ[K] K := (b.coord k).comp (S.projectionOnto T hST)
  have hfx : ∀ j : Fin d, f (x j) = if j = k then 1 else 0 := by
    intro j
    have hj : x j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hproj : S.projectionOnto T hST (x j) = ⟨x j, hj⟩ :=
      Submodule.projectionOnto_apply_of_mem_left hST hj
    have hbj : (⟨x j, hj⟩ : S) = b j := (Module.Basis.span_apply hx j).symm
    rw [LinearMap.comp_apply, hproj, hbj, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hmap := congrArg (fun z ↦ (TensorProduct.rid K W) ((LinearMap.lTensor W f) z)) hsum
  simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at hmap
  simpa [hfx] using hmap

section SchemeProductCup

variable (K : Type) [Field K] (X : Scheme.{0}) [X.Over (Spec (.of K))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of K))] [CompactSpace (prodScheme K X X)]

private def altCupTerm (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    Cohomology (SheafOfModules.unit (prodScheme K X X).ringCatSheaf) d :=
  match d, x with
  | 0, _ => 0
  | d + 1, x =>
      ∑ k : Fin (d + 1), (-1 : ℤ) ^ (d - (k : ℕ)) •
        cohomologyCup K (prodScheme K X X) d 1 (d + 1) rfl
          (cechPullbackHom K (prodFst K X X) d (iterCup K X d (x ∘ k.succAbove)))
          (cechPullbackHom K (prodSnd K X X) 1 (x k))

private lemma iterCup_add_expansion (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    ∃ r, IsHigher K X X d r ∧
      iterCup K (prodScheme K X X) d
          (fun k ↦ cechPullbackHom K (prodFst K X X) 1 (x k) +
            cechPullbackHom K (prodSnd K X X) 1 (x k)) =
        cechPullbackHom K (prodFst K X X) d (iterCup K X d x) +
          altCupTerm K X d x + r := by
  let P := prodScheme K X X
  let p₁ := prodFst K X X
  let p₂ := prodSnd K X X
  induction d with
  | zero =>
      refine ⟨0, isHigher_zero K X X 0, ?_⟩
      simp only [iterCup, altCupTerm, cechPullbackHom_one, add_zero]
  | succ d ih =>
      obtain ⟨r, hr, hiter⟩ := ih (x ∘ Fin.castSucc)
      let y := x (Fin.last d)
      let c := cohomologyCup K P d 1 (d + 1) rfl
      have hsplit : iterCup K P (d + 1) (fun k ↦ cechPullbackHom K p₁ 1 (x k) +
            cechPullbackHom K p₂ 1 (x k)) =
          c (cechPullbackHom K p₁ d (iterCup K X d (x ∘ Fin.castSucc)))
            (cechPullbackHom K p₁ 1 y) +
          c (cechPullbackHom K p₁ d (iterCup K X d (x ∘ Fin.castSucc)))
            (cechPullbackHom K p₂ 1 y) +
          c (altCupTerm K X d (x ∘ Fin.castSucc)) (cechPullbackHom K p₁ 1 y) +
          c (altCupTerm K X d (x ∘ Fin.castSucc)) (cechPullbackHom K p₂ 1 y) +
          (c r (cechPullbackHom K p₁ 1 y) + c r (cechPullbackHom K p₂ 1 y)) := by
        change c (iterCup K P d (fun k ↦ cechPullbackHom K p₁ 1 ((x ∘ Fin.castSucc) k) +
            cechPullbackHom K p₂ 1 ((x ∘ Fin.castSucc) k)))
          (cechPullbackHom K p₁ 1 y + cechPullbackHom K p₂ 1 y) = _
        dsimp only [P, p₁, p₂, c, y]
        rw [hiter]; simp only [map_add, LinearMap.add_apply]; abel
      have hterm1 : c (cechPullbackHom K p₁ d (iterCup K X d (x ∘ Fin.castSucc)))
            (cechPullbackHom K p₁ 1 y) =
          cechPullbackHom K p₁ (d + 1) (iterCup K X (d + 1) x) := by
        dsimp only [P, p₁, c, y]; simp only [iterCup, cechPullbackHom_cup]
      have hterm3 : c (altCupTerm K X d (x ∘ Fin.castSucc)) (cechPullbackHom K p₁ 1 y) +
            c (cechPullbackHom K p₁ d (iterCup K X d (x ∘ Fin.castSucc)))
              (cechPullbackHom K p₂ 1 y) =
          altCupTerm K X (d + 1) x := by
        dsimp only [P, p₁, p₂, c, y]
        cases d with
        | zero =>
            simp only [altCupTerm, map_zero, LinearMap.zero_apply, zero_add]
            rw [Fin.sum_univ_one]
            simp only [Fin.val_zero, Nat.sub_zero, pow_zero, one_smul]
            have h0 : Fin.last 0 = (0 : Fin 1) := rfl
            rw [h0]; rfl
        | succ m =>
            conv_lhs => rw [add_comm]
            conv_rhs => rw [altCupTerm, Fin.sum_univ_castSucc, add_comm]
            congr 1
            · rw [Fin.val_last, Nat.sub_self, pow_zero, one_smul]
              rw [show x ∘ (Fin.last (m + 1)).succAbove = x ∘ Fin.castSucc from
                funext fun j ↦ congrArg x (finSuccAbove_last j)]
            · simp only [altCupTerm, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [cohomologyCup_assoc K (prodScheme K X X)
                  (rfl : m + 1 = m + 1) rfl (rfl : 1 + 1 = 2) rfl,
                cohomologyCup_comm K (prodScheme K X X) (rfl : 1 + 1 = 2) rfl,
                map_zsmul,
                ← cohomologyCup_assoc K (prodScheme K X X)
                  (rfl : m + 1 = m + 1) rfl (rfl : 1 + 1 = 2) rfl,
                ← cechPullbackHom_cup]
              have hsub : iterCup K X (m + 1) (x ∘ (k.castSucc).succAbove) =
                  cohomologyCup K X m 1 (m + 1) rfl
                    (iterCup K X m ((x ∘ Fin.castSucc) ∘ k.succAbove))
                    (x (Fin.last (m + 1))) := by
                simp only [iterCup, Function.comp_def, finSuccAbove_castSucc,
                  finSuccAbove_castSucc_last]
              rw [hsub, smul_smul, show (-1 : ℤ) ^ (m - (k : ℕ)) * (-1 : ℤ) ^ (1 * 1) =
                (-1 : ℤ) ^ (m + 1 - (k.castSucc : ℕ)) by
                  rw [Fin.val_castSucc, Nat.mul_one, pow_one, ← pow_succ,
                    show m - (k : ℕ) + 1 = m + 1 - (k : ℕ) by omega]]
              rfl
      have hhigher4 : IsHigher K X X (d + 1)
          (c (altCupTerm K X d (x ∘ Fin.castSucc)) (cechPullbackHom K p₂ 1 y)) := by
        dsimp only [P, p₂, c, y]
        cases d with
        | zero => simp only [altCupTerm, map_zero, LinearMap.zero_apply, isHigher_zero]
        | succ m =>
            simp only [altCupTerm, map_sum, LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply]
            have heach : ∀ k : Fin (m + 1), IsHigher K X X (m + 2)
                ((-1 : ℤ) ^ (m - (k : ℕ)) • cohomologyCup K (prodScheme K X X)
                  (m + 1) 1 (m + 2) rfl (cohomologyCup K (prodScheme K X X) m 1
                    (m + 1) rfl (cechPullbackHom K (prodFst K X X) m
                      (iterCup K X m ((x ∘ Fin.castSucc) ∘ k.succAbove)))
                    (cechPullbackHom K (prodSnd K X X) 1 (x k.castSucc)))
                  (cechPullbackHom K (prodSnd K X X) 1 (x (Fin.last (m + 1))))) := by
              intro k
              refine isHigher_zsmul K X X _ ?_
              rw [cohomologyCup_assoc K (prodScheme K X X)
                  (rfl : m + 1 = m + 1) rfl (rfl : 1 + 1 = 2) rfl,
                ← cechPullbackHom_cup]
              exact isHigher_of_b_ge_two K X X (by omega) le_rfl _ _
            exact Finset.sum_induction _ (fun t ↦ IsHigher K X X (m + 2) t)
              (fun _ _ h₁ h₂ ↦ isHigher_add K X X h₁ h₂)
              (isHigher_zero K X X (m + 2)) fun k _ ↦ heach k
      refine ⟨c (altCupTerm K X d (x ∘ Fin.castSucc)) (cechPullbackHom K p₂ 1 y) +
          (c r (cechPullbackHom K p₁ 1 y) + c r (cechPullbackHom K p₂ 1 y)), ?_, ?_⟩
      · exact isHigher_add K X X hhigher4
          (isHigher_add K X X (isHigher_cup_fst K X X hr y) (isHigher_cup_snd K X X hr y))
      · dsimp only [P, p₁, p₂, c, y] at hsplit hterm1 hterm3 ⊢
        rw [hsplit, hterm1, ← hterm3]; abel

end SchemeProductCup

section FieldInjectivity

variable (K : Type) [Field K] (A : AbelianScheme (Spec (.of K)))

private lemma kunnethProj_mul_iterCup (d : ℕ)
    (x : Fin (d + 1) → Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
    [CompactSpace A.toScheme]
    [letI := abelianOver K A; IsSeparated (A.toScheme ↘ Spec (.of K))]
    [letI := abelianOver K A; CompactSpace (prodScheme K A.toScheme A.toScheme)]
    [(abelianMul K A).IsOver (Spec (.of K))] :
    letI := abelianOver K A
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) d) :=
      cohomologyBaseModule K A.toScheme _ d
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme _ 1
    kunnethProj K A.toScheme A.toScheme (d + 1) d 1 rfl
        (cechPullbackHom K (abelianMul K A) (d + 1) (iterCup K A.toScheme (d + 1) x)) =
      ∑ k : Fin (d + 1),
        ((-1 : ℤ) ^ (d - (k : ℕ)) •
          (cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
            (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) d).symm
            (iterCup K A.toScheme d (x ∘ k.succAbove))) ⊗ₜ[K]
          (cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
            (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 1).symm (x k) := by
  let _ := abelianOver K A
  let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
    (d + 1)) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ (d + 1)
  rw [cechPullbackHom_iterCup]
  have hmul : (fun k ↦ cechPullbackHom K (abelianMul K A) 1 (x k)) =
      fun k ↦ cechPullbackHom K (prodFst K A.toScheme A.toScheme) 1 (x k) +
        cechPullbackHom K (prodSnd K A.toScheme A.toScheme) 1 (x k) :=
    funext fun k ↦ abelian_pullbackHom_mul_degree_one K A (x k)
  rw [hmul]
  obtain ⟨r, hr, hiter⟩ := iterCup_add_expansion K A.toScheme (d + 1) x
  rw [hiter, map_add, map_add, hr d 1 rfl le_rfl, add_zero]
  have hfirst : kunnethProj K A.toScheme A.toScheme (d + 1) d 1 rfl
      (cechPullbackHom K (prodFst K A.toScheme A.toScheme) (d + 1)
        (iterCup K A.toScheme (d + 1) x)) = 0 := by
    rw [← cohomologyCup_one K (prodScheme K A.toScheme A.toScheme)
      (cechPullbackHom K (prodFst K A.toScheme A.toScheme) (d + 1) (iterCup K A.toScheme (d + 1) x)),
      ← cechPullbackHom_one K (prodSnd K A.toScheme A.toScheme)]
    exact kunnethProj_cup_ne K A.toScheme A.toScheme (add_zero (d + 1)) rfl
      (by simp) (iterCup K A.toScheme (d + 1) x) (cohomologyOne K A.toScheme)
  rw [hfirst, zero_add]
  simp only [altCupTerm, map_sum, _root_.map_zsmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kunnethProj_cup_self, TensorProduct.smul_tmul']

/-- For an abelian variety `A` over a field `K` and any linearly independent
`x : Fin d → H¹(A, 𝒪_A)`, the iterated cup product `iterCup K A d x` is nonzero. -/
theorem iterCup_ne_zero_of_linearIndependent (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
    [CompactSpace A.toScheme]
    [letI := abelianOver K A; IsSeparated (A.toScheme ↘ Spec (.of K))]
    (hx : letI := abelianOver K A
      letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
        cohomologyBaseModule K A.toScheme _ 1
      LinearIndependent K x) :
    letI := abelianOver K A
    iterCup K A.toScheme d x ≠ 0 := by
  let _ := abelianOver K A
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme _ 1
  induction d with
  | zero =>
      have := abelian_nonempty K A
      exact cohomologyOne_ne_zero K A.toScheme
  | succ d ih =>
      intro hzero
      have := abelianMul_isOver K A
      have := compactSpace_prodScheme K A.toScheme A.toScheme
      have hmul := congrArg (fun z ↦
        kunnethProj K A.toScheme A.toScheme (d + 1) d 1 rfl
          (cechPullbackHom K (abelianMul K A) (d + 1) z)) hzero
      let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) d) :=
        cohomologyBaseModule K A.toScheme _ d
      let : Module K (Cohomology (SheafOfModules.unit (prodScheme K A.toScheme A.toScheme).ringCatSheaf)
        (d + 1)) := cohomologyBaseModule K (prodScheme K A.toScheme A.toScheme) _ (d + 1)
      let e_d := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
        (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) d
      let e_1 := cechCohomologyLinearEquiv K A.toScheme (canonCover A.toScheme)
        (canonCover_affine K A.toScheme) (canonCover_iSup A.toScheme) 1
      rw [kunnethProj_mul_iterCup, map_zero, map_zero] at hmul
      have hx' : LinearIndependent K (e_1.symm ∘ x) := hx.map' e_1.symm.toLinearMap e_1.symm.ker
      have hlast := tensor_sum_eq_zero_of_linearIndependent hx' hmul (Fin.last d)
      simp only [Fin.val_last, Nat.sub_self, pow_zero, one_smul, Function.comp_def] at hlast
      have hlast' : iterCup K A.toScheme d (x ∘ Fin.succAbove (Fin.last d)) = 0 :=
        (LinearEquiv.map_eq_zero_iff e_d.symm).mp hlast
      have hcomp : x ∘ Fin.succAbove (Fin.last d) = x ∘ Fin.castSucc :=
        funext fun j ↦ congrArg x (finSuccAbove_last j)
      rw [hcomp] at hlast'
      exact ih (x ∘ Fin.castSucc) (hx.comp Fin.castSucc (Fin.castSucc_injective d)) hlast'

lemma iterCupRing_eq_iterCup (X : Scheme.{0}) [X.Over (Spec (.of K))] [CompactSpace X]
    [IsSeparated (X ↘ Spec (.of K))] (d : ℕ)
    (x : Fin d → Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) :
    iterCupRing K X d x = iterCup K X d x := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [iterCupRing, iterCup, ih]

/-- Over a field `K` with `IsUnit (2 : K)`, the exterior iterated cup product
`⋀[K]^g H¹(A, 𝒪_A) →ₗ[K] H^g(A, 𝒪_A)` of a `g`-dimensional abelian variety `A` is injective. -/
theorem iterCupExt_injective_field (h2 : IsUnit (2 : K)) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    haveI : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
    haveI : IsSeparated (A.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated A.toOver.hom)
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme _ 1
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) g) :=
      cohomologyBaseModule K A.toScheme _ g
    Function.Injective (iterCupExt K A.toScheme h2 g) := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  have : CompactSpace A.toScheme := QuasiCompact.compactSpace_of_compactSpace A.toOver.hom
  have : IsSeparated (A.toScheme ↘ Spec (.of K)) := inferInstanceAs (IsSeparated A.toOver.hom)
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme _ 1
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) g) :=
    cohomologyBaseModule K A.toScheme _ g
  have hdim : Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) = g :=
    finrank_cohomology_one_abelian_field K A g
  have : Module.Finite K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    (finite_and_finrank_cohomology_one_abelian_field_le K A g
      (subsingleton_cohomology_unit_abelian_of_gt_dim_field K A g)).1
  let b : Module.Basis (Fin g) K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    Module.finBasisOfFinrankEq K _ hdim
  have hne : iterCupExt K A.toScheme h2 g (exteriorPower.ιMulti K g b) ≠ 0 := by
    rw [iterCupExt_ιMulti, iterCupRing_eq_iterCup]
    exact iterCup_ne_zero_of_linearIndependent K A g b b.linearIndependent
  rw [injective_iff_map_eq_zero]
  intro ω hω
  let c : K := b.exteriorPowerTopEquiv ω
  have hω_eq : ω = c • exteriorPower.ιMulti K g b := by
    apply b.exteriorPowerTopEquiv.injective
    rw [_root_.map_smul, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, b.det_self,
      smul_eq_mul, mul_one]
  rw [hω_eq, _root_.map_smul] at hω
  have hc0 : c = 0 := (smul_eq_zero.mp hω).resolve_right hne
  rw [hω_eq, hc0, zero_smul]

end FieldInjectivity

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
