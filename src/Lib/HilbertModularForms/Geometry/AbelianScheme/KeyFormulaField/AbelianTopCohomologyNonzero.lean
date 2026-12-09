module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AbelianKunneth
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1IterCup
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDim
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Nonvanishing of Top Cohomology `H^g(A, 𝒪_A)` for Abelian Schemes over a Field

Proves `nontrivial_cohomology_top_abelian_field`: for any abelian scheme `A` of relative dimension
`g` over a field `K` (arbitrary characteristic), `Cohomology (𝟙_ A.toScheme.Modules) g` is
nontrivial, by combining `finrank_cohomology_one_abelian_field` (`dim_K H¹(A, 𝒪_A) = g`) with
the nonvanishing of the `g`-fold cup product of `K`-linearly independent classes in `H¹(A, 𝒪_A)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Geometry.Crystalline

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

universe u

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

variable (K : Type u) [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [CompactSpace X] [IsSeparated (X ↘ Spec (.of K))]
  [CompactSpace (prodScheme K X X)]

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
        rw [hiter]
        simp only [map_add, LinearMap.add_apply]
        abel
      have hterm1 : c (cechPullbackHom K p₁ d (iterCup K X d (x ∘ Fin.castSucc)))
            (cechPullbackHom K p₁ 1 y) =
          cechPullbackHom K p₁ (d + 1) (iterCup K X (d + 1) x) := by
        dsimp only [P, p₁, c, y]
        simp only [iterCup, cechPullbackHom_cup]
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
            rw [h0]
            rfl
        | succ m =>
            conv_lhs => rw [add_comm]
            conv_rhs => rw [altCupTerm, Fin.sum_univ_castSucc, add_comm]
            congr 1
            · rw [Fin.val_last, Nat.sub_self, pow_zero, one_smul]
              have hcomp : x ∘ (Fin.last (m + 1)).succAbove = x ∘ Fin.castSucc :=
                funext fun j ↦ congrArg x (finSuccAbove_last j)
              rw [hcomp]
            · simp only [altCupTerm, map_sum, LinearMap.sum_apply, map_zsmul,
                LinearMap.smul_apply]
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
          (isHigher_add K X X
            (isHigher_cup_fst K X X hr y)
            (isHigher_cup_snd K X X hr y))
      · dsimp only [P, p₁, p₂, c, y] at hsplit hterm1 hterm3 ⊢
        rw [hsplit, hterm1, ← hterm3]; abel

end SchemeProductCup

private lemma kunnethProj_mul_iterCup (K : Type u) [Field K] (A : AbelianScheme (Spec (.of K)))
    (d : ℕ) (x : Fin (d + 1) → Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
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

/-- The `d`-fold cup product of `K`-linearly independent elements of `H¹(A, 𝒪_A)` is nonzero in
`H^d(A, 𝒪_A)`. -/
theorem iterCup_ne_zero_of_linearIndependent (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (d : ℕ)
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

private lemma exists_linearIndependent_of_finrank_eq {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (g : ℕ) (hdim : Module.finrank K V = g) (hg : 0 < g) :
    ∃ x : Fin g → V, LinearIndependent K x := by
  have : Module.Finite K V := Module.finite_of_finrank_pos (hdim.symm ▸ hg)
  let b : Module.Basis (Fin g) K V := (Module.finBasis K V).reindex (finCongr hdim)
  exact ⟨b, b.linearIndependent⟩

/-- For any abelian scheme `A` of relative dimension `g` over a field `K` (arbitrary characteristic),
`H^g(A, 𝒪_A)` is nontrivial. -/
theorem nontrivial_cohomology_top_abelian_field (K : Type u) [Field K]
    (A : AbelianScheme (Spec (.of K))) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] :
    Nontrivial (Cohomology (𝟙_ A.toScheme.Modules) g) := by
  let : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
  let : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
    cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
  have := abelian_compactSpace K A
  have := abelian_isSeparated K A
  by_cases hg : g = 0
  · subst hg
    exact ⟨⟨iterCup K A.toScheme 0 Fin.elim0, 0,
      @iterCup_ne_zero_of_linearIndependent K _ A 0 Fin.elim0
        (abelian_compactSpace K A) (abelian_isSeparated K A)
        (linearIndependent_empty_type)⟩⟩
  · have hdim : Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) = g :=
      finrank_cohomology_one_abelian_field K A g
    obtain ⟨b, hb⟩ := @exists_linearIndependent_of_finrank_eq K _ _ _
      (cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
      g hdim (Nat.pos_of_ne_zero hg)
    exact ⟨⟨iterCup K A.toScheme g b, 0,
      @iterCup_ne_zero_of_linearIndependent K _ A g b
        (abelian_compactSpace K A) (abelian_isSeparated K A) hb⟩⟩

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
