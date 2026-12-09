module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1IterCup
public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1AbelianKunneth
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Upper Bound `dim_K H¹(A, 𝒪_A) ≤ g` in All Characteristics

Implements the characteristic-free `(d - 1, 1)`-projection induction of
Edixhoven–van der Geer–Moonen (Chapter VI, Proposition 6.15):
for any abelian scheme `A` over a field `K` (including `char K = 2`) satisfying
`∀ q > g, Subsingleton H^q(A, 𝒪_A)`, we prove `Module.Finite K H¹(A, 𝒪_A)` and
`Module.finrank K H¹(A, 𝒪_A) ≤ g`.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
open TauCeti TauCeti.AlgebraicGeometry TauCeti.CategoryTheory AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section LinearAlgebraHelpers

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

private lemma finite_and_finrank_le_of_not_linearIndependent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] (g : ℕ)
    (hdep : ∀ x : Fin (g + 1) → V, ¬ LinearIndependent K x) :
    Module.Finite K V ∧ Module.finrank K V ≤ g := by
  let b := Module.Free.chooseBasis K V
  have hnotinf : ¬ Infinite (Module.Free.ChooseBasisIndex K V) := by
    intro hinf
    let emb := Infinite.natEmbedding (Module.Free.ChooseBasisIndex K V)
    exact hdep (fun k : Fin (g + 1) ↦ b (emb k.val))
      (b.linearIndependent.comp (fun k : Fin (g + 1) ↦ emb k.val)
        fun _ _ h ↦ Fin.ext (emb.injective h))
  have hfin : Finite (Module.Free.ChooseBasisIndex K V) := not_infinite_iff_finite.mp hnotinf
  let hft : Fintype (Module.Free.ChooseBasisIndex K V) := Fintype.ofFinite _
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex K V) ≤ g := by
    by_contra hgt
    have hle : g + 1 ≤ Fintype.card (Module.Free.ChooseBasisIndex K V) :=
      Nat.succ_le_of_lt (Nat.lt_of_not_ge hgt)
    let e := (Fintype.equivFin (Module.Free.ChooseBasisIndex K V)).symm
    let f : Fin (g + 1) → Module.Free.ChooseBasisIndex K V :=
      fun k ↦ e ⟨k.val, Nat.lt_of_lt_of_le k.isLt hle⟩
    have hf : Function.Injective f := fun _ _ h ↦ by
      have hv := congrArg Fin.val (e.injective h)
      exact Fin.ext hv
    exact hdep (fun k ↦ b (f k)) (b.linearIndependent.comp f hf)
  exact ⟨Module.Finite.of_basis b,
    (by rw [Module.finrank_eq_nat_card_basis b, @Nat.card_eq_fintype_card _ hft]; exact hcard)⟩

end LinearAlgebraHelpers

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

section UpperBound

variable (K : Type u) [Field K] (A : AbelianScheme (Spec (.of K)))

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

private lemma iterCup_ne_zero_of_linearIndependent (d : ℕ)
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

/-- For any abelian scheme `A` over a field `K` (arbitrary characteristic, including `char K = 2`)
satisfying `∀ q > g, Subsingleton H^q(A, 𝒪_A)`, the `K`-vector space `H¹(A, 𝒪_A)` is
finite-dimensional and has `dim_K H¹(A, 𝒪_A) ≤ g`. -/
theorem finite_and_finrank_cohomology_one_abelian_field_le (g : ℕ)
    (hvan : ∀ q > g, Subsingleton (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) q)) :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    Module.Finite K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ∧
      Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ≤ g := by
  exact @finite_and_finrank_le_of_not_linearIndependent K
    (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) _ _
    (cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1)
    g fun x hx ↦ by
      have := abelian_compactSpace K A
      have := abelian_isSeparated K A
      have hne : iterCup K A.toScheme (g + 1) x ≠ 0 :=
        @iterCup_ne_zero_of_linearIndependent K _ A (g + 1) x
          (abelian_compactSpace K A) (abelian_isSeparated K A) hx
      have hsub := hvan (g + 1) (Nat.lt_succ_self g)
      exact hne (@Subsingleton.elim _ hsub _ _)

/-- For any abelian scheme `A` over a field `K` (all characteristics, including `char K = 2`),
`∀ q > g, Subsingleton H^q(A, 𝒪_A)` implies `dim_K H¹(A, 𝒪_A) ≤ g`. -/
theorem finrank_cohomology_one_abelian_field_le (g : ℕ)
    (hvan : ∀ q > g, Subsingleton (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) q)) :
    letI : A.toScheme.Over (Spec (.of K)) := ⟨A.toOver.hom⟩
    letI : Module K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) :=
      cohomologyBaseModule K A.toScheme (SheafOfModules.unit A.toScheme.ringCatSheaf) 1
    Module.finrank K (Cohomology (SheafOfModules.unit A.toScheme.ringCatSheaf) 1) ≤ g :=
  (finite_and_finrank_cohomology_one_abelian_field_le K A g hvan).2

end UpperBound

end Lib.HilbertModularForms.Geometry.Crystalline