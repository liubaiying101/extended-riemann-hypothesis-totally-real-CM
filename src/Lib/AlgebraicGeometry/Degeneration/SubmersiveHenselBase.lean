module

public import Lib.AlgebraicGeometry.Degeneration.MvNewtonHensel
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Explicit Taylor Bounds and Matrix Neumann Inverses for Submersive Hensel Lifting

* `matNorm_mul_le`, `exists_matrix_left_inv_of_matNorm_sub_one_lt_one`: ultrametric Neumann inverse
  for square matrices close to the identity.
* `polyShiftDiff`, `polyTaylorRem`, `polyWeightBound`, `sysTaylorConst`, `sys_taylor_bound`:
  uniform ultrametric Taylor bounds for `K`-polynomials independent of the target Banach `K`-algebra.
-/

@[expose] public section
noncomputable section

namespace Lib.AlgebraicGeometry.Degeneration
open MvPolynomial
section MatrixNeumann

theorem matNorm_mul_le {m : ℕ} {B : Type*} [NormedCommRing B] [IsUltrametricDist B]
    (X Y : Matrix (Fin m) (Fin m) B) : matNorm (X * Y) ≤ matNorm X * matNorm Y := by
  refine matNorm_le_of_forall_le (mul_nonneg (matNorm_nonneg X) (matNorm_nonneg Y)) fun i k ↦ ?_
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (matNorm_nonneg X) (matNorm_nonneg Y)) fun j _ ↦
    (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_matNorm X i j)
      (norm_entry_le_matNorm Y j k) (norm_nonneg _) (matNorm_nonneg X))

theorem exists_matrix_left_inv_of_matNorm_sub_one_lt_one {m : ℕ} {B : Type*}
    [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B]
    (Jinv J₀ : Matrix (Fin m) (Fin m) B) (h : matNorm (Jinv * J₀ - 1) < 1) :
    ∃ Jinv' : Matrix (Fin m) (Fin m) B, Jinv' * J₀ = 1 ∧ matNorm Jinv' ≤ matNorm Jinv := by
  let E : Matrix (Fin m) (Fin m) B := 1 - Jinv * J₀
  have hE : matNorm E < 1 := by
    have hnorm : ∀ i j, ‖E i j‖ = ‖(Jinv * J₀ - 1) i j‖ := fun i j ↦ by
      rw [show E i j = -((Jinv * J₀ - 1) i j) by simp [E], norm_neg]
    simpa only [matNorm, hnorm] using h
  have h1_le : matNorm (1 : Matrix (Fin m) (Fin m) B) ≤ 1 :=
    matNorm_le_of_forall_le zero_le_one fun i j ↦ by by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hpow (n : ℕ) : matNorm (E ^ n) ≤ (matNorm E) ^ n := by
    induction n with
    | zero => simpa using h1_le
    | succ n ih => rw [pow_succ, pow_succ]; exact (matNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (matNorm_nonneg E))
  have hsum (i j : Fin m) : Summable (fun n : ℕ ↦ (E ^ n) i j) :=
    Summable.of_norm_bounded (summable_geometric_of_lt_one (matNorm_nonneg E) hE) fun n ↦
      (norm_entry_le_matNorm (E ^ n) i j).trans (hpow n)
  let S : Matrix (Fin m) (Fin m) B := Matrix.of fun i j ↦ ∑' n : ℕ, (E ^ n) i j
  have hSJ : S * (Jinv * J₀) = 1 := by
    rw [show Jinv * J₀ = 1 - E by simp [E]]; ext i k; rw [Matrix.mul_apply]
    have hterm (j : Fin m) : S i j * (1 - E) j k = ∑' n : ℕ, (E ^ n) i j * (1 - E) j k := by
      simpa only [S, Matrix.of_apply] using ((hsum i j).hasSum.mul_right ((1 - E) j k)).tsum_eq.symm
    simp_rw [hterm]; rw [← Summable.tsum_finsetSum fun j _ ↦ (hsum i j).mul_right ((1 - E) j k)]
    have hdiff (n : ℕ) : ∑ j : Fin m, (E ^ n) i j * (1 - E) j k = (E ^ n) i k - (E ^ (n + 1)) i k := by
      rw [← Matrix.mul_apply, Matrix.mul_sub, Matrix.mul_one, ← pow_succ, Matrix.sub_apply]
    simp_rw [hdiff]; rw [(hsum i k).tsum_sub ((summable_nat_add_iff 1).mpr (hsum i k)),
      (hsum i k).tsum_eq_zero_add, pow_zero, add_sub_cancel_right]
  have hSnorm : matNorm S ≤ 1 := matNorm_le_of_forall_le zero_le_one fun i j ↦
    IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg zero_le_one fun n ↦
      (norm_entry_le_matNorm (E ^ n) i j).trans ((hpow n).trans (pow_le_one₀ (matNorm_nonneg E) hE.le))
  exact ⟨S * Jinv, by rw [Matrix.mul_assoc, hSJ],
    (matNorm_mul_le S Jinv).trans (mul_le_of_le_one_left (matNorm_nonneg Jinv) hSnorm)⟩
end MatrixNeumann
section ExplicitTaylor
def degR {σ : Type*} [Fintype σ] (γ : σ ⊕ σ →₀ ℕ) : ℕ := ∑ s : σ, γ (.inr s)
def polyShiftDiff {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) : MvPolynomial (σ ⊕ σ) K :=
  aeval (fun s ↦ X (.inl s) + X (.inr s)) p - rename .inl p
def polyTaylorRem {σ K : Type*} [Fintype σ] [CommRing K] (p : MvPolynomial σ K) : MvPolynomial (σ ⊕ σ) K :=
  polyShiftDiff p - ∑ s : σ, rename .inl (pderiv s p) * X (.inr s)
def polyWeightBound {τ K : Type*} [NormedCommRing K] (q : MvPolynomial τ K) (k : ℕ) (R : ℝ) : ℝ :=
  ∑ γ ∈ q.support, ‖q.coeff γ‖ * R ^ (γ.sum (fun _ n ↦ n) - k)
theorem polyWeightBound_nonneg {τ K : Type*} [NormedCommRing K] (q : MvPolynomial τ K) (k : ℕ)
    {R : ℝ} (hR : 0 ≤ R) : 0 ≤ polyWeightBound q k R :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

private lemma coeff_aeval_elim_X_zero {σ K : Type*} [CommRing K]
    (q : MvPolynomial (σ ⊕ σ) K) (β : σ →₀ ℕ) :
    (aeval (Sum.elim X (0 : σ → MvPolynomial σ K)) q).coeff β = q.coeff (β.mapDomain Sum.inl) := by
  classical
  induction q using MvPolynomial.induction_on' generalizing β with
  | add p q hp hq => simp [hp, hq]
  | monomial γ a =>
    rw [aeval_monomial, algebraMap_eq]
    by_cases hγ : ∀ s : σ, γ (.inr s) = 0
    · let γ₀ : σ →₀ ℕ := γ.comapDomain .inl Sum.inl_injective.injOn
      have hγ₀ : γ₀.mapDomain .inl = γ :=
        Finsupp.mapDomain_comapDomain .inl Sum.inl_injective γ
          (by rintro (s | s) hs; exact ⟨s, rfl⟩; exact absurd (hγ s) (Finsupp.mem_support_iff.mp hs))
      have hprod : γ.prod (fun s n ↦ (Sum.elim X (0 : σ → MvPolynomial σ K) s) ^ n) = monomial γ₀ 1 := by
        rw [← hγ₀, Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        have hp : (γ₀.prod fun s n ↦ (Sum.elim X (0 : σ → MvPolynomial σ K) (.inl s)) ^ n) =
            γ₀.prod fun s n ↦ (X s : MvPolynomial σ K) ^ n := by simp only [Sum.elim_inl]
        rw [hp, ← one_mul (γ₀.prod fun s n ↦ (X s : MvPolynomial σ K) ^ n), ← C_1, ← monomial_eq]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial, coeff_monomial]
      by_cases h : γ₀ = β
      · have h' : γ = β.mapDomain Sum.inl := by rw [← hγ₀, h]
        simp [h, h']
      · have h' : γ ≠ β.mapDomain Sum.inl := fun he ↦
          h ((Finsupp.mapDomain_injective Sum.inl_injective) (hγ₀.trans he))
        simp [h, h']
    · obtain ⟨s, hs⟩ := not_forall.mp hγ
      have hprod : γ.prod (fun t n ↦ (Sum.elim X (0 : σ → MvPolynomial σ K) t) ^ n) = 0 := by
        rw [Finsupp.prod]; exact Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hs) (by simp [zero_pow hs])
      have hne : γ ≠ β.mapDomain Sum.inl := fun heq ↦ hs <| by
        rw [heq]; exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨t, ht⟩; cases ht)
      rw [hprod, mul_zero, coeff_monomial]; simp [hne]

private lemma pderiv_inr_aeval_add {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) (k : σ) :
    pderiv (.inr k) (aeval (fun s ↦ (X (.inl s) + X (.inr s) : MvPolynomial (σ ⊕ σ) K)) p) =
      aeval (fun s ↦ X (.inl s) + X (.inr s)) (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, pderiv_mul, hp, map_add, pderiv_X, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp [mul_comm, add_comm]
    · simp [hjk]
private lemma pderiv_inr_rename_inl {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) (k : σ) :
    pderiv (.inr k) (rename Sum.inl p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp | add p q hp hq => simp [hp, hq] | mul_X p j hp => simp [hp]
private lemma aeval_elim_X_zero_polyShiftDiff {σ K : Type*} [CommRing K] (p : MvPolynomial σ K) :
    aeval (Sum.elim X (0 : σ → MvPolynomial σ K)) (polyShiftDiff p) = 0 := by
  rw [polyShiftDiff, map_sub, ← AlgHom.comp_apply, aeval_rename]
  have h1 : (aeval (Sum.elim X (0 : σ → MvPolynomial σ K))).comp
      (aeval (fun s ↦ (X (.inl s) + X (.inr s) : MvPolynomial (σ ⊕ σ) K))) = AlgHom.id K _ := by
    apply algHom_ext; intro s; simp
  have h2 : aeval (Sum.elim X (0 : σ → MvPolynomial σ K) ∘ Sum.inl) p = p := aeval_X_left_apply p
  rw [h1, AlgHom.id_apply, h2, sub_self]
theorem one_le_degR_polyShiftDiff {σ K : Type*} [Fintype σ] [CommRing K]
    (p : MvPolynomial σ K) {γ : σ ⊕ σ →₀ ℕ} (hγ : γ ∈ (polyShiftDiff p).support) : 1 ≤ degR γ := by
  by_contra hlt; push Not at hlt
  have hz : ∀ s : σ, γ (.inr s) = 0 := fun s ↦ Nat.eq_zero_of_le_zero <|
    (Finset.single_le_sum (f := fun r ↦ γ (.inr r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans
      (Nat.lt_one_iff.mp hlt).le
  let γ₀ : σ →₀ ℕ := γ.comapDomain .inl Sum.inl_injective.injOn
  have hγ₀ : γ₀.mapDomain .inl = γ :=
    Finsupp.mapDomain_comapDomain .inl Sum.inl_injective γ
      (by rintro (s | s) hs; exact ⟨s, rfl⟩; exact absurd (hz s) (Finsupp.mem_support_iff.mp hs))
  have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff γ₀) (aeval_elim_X_zero_polyShiftDiff p)
  rw [coeff_aeval_elim_X_zero, hγ₀] at hc; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
  exact Finsupp.mem_support_iff.mp hγ hc
theorem two_le_degR_polyTaylorRem {σ K : Type*} [Fintype σ] [CommRing K]
    (p : MvPolynomial σ K) {γ : σ ⊕ σ →₀ ℕ} (hγ : γ ∈ (polyTaylorRem p).support) : 2 ≤ degR γ := by
  classical
  have h0 : aeval (Sum.elim X (0 : σ → MvPolynomial σ K)) (polyTaylorRem p) = 0 := by
    rw [polyTaylorRem, map_sub, aeval_elim_X_zero_polyShiftDiff, map_sum]; simp [Finset.sum_eq_zero]
  by_contra hlt; push Not at hlt
  by_cases hdeg0 : degR γ = 0
  · have hz : ∀ s : σ, γ (.inr s) = 0 := fun s ↦ Nat.eq_zero_of_le_zero <|
      (Finset.single_le_sum (f := fun r ↦ γ (.inr r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans hdeg0.le
    let γ₀ : σ →₀ ℕ := γ.comapDomain .inl Sum.inl_injective.injOn
    have hγ₀ : γ₀.mapDomain .inl = γ := Finsupp.mapDomain_comapDomain .inl Sum.inl_injective γ
      (by rintro (s | s) hs; exact ⟨s, rfl⟩; exact absurd (hz s) (Finsupp.mem_support_iff.mp hs))
    have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff γ₀) h0
    rw [coeff_aeval_elim_X_zero, hγ₀] at hc; simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact Finsupp.mem_support_iff.mp hγ hc
  · have hdeg1 : degR γ = 1 := by omega
    obtain ⟨s, hs⟩ : ∃ s : σ, γ (.inr s) ≠ 0 := by
      by_contra h; push Not at h; exact hdeg0 (Finset.sum_eq_zero fun s _ ↦ h s)
    have hs1 : γ (.inr s) = 1 := le_antisymm
      ((Finset.single_le_sum (f := fun r ↦ γ (.inr r)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ s)).trans hdeg1.le)
      (Nat.pos_of_ne_zero hs)
    have hs0 : ∀ t : σ, t ≠ s → γ (.inr t) = 0 := fun t hts ↦ Nat.eq_zero_of_le_zero <| by
      have hsum := Finset.add_sum_erase (Finset.univ : Finset σ) (fun r ↦ γ (.inr r)) (Finset.mem_univ s)
      have hrest : ∑ r ∈ Finset.univ.erase s, γ (.inr r) = 0 := by
        have h' : degR γ = γ (.inr s) + ∑ r ∈ Finset.univ.erase s, γ (.inr r) := hsum.symm; omega
      exact (Finset.single_le_sum (f := fun r ↦ γ (.inr r)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩)).trans hrest.le
    have hpderiv0 : aeval (Sum.elim X (0 : σ → MvPolynomial σ K)) (pderiv (.inr s) (polyTaylorRem p)) = 0 := by
      simp only [polyTaylorRem, polyShiftDiff, map_sub, pderiv_inr_aeval_add, pderiv_inr_rename_inl, map_zero]
      have hsum : pderiv (.inr s) (∑ t : σ, rename Sum.inl (pderiv t p) * X (.inr t)) = rename Sum.inl (pderiv s p) := by
        rw [map_sum, Finset.sum_eq_single s]
        · rw [pderiv_mul, pderiv_inr_rename_inl, zero_mul, zero_add, pderiv_X_self, mul_one]
        · intro t _ hts; rw [pderiv_mul, pderiv_inr_rename_inl, zero_mul, zero_add,
            pderiv_X_of_ne (fun h ↦ hts (Sum.inr.inj h)), mul_zero]
        · simp
      rw [sub_zero, hsum, ← map_sub]; exact aeval_elim_X_zero_polyShiftDiff (pderiv s p)
    let γ' := γ - Finsupp.single (.inr s) 1
    have hγ'_zero : ∀ t : σ, γ' (.inr t) = 0 := fun t ↦ by by_cases hts : t = s <;> simp [γ', hts, hs1, hs0 t]
    let γ₀ : σ →₀ ℕ := γ'.comapDomain Sum.inl Sum.inl_injective.injOn
    have hγ₀ : γ₀.mapDomain Sum.inl = γ' := Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective γ'
      (by rintro (t | t) ht; exact ⟨t, rfl⟩; exact absurd (hγ'_zero t) (Finsupp.mem_support_iff.mp ht))
    have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff γ₀) hpderiv0
    rw [coeff_aeval_elim_X_zero, hγ₀, coeff_pderiv, Finsupp.sub_add_single_one_cancel (by omega), hγ'_zero s] at hc
    simp only [Nat.cast_zero, zero_add, mul_one, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
    exact Finsupp.mem_support_iff.mp hγ hc
theorem norm_aeval_polyWeightBound {σ K B : Type*} [Fintype σ]
    [NontriviallyNormedField K] [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B]
    (q : MvPolynomial (σ ⊕ σ) K) (k : ℕ) (hk : ∀ γ ∈ q.support, k ≤ degR γ)
    {R : ℝ} (hR : 1 ≤ R) (x h : σ → B) (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ R) :
    ‖aeval (Sum.elim x h) q‖ ≤ polyWeightBound q k R * ‖h‖ ^ k := by
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg (polyWeightBound_nonneg q k hR₀) (pow_nonneg (norm_nonneg h) k)) fun γ hγ ↦ ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one]
  have hdeg_split : γ.sum (fun _ n ↦ n) = ∑ s : σ, γ (.inl s) + degR γ := by
    rw [Finsupp.sum_fintype γ (fun _ n ↦ n) (fun _ ↦ rfl), Fintype.sum_sum_type]; rfl
  have norm_finprod_le : ∀ (s : Finset σ) (f : σ → B), ‖∏ i ∈ s, f i‖ ≤ ∏ i ∈ s, ‖f i‖ := fun s f ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha]; exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))
  have hx_le : ‖∏ s : σ, x s ^ γ (.inl s)‖ ≤ R ^ (∑ s : σ, γ (.inl s)) :=
    (norm_finprod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ by
      rcases Nat.eq_zero_or_pos (γ (.inl s)) with hn | hn
      · rw [hn, pow_zero, pow_zero, norm_one]
      · exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x s).trans hx) _)).trans_eq
      (Finset.prod_pow_eq_pow_sum Finset.univ (fun s ↦ γ (.inl s)) R))
  have hh_le : ‖∏ s : σ, h s ^ γ (.inr s)‖ ≤ ‖h‖ ^ (degR γ) :=
    (norm_finprod_le _ _).trans ((Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ by
      rcases Nat.eq_zero_or_pos (γ (.inr s)) with hn | hn
      · rw [hn, pow_zero, pow_zero, norm_one]
      · exact (norm_pow_le' _ hn).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm h s) _)).trans_eq
      (Finset.prod_pow_eq_pow_sum Finset.univ (fun s ↦ γ (.inr s)) ‖h‖))
  have hprod : ‖γ.prod (fun s n ↦ Sum.elim x h s ^ n)‖ ≤ R ^ (γ.sum (fun _ n ↦ n) - k) * ‖h‖ ^ k := by
    rw [Finsupp.prod_fintype γ _ fun _ ↦ pow_zero _, Fintype.prod_sum_type]
    have h1 : degR γ = (degR γ - k) + k := (Nat.sub_add_cancel (hk γ hγ)).symm
    have h2 : γ.sum (fun _ n ↦ n) - k = ∑ s : σ, γ (.inl s) + (degR γ - k) := by omega
    refine (norm_mul_le _ _).trans ((mul_le_mul hx_le hh_le (norm_nonneg _) (pow_nonneg hR₀ _)).trans ?_)
    rw [h1, pow_add, ← mul_assoc, h2, pow_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh _)
      (pow_nonneg hR₀ _)) (pow_nonneg (norm_nonneg _) k)
  calc ‖(q.coeff γ • (1 : B)) * γ.prod (fun s n ↦ Sum.elim x h s ^ n)‖
      ≤ ‖q.coeff γ • (1 : B)‖ * ‖γ.prod (fun s n ↦ Sum.elim x h s ^ n)‖ := norm_mul_le _ _
    _ ≤ ‖q.coeff γ‖ * (R ^ (γ.sum (fun _ n ↦ n) - k) * ‖h‖ ^ k) :=
        mul_le_mul ((norm_smul_le _ (1 : B)).trans_eq (by simp)) hprod (norm_nonneg _) (norm_nonneg _)
    _ = (‖q.coeff γ‖ * R ^ (γ.sum (fun _ n ↦ n) - k)) * ‖h‖ ^ k := by ring
    _ ≤ polyWeightBound q k R * ‖h‖ ^ k := mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun α ↦ ‖q.coeff α‖ * R ^ (α.sum (fun _ n ↦ n) - k))
          (fun α _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR₀ _)) hγ) (pow_nonneg (norm_nonneg h) k)

theorem norm_aeval_shift_sub_le {σ K B : Type*} [Fintype σ]
    [NontriviallyNormedField K] [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B]
    (q : MvPolynomial σ K) {R : ℝ} (hR : 1 ≤ R) (x h : σ → B) (hx : ‖x‖ ≤ R) (hh : ‖h‖ ≤ R) :
    ‖aeval (x + h) q - aeval x q‖ ≤ polyWeightBound (polyShiftDiff q) 1 R * ‖h‖ := by
  have hbind : aeval (Sum.elim x h) (aeval (fun s ↦ (X (.inl s) + X (.inr s) : MvPolynomial (σ ⊕ σ) K)) q) =
      aeval (x + h) q := by
    rw [← AlgHom.comp_apply]; congr 1; apply algHom_ext; intro s; simp
  have hae : aeval (x + h) q - aeval x q = aeval (Sum.elim x h) (polyShiftDiff q) := by
    rw [polyShiftDiff, map_sub, hbind, aeval_rename]; rfl
  simpa [hae] using norm_aeval_polyWeightBound (polyShiftDiff q) 1
    (fun _ ↦ one_le_degR_polyShiftDiff q) hR x h hx hh

def sysTaylorConst {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) (R : ℝ) : ℝ :=
  ∑ i : Fin m, (polyWeightBound (polyTaylorRem (P i)) 2 R +
    ∑ j : Fin m, polyWeightBound (polyShiftDiff (pderiv (.inr j) (P i))) 1 R)
theorem sysTaylorConst_nonneg {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ sysTaylorConst P R :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (polyWeightBound_nonneg _ 2 hR)
    (Finset.sum_nonneg fun _ _ ↦ polyWeightBound_nonneg _ 1 hR)
theorem eval_sub_pderiv_eq {g m : ℕ} {K B : Type*} [CommRing K] [CommRing B] [Algebra K B]
    (x₀ : Fin g → B) (p : MvPolynomial (Fin g ⊕ Fin m) K) :
    let q : MvPolynomial (Fin m) B := eval₂ (MvPolynomial.C.comp (algebraMap K B))
      (Sum.elim (fun j ↦ MvPolynomial.C (x₀ j)) MvPolynomial.X) p
    (∀ y : Fin m → B, eval y q = aeval (Sum.elim x₀ y) p) ∧
    (∀ j : Fin m, ∀ y : Fin m → B, eval y (pderiv j q) = aeval (Sum.elim x₀ y) (pderiv (.inr j) p)) := by
  have hev : ∀ r (y : Fin m → B), eval y (eval₂ (MvPolynomial.C.comp (algebraMap K B))
      (Sum.elim (fun j ↦ MvPolynomial.C (x₀ j)) MvPolynomial.X) r) = aeval (Sum.elim x₀ y) r := by
    intro r y; induction r using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a s ha => cases s <;> simp [ha]
  refine ⟨hev p, fun j y ↦ ?_⟩
  have hp : ∀ r, pderiv j (eval₂ (MvPolynomial.C.comp (algebraMap K B))
      (Sum.elim (fun k ↦ MvPolynomial.C (x₀ k)) MvPolynomial.X) r) =
      eval₂ (MvPolynomial.C.comp (algebraMap K B))
        (Sum.elim (fun k ↦ MvPolynomial.C (x₀ k)) MvPolynomial.X) (pderiv (.inr j) r) := by
    intro r; induction r using MvPolynomial.induction_on with
    | C a => simp
    | add a b ha hb => simp [ha, hb]
    | mul_X a s ha =>
      rw [eval₂_mul, eval₂_X, pderiv_mul, pderiv_mul, eval₂_add, eval₂_mul, eval₂_mul, eval₂_X, ha]
      cases s with
      | inl k => simp
      | inr k =>
        dsimp only [Sum.elim_inr]
        by_cases hjk : k = j
        · subst hjk; simp
        · rw [pderiv_X_of_ne hjk, pderiv_X_of_ne (fun h ↦ hjk (Sum.inr.inj h))]; simp
  rw [hp p, hev]

private lemma polyTaylorRem_le_sys {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) {R : ℝ} (hR : 0 ≤ R) (i : Fin m) :
    polyWeightBound (polyTaylorRem (P i)) 2 R ≤ sysTaylorConst P R := by
  let a : Fin m → ℝ := fun k ↦ polyWeightBound (polyTaylorRem (P k)) 2 R
  let b : Fin m → Fin m → ℝ := fun k j ↦ polyWeightBound (polyShiftDiff (pderiv (.inr j) (P k))) 1 R
  have ha (k : Fin m) : 0 ≤ a k := polyWeightBound_nonneg _ 2 hR
  have hb (k j : Fin m) : 0 ≤ b k j := polyWeightBound_nonneg _ 1 hR
  show a i ≤ ∑ k : Fin m, (a k + ∑ j : Fin m, b k j)
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ hb i j)).trans
    (Finset.single_le_sum (fun k _ ↦ add_nonneg (ha k) (Finset.sum_nonneg fun j _ ↦ hb k j)) (Finset.mem_univ i))

private lemma polyJacDiff_le_sys {g m : ℕ} {K : Type*} [NontriviallyNormedField K]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) {R : ℝ} (hR : 0 ≤ R) (i j : Fin m) :
    polyWeightBound (polyShiftDiff (pderiv (.inr j) (P i))) 1 R ≤ sysTaylorConst P R := by
  let a : Fin m → ℝ := fun k ↦ polyWeightBound (polyTaylorRem (P k)) 2 R
  let b : Fin m → Fin m → ℝ := fun k j ↦ polyWeightBound (polyShiftDiff (pderiv (.inr j) (P k))) 1 R
  have ha (k : Fin m) : 0 ≤ a k := polyWeightBound_nonneg _ 2 hR
  have hb (k j : Fin m) : 0 ≤ b k j := polyWeightBound_nonneg _ 1 hR
  show b i j ≤ ∑ k : Fin m, (a k + ∑ l : Fin m, b k l)
  exact ((Finset.single_le_sum (fun l _ ↦ hb i l) (Finset.mem_univ j)).trans
    (le_add_of_nonneg_left (ha i))).trans
    (Finset.single_le_sum (fun k _ ↦ add_nonneg (ha k) (Finset.sum_nonneg fun l _ ↦ hb k l)) (Finset.mem_univ i))
theorem sys_taylor_bound {g m : ℕ} {K B : Type*} [NontriviallyNormedField K]
    [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [NormedAlgebra K B]
    (P : Fin m → MvPolynomial (Fin g ⊕ Fin m) K) {R : ℝ} (hR : 1 ≤ R)
    (x₀ : Fin g → B) (hx₀ : ‖x₀‖ ≤ R) (z h : Fin m → B) (hz : ‖z‖ ≤ R) (hh : ‖h‖ ≤ R) :
    let Q : Fin m → MvPolynomial (Fin m) B := fun i ↦
      eval₂ (MvPolynomial.C.comp (algebraMap K B)) (Sum.elim (fun j ↦ MvPolynomial.C (x₀ j)) MvPolynomial.X) (P i)
    ‖evalSys Q (z + h) - evalSys Q z - (jacSys Q z).mulVec h‖ ≤ sysTaylorConst P R * ‖h‖ ^ 2 ∧
      matNorm (jacSys Q (z + h) - jacSys Q z) ≤ sysTaylorConst P R * ‖h‖ := by
  intro Q; have hQ_eval (i : Fin m) (y : Fin m → B) := (eval_sub_pderiv_eq x₀ (P i)).1 y
  have hQ_pderiv (i j : Fin m) (y : Fin m → B) := (eval_sub_pderiv_eq x₀ (P i)).2 j y
  have hR₀ : 0 ≤ R := zero_le_one.trans hR
  have hx_bound : ‖Sum.elim x₀ z‖ ≤ R := (pi_norm_le_iff_of_nonneg hR₀).2 fun s ↦ by
    cases s with | inl j => exact (norm_le_pi_norm x₀ j).trans hx₀ | inr i => exact (norm_le_pi_norm z i).trans hz
  have hh_eq : ‖Sum.elim (0 : Fin g → B) h‖ ≤ ‖h‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg h)).2 fun s ↦ by cases s <;> simp [norm_le_pi_norm]
  have hh_bound : ‖Sum.elim (0 : Fin g → B) h‖ ≤ R := hh_eq.trans hh
  have hsum_add : Sum.elim x₀ z + Sum.elim (0 : Fin g → B) h = Sum.elim x₀ (z + h) := by ext s; cases s <;> simp
  have hL_nn : 0 ≤ sysTaylorConst P R := sysTaylorConst_nonneg P hR₀
  have haeval_bind (q : MvPolynomial (Fin g ⊕ Fin m) K) :
      aeval (Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h))
        (aeval (fun s ↦ (X (.inl s) + X (.inr s) : MvPolynomial ((Fin g ⊕ Fin m) ⊕ (Fin g ⊕ Fin m)) K)) q) =
      aeval (Sum.elim x₀ (z + h)) q := by
    have hcomp : (aeval (Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h))).comp
        (aeval (fun s ↦ (X (.inl s) + X (.inr s) : MvPolynomial ((Fin g ⊕ Fin m) ⊕ (Fin g ⊕ Fin m)) K))) =
        aeval (Sum.elim x₀ (z + h)) := by apply algHom_ext; intro s; simp [← hsum_add]
    exact AlgHom.congr_fun hcomp q
  have hinl : Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h) ∘ Sum.inl = Sum.elim x₀ z := rfl
  refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg hL_nn (sq_nonneg _))).2 fun i ↦ ?_,
    matNorm_le_of_forall_le (mul_nonneg hL_nn (norm_nonneg _)) fun i j ↦ ?_⟩
  · have hae : eval (z + h) (Q i) - eval z (Q i) - ((jacSys Q z).mulVec h) i =
        aeval (Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h)) (polyTaylorRem (P i)) := by
      have hj (j : Fin m) : jacSys Q z i j = aeval (Sum.elim x₀ z) (pderiv (.inr j) (P i)) := hQ_pderiv i j z
      rw [hQ_eval, hQ_eval, Matrix.mulVec, dotProduct]
      simp_rw [hj]
      rw [polyTaylorRem, polyShiftDiff, map_sub, map_sub, haeval_bind, aeval_rename, hinl, map_sum, Fintype.sum_sum_type]
      have hL0 : ∑ j : Fin g, aeval (Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h))
          (rename Sum.inl (pderiv (Sum.inl j) (P i)) * X (Sum.inr (Sum.inl j))) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [map_mul, aeval_X, Sum.elim_inr, Sum.elim_inl, Pi.zero_apply, mul_zero]
      have hR1 : ∑ j : Fin m, aeval (Sum.elim (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h))
          (rename Sum.inl (pderiv (Sum.inr j) (P i)) * X (Sum.inr (Sum.inr j))) =
          ∑ j : Fin m, aeval (Sum.elim x₀ z) (pderiv (.inr j) (P i)) * h j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, aeval_rename, hinl, aeval_X, Sum.elim_inr, Sum.elim_inr]
      rw [hL0, zero_add, hR1]
    rw [Pi.sub_apply, Pi.sub_apply, evalSys, evalSys, hae]
    have hrem : ∀ γ ∈ (polyTaylorRem (P i)).support, 2 ≤ degR γ := fun _ hγ ↦ two_le_degR_polyTaylorRem (P i) hγ
    have hbd := norm_aeval_polyWeightBound (polyTaylorRem (P i)) 2 hrem
      hR (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h) hx_bound hh_bound
    have hle1 : polyWeightBound (polyTaylorRem (P i)) 2 R ≤ sysTaylorConst P R := polyTaylorRem_le_sys P hR₀ i
    have hle2 : ‖Sum.elim (0 : Fin g → B) h‖ ^ 2 ≤ ‖h‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh_eq 2
    exact hbd.trans (mul_le_mul hle1 hle2 (sq_nonneg _) hL_nn)
  · rw [Matrix.sub_apply, jacSys, jacSys, hQ_pderiv, hQ_pderiv, ← hsum_add]
    have hbd := norm_aeval_shift_sub_le (pderiv (.inr j) (P i)) hR (Sum.elim x₀ z) (Sum.elim (0 : Fin g → B) h) hx_bound hh_bound
    have hle1 : polyWeightBound (polyShiftDiff (pderiv (.inr j) (P i))) 1 R ≤ sysTaylorConst P R := polyJacDiff_le_sys P hR₀ i j
    exact hbd.trans (mul_le_mul hle1 hh_eq (norm_nonneg _) hL_nn)
end ExplicitTaylor
end Lib.AlgebraicGeometry.Degeneration
