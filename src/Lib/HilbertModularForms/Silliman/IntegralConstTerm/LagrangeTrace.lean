module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Lagrange-Euler Trace Identity and Cyclotomic Difference Unit Lemma

Helper lemmas for unramified cyclotomic trace descent:
1. `isUnit_of_coprime_dvr`: `(m : O)` is a unit in a finite `ℤ_[p]`-DVR `O` when `Nat.Coprime m p`.
2. `sum_pow_div_prod_sub_eq_one`: `∑ i, (r i)^(d-1) / ∏ j ≠ i, (r i - r j) = 1`.
3. `isUnit_diff_prod_of_coprime`: `∏ σ ≠ 1, (ζ - act σ ζ)` is a unit in `integralClosure O L`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.BrumerStark Lib.HilbertModularForms.Silliman

section LagrangeTrace

variable {p : ℕ} [Fact p.Prime]

/-- If `Nat.Coprime m p` in a finite `ℤ_[p]`-DVR `O`, then `(m : O)` is a unit in `O`. -/
theorem isUnit_of_coprime_dvr (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {m : ℕ} (hcop : Nat.Coprime m p) : IsUnit (m : O) := by
  have : IsAdicComplete (Ideal.span {(p : O)}) O := isAdicComplete_span_prime_of_finite (p := p) O
  have hp_mem : (p : O) ∈ IsLocalRing.maximalIdeal O :=
    (IsLocalRing.ringJacobson_eq_maximalIdeal O ▸ IsAdicComplete.le_jacobson (Ideal.span {(p : O)}))
      (Ideal.subset_span rfl)
  have hbez : (Nat.gcdA m p : ℤ) * (m : ℤ) + (Nat.gcdB m p : ℤ) * (p : ℤ) = 1 := by
    simpa [hcop.gcd_eq_one, mul_comm] using (Nat.gcd_eq_gcd_ab m p).symm
  have hbezO : (Nat.gcdA m p : O) * (m : O) + (Nat.gcdB m p : O) * (p : O) = 1 := by
    simpa using congrArg (Int.cast : ℤ → O) hbez
  have hm_not_max : (m : O) ∉ IsLocalRing.maximalIdeal O := fun hm ↦ by
    have h1 : (1 : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [← hbezO]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hm) (Ideal.mul_mem_left _ _ hp_mem)
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  exact IsLocalRing.notMem_maximalIdeal.mp hm_not_max

/-- A polynomial of degree `< n` vanishing at `n` distinct points over a field is zero. -/
private lemma poly_eq_zero_of_natDegree_lt_of_roots {L : Type*} [Field L]
    {Q : Polynomial L} {ι : Type*} [Fintype ι] {r : ι → L} (hr_inj : Function.Injective r)
    (hQ_deg : Q.natDegree < Fintype.card ι) (hQ_zero : ∀ i : ι, Q.eval (r i) = 0) :
    Q = 0 := by
  classical
  by_contra hQ0
  let s : Finset L := Finset.univ.image r
  have hs_card : s.card = Fintype.card ι :=
    Finset.card_image_of_injective Finset.univ hr_inj
  have hs_sub : ∀ x ∈ s, x ∈ Q.roots := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Polynomial.mem_roots hQ0).mpr (hQ_zero i)
  have hle : s.card ≤ Q.roots.card :=
    (Finset.card_le_card fun x hx ↦ Multiset.mem_toFinset.mpr (hs_sub x hx)).trans
      (Multiset.toFinset_card_le Q.roots)
  have hdeg := Polynomial.card_roots' Q
  omega

/-- Lagrange-Euler trace identity over any field `L`: for distinct `r : ι → L` (`Nonempty ι`),
`∑ i : ι, (r i)^(d - 1) / (∏ j ≠ i, (r i - r j)) = 1`. -/
theorem sum_pow_div_prod_sub_eq_one {L : Type*} [Field L]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {r : ι → L} (hr_inj : Function.Injective r) :
    ∑ i : ι, (r i) ^ (Fintype.card ι - 1) / (∏ j ∈ Finset.univ.erase i, (r i - r j)) = 1 := by
  let d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  let c : ι → L := fun i ↦
    (r i) ^ (d - 1) / (∏ j ∈ Finset.univ.erase i, (r i - r j))
  let M : ι → Polynomial L := fun i ↦
    ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (r j))
  let Q : Polynomial L := Polynomial.X ^ (d - 1) - ∑ i : ι, Polynomial.C (c i) * M i
  have hM_monic : ∀ i, (M i).Monic := fun i ↦
    Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (r j)
  have hM_deg : ∀ i, (M i).natDegree = d - 1 := fun i ↦ by
    dsimp only [M]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C (r j)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ i), d]
  have hQ_deg : Q.natDegree < d := by
    have h1 : (Polynomial.X ^ (d - 1) : Polynomial L).natDegree ≤ d - 1 := by simp
    have h2 : (∑ i : ι, Polynomial.C (c i) * M i).natDegree ≤ d - 1 :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
        (Polynomial.natDegree_C_mul_le _ _).trans (hM_deg i).le
    have hsub := Polynomial.natDegree_sub_le (Polynomial.X ^ (d - 1) : Polynomial L)
      (∑ i : ι, Polynomial.C (c i) * M i)
    calc Q.natDegree ≤ max (Polynomial.X ^ (d - 1) : Polynomial L).natDegree
          (∑ i : ι, Polynomial.C (c i) * M i).natDegree := hsub
      _ ≤ max (d - 1) (d - 1) := max_le_max h1 h2
      _ = d - 1 := max_self _
      _ < d := by omega
  have hQ_roots : ∀ k : ι, Q.eval (r k) = 0 := fun k ↦ by
    have hM_eval : ∀ i : ι, (M i).eval (r k) =
        if i = k then ∏ j ∈ Finset.univ.erase k, (r k - r j) else 0 := fun i ↦ by
      split_ifs with hik
      · subst hik; simp [M, Polynomial.eval_prod]
      · simp only [M, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩)
          (sub_self (r k))
    have hprod_ne : (∏ j ∈ Finset.univ.erase k, (r k - r j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (hr_inj h).symm
    have heval_sum : (∑ i : ι, Polynomial.C (c i) * M i).eval (r k) =
        ∑ i : ι, c i * (M i).eval (r k) := by
      change (Polynomial.evalRingHom (r k)) (∑ i : ι, Polynomial.C (c i) * M i) = _
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ by simp
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, heval_sum, hM_eval]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [ite_true]; dsimp only [c]; rw [div_mul_cancel₀ _ hprod_ne, sub_self]
  have hQ0 : Q = 0 := poly_eq_zero_of_natDegree_lt_of_roots hr_inj hQ_deg hQ_roots
  have hcoeff := congrArg (fun P : Polynomial L ↦ P.coeff (d - 1)) hQ0
  simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_true,
    Polynomial.coeff_zero, sub_eq_zero] at hcoeff
  change 1 = (Polynomial.lcoeff L (d - 1)) (∑ i : ι, Polynomial.C (c i) * M i) at hcoeff
  rw [map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] at hcoeff
  have hM_coeff : ∀ i : ι, (M i).coeff (d - 1) = 1 := fun i ↦ by
    rw [← hM_deg i]; exact (hM_monic i).leadingCoeff
  simp_rw [hM_coeff, mul_one] at hcoeff
  exact hcoeff.symm

private lemma prod_one_sub_eq_deriv_eval {O : Type} [CommRing O] [IsDomain O]
    {L : Type*} [Field L] [Algebra O L] {ζ : integralClosure O L} {m : ℕ} (hm : 1 < m)
    (hζL : IsPrimitiveRoot (ζ : L) m) :
    ∏ k ∈ (Finset.range m).erase 1, (ζ - ζ ^ k) = (m : integralClosure O L) * ζ ^ (m - 1) := by
  apply Subtype.val_injective
  change (integralClosure O L).val (∏ k ∈ (Finset.range m).erase 1, (ζ - ζ ^ k)) =
    (integralClosure O L).val ((m : integralClosure O L) * ζ ^ (m - 1))
  simp only [map_prod, map_sub, map_pow, map_mul, map_natCast]
  have hpoly_dvd : (∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C ((ζ : L) ^ k))) ∣
      (Polynomial.X ^ m - 1 : Polynomial L) := by
    refine Finset.prod_dvd_of_coprime (fun i hi j hj hij ↦ ?_) (fun k _ ↦ ?_)
    · refine Polynomial.isCoprime_X_sub_C_of_isUnit_sub (IsUnit.mk0 _ (sub_ne_zero.mpr ?_))
      exact fun h ↦ hij (hζL.injOn_pow hi hj h)
    · rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul,
        mul_comm k m, pow_mul, hζL.pow_eq_one, one_pow, sub_self]
  have hpoly_eq : (Polynomial.X ^ m - 1 : Polynomial L) =
      ∏ k ∈ Finset.range m, (Polynomial.X - Polynomial.C ((ζ : L) ^ k)) := by
    refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _)
      (Polynomial.monic_X_pow_sub_C 1 (by omega : m ≠ 0)) hpoly_dvd ?_
    rw [show (Polynomial.X ^ m - 1 : Polynomial L) = Polynomial.X ^ m - Polynomial.C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C,
      Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    rw [Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _]
    simp
  have hderiv_prod : ∀ s : Finset ℕ,
      (∏ k ∈ s, (Polynomial.X - Polynomial.C ((ζ : L) ^ k))).derivative =
        ∑ k ∈ s, ∏ j ∈ s.erase k, (Polynomial.X - Polynomial.C ((ζ : L) ^ j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
        Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, ih,
        Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
      rw [Finset.erase_insert_of_ne hak, Finset.prod_insert (by simp [ha])]
  have hderiv := congrArg (fun P : Polynomial L ↦ P.derivative.eval (ζ : L)) hpoly_eq
  rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
    sub_zero, hderiv_prod] at hderiv
  have hderiv' : (Polynomial.C (m : L) * Polynomial.X ^ (m - 1)).eval (ζ : L) =
      ∑ i ∈ Finset.range m,
        Polynomial.eval (ζ : L)
          (∏ j ∈ (Finset.range m).erase i, (Polynomial.X - Polynomial.C ((ζ : L) ^ j))) := by
    rw [hderiv, ← Polynomial.coe_evalRingHom (ζ : L), map_sum]
  have h1mem : (1 : ℕ) ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hsum_eq : (∑ i ∈ Finset.range m,
      Polynomial.eval (ζ : L)
        (∏ j ∈ (Finset.range m).erase i, (Polynomial.X - Polynomial.C ((ζ : L) ^ j)))) =
      ∏ j ∈ (Finset.range m).erase 1, ((ζ : L) - (ζ : L) ^ j) := by
    rw [Finset.sum_eq_single 1]
    · simp [Polynomial.eval_prod]
    · intro b _ hb1
      simp only [Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hb1, h1mem⟩) ?_
      simp
    · intro h1; exact absurd h1mem h1
  rw [hsum_eq] at hderiv'
  simpa using hderiv'.symm

/-- Product of `ζ - σ ζ` over `σ ≠ 1` is a unit in `integralClosure O L` when `Nat.Coprime m p`. -/
theorem isUnit_diff_prod_of_coprime (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O]
    {L : Type*} [Field L] [Algebra O L] {K : Type*} [Field K] [Algebra K L]
    [Fintype (L ≃ₐ[K] L)] [DecidableEq (L ≃ₐ[K] L)]
    (act : (L ≃ₐ[K] L) → (integralClosure O L ≃ₐ[O] integralClosure O L))
    (hact_coe : ∀ σ (x : integralClosure O L), ((act σ x : integralClosure O L) : L) = σ (x : L))
    {m : ℕ} (hm : 0 < m) [NeZero m] (hcop : Nat.Coprime m p)
    {ζ : integralClosure O L} (hζ : IsPrimitiveRoot ζ m) (hζL : IsPrimitiveRoot (ζ : L) m)
    (hact_inj : Function.Injective (fun σ : L ≃ₐ[K] L ↦ σ (ζ : L))) :
    IsUnit (∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (ζ - act σ ζ)) := by
  classical
  by_cases hm1 : m = 1
  · subst hm1
    have hemp : Finset.univ.erase (1 : L ≃ₐ[K] L) = ∅ := by
      ext σ
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
        iff_false, not_not]
      exact hact_inj (by
        have h1 : (ζ : L) = 1 := by simpa using hζL.pow_eq_one
        change σ (ζ : L) = (1 : L ≃ₐ[K] L) (ζ : L)
        rw [h1, map_one, map_one])
    rw [hemp, Finset.prod_empty]; exact isUnit_one
  have hm_gt1 : 1 < m := by omega
  have hm_unit : IsUnit (m : integralClosure O L) := by
    simpa using (isUnit_of_coprime_dvr (p := p) O hcop).map (algebraMap O (integralClosure O L))
  have hζ_unit : IsUnit ζ := ⟨⟨ζ, ζ ^ (m - 1),
    by rw [← pow_succ', Nat.sub_add_cancel hm, hζ.pow_eq_one],
    by rw [← pow_succ, Nat.sub_add_cancel hm, hζ.pow_eq_one]⟩, rfl⟩
  have hmζ_unit : IsUnit ((m : integralClosure O L) * ζ ^ (m - 1)) := hm_unit.mul (hζ_unit.pow _)
  have hprod_all := prod_one_sub_eq_deriv_eval (O := O) hm_gt1 hζL
  have hk_ex : ∀ σ : L ≃ₐ[K] L, ∃ k ∈ Finset.range m, ζ ^ k = act σ ζ := fun σ ↦ by
    have hpow : (act σ ζ) ^ m = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨k, hklt, hkeq⟩ := hζ.eq_pow_of_pow_eq_one hpow
    exact ⟨k, Finset.mem_range.mpr hklt, hkeq⟩
  let kFn : (L ≃ₐ[K] L) → ℕ := fun σ ↦ (hk_ex σ).choose
  have hkFn_mem : ∀ σ, kFn σ ∈ Finset.range m := fun σ ↦ (hk_ex σ).choose_spec.1
  have hkFn_eq : ∀ σ, ζ ^ (kFn σ) = act σ ζ := fun σ ↦ (hk_ex σ).choose_spec.2
  have hkFn_inj : Function.Injective kFn := fun σ₁ σ₂ h ↦ by
    apply hact_inj
    change σ₁ (ζ : L) = σ₂ (ζ : L)
    rw [← hact_coe σ₁ ζ, ← hact_coe σ₂ ζ, ← hkFn_eq σ₁, ← hkFn_eq σ₂, h]
  let S_img := (Finset.univ.erase (1 : L ≃ₐ[K] L)).image kFn
  have hS_sub : S_img ⊆ (Finset.range m).erase 1 := by
    intro k hk
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_erase] at hσ ⊢
    refine ⟨fun h1 ↦ hσ.1 (hact_inj ?_), hkFn_mem σ⟩
    change σ (ζ : L) = (1 : L ≃ₐ[K] L) (ζ : L)
    rw [← hact_coe σ ζ, ← hkFn_eq σ, h1, pow_one, AlgEquiv.one_apply]
  have hp'_eq : (∏ σ ∈ Finset.univ.erase (1 : L ≃ₐ[K] L), (ζ - act σ ζ)) =
      ∏ k ∈ S_img, (ζ - ζ ^ k) := by
    dsimp only [S_img]
    rw [Finset.prod_image (fun σ₁ _ σ₂ _ h ↦ hkFn_inj h)]
    exact Finset.prod_congr rfl fun σ _ ↦ by rw [hkFn_eq σ]
  rw [hp'_eq]
  exact isUnit_of_dvd_unit
    (dvd_trans (Finset.prod_dvd_prod_of_subset S_img _ _ hS_sub) (dvd_of_eq hprod_all)) hmζ_unit

end LagrangeTrace

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
