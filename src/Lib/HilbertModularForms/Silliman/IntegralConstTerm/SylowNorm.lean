module

public import Mathlib.NumberTheory.Padics.PadicIntegers
import Lib.HilbertModularForms.Silliman.HasseLiftBS2
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Graded Sylow-Norm and Prime-to-`p` Coset Average (`FT1`)

Provides `sylow_norm_avg_mod_pow`, replacing `|Δ|⁻¹ ∑_δ δ·A₀` (which required `qexpAlg_descent`
to divide out `p^e ∣ |Δ|`) with the `p`-Sylow norm `∏_{δ ∈ P_Δ} δ·A₀` followed by averaging over
the prime-to-`p` cosets `Δ ⧸ P_Δ` and raising to `p^(m - 1)`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman.IntegralConstTerm

open Lib.HilbertModularForms.Silliman

section SylowNorm

/-- Abstract graded Sylow-norm + prime-to-`p` average lemma (zero `p^e` division). -/
theorem sylow_norm_avg_mod_pow
    {p : ℕ} [Fact p.Prime]
    {Δ : Type*} [CommGroup Δ] [Finite Δ]
    {A B : Type*} [CommRing A] [Algebra ℤ_[p] A] [CommRing B]
    (gr : ℕ → Submodule ℤ_[p] A)
    (hgr_one : (1 : A) ∈ gr 0)
    (hgr_mul : ∀ {k₁ k₂ : ℕ} {x y : A}, x ∈ gr k₁ → y ∈ gr k₂ → x * y ∈ gr (k₁ + k₂))
    (act : Δ →* (A ≃ₐ[ℤ_[p]] A))
    (hact_gr : ∀ (δ : Δ) (k : ℕ) {x : A}, x ∈ gr k → act δ x ∈ gr k)
    (ev : A →+* B)
    {k₀ : ℕ} {A₀ : A} (hA₀_gr : A₀ ∈ gr k₀)
    (hA₀_mod : ∀ δ : Δ, ev (act δ A₀) - 1 ∈ Ideal.span {(p : B)})
    (m : ℕ) :
    ∃ (e : ℕ) (V₀ : A),
      V₀ ∈ gr (p ^ (e + (m - 1)) * k₀) ∧
      (∀ δ : Δ, act δ V₀ = V₀) ∧
      (ev V₀ - 1 ∈ Ideal.span {(p : B) ^ m}) ∧
      ∀ (q : ℕ),
        V₀ ^ q ∈ gr (q * (p ^ (e + (m - 1)) * k₀)) ∧
        (∀ δ : Δ, act δ (V₀ ^ q) = V₀ ^ q) ∧
        (ev (V₀ ^ q) - 1 ∈ Ideal.span {(p : B) ^ m}) := by
  classical
  let := Fintype.ofFinite Δ
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p Δ))
  have hP_pgroup : IsPGroup p (P : Subgroup Δ) := P.isPGroup
  let := Fintype.ofFinite (P : Subgroup Δ)
  obtain ⟨e, he_card⟩ := IsPGroup.iff_card.mp hP_pgroup
  let B₀ : A := ∏ δ : (P : Subgroup Δ), act δ.1 A₀
  have hprod_gr : ∀ (s : Finset (P : Subgroup Δ)),
      (∏ δ ∈ s, act δ.1 A₀) ∈ gr (s.card * k₀) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hgr_one
    | @insert δ s hδ ih =>
      rw [Finset.prod_insert hδ, Finset.card_insert_of_notMem hδ, Nat.succ_mul, add_comm]
      exact hgr_mul (hact_gr δ.1 k₀ hA₀_gr) ih
  have hB₀_gr : B₀ ∈ gr (p ^ e * k₀) := by
    have h1 := hprod_gr Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, he_card] at h1
  have hB₀_inv : ∀ γ ∈ (P : Subgroup Δ), act γ B₀ = B₀ := fun γ hγ ↦ by
    dsimp only [B₀]; rw [map_prod]
    refine Finset.prod_equiv (Equiv.mulLeft (⟨γ, hγ⟩ : (P : Subgroup Δ)))
      (fun _ ↦ by simp) fun δ _ ↦ by simp [map_mul, AlgEquiv.mul_apply]
  let Q := Δ ⧸ (P : Subgroup Δ)
  let : Fintype Q := Fintype.ofFinite Q
  have hidx_ndvd : ¬ p ∣ Fintype.card Q := by
    rw [← Nat.card_eq_fintype_card]; exact P.not_dvd_index
  have hn_unit : IsUnit ((Fintype.card Q : ℕ) : ℤ_[p]) :=
    PadicInt.isUnit_natCast_iff.mpr hidx_ndvd
  let nInv : ℤ_[p] := (hn_unit.unit⁻¹ : ℤ_[p]ˣ)
  let cosetAct : Q → A := Quotient.lift (fun δ : Δ ↦ act δ B₀) fun δ₁ δ₂ hrel ↦ by
    change (QuotientGroup.leftRel (P : Subgroup Δ)) δ₁ δ₂ at hrel
    rw [QuotientGroup.leftRel_apply] at hrel
    have hact := congrArg (act δ₁) (hB₀_inv _ hrel)
    change act δ₁ (act (δ₁⁻¹ * δ₂) B₀) = act δ₁ B₀ at hact
    rw [← AlgEquiv.mul_apply, ← map_mul, mul_inv_cancel_left] at hact
    exact hact.symm
  let C : A := nInv • ∑ q : Q, cosetAct q
  have hC_gr : C ∈ gr (p ^ e * k₀) :=
    (gr (p ^ e * k₀)).smul_mem nInv <| Submodule.sum_mem _ fun q _ ↦ by
      obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
      exact hact_gr δ (p ^ e * k₀) hB₀_gr
  have hC_inv : ∀ δ : Δ, act δ C = C := fun δ ↦ by
    dsimp only [C]; rw [map_smul, map_sum]; congr 1
    refine Finset.sum_equiv (Equiv.mulLeft (QuotientGroup.mk δ)) (fun _ ↦ by simp) fun q _ ↦ ?_
    obtain ⟨γ, rfl⟩ := Quotient.exists_rep q
    change act δ (act γ B₀) = act (δ * γ) B₀
    rw [← AlgEquiv.mul_apply, ← map_mul]
  have hC_mod : ev C - 1 ∈ Ideal.span {(p : B)} := by
    have hsum_mod : ev (∑ q : Q, cosetAct q) - (Fintype.card Q : B) ∈ Ideal.span {(p : B)} := by
      have hcard : (Fintype.card Q : B) = ∑ _q : Q, (1 : B) := by simp
      rw [map_sum, hcard, ← Finset.sum_sub_distrib]
      refine Ideal.sum_mem _ fun q _ ↦ ?_
      obtain ⟨δ, rfl⟩ := Quotient.exists_rep q
      change ev (act δ B₀) - 1 ∈ Ideal.span {(p : B)}
      have hprod_δ : ev (act δ B₀) = ∏ γ : (P : Subgroup Δ), ev (act (δ * γ.1) A₀) := by
        dsimp only [B₀]; rw [map_prod, map_prod]
        refine Finset.prod_congr rfl fun γ _ ↦ by rw [← AlgEquiv.mul_apply, ← map_mul]
      have hprod_mod : ∀ (s : Finset (P : Subgroup Δ)),
          (∏ γ ∈ s, ev (act (δ * γ.1) A₀)) - 1 ∈ Ideal.span {(p : B)} := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert γ s hγ ih =>
          rw [Finset.prod_insert hγ]
          have h1 : ev (act (δ * γ.1) A₀) * (∏ x ∈ s, ev (act (δ * x.1) A₀)) - 1 =
              (ev (act (δ * γ.1) A₀) - 1) * (∏ x ∈ s, ev (act (δ * x.1) A₀)) +
                ((∏ x ∈ s, ev (act (δ * x.1) A₀)) - 1) := by ring
          rw [h1]
          exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (hA₀_mod (δ * γ.1))) ih
      rw [hprod_δ]; exact hprod_mod Finset.univ
    have hmul_id : ev (algebraMap ℤ_[p] A nInv) * (Fintype.card Q : B) = 1 := by
      have h1 : nInv * (Fintype.card Q : ℤ_[p]) = 1 := hn_unit.unit.inv_mul
      simpa [map_mul, map_natCast, map_one] using congrArg (fun z : ℤ_[p] ↦ ev (algebraMap ℤ_[p] A z)) h1
    have hC_eq : ev C - 1 = ev (algebraMap ℤ_[p] A nInv) *
        (ev (∑ q : Q, cosetAct q) - (Fintype.card Q : B)) := by
      dsimp only [C]; rw [Algebra.smul_def, map_mul, mul_sub, hmul_id]
    rw [hC_eq]; exact Ideal.mul_mem_left _ _ hsum_mod
  have hpow_gr : ∀ (x : A) (k r : ℕ), x ∈ gr k → x ^ r ∈ gr (r * k) := fun x k r hx ↦ by
    induction r with
    | zero => simpa using hgr_one
    | succ r ih => rw [pow_succ', Nat.succ_mul, add_comm]; exact hgr_mul hx ih
  have hm_pow : ∀ (x : B) (m' : ℕ), (x - 1 ∈ Ideal.span {(p : B)}) →
      x ^ (p ^ (m' - 1)) - 1 ∈ Ideal.span {(p : B) ^ m'} := by
    intro x m' hx
    cases m' with
    | zero => simp [Ideal.span_singleton_one]
    | succ d =>
      simp only [Nat.succ_sub_one]
      induction d with
      | zero => simpa using hx
      | succ d ih =>
        rw [show x ^ p ^ (d + 1) = (x ^ p ^ d) ^ p by rw [pow_succ, pow_mul]]
        rw [Ideal.mem_span_singleton] at ih ⊢
        obtain ⟨t, ht⟩ := ring_pow_p_one_mod p (by omega : 1 ≤ d + 1)
          (by simpa [pow_succ] using ih)
        exact ⟨t, by simpa [pow_succ] using ht⟩
  refine ⟨e, C ^ (p ^ (m - 1)), ?_, fun δ ↦ by rw [map_pow, hC_inv], ?_, fun q ↦ ?_⟩
  · have h1 := hpow_gr C (p ^ e * k₀) (p ^ (m - 1)) hC_gr
    rwa [← mul_assoc, ← pow_add, add_comm (m - 1) e] at h1
  · rw [map_pow]; exact hm_pow (ev C) m hC_mod
  · refine ⟨hpow_gr _ _ q (by
      have h1 := hpow_gr C (p ^ e * k₀) (p ^ (m - 1)) hC_gr
      rwa [← mul_assoc, ← pow_add, add_comm (m - 1) e] at h1),
      fun δ ↦ by rw [map_pow, map_pow, hC_inv], ?_⟩
    rw [map_pow, map_pow]
    have hV0_mod := hm_pow (ev C) m hC_mod
    rw [Ideal.mem_span_singleton] at hV0_mod ⊢
    obtain ⟨t, ht⟩ := hV0_mod
    have hq_sub : ∀ (x : B) (n : ℕ), x ^ n - 1 = (x - 1) * ∑ i ∈ Finset.range n, x ^ i := by
      intro x n; induction n with
      | zero => simp
      | succ n ih =>
        calc x ^ (n + 1) - 1 = (x ^ n - 1) + (x - 1) * x ^ n := by rw [pow_succ]; ring
          _ = (x - 1) * ∑ i ∈ Finset.range n, x ^ i + (x - 1) * x ^ n := by rw [ih]
          _ = (x - 1) * ∑ i ∈ Finset.range (n + 1), x ^ i := by
              rw [Finset.sum_range_succ, mul_add]
    rw [hq_sub (ev C ^ p ^ (m - 1)) q, ht, mul_assoc]
    exact dvd_mul_right _ _

end SylowNorm

end Lib.HilbertModularForms.Silliman.IntegralConstTerm
