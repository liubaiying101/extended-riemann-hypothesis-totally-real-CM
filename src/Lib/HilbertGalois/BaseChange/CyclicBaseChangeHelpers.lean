module

public import Lib.Adelic.Adeles.Basic
public import Lib.BrumerStark.Interface.OrdinaryHilbertGaloisRepDatum
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCompletion
import Lib.HilbertGalois.Carayol.UniquePlaceBaseChangeGlue
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Chebotarev split regularity prime & Vandermonde tail power sums

Helper theorems for `CyclicBaseChangeStep`:
1. `exists_good_split_prime_trace_ne_zero`: Chebotarev split prime `q₀ ∉ S_bad` with `a_T q₀ ≠ 0`
   (uses `trace(ρ 1) = 2 ≠ 0` in the characteristic-`0` DVR `O'`, valid even at `ℓ = 2`).
2. `linear_independence_pow_sum`: Vandermonde linear independence for tail power sums `M ≥ r₀`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.BrumerStark
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.BaseChange

section CyclicHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma isProGalois_quadFixing (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [Algebra F New.Ω] [Algebra L New.Ω] [IsScalarTower F L New.Ω]
    (hopen : (Lib.HilbertGalois.Carayol.quadFixingSubgroup F L).IsOpen) :
    New.IsProGalois (Lib.HilbertGalois.Carayol.quadFixingSubgroup F L) L New.Ω :=
  { toIsGaloisGroup := IsGaloisGroup.of_mulEquiv
      (Lib.HilbertGalois.Carayol.quadFixingEquiv F L).symm fun _ _ ↦ rfl
    toCompactSpace := isCompact_iff_compactSpace.mp
      ((Lib.HilbertGalois.Carayol.quadFixingSubgroup F L).isClosed_of_isOpen hopen).isCompact
    isOpen_stabilizer := fun x ↦
      (New.IsProGalois.isOpen_stabilizer (Γ := Gal(New.Ω/F)) x).preimage continuous_subtypeVal }

/-- **Chebotarev split regularity prime `q₀`**: since `trace(ρ 1) = 2 ≠ 0` in the characteristic-`0`
DVR `O'` (works even at `ℓ = 2`!), there is a prime-norm place `q₀ ∉ S_bad` (`q₀ ∤ ℓ`) splitting
completely in `L / F` with `a_T q₀ ≠ 0`. -/
theorem exists_good_split_prime_trace_ne_zero {ℓ : ℕ} [Fact ℓ.Prime]
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    {S_bad : Finset (New.FinPlace F)} {a_T : New.FinPlace F → ℂ}
    (ha_T : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob A u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = a_T u)
    {L : Type} [Field L] [NumberField L] [Algebra F L] [Algebra L New.Ω]
    [IsScalarTower F L New.Ω] [IsGalois F L] {p : ℕ} (hp : p.Prime)
    (hdeg : Module.finrank F L = p) :
    ∃ q₀ : New.FinPlace F,
      q₀ ∉ S_bad ∧
      (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧
      q₀.q.Prime ∧
      a_T q₀ ≠ 0 ∧
      (∀ w : New.FinPlace L, w.below F = q₀ → w.q = q₀.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = q₀ ∧ w₂.below F = q₀) := by
  classical
  have _ := ‹NumberField.IsTotallyReal F›
  have : CharZero O' := ⟨fun m n h ↦ by simpa [map_natCast] using congrArg ι h⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O'
  obtain ⟨k, u, hk⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (two_ne_zero : (2 : O') ≠ 0) hπ
  have hmax_le : IsLocalRing.maximalIdeal O' ≤ Ideal.span {π} := fun y hy ↦ by
    rw [Ideal.mem_span_singleton]
    by_cases hy0 : y = 0; · simp [hy0]
    obtain ⟨m, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy0 hπ
    have hm0 : m ≠ 0 := fun hm ↦
      (IsLocalRing.mem_maximalIdeal _).mp (by rw [hm, pow_zero, mul_one] at hy; exact hy) v.isUnit
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    exact ⟨(v : O') * π ^ m', by rw [pow_succ]; ring⟩
  have hpow_le : ∀ n : ℕ, IsLocalRing.maximalIdeal O' ^ n ≤ Ideal.span {π ^ n} := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← Ideal.span_singleton_mul_span_singleton]
      exact Ideal.mul_mono ih hmax_le
  have h2_not : (2 : O') ∉ IsLocalRing.maximalIdeal O' ^ (k + 1) := fun hmem ↦ by
    have hmem' := hpow_le (k + 1) hmem
    rw [Ideal.mem_span_singleton] at hmem'
    obtain ⟨r, hr⟩ := hmem'
    rw [hk, pow_succ] at hr
    have hu_eq : (u : O') = π * r := mul_left_cancel₀ (pow_ne_zero k hπ.ne_zero) (by linear_combination hr)
    exact hπ.not_isUnit (isUnit_of_dvd_unit ⟨r, hu_eq⟩ u.isUnit)
  let U : Subgroup Gal(New.Ω/F) := Lib.HilbertGalois.Carayol.quadFixingSubgroup F L
  let φ := U.subtype.comp (Lib.HilbertGalois.Carayol.quadFixingEquiv F L).toMonoidHom
  have hφ_eq : ∀ (g : Gal(New.Ω/L)) (x : New.Ω), φ g • x = g • x := fun _ _ ↦ rfl
  have : FiniteDimensional F L := .of_finrank_pos (hdeg ▸ hp.pos)
  have hrange : φ.range = U := by
    rw [MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr (Lib.HilbertGalois.Carayol.quadFixingEquiv F L).surjective,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hU_open : U.IsOpen := hrange ▸ (New.isOpenEmbedding_galois_restrict φ hφ_eq).isOpen_range
  let W : Set Gal(New.Ω/F) := (U : Set Gal(New.Ω/F)) ∩
    {g | ∀ i j : Fin 2, (ρ g : Matrix (Fin 2) (Fin 2) O') i j -
      (1 : Matrix (Fin 2) (Fin 2) O') i j ∈ IsLocalRing.maximalIdeal O' ^ (k + 1)}
  have hW_open : IsOpen W := hU_open.inter (hρ_cont (k + 1))
  have hW_ne : W.Nonempty := ⟨1, U.one_mem, fun i j ↦ by simp⟩
  have hS_fin : ((S_bad : Set (New.FinPlace F)) ∪ {w : New.FinPlace F | (ℓ : 𝓞 F) ∈ w.asIdeal}).Finite :=
    S_bad.finite_toSet.union (New.finite_natCast_mem ℓ)
  obtain ⟨q₀, hq₀_not, hq₀_pr, A, hA, σ, hσW, hσ_frob, h_all⟩ :=
    New.chebotarev hW_open hW_ne hS_fin
  have hq₀_S : q₀ ∉ S_bad := fun h ↦ hq₀_not (Or.inl h)
  have hq₀_ell : (ℓ : 𝓞 F) ∉ q₀.asIdeal := fun h ↦ hq₀_not (Or.inr h)
  have ha_ne : a_T q₀ ≠ 0 := fun ha0 ↦ by
    have htr0 : Matrix.trace (ρ σ : Matrix (Fin 2) (Fin 2) O') = 0 :=
      hι (by rw [ha_T q₀ hq₀_S hq₀_pr hq₀_ell A hA σ hσ_frob, ha0, map_zero])
    have hmem2 : -(2 : O') ∈ IsLocalRing.maximalIdeal O' ^ (k + 1) := by
      have h00 := hσW.2 0 0
      have h11 := hσW.2 1 1
      have hsum := Ideal.add_mem _ h00 h11
      have htr_eq : (ρ σ : Matrix (Fin 2) (Fin 2) O') 0 0 +
          (ρ σ : Matrix (Fin 2) (Fin 2) O') 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using htr0
      have heq : ((ρ σ : Matrix (Fin 2) (Fin 2) O') 0 0 - 1) +
          ((ρ σ : Matrix (Fin 2) (Fin 2) O') 1 1 - 1) = -(2 : O') := by
        linear_combination htr_eq
      simpa [heq] using hsum
    exact h2_not (by simpa using Submodule.neg_mem _ hmem2)
  have hI : New.inertiaGroup Gal(New.Ω/F) A ≤ U := fun g hg ↦ by
    have hsg : New.IsFrob A q₀.q (σ * g) := by
      simpa [mul_one] using hσ_frob.mul_iff.mpr hg
    exact U.mul_mem_cancel_left hσW.1 |>.mp (h_all (σ * g) hsg).1
  have hdec : New.decompGroup Gal(New.Ω/F) A ≤ U :=
    hA.decompGroup_le hσ_frob hU_open hI hσW.1
  let _ : Fact U.IsOpen := ⟨hU_open⟩
  let _ : New.IsProGalois U L New.Ω := isProGalois_quadFixing F L hU_open
  obtain ⟨w', hw', hw'_b⟩ := hA.exists_above (L := L)
  have hrel := (hA.ramification_in_tower U hw').2.2
  rw [Subgroup.relIndex_eq_one.mpr hdec] at hrel
  obtain ⟨he', hf'⟩ := mul_eq_one.mp hrel.symm
  have hncard : {w : New.FinPlace L | w.below F = q₀}.ncard = p := by
    have hmul := w'.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [hw'_b, he', hf', mul_one, mul_one, hdeg] at hmul
    exact hmul
  refine ⟨q₀, hq₀_S, hq₀_ell, hq₀_pr, ha_ne, fun w hw ↦ ?_, ?_⟩
  · have hmul := w.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F)
    rw [hw, hncard, hdeg] at hmul
    have hef : w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) = 1 :=
      Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using hmul)
    have hf1 : w.asIdeal.inertiaDeg (𝓞 F) = 1 := (mul_eq_one.mp hef).2
    have hpow := (w.below F).asIdeal.absNorm_pow_inertiaDeg w.asIdeal
    rw [hw, hf1, pow_one] at hpow
    exact hpow.symm
  · by_contra hnone
    have h_eq : {w : New.FinPlace L | w.below F = q₀} = {w'} :=
      Set.ext fun w ↦ ⟨fun hw ↦ by by_contra hne; exact hnone ⟨w, w', hne, hw, hw'_b⟩,
        fun hw ↦ hw ▸ hw'_b⟩
    rw [h_eq, Set.ncard_singleton] at hncard
    exact hp.one_lt.ne' hncard.symm

/-- **Vandermonde linear independence for tail power sums**: if `0 ∉ s` and
`∑ λ ∈ s, c λ * λ ^ M = 0` for all `M ≥ r₀`, then `c λ = 0` for every `λ ∈ s`. -/
theorem linear_independence_pow_sum {s : Finset ℂ} (h0 : (0 : ℂ) ∉ s) (c : ℂ → ℂ) (r₀ : ℕ)
    (hsum : ∀ M : ℕ, r₀ ≤ M → ∑ x ∈ s, c x * x ^ M = 0) :
    ∀ x ∈ s, c x = 0 := by
  intro x hx
  let e : Fin s.card ≃ s := s.equivFin.symm
  let v : Fin s.card → ℂ := fun j ↦ (e j).1
  have hv_inj : Function.Injective v := Subtype.val_injective.comp e.injective
  let V : Matrix (Fin s.card) (Fin s.card) ℂ := (Matrix.vandermonde v)ᵀ
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hij ↦ ?_
    exact sub_ne_zero.mpr (hv_inj.ne (Finset.mem_Ioi.mp hij).ne')
  let w : Fin s.card → ℂ := fun j ↦ c (v j) * (v j) ^ r₀
  have hVw : V *ᵥ w = 0 := by
    ext i
    simp only [V, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      w, Pi.zero_apply]
    have h1 : (∑ j : Fin s.card, v j ^ (i : ℕ) * (c (v j) * v j ^ r₀)) =
        ∑ y ∈ s, c y * y ^ (r₀ + (i : ℕ)) := by
      have he_sum : (∑ j : Fin s.card, v j ^ (i : ℕ) * (c (v j) * v j ^ r₀)) =
          ∑ j : Fin s.card, c (e j).1 * (e j).1 ^ (r₀ + (i : ℕ)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp [v]; rw [pow_add]; ring
      rw [he_sum, Fintype.sum_equiv e _ (fun y ↦ c y.1 * y.1 ^ (r₀ + (i : ℕ))) (fun _ ↦ rfl),
        Finset.sum_coe_sort s (fun y ↦ c y * y ^ (r₀ + (i : ℕ)))]
    rw [h1]
    exact hsum (r₀ + i.1) (Nat.le_add_right r₀ i.1)
  have hw0 : w = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hVw
  have hj0 := congrFun hw0 (e.symm ⟨x, hx⟩)
  dsimp [w, v] at hj0
  rw [e.apply_symm_apply] at hj0
  exact (mul_eq_zero.mp hj0).resolve_right (pow_ne_zero r₀ (fun hx0 ↦ h0 (hx0 ▸ hx)))


end CyclicHelpers

end Lib.HilbertGalois.BaseChange
