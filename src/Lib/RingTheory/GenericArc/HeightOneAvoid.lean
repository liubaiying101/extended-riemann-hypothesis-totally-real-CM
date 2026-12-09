module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Ideal.Height
import Lib.RingTheory.GenericArc.Completion
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.Tactic.TypeStar

/-!
# Height-One Prime Avoidance in Complete Noetherian Local Domains

Constructs infinitely many height-one prime ideals in a complete Noetherian local domain `D` of
Krull dimension `≥ 2` containing `p` in its maximal ideal, using the canonical map `ℤ_[p] →+* D`
and uncountability of `ℤ_[p]`, to avoid any countable set `S` of nonzero elements containing `p`.

Also provides dimension-drop lemmas for prime quotients of Noetherian local domains.
-/

@[expose] public section

open IsLocalRing

namespace Lib.RingTheory.GenericArc

/-- A Noetherian local ring has finite natural-number Krull dimension. -/
theorem ringKrullDim_ne_top_of_isNoetherian_local (D : Type*) [CommRing D]
    [IsNoetherianRing D] [IsLocalRing D] :
    ∃ d : ℕ, ringKrullDim D = (d : WithBot ℕ∞) := by
  have hle : ringKrullDim D ≤ (maximalIdeal D).spanFinrank :=
    ringKrullDim_le_spanFinrank_maximalIdeal D
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim D := ringKrullDim_nonneg_of_nontrivial
  cases h : ringKrullDim D with
  | bot => simp [h] at hnonneg
  | coe a =>
    cases a with
    | top =>
      rw [h] at hle
      exact absurd (WithBot.coe_le_coe.mp hle) (by simp)
    | coe d => exact ⟨d, rfl⟩

/-- Quotienting a Noetherian local domain by a nonzero prime ideal strictly decreases the Krull
dimension. -/
theorem ringKrullDim_quotient_lt_of_ne_bot {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [IsLocalRing D] {P : Ideal D} [hP_prime : P.IsPrime] (hP : P ≠ ⊥) :
    ringKrullDim (D ⧸ P) < ringKrullDim D := by
  obtain ⟨x, hxP, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hle_quot : ringKrullDim (D ⧸ P) ≤ ringKrullDim (D ⧸ Ideal.span {x}) :=
    ringKrullDim_le_of_surjective
      (Ideal.Quotient.factor ((Ideal.span_singleton_le_iff_mem _).mpr hxP))
      (Ideal.Quotient.factor_surjective _)
  have hsucc : ringKrullDim (D ⧸ Ideal.span {x}) + 1 ≤ ringKrullDim D :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_of_ne_zero hx0)
  have hle_sum : ringKrullDim (D ⧸ P) + 1 ≤ ringKrullDim D :=
    (add_le_add_left hle_quot 1).trans hsucc
  have : Nontrivial (D ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP_prime.ne_top
  have hnonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim (D ⧸ P) := ringKrullDim_nonneg_of_nontrivial
  obtain ⟨d, hd⟩ := ringKrullDim_ne_top_of_isNoetherian_local D
  rw [hd] at hle_sum ⊢
  cases hq : ringKrullDim (D ⧸ P) with
  | bot => simp [hq] at hnonneg
  | coe a =>
    rw [hq] at hle_sum
    cases a with
    | top =>
      have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) :=
        le_trans (by simp) hle_sum
      exact absurd (WithBot.coe_le_coe.mp htop) (by simp)
    | coe m =>
      have hm : m + 1 ≤ d := by
        have h' : ((m + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
          simpa [Nat.cast_add, Nat.cast_one] using hle_sum
        exact_mod_cast WithBot.coe_le_coe.mp h'
      have hlt : m < d := Nat.lt_of_succ_le hm
      exact_mod_cast hlt

/-- In a complete Noetherian local domain `D` of Krull dimension `≥ 2` with `(p : D) ∈ m_D`,
there exists a height-one prime ideal disjoint from any countable set `S` of nonzero elements
containing `(p : D)`. -/
theorem exists_heightOne_prime_disjoint {D : Type*} [CommRing D] [IsDomain D]
    [IsNoetherianRing D] [IsLocalRing D] [IsAdicComplete (maximalIdeal D) D]
    {p : ℕ} [Fact p.Prime] (hp_mem : (p : D) ∈ maximalIdeal D)
    (hdim : ¬ Ring.KrullDimLE 1 D)
    {S : Set D} (hS_count : S.Countable) (hS_zero : (0 : D) ∉ S) (hp_S : (p : D) ∈ S) :
    ∃ P : Ideal D, P.IsPrime ∧ P ≠ ⊥ ∧ P.height = 1 ∧ Disjoint (P : Set D) S := by
  have hp0 : (p : D) ≠ 0 := fun h ↦ hS_zero (h ▸ hp_S)
  let I : Ideal D := Ideal.span {(p : D)}
  have hI_le : I ≤ maximalIdeal D := (Ideal.span_singleton_le_iff_mem _).mpr hp_mem
  have hI_ne_top : I ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' hI_le
  have hI_nonempty : Nonempty I.minimalPrimes := Ideal.nonempty_minimalPrimes hI_ne_top
  have hI_fin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing D I
  have hmax_gt : (1 : ℕ∞) < (maximalIdeal D).height := by
    have hnot : ¬ ringKrullDim D ≤ ((1 : ℕ) : WithBot ℕ∞) := by
      rwa [← Ring.krullDimLE_iff]
    have hlt : ((1 : ℕ) : WithBot ℕ∞) < ringKrullDim D := lt_of_not_ge hnot
    rw [← maximalIdeal_height_eq_ringKrullDim] at hlt
    exact WithBot.coe_lt_coe.mp (by simpa using hlt)
  have hnot_le : ∀ Q ∈ I.minimalPrimes, ¬ maximalIdeal D ≤ Q := by
    intro Q hQ hle
    have hQ_le : Q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes I Q hQ
    have hmax_le : (maximalIdeal D).height ≤ Q.height := Ideal.height_mono hle
    exact not_lt_of_ge (hmax_le.trans hQ_le) hmax_gt
  have hnot_sub : ¬ ((maximalIdeal D : Set D) ⊆ ⋃ Q ∈ I.minimalPrimes, (Q : Set D)) := by
    rw [Ideal.subset_union_prime_finite hI_fin ⊥ ⊥ fun Q hQ _ _ ↦ hQ.isPrime]
    rintro ⟨Q, hQ, hle⟩
    exact hnot_le Q hQ hle
  obtain ⟨y, hy_mem, hy_not_union⟩ := Set.not_subset.mp hnot_sub
  have hy_not : ∀ Q ∈ I.minimalPrimes, y ∉ Q := fun Q hQ hyQ ↦
    hy_not_union (Set.mem_biUnion hQ hyQ)
  let φ : ℤ_[p] →+* D := padicIntRingHom D p hp_mem
  let x (c : ℤ_[p]) : D := y - φ c * (p : D)
  have hx_mem (c : ℤ_[p]) : x c ∈ maximalIdeal D :=
    Ideal.sub_mem (maximalIdeal D) hy_mem (Ideal.mul_mem_left _ _ hp_mem)
  have hx_ne (c : ℤ_[p]) : x c ≠ 0 := by
    intro hxc
    have hy_eq : y = φ c * (p : D) := sub_eq_zero.mp hxc
    have hyI : y ∈ I := Ideal.mem_span_singleton.mpr ⟨φ c, by rw [hy_eq, mul_comm]⟩
    obtain ⟨Q₀, hQ₀⟩ := hI_nonempty
    exact hy_not Q₀ hQ₀ (hQ₀.le hyI)
  have hP_spec (c : ℤ_[p]) : ∃ Q ∈ (Ideal.span {x c}).minimalPrimes, Q ≤ maximalIdeal D :=
    Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr (hx_mem c))
  let P (c : ℤ_[p]) : Ideal D := (hP_spec c).choose
  have hP_min (c : ℤ_[p]) : P c ∈ (Ideal.span {x c}).minimalPrimes := (hP_spec c).choose_spec.1
  have hP_prime (c : ℤ_[p]) : (P c).IsPrime := (hP_min c).isPrime
  have hP_ne_bot (c : ℤ_[p]) : P c ≠ ⊥ := fun hbot ↦
    hx_ne c (by simpa [hbot] using (hP_min c).le (Ideal.mem_span_singleton_self (x c)))
  have hP_ht (c : ℤ_[p]) : (P c).height = 1 := by
    have hle : (P c).height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {x c}) (P c) (hP_min c)
    have hne0 : (P c).height ≠ 0 := by
      have := hP_prime c
      exact (Ideal.height_eq_zero_iff_eq_bot (R := D) (I := P c)).not.mpr (hP_ne_bot c)
    have hge : 1 ≤ (P c).height := Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
    exact le_antisymm hle hge
  have hP_inj : Function.Injective P := by
    intro c₁ c₂ hPeq
    by_contra hne
    let Q₀ := P c₁
    have hQ₀_prime : Q₀.IsPrime := hP_prime c₁
    have hx₁ : x c₁ ∈ Q₀ := (hP_min c₁).le (Ideal.mem_span_singleton_self (x c₁))
    have hx₂ : x c₂ ∈ Q₀ := by
      have hmem : x c₂ ∈ P c₂ := (hP_min c₂).le (Ideal.mem_span_singleton_self (x c₂))
      rwa [← hPeq] at hmem
    have hdiff : φ (c₂ - c₁) * (p : D) ∈ Q₀ := by
      have h_eq : φ (c₂ - c₁) * (p : D) = x c₁ - x c₂ := by
        simp only [x, map_sub]
        ring
      rw [h_eq]
      exact Q₀.sub_mem hx₁ hx₂
    have hc_ne : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hspec := PadicInt.unitCoeff_spec hc_ne
    let u := PadicInt.unitCoeff hc_ne
    have hpow_mem : φ (u : ℤ_[p]) * (p : D) ^ ((c₂ - c₁).valuation + 1) ∈ Q₀ := by
      have h_eq : φ (u : ℤ_[p]) * (p : D) ^ ((c₂ - c₁).valuation + 1) = φ (c₂ - c₁) * (p : D) := by
        conv_rhs => rw [hspec, map_mul, map_pow, padicIntRingHom_p]
        ring
      rwa [h_eq]
    have hunit : IsUnit (φ (u : ℤ_[p])) := u.isUnit.map φ
    have hp_pow_mem : (p : D) ^ ((c₂ - c₁).valuation + 1) ∈ Q₀ :=
      (Q₀.unit_mul_mem_iff_mem hunit).mp hpow_mem
    have hp_Q₀ : (p : D) ∈ Q₀ := hQ₀_prime.mem_of_pow_mem _ hp_pow_mem
    have hI_Q₀ : I ≤ Q₀ := (Ideal.span_singleton_le_iff_mem _).mpr hp_Q₀
    have hy_Q₀ : y ∈ Q₀ := by
      have h_eq : y = x c₁ + φ c₁ * (p : D) := by simp [x]
      rw [h_eq]
      exact Q₀.add_mem hx₁ (Q₀.mul_mem_left _ hp_Q₀)
    obtain ⟨Q, hQ, hQ_le⟩ := Ideal.exists_minimalPrimes_le hI_Q₀
    have hQ_prime : Q.IsPrime := hQ.isPrime
    have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦
      hp0 (by simpa [hbot] using hQ.le (Ideal.mem_span_singleton_self (p : D)))
    have hQ_ht_ge : 1 ≤ Q.height := by
      have hne0 : Q.height ≠ 0 :=
        (Ideal.height_eq_zero_iff_eq_bot (R := D) (I := Q)).not.mpr hQ_ne_bot
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0)
    have hQ₀_ht : Q₀.height = 1 := hP_ht c₁
    have hQ_fin : Q.FiniteHeight :=
      ⟨Or.inr (((Ideal.height_mono hQ_le).trans_eq hQ₀_ht).trans_lt (by simp)).ne⟩
    have hQQ₀ : Q = Q₀ :=
      Ideal.eq_of_le_of_height_le Q hQ_le (hQ₀_ht.le.trans hQ_ht_ge)
    exact hy_not Q hQ (hQQ₀ ▸ hy_Q₀)
  let A : Set ℤ_[p] := {c : ℤ_[p] | ∃ s ∈ S, s ∈ P c}
  let U : Set (Ideal D) := ⋃ s ∈ S, (Ideal.span {s}).minimalPrimes
  have hA_sub : A ⊆ P ⁻¹' U := by
    rintro c ⟨s, hsS, hsP⟩
    have hs0 : s ≠ 0 := fun h ↦ hS_zero (h ▸ hsS)
    have hle_s : Ideal.span {s} ≤ P c := (Ideal.span_singleton_le_iff_mem _).mpr hsP
    have hs_ht : 1 ≤ (Ideal.span {s}).height :=
      Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hs0)
    have := hP_prime c
    have hP_fin : (P c).FiniteHeight := ⟨Or.inr ((hP_ht c).symm ▸ (by simp))⟩
    have hmem : P c ∈ (Ideal.span {s}).minimalPrimes :=
      Ideal.mem_minimalPrimes_of_height_le hle_s ((hP_ht c).le.trans hs_ht)
    exact Set.mem_biUnion hsS hmem
  have hU_count : U.Countable :=
    hS_count.biUnion fun s _ ↦ (Ideal.finite_minimalPrimes_of_isNoetherianRing D _).countable
  have hA_count : A.Countable := (hU_count.preimage hP_inj).mono hA_sub
  have hex : ∃ c : ℤ_[p], c ∉ A := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set ℤ_[p]).Countable :=
      hA_count.mono (fun c _ ↦ hall c)
    have : Countable ℤ_[p] := Set.countable_univ_iff.mp huniv
    exact (uncountable_padicInt p).not_countable this
  obtain ⟨c, hcA⟩ := hex
  refine ⟨P c, hP_prime c, hP_ne_bot c, hP_ht c, ?_⟩
  exact Set.disjoint_left.mpr fun s hsP hsS ↦ hcA ⟨s, hsS, hsP⟩

end Lib.RingTheory.GenericArc
