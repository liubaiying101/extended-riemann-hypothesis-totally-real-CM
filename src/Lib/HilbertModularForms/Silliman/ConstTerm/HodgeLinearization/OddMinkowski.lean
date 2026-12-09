module

public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.FiniteOrder
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RiemannFormInvariant
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Odd-`r` Minkowski Lemma and Abstract Polarized Uniformisation Rigidity

1. `odd_minkowski_end_eq_one`: any finite-order `ℤ`-endomorphism `Ψ` of a torsion-free,
   `p₀`-adically separated `ℤ`-module `M` satisfying `(Ψ - 1)(M) ⊆ p₀ • M` for an odd prime `p₀`
   equals `1`.
2. `discrete_submodule_padic_separated`: every discrete `ℤ`-submodule `Λ` of a `FinComplexSpace`
   is `m`-adically separated for every `1 < m`.
3. `odd_minkowski_of_fullRankLattice`: any finite-order `Φ : V →L[ℂ] V` preserving a full-rank
   lattice `Λ` with `(Φ - 1)(Λ) ⊆ r • Λ` (`Odd r`, `1 < r`) equals `1`.
4. `uniformisation_aut_eq_id_of_picPow_and_torsion`: polarized rigidity for any smooth proper
   uniformised complex group scheme with positive Riemann form `HasThetaCoords`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  Over Submodule Topology Filter
open New New.LineBundle New.ThetaTori

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section OddMinkowskiModule

variable {M : Type*} [AddCommGroup M]

private lemma end_pow_sub_one_dvd {p₀ : ℕ} {Ψ : Module.End ℤ M}
    (hcong : ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ • y) :
    ∀ (q : ℕ) (x : M), ∃ y : M, (Ψ ^ q - 1) x = p₀ • y
  | 0, _ => ⟨0, by simp⟩
  | q + 1, x => by
      obtain ⟨y₁, hy₁⟩ := end_pow_sub_one_dvd hcong q x
      obtain ⟨y₂, hy₂⟩ := hcong x
      refine ⟨Ψ y₁ + y₂, ?_⟩
      have hdecomp : (Ψ ^ (q + 1) - 1) x = Ψ ((Ψ ^ q - 1) x) + (Ψ - 1) x := by
        simp only [LinearMap.sub_apply, one_apply_eq_self, pow_succ', mul_apply_eq_comp,
          map_sub]
        abel
      rw [hdecomp, hy₁, hy₂, map_nsmul, smul_add]

private lemma odd_minkowski_prime_order {p₀ ℓ : ℕ} (hp : p₀.Prime) (hp_odd : Odd p₀)
    (hℓ : ℓ.Prime)
    (h_tf : ∀ (n : ℕ) (x : M), n ≠ 0 → n • x = 0 → x = 0)
    (h_sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, p₀ ^ k • y = x) → x = 0)
    {Ψ : Module.End ℤ M} (hpow : Ψ ^ ℓ = 1)
    (hcong : ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ • y) : Ψ = 1 := by
  classical
  by_contra hne
  have hex_ne : ∃ x : M, (Ψ - 1) x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    exact sub_eq_zero.mp (hall x)
  obtain ⟨x₁, hx₁⟩ := hex_ne
  have hex_not : ∃ K : ℕ, ¬ ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ ^ K • y := by
    by_contra hall
    push Not at hall
    exact hx₁ (h_sep _ fun k ↦ by obtain ⟨y, hy⟩ := hall k x₁; exact ⟨y, hy.symm⟩)
  let K₀ : ℕ := Nat.find hex_not
  have hK₀_spec : ¬ ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ ^ K₀ • y := Nat.find_spec hex_not
  have hK₀_ne0 : K₀ ≠ 0 := fun h0 ↦
    hK₀_spec (fun x ↦ ⟨(Ψ - 1) x, by simp [h0]⟩)
  have hK₀_ne1 : K₀ ≠ 1 := fun h1 ↦
    hK₀_spec (fun x ↦ by simpa [h1] using hcong x)
  have hK₀_ge2 : 2 ≤ K₀ := by omega
  let k : ℕ := K₀ - 1
  have hk_pos : 1 ≤ k := by omega
  have hk_succ : k + 1 = K₀ := by omega
  have hk_div : ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ ^ k • y := by
    by_contra h
    exact Nat.find_min hex_not (by omega : k < K₀) h
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M, ¬ ∃ y : M, (Ψ - 1) x₀ = p₀ ^ (k + 1) • y := by
    rw [hk_succ]; exact not_forall.mp hK₀_spec
  have hpk_ne : p₀ ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  let Bfun : M → M := fun x ↦ (hk_div x).choose
  have hBfun (x : M) : p₀ ^ k • Bfun x = (Ψ - 1) x := ((hk_div x).choose_spec).symm
  let B : Module.End ℤ M :=
    { toFun := Bfun
      map_add' := fun x y ↦ by
        refine sub_eq_zero.mp (h_tf (p₀ ^ k) (Bfun (x + y) - (Bfun x + Bfun y)) hpk_ne ?_)
        rw [smul_sub, smul_add, hBfun, hBfun, hBfun, map_add, sub_self]
      map_smul' := fun c x ↦ by
        refine sub_eq_zero.mp (h_tf (p₀ ^ k) (Bfun (c • x) - c • Bfun x) hpk_ne ?_)
        rw [smul_sub, hBfun, map_zsmul, ← hBfun, smul_comm, sub_self] }
  have hΨ_eq : Ψ = 1 + (p₀ ^ k : ℕ) • B := by
    ext x
    change Ψ x = x + p₀ ^ k • Bfun x
    rw [hBfun x, LinearMap.sub_apply, one_apply_eq_self]
    abel
  have hBx₀ : ¬ ∃ y : M, B x₀ = p₀ • y := by
    rintro ⟨y, hy⟩
    apply hx₀
    refine ⟨y, ?_⟩
    rw [← hBfun x₀]
    change p₀ ^ k • B x₀ = p₀ ^ (k + 1) • y
    rw [hy, ← mul_smul, pow_succ]
  -- Binomial expansion of `(1 + p₀^k • B) ^ ℓ = 1`.
  have hcomm : Commute (p₀ ^ k • B) (1 : Module.End ℤ M) := Commute.one_right _
  have hbinom : (1 : Module.End ℤ M) =
      ∑ m ∈ Finset.range (ℓ + 1), (p₀ ^ k • B) ^ m * (1 : Module.End ℤ M) ^ (ℓ - m) *
        (ℓ.choose m : Module.End ℤ M) := by
    rw [← hcomm.add_pow, add_comm, ← hΨ_eq, hpow]
  have hsmul_pow (m : ℕ) : ((p₀ ^ k : ℕ) • B) ^ m = (p₀ ^ (m * k) : ℕ) • B ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, ih, smul_mul_smul_comm, ← pow_add, add_mul, one_mul]
  have hterm (m : ℕ) :
      ((p₀ ^ k • B) ^ m * (1 : Module.End ℤ M) ^ (ℓ - m) * (ℓ.choose m : Module.End ℤ M)) x₀ =
        (ℓ.choose m * p₀ ^ (m * k)) • (B ^ m) x₀ := by
    rw [one_pow, mul_one, (Nat.cast_commute (ℓ.choose m) _).symm, ← nsmul_eq_mul, hsmul_pow,
      smul_smul, LinearMap.smul_apply]
  have h2_le_ℓ : 2 ≤ ℓ := hℓ.two_le
  have hsplit : Finset.range (ℓ + 1) =
      insert 0 (insert 1 (Finset.Ico 2 (ℓ + 1))) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h0_not : (0 : ℕ) ∉ insert 1 (Finset.Ico 2 (ℓ + 1)) := by simp
  have h1_not : (1 : ℕ) ∉ Finset.Ico 2 (ℓ + 1) := by simp
  have hsum0 : (ℓ * p₀ ^ k) • B x₀ +
      ∑ m ∈ Finset.Ico 2 (ℓ + 1), (ℓ.choose m * p₀ ^ (m * k)) • (B ^ m) x₀ = 0 := by
    have hval := congrArg (fun f : Module.End ℤ M ↦ f x₀) hbinom
    rw [one_apply_eq_self, LinearMap.sum_apply, hsplit,
      Finset.sum_insert h0_not, Finset.sum_insert h1_not] at hval
    simp_rw [hterm] at hval
    simp only [Nat.choose_zero_right, zero_mul, pow_zero, mul_one, one_smul,
      one_apply_eq_self, Nat.choose_one_right, one_mul, pow_one] at hval
    have hsub := congrArg (· - x₀) hval.symm
    simpa [add_assoc] using hsub
  -- Split into `ℓ ≠ p₀` and `ℓ = p₀`.
  by_cases hℓp : ℓ = p₀
  · subst ℓ
    have hp3 : 3 ≤ p₀ := by
      have h2 := hp.two_le
      obtain ⟨t, ht⟩ := hp_odd
      omega
    have hdvd_term (m : ℕ) (hm : m ∈ Finset.Ico 2 (p₀ + 1)) :
        p₀ ^ (k + 2) ∣ p₀.choose m * p₀ ^ (m * k) := by
      rw [Finset.mem_Ico] at hm
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm.2) with hlt | hm_eq
      · have hch : p₀ ∣ p₀.choose m := hp.dvd_choose_self (by omega) hlt
        have hpw : p₀ ^ (k + 1) ∣ p₀ ^ (m * k) :=
          Nat.pow_dvd_pow p₀ (by nlinarith : k + 1 ≤ m * k)
        have hprod := mul_dvd_mul hch hpw
        rwa [← pow_succ'] at hprod
      · rw [hm_eq]
        exact (Nat.pow_dvd_pow p₀ (by nlinarith : k + 2 ≤ p₀ * k)).trans (dvd_mul_left _ _)
    let q_coeff (m : ℕ) (hm : m ∈ Finset.Ico 2 (p₀ + 1)) : ℕ :=
      (hdvd_term m hm).choose
    have hq_spec (m : ℕ) (hm : m ∈ Finset.Ico 2 (p₀ + 1)) :
        p₀.choose m * p₀ ^ (m * k) = p₀ ^ (k + 2) * q_coeff m hm :=
      (hdvd_term m hm).choose_spec
    let z : M := ∑ m ∈ (Finset.Ico 2 (p₀ + 1)).attach, q_coeff m.1 m.2 • (B ^ m.1) x₀
    have hsum_eq :
        ∑ m ∈ Finset.Ico 2 (p₀ + 1), (p₀.choose m * p₀ ^ (m * k)) • (B ^ m) x₀ =
          p₀ ^ (k + 1) • (p₀ • z) := by
      rw [← mul_smul, ← pow_succ, Finset.smul_sum, ← Finset.sum_attach (Finset.Ico 2 (p₀ + 1))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hq_spec m.1 m.2, mul_smul]
    rw [hsum_eq, ← pow_succ', ← smul_add] at hsum0
    have hcancel := h_tf (p₀ ^ (k + 1)) (B x₀ + p₀ • z) (pow_ne_zero _ hp.ne_zero) hsum0
    exact hBx₀ ⟨-z, by rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hcancel⟩
  · have hdvd_term (m : ℕ) (hm : m ∈ Finset.Ico 2 (ℓ + 1)) :
        p₀ ^ (k + 1) ∣ ℓ.choose m * p₀ ^ (m * k) := by
      rw [Finset.mem_Ico] at hm
      exact (Nat.pow_dvd_pow p₀ (by nlinarith : k + 1 ≤ m * k)).trans (dvd_mul_left _ _)
    let q_coeff (m : ℕ) (hm : m ∈ Finset.Ico 2 (ℓ + 1)) : ℕ :=
      (hdvd_term m hm).choose
    have hq_spec (m : ℕ) (hm : m ∈ Finset.Ico 2 (ℓ + 1)) :
        ℓ.choose m * p₀ ^ (m * k) = p₀ ^ (k + 1) * q_coeff m hm :=
      (hdvd_term m hm).choose_spec
    let z : M := ∑ m ∈ (Finset.Ico 2 (ℓ + 1)).attach, q_coeff m.1 m.2 • (B ^ m.1) x₀
    have hsum_eq :
        ∑ m ∈ Finset.Ico 2 (ℓ + 1), (ℓ.choose m * p₀ ^ (m * k)) • (B ^ m) x₀ =
          p₀ ^ k • (p₀ • z) := by
      rw [← mul_smul, ← pow_succ, Finset.smul_sum, ← Finset.sum_attach (Finset.Ico 2 (ℓ + 1))]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hq_spec m.1 m.2, mul_smul]
    rw [hsum_eq, mul_comm ℓ (p₀ ^ k), mul_smul, ← smul_add] at hsum0
    have hcancel : ℓ • B x₀ + p₀ • z = 0 := h_tf (p₀ ^ k) _ hpk_ne hsum0
    have hℓ_eq : ℓ • B x₀ = p₀ • (-z) := by
      rw [smul_neg]; exact eq_neg_of_add_eq_zero_left hcancel
    have hcop : Nat.Coprime ℓ p₀ := (Nat.coprime_primes hℓ hp).mpr hℓp
    have hbez : (1 : ℤ) = (ℓ : ℤ) * Nat.gcdA ℓ p₀ + (p₀ : ℤ) * Nat.gcdB ℓ p₀ := by
      have := Nat.gcd_eq_gcd_ab ℓ p₀
      rwa [hcop.gcd_eq_one, Nat.cast_one] at this
    refine hBx₀ ⟨Nat.gcdA ℓ p₀ • (-z) + Nat.gcdB ℓ p₀ • B x₀, ?_⟩
    calc B x₀ = (1 : ℤ) • B x₀ := (one_zsmul _).symm
      _ = ((ℓ : ℤ) * Nat.gcdA ℓ p₀ + (p₀ : ℤ) * Nat.gcdB ℓ p₀) • B x₀ := by rw [← hbez]
      _ = Nat.gcdA ℓ p₀ • ((ℓ : ℤ) • B x₀) + Nat.gcdB ℓ p₀ • ((p₀ : ℤ) • B x₀) := by
          rw [add_smul, mul_comm (ℓ : ℤ), mul_comm (p₀ : ℤ), mul_smul, mul_smul]
      _ = Nat.gcdA ℓ p₀ • (p₀ • (-z)) + Nat.gcdB ℓ p₀ • (p₀ • B x₀) := by
          simp only [natCast_zsmul, hℓ_eq]
      _ = p₀ • (Nat.gcdA ℓ p₀ • (-z) + Nat.gcdB ℓ p₀ • B x₀) := by
          rw [smul_add, smul_comm (Nat.gcdA ℓ p₀) p₀, smul_comm (Nat.gcdB ℓ p₀) p₀]

/-- **Odd-`p₀` Minkowski Lemma for `ℤ`-modules**: any finite-order `ℤ`-endomorphism `Ψ` of a
torsion-free, `p₀`-adically separated `ℤ`-module `M` congruent to `1` modulo an odd prime `p₀`
equals `1`. -/
theorem odd_minkowski_end_eq_one {p₀ d : ℕ} (hp : p₀.Prime) (hp_odd : Odd p₀) (hd : 0 < d)
    (h_tf : ∀ (n : ℕ) (x : M), n ≠ 0 → n • x = 0 → x = 0)
    (h_sep : ∀ x : M, (∀ k : ℕ, ∃ y : M, p₀ ^ k • y = x) → x = 0)
    {Ψ : Module.End ℤ M} (hord : Ψ ^ d = 1)
    (hcong : ∀ x : M, ∃ y : M, (Ψ - 1) x = p₀ • y) : Ψ = 1 := by
  classical
  by_contra hne
  have hex : ∃ m : ℕ, 0 < m ∧ Ψ ^ m = 1 := ⟨d, hd, hord⟩
  let m : ℕ := Nat.find hex
  have hm_pos : 0 < m := (Nat.find_spec hex).1
  have hm_pow : Ψ ^ m = 1 := (Nat.find_spec hex).2
  have hm_ne1 : m ≠ 1 := fun h1 ↦ hne (by simpa [h1] using hm_pow)
  let ℓ : ℕ := m.minFac
  have hℓ_prime : ℓ.Prime := Nat.minFac_prime hm_ne1
  have hℓ_dvd : ℓ ∣ m := Nat.minFac_dvd m
  let q : ℕ := m / ℓ
  have hmq : ℓ * q = m := Nat.mul_div_cancel' hℓ_dvd
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hm_pos hℓ_dvd) hℓ_prime.pos
  have hq_lt : q < m := Nat.div_lt_self hm_pos hℓ_prime.one_lt
  have hΨq_pow : (Ψ ^ q) ^ ℓ = 1 := by rw [← pow_mul, mul_comm q ℓ, hmq, hm_pow]
  have hΨq_eq : Ψ ^ q = 1 :=
    odd_minkowski_prime_order hp hp_odd hℓ_prime h_tf h_sep hΨq_pow (end_pow_sub_one_dvd hcong q)
  exact Nat.find_min hex hq_lt ⟨hq_pos, hΨq_eq⟩

end OddMinkowskiModule

section OddMinkowskiLattice

variable {V : Type*} [FinComplexSpace V]

/-- Every discrete `ℤ`-submodule `Λ` of a `FinComplexSpace V` is `m`-adically separated for any
`1 < m`. -/
theorem discrete_submodule_padic_separated (Λ : Submodule ℤ V) [DiscreteTopology Λ]
    {m : ℕ} (hm : 1 < m) (x : Λ) (hdiv : ∀ k : ℕ, ∃ y : Λ, m ^ k • y = x) : x = 0 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_gt1 : (1 : ℝ) < m := by exact_mod_cast hm
  have hinv_lt1 : (m : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hm_gt1
  have hinv_nonneg : (0 : ℝ) ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr hm_pos.le
  have hy_eq (k : ℕ) : ((hdiv k).choose : V) = ((m : ℝ)⁻¹ ^ k) • (x : V) := by
    have hk : m ^ k • ((hdiv k).choose : V) = (x : V) := by
      simpa only [AddSubmonoidClass.coe_nsmul] using congrArg Subtype.val (hdiv k).choose_spec
    rw [← Nat.cast_smul_eq_nsmul ℝ (m ^ k)] at hk
    rw [inv_pow, ← hk, smul_smul, Nat.cast_pow,
      inv_mul_cancel₀ (pow_ne_zero k hm_pos.ne'), one_smul]
  have htend : Tendsto (fun k : ℕ ↦ ((hdiv k).choose : V)) atTop (𝓝 (0 : V)) := by
    simp_rw [hy_eq]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hinv_nonneg hinv_lt1).smul_const (x : V)
  have hopen : IsOpen ({(0 : Λ)} : Set Λ) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨U, hU_open, hU_pre⟩ := hopen
  have h0U : (0 : V) ∈ U := by
    have h0 : (0 : Λ) ∈ (Subtype.val ⁻¹' U : Set Λ) := by rw [hU_pre]; exact Set.mem_singleton 0
    exact h0
  obtain ⟨k, hkU⟩ := (htend.eventually (hU_open.mem_nhds h0U)).exists
  have hmem : (hdiv k).choose ∈ (Subtype.val ⁻¹' U : Set Λ) := hkU
  rw [hU_pre, Set.mem_singleton_iff] at hmem
  have hspec := (hdiv k).choose_spec
  rw [hmem, smul_zero] at hspec
  exact hspec.symm

/-- **Odd-`r` Minkowski Lemma on a Full-Rank Lattice**: any finite-order `Φ : V →L[ℂ] V` preserving
a full-rank lattice `Λ` with `(Φ - 1)(Λ) ⊆ r • Λ` (`Odd r`, `1 < r`) equals `1`. -/
theorem odd_minkowski_of_fullRankLattice (Λ : Submodule ℤ V) [IsFullRankLattice Λ]
    {Φ : V →L[ℂ] V} (hΦ_lat : ∀ l ∈ Λ, Φ l ∈ Λ)
    {d : ℕ} (hd : 0 < d) (hord : Φ ^ d = 1)
    {r : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (hcong : ∀ l ∈ Λ, ∃ w ∈ Λ, Φ l - l = r • w) : Φ = 1 := by
  let p₀ : ℕ := r.minFac
  have hp₀ : p₀.Prime := Nat.minFac_prime (by omega)
  have hp₀_dvd : p₀ ∣ r := Nat.minFac_dvd r
  have hp₀_odd : Odd p₀ := hr.of_dvd_nat hp₀_dvd
  obtain ⟨q, hq⟩ := hp₀_dvd
  let Ψ : Module.End ℤ Λ :=
    { toFun := fun x ↦ ⟨Φ x.1, hΦ_lat x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (map_zsmul Φ c x.1) }
  have hΨ_pow (m : ℕ) (x : Λ) : ((Ψ ^ m) x).1 = (Φ ^ m) x.1 := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ']
      exact congrArg Φ ih
  have hΨ_ord : Ψ ^ d = 1 := by
    ext x
    rw [hΨ_pow d x, hord]
    rfl
  have hΨ_cong : ∀ x : Λ, ∃ y : Λ, (Ψ - 1) x = p₀ • y := fun x ↦ by
    obtain ⟨w, hw, hΦw⟩ := hcong x.1 x.2
    refine ⟨q • ⟨w, hw⟩, Subtype.ext ?_⟩
    change Φ x.1 - x.1 = (p₀ • (q • (⟨w, hw⟩ : Λ))).1
    rw [← mul_smul, ← hq]
    exact hΦw
  have h_tf : ∀ (n : ℕ) (x : Λ), n ≠ 0 → n • x = 0 → x = 0 := fun n x hn hnx ↦ by
    apply Subtype.ext
    have h1 : (n : ℂ) • (x : V) = 0 := by
      rw [Nat.cast_smul_eq_nsmul ℂ n (x : V)]
      exact congrArg Subtype.val hnx
    exact (smul_eq_zero.mp h1).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hΨ_one : Ψ = 1 :=
    odd_minkowski_end_eq_one hp₀ hp₀_odd hd h_tf
      (discrete_submodule_padic_separated Λ hp₀.one_lt) hΨ_ord hΨ_cong
  ext v
  have hspan : v ∈ Submodule.span ℝ (Λ : Set V) := by
    rw [IsZLattice.span_top (K := ℝ) (L := Λ)]; exact Submodule.mem_top
  refine Submodule.span_induction
    (fun l hl ↦ congrArg Subtype.val (LinearMap.congr_fun hΨ_one ⟨l, hl⟩)) (by simp)
    (fun x y _ _ hx hy ↦ by simp [map_add, hx, hy])
    (fun c x _ hx ↦ by
      change Φ ((c : ℝ) • x) = (c : ℝ) • x
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul, hx]
      rfl)
    hspan

end OddMinkowskiLattice

section AbstractPolarizedRigidity

/-- **Abstract Polarized Rigidity for Uniformised Complex Abelian Varieties**:
an additive endomorphism `j : A ⟶ A` of a smooth proper uniformised complex group scheme preserving
a positive power of an ample line bundle (`K • N.picClass.pull j.left = K • N.picClass`, `0 < K`)
and fixing all `r`-torsion points (`Odd r`, `1 < r`) is the identity `𝟙 A`. -/
theorem uniformisation_aut_eq_id_of_picPow_and_torsion
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [Smooth A.hom] [IsProper A.hom]
    {V ι : Type} [FinComplexSpace V] (u : Uniformisation A V)
    {N : LineBundle A.left ι} {B : ThetaTori.LatticeForm u.lattice} [IsPosRiemann B]
    {χ : V → ℂ} {θ : V → ι → ℂ}
    (hθ : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ)
    {j : A ⟶ A} [IsAdditive j]
    {K : ℕ} (hK : 0 < K) (h_pic : K • N.picClass.pull j.left = K • N.picClass)
    {r : ℕ} (hr : Odd r) (hr1 : 1 < r)
    (h_tors : ∀ l ∈ u.lattice, u.expMap ((r : ℝ)⁻¹ • l) ≫ j = u.expMap ((r : ℝ)⁻¹ • l)) :
    j = 𝟙 A := by
  obtain ⟨Φ, hΦ_exp, hΦ_lat⟩ := uniformisation_lift_exists u u j
  have h_riem := riemannForm_eq_of_picPow_pull u hθ hΦ_exp hΦ_lat hK.ne' h_pic
  have h_q := riemannForm_self_I_eq_of_invariant h_riem
  obtain ⟨d, hd, hord⟩ := exists_pow_eq_one_of_preserves_posRiemann u.lattice B hΦ_lat h_q
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcong : ∀ l ∈ u.lattice, ∃ w ∈ u.lattice, Φ l - l = r • w := fun l hl ↦ by
    have hexp_eq : u.expMap (Φ ((r : ℝ)⁻¹ • l)) = u.expMap ((r : ℝ)⁻¹ • l) :=
      (hΦ_exp _).trans (h_tors l hl)
    have hmem : Φ ((r : ℝ)⁻¹ • l) - (r : ℝ)⁻¹ • l ∈ u.lattice := by
      rw [u.eq_zero_iff, map_sub, hexp_eq, sub_self]
    refine ⟨Φ ((r : ℝ)⁻¹ • l) - (r : ℝ)⁻¹ • l, hmem, ?_⟩
    have hΦ_inv : Φ ((r : ℝ)⁻¹ • l) = (r : ℝ)⁻¹ • Φ l := by
      rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
    rw [hΦ_inv, ← Nat.cast_smul_eq_nsmul ℝ r, smul_sub, smul_smul, smul_smul,
      mul_inv_cancel₀ hr_ne, one_smul, one_smul]
  have hΦ_one : Φ = 1 :=
    odd_minkowski_of_fullRankLattice u.lattice hΦ_lat hd hord hr hr1 hcong
  refine uniformisation_eq_id_of_lift_eq_id u fun z ↦ ?_
  rw [← hΦ_exp z, hΦ_one]
  rfl

end AbstractPolarizedRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
