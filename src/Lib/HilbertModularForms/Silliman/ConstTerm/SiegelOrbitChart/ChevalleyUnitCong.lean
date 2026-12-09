module

public import TauCeti.NumberTheory.NumberField.TotallyPositive
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.ProfiniteGalois
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart.ChevalleyUnitAux
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Chevalley Congruence Unit Theorem for `2`-Powers

Proves Chevalley's congruence unit theorem for powers of `2` on any totally real number field `F`
via `New.chebotarev`:
1. `exists_congruence_unit_pow_two`: for every `k : ℕ`, there exists `M : (Ideal (𝓞 F))⁰` such that
   every totally positive unit `u ≡ 1 (mod M)` is a `2^k`-th power in `(𝓞 F)ˣ`.
2. `exists_congruence_unit_sq_congr`: for every `M_θ : (Ideal (𝓞 F))⁰`, there exists
   `M_cong : (Ideal (𝓞 F))⁰` such that every totally positive unit `u ≡ 1 (mod M_cong)` equals
   `v ^ 2` for some `v : (𝓞 F)ˣ` with `v ≡ 1 (mod M_θ)`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section ChevalleyUnitCong

variable {F : Type} [Field F] [NumberField F]

/-- **Chevalley congruence unit theorem for `2^k`:** for any totally real `F` and `k : ℕ`, there
exists a nonzero ideal `M` of `𝓞 F` such that every totally positive unit `u ≡ 1 (mod M)` is a
`2^k`-th power in `(𝓞 F)ˣ`. -/
theorem exists_congruence_unit_pow_two [NumberField.IsTotallyReal F] (k : ℕ) :
    ∃ M : (Ideal (𝓞 F))⁰,
      ∀ u : NumberField.totallyPositiveIntegerUnits (K := F),
        ((u : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M.1 →
        (u : (𝓞 F)ˣ) ∈ (powMonoidHom (2 ^ k) : (𝓞 F)ˣ →* (𝓞 F)ˣ).range := by
  let U := NumberField.totallyPositiveIntegerUnits (K := F)
  let S (n : ℕ) : Subgroup (𝓞 F)ˣ := (powMonoidHom n : (𝓞 F)ˣ →* (𝓞 F)ˣ).range
  let Q := U ⧸ (S (2 ^ (k + 1))).subgroupOf U
  have hQ_fin : Finite Q := finite_totallyPositiveIntegerUnits_quot_pow F (pow_pos two_pos (k + 1))
  let : Fintype Q := Fintype.ofFinite Q
  let congSub (M : (Ideal (𝓞 F))⁰) : Subgroup U :=
    { carrier := {u : U | ((u : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M.1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change (((a * b : U) : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M.1
        rw [show (((a * b : U) : (𝓞 F)ˣ) : 𝓞 F) - 1 = ((a : (𝓞 F)ˣ) : 𝓞 F) *
            (((b : (𝓞 F)ˣ) : 𝓞 F) - 1) + (((a : (𝓞 F)ˣ) : 𝓞 F) - 1) by push_cast; ring]
        exact M.1.add_mem (M.1.mul_mem_left _ hb) ha
      inv_mem' := fun {a} ha ↦ by
        change (((a⁻¹ : U) : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M.1
        have h : (((a⁻¹ : U) : (𝓞 F)ˣ) : 𝓞 F) - 1 =
            -(((a⁻¹ : U) : (𝓞 F)ˣ) : 𝓞 F) * (((a : (𝓞 F)ˣ) : 𝓞 F) - 1) := by
          rw [neg_mul, mul_sub, mul_one]
          have h1 : (((a⁻¹ : U) : (𝓞 F)ˣ) : 𝓞 F) * ((a : (𝓞 F)ˣ) : 𝓞 F) = 1 := by
            exact_mod_cast Units.inv_mul (a : (𝓞 F)ˣ)
          rw [h1]; ring
        rw [h]; exact M.1.mul_mem_left _ ha }
  let imgCard (M : (Ideal (𝓞 F))⁰) : ℕ :=
    Nat.card ((congSub M).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)))
  have hne : (Set.range imgCard).Nonempty := ⟨imgCard 1, 1, rfl⟩
  let n_min := Nat.find (show ∃ n, n ∈ Set.range imgCard from hne)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : (Ideal (𝓞 F))⁰, imgCard M₀ = n_min :=
    Nat.find_spec (show ∃ n, n ∈ Set.range imgCard from hne)
  have hmin : ∀ M : (Ideal (𝓞 F))⁰, imgCard M₀ ≤ imgCard M := fun M ↦
    hM₀ ▸ Nat.find_min' (show ∃ n, n ∈ Set.range imgCard from hne) ⟨M, rfl⟩
  refine ⟨M₀, fun u₀ hu₀ ↦ ?_⟩
  by_contra hu₀_nmem
  -- Maximal `j < k` such that `u₀ ∈ S (2 ^ j)`.
  have hnot_ex : ∃ n, (u₀ : (𝓞 F)ˣ) ∉ S (2 ^ n) := ⟨k, hu₀_nmem⟩
  let m₁ := Nat.find hnot_ex
  have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h0 ↦ Nat.find_spec hnot_ex (by
    change (u₀ : (𝓞 F)ˣ) ∈ S (2 ^ m₁); rw [h0, pow_zero]; exact ⟨(u₀ : (𝓞 F)ˣ), by simp [powMonoidHom]⟩)
  let j := m₁ - 1
  have hj_lt : j < k := by
    have hm₁_le : m₁ ≤ k := Nat.find_min' hnot_ex hu₀_nmem
    omega
  have hj_mem : (u₀ : (𝓞 F)ˣ) ∈ S (2 ^ j) := by
    have hlt : j < m₁ := by omega
    by_contra hn; exact Nat.find_min hnot_ex hlt hn
  have hj1_nmem : (u₀ : (𝓞 F)ˣ) ∉ S (2 ^ (j + 1)) := by
    have heq : j + 1 = m₁ := by omega
    rw [heq]; exact Nat.find_spec hnot_ex
  obtain ⟨w₁, hw₁⟩ := hj_mem
  have hw₁_eq : w₁ ^ (2 ^ j) = (u₀ : (𝓞 F)ˣ) := hw₁
  -- Fix a real place `v₀` and adjust sign of `w₁` so `realEmb v₀ w₀ > 0`.
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
  let w₀ : (𝓞 F)ˣ := if 0 < realEmb v₀ ((w₁ : 𝓞 F) : F) then w₁ else -w₁
  have hw₀_pow : w₀ ^ (2 ^ j) = (u₀ : (𝓞 F)ˣ) := by
    dsimp only [w₀]; split_ifs with hp
    · exact hw₁_eq
    · rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
      · exfalso
        have hw1_u0 : w₁ = (u₀ : (𝓞 F)ˣ) := by simpa [hj0] using hw₁_eq
        rw [hw1_u0] at hp
        exact hp (NumberField.isTotallyPositive_iff.mp
          (NumberField.mem_totallyPositiveIntegerUnits.mp u₀.2) v₀ (IsTotallyReal.isReal v₀))
      · have heven : Even (2 ^ j) := even_iff_two_dvd.mpr (dvd_pow_self 2 hj_pos.ne')
        rw [heven.neg_pow, hw₁_eq]
  have hw₀_pos : 0 < realEmb v₀ ((w₀ : 𝓞 F) : F) := by
    dsimp only [w₀]; split_ifs with hp
    · exact hp
    · have hne0 : realEmb v₀ ((w₁ : 𝓞 F) : F) ≠ 0 :=
        (map_ne_zero (realEmb v₀)).mpr
          ((map_ne_zero_iff (algebraMap (𝓞 F) F)
            (IsFractionRing.injective (𝓞 F) F)).mpr w₁.ne_zero)
      have hneg : realEmb v₀ ((w₁ : 𝓞 F) : F) < 0 := lt_of_le_of_ne (not_lt.mp hp) hne0
      simpa using neg_pos.mpr hneg
  have hw₀_nsq : w₀ ∉ S 2 := by
    rintro ⟨v, hv⟩
    apply hj1_nmem
    refine ⟨v, ?_⟩
    change v ^ (2 ^ (j + 1)) = (u₀ : (𝓞 F)ˣ)
    rw [pow_succ', pow_mul]
    have hv' : v ^ 2 = w₀ := hv
    rw [hv', hw₀_pow]
  -- Embed `F ↪ New.Ω` and apply `New.chebotarev` to `F(ζ_{2^(j+2)}, w₀^{1/4})`.
  let : Algebra F New.Ω := (IsAlgClosed.lift : F →ₐ[ℚ] New.Ω).toRingHom.toAlgebra
  have _ : IsScalarTower ℚ F New.Ω :=
    IsScalarTower.of_algebraMap_eq fun q ↦ ((IsAlgClosed.lift : F →ₐ[ℚ] New.Ω).commutes q).symm
  have _ : Algebra.IsAlgebraic F New.Ω := Algebra.IsAlgebraic.tower_top (K := ℚ) F (A := New.Ω)
  have _ : IsGalois F New.Ω := inferInstance
  have h2_pos : 0 < 2 ^ (j + 2) := pow_pos two_pos (j + 2)
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (2 ^ (j + 2)) New.Ω)
    (ne_of_gt <| Polynomial.natDegree_pos_iff_degree_pos.mp <| by
      rw [Polynomial.natDegree_cyclotomic]; exact Nat.totient_pos.mpr h2_pos)
  have hζ : IsPrimitiveRoot ζ (2 ^ (j + 2)) := (Polynomial.isRoot_cyclotomic_iff (n := 2 ^ (j + 2))).mp hζ_root
  obtain ⟨α, hα⟩ : ∃ α : New.Ω, α ^ 4 = algebraMap F New.Ω ((w₀ : 𝓞 F) : F) := by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 4 -
      Polynomial.C (algebraMap F New.Ω ((w₀ : 𝓞 F) : F)))
      (by rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; decide)
    exact ⟨α, by simpa [sub_eq_zero] using hα⟩
  have hα_nmem := not_fourth_power_in_cyclotomic v₀ hw₀_pos hw₀_nsq hζ α hα
  -- Since `α ∉ F(ζ)`, some `g ∈ Gal(Ω/F)` fixes `ζ` and moves `α`.
  let E : IntermediateField F New.Ω := IntermediateField.adjoin F ({ζ} : Set New.Ω)
  have _ : Algebra.IsAlgebraic E New.Ω := Algebra.IsAlgebraic.tower_top (K := F) E (A := New.Ω)
  have _ : IsGalois E New.Ω := inferInstance
  obtain ⟨gE, hgE⟩ : ∃ g : New.Ω ≃ₐ[E] New.Ω, g α ≠ α := by
    by_contra! hall
    have hmem : α ∈ IntermediateField.fixedField (⊤ : Subgroup (New.Ω ≃ₐ[E] New.Ω)) :=
      (IntermediateField.mem_fixedField_iff (⊤ : Subgroup (New.Ω ≃ₐ[E] New.Ω)) α).mpr
        (fun σ _ ↦ hall σ)
    rw [InfiniteGalois.fixedField_bot] at hmem
    obtain ⟨⟨x, hx⟩, hxa⟩ := hmem
    exact hα_nmem (hxa ▸ hx)
  let g₀ : Gal(New.Ω/F) := gE.restrictScalars F
  have hg₀_ζ : g₀ • ζ = ζ := gE.commutes ⟨ζ, IntermediateField.subset_adjoin F {ζ} rfl⟩
  have hg₀_α : g₀ • α ≠ α := hgE
  -- Open nonempty set `W = {σ ∈ Gal(Ω/F) | σ • ζ = ζ ∧ σ • α ≠ α}`.
  let W : Set Gal(New.Ω/F) :=
    (MulAction.stabilizer Gal(New.Ω/F) ζ : Set _) \
    (MulAction.stabilizer Gal(New.Ω/F) α : Set _)
  have hW_open : IsOpen W :=
    (New.IsProGalois.isOpen_stabilizer (K := F) ζ).sdiff
      (Subgroup.isClosed_of_isOpen _ (New.IsProGalois.isOpen_stabilizer (K := F) α))
  have hW_ne : W.Nonempty := ⟨g₀, hg₀_ζ, hg₀_α⟩
  let S_bad : Set (New.FinPlace F) := {v | (2 : 𝓞 F) ∈ v.asIdeal}
  have hS_fin : S_bad.Finite := by
    have h2_ne : Ideal.span {(2 : 𝓞 F)} ≠ ⊥ := by simp
    exact (Ideal.finite_factors h2_ne).subset fun v hv ↦
      Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  obtain ⟨v, hv_nS, hv_qprime, A, hA, σ, ⟨hσ_ζ, hσ_α⟩, hσ_frob, -⟩ :=
    New.chebotarev hW_open hW_ne hS_fin
  have h2_nmem : (2 : 𝓞 F) ∉ v.asIdeal := hv_nS
  -- Valuation bounds in `A`: `ζ, α ∈ A` and `2 ∉ 𝔪_A`.
  have hval_le_of_pow_one {x : New.Ω} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
      A.valuation x ≤ 1 := by
    by_contra hlt
    have h1 : 1 < A.valuation x := not_le.mp hlt
    have hp : 1 < A.valuation x ^ n := one_lt_pow₀ h1 hn.ne'
    rw [← map_pow, hx, map_one] at hp
    exact lt_irrefl 1 hp
  have hval_2_eq : A.valuation (2 : New.Ω) = 1 := by
    have hle : A.valuation (2 : New.Ω) ≤ 1 := by
      simpa only [one_add_one_eq_two, map_one, max_self] using A.valuation.map_add 1 1
    have hnlt : ¬ A.valuation (2 : New.Ω) < 1 := by
      rw [show (2 : New.Ω) = algebraMap F New.Ω ((2 : 𝓞 F) : F) by
        change (2 : New.Ω) = algebraMap F New.Ω ((2 : ℕ) : F); rw [map_natCast, Nat.cast_ofNat]]
      exact (hA 2).not.mpr h2_nmem
    exact le_antisymm hle (not_lt.mp hnlt)
  have hval_root_ne_one {ξ : New.Ω} {n : ℕ} (hξ_pow : ξ ^ (2 ^ n) = 1) (hξ_ne : ξ ≠ 1) :
      ¬ A.valuation (ξ - 1) < 1 := by
    intro hlt
    have hex_neg : ∃ r < n, ξ ^ (2 ^ r) = -1 := by
      induction n with
      | zero => exact absurd (by simpa using hξ_pow) hξ_ne
      | succ m ih =>
        have hsq : (ξ ^ (2 ^ m)) ^ 2 = 1 := by rw [← pow_mul, ← pow_succ]; exact hξ_pow
        rcases sq_eq_one_iff.mp hsq with h1 | hneg
        · obtain ⟨r, hr, hrm⟩ := ih h1
          exact ⟨r, Nat.lt_succ_of_lt hr, hrm⟩
        · exact ⟨m, Nat.lt_succ_self m, hneg⟩
    obtain ⟨r, -, hr⟩ := hex_neg
    have hle_ξ : A.valuation ξ ≤ 1 := hval_le_of_pow_one (pow_pos two_pos n) hξ_pow
    have hsum_le : A.valuation (∑ i ∈ Finset.range (2 ^ r), ξ ^ i) ≤ 1 := by
      refine Finset.induction_on (Finset.range (2 ^ r)) (by simp) fun i s hi hs ↦ ?_
      rw [Finset.sum_insert hi]
      exact (A.valuation.map_add _ _).trans (max_le (by rw [map_pow]; exact pow_le_one' hle_ξ i) hs)
    have hfac : (ξ - 1) * ∑ i ∈ Finset.range (2 ^ r), ξ ^ i = -2 := by
      rw [mul_comm, geom_sum_mul, hr]; ring
    have h2lt : A.valuation (-2 : New.Ω) < 1 := by
      rw [← hfac, map_mul]
      exact ((mul_le_mul' le_rfl hsum_le).trans_eq (mul_one _)).trans_lt hlt
    rw [Valuation.map_neg, hval_2_eq] at h2lt
    exact lt_irrefl 1 h2lt
  -- Deduce `2^(j+2) ∣ (v.q - 1)` from `σ • ζ = ζ`.
  have hζ_le : A.valuation ζ ≤ 1 := hval_le_of_pow_one h2_pos hζ.pow_eq_one
  have hζ_frob : A.valuation (ζ - ζ ^ v.q) < 1 := by
    have h1 := hσ_frob.valuation_sub_pow_lt_one hζ_le
    rwa [hσ_ζ] at h1
  have hζ_q1 : ζ ^ (v.q - 1) = 1 := by
    by_contra hne1
    have hpow_q1 : (ζ ^ (v.q - 1)) ^ (2 ^ (j + 2)) = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    have hval_ζ : A.valuation ζ = 1 := by
      have h1 : A.valuation ζ ^ (2 ^ (j + 2)) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
      exact le_antisymm hζ_le (not_lt.mp fun hlt ↦
        (pow_lt_one₀ (bot_le : 0 ≤ A.valuation ζ) hlt h2_pos.ne').ne h1)
    have hsub_eq : ζ - ζ ^ v.q = -(ζ * (ζ ^ (v.q - 1) - 1)) := by
      have hq : v.q = v.q - 1 + 1 := (Nat.sub_add_cancel v.one_le_q).symm
      conv_lhs => rw [hq, pow_succ]
      ring
    rw [hsub_eq, Valuation.map_neg, map_mul, hval_ζ, one_mul] at hζ_frob
    exact hval_root_ne_one hpow_q1 hne1 hζ_frob
  have hdvd_q : 2 ^ (j + 2) ∣ v.q - 1 := hζ.dvd_of_pow_eq_one (v.q - 1) hζ_q1
  -- Deduce `w₀ ^ ((v.q - 1) / 4) - 1 ∉ v.asIdeal` from `σ • α ≠ α`.
  have hval_w0 : A.valuation (algebraMap F New.Ω ((w₀ : 𝓞 F) : F)) = 1 := by
    have hnlt (x : (𝓞 F)ˣ) : ¬ A.valuation (algebraMap F New.Ω ((x : 𝓞 F) : F)) < 1 := fun hlt ↦
      v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem v.asIdeal ((hA x).mp hlt) x.isUnit)
    have hge1 : 1 ≤ A.valuation (algebraMap F New.Ω ((w₀ : 𝓞 F) : F)) := not_lt.mp (hnlt w₀)
    have hge2 : 1 ≤ A.valuation (algebraMap F New.Ω (((w₀⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) :=
      not_lt.mp (hnlt w₀⁻¹)
    have hprod : A.valuation (algebraMap F New.Ω ((w₀ : 𝓞 F) : F)) *
        A.valuation (algebraMap F New.Ω (((w₀⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) = 1 := by
      rw [← map_mul, ← map_mul, ← map_mul,
        show ((w₀ : 𝓞 F) : 𝓞 F) * ((w₀⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 from Units.mul_inv w₀,
        map_one, map_one, map_one]
    exact le_antisymm (not_lt.mp fun h1 ↦ absurd hprod
      (ne_of_gt <| h1.trans_le (le_mul_of_one_le_right (zero_le_one.trans h1.le) hge2))) hge1
  have hval_α : A.valuation α = 1 := by
    have h4 : A.valuation α ^ 4 = 1 := by rw [← map_pow, hα, hval_w0]
    rcases lt_trichotomy (A.valuation α) 1 with hlt | heq | hgt
    · exact absurd h4 (pow_lt_one₀ (bot_le : 0 ≤ A.valuation α) hlt (by decide)).ne
    · exact heq
    · exact absurd h4 (one_lt_pow₀ hgt (by decide)).ne'
  have hα_ne0 : α ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hval_α; exact zero_ne_one hval_α
  have hξ_pow4 : (σ • α / α) ^ 4 = 1 := by
    rw [div_pow, ← smul_pow', hα, show σ • algebraMap F New.Ω ((w₀ : 𝓞 F) : F) =
        algebraMap F New.Ω ((w₀ : 𝓞 F) : F) from σ.commutes _, div_self]
    rw [← hα]; exact pow_ne_zero 4 hα_ne0
  have hξ_ne1 : σ • α / α ≠ 1 := fun h1 ↦ hσ_α (by rwa [div_eq_one_iff_eq hα_ne0] at h1)
  have hα_frob : A.valuation (σ • α - α ^ v.q) < 1 := hσ_frob.valuation_sub_pow_lt_one hval_α.le
  have h4_dvd : 4 ∣ v.q - 1 :=
    dvd_trans (show 4 ∣ 2 ^ (j + 2) from ⟨2 ^ j, by rw [pow_add]; ring⟩) hdvd_q
  have hw0_nmem_v : (w₀ : 𝓞 F) ^ ((v.q - 1) / 4) - 1 ∉ v.asIdeal := by
    intro hmem
    have hlt1 : A.valuation (algebraMap F New.Ω
        ((((w₀ : 𝓞 F) ^ ((v.q - 1) / 4) - 1 : 𝓞 F) : F))) < 1 := (hA _).mpr hmem
    have hα_q1 : α ^ (v.q - 1) = algebraMap F New.Ω (((w₀ : 𝓞 F) ^ ((v.q - 1) / 4) : 𝓞 F) : F) := by
      conv_lhs => rw [← Nat.mul_div_cancel' h4_dvd, pow_mul, hα]
      simp
    have hlt2 : A.valuation (α ^ (v.q - 1) - 1) < 1 := by
      simpa only [map_sub, map_one, hα_q1] using hlt1
    have hlt3 : A.valuation (σ • α / α - α ^ (v.q - 1)) < 1 := by
      have hdiv : σ • α / α - α ^ (v.q - 1) = (σ • α - α ^ v.q) / α := by
        have hq : v.q = v.q - 1 + 1 := (Nat.sub_add_cancel v.one_le_q).symm
        rw [sub_div]; congr 1
        conv_rhs => rw [hq, pow_succ]
        rw [mul_div_cancel_right₀ _ hα_ne0]
      rw [hdiv, map_div₀, hval_α, div_one]; exact hα_frob
    have hlt4 : A.valuation (σ • α / α - 1) < 1 := by
      rw [show σ • α / α - 1 = (σ • α / α - α ^ (v.q - 1)) + (α ^ (v.q - 1) - 1) by ring]
      exact (A.valuation.map_add _ _).trans_lt (max_lt hlt3 hlt2)
    exact hval_root_ne_one (n := 2) (by simpa using hξ_pow4) hξ_ne1 hlt4
  -- Minimality of `M₀` at `M := M₀ ⊓ v` yields a contradiction.
  let M_v : (Ideal (𝓞 F))⁰ := ⟨M₀.1 ⊓ v.asIdeal, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hM0_ne : M₀.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M₀.2
    have hmul_le : M₀.1 * v.asIdeal ≤ M₀.1 ⊓ v.asIdeal := Ideal.mul_le_inf
    rw [Ideal.zero_eq_bot] at h0; rw [h0, le_bot_iff] at hmul_le
    rcases Ideal.mul_eq_bot.mp hmul_le with h1 | h2
    · exact hM0_ne h1
    · exact v.ne_bot h2⟩
  have hle_sub : (congSub M_v).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)) ≤
      (congSub M₀).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)) :=
    Subgroup.map_mono fun _ hx ↦ hx.1
  have heq_sub : (congSub M_v).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)) =
      (congSub M₀).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)) :=
    Subgroup.eq_of_le_of_card_ge hle_sub (hmin M_v)
  have hu0_img : QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U) u₀ ∈
      (congSub M_v).map (QuotientGroup.mk' ((S (2 ^ (k + 1))).subgroupOf U)) := by
    rw [heq_sub]; exact ⟨u₀, hu₀, rfl⟩
  obtain ⟨u_M, hu_M, hu_eq⟩ := hu0_img
  have hquot : u_M⁻¹ * u₀ ∈ (S (2 ^ (k + 1))).subgroupOf U := QuotientGroup.eq.mp hu_eq
  obtain ⟨z, hz⟩ := hquot
  have hu_rel : (u₀ : (𝓞 F)ˣ) = (u_M : (𝓞 F)ˣ) * z ^ (2 ^ (k + 1)) := by
    have hz' : z ^ (2 ^ (k + 1)) = (u_M : (𝓞 F)ˣ)⁻¹ * (u₀ : (𝓞 F)ˣ) := hz
    rw [hz', mul_inv_cancel_left]
  -- Reduce modulo `v.asIdeal` and raise to `(v.q - 1) / 2^(j + 2)`.
  let π := Ideal.Quotient.mk v.asIdeal
  have hu_M_one : π ((u_M : (𝓞 F)ˣ) : 𝓞 F) = 1 :=
    sub_eq_zero.mp (by rw [← map_one π, ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hu_M.2)
  have hz_unit : IsUnit (π (z : 𝓞 F)) := z.isUnit.map π
  have : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  let : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have hcard_quot : Fintype.card (𝓞 F ⧸ v.asIdeal) = v.q := by
    rw [← Nat.card_eq_fintype_card]; exact (Ideal.absNorm_apply v.asIdeal).symm
  let : Field (𝓞 F ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have hlt1 : 0 < Fintype.card (𝓞 F ⧸ v.asIdeal) := Fintype.card_pos
  have : Fintype.card (𝓞 F ⧸ v.asIdeal)ˣ = v.q - 1 := by
    rw [Fintype.card_units, hcard_quot]
  have hz_fermat : π (z : 𝓞 F) ^ (v.q - 1) = 1 := by
    have h1 := pow_card_eq_one (x := hz_unit.unit)
    rw [this] at h1; exact congrArg Units.val h1
  let e_exp := (v.q - 1) / 2 ^ (j + 2)
  have he_mul : 2 ^ (j + 2) * e_exp = v.q - 1 := Nat.mul_div_cancel' hdvd_q
  have hlhs : π ((w₀ : 𝓞 F) ^ ((v.q - 1) / 4)) = π (((u₀ : (𝓞 F)ˣ) : 𝓞 F) ^ e_exp) := by
    have hpow : (2 ^ j) * e_exp = (v.q - 1) / 4 := by
      apply Nat.mul_left_cancel (show 0 < 4 by norm_num)
      rw [Nat.mul_div_cancel' h4_dvd, ← mul_assoc,
        show 4 * 2 ^ j = 2 ^ (j + 2) by rw [pow_add]; ring, he_mul]
    rw [← hw₀_pow, Units.val_pow_eq_pow_val, ← pow_mul, hpow]
  have hrhs : π (((u₀ : (𝓞 F)ˣ) : 𝓞 F) ^ e_exp) = 1 := by
    have hkj : 2 ^ (k + 1) * e_exp = (v.q - 1) * 2 ^ (k - j - 1) := by
      have hk_eq : k + 1 = (j + 2) + (k - j - 1) := by omega
      rw [hk_eq, pow_add, mul_right_comm, he_mul]
    rw [hu_rel, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, map_mul, map_pow, hu_M_one,
      one_pow, one_mul, ← pow_mul, hkj, pow_mul, map_pow, map_pow, hz_fermat, one_pow]
  have h1 : π ((w₀ : 𝓞 F) ^ ((v.q - 1) / 4) - 1) = 0 := by
    rw [map_sub, map_one, hlhs, hrhs, sub_self]
  exact hw0_nmem_v (Ideal.Quotient.eq_zero_iff_mem.mp h1)

/-- **Chevalley congruence unit theorem for square units congruent to `1 mod M_θ`:**
for any totally real `F` and any `M_θ : (Ideal (𝓞 F))⁰`, there exists `M_cong : (Ideal (𝓞 F))⁰`
such that every totally positive unit `u ≡ 1 (mod M_cong)` equals `v ^ 2` for some `v : (𝓞 F)ˣ`
with `v ≡ 1 (mod M_θ)`. -/
theorem exists_congruence_unit_sq_congr [NumberField.IsTotallyReal F] (M_θ : (Ideal (𝓞 F))⁰) :
    ∃ M_cong : (Ideal (𝓞 F))⁰,
      ∀ u : NumberField.totallyPositiveIntegerUnits (K := F),
        ((u : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ M_cong.1 →
        ∃ v : (𝓞 F)ˣ, (u : (𝓞 F)ˣ) = v ^ 2 ∧ (v : 𝓞 F) - 1 ∈ M_θ.1 := by
  have hM_ne : M_θ.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M_θ.2
  have : Finite (𝓞 F ⧸ M_θ.1) := Ideal.finiteQuotientOfFreeOfNeBot M_θ.1 hM_ne
  let : Fintype (𝓞 F ⧸ M_θ.1)ˣ := Fintype.ofFinite _
  let N := Fintype.card (𝓞 F ⧸ M_θ.1)ˣ
  have hN_pos : 0 < N := Fintype.card_pos
  let r := Nat.factorization N 2
  let d := N / 2 ^ r
  have h2r_dvd : 2 ^ r ∣ N := Nat.ordProj_dvd N 2
  have hN_eq : 2 ^ r * d = N := Nat.mul_div_cancel' h2r_dvd
  have hd_odd : Odd d := by
    rw [Nat.odd_iff]
    by_contra h2
    have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
    have hdvd2 : 2 ^ (r + 1) ∣ N := by
      rw [pow_succ, ← hN_eq]; exact mul_dvd_mul_left (2 ^ r) h2d
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hN_pos.ne').mp hdvd2
    omega
  obtain ⟨M₁, hM₁⟩ := exists_congruence_unit_pow_two (F := F) (r + 1)
  refine ⟨⟨M₁.1 ⊓ M_θ.1, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
    have hM1_ne : M₁.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero M₁.2
    have hmul : M₁.1 * M_θ.1 ≤ M₁.1 ⊓ M_θ.1 := Ideal.mul_le_inf
    rw [Ideal.zero_eq_bot] at h0; rw [h0, le_bot_iff] at hmul
    exact (Ideal.mul_eq_bot.mp hmul).elim hM1_ne hM_ne⟩, fun u hu ↦ ?_⟩
  obtain ⟨w, hw⟩ := hM₁ u hu.1
  let v : (𝓞 F)ˣ := w ^ (2 ^ r)
  have hv2 : (u : (𝓞 F)ˣ) = v ^ 2 := by
    have hw' : w ^ (2 ^ (r + 1)) = (u : (𝓞 F)ˣ) := hw
    rw [← hw', show v ^ 2 = w ^ (2 ^ r * 2) from (pow_mul w (2 ^ r) 2).symm, pow_succ]
  refine ⟨v, hv2, ?_⟩
  let red : (𝓞 F)ˣ →* (𝓞 F ⧸ M_θ.1)ˣ := Units.map (Ideal.Quotient.mk M_θ.1).toMonoidHom
  have hv_sq : red v ^ 2 = 1 := by
    rw [← map_pow, ← hv2]; apply Units.ext
    change Ideal.Quotient.mk M_θ.1 ((u : (𝓞 F)ˣ) : 𝓞 F) = 1
    exact sub_eq_zero.mp (by rw [← map_one (Ideal.Quotient.mk M_θ.1), ← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hu.2)
  have hv_d : red v ^ d = 1 := by dsimp only [v]; rw [map_pow, ← pow_mul, hN_eq]; exact pow_card_eq_one
  have hv_one : red v = 1 := by
    obtain ⟨m, hm⟩ := hd_odd
    have h1 : red v ^ (2 * m + 1) = 1 := hm ▸ hv_d
    rw [pow_succ, pow_mul, hv_sq, one_pow, one_mul] at h1
    exact h1
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]; exact congrArg Units.val hv_one
end ChevalleyUnitCong
end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
