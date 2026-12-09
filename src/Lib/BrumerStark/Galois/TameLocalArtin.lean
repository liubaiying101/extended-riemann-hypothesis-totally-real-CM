module

public import Lib.BrumerStark.Galois.ArtinRecipChar
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Basic
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Tame Local Finiteness of Adically Continuous Characters

At any finite place `v ∤ ℓ`, an `𝔪_{O'}`-adically continuous character `χ : Gal(New.Ω/K) →* O'ˣ`
into a finite `ℤ_[ℓ]`-DVR `O'` has uniformly bounded finite order on `(LocInt v)ˣ`:
* `tame_artinAt_pow_eq_one`: `(charLift hχ (artinAt v x)) ^ ((v.q - 1) * (q_O - 1)) = 1`.
* `exists_isOpen_tame_unit_ker`: an open subgroup of `(LocField v)ˣ` of local units killed by
  `charLift hχ ∘ artinAt v`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
open scoped NumberField

namespace Lib.BrumerStark.Galois

private lemma mem_maximalIdeal_locInt_iff {K : Type} [Field K] [NumberField K]
    {v : New.FinPlace K} (z : New.LocInt v) :
    z ∈ IsLocalRing.maximalIdeal (New.LocInt v) ↔ Valued.v (z : New.LocField v) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hnu
    refine lt_of_le_of_ne z.2 fun h1 ↦ hnu ?_
    have hz0 : (z : New.LocField v) ≠ 0 := fun h0 ↦ by simp [h0] at h1
    have hinv_le : Valued.v ((z : New.LocField v)⁻¹) ≤ 1 := by simp [h1]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(z : New.LocField v)⁻¹, hinv_le⟩,
      Subtype.ext (mul_inv_cancel₀ hz0)⟩
  · intro hlt hu
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : Valued.v (z : New.LocField v) * Valued.v (w : New.LocField v) = 1 := by
      rw [← map_mul]; simpa using congrArg (fun t : New.LocInt v ↦ Valued.v (t : New.LocField v)) hw
    have hle : Valued.v (z : New.LocField v) * Valued.v (w : New.LocField v) < 1 :=
      (mul_le_mul_of_nonneg_left w.2 zero_le).trans_lt (by simpa using hlt)
    exact hle.ne h1

/-- For `v ∤ ℓ`, `charLift hχ (artinAt v x)` has uniformly bounded finite order on `(LocInt v)ˣ`:
specifically, `(charLift hχ (artinAt v x)) ^ ((v.q - 1) * (Nat.card (ResidueField O') - 1)) = 1`. -/
lemma tame_artinAt_pow_eq_one {ℓ : ℕ} [Fact ℓ.Prime] {K O' : Type} [Field K] [NumberField K]
    [Algebra K New.Ω] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ)
    {v : New.FinPlace K} (hvℓ : (ℓ : 𝓞 K) ∉ v.asIdeal)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.1 = 1) :
    (charLift hχ (New.artinAt Gal(New.Ω/K) v x)) ^
      ((v.q - 1) * (Nat.card (IsLocalRing.ResidueField O') - 1)) = 1 := by
  classical
  have hfinO : Finite (IsLocalRing.ResidueField O') := finite_residueField_of_finite_padicInt ℓ O'
  let qO := Nat.card (IsLocalRing.ResidueField O')
  -- `x₁ := x ^ (v.q - 1)` is a 1-unit in `LocInt v`
  let x₁ : (New.LocField v)ˣ := x ^ (v.q - 1)
  have hx₁_val : Valued.v x₁.1 = 1 := by simp [x₁, hx]
  let x_int : New.LocInt v := ⟨x.1, hx.le⟩
  have hx_res_ne : IsLocalRing.residue (New.LocInt v) x_int ≠ 0 := by
    intro h0
    have hlt : Valued.v x.1 < 1 :=
      (mem_maximalIdeal_locInt_iff x_int).mp ((IsLocalRing.residue_eq_zero_iff x_int).mp h0)
    exact hlt.ne hx
  have hx₁_res : IsLocalRing.residue (New.LocInt v) (x_int ^ (v.q - 1)) = 1 := by
    rw [map_pow]
    let _ : Fintype (New.ResField v) := Fintype.ofFinite _
    have hcard : Fintype.card (New.ResField v) = v.q := by
      rw [← Nat.card_eq_fintype_card]; exact New.card_ResField v
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one (IsLocalRing.residue (New.LocInt v) x_int) hx_res_ne
  have hx₁_mem : (⟨x₁.1, hx₁_val.le⟩ : New.LocInt v) - 1 ∈ IsLocalRing.maximalIdeal (New.LocInt v) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one]
    have : (⟨x₁.1, hx₁_val.le⟩ : New.LocInt v) = x_int ^ (v.q - 1) := Subtype.ext (by simp [x₁, x_int])
    rw [this, hx₁_res, sub_self]
  -- Residue characteristic `p₀` of `v` is prime and `p₀ ≠ ℓ`
  let p₀ := ringChar (New.ResField v)
  have hp₀_prime : p₀.Prime := CharP.char_is_prime (New.ResField v) p₀
  have hp₀_mem : (p₀ : New.LocInt v) ∈ IsLocalRing.maximalIdeal (New.LocInt v) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact CharP.cast_eq_zero (New.ResField v) p₀
  have hp₀_ne_ℓ : p₀ ≠ ℓ := by
    intro hEq
    have h0 : algebraMap (𝓞 K) (New.ResField v) (ℓ : 𝓞 K) = 0 := by
      rw [map_natCast, ← hEq]; exact CharP.cast_eq_zero (New.ResField v) p₀
    exact hvℓ (New.algebraMap_ResField_eq_zero.mp h0)
  -- `u := charLift hχ (artinAt v x₁)` satisfies `u ^ (qO - 1) ≡ 1 (mod 𝔪_O')`
  let u : O'ˣ := charLift hχ (New.artinAt Gal(New.Ω/K) v x₁)
  let y : O'ˣ := u ^ (qO - 1)
  have hy_goal : (charLift hχ (New.artinAt Gal(New.Ω/K) v x)) ^ ((v.q - 1) * (qO - 1)) = y := by
    simp [y, u, x₁, pow_mul]
  rw [hy_goal]
  have hy_mem : (y : O') - 1 ∈ IsLocalRing.maximalIdeal O' := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_one]
    let _ : Fintype (IsLocalRing.ResidueField O') := Fintype.ofFinite _
    have hcard : Fintype.card (IsLocalRing.ResidueField O') = qO := Nat.card_eq_fintype_card.symm
    have hu_ne : IsLocalRing.residue O' (u : O') ≠ 0 :=
      (u.isUnit.map (IsLocalRing.residue O')).ne_zero
    rw [show (y : O') = (u : O') ^ (qO - 1) by rfl, map_pow, ← hcard,
      FiniteField.pow_card_sub_one_eq_one _ hu_ne, sub_self]
  -- For every `r`, `y ≡ 1 (mod 𝔪_O' ^ r)` via coprime powers `p₀ ^ M` and `ℓ ^ r`
  apply Units.ext; rw [← sub_eq_zero]
  refine (inferInstance : IsHausdorff (IsLocalRing.maximalIdeal O') O').haus _ fun r ↦ ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  rcases r with _ | r
  · simp
  · have hℓ_pow : (y : O') ^ (ℓ ^ r) - 1 ∈ IsLocalRing.maximalIdeal O' ^ (r + 1) :=
      pow_prime_pow_sub_one_mem (ell_mem_maximalIdeal_of_finite_padicInt ℓ O') hy_mem r
    let _ : TopologicalSpace (O' ⧸ IsLocalRing.maximalIdeal O' ^ (r + 1))ˣ := ⊥
    let φ := (charModLift hχ (r + 1)).comp (New.artinAt Gal(New.Ω/K) v)
    have hφ_cont : Continuous φ :=
      (continuous_charModLift_discrete hχ (r + 1)).comp
        (New.continuous_hom_locField_units (New.artinAt Gal(New.Ω/K) v))
    have hval_nhds : (Units.val : (New.LocField v)ˣ → New.LocField v) '' (φ.ker : Set _) ∈
        nhds (1 : New.LocField v) := by
      have hopen : IsOpen ((Units.val : (New.LocField v)ˣ → New.LocField v) '' (φ.ker : Set _)) :=
        Units.isOpenEmbedding_val.isOpenMap _ (hφ_cont.isOpen_preimage {1} trivial)
      exact hopen.mem_nhds ⟨1, by simp, rfl⟩
    have hzero_nhds : {z : New.LocField v | z + 1 ∈ (Units.val : (New.LocField v)ˣ → New.LocField v) '' (φ.ker : Set _)} ∈
        nhds (0 : New.LocField v) :=
      ((continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hval_nhds))
    obtain ⟨γ, hγ⟩ := (Valued.mem_nhds_zero).mp hzero_nhds
    have hγ_emb_ne : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 :=
      (map_ne_zero_iff _ MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective).mpr γ.ne_zero
    rcases WithZero.ne_zero_iff_exists.mp hγ_emb_ne with ⟨g₀, hg₀⟩
    let M : ℕ := Int.toNat (-g₀.toAdd) + 1
    have hM : WithZero.exp (-(M + 1 : ℤ)) < MonoidWithZeroHom.ValueGroup₀.embedding γ.1 := by
      rw [← hg₀]; change WithZero.exp _ < WithZero.exp g₀.toAdd
      rw [WithZero.exp_lt_exp]; omega
    have hpow_mem : (⟨x₁.1, hx₁_val.le⟩ : New.LocInt v) ^ (p₀ ^ M) - 1 ∈
        IsLocalRing.maximalIdeal (New.LocInt v) ^ (M + 1) :=
      pow_prime_pow_sub_one_mem hp₀_mem hx₁_mem M
    have hpow_val : Valued.v ((x₁ ^ (p₀ ^ M) : (New.LocField v)ˣ).1 - 1) ≤
        WithZero.exp (-(M + 1 : ℤ)) := by
      have hsub : ∀ n : ℕ, ∀ z ∈ IsLocalRing.maximalIdeal (New.LocInt v) ^ n,
          Valued.v (z : New.LocField v) ≤ WithZero.exp (-(n : ℤ)) := by
        intro n
        induction n with
        | zero => intro z _; simpa using (New.mem_LocInt.mp z.2)
        | succ n ihn =>
          intro z hz; rw [pow_succ] at hz
          refine Submodule.mul_induction_on hz (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
          · have hb_lt : Valued.v (b : New.LocField v) < 1 := (mem_maximalIdeal_locInt_iff b).mp hb
            have hb' : Valued.v (b : New.LocField v) ≤ WithZero.exp (-1 : ℤ) := by
              by_cases hb0 : Valued.v (b : New.LocField v) = 0
              · rw [hb0]; exact zero_le
              · rcases WithZero.ne_zero_iff_exists.mp hb0 with ⟨k, hk⟩
                have hk' : WithZero.exp k.toAdd = Valued.v (b : New.LocField v) := hk
                rw [← hk'] at hb_lt ⊢
                rw [WithZero.exp_le_exp]
                have : k.toAdd < 0 := by simpa [← WithZero.exp_zero, WithZero.exp_lt_exp] using hb_lt
                omega
            calc Valued.v ((a * b : New.LocInt v) : New.LocField v)
                = Valued.v (a : New.LocField v) * Valued.v (b : New.LocField v) := by simp
              _ ≤ WithZero.exp (-(n : ℤ)) * WithZero.exp (-1 : ℤ) := mul_le_mul' (ihn a ha) hb'
              _ = WithZero.exp (-((n + 1 : ℕ) : ℤ)) := by rw [← WithZero.exp_add]; congr 1; omega
          · exact (Valued.v.map_add_le_max' _ _).trans (max_le ha hb)
      have hcast : ((⟨x₁.1, hx₁_val.le⟩ : New.LocInt v) ^ (p₀ ^ M) - 1 : New.LocInt v).1 =
          (x₁ ^ (p₀ ^ M) : (New.LocField v)ˣ).1 - 1 := by simp
      rw [← hcast]; exact hsub (M + 1) _ hpow_mem
    have hx₁_ker : x₁ ^ (p₀ ^ M) ∈ φ.ker := by
      have hlt : Valued.v.restrict ((x₁ ^ (p₀ ^ M) : (New.LocField v)ˣ).1 - 1) < γ.1 := by
        rw [Valuation.restrict_lt_iff_lt_embedding]
        exact hpow_val.trans_lt hM
      obtain ⟨w, hw_ker, hw_val⟩ := hγ hlt
      exact (Units.ext (by simpa [sub_add_cancel] using hw_val) : w = x₁ ^ (p₀ ^ M)) ▸ hw_ker
    have hy_mod_p : (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1))).toMonoidHom y) ^
        (p₀ ^ M) = 1 := by
      have h1 : φ (x₁ ^ (p₀ ^ M)) = 1 := MonoidHom.mem_ker.mp hx₁_ker
      rw [MonoidHom.comp_apply, map_pow, charModLift_eq_map_charLift, map_pow, map_pow] at h1
      let π := Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1))).toMonoidHom
      change π u ^ (p₀ ^ M) = 1 at h1
      calc π y ^ (p₀ ^ M) = (π u ^ (p₀ ^ M)) ^ (qO - 1) := by
            simp [y, π, map_pow, pow_right_comm]
        _ = 1 := by rw [h1, one_pow]
    have hy_mod_ℓ : (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1))).toMonoidHom y) ^
        (ℓ ^ r) = 1 := by
      apply Units.ext
      change Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1)) ((y : O') ^ (ℓ ^ r)) =
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1)) 1
      exact Ideal.Quotient.eq.mpr hℓ_pow
    have hcop : Nat.Coprime (p₀ ^ M) (ℓ ^ r) :=
      ((Nat.coprime_primes hp₀_prime Fact.out).mpr hp₀_ne_ℓ).pow M r
    have hy_mod_1 : Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1))).toMonoidHom y = 1 := by
      have hdvd : orderOf (Units.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O' ^ (r + 1))).toMonoidHom y) ∣
          Nat.gcd (p₀ ^ M) (ℓ ^ r) :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hy_mod_p) (orderOf_dvd_of_pow_eq_one hy_mod_ℓ)
      rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd
      exact orderOf_eq_one_iff.mp hdvd
    exact Ideal.Quotient.eq.mp (congrArg Units.val hy_mod_1)

/-- At any tame place `v ∤ ℓ`, there is an open subgroup `U_v ≤ (LocField v)ˣ` of local units
killed by `charLift hχ ∘ artinAt v`. -/
lemma exists_isOpen_tame_unit_ker {ℓ : ℕ} [Fact ℓ.Prime] {K O' : Type} [Field K] [NumberField K]
    [Algebra K New.Ω] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O']
    {χ : Gal(New.Ω/K) →* O'ˣ} (hχ : IsAdicContinuousChar χ)
    {v : New.FinPlace K} (hvℓ : (ℓ : 𝓞 K) ∉ v.asIdeal) :
    ∃ U : Subgroup (New.LocField v)ˣ, U.IsOpen ∧
      ∀ x ∈ U, Valued.v x.1 = 1 ∧ charLift hχ (New.artinAt Gal(New.Ω/K) v x) = 1 := by
  have hfinO : Finite (IsLocalRing.ResidueField O') := finite_residueField_of_finite_padicInt ℓ O'
  have hqO_pos : 0 < Nat.card (IsLocalRing.ResidueField O') - 1 := by
    let _ : Fintype (IsLocalRing.ResidueField O') := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]; exact Nat.sub_pos_of_lt Fintype.one_lt_card
  let n : ℕ := (v.q - 1) * (Nat.card (IsLocalRing.ResidueField O') - 1)
  have hn : n ≠ 0 := (Nat.mul_pos v.q_sub_one_pos hqO_pos).ne'
  let V_unit : Subgroup (New.LocField v)ˣ :=
    (Units.map (Valued.v : Valuation (New.LocField v) (WithZero (Multiplicative ℤ))).toMonoidHom).ker
  have hV_open : V_unit.IsOpen := by
    rw [show V_unit.IsOpen ↔ IsOpen (V_unit : Set (New.LocField v)ˣ) from Iff.rfl, isOpen_iff_mem_nhds]
    intro x hx
    have hx1 : Valued.v x.1 = 1 := by simpa [V_unit, Units.ext_iff] using hx
    have hloc : {z : New.LocField v | Valued.v z = Valued.v x.1} ∈ nhds x.1 :=
      Valued.locally_const (by rw [hx1]; exact one_ne_zero)
    exact Filter.mem_of_superset (Units.continuous_val.continuousAt.preimage_mem_nhds hloc) fun y hy ↦ by
      change Units.map _ y = 1
      apply Units.ext
      simpa [hx1] using hy
  let V_pow : Subgroup (New.LocField v)ˣ := (powMonoidHom n).range
  have hV_pow_open : V_pow.IsOpen := New.isOpen_of_forall_pow_mem hn fun y ↦ ⟨y, rfl⟩
  refine ⟨V_unit ⊓ V_pow, hV_open.inter hV_pow_open, fun x ⟨hx_u, y, hy⟩ ↦ ?_⟩
  have hx_val : Valued.v x.1 = 1 := by simpa [V_unit, Units.ext_iff] using hx_u
  have hy_val : Valued.v y.1 = 1 := by
    have hpow : Valued.v y.1 ^ n = 1 := by
      have hy' : y ^ n = x := hy
      rw [← map_pow, show y.1 ^ n = (y ^ n : (New.LocField v)ˣ).1 from rfl, hy', hx_val]
    by_cases hy0 : Valued.v y.1 = 0
    · rw [hy0, zero_pow hn] at hpow; exact absurd hpow zero_ne_one
    · rcases WithZero.ne_zero_iff_exists.mp hy0 with ⟨k, hk⟩
      have hk' : WithZero.exp k.toAdd = Valued.v y.1 := hk
      rw [← hk', ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_inj] at hpow
      have hk0 : k.toAdd = 0 := (mul_eq_zero.mp (by simpa [nsmul_eq_mul] using hpow)).resolve_left
        (Nat.cast_ne_zero.mpr hn)
      rw [← hk', hk0, WithZero.exp_zero]
  refine ⟨hx_val, ?_⟩
  rw [← hy, show (powMonoidHom n) y = y ^ n from rfl, map_pow, map_pow]
  exact tame_artinAt_pow_eq_one hχ hvℓ y hy_val

end Lib.BrumerStark.Galois
