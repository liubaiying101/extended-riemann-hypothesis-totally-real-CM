module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Teichmüller Character for Odd Primes `p ≥ 5` (`g = 1`)

Constructs for any prime `p ≥ 5`:
- `K_L := CyclotomicField (p - 1) ℚ` and a maximal ideal `𝔭_L ∣ p` of `𝓞 K_L`,
- the Teichmüller lift `ωK : (ZMod p)ˣ →* (𝓞 K_L)ˣ` reducing to `ZMod p ↪ 𝓞 K_L ⧸ 𝔭_L`,
- the primitive odd cubic inverse character `φK : DirichletCharacter (𝓞 K_L) p` (`φK := ωK⁻¹ ^ 3`).
-/

@[expose] public section

noncomputable section

open NumberField Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section TeichmullerLift

lemma cyclotomic_prod_one_sub_zeta {q : ℕ} (hq : 0 < q) (K : Type*) [Field K] [CharZero K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ q) :
    ∏ i ∈ Finset.Ico 1 q, (1 - ζ ^ i) = (q : K) := by
  classical
  let S : Finset K := (Finset.range q).image (fun i ↦ ζ ^ i)
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range q
    · intro a ha b hb hab
      rw [Finset.coe_range, Set.mem_Iio] at ha hb
      exact hζ.pow_inj ha hb hab
  have hprod_dvd : (∏ r ∈ S, (X - C r)) ∣ (X ^ q - 1 : K[X]) := by
    refine Finset.prod_dvd_of_coprime ?_ fun r hr ↦ ?_
    · intro r _ s _ hrs
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hrs).isUnit
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        ← pow_mul, mul_comm i q, pow_mul, hζ.pow_eq_one, one_pow, sub_self]
  have hmon_prod : (∏ r ∈ S, (X - C r)).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ Polynomial.monic_X_sub_C r
  have hmon_xq : (X ^ q - 1 : K[X]).Monic := Polynomial.monic_X_pow_sub_C _ hq.ne'
  have hdeg_prod : (∏ r ∈ S, (X - C r)).natDegree = q := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ Polynomial.monic_X_sub_C r)]
    simp [hS_card]
  have hdeg_xq : (X ^ q - 1 : K[X]).natDegree = q := by
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hpoly_eq : ∏ r ∈ S, (X - C r) = (X ^ q - 1 : K[X]) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmon_prod hmon_xq hprod_dvd
      (by rw [hdeg_prod, hdeg_xq])).symm
  have hprod_range : ∏ i ∈ Finset.range q, (X - C (ζ ^ i)) = ∏ r ∈ S, (X - C r) := by
    symm
    refine Finset.prod_image fun a ha b hb hab ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range] at ha hb
    exact hζ.pow_inj ha hb hab
  have hsplit : (X - 1 : K[X]) * ∏ i ∈ Finset.Ico 1 q, (X - C (ζ ^ i)) =
      (X - 1 : K[X]) * ∑ k ∈ Finset.range q, X ^ k := by
    have h0 : ∏ i ∈ Finset.range q, (X - C (ζ ^ i)) =
        (X - 1) * ∏ i ∈ Finset.Ico 1 q, (X - C (ζ ^ i)) := by
      have hr : Finset.range q = insert 0 (Finset.Ico 1 q) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hr, Finset.prod_insert (by simp), pow_zero, C_1]
    rw [← h0, hprod_range, hpoly_eq, mul_geom_sum]
  have hcancel : ∏ i ∈ Finset.Ico 1 q, (X - C (ζ ^ i)) = ∑ k ∈ Finset.range q, X ^ k :=
    mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : K)) hsplit
  have heval := congrArg (Polynomial.eval (1 : K)) hcancel
  simpa [Polynomial.eval_prod] using heval

theorem exists_prime_ideal_over_nat_cyclotomic (q p : ℕ) (hp : p.Prime) [NeZero q] :
    ∃ 𝔭 : Ideal (𝓞 (CyclotomicField q ℚ)), 𝔭.IsMaximal ∧ (p : 𝓞 (CyclotomicField q ℚ)) ∈ 𝔭 := by
  let O := 𝓞 (CyclotomicField q ℚ)
  have hne : Ideal.span {(p : O)} ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : O) ∈ Ideal.span {(p : O)} := htop ▸ Submodule.mem_top
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp h1
    have hK : (p : CyclotomicField q ℚ) * (x : CyclotomicField q ℚ) = 1 := by
      have h := congrArg (algebraMap O (CyclotomicField q ℚ)) hx.symm
      simpa [mul_comm] using h
    have hp0 : (p : CyclotomicField q ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hx_eq : (x : CyclotomicField q ℚ) = algebraMap ℚ (CyclotomicField q ℚ) (p : ℚ)⁻¹ := by
      apply mul_left_cancel₀ hp0
      rw [hK, map_inv₀, map_natCast, mul_inv_cancel₀ hp0]
    have hintK : IsIntegral ℤ (algebraMap ℚ (CyclotomicField q ℚ) (p : ℚ)⁻¹) := hx_eq ▸ x.2
    have hint_rat : IsIntegral ℤ (p : ℚ)⁻¹ :=
      (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ) (B := CyclotomicField q ℚ)).mp hintK
    obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
    have hz_rat : (z : ℚ) = (p : ℚ)⁻¹ := hz
    have hz_mul : (p : ℤ) * z = 1 := by
      have hq : ((p * z : ℤ) : ℚ) = (1 : ℚ) := by
        push_cast; rw [hz_rat, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      exact_mod_cast hq
    have hpu : IsUnit (p : ℤ) := ⟨⟨p, z, hz_mul, mul_comm (p : ℤ) z ▸ hz_mul⟩, rfl⟩
    rcases Int.isUnit_iff.mp hpu with h | h <;> have := hp.two_le <;> omega
  obtain ⟨𝔭, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {(p : O)}) hne
  exact ⟨𝔭, hmax, hle (Ideal.subset_span rfl)⟩

structure PrimeGeFiveTeichData (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) where
  𝔭L : Ideal (𝓞 (CyclotomicField (p - 1) ℚ))
  h𝔭L_max : 𝔭L.IsMaximal
  hp_mem : (p : 𝓞 (CyclotomicField (p - 1) ℚ)) ∈ 𝔭L
  ζu : (𝓞 (CyclotomicField (p - 1) ℚ))ˣ
  hζu_prim : IsPrimitiveRoot ((ζu : 𝓞 (CyclotomicField (p - 1) ℚ)) : CyclotomicField (p - 1) ℚ) (p - 1)
  ωK : (ZMod p)ˣ →* (𝓞 (CyclotomicField (p - 1) ℚ))ˣ
  hω_zpowers : ∀ u : (ZMod p)ˣ, ωK u ∈ Subgroup.zpowers ζu
  hω_red : ∀ u : (ZMod p)ˣ,
    Ideal.Quotient.mk 𝔭L (ωK u : 𝓞 (CyclotomicField (p - 1) ℚ)) =
      (u.1.val : 𝓞 (CyclotomicField (p - 1) ℚ) ⧸ 𝔭L)
  hω_neg_one : ωK (-1) = -1
  hω_inj : Function.Injective ωK

noncomputable def buildPrimeGeFiveTeichData (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    PrimeGeFiveTeichData p hp5 := by
  classical
  have hp : p.Prime := Fact.out
  let q := p - 1
  have hq_pos : 0 < q := by omega
  have hq_ne : NeZero q := ⟨hq_pos.ne'⟩
  let K := CyclotomicField q ℚ
  let O := 𝓞 K
  have hex := exists_prime_ideal_over_nat_cyclotomic q p hp
  let 𝔭 := hex.choose
  have hmax : 𝔭.IsMaximal := hex.choose_spec.1
  have hpmem : (p : O) ∈ 𝔭 := hex.choose_spec.2
  haveI : 𝔭.IsPrime := hmax.isPrime
  let κ := O ⧸ 𝔭
  letI : Field κ := Ideal.Quotient.field 𝔭
  let π : O →+* κ := Ideal.Quotient.mk 𝔭
  have hpκ : (p : κ) = 0 := by simpa [π] using Ideal.Quotient.eq_zero_iff_mem.mpr hpmem
  have hchar : CharP κ p := by
    have hdvd : ringChar κ ∣ p := ringChar.dvd hpκ
    have hne1 : ringChar κ ≠ 1 := fun h ↦ by
      have h1 := ringChar.spec κ 1
      rw [h, Nat.cast_one] at h1
      exact one_ne_zero (h1.mpr dvd_rfl)
    have hrc : ringChar κ = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
    simpa [hrc] using ringChar.charP κ
  haveI : IsCyclotomicExtension {q} ℚ K := CyclotomicField.isCyclotomicExtension q ℚ
  let ζK : K := IsCyclotomicExtension.zeta q ℚ K
  have hζK : IsPrimitiveRoot ζK q := IsCyclotomicExtension.zeta_spec q ℚ K
  have hζ_int : IsIntegral ℤ ζK := IsIntegral.of_pow hq_pos (hζK.pow_eq_one ▸ isIntegral_one)
  let ζO : O := ⟨ζK, hζ_int⟩
  have hζO_pow : ζO ^ q = 1 := Subtype.ext hζK.pow_eq_one
  let ζu : Oˣ :=
    { val := ζO
      inv := ζO ^ (q - 1)
      val_inv := by rw [← pow_succ', Nat.sub_add_cancel hq_pos, hζO_pow]
      inv_val := by rw [← pow_succ, Nat.sub_add_cancel hq_pos, hζO_pow] }
  have hζu_pow : ζu ^ q = 1 := Units.ext hζO_pow
  let ζκ : κˣ := Units.map π.toMonoidHom ζu
  have hζκ_pow : ζκ ^ q = 1 := by simp [ζκ, ← map_pow, hζu_pow]
  have hprod_K : ∏ i ∈ Finset.Ico 1 q, (1 - ζK ^ i) = (q : K) :=
    cyclotomic_prod_one_sub_zeta hq_pos K hζK
  have hprod_O : ∏ i ∈ Finset.Ico 1 q, (1 - ζO ^ i) = (q : O) := by
    apply Subtype.ext
    calc ((∏ i ∈ Finset.Ico 1 q, (1 - ζO ^ i) : O) : K)
        = ∏ i ∈ Finset.Ico 1 q, (1 - ζK ^ i) := by push_cast; rfl
      _ = (q : K) := hprod_K
      _ = ((q : O) : K) := by push_cast; rfl
  have hprod_κ : ∏ i ∈ Finset.Ico 1 q, (1 - π ζO ^ i) = (q : κ) := by
    simpa using congrArg π hprod_O
  have hq_ne_κ : (q : κ) ≠ 0 := by
    intro h0
    have hd : p ∣ q := (CharP.cast_eq_zero_iff κ p q).mp h0
    have hle := Nat.le_of_dvd hq_pos hd
    omega
  have hpow_ne_one : ∀ i, 0 < i → i < q → ζκ ^ i ≠ 1 := fun i hi0 hiq h1 ↦ by
    have hπ1 : π ζO ^ i = 1 := by
      have := congrArg Units.val h1
      simpa [ζκ] using this
    have hmem : i ∈ Finset.Ico 1 q := Finset.mem_Ico.mpr ⟨hi0, hiq⟩
    have hzero : ∏ j ∈ Finset.Ico 1 q, (1 - π ζO ^ j) = 0 :=
      Finset.prod_eq_zero hmem (by rw [hπ1, sub_self])
    exact hq_ne_κ (hprod_κ.symm.trans hzero)
  have hord_ζκ : orderOf ζκ = q := by
    refine orderOf_eq_of_pow_and_pow_div_prime hζκ_pow fun r hr hrd ↦ ?_
    have hlt : q / r < q := Nat.div_lt_self hq_pos hr.one_lt
    have hpos : 0 < q / r := Nat.div_pos (Nat.le_of_dvd hq_pos hrd) hr.pos
    exact hpow_ne_one (q / r) hpos hlt
  let P : κ[X] := X ^ q - 1
  let S_H : Finset κ := (Finset.range q).image (fun j ↦ (ζκ ^ j : κ))
  have hS_card : S_H.card = q := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    rw [Finset.coe_range, Set.mem_Iio] at ha hb
    have h1 : ζκ ^ a = ζκ ^ b := Units.ext hab
    have hmod := (pow_eq_pow_iff_modEq (n := a) (m := b)).mp h1
    rw [hord_ζκ] at hmod
    exact Nat.ModEq.eq_of_lt_of_lt hmod ha hb
  have hP_ne0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hq_pos 1
  have hS_sub : S_H ⊆ P.roots.toFinset := fun y hy ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
    have h2 : (ζκ ^ j) ^ q = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζκ_pow, one_pow]
    have h1 : (ζκ ^ j : κ) ^ q = 1 := by simpa using congrArg Units.val h2
    dsimp only [P]
    rw [eval_sub, eval_pow, eval_X, eval_one, h1, sub_self]
  have hP_deg : P.natDegree = q := by
    dsimp only [P]; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  have hS_eq : S_H = P.roots.toFinset := by
    refine Finset.eq_of_subset_of_card_le hS_sub ?_
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = S_H.card := by rw [hP_deg, hS_card]
  let ι : ZMod p →+* κ := ZMod.castHom (dvd_refl p) κ
  have hι_inj : Function.Injective ι := RingHom.injective ι
  have hex_exp (u : (ZMod p)ˣ) : ∃ j : Fin q, ζκ ^ j.val = Units.map ι.toMonoidHom u := by
    have hflt : (u : ZMod p) ^ q = 1 := ZMod.pow_card_sub_one_eq_one u.ne_zero
    have hroot : (ι (u : ZMod p)) ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
      simp [P, ← map_pow, hflt]
    rw [← hS_eq, Finset.mem_image] at hroot
    obtain ⟨j, hj_lt, hj⟩ := hroot
    rw [Finset.mem_range] at hj_lt
    exact ⟨⟨j, hj_lt⟩, Units.ext hj⟩
  let expFn (u : (ZMod p)ˣ) : Fin q := (hex_exp u).choose
  have hexp_spec (u : (ZMod p)ˣ) : ζκ ^ (expFn u).val = Units.map ι.toMonoidHom u :=
    (hex_exp u).choose_spec
  let ωK : (ZMod p)ˣ →* Oˣ :=
    { toFun := fun u ↦ ζu ^ (expFn u).val
      map_one' := by
        have h1 : ζκ ^ (expFn 1).val = 1 := by simp [hexp_spec]
        have hd : orderOf ζκ ∣ (expFn 1).val := orderOf_dvd_of_pow_eq_one h1
        rw [hord_ζκ] at hd
        have h0 : (expFn 1).val = 0 := Nat.eq_zero_of_dvd_of_lt hd (expFn 1).isLt
        simp [h0]
      map_mul' := fun a b ↦ by
        have hm : ζκ ^ ((expFn a).val + (expFn b).val) = ζκ ^ (expFn (a * b)).val := by
          rw [pow_add, hexp_spec a, hexp_spec b, hexp_spec (a * b), map_mul]
        have h1 : ζκ ^ ((expFn a).val + (expFn b).val - (expFn (a * b)).val : ℤ) = 1 := by
          rw [zpow_sub, ← Nat.cast_add, zpow_natCast, zpow_natCast, hm, mul_inv_cancel]
        have hd : (orderOf ζκ : ℤ) ∣ ((expFn a).val + (expFn b).val - (expFn (a * b)).val : ℤ) :=
          orderOf_dvd_iff_zpow_eq_one.mpr h1
        rw [hord_ζκ] at hd
        obtain ⟨t, ht⟩ := hd
        have heq : ((expFn a).val + (expFn b).val : ℤ) = (expFn (a * b)).val + q * t := by linarith
        have hζuq : ζu ^ (q : ℤ) = 1 := by rw [zpow_natCast, hζu_pow]
        apply Units.ext
        have hpow := congrArg (fun (e : ℤ) ↦ ζu ^ e) heq
        simp only [zpow_add, zpow_natCast, zpow_mul, hζuq, one_zpow, mul_one] at hpow
        have hv := congrArg Units.val hpow.symm
        simpa [pow_add] using hv }
  have hω_red : ∀ u : (ZMod p)ˣ, π (ωK u : O) = (u.1.val : κ) := fun u ↦ by
    have h1 := congrArg Units.val (hexp_spec u)
    have h2 : (ζκ ^ (expFn u).val : κ) = π (ωK u : O) := by
      simp only [ωK, MonoidHom.coe_mk, OneHom.coe_mk, Units.val_pow_eq_pow_val, ζκ,
        Units.coe_map, map_pow]
      rfl
    have h3 : (Units.map ι.toMonoidHom u : κ) = (u.1.val : κ) := by simp [ι]
    exact h2.symm.trans (h1.trans h3)
  have hω_inj : Function.Injective ωK := fun a b hab ↦ by
    have h1 : π (ωK a : O) = π (ωK b : O) := by rw [hab]
    rw [hω_red a, hω_red b] at h1
    have h2 : ι (a : ZMod p) = ι (b : ZMod p) := by
      have ha : ι (a : ZMod p) = (a.1.val : κ) := by simp [ι]
      have hb : ι (b : ZMod p) = (b.1.val : κ) := by simp [ι]
      rw [ha, hb, h1]
    exact Units.ext (hι_inj h2)
  have hω_neg_one : ωK (-1) = -1 := by
    have hsq : ωK (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    have hsqO : (ωK (-1) : O) ^ 2 = 1 := by simpa using congrArg Units.val hsq
    rcases sq_eq_one_iff.mp hsqO with h1 | hn1
    · exfalso
      have hr := hω_red (-1)
      rw [h1, map_one] at hr
      have hneg : (((-1 : (ZMod p)ˣ) : ZMod p).val : κ) = -1 := by simp
      rw [hneg] at hr
      have h20 : (2 : κ) = 0 := by linear_combination hr
      have hp2 : p ∣ 2 := (CharP.cast_eq_zero_iff κ p 2).mp h20
      have hle := Nat.le_of_dvd (by decide) hp2
      omega
    · exact Units.ext hn1
  exact ⟨𝔭, hmax, hpmem, ζu, hζK, ωK, fun u ↦ ⟨(expFn u).val, rfl⟩, hω_red, hω_neg_one, hω_inj⟩

def teichCubicInvChar {p : ℕ} [Fact p.Prime] {hp5 : 5 ≤ p}
    (T : PrimeGeFiveTeichData p hp5) :
    DirichletCharacter (𝓞 (CyclotomicField (p - 1) ℚ)) p :=
  MulChar.ofUnitHom (T.ωK⁻¹ ^ 3)

theorem teichCubicInvChar_neg_one {p : ℕ} [Fact p.Prime] {hp5 : 5 ≤ p}
    (T : PrimeGeFiveTeichData p hp5) :
    teichCubicInvChar T (-1) = -1 := by
  have hu : (-1 : ZMod p) = ((-1 : (ZMod p)ˣ) : ZMod p) := rfl
  let O := 𝓞 (CyclotomicField (p - 1) ℚ)
  rw [hu, teichCubicInvChar, MulChar.ofUnitHom_coe]
  change ((((T.ωK⁻¹ ^ 3 : (ZMod p)ˣ →* Oˣ) (-1)) : Oˣ) : O) = -1
  have hval : (T.ωK⁻¹ ^ 3) (-1) = (-1 : Oˣ) := by
    apply Units.ext
    simp [T.hω_neg_one]
    ring
  rw [hval]; simp

theorem teichCubicInvChar_ne_one {p : ℕ} [Fact p.Prime] {hp5 : 5 ≤ p}
    (T : PrimeGeFiveTeichData p hp5) :
    teichCubicInvChar T ≠ 1 := by
  intro h1
  have hcube : ∀ u : (ZMod p)ˣ, u ^ 3 = 1 := fun u ↦ by
    have hu := congrFun (congrArg DFunLike.coe h1) (u : ZMod p)
    simp only [teichCubicInvChar, MulChar.ofUnitHom_coe, MulChar.one_apply u.isUnit] at hu
    have hunit : (T.ωK⁻¹ ^ 3) u = 1 := Units.ext hu
    have hpow : T.ωK (u⁻¹ ^ 3) = 1 := by simpa [map_pow, map_inv] using hunit
    have hu3inv : u⁻¹ ^ 3 = 1 := T.hω_inj (hpow.trans (map_one T.ωK).symm)
    calc u ^ 3 = (u⁻¹ ^ 3)⁻¹ := by simp [inv_pow]
      _ = 1 := by rw [hu3inv, inv_one]
  let P : (ZMod p)[X] := X ^ 3 - 1
  have hP0 : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 3) 1
  let emb : (ZMod p)ˣ ↪ ZMod p := ⟨Units.val, fun _ _ h ↦ Units.ext h⟩
  have hsub : (Finset.univ : Finset (ZMod p)ˣ).map emb ⊆ P.roots.toFinset := fun x hx ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot.def]
    dsimp only [P, emb]
    simp only [eval_sub, eval_pow, eval_X, eval_one]
    show (u : ZMod p) ^ 3 - 1 = 0
    rw [← Units.val_pow_eq_pow_val, hcube u, Units.val_one, sub_self]
  have hcard := (Finset.card_le_card hsub).trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  have hdegP : P.natDegree = 3 := by
    dsimp only [P]; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  rw [Finset.card_map, Finset.card_univ, ZMod.card_units_eq_totient,
    Nat.totient_prime Fact.out, hdegP] at hcard
  omega

end TeichmullerLift

end Lib.HilbertModularForms.Silliman.DegreeOne
