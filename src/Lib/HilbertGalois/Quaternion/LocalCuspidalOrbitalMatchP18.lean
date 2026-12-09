module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP16
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP18Aux2
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP18Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma div_conj_pi_residue (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {varpiD : D.atFinPlace v₀}
    (hPi_val : Valued.v (quatNrd varpiD) = WithZero.exp (-1)) :
    ∀ x : divMaxOrderSubring D v₀ hram,
      let piU : (D.atFinPlace v₀)ˣ := ⟨varpiD, (quatNrd varpiD)⁻¹ • star varpiD,
        (quat_mul_inv_of_nrd_ne_zero D v₀ fun h0 => by rw [h0, map_zero] at hPi_val; exact absurd hPi_val WithZero.exp_ne_zero.symm).1,
        (quat_mul_inv_of_nrd_ne_zero D v₀ fun h0 => by rw [h0, map_zero] at hPi_val; exact absurd hPi_val WithZero.exp_ne_zero.symm).2⟩
      have hx_conj : piU.inv * x.1 * piU.val ∈ divMaxOrderSubring D v₀ hram := by
        change Valued.v (quatNrd (piU.inv * x.1 * piU.val)) ≤ 1
        have h1 : quatNrd (piU.inv * x.1 * piU.val) = quatNrd x.1 := by
          rw [map_mul, map_mul, mul_comm (quatNrd piU.inv), mul_assoc, ← map_mul,
            piU.inv_val, map_one, mul_one]
        rw [h1]; exact x.2
      divResQuotRingHom D v₀ hram ⟨piU.inv * x.1 * piU.val, hx_conj⟩ =
        (divResQuotRingHom D v₀ hram x) ^ v₀.q := by
  intro x
  classical
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let k := New.ResField v₀
  let S := divMaxOrderSubring D v₀ hram
  let k_D := DivResField D v₀ hram
  let red := divResQuotRingHom D v₀ hram
  have hPi_nrd_ne : quatNrd varpiD ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hPi_val; exact absurd hPi_val WithZero.exp_ne_zero.symm
  let piU : (D.atFinPlace v₀)ˣ := ⟨varpiD, (quatNrd varpiD)⁻¹ • star varpiD,
    (quat_mul_inv_of_nrd_ne_zero D v₀ hPi_nrd_ne).1,
    (quat_mul_inv_of_nrd_ne_zero D v₀ hPi_nrd_ne).2⟩
  obtain ⟨varpiD', hPi'_val, hfin_kD, hcard_kD⟩ := exists_div_uniformizer_and_res_field D v₀ hram
  have _ : Fintype k_D := Fintype.ofFinite k_D
  obtain ⟨hnt, hdom⟩ := instDivResField_nontrivial_domain D v₀ hram
  let _ : DivisionRing k_D := Fintype.divisionRingOfIsDomain k_D
  let _ : Field k_D := Finite.divisionRing_to_field k_D
  let ι : k →+* k_D := resToDivResRingHom D v₀ hram
  let _ : Algebra k k_D := RingHom.toAlgebra ι
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have hpow_q2 (w : k_D) : w ^ v₀.q ^ 2 = w := by
    have := FiniteField.pow_card w
    rwa [← Nat.card_eq_fintype_card, hcard_kD] at this
  have hpow_q_k (c : k) : ι c ^ v₀.q = ι c := by
    rw [← map_pow]; congr 1
    have := FiniteField.pow_card c
    rwa [← Nat.card_eq_fintype_card, New.card_ResField v₀] at this
  have hfix_mem_k (w : k_D) (hw : w ^ v₀.q = w) : w ∈ Set.range ι :=
    div_conj_pi_residue_fix_mem_k D v₀ hram w hw
  have hconj_mem (y : S) : piU.inv * y.1 * piU.val ∈ S := by
    change Valued.v (quatNrd (piU.inv * y.1 * piU.val)) ≤ 1
    have h1 : quatNrd (piU.inv * y.1 * piU.val) = quatNrd y.1 := by
      rw [map_mul, map_mul, mul_comm (quatNrd piU.inv), mul_assoc, ← map_mul, piU.inv_val, map_one, mul_one]
    rw [h1]; exact y.2
  let conjFn : S →+* S :=
    { toFun := fun y => ⟨piU.inv * y.1 * piU.val, hconj_mem y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change piU.inv * (a.1 * b.1) * piU.val = (piU.inv * a.1 * piU.val) * (piU.inv * b.1 * piU.val)
        simp only [mul_assoc, ← mul_assoc piU.val piU.inv, piU.val_inv, one_mul])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp [mul_add, add_mul]) }
  have hconj_ideal (y : S) : y ∈ maxIdealDiv D v₀ hram → conjFn y ∈ maxIdealDiv D v₀ hram := by
    intro hy
    change Valued.v (quatNrd (piU.inv * y.1 * piU.val)) < 1
    have h1 : quatNrd (piU.inv * y.1 * piU.val) = quatNrd y.1 := by
      rw [map_mul, map_mul, mul_comm (quatNrd piU.inv), mul_assoc, ← map_mul, piU.inv_val, map_one, mul_one]
    rw [h1]; exact hy
  let σ_fun : k_D → k_D := fun q => Quotient.liftOn' q (fun y => red (conjFn y)) (fun a b hab => by
    have ha : -a + b ∈ maxIdealDiv D v₀ hram := QuotientAddGroup.leftRel_apply.mp hab
    have h_eq : -(red (conjFn a) - red (conjFn b)) = red (conjFn (-a + b)) := by
      rw [conjFn.map_add, conjFn.map_neg, red.map_add, red.map_neg]
      abel
    rw [← sub_eq_zero, ← neg_eq_zero, h_eq]
    exact QuotientAddGroup.eq_zero_iff (conjFn (-a + b)) |>.mpr (hconj_ideal _ ha))
  let σ : k_D →ₐ[k] k_D :=
    { toFun := σ_fun
      map_one' := congrArg red conjFn.map_one
      map_mul' := fun a b => by
        induction a using QuotientAddGroup.induction_on with | _ a =>
        induction b using QuotientAddGroup.induction_on with | _ b =>
        exact congrArg red (conjFn.map_mul a b)
      map_zero' := by
        change σ_fun (QuotientAddGroup.mk 0) = 0
        exact QuotientAddGroup.eq_zero_iff (conjFn 0) |>.mpr (by simp [conjFn.map_zero])
      map_add' := fun a b => by
        induction a using QuotientAddGroup.induction_on with | _ a =>
        induction b using QuotientAddGroup.induction_on with | _ b =>
        exact congrArg red (conjFn.map_add a b)
      commutes' := fun c => by
        obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
        have hrS : algebraMap K (D.atFinPlace v₀) (r : K) ∈ S := by
          change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (r : K))) ≤ 1
          rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (r : K)) = (r : K) ^ 2 by
            rw [show algebraMap K (D.atFinPlace v₀) (r : K) = ⟨(r : K), 0, 0, 0⟩ from rfl]; simp [quatNrd, sq],
            map_pow]
          exact pow_le_one₀ zero_le (New.mem_LocInt.mp r.property)
        change σ_fun (ι (IsLocalRing.residue R r)) = ι (IsLocalRing.residue R r)
        have hres : ι (IsLocalRing.residue R r) = red ⟨algebraMap K (D.atFinPlace v₀) (r : K), hrS⟩ :=
          resToDivResRingHom_residue D v₀ hram r hrS
        rw [hres]
        change red (conjFn _) = red _
        congr 1; apply Subtype.ext
        change piU.inv * algebraMap K (D.atFinPlace v₀) (r : K) * piU.val =
          algebraMap K (D.atFinPlace v₀) (r : K)
        rw [← Algebra.commutes, mul_assoc, piU.inv_val, mul_one] }
  have hσ_dich : (∀ w : k_D, σ w = w) ∨ (∀ w : k_D, σ w = w ^ v₀.q) := by
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := k_Dˣ)
    have hc_mem_k : (u : k_D) + (u : k_D) ^ v₀.q ∈ Set.range ι := by
      refine hfix_mem_k _ ?_
      have h_char : CharP k (ringChar k) := ringChar.charP k
      have h_charD : CharP k_D (ringChar k) := RingHom.charP_iff_charP ι (ringChar k) |>.mp h_char
      have _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
      obtain ⟨n, _, hn⟩ := FiniteField.card k (ringChar k)
      have he : v₀.q = (ringChar k) ^ (n : ℕ) := by
        rw [← New.card_ResField v₀, Nat.card_eq_fintype_card, hn]
      rw [he, add_pow_char_pow, ← he, ← pow_mul, ← sq, hpow_q2, add_comm]
    have hd_mem_k : (u : k_D) * (u : k_D) ^ v₀.q ∈ Set.range ι :=
      hfix_mem_k _ (by rw [mul_pow, ← pow_mul, ← sq, hpow_q2, mul_comm])
    obtain ⟨tc, htc⟩ := hc_mem_k
    obtain ⟨dc, hdc⟩ := hd_mem_k
    have hquad_u : (u : k_D) ^ 2 - ι tc * (u : k_D) + ι dc = 0 := by rw [htc, hdc]; ring
    have hquad_σ : (σ (u : k_D) - (u : k_D)) * (σ (u : k_D) - (u : k_D) ^ v₀.q) = 0 := by
      have h1 := congrArg σ hquad_u
      have hσ_ι (c : k) : σ (ι c) = ι c := σ.commutes c
      rw [map_add, map_sub, map_pow, map_mul, map_zero, hσ_ι, hσ_ι] at h1
      rw [htc, hdc] at h1
      calc (σ (u : k_D) - (u : k_D)) * (σ (u : k_D) - (u : k_D) ^ v₀.q)
          = σ (u : k_D) ^ 2 - ((u : k_D) + (u : k_D) ^ v₀.q) * σ (u : k_D) +
              (u : k_D) * (u : k_D) ^ v₀.q := by ring
        _ = 0 := h1
    have hgen_eq (h_u : σ (u : k_D) = (u : k_D) ∨ σ (u : k_D) = (u : k_D) ^ v₀.q) :
        (∀ w : k_D, σ w = w) ∨ (∀ w : k_D, σ w = w ^ v₀.q) := by
      have hpow (f : k_D → k_D) (hf0 : f 0 = 0) (hf1 : f 1 = 1) (hfmul : ∀ a b, f (a * b) = f a * f b)
          (hf_u : σ (u : k_D) = f (u : k_D)) : ∀ w : k_D, σ w = f w := by
        intro w
        by_cases hw0 : w = 0
        · subst hw0; rw [map_zero, hf0]
        · let uw : k_Dˣ := Units.mk0 w hw0
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hu uw)
          obtain ⟨m, hm⟩ : ∃ m : ℕ, u ^ m = uw := by
            let d := orderOf u
            have hd_pos : 0 < d := orderOf_pos u
            let r := (n % (d : ℤ)).toNat
            have hr_eq : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
            refine ⟨r, ?_⟩
            rw [← zpow_natCast u r, hr_eq, zpow_mod_orderOf, hn]
          have hw_eq : w = (u : k_D) ^ m := (congrArg Units.val hm).symm
          rw [hw_eq]
          clear uw hn hw0 hm hw_eq
          induction m with
          | zero => simp [hf1]
          | succ m ih => rw [pow_succ, map_mul, hfmul, ih, hf_u]
      rcases h_u with h1 | h2
      · left; exact hpow id rfl rfl (fun _ _ => rfl) h1
      · right; exact hpow (· ^ v₀.q) (zero_pow (by have := v₀.one_lt_q; omega)) (one_pow _)
          (fun a b => mul_pow a b v₀.q) h2
    exact hgen_eq (by
      rcases mul_eq_zero.mp hquad_σ with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; exact sub_eq_zero.mp h2)
  rcases hσ_dich with hσ_id | hσ_frob
  · exfalso
    obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := k_Dˣ)
    obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (u : k_D)
    obtain ⟨hu_nmem, hz_ncomm⟩ := div_conj_pi_residue_ncomm D v₀ hram hPi_val u hu z hz
    let δ : D.atFinPlace v₀ := piU.inv * z.1 * piU.val - z.1
    have hδ0 : δ ≠ 0 := by
      intro h0
      apply hz_ncomm
      have h1 : piU.inv * z.1 * piU.val = z.1 := sub_eq_zero.mp h0
      calc varpiD * z.1 = piU.val * (piU.inv * z.1 * piU.val) := by rw [h1]
        _ = (piU.val * piU.inv) * z.1 * piU.val := by simp only [mul_assoc]
        _ = z.1 * varpiD := by rw [piU.val_inv, one_mul]
    have hδ_mem : (⟨δ, S.sub_mem (hconj_mem z) z.2⟩ : S) ∈ maxIdealDiv D v₀ hram := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change red (conjFn z - z) = 0
      rw [map_sub, sub_eq_zero]
      have hσ_def : σ (red z) = red (conjFn z) := rfl
      have hred_z : red z = (u : k_D) := hz
      rw [← hσ_def, hred_z]; exact hσ_id (u : k_D)
    have hδ_lt : Valued.v (quatNrd δ) < 1 := hδ_mem
    have hδ_nrd_ne : quatNrd δ ≠ 0 := fun h0 => hδ0 (quatNrd_eq_zero_of_ram D v₀ hram δ h0)
    obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hδ_nrd_ne)
    have ht_neg : Multiplicative.toAdd t < 0 := by
      rw [← ht] at hδ_lt
      change WithZero.exp (Multiplicative.toAdd t) < WithZero.exp 0 at hδ_lt
      rwa [WithZero.exp_lt_exp] at hδ_lt
    let r : ℕ := (-Multiplicative.toAdd t).toNat
    have hr_eq : (r : ℤ) = -Multiplicative.toAdd t := Int.toNat_of_nonneg (by omega)
    let u₀ : D.atFinPlace v₀ := piU.inv ^ r * δ
    have hu₀_nrd : Valued.v (quatNrd u₀) = 1 := by
      have hPiinv_v : Valued.v (quatNrd piU.inv) = WithZero.exp 1 := by
        have h1 : Valued.v (quatNrd piU.inv) * Valued.v (quatNrd piU.val) = 1 := by
          rw [← Valued.v.map_mul, ← map_mul, piU.inv_val, map_one, map_one]
        change Valued.v (quatNrd piU.inv) * Valued.v (quatNrd varpiD) = 1 at h1
        rw [hPi_val] at h1
        calc Valued.v (quatNrd piU.inv) = Valued.v (quatNrd piU.inv) * (WithZero.exp (-1) * WithZero.exp 1) := by
              rw [← WithZero.exp_add]; simp
          _ = (Valued.v (quatNrd piU.inv) * WithZero.exp (-1)) * WithZero.exp 1 := by rw [mul_assoc]
          _ = WithZero.exp 1 := by rw [h1, one_mul]
      rw [map_mul, Valued.v.map_mul, map_pow, Valued.v.map_pow, hPiinv_v, ← ht,
        show (t : WithZero (Multiplicative ℤ)) = WithZero.exp (Multiplicative.toAdd t) from rfl,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one, ← WithZero.exp_add, hr_eq]
      simp
    let u₀S : S := ⟨u₀, hu₀_nrd.le⟩
    have hu₀_nz : red u₀S ≠ 0 := by
      intro h0
      change QuotientAddGroup.mk u₀S = 0 at h0
      rw [QuotientAddGroup.eq_zero_iff] at h0
      change Valued.v (quatNrd u₀) < 1 at h0
      exact (ne_of_lt h0) hu₀_nrd
    have hred_rel := div_conj_pi_residue_conj_rel D v₀ hram piU hconj_mem
      (fun y => hσ_id (red y)) z r u₀ hu₀_nrd.le hδ_mem rfl
    dsimp only at hred_rel
    have htr_mem : quatTrd z.1 ∈ R := New.mem_LocInt.mpr (quatNrd_le_one_imp_quatTrd_le_one D v₀ hram z.2)
    have htrS : algebraMap K (D.atFinPlace v₀) (quatTrd z.1) ∈ S := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1)) = quatTrd z.1 ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (quatTrd z.1) = ⟨quatTrd z.1, 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le htr_mem
    let tr_S : S := ⟨algebraMap K (D.atFinPlace v₀) (quatTrd z.1), htrS⟩
    have hred_tr : red tr_S = ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) :=
      (resToDivResRingHom_residue D v₀ hram ⟨quatTrd z.1, htr_mem⟩ htrS).symm
    have hnrd_mem : quatNrd z.1 ∈ R := New.mem_LocInt.mpr z.2
    have hnrS : algebraMap K (D.atFinPlace v₀) (quatNrd z.1) ∈ S := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (quatNrd z.1))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (quatNrd z.1)) = quatNrd z.1 ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (quatNrd z.1) = ⟨quatNrd z.1, 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le hnrd_mem
    have hred_z_quad : (u : k_D) ^ 2 - ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) * (u : k_D) +
        ι (IsLocalRing.residue R ⟨quatNrd z.1, hnrd_mem⟩) = 0 := by
      have hz_eq := quat_sq_sub_trd_add_nrd D v₀ z.1
      have hS_eq : z ^ 2 - tr_S * z + ⟨algebraMap K (D.atFinPlace v₀) (quatNrd z.1), hnrS⟩ = 0 :=
        Subtype.ext hz_eq
      have h1 := congrArg red hS_eq
      rw [map_add, map_sub, map_pow, map_mul, map_zero, hred_tr] at h1
      change red z = (u : k_D) at hz
      have hred_nr : red ⟨algebraMap K (D.atFinPlace v₀) (quatNrd z.1), hnrS⟩ =
          ι (IsLocalRing.residue R ⟨quatNrd z.1, hnrd_mem⟩) :=
        (resToDivResRingHom_residue D v₀ hram ⟨quatNrd z.1, hnrd_mem⟩ hnrS).symm
      rw [hz, hred_nr] at h1
      exact h1
    have htr_eq_q : ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) = (u : k_D) + (u : k_D) ^ v₀.q := by
      have hq_sum_k : (u : k_D) + (u : k_D) ^ v₀.q ∈ Set.range ι := by
        refine hfix_mem_k _ ?_
        have h_char : CharP k (ringChar k) := ringChar.charP k
        have h_charD : CharP k_D (ringChar k) := RingHom.charP_iff_charP ι (ringChar k) |>.mp h_char
        have _ : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
        obtain ⟨n, _, hn⟩ := FiniteField.card k (ringChar k)
        have hq_e : v₀.q = (ringChar k) ^ (n : ℕ) := by
          rw [← New.card_ResField v₀, Nat.card_eq_fintype_card, hn]
        rw [hq_e, add_pow_char_pow, ← hq_e, ← pow_mul, ← sq, hpow_q2, add_comm]
      have hq_prod_k : (u : k_D) * (u : k_D) ^ v₀.q ∈ Set.range ι :=
        hfix_mem_k _ (by rw [mul_pow, ← pow_mul, ← sq, hpow_q2, mul_comm])
      obtain ⟨tc, htc⟩ := hq_sum_k
      obtain ⟨dc, hdc⟩ := hq_prod_k
      have hlin : (ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) - ι tc) * (u : k_D) =
          ι (IsLocalRing.residue R ⟨quatNrd z.1, hnrd_mem⟩) - ι dc := by
        have hq2 : (u : k_D) ^ 2 - ι tc * (u : k_D) + ι dc = 0 := by rw [htc, hdc]; ring
        linear_combination hq2 - hred_z_quad
      by_contra hne
      apply hu_nmem
      have hne' : IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩ - tc ≠ 0 := fun h0 =>
        hne (by rw [← htc, ← sub_eq_zero, ← map_sub, h0, map_zero])
      have hne'_D : ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩ - tc) ≠ 0 :=
        fun h0 => hne' (ι.injective (by simpa using h0))
      refine ⟨(IsLocalRing.residue R ⟨quatNrd z.1, hnrd_mem⟩ - dc) /
          (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩ - tc), ?_⟩
      apply mul_right_cancel₀ hne'_D
      rw [← map_mul, div_mul_cancel₀ _ hne', map_sub, map_sub, mul_comm, hlin]
    change red z = (u : k_D) at hz
    change red z * red u₀S + red u₀S * red z - ι (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) * red u₀S = 0 at hred_rel
    rw [hz, htr_eq_q] at hred_rel
    have hprod0 : ((u : k_D) - (u : k_D) ^ v₀.q) * red u₀S = 0 := by
      linear_combination hred_rel
    rcases mul_eq_zero.mp hprod0 with hu_eq | hu0
    · exact hu_nmem (hfix_mem_k (u : k_D) (sub_eq_zero.mp hu_eq).symm)
    · exact hu₀_nz hu0
  · exact hσ_frob (red x)

end DivMaxOrder

section DivTestFn

end DivTestFn

end Lib.HilbertGalois.LCO
