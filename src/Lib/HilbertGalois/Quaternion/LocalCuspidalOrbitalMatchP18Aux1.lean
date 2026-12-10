module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP17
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
lemma div_conj_pi_residue_fix_mem_k (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (w : DivResField D v₀ hram)
    (hw : w ^ v₀.q = w) :
    w ∈ Set.range (resToDivResRingHom D v₀ hram) := by
  classical
  let k := New.ResField v₀
  let k_D := DivResField D v₀ hram
  obtain ⟨_, _, hfin_kD, _⟩ := exists_div_uniformizer_and_res_field D v₀ hram
  have _ : Fintype k_D := Fintype.ofFinite k_D
  obtain ⟨_, _⟩ := instDivResField_nontrivial_domain D v₀ hram
  let _ : DivisionRing k_D := Fintype.divisionRingOfIsDomain k_D
  let _ : Field k_D := Finite.divisionRing_to_field k_D
  let ι : k →+* k_D := resToDivResRingHom D v₀ hram
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have hpow_q_k (c : k) : ι c ^ v₀.q = ι c := by
    rw [← map_pow]; congr 1
    have := FiniteField.pow_card c
    rwa [← Nat.card_eq_fintype_card, New.card_ResField v₀] at this
  let roots : Finset k_D := Finset.univ.filter (fun z : k_D => z ^ v₀.q = z)
  have hsub_roots : Finset.image ι Finset.univ ⊆ roots := fun z hz => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpow_q_k c⟩
  have hroots_card : roots.card ≤ v₀.q := by
    let P : Polynomial k_D := Polynomial.X ^ v₀.q - Polynomial.X
    have hP_ne : P ≠ 0 := fun h0 => by
      have hdeg : P.natDegree = v₀.q := by
        have hq1 : 1 < v₀.q := v₀.one_lt_q
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq1]
      rw [h0, Polynomial.natDegree_zero] at hdeg
      exact absurd hdeg.symm (by have := v₀.one_lt_q; omega)
    exact (Finset.card_le_card fun z hz => by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        (Finset.mem_filter.mp hz).2, sub_self]).trans ((Multiset.toFinset_card_le _).trans (by
      refine (Polynomial.card_roots' P).trans ?_
      have hq1 : 1 < v₀.q := v₀.one_lt_q
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hq1]))
  have himg_card : (Finset.image ι Finset.univ).card = v₀.q := by
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, New.card_ResField v₀]
  have hmem : w ∈ Finset.image ι Finset.univ := by
    rw [Finset.eq_of_subset_of_card_le hsub_roots (by rw [himg_card]; exact hroots_card)]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp hmem
  exact ⟨c, hc⟩

omit [NumberField.IsTotallyReal F] in
lemma div_conj_pi_residue_ncomm (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) {varpiD : D.atFinPlace v₀}
    (hPi_val : Valued.v (quatNrd varpiD) = WithZero.exp (-1))
    (u : (DivResField D v₀ hram)ˣ)
    (hu : ∀ x : (DivResField D v₀ hram)ˣ, x ∈ Subgroup.zpowers u)
    (z : divMaxOrderSubring D v₀ hram)
    (hz : divResQuotRingHom D v₀ hram z = (u : DivResField D v₀ hram)) :
    (u : DivResField D v₀ hram) ∉ Set.range (resToDivResRingHom D v₀ hram) ∧
      varpiD * z.1 ≠ z.1 * varpiD := by
  classical
  let K := New.LocField v₀
  let R := New.LocInt v₀
  let k := New.ResField v₀
  let S := divMaxOrderSubring D v₀ hram
  let k_D := DivResField D v₀ hram
  let red := divResQuotRingHom D v₀ hram
  obtain ⟨_, _, hfin_kD, hcard_kD⟩ := exists_div_uniformizer_and_res_field D v₀ hram
  have _ : Fintype k_D := Fintype.ofFinite k_D
  obtain ⟨_, _⟩ := instDivResField_nontrivial_domain D v₀ hram
  let _ : DivisionRing k_D := Fintype.divisionRingOfIsDomain k_D
  let _ : Field k_D := Finite.divisionRing_to_field k_D
  let ι : k →+* k_D := resToDivResRingHom D v₀ hram
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have hu_nmem : (u : k_D) ∉ Set.range ι := by
    intro hmem
    have hsub : Nat.card k_D ≤ v₀.q := by
      let surj : k → k_D := fun c => ι c
      have hsurj : Function.Surjective surj := by
        intro w
        by_cases hw0 : w = 0
        · exact ⟨0, by simp [surj, hw0]⟩
        · let uw : k_Dˣ := Units.mk0 w hw0
          obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hu uw)
          obtain ⟨c, hc⟩ := hmem
          obtain ⟨m, hm⟩ : ∃ m : ℕ, u ^ m = uw := by
            let d := orderOf u
            have hd_pos : 0 < d := orderOf_pos u
            let r := (n % (d : ℤ)).toNat
            have hr_eq : (r : ℤ) = n % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg n (by omega))
            refine ⟨r, ?_⟩
            rw [← zpow_natCast u r, hr_eq, zpow_mod_orderOf, hn]
          refine ⟨c ^ m, ?_⟩
          have hw_eq : w = (u : k_D) ^ m := (congrArg Units.val hm).symm
          simp [surj, hw_eq, hc]
      calc Nat.card k_D ≤ Nat.card k := Nat.card_le_card_of_surjective surj hsurj
        _ = v₀.q := New.card_ResField v₀
    rw [hcard_kD] at hsub
    have hq : 1 < v₀.q := v₀.one_lt_q
    nlinarith
  have hz_nmem_K : ∀ a b : K, varpiD ≠ algebraMap K (D.atFinPlace v₀) a +
      algebraMap K (D.atFinPlace v₀) b * z.1 := by
    rintro a b hPi_eq
    have h_pair_ne : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h0
      rw [h0.1, h0.2, map_zero, zero_mul, add_zero] at hPi_eq
      rw [hPi_eq, map_zero, map_zero] at hPi_val
      exact absurd hPi_val WithZero.exp_ne_zero.symm
    let c : K := if Valued.v a ≤ Valued.v b then b else a
    have hc0 : c ≠ 0 := by
      dsimp only [c]; split_ifs with hle
      · rcases h_pair_ne with ha0 | hb0
        · intro hb0; rw [hb0, map_zero, nonpos_iff_eq_zero, Valued.v.zero_iff] at hle; exact ha0 hle
        · exact hb0
      · exact fun ha0 => (not_le_of_gt (lt_of_not_ge hle)) (by rw [ha0, map_zero]; exact zero_le)
    let a' : R := ⟨a / c, New.mem_LocInt.mpr (by
      rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (mt Valued.v.zero_iff.mp hc0))]
      dsimp only [c]; split_ifs with hle <;> [exact hle; exact le_rfl])⟩
    let b' : R := ⟨b / c, New.mem_LocInt.mpr (by
      rw [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (mt Valued.v.zero_iff.mp hc0))]
      dsimp only [c]; split_ifs with hle <;> [exact le_rfl; exact (not_le.mp hle).le])⟩
    have hunit_one : Valued.v (a' : K) = 1 ∨ Valued.v (b' : K) = 1 := by
      dsimp only [a', b', c]; split_ifs with hle
      · right
        have hb_nz : b ≠ 0 := by
          intro hb0
          rw [hb0, map_zero, nonpos_iff_eq_zero, Valued.v.zero_iff] at hle
          rcases h_pair_ne with h | h <;> [exact h hle; exact h hb0]
        rw [div_self hb_nz, map_one]
      · left
        have ha_nz : a ≠ 0 := by
          intro ha0; apply hle; rw [ha0, map_zero]; exact zero_le
        rw [div_self ha_nz, map_one]
    have haS : algebraMap K (D.atFinPlace v₀) (a' : K) ∈ S := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (a' : K))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (a' : K)) = (a' : K) ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (a' : K) = ⟨(a' : K), 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp a'.property)
    have hbS : algebraMap K (D.atFinPlace v₀) (b' : K) ∈ S := by
      change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (b' : K))) ≤ 1
      rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (b' : K)) = (b' : K) ^ 2 by
        rw [show algebraMap K (D.atFinPlace v₀) (b' : K) = ⟨(b' : K), 0, 0, 0⟩ from rfl]
        simp [quatNrd, sq], map_pow]
      exact pow_le_one₀ zero_le (New.mem_LocInt.mp b'.property)
    let w : S := ⟨algebraMap K (D.atFinPlace v₀) (a' : K) +
        algebraMap K (D.atFinPlace v₀) (b' : K) * z.1, S.add_mem haS (S.mul_mem hbS z.2)⟩
    have hw_eq : c • w.1 = varpiD := by
      dsimp only [w]
      rw [Algebra.smul_def, mul_add, ← mul_assoc, ← map_mul, ← map_mul]
      have ha_c : c * (a' : K) = a := mul_div_cancel₀ a hc0
      have hb_c : c * (b' : K) = b := mul_div_cancel₀ b hc0
      rw [ha_c, hb_c, hPi_eq]
    have hw_nrd_ne1 : Valued.v (quatNrd w.1) ≠ 1 := by
      have hnrd : quatNrd varpiD = c ^ 2 * quatNrd w.1 := by
        rw [← hw_eq, Algebra.smul_def, map_mul,
          show quatNrd (algebraMap K (D.atFinPlace v₀) c) = c ^ 2 by
            rw [show algebraMap K (D.atFinPlace v₀) c = ⟨c, 0, 0, 0⟩ from rfl]; simp [quatNrd, sq]]
      rw [hnrd, map_mul, map_pow] at hPi_val
      intro h1
      rw [h1, mul_one] at hPi_val
      obtain ⟨t, ht⟩ := WithZero.ne_zero_iff_exists.mp (Valued.v.ne_zero_iff.mpr hc0)
      rw [← ht, ← WithZero.coe_pow] at hPi_val
      change WithZero.exp (Multiplicative.toAdd (t ^ 2)) = WithZero.exp (-1) at hPi_val
      rw [WithZero.exp_inj, toAdd_pow, nsmul_eq_mul] at hPi_val
      omega
    have hw_red0 : red w = 0 := QuotientAddGroup.eq_zero_iff w |>.mpr
      (lt_of_le_of_ne w.2 hw_nrd_ne1)
    have hw_red_eq : red w = ι (IsLocalRing.residue R a') + ι (IsLocalRing.residue R b') * (u : k_D) := by
      have ha_eq := resToDivResRingHom_residue D v₀ hram a' haS
      have hb_eq := resToDivResRingHom_residue D v₀ hram b' hbS
      change red z = (u : k_D) at hz
      rw [ha_eq, hb_eq, ← hz, ← map_mul, ← map_add]
      congr 1
    rw [hw_red0] at hw_red_eq
    rcases hunit_one with ha1 | hb1
    · have hba : IsLocalRing.residue R b' ≠ 0 := by
        intro hb0
        rw [hb0, map_zero, zero_mul, add_zero] at hw_red_eq
        have ha0 : IsLocalRing.residue R a' = 0 := ι.injective (by simpa using hw_red_eq.symm)
        rw [locInt_residue_eq_zero_iff] at ha0
        exact (ne_of_lt ha0) ha1
      have hba_D : ι (IsLocalRing.residue R b') ≠ 0 := fun h0 => hba (ι.injective (by simpa using h0))
      refine hu_nmem ⟨-(IsLocalRing.residue R a' / IsLocalRing.residue R b'), ?_⟩
      apply mul_left_cancel₀ hba_D
      rw [map_neg, mul_neg, ← map_mul, mul_div_cancel₀ _ hba]
      linear_combination -hw_red_eq.symm
    · have hba : IsLocalRing.residue R b' ≠ 0 := by
        intro hb0
        rw [locInt_residue_eq_zero_iff] at hb0
        exact (ne_of_lt hb0) hb1
      have hba_D : ι (IsLocalRing.residue R b') ≠ 0 := fun h0 => hba (ι.injective (by simpa using h0))
      refine hu_nmem ⟨-(IsLocalRing.residue R a' / IsLocalRing.residue R b'), ?_⟩
      apply mul_left_cancel₀ hba_D
      rw [map_neg, mul_neg, ← map_mul, mul_div_cancel₀ _ hba]
      linear_combination -hw_red_eq.symm
  have hz_ncomm : varpiD * z.1 ≠ z.1 * varpiD := by
    intro hcomm
    have hz_im : z.1.imI ≠ 0 ∨ z.1.imJ ≠ 0 ∨ z.1.imK ≠ 0 := by
      by_contra! h0
      apply hu_nmem
      have hz_eq : z.1 = algebraMap K (D.atFinPlace v₀) z.1.re :=
        QuaternionAlgebra.ext rfl h0.1 h0.2.1 h0.2.2
      have hz_re_mem : z.1.re ∈ R := New.mem_LocInt.mpr (by
        have hz_v := z.2
        change Valued.v (quatNrd z.1) ≤ 1 at hz_v
        rw [hz_eq, show quatNrd (algebraMap K (D.atFinPlace v₀) z.1.re) = z.1.re ^ 2 by
          rw [show algebraMap K (D.atFinPlace v₀) z.1.re = ⟨z.1.re, 0, 0, 0⟩ from rfl]
          simp [quatNrd, sq], map_pow] at hz_v
        by_contra! hgt
        have hgt2 : 1 < Valued.v z.1.re ^ 2 := by rw [sq]; exact one_lt_mul_of_lt_of_le hgt hgt.le
        exact (not_le_of_gt hgt2) hz_v)
      have hreS : algebraMap K (D.atFinPlace v₀) z.1.re ∈ S := hz_eq ▸ z.2
      refine ⟨IsLocalRing.residue R ⟨z.1.re, hz_re_mem⟩, ?_⟩
      change red z = (u : k_D) at hz
      rw [← hz, resToDivResRingHom_residue D v₀ hram ⟨z.1.re, hz_re_mem⟩ hreS]
      congr 1; exact Subtype.ext hz_eq.symm
    have ha' : (algebraMap F K D.a : K) ≠ 0 := (map_ne_zero _).mpr D.ha
    have hb' : (algebraMap F K D.b : K) ≠ 0 := (map_ne_zero _).mpr D.hb
    have hp_mk : varpiD = ⟨varpiD.re, varpiD.imI, varpiD.imJ, varpiD.imK⟩ := rfl
    have hz_mk : z.1 = ⟨z.1.re, z.1.imI, z.1.imJ, z.1.imK⟩ := rfl
    have hcomm1 : varpiD.imJ * z.1.imK = varpiD.imK * z.1.imJ := by
      have h1 := congrArg QuaternionAlgebra.imI hcomm
      conv at h1 => lhs; rw [hp_mk, hz_mk, QuaternionAlgebra.mk_mul_mk]
      conv at h1 => rhs; rw [hz_mk, hp_mk, QuaternionAlgebra.mk_mul_mk]
      dsimp only at h1
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) hb')
      linear_combination -h1
    have hcomm2 : varpiD.imI * z.1.imK = varpiD.imK * z.1.imI := by
      have h1 := congrArg QuaternionAlgebra.imJ hcomm
      conv at h1 => lhs; rw [hp_mk, hz_mk, QuaternionAlgebra.mk_mul_mk]
      conv at h1 => rhs; rw [hz_mk, hp_mk, QuaternionAlgebra.mk_mul_mk]
      dsimp only at h1
      apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : K) ≠ 0) ha')
      linear_combination h1
    have hcomm3 : varpiD.imI * z.1.imJ = varpiD.imJ * z.1.imI := by
      have h1 := congrArg QuaternionAlgebra.imK hcomm
      conv at h1 => lhs; rw [hp_mk, hz_mk, QuaternionAlgebra.mk_mul_mk]
      conv at h1 => rhs; rw [hz_mk, hp_mk, QuaternionAlgebra.mk_mul_mk]
      dsimp only at h1
      apply mul_left_cancel₀ (two_ne_zero : (2 : K) ≠ 0)
      linear_combination h1
    have halg (s : K) : algebraMap K (D.atFinPlace v₀) s = ⟨s, 0, 0, 0⟩ := rfl
    rcases hz_im with hi | hj | hk
    · let c := varpiD.imI / z.1.imI
      apply hz_nmem_K (varpiD.re - c * z.1.re) c
      rw [halg, halg, hz_mk, QuaternionAlgebra.mk_mul_mk]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp [c]
      · ring
      · field_simp [hi]; ring
      · field_simp [hi]; linear_combination -hcomm3
      · field_simp [hi]; linear_combination -hcomm2
    · let c := varpiD.imJ / z.1.imJ
      apply hz_nmem_K (varpiD.re - c * z.1.re) c
      rw [halg, halg, hz_mk, QuaternionAlgebra.mk_mul_mk]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp [c]
      · ring
      · field_simp [hj]; linear_combination hcomm3
      · field_simp [hj]; ring
      · field_simp [hj]; linear_combination -hcomm1
    · let c := varpiD.imK / z.1.imK
      apply hz_nmem_K (varpiD.re - c * z.1.re) c
      rw [halg, halg, hz_mk, QuaternionAlgebra.mk_mul_mk]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> dsimp [c]
      · ring
      · field_simp [hk]; linear_combination hcomm2
      · field_simp [hk]; linear_combination hcomm1
      · field_simp [hk]; ring
  exact ⟨hu_nmem, hz_ncomm⟩

end DivMaxOrder

end Lib.HilbertGalois.LCO
