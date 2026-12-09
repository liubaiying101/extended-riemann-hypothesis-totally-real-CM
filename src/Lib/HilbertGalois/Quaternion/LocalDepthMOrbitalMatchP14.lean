module

public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP09
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP14Aux1
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP12
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma exists_bD_lift (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    {c₀ : New.ResField v₀} (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (c₀_int : New.LocInt v₀) (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀_int = c₀) :
    ∃ (b_D : maxLocalOrder D v₀ hram) (πD : maxLocalOrder D v₀ hram),
      quatTrd b_D.1 = 1 ∧
      quatNrd b_D.1 = (c₀_int : New.LocField v₀) ∧
      b_D.1 ^ 2 - b_D.1 + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (c₀_int : New.LocField v₀) = 0 ∧
      Valued.v (quatNrd πD.1) = WithZero.exp (-1 : ℤ) ∧
      πD.1 * b_D.1 = (1 - b_D.1) * πD.1 := by
  let K := New.LocField v₀
  let ϖ : K := New.uniformizer v₀
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite _
  let _ : Field (ResDiv D v₀ hram) := littleWedderburn (ResDiv D v₀ hram)
  let _ : Fintype (ResDiv D v₀ hram) := Fintype.ofFinite _
  let _ : Algebra (New.ResField v₀) (ResDiv D v₀ hram) := (resFieldToResDiv D v₀ hram).toAlgebra
  let C : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) (c₀_int : K)
  obtain ⟨b_val, hfb_eq0⟩ := exists_bD_root D v₀ hram hc₀ c₀_int hc₀_res
  have hb_notin : ∀ r : K, b_val ≠ algebraMap K (D.atFinPlace v₀) r := by
    intro r hr
    have hpoly : r ^ 2 - r + (c₀_int : K) = 0 := by
      have h0 := hfb_eq0
      change b_val ^ 2 - b_val + C = 0 at h0
      dsimp [C] at h0
      rw [hr, ← map_pow, ← map_sub, ← map_add] at h0
      exact (RingHom.injective (algebraMap K (D.atFinPlace v₀))) (h0.trans (map_zero _).symm)
    have hr_le : Valued.v r ≤ 1 := by
      by_contra! hgt
      have hlt1 : Valued.v (r - (c₀_int : K)) < Valued.v (r ^ 2) := by
        have h1 : Valued.v (r - (c₀_int : K)) ≤ max (Valued.v r) 1 :=
          (Valuation.map_sub _ _ _).trans (max_le (le_max_left _ _)
            ((New.mem_LocInt.mp c₀_int.property).trans (le_max_right _ _)))
        have h2 : max (Valued.v r) 1 = Valued.v r := max_eq_left hgt.le
        have h3 : Valued.v r < Valued.v r * Valued.v r := by
          simpa using mul_lt_mul_of_pos_left hgt (lt_trans zero_lt_one hgt)
        rw [map_pow, sq]
        exact lt_of_le_of_lt (h1.trans_eq h2) h3
      have heq : r ^ 2 = r - (c₀_int : K) := by linear_combination hpoly
      exact hlt1.ne (congrArg Valued.v heq.symm)
    let r_int : New.LocInt v₀ := ⟨r, New.mem_LocInt.mpr hr_le⟩
    have hres0 : (IsLocalRing.residue (New.LocInt v₀) r_int) ^ 2 -
        IsLocalRing.residue (New.LocInt v₀) r_int + c₀ = 0 := by
      rw [← hc₀_res, ← map_pow, ← map_sub, ← map_add]
      have hz : r_int ^ 2 - r_int + c₀_int = 0 := Subtype.ext hpoly
      rw [hz, map_zero]
    exact hc₀ _ hres0
  have htrd_b : quatTrd b_val = 1 := by
    have hchar := quat_charpoly_eval b_val
    have hsub : algebraMap K (D.atFinPlace v₀) (quatTrd b_val - 1) * b_val =
        algebraMap K (D.atFinPlace v₀) (quatNrd b_val - (c₀_int : K)) := by
      rw [map_sub, map_sub, map_one]
      have hf' : b_val ^ 2 - b_val + C = 0 := hfb_eq0
      calc (algebraMap K (D.atFinPlace v₀) (quatTrd b_val) - 1) * b_val
          = (b_val ^ 2 - b_val + C) -
              (b_val ^ 2 - algebraMap K (D.atFinPlace v₀) (quatTrd b_val) * b_val +
                algebraMap K (D.atFinPlace v₀) (quatNrd b_val)) +
              (algebraMap K (D.atFinPlace v₀) (quatNrd b_val) - C) := by noncomm_ring
        _ = 0 - 0 + (algebraMap K (D.atFinPlace v₀) (quatNrd b_val) - C) := by rw [hf', hchar]
        _ = algebraMap K (D.atFinPlace v₀) (quatNrd b_val) - C := by simp
    by_contra hne
    have hne0 : quatTrd b_val - 1 ≠ 0 := sub_ne_zero.mpr hne
    have heq : b_val = algebraMap K (D.atFinPlace v₀) ((quatNrd b_val - (c₀_int : K)) / (quatTrd b_val - 1)) := by
      calc b_val = algebraMap K (D.atFinPlace v₀) (quatTrd b_val - 1)⁻¹ *
            (algebraMap K (D.atFinPlace v₀) (quatTrd b_val - 1) * b_val) := by
              rw [← mul_assoc, ← (algebraMap K (D.atFinPlace v₀)).map_mul, inv_mul_cancel₀ hne0, map_one, one_mul]
        _ = algebraMap K (D.atFinPlace v₀) ((quatNrd b_val - (c₀_int : K)) / (quatTrd b_val - 1)) := by
            rw [hsub, div_eq_inv_mul, (algebraMap K (D.atFinPlace v₀)).map_mul]
    exact hb_notin _ heq
  have hnrd_b : quatNrd b_val = (c₀_int : K) := by
    have hchar := quat_charpoly_eval b_val
    rw [htrd_b, map_one, one_mul] at hchar
    have hf' : b_val ^ 2 - b_val + C = 0 := hfb_eq0
    have heq0 : algebraMap K (D.atFinPlace v₀) (quatNrd b_val - (c₀_int : K)) = 0 := by
      rw [map_sub]
      calc algebraMap K (D.atFinPlace v₀) (quatNrd b_val) - C
          = (b_val ^ 2 - b_val + algebraMap K (D.atFinPlace v₀) (quatNrd b_val)) -
              (b_val ^ 2 - b_val + C) := by noncomm_ring
        _ = 0 := by rw [hchar, hf', sub_self]
    exact sub_eq_zero.mp ((RingHom.injective (algebraMap K (D.atFinPlace v₀)))
      (heq0.trans (map_zero _).symm))
  have hb_mem : b_val ∈ maxLocalOrder D v₀ hram := by
    change Valued.v (quatNrd b_val) ≤ 1
    rw [hnrd_b]
    exact New.mem_LocInt.mp c₀_int.property
  let b_D : maxLocalOrder D v₀ hram := ⟨b_val, hb_mem⟩
  let i₀ : D.atFinPlace v₀ := ⟨0, 1, 0, 0⟩
  let j₀ : D.atFinPlace v₀ := ⟨0, 0, 1, 0⟩
  obtain ⟨w, hw⟩ : ∃ w : D.atFinPlace v₀, b_val * w - w * b_val ≠ 0 := by
    by_contra! hall
    have hi := hall i₀
    have hj := hall j₀
    have himJ : b_val.imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hi
      simp [i₀] at h
      have hmul : (2 : K) * b_val.imJ = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left two_ne_zero
    have himK : b_val.imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hi
      simp [i₀] at h
      have ha : algebraMap F K D.a ≠ 0 := (map_ne_zero _).mpr D.ha
      have hmul : 2 * algebraMap F K D.a * b_val.imK = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero ha)
    have himI : b_val.imI = 0 := by
      have h := congrArg QuaternionAlgebra.imK hj
      simp [j₀] at h
      exact h
    have hr_eq : algebraMap K (D.atFinPlace v₀) b_val.re = ⟨b_val.re, 0, 0, 0⟩ := rfl
    exact hb_notin b_val.re (hr_eq ▸ QuaternionAlgebra.ext rfl himI himJ himK)
  let j : D.atFinPlace v₀ := b_val * w - w * b_val
  have hjb : b_val * j + j * b_val = j := by
    have hb2 : b_val ^ 2 = b_val - C := by
      calc b_val ^ 2 = b_val ^ 2 - b_val + C + (b_val - C) := by noncomm_ring
        _ = b_val - C := by rw [show b_val ^ 2 - b_val + C = 0 from hfb_eq0, zero_add]
    have hCw : C * w = w * C := Algebra.commutes _ _
    dsimp [j]
    calc b_val * (b_val * w - w * b_val) + (b_val * w - w * b_val) * b_val
        = b_val ^ 2 * w - w * b_val ^ 2 := by noncomm_ring
      _ = (b_val - C) * w - w * (b_val - C) := by rw [hb2]
      _ = b_val * w - w * b_val := by rw [sub_mul, mul_sub, hCw]; abel
  have hj_rel : j * b_val = (1 - b_val) * j := by
    calc j * b_val = j - b_val * j := eq_sub_of_add_eq' hjb
      _ = (1 - b_val) * j := by noncomm_ring
  have hj_nrd0 : Valued.v (quatNrd j) ≠ 0 :=
    Valued.v.zero_iff.not.mpr (quatNrd_ne_zero_of_ne_zero D v₀ hram hw)
  obtain ⟨kj, hkj⟩ := WithZero.ne_zero_iff_exists.mp hj_nrd0
  let kz : ℤ := Multiplicative.toAdd kj
  have hkj_exp : Valued.v (quatNrd j) = WithZero.exp kz := hkj.symm
  have hkz_odd : kz % 2 ≠ 0 := by
    intro heven
    let q : ℤ := kz / 2
    have h2q : 2 * q = kz := by omega
    let j' : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) (ϖ ^ q) * j
    have hj'_nrd : Valued.v (quatNrd j') = 1 := by
      dsimp [j']
      rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, v_varpi_zpow, hkj_exp]
      rw [← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
      exact congrArg WithZero.exp (by omega)
    have hj'_mem : j' ∈ maxLocalOrder D v₀ hram := hj'_nrd.le
    have hj'_ne0 : (QuotientAddGroup.mk ⟨j', hj'_mem⟩ : ResDiv D v₀ hram) ≠ 0 := by
      intro h0
      rw [qag_eq_zero_iff] at h0
      change Valued.v (quatNrd j') < 1 at h0
      rw [hj'_nrd] at h0
      exact lt_irrefl 1 h0
    have hj'_rel : j' * b_val = (1 - b_val) * j' := by
      dsimp [j']
      rw [mul_assoc, hj_rel, ← mul_assoc, Algebra.commutes _ (1 - b_val), mul_assoc]
    have hmk_rel : (QuotientAddGroup.mk ⟨j', hj'_mem⟩ : ResDiv D v₀ hram) * QuotientAddGroup.mk b_D =
        ((1 : ResDiv D v₀ hram) - QuotientAddGroup.mk b_D) *
          (QuotientAddGroup.mk ⟨j', hj'_mem⟩ : ResDiv D v₀ hram) := by
      change (QuotientAddGroup.mk (⟨j' * b_val, (maxLocalOrder D v₀ hram).mul_mem hj'_mem hb_mem⟩ :
            maxLocalOrder D v₀ hram) : ResDiv D v₀ hram) =
        QuotientAddGroup.mk (⟨(1 - b_val) * j',
          (maxLocalOrder D v₀ hram).mul_mem ((maxLocalOrder D v₀ hram).sub_mem
            (maxLocalOrder D v₀ hram).one_mem hb_mem) hj'_mem⟩ : maxLocalOrder D v₀ hram)
      congr 1; exact Subtype.ext hj'_rel
    have hcomm : (QuotientAddGroup.mk ⟨j', hj'_mem⟩ : ResDiv D v₀ hram) * QuotientAddGroup.mk b_D =
        QuotientAddGroup.mk b_D * (QuotientAddGroup.mk ⟨j', hj'_mem⟩ : ResDiv D v₀ hram) := mul_comm _ _
    rw [hcomm] at hmk_rel
    have hb_eq_neg : (QuotientAddGroup.mk b_D : ResDiv D v₀ hram) =
        (1 : ResDiv D v₀ hram) - QuotientAddGroup.mk b_D :=
      mul_right_cancel₀ hj'_ne0 hmk_rel
    have h2b : (2 : ResDiv D v₀ hram) * QuotientAddGroup.mk b_D = 1 := by linear_combination hb_eq_neg
    have hb_mk_eq : (QuotientAddGroup.mk b_D : ResDiv D v₀ hram) ^ 2 - QuotientAddGroup.mk b_D +
        resFieldToResDiv D v₀ hram c₀ = 0 := by
      have hev : (QuotientAddGroup.mk b_D : ResDiv D v₀ hram) ^ 2 - QuotientAddGroup.mk b_D +
          resFieldToResDiv D v₀ hram c₀ =
          QuotientAddGroup.mk ⟨b_val ^ 2 - b_val + C, by
            rw [hfb_eq0]; exact (maxLocalOrder D v₀ hram).zero_mem⟩ := by
        rw [← hc₀_res]; rfl
      rw [hev, show (⟨b_val ^ 2 - b_val + C, _⟩ : maxLocalOrder D v₀ hram) = 0 from
        Subtype.ext hfb_eq0, QuotientAddGroup.mk_zero]
    by_cases h2 : (2 : New.ResField v₀) = 0
    · have h2res : (2 : ResDiv D v₀ hram) = 0 := by
        calc (2 : ResDiv D v₀ hram) = resFieldToResDiv D v₀ hram 2 := (map_ofNat _ 2).symm
          _ = 0 := by rw [h2, map_zero]
      rw [h2res, zero_mul] at h2b
      exact zero_ne_one h2b
    · have hb_in : QuotientAddGroup.mk b_D = resFieldToResDiv D v₀ hram (1 / 2) := by
        have h2ne : resFieldToResDiv D v₀ hram 2 ≠ 0 := fun hz ↦
          h2 ((RingHom.injective (resFieldToResDiv D v₀ hram)) (hz.trans (map_zero _).symm))
        apply mul_left_cancel₀ h2ne
        rw [show resFieldToResDiv D v₀ hram 2 = (2 : ResDiv D v₀ hram) from map_ofNat _ 2,
          h2b, ← map_ofNat (resFieldToResDiv D v₀ hram) 2, ← map_mul, mul_div_cancel₀ _ h2, map_one]
      rw [hb_in, ← map_pow, ← map_sub, ← map_add] at hb_mk_eq
      exact hc₀ (1 / 2) ((RingHom.injective (resFieldToResDiv D v₀ hram)) (hb_mk_eq.trans (map_zero _).symm))
  let n : ℤ := (kz + 1) / 2
  have hn_eq : 2 * n = kz + 1 := by omega
  let π_val : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) (ϖ ^ n) * j
  have hπ_nrd : Valued.v (quatNrd π_val) = WithZero.exp (-1 : ℤ) := by
    dsimp [π_val]
    rw [map_mul, quatNrd_algebraMap, map_mul, map_pow, v_varpi_zpow, hkj_exp,
      ← WithZero.exp_nsmul, ← WithZero.exp_add, nsmul_eq_mul]
    congr 1; omega
  have hπ_mem : π_val ∈ maxLocalOrder D v₀ hram :=
    hπ_nrd.le.trans (WithZero.exp_le_exp.mpr (by omega))
  refine ⟨b_D, ⟨π_val, hπ_mem⟩, htrd_b, hnrd_b, hfb_eq0, hπ_nrd, ?_⟩
  dsimp [b_D, π_val]
  rw [mul_assoc, hj_rel, ← mul_assoc, Algebra.commutes _ (1 - b_val), mul_assoc]

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
