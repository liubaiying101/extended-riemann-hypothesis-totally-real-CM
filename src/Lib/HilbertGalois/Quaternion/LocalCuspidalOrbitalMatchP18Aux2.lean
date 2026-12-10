module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP17
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP18Aux1
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivMaxOrder

omit [NumberField.IsTotallyReal F] in
lemma div_conj_pi_residue_conj_rel (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) (piU : (D.atFinPlace v₀)ˣ)
    (hconj_mem : ∀ y : divMaxOrderSubring D v₀ hram,
      piU.inv * y.1 * piU.val ∈ divMaxOrderSubring D v₀ hram)
    (hconj_id : ∀ y : divMaxOrderSubring D v₀ hram,
      divResQuotRingHom D v₀ hram ⟨piU.inv * y.1 * piU.val, hconj_mem y⟩ =
        divResQuotRingHom D v₀ hram y)
    (z : divMaxOrderSubring D v₀ hram) (r : ℕ) (u₀ : D.atFinPlace v₀)
    (hu₀_mem : u₀ ∈ divMaxOrderSubring D v₀ hram)
    (hδ_mem : (⟨piU.inv * z.1 * piU.val - z.1,
      (divMaxOrderSubring D v₀ hram).sub_mem (hconj_mem z) z.2⟩ :
        divMaxOrderSubring D v₀ hram) ∈ maxIdealDiv D v₀ hram)
    (hu₀_def : u₀ = piU.inv ^ r * (piU.inv * z.1 * piU.val - z.1)) :
    let R := New.LocInt v₀
    let red := divResQuotRingHom D v₀ hram
    let htr_mem : quatTrd z.1 ∈ R := New.mem_LocInt.mpr (quatNrd_le_one_imp_quatTrd_le_one D v₀ hram z.2)
    red z * red ⟨u₀, hu₀_mem⟩ + red ⟨u₀, hu₀_mem⟩ * red z -
      resToDivResRingHom D v₀ hram (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) * red ⟨u₀, hu₀_mem⟩ = 0 := by
  intro R red htr_mem
  let K := New.LocField v₀
  let S := divMaxOrderSubring D v₀ hram
  let δ : D.atFinPlace v₀ := piU.inv * z.1 * piU.val - z.1
  let conjFn : S →+* S :=
    { toFun := fun y => ⟨piU.inv * y.1 * piU.val, hconj_mem y⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by
        change piU.inv * (a.1 * b.1) * piU.val = (piU.inv * a.1 * piU.val) * (piU.inv * b.1 * piU.val)
        simp only [mul_assoc, ← mul_assoc piU.val piU.inv, piU.val_inv, one_mul])
      map_zero' := Subtype.ext (by simp)
      map_add' := fun a b => Subtype.ext (by simp [mul_add, add_mul]) }
  have hpi_pow_iv (m : ℕ) : piU.inv ^ m * piU.val ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc piU.inv, piU.inv_val, one_mul, ih]
  have hpi_pow_vi (m : ℕ) : piU.val ^ m * piU.inv ^ m = 1 := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc piU.val, piU.val_inv, one_mul, ih]
  have hz_conj_eq : (piU.inv * z.1 * piU.val) ^ 2 -
      algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.inv * z.1 * piU.val) +
      algebraMap K (D.atFinPlace v₀) (quatNrd z.1) = 0 := by
    have hz_eq := quat_sq_sub_trd_add_nrd D v₀ z.1
    have hsq : (piU.inv * z.1 * piU.val) ^ 2 = piU.inv * (z.1 ^ 2) * piU.val := by
      rw [sq, sq]; simp only [mul_assoc, ← mul_assoc piU.val piU.inv, piU.val_inv, one_mul]
    have htr : algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.inv * z.1 * piU.val) =
        piU.inv * (algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * z.1) * piU.val := by
      rw [← mul_assoc (algebraMap K _ _), ← mul_assoc (algebraMap K _ _), Algebra.commutes,
        mul_assoc, mul_assoc]
      simp only [mul_assoc]
    have hnr : algebraMap K (D.atFinPlace v₀) (quatNrd z.1) =
        piU.inv * algebraMap K (D.atFinPlace v₀) (quatNrd z.1) * piU.val := by
      rw [← Algebra.commutes, mul_assoc, piU.inv_val, mul_one]
    calc (piU.inv * z.1 * piU.val) ^ 2 -
          algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.inv * z.1 * piU.val) +
          algebraMap K (D.atFinPlace v₀) (quatNrd z.1)
        = piU.inv * (z.1 ^ 2 - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * z.1 +
            algebraMap K (D.atFinPlace v₀) (quatNrd z.1)) * piU.val := by
          rw [hsq, htr]
          nth_rw 1 [hnr]
          noncomm_ring
      _ = piU.inv * 0 * piU.val := by rw [hz_eq]
      _ = 0 := by simp
  have hz_diff : z.1 * δ + δ * z.1 + δ * δ -
      algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * δ = 0 := by
    have hz0 := quat_sq_sub_trd_add_nrd D v₀ z.1
    have hsub' : piU.inv * z.1 * piU.val = z.1 + δ := by dsimp [δ]; abel
    rw [hsub', sq] at hz_conj_eq
    rw [sq] at hz0
    calc z.1 * δ + δ * z.1 + δ * δ - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * δ
        = ((z.1 + δ) * (z.1 + δ) - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (z.1 + δ) +
            algebraMap K (D.atFinPlace v₀) (quatNrd z.1)) -
          (z.1 * z.1 - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * z.1 +
            algebraMap K (D.atFinPlace v₀) (quatNrd z.1)) := by noncomm_ring
      _ = 0 - 0 := by rw [hz_conj_eq, hz0]
      _ = 0 := sub_zero 0
  have hδ_pow : δ = piU.val ^ r * u₀ := by
    rw [hu₀_def, ← mul_assoc, hpi_pow_vi r, one_mul]
  let conjr (m : ℕ) : S →+* S := Nat.rec (RingHom.id S) (fun _ f => conjFn.comp f) m
  have hconjr_val (m : ℕ) (y : S) : (conjr m y).1 = piU.inv ^ m * y.1 * piU.val ^ m := by
    induction m with
    | zero => simp [conjr]
    | succ m ih =>
      dsimp only [conjr, RingHom.comp_apply]
      change piU.inv * (conjr m y).1 * piU.val = _
      rw [ih, pow_succ', pow_succ]
      simp only [mul_assoc]
  have hconjr_id (m : ℕ) (y : S) : red (conjr m y) = red y := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change red ⟨piU.inv * (conjr m y).1 * piU.val, hconj_mem (conjr m y)⟩ = red y
      rw [hconj_id, ih]
  have htrS : algebraMap K (D.atFinPlace v₀) (quatTrd z.1) ∈ S := by
    change Valued.v (quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1))) ≤ 1
    rw [show quatNrd (algebraMap K (D.atFinPlace v₀) (quatTrd z.1)) = quatTrd z.1 ^ 2 by
      rw [show algebraMap K (D.atFinPlace v₀) (quatTrd z.1) = ⟨quatTrd z.1, 0, 0, 0⟩ from rfl]
      simp [quatNrd, sq], map_pow]
    exact pow_le_one₀ zero_le htr_mem
  let tr_S : S := ⟨algebraMap K (D.atFinPlace v₀) (quatTrd z.1), htrS⟩
  let u₀S : S := ⟨u₀, hu₀_mem⟩
  have hmul_rel : piU.inv ^ r * (z.1 * (piU.val ^ r * u₀) + (piU.val ^ r * u₀) * z.1 +
      (piU.val ^ r * u₀) * δ - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.val ^ r * u₀)) = 0 := by
    rw [← hδ_pow, hz_diff, mul_zero]
  have hrel_S : conjr r z * u₀S + u₀S * z + u₀S * ⟨δ, S.sub_mem (hconj_mem z) z.2⟩ - tr_S * u₀S = 0 := by
    apply Subtype.ext
    change (conjr r z).1 * u₀ + u₀ * z.1 + u₀ * δ - algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * u₀ = 0
    have hcomm_tr : piU.inv ^ r * algebraMap K (D.atFinPlace v₀) (quatTrd z.1) =
        algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * piU.inv ^ r := (Algebra.commutes _ _).symm
    have hleft : piU.inv ^ r * ((piU.val ^ r * u₀) * z.1) = u₀ * z.1 := by
      rw [← mul_assoc (piU.inv ^ r), ← mul_assoc (piU.inv ^ r), hpi_pow_iv r, one_mul]
    have hleft2 : piU.inv ^ r * ((piU.val ^ r * u₀) * δ) = u₀ * δ := by
      rw [← mul_assoc (piU.inv ^ r), ← mul_assoc (piU.inv ^ r), hpi_pow_iv r, one_mul]
    have hleft3 : piU.inv ^ r * (algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.val ^ r * u₀)) =
        algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * u₀ := by
      rw [← mul_assoc (piU.inv ^ r), hcomm_tr, mul_assoc, ← mul_assoc (piU.inv ^ r), hpi_pow_iv r, one_mul]
    have hrel_assoc : (piU.inv ^ r * z.1 * piU.val ^ r) * u₀ + u₀ * z.1 + u₀ * δ -
        algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * u₀ =
        piU.inv ^ r * (z.1 * (piU.val ^ r * u₀)) +
        piU.inv ^ r * ((piU.val ^ r * u₀) * z.1) +
        piU.inv ^ r * ((piU.val ^ r * u₀) * δ) -
        piU.inv ^ r * (algebraMap K (D.atFinPlace v₀) (quatTrd z.1) * (piU.val ^ r * u₀)) := by
      rw [hleft, hleft2, hleft3]
      simp only [mul_assoc]
    rw [hconjr_val r z, hrel_assoc, ← hmul_rel]
    noncomm_ring
  have hred_rel := congrArg red hrel_S
  rw [map_sub, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_zero,
    hconjr_id, show red ⟨δ, S.sub_mem (hconj_mem z) z.2⟩ = 0 from
      QuotientAddGroup.eq_zero_iff (⟨δ, S.sub_mem (hconj_mem z) z.2⟩ : S) |>.mpr hδ_mem,
    mul_zero, add_zero] at hred_rel
  have hred_tr : red tr_S = resToDivResRingHom D v₀ hram (IsLocalRing.residue R ⟨quatTrd z.1, htr_mem⟩) :=
    (resToDivResRingHom_residue D v₀ hram ⟨quatTrd z.1, htr_mem⟩ htrS).symm
  rwa [hred_tr] at hred_rel

end DivMaxOrder

end Lib.HilbertGalois.LCO
