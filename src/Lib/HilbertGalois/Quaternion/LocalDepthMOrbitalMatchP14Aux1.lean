module

public import Lib.HilbertGalois.Interface.QuaternionDefs
public import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP13
import Lib.HilbertGalois.Quaternion.LocalDepthMOrbitalMatchP12
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LDM

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section DivAlgLocalOrder

omit [IsTotallyReal F] in
lemma exists_bD_root (D : QuatAlg F) (v₀ : New.FinPlace F)
    (hram : ¬ D.IsSplitAtFinPlace v₀) [Fintype (New.ResField v₀)]
    {c₀ : New.ResField v₀} (hc₀ : ∀ x : New.ResField v₀, x ^ 2 - x + c₀ ≠ 0)
    (c₀_int : New.LocInt v₀) (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀_int = c₀) :
    ∃ b_val : D.atFinPlace v₀,
      b_val ^ 2 - b_val + algebraMap (New.LocField v₀) (D.atFinPlace v₀) (c₀_int : New.LocField v₀) = 0 := by
  let K := New.LocField v₀
  let _ : Fintype (New.ResField v₀) := Fintype.ofFinite _
  let _ : Field (ResDiv D v₀ hram) := littleWedderburn (ResDiv D v₀ hram)
  let _ : Fintype (ResDiv D v₀ hram) := Fintype.ofFinite _
  let _ : Algebra (New.ResField v₀) (ResDiv D v₀ hram) := (resFieldToResDiv D v₀ hram).toAlgebra
  obtain ⟨_, _, hcard_div⟩ := exists_uniformizer_div D v₀ hram
  have hcard_eq : Fintype.card (ResDiv D v₀ hram) = Fintype.card (New.ResField v₀) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_div, New.card_ResField]
  obtain ⟨b_bar, hb_bar⟩ := obGL2_exists_root_in_quad hcard_eq hc₀
  change b_bar ^ 2 - b_bar + resFieldToResDiv D v₀ hram c₀ = 0 at hb_bar
  have hx₀_exists : ∃ x₀ : maxLocalOrder D v₀ hram, QuotientAddGroup.mk x₀ = b_bar :=
    ⟨Quotient.out b_bar, QuotientAddGroup.out_eq' b_bar⟩
  obtain ⟨x₀, hx₀⟩ := hx₀_exists
  let C : D.atFinPlace v₀ := algebraMap K (D.atFinPlace v₀) (c₀_int : K)
  let f (z : D.atFinPlace v₀) : D.atFinPlace v₀ := z ^ 2 - z + C
  let df (z : D.atFinPlace v₀) : D.atFinPlace v₀ := 2 * z - 1
  let S_b := {y : maxLocalOrder D v₀ hram // QuotientAddGroup.mk y = b_bar}
  have hf_mem (y : S_b) : f y.1.1 ∈ maxLocalOrder D v₀ hram := by
    have hC : C ∈ maxLocalOrder D v₀ hram := locIntToMaxOrder D v₀ hram c₀_int |>.2
    exact (maxLocalOrder D v₀ hram).add_mem
      ((maxLocalOrder D v₀ hram).sub_mem ((maxLocalOrder D v₀ hram).pow_mem y.1.2 2) y.1.2) hC
  have hmk_f (y : S_b) : (QuotientAddGroup.mk ⟨f y.1.1, hf_mem y⟩ : ResDiv D v₀ hram) = 0 := by
    have h1 : (QuotientAddGroup.mk ⟨f y.1.1, hf_mem y⟩ : ResDiv D v₀ hram) =
        (QuotientAddGroup.mk y.1) ^ 2 - QuotientAddGroup.mk y.1 + resFieldToResDiv D v₀ hram c₀ := by
      rw [← hc₀_res]; rfl
    rw [h1, y.2, hb_bar]
  have hdf_mem (y : S_b) : df y.1.1 ∈ maxLocalOrder D v₀ hram :=
    (maxLocalOrder D v₀ hram).sub_mem
      ((maxLocalOrder D v₀ hram).mul_mem (by
        change Valued.v (quatNrd (2 : D.atFinPlace v₀)) ≤ 1
        have heq2 : (2 : D.atFinPlace v₀) = algebraMap K (D.atFinPlace v₀) 2 :=
          (map_ofNat (algebraMap K (D.atFinPlace v₀)) 2).symm
        rw [heq2, quatNrd_algebraMap, map_pow]
        exact pow_le_one₀ zero_le (v_two_le_one v₀)) y.1.2)
      (maxLocalOrder D v₀ hram).one_mem
  have hdf_nrd (y : S_b) : Valued.v (quatNrd (df y.1.1)) = 1 := by
    have hne : (QuotientAddGroup.mk ⟨df y.1.1, hdf_mem y⟩ : ResDiv D v₀ hram) ≠ 0 := by
      have h2m : (QuotientAddGroup.mk ⟨df y.1.1, hdf_mem y⟩ : ResDiv D v₀ hram) =
          (2 : ResDiv D v₀ hram) * QuotientAddGroup.mk y.1 - 1 := by
        have hsub_eq : (⟨df y.1.1, hdf_mem y⟩ : maxLocalOrder D v₀ hram) = y.1 + y.1 - 1 :=
          Subtype.ext (by change 2 * y.1.1 - 1 = y.1.1 + y.1.1 - 1; rw [two_mul])
        rw [hsub_eq, QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add]
        change (QuotientAddGroup.mk y.1 + QuotientAddGroup.mk y.1 - 1 : ResDiv D v₀ hram) =
          (2 : ResDiv D v₀ hram) * QuotientAddGroup.mk y.1 - 1
        rw [two_mul]
      have hmk : (QuotientAddGroup.mk ⟨df y.1.1, hdf_mem y⟩ : ResDiv D v₀ hram) =
          resFieldToResDiv D v₀ hram 2 * b_bar - 1 := by
        rw [h2m, y.2, map_ofNat]
      rw [hmk]
      by_cases h2 : (2 : New.ResField v₀) = 0
      · have h2res : resFieldToResDiv D v₀ hram 2 = 0 := by rw [h2, map_zero]
        rw [h2res, zero_mul, zero_sub]
        exact neg_ne_zero.mpr one_ne_zero
      · intro h0
        have hb_eq : b_bar = resFieldToResDiv D v₀ hram (1 / 2) := by
          have h2ne : resFieldToResDiv D v₀ hram 2 ≠ 0 := fun hz ↦
            h2 ((RingHom.injective (resFieldToResDiv D v₀ hram)) (hz.trans (map_zero _).symm))
          apply mul_left_cancel₀ h2ne
          have heq1 : resFieldToResDiv D v₀ hram 2 * b_bar = 1 := sub_eq_zero.mp h0
          rw [heq1, ← map_mul, mul_div_cancel₀ _ h2, map_one]
        rw [hb_eq, ← map_pow, ← map_sub, ← map_add] at hb_bar
        exact hc₀ (1 / 2) ((RingHom.injective (resFieldToResDiv D v₀ hram)) (hb_bar.trans (map_zero _).symm))
    refine le_antisymm (hdf_mem y) ?_
    by_contra! hlt
    exact hne ((qag_eq_zero_iff (mDivAdd D v₀ hram) _).mpr hlt)
  have hstep (y : S_b) : ∃ y' : S_b,
      y'.1.1 = y.1.1 - f y.1.1 * quatInv (df y.1.1) ∧
      Valued.v (quatNrd (y'.1.1 - y.1.1)) = Valued.v (quatNrd (f y.1.1)) ∧
      Valued.v (quatNrd (f y'.1.1)) = Valued.v (quatNrd (f y.1.1)) ^ 2 := by
    have hdf_ne : df y.1.1 ≠ 0 := fun h0 ↦ by have h1 := hdf_nrd y; simp [h0] at h1
    let di : D.atFinPlace v₀ := quatInv (df y.1.1)
    have hdi_nrd : Valued.v (quatNrd di) = 1 := by
      have hm := congrArg (fun z ↦ Valued.v (quatNrd z)) (quat_inv_mul D v₀ hram hdf_ne)
      rw [map_mul, map_mul, hdf_nrd y, mul_one, map_one, map_one] at hm
      exact hm
    have hdi_mem : di ∈ maxLocalOrder D v₀ hram := hdi_nrd.le
    have hf_sub_mem : ⟨f y.1.1, hf_mem y⟩ ∈ mDivAdd D v₀ hram :=
      (qag_eq_zero_iff (mDivAdd D v₀ hram) _).mp (hmk_f y)
    have hmul_mem : f y.1.1 * di ∈ maxLocalOrder D v₀ hram :=
      (maxLocalOrder D v₀ hram).mul_mem (hf_mem y) hdi_mem
    have hy'_mem : y.1.1 - f y.1.1 * di ∈ maxLocalOrder D v₀ hram :=
      (maxLocalOrder D v₀ hram).sub_mem y.1.2 hmul_mem
    have hy'_mk : QuotientAddGroup.mk ⟨y.1.1 - f y.1.1 * di, hy'_mem⟩ = b_bar := by
      have hsub : (⟨y.1.1 - f y.1.1 * di, hy'_mem⟩ : maxLocalOrder D v₀ hram) =
          y.1 - ⟨f y.1.1 * di, hmul_mem⟩ := rfl
      have hm0 : (QuotientAddGroup.mk ⟨f y.1.1 * di, hmul_mem⟩ : ResDiv D v₀ hram) = 0 := by
        rw [qag_eq_zero_iff]
        change Valued.v (quatNrd (f y.1.1 * di)) < 1
        rw [map_mul, map_mul, hdi_nrd, mul_one]
        exact hf_sub_mem
      rw [hsub, QuotientAddGroup.mk_sub, hm0, sub_zero, y.2]
    refine ⟨⟨⟨y.1.1 - f y.1.1 * di, hy'_mem⟩, hy'_mk⟩, rfl, ?_, ?_⟩
    · have hsub : (y.1.1 - f y.1.1 * di) - y.1.1 = -(f y.1.1 * di) := by abel
      rw [hsub, quatNrd_neg, map_mul, map_mul, hdi_nrd, mul_one]
    · have hCy : C * y.1.1 = y.1.1 * C := Algebra.commutes _ _
      have hdfy : df y.1.1 * y.1.1 = y.1.1 * df y.1.1 := by dsimp [df]; noncomm_ring
      have hdiy : di * y.1.1 = y.1.1 * di := by
        have hc1 : algebraMap K (D.atFinPlace v₀) (quatTrd (df y.1.1)) * y.1.1 =
            y.1.1 * algebraMap K (D.atFinPlace v₀) (quatTrd (df y.1.1)) := Algebra.commutes _ _
        have hdi_eq : di = algebraMap K (D.atFinPlace v₀) (quatNrd (df y.1.1))⁻¹ *
            (algebraMap K (D.atFinPlace v₀) (quatTrd (df y.1.1)) - df y.1.1) :=
          quatInv_eq_sub_trd D v₀ (df y.1.1)
        have hd_comm : (algebraMap K (D.atFinPlace v₀) (quatTrd (df y.1.1)) - df y.1.1) * y.1.1 =
            y.1.1 * (algebraMap K (D.atFinPlace v₀) (quatTrd (df y.1.1)) - df y.1.1) := by
          rw [sub_mul, hc1, hdfy, ← mul_sub]
        have hc3 : algebraMap K (D.atFinPlace v₀) (quatNrd (df y.1.1))⁻¹ * y.1.1 =
            y.1.1 * algebraMap K (D.atFinPlace v₀) (quatNrd (df y.1.1))⁻¹ := Algebra.commutes _ _
        rw [hdi_eq, mul_assoc, hd_comm, ← mul_assoc, hc3, mul_assoc]
      have hfe : f y.1.1 * y.1.1 = y.1.1 * f y.1.1 := by
        dsimp [f]; rw [add_mul, sub_mul, mul_add, mul_sub, sq, mul_assoc, hCy]
      have hde : f y.1.1 * di = di * f y.1.1 := by
        have hCdi : C * di = di * C := Algebra.commutes _ _
        dsimp [f]
        calc (y.1.1 ^ 2 - y.1.1 + C) * di
            = y.1.1 * (y.1.1 * di) - y.1.1 * di + C * di := by noncomm_ring
          _ = y.1.1 * (di * y.1.1) - di * y.1.1 + di * C := by rw [hdiy, hCdi]
          _ = (di * y.1.1) * y.1.1 - di * y.1.1 + di * C := by rw [← mul_assoc, ← hdiy]
          _ = di * (y.1.1 ^ 2 - y.1.1 + C) := by noncomm_ring
      have heq : f (y.1.1 - f y.1.1 * di) = (f y.1.1) ^ 2 * di ^ 2 := by
        have h1 : (y.1.1 - f y.1.1 * di) ^ 2 - (y.1.1 - f y.1.1 * di) + C =
            (y.1.1 ^ 2 - y.1.1 + C) - f y.1.1 * df y.1.1 * di + f y.1.1 ^ 2 * di ^ 2 := by
          have hy_di : y.1.1 * (f y.1.1 * di) = f y.1.1 * (di * y.1.1) := by
            rw [← mul_assoc, ← hfe, mul_assoc, ← hdiy]
          have hmid : (f y.1.1 * di) * (f y.1.1 * di) = f y.1.1 ^ 2 * di ^ 2 := by
            calc (f y.1.1 * di) * (f y.1.1 * di)
                = f y.1.1 * ((di * f y.1.1) * di) := by noncomm_ring
              _ = f y.1.1 * ((f y.1.1 * di) * di) := by rw [hde]
              _ = f y.1.1 ^ 2 * di ^ 2 := by noncomm_ring
          have hdf_comm : f y.1.1 * df y.1.1 * di = f y.1.1 * (di * (2 * y.1.1 - 1)) := by
            calc f y.1.1 * df y.1.1 * di
                = f y.1.1 * (2 * (y.1.1 * di) - di) := by dsimp [df]; noncomm_ring
              _ = f y.1.1 * (2 * (di * y.1.1) - di) := by rw [← hdiy]
              _ = f y.1.1 * (di * (2 * y.1.1 - 1)) := by noncomm_ring
          rw [hdf_comm]
          calc (y.1.1 - f y.1.1 * di) ^ 2 - (y.1.1 - f y.1.1 * di) + C
              = y.1.1 ^ 2 - y.1.1 * (f y.1.1 * di) - (f y.1.1 * di) * y.1.1 +
                  (f y.1.1 * di) * (f y.1.1 * di) - y.1.1 + f y.1.1 * di + C := by noncomm_ring
            _ = (y.1.1 ^ 2 - y.1.1 + C) - f y.1.1 * (di * y.1.1) - f y.1.1 * (di * y.1.1) +
                  f y.1.1 * di + f y.1.1 ^ 2 * di ^ 2 := by
                rw [hy_di, mul_assoc, hmid]; noncomm_ring
            _ = (y.1.1 ^ 2 - y.1.1 + C) - f y.1.1 * (di * (2 * y.1.1 - 1)) + f y.1.1 ^ 2 * di ^ 2 := by
                noncomm_ring
        change f (y.1.1 - f y.1.1 * di) = f y.1.1 ^ 2 * di ^ 2
        dsimp [f] at h1 ⊢
        rw [h1, mul_assoc (f y.1.1), quat_mul_inv D v₀ hram hdf_ne, mul_one, sub_self, zero_add]
      rw [heq, map_mul, map_pow, map_pow, map_mul, map_pow, map_pow, hdi_nrd, one_pow, mul_one]
  choose step hstep_eq hstep_diff hstep_err using hstep
  let y : ℕ → S_b := Nat.rec ⟨x₀, hx₀⟩ fun _ acc ↦ step acc
  have hy_err (k : ℕ) : Valued.v (quatNrd (f (y k).1.1)) ≤ WithZero.exp (-(2 ^ k : ℤ)) := by
    induction k with
    | zero =>
      have h0 : ⟨f (y 0).1.1, hf_mem (y 0)⟩ ∈ mDivAdd D v₀ hram :=
        (qag_eq_zero_iff (mDivAdd D v₀ hram) _).mp (hmk_f (y 0))
      exact v_lt_one_iff_le_exp_neg_one v₀ |>.mp h0
    | succ k ih =>
      change Valued.v (quatNrd (f (step (y k)).1.1)) ≤ WithZero.exp (-(2 ^ (k + 1) : ℤ))
      rw [hstep_err (y k)]
      calc Valued.v (quatNrd (f (y k).1.1)) ^ 2
          ≤ (WithZero.exp (-(2 ^ k : ℤ))) ^ 2 := pow_le_pow_left₀ zero_le ih 2
        _ = WithZero.exp (-(2 ^ (k + 1) : ℤ)) := by
            rw [← WithZero.exp_nsmul, nsmul_eq_mul]
            congr 1; push_cast; ring
  have h2k_le_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
    induction k with
    | zero => simp
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · have hn1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by omega)
        calc 2 * (n + 1) = 2 * n + 2 := by omega
          _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih (by omega)
          _ = 2 ^ (n + 1) := by ring
  have hy_err2 (k : ℕ) : Valued.v (quatNrd (f (y k).1.1)) ≤ WithZero.exp (-((2 * k : ℕ) : ℤ)) :=
    (hy_err k).trans (WithZero.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast h2k_le_pow k)))
  obtain ⟨M, hM⟩ := maxLocalOrder_bdd D v₀ hram
  have hstep_coord (k : ℕ) (i : Fin 4) :
      Valued.v (quatCoord (y (k + 1)).1.1 i - quatCoord (y k).1.1 i) ≤ WithZero.exp ((M : ℤ) - k) := by
    rw [← quatCoord_sub_eq]
    refine v_quatCoord_of_nrd_le D v₀ hram hM ?_ i
    change Valued.v (quatNrd ((step (y k)).1.1 - (y k).1.1)) ≤ WithZero.exp (-((2 * k : ℕ) : ℤ))
    rw [hstep_diff (y k)]
    exact hy_err2 k
  have htail (N t : ℕ) (i : Fin 4) :
      Valued.v (quatCoord (y (N + t)).1.1 i - quatCoord (y N).1.1 i) ≤ WithZero.exp ((M : ℤ) - N) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [show N + (t + 1) = (N + t) + 1 by omega,
        ← sub_add_sub_cancel (quatCoord (y (N + t + 1)).1.1 i) (quatCoord (y (N + t)).1.1 i)
          (quatCoord (y N).1.1 i)]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      exact (hstep_coord (N + t) i).trans (WithZero.exp_le_exp.mpr (by omega))
  have hcauchy (i : Fin 4) : CauchySeq (fun k ↦ quatCoord (y k).1.1 i) := by
    rw [cauchySeq_iff]
    intro s hs
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_uniformity K _).mem_iff.mp hs
    obtain ⟨km, hkm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    let N : ℕ := M + (Multiplicative.toAdd km).natAbs + 1
    have hlt_γ : WithZero.exp ((M : ℤ) - N) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← hkm, WithZero.exp, WithZero.coe_lt_coe]
      change (M : ℤ) - (N : ℤ) < Multiplicative.toAdd km
      have := neg_abs_le (Multiplicative.toAdd km)
      rw [Int.abs_eq_natAbs] at this
      dsimp [N]; omega
    refine ⟨N, fun m hm a ha ↦ hγ ?_⟩
    change Valued.v.restrict (quatCoord (y a).1.1 i - quatCoord (y m).1.1 i) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding,
      ← sub_add_sub_cancel (quatCoord (y a).1.1 i) (quatCoord (y N).1.1 i) (quatCoord (y m).1.1 i)]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le ha; exact (htail N t i).trans_lt hlt_γ
    · rw [Valuation.map_sub_swap]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm; exact (htail N t i).trans_lt hlt_γ
  choose L hL using fun i ↦ cauchySeq_tendsto_of_complete (hcauchy i)
  let b_val : D.atFinPlace v₀ := ⟨L 0, L 1, L 2, L 3⟩
  have hb_coord (i : Fin 4) : quatCoord b_val i = L i := by fin_cases i <;> rfl
  let aF : K := algebraMap F K D.a
  let bF : K := algebraMap F K D.b
  let cK : K := (c₀_int : K)
  let polyCoord (i : Fin 4) (u0 u1 u2 u3 : K) : K :=
    match i with
    | 0 => (u0 * u0 + aF * u1 * u1 + bF * u2 * u2 - aF * bF * u3 * u3) - u0 + cK
    | 1 => (u0 * u1 + u1 * u0 - bF * u2 * u3 + bF * u3 * u2) - u1
    | 2 => (u0 * u2 + aF * u1 * u3 + u2 * u0 - aF * u3 * u1) - u2
    | 3 => (u0 * u3 + u1 * u2 - u2 * u1 + u3 * u0) - u3
  have hcoord_poly (z : D.atFinPlace v₀) (i : Fin 4) :
      quatCoord (f z) i = polyCoord i (quatCoord z 0) (quatCoord z 1) (quatCoord z 2) (quatCoord z 3) := by
    have hC_eq : C = (⟨cK, 0, 0, 0⟩ : D.atFinPlace v₀) := rfl
    fin_cases i <;> dsimp [f, polyCoord, quatCoord, aF, bF] <;> rw [hC_eq] <;>
      simp [sq] <;> ring
  have hpoly_cont (i : Fin 4) :
      Filter.Tendsto (fun k ↦ polyCoord i (quatCoord (y k).1.1 0) (quatCoord (y k).1.1 1)
          (quatCoord (y k).1.1 2) (quatCoord (y k).1.1 3))
        Filter.atTop (nhds (polyCoord i (L 0) (L 1) (L 2) (L 3))) := by
    fin_cases i
    · exact ((((((hL 0).mul (hL 0)).add (((tendsto_const_nhds.mul (hL 1)).mul (hL 1)))).add
        ((tendsto_const_nhds.mul (hL 2)).mul (hL 2))).sub
        (((tendsto_const_nhds.mul (hL 3)).mul (hL 3)))).sub (hL 0)).add tendsto_const_nhds
    · exact (((((hL 0).mul (hL 1)).add ((hL 1).mul (hL 0))).sub
        ((tendsto_const_nhds.mul (hL 2)).mul (hL 3))).add
        ((tendsto_const_nhds.mul (hL 3)).mul (hL 2))).sub (hL 1)
    · exact (((((hL 0).mul (hL 2)).add ((tendsto_const_nhds.mul (hL 1)).mul (hL 3))).add
        ((hL 2).mul (hL 0))).sub
        ((tendsto_const_nhds.mul (hL 3)).mul (hL 1))).sub (hL 2)
    · exact (((((hL 0).mul (hL 3)).add ((hL 1).mul (hL 2))).sub
        ((hL 2).mul (hL 1))).add ((hL 3).mul (hL 0))).sub (hL 3)
  have hf_zero_tend (i : Fin 4) :
      Filter.Tendsto (fun k ↦ quatCoord (f (y k).1.1) i) Filter.atTop (nhds 0) := by
    rw [(Valued.hasBasis_nhds_zero K _).tendsto_right_iff]
    intro γ _
    obtain ⟨km, hkm⟩ := WithZero.ne_zero_iff_exists.mp
      (by simp : (MonoidWithZeroHom.ValueGroup₀.embedding γ.val : WithZero (Multiplicative ℤ)) ≠ 0)
    let N : ℕ := M + (Multiplicative.toAdd km).natAbs + 1
    have hlt_γ : WithZero.exp ((M : ℤ) - N) < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := by
      rw [← hkm, WithZero.exp, WithZero.coe_lt_coe]
      change (M : ℤ) - (N : ℤ) < Multiplicative.toAdd km
      have := neg_abs_le (Multiplicative.toAdd km)
      rw [Int.abs_eq_natAbs] at this
      dsimp [N]; omega
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk ↦ ?_⟩
    change Valued.v.restrict (quatCoord (f (y k).1.1) i) < γ.val
    rw [Valuation.restrict_lt_iff_lt_embedding]
    calc Valued.v (quatCoord (f (y k).1.1) i)
        ≤ WithZero.exp ((M : ℤ) - k) := v_quatCoord_of_nrd_le D v₀ hram hM (hy_err2 k) i
      _ ≤ WithZero.exp ((M : ℤ) - N) := WithZero.exp_le_exp.mpr (by omega)
      _ < MonoidWithZeroHom.ValueGroup₀.embedding γ.val := hlt_γ
  have hfb_eq0 : f b_val = 0 := by
    have h0 : quatCoord (f b_val) 0 = 0 := by
      rw [hcoord_poly b_val 0, hb_coord 0, hb_coord 1, hb_coord 2, hb_coord 3]
      exact tendsto_nhds_unique (hpoly_cont 0)
        (by simpa only [← hcoord_poly _ 0] using hf_zero_tend 0)
    have h1 : quatCoord (f b_val) 1 = 0 := by
      rw [hcoord_poly b_val 1, hb_coord 0, hb_coord 1, hb_coord 2, hb_coord 3]
      exact tendsto_nhds_unique (hpoly_cont 1)
        (by simpa only [← hcoord_poly _ 1] using hf_zero_tend 1)
    have h2 : quatCoord (f b_val) 2 = 0 := by
      rw [hcoord_poly b_val 2, hb_coord 0, hb_coord 1, hb_coord 2, hb_coord 3]
      exact tendsto_nhds_unique (hpoly_cont 2)
        (by simpa only [← hcoord_poly _ 2] using hf_zero_tend 2)
    have h3 : quatCoord (f b_val) 3 = 0 := by
      rw [hcoord_poly b_val 3, hb_coord 0, hb_coord 1, hb_coord 2, hb_coord 3]
      exact tendsto_nhds_unique (hpoly_cont 3)
        (by simpa only [← hcoord_poly _ 3] using hf_zero_tend 3)
    exact QuaternionAlgebra.ext (by simpa [quatCoord] using h0) (by simpa [quatCoord] using h1)
      (by simpa [quatCoord] using h2) (by simpa [quatCoord] using h3)
  exact ⟨b_val, hfb_eq0⟩

end DivAlgLocalOrder

end Lib.HilbertGalois.LDM
