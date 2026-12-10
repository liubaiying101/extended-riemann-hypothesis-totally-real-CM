module

public import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Algebra.Group.Units
import TauCeti.Analysis.Normed.Ring.Ultra

/-!
# Compact local unit sphere and rank-2 `ℤ × ℤ` lattice finiteness helpers

Provides `locInt_units_isCompact` and `finite_zz_quot_rank2` for `FinSplitDiag`.
-/

@[expose] public section
noncomputable section

open IsDedekindDomain NumberField
open scoped Classical

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F]

lemma locInt_units_isCompact (v₀ : New.FinPlace F) :
    IsCompact {u : (New.LocField v₀)ˣ | Valued.v u.1 = 1} := by
  have hLocInt_cpt : IsCompact (New.LocInt v₀ : Set (New.LocField v₀)) :=
    isCompact_iff_compactSpace.mpr (New.compactSpace_LocInt v₀)
  have heq : {u : (New.LocField v₀)ˣ | Valued.v u.1 = 1} =
      Units.embedProduct (New.LocField v₀) ⁻¹'
        ((New.LocInt v₀ : Set (New.LocField v₀)) ×ˢ
          (MulOpposite.op '' (New.LocInt v₀ : Set (New.LocField v₀)))) := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_image,
      Units.embedProduct_apply, MulOpposite.op_inj, exists_eq_right, SetLike.mem_coe, New.mem_LocInt]
    constructor
    · intro hv; exact ⟨hv.le, by rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]⟩
    · rintro ⟨h1, h2⟩
      rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
      refine le_antisymm h1 (not_lt.mp fun hlt ↦ ((mul_le_of_le_one_right zero_le h2).trans_lt hlt).ne
        (mul_inv_cancel₀ (Valued.v.ne_zero_iff.mpr u.ne_zero)))
  rw [heq]
  exact Units.isClosedEmbedding_embedProduct.isCompact_preimage
    (hLocInt_cpt.prod (hLocInt_cpt.image MulOpposite.continuous_op))

lemma finite_zz_quot_rank2 (e₀ e₁ e₂ : ℤ) (he₀ : e₀ ≠ 0) (he12 : e₁ ≠ e₂)
    (H : AddSubgroup (ℤ × ℤ)) (h1 : (e₀, e₀) ∈ H) (h2 : (e₁, e₂) ∈ H) :
    Finite ((ℤ × ℤ) ⧸ H) := by
  let d : ℤ := e₀ * (e₂ - e₁)
  have hd_ne : d ≠ 0 := mul_ne_zero he₀ (sub_ne_zero.mpr he12.symm)
  let N : ℕ := Int.natAbs d
  have hN_pos : 0 < N := Int.natAbs_pos.mpr hd_ne
  have hd_mem_x : (d, (0 : ℤ)) ∈ H := by
    have heq : (d, (0 : ℤ)) = e₂ • (e₀, e₀) + (-e₀) • (e₁, e₂) := by
      ext <;> simp [d] <;> ring
    rw [heq]; exact H.add_mem (H.zsmul_mem h1 e₂) (H.zsmul_mem h2 (-e₀))
  have hd_mem_y : ((0 : ℤ), d) ∈ H := by
    have heq : ((0 : ℤ), d) = (-e₁) • (e₀, e₀) + e₀ • (e₁, e₂) := by
      ext <;> simp [d] <;> ring
    rw [heq]; exact H.add_mem (H.zsmul_mem h1 (-e₁)) (H.zsmul_mem h2 e₀)
  let f : Fin N × Fin N → (ℤ × ℤ) ⧸ H :=
    fun p ↦ QuotientAddGroup.mk ((p.1 : ℤ), (p.2 : ℤ))
  refine Finite.of_surjective f fun q ↦ ?_
  induction q using Quotient.inductionOn' with | h xy =>
  let qx := xy.1 / (N : ℤ); let rx := xy.1 % (N : ℤ)
  let qy := xy.2 / (N : ℤ); let ry := xy.2 % (N : ℤ)
  have hrx0 : 0 ≤ rx := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN_pos.ne')
  have hrxN : rx < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN_pos)
  have hry0 : 0 ≤ ry := Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hN_pos.ne')
  have hryN : ry < N := Int.emod_lt_of_pos _ (by exact_mod_cast hN_pos)
  refine ⟨(⟨rx.toNat, by omega⟩, ⟨ry.toNat, by omega⟩), QuotientAddGroup.eq.mpr ?_⟩
  dsimp [f]
  simp only [Int.toNat_of_nonneg hrx0, Int.toNat_of_nonneg hry0]
  have h_eq : ((-rx, -ry) + xy : ℤ × ℤ) =
      (qx * Int.sign d) • (d, (0 : ℤ)) + (qy * Int.sign d) • ((0 : ℤ), d) := by
    have hdN : d * Int.sign d = (N : ℤ) := by
      cases hd : d with
      | ofNat n =>
        rcases n with _ | k
        · exact absurd hd hd_ne
        · dsimp [N]; rw [hd]
          change Int.ofNat (k + 1) * 1 = ((Int.ofNat (k + 1)).natAbs : ℤ)
          rw [mul_one]; rfl
      | negSucc a =>
        dsimp [N]; rw [hd, mul_neg_one]; rfl
    have hx_div : (N : ℤ) * qx + rx = xy.1 := Int.mul_ediv_add_emod xy.1 N
    have hy_div : (N : ℤ) * qy + ry = xy.2 := Int.mul_ediv_add_emod xy.2 N
    ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      rw [zsmul_eq_mul, zsmul_eq_mul]
      calc -rx + xy.1 = (N : ℤ) * qx := by linarith
        _ = (d * Int.sign d) * qx := by rw [hdN]
        _ = qx * Int.sign d * d + qy * Int.sign d * 0 := by ring
    · simp only [Prod.snd_add, Prod.smul_snd]
      rw [zsmul_eq_mul, zsmul_eq_mul]
      calc -ry + xy.2 = (N : ℤ) * qy := by linarith
        _ = (d * Int.sign d) * qy := by rw [hdN]
        _ = qx * Int.sign d * 0 + qy * Int.sign d * d := by ring
  change (-rx, -ry) + xy ∈ H
  rw [h_eq]
  exact H.add_mem (H.zsmul_mem hd_mem_x _) (H.zsmul_mem hd_mem_y _)

end Lib.HilbertGalois.SJL
