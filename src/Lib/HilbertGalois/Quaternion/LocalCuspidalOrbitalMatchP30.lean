module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP29
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP03
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP04
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP13
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical ComplexConjugate Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.LCO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
section EllMatch

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_not_k (v₀ : New.FinPlace F)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (hdeg : Module.finrank (New.ResField v₀) K₂ = 2)
    (θ : K₂ˣ →* ℂˣ)
    {t d : New.LocField v₀} (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (M_bd : ℕ)
    [∀ m : ℕ, Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ m)]
    (h_mem_iff : ∀ (m : ℕ) (y : New.LocInt v₀),
      (aMat v₀ (m : ℤ) y.1)⁻¹ *
        Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t]
          (by rw [Matrix.det_fin_two]; simpa using hd_ne) *
        aMat v₀ (m : ℤ) y.1 ∈ New.localIntGL (Fin 2) v₀ ↔
        Valued.v (y.1 ^ 2 + t * y.1 + d) ≤ WithZero.exp (-(m : ℤ)))
    (hrep_indep : ∀ (m : ℕ) (r₁ r₂ : New.LocInt v₀),
      (QuotientAddGroup.mk r₁ : New.LocInt v₀ ⧸ locIntPowIdeal v₀ m) = QuotientAddGroup.mk r₂ →
      localGL2Depth0TestFn v₀ K₂ θ
        ((aMat v₀ (m : ℤ) (r₁ : New.LocField v₀))⁻¹ *
          Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t]
            (by rw [Matrix.det_fin_two]; simpa using hd_ne) *
          aMat v₀ (m : ℤ) (r₁ : New.LocField v₀)) =
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (m : ℤ) (r₂ : New.LocField v₀))⁻¹ *
            Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t]
              (by rw [Matrix.det_fin_two]; simpa using hd_ne) *
            aMat v₀ (m : ℤ) (r₂ : New.LocField v₀)))
    (x_K2 : K₂ˣ) (tR : New.LocInt v₀) (dR : (New.LocInt v₀)ˣ)
    (htR : tR.1 = t) (hdR : dR.1.1 = d)
    (h_quad_x : x_K2.1 ^ 2 -
      algebraMap (New.ResField v₀) K₂ (IsLocalRing.residue (New.LocInt v₀) tR) * x_K2.1 +
      algebraMap (New.ResField v₀) K₂ (IsLocalRing.residue (New.LocInt v₀) dR.1) = 0)
    (hx_k : x_K2.1 ∉ Set.range (algebraMap (New.ResField v₀) K₂)) :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    (∑ m ∈ Finset.range (M_bd + 1),
        ∑ q : R ⧸ locIntPowIdeal v₀ m,
          localGL2Depth0TestFn v₀ K₂ θ
            ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
      -(((θ x_K2)⁻¹ : ℂ) + ((θ (x_K2 ^ v₀.q))⁻¹ : ℂ)) := by
  intro K R C
  let k := New.ResField v₀
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Module.Finite k K₂ := Module.finite_of_finrank_pos (by rw [hdeg]; norm_num)
  have _ : Finite K₂ := Module.finite_of_finite k
  have _ : Finite K₂ˣ := inferInstance
  let t_res : k := IsLocalRing.residue R tR
  let d_res : k := IsLocalRing.residue R dR.1
  have hx_pow_ne : x_K2.1 ^ v₀.q ≠ x_K2.1 := fun h =>
    hx_k ((k2_mem_range_iff_pow_q v₀ K₂ hdeg x_K2.1).mp h)
  have hQ_eq1 (c : R) : Valued.v (c.1 ^ 2 + t * c.1 + d) = 1 := by
    refine le_antisymm ?_ ?_
    · refine (Valuation.map_add _ _ _).trans (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) hd_val.le)
      · rw [map_pow]; exact pow_le_one₀ zero_le (New.mem_LocInt.mp c.2)
      · rw [map_mul]; exact mul_le_one' ht_le (New.mem_LocInt.mp c.2)
    · by_contra! hlt
      have h0 : IsLocalRing.residue R ⟨c.1 ^ 2 + t * c.1 + d, New.mem_LocInt.mpr hlt.le⟩ = 0 :=
        (locInt_residue_eq_zero_iff v₀ _).mpr hlt
      have heq : (⟨c.1 ^ 2 + t * c.1 + d, New.mem_LocInt.mpr hlt.le⟩ : R) = c ^ 2 + tR * c + dR.1 := by
        apply Subtype.ext; simp [htR, hdR]
      rw [heq, map_add, map_add, map_pow, map_mul] at h0
      have h0_K2 := congrArg (algebraMap k K₂) h0
      rw [map_zero, map_add, map_add, map_pow, map_mul] at h0_K2
      let rc : K₂ := algebraMap k K₂ (IsLocalRing.residue R c)
      have hfac : (x_K2.1 + rc) * (x_K2.1 - (algebraMap k K₂ t_res + rc)) = 0 := by
        linear_combination h_quad_x - h0_K2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hx_k ⟨-(IsLocalRing.residue R c), by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left h1).symm⟩
      · exact hx_k ⟨t_res + IsLocalRing.residue R c, by
          rw [map_add]; exact (sub_eq_zero.mp h2).symm⟩
  have hm_pos0 (m : ℕ) (hm : 0 < m) :
      ∑ q : R ⧸ locIntPowIdeal v₀ m,
        localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K)) = 0 := by
    refine Finset.sum_eq_zero fun q _ => ?_
    by_contra hnz
    have hle := (h_mem_iff m q.out).mp (localGL2Depth0TestFn_supp v₀ θ _ hnz)
    rw [hQ_eq1] at hle
    exact (not_le_of_gt (WithZero.exp_lt_exp.mpr (by omega))) hle
  have hsplit_0 :
      (∑ m ∈ Finset.range (M_bd + 1),
          ∑ q : R ⧸ locIntPowIdeal v₀ m,
            localGL2Depth0TestFn v₀ K₂ θ
              ((aMat v₀ (m : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (m : ℤ) (q.out : K))) =
        ∑ q : R ⧸ locIntPowIdeal v₀ 0,
          localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (0 : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (0 : ℤ) (q.out : K)) := by
    rw [Finset.sum_range_succ']
    have hrest : (∑ x ∈ Finset.range M_bd,
        ∑ q : R ⧸ locIntPowIdeal v₀ (x + 1),
          localGL2Depth0TestFn v₀ K₂ θ
            ((aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))⁻¹ * C * aMat v₀ ((x + 1 : ℕ) : ℤ) (q.out : K))) = 0 :=
      Finset.sum_eq_zero fun x _ => hm_pos0 (x + 1) (Nat.succ_pos x)
    rw [hrest, zero_add, Nat.cast_zero]
  rw [hsplit_0]
  have hI0 : locIntPowIdeal v₀ 0 = ⊤ := eq_top_iff.mpr fun r _ => New.mem_LocInt.mp r.2
  have : Subsingleton (R ⧸ locIntPowIdeal v₀ 0) := by
    rw [hI0]; exact QuotientAddGroup.subsingleton_quotient_top
  have h1 : (∑ q : R ⧸ locIntPowIdeal v₀ 0,
        localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (0 : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (0 : ℤ) (q.out : K))) =
      localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (0 : ℤ) ((0 : R) : K))⁻¹ * C * aMat v₀ (0 : ℤ) ((0 : R) : K)) := by
    rw [Fintype.sum_eq_single (0 : R ⧸ locIntPowIdeal v₀ 0) (fun q hq => absurd (Subsingleton.elim q 0) hq)]
    exact hrep_indep 0 _ 0 (QuotientAddGroup.out_eq' 0)
  rw [h1]
  have hQ0 : Valued.v ((0 : R).1 ^ 2 + t * (0 : R).1 + d) ≤ WithZero.exp (-((0 : ℕ) : ℤ)) := by
    change Valued.v (0 ^ 2 + t * 0 + d) ≤ 1; simpa using hd_val.le
  obtain ⟨M, h00, _, _, h11, hdet, heval⟩ := ell_eval_mat_R v₀ θ ht_le hd_val hd_ne 0 0 hQ0
  simp only [Nat.cast_zero] at heval
  rw [heval]
  let M_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) M
  have hcp_bar : ((M_bar : Matrix (Fin 2) (Fin 2) k).charpoly).map (algebraMap k K₂) =
      (Polynomial.X - Polynomial.C x_K2.1) * (Polynomial.X - Polynomial.C (x_K2.1 ^ v₀.q)) := by
    have htr_m : (M_bar : Matrix (Fin 2) (Fin 2) k).trace = t_res := by
      rw [Matrix.trace, Fin.sum_univ_two]
      change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 0 0) +
          IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 1 1) = t_res
      rw [← map_add]
      have hsum : (M : Matrix (Fin 2) (Fin 2) R) 0 0 + (M : Matrix (Fin 2) (Fin 2) R) 1 1 = tR :=
        Subtype.ext (by
          rw [Subring.coe_add, h00, Subring.coe_neg, ZeroMemClass.coe_zero, neg_zero, h11,
            ZeroMemClass.coe_zero, zero_add, zero_add, htR])
      rw [hsum]
    have hdet_m : (M_bar : Matrix (Fin 2) (Fin 2) k).det = d_res := by
      rw [← GeneralLinearGroup.val_det_apply]
      change IsLocalRing.residue R M.det.1 = d_res
      have hd_eq : M.det.1 = dR.1 := Subtype.ext (by rw [hdet, hdR])
      rw [hd_eq]
    have hxq_root : (x_K2.1 ^ v₀.q) ^ 2 - algebraMap k K₂ t_res * (x_K2.1 ^ v₀.q) + algebraMap k K₂ d_res = 0 := by
      obtain ⟨p, hchar_k, n, hp_prime, hcard_p⟩ := FiniteField.card' (K := k)
      have : Fact p.Prime := ⟨hp_prime⟩
      have hchar_K2 : CharP K₂ p := charP_of_injective_ringHom (algebraMap k K₂).injective p
      have hq_eq : v₀.q = p ^ (n : ℕ) := by
        rw [← hcard_p, ← Nat.card_eq_fintype_card]; exact (New.card_ResField v₀).symm
      have hres_q (c : k) : (algebraMap k K₂ c) ^ v₀.q = algebraMap k K₂ c := by
        rw [← map_pow, res_pow_q]
      have hp_pow := congrArg (· ^ v₀.q) h_quad_x
      rw [hq_eq, add_pow_char_pow, ← hq_eq, show (x_K2.1 ^ 2 - algebraMap k K₂ t_res * x_K2.1) =
          x_K2.1 ^ 2 + (-algebraMap k K₂ t_res * x_K2.1) by ring] at hp_pow
      rw [hq_eq, add_pow_char_pow, ← hq_eq, mul_pow, ← pow_mul, mul_comm 2 v₀.q, pow_mul,
        show (-algebraMap k K₂ t_res) ^ v₀.q = -algebraMap k K₂ t_res by
          rw [← map_neg, hres_q, map_neg], hres_q, zero_pow (by have := v₀.one_lt_q; omega)] at hp_pow
      linear_combination hp_pow
    have h_tr_k2 : algebraMap k K₂ t_res = x_K2.1 + x_K2.1 ^ v₀.q := by
      have hdiff : (x_K2.1 - x_K2.1 ^ v₀.q) * (x_K2.1 + x_K2.1 ^ v₀.q - algebraMap k K₂ t_res) = 0 := by
        linear_combination h_quad_x - hxq_root
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hx_pow_ne.symm))).symm
    have h_det_k2 : algebraMap k K₂ d_res = x_K2.1 * x_K2.1 ^ v₀.q := by
      linear_combination h_quad_x + x_K2.1 * h_tr_k2
    rw [Matrix.charpoly_fin_two, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, Polynomial.map_C,
      htr_m, hdet_m, h_tr_k2, h_det_k2]
    simp only [map_add, map_mul]
    ring
  change starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ M_bar) = -(((θ x_K2)⁻¹ : ℂ) + ((θ (x_K2 ^ v₀.q))⁻¹ : ℂ))
  rw [depth0CuspidalChar_elliptic v₀ K₂ hdeg θ hx_pow_ne hcp_bar, map_neg, map_add,
    finite_hom_conj_eq_inv θ x_K2, finite_hom_conj_eq_inv θ (x_K2 ^ v₀.q)]

end EllMatch

end Lib.HilbertGalois.LCO
