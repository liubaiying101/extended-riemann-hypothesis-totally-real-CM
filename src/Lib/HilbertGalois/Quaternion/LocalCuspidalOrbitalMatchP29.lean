module

public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP20
public import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP28
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP01
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP02
import Lib.HilbertGalois.Quaternion.LocalCuspidalOrbitalMatchP12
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
lemma ell_eval_mat_R (v₀ : New.FinPlace F)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂]
    (θ : K₂ˣ →* ℂˣ)
    {t d : New.LocField v₀} (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (m : ℕ) (y : New.LocInt v₀)
    (hQ : Valued.v (y.1 ^ 2 + t * y.1 + d) ≤ WithZero.exp (-(m : ℤ))) :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let ϖ : K := New.uniformizer v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    ∃ M : GL (Fin 2) R,
      (M : Matrix (Fin 2) (Fin 2) R) 0 0 = -y ∧
      ((M : Matrix (Fin 2) (Fin 2) R) 0 1 : K) = -(ϖ ^ (-(m : ℤ)) * (y.1 ^ 2 + t * y.1 + d)) ∧
      ((M : Matrix (Fin 2) (Fin 2) R) 1 0 : K) = ϖ ^ (m : ℤ) ∧
      ((M : Matrix (Fin 2) (Fin 2) R) 1 1 : K) = y.1 + t ∧
      M.det.1.1 = d ∧
      localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (m : ℤ) (y : K))⁻¹ * C * aMat v₀ (m : ℤ) (y : K)) =
        starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ
          (Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) M)) := by
  intro K R ϖ C
  have hϖ_val : Valued.v ϖ = WithZero.exp (-1) := New.v_uniformizer v₀
  have hϖ_ne : ϖ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hϖ_val; exact absurd hϖ_val WithZero.exp_ne_zero.symm
  have hd_inv_val : Valued.v d⁻¹ = 1 := by rw [map_inv₀, hd_val, inv_one]
  let qy_v : K := -(ϖ ^ (-(m : ℤ)) * (y.1 ^ 2 + t * y.1 + d))
  have hqy_le : Valued.v qy_v ≤ 1 := by
    rw [Valuation.map_neg, map_mul, map_zpow₀, hϖ_val, withZero_exp_zpow,
      show -(m : ℤ) * -1 = (m : ℤ) from by ring]
    calc WithZero.exp (m : ℤ) * Valued.v (y.1 ^ 2 + t * y.1 + d)
        ≤ WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) := mul_le_mul_of_nonneg_left hQ zero_le
      _ = 1 := by rw [← WithZero.exp_add]; simp
  let dR : Rˣ := Units.mk ⟨d, New.mem_LocInt.mpr hd_val.le⟩ ⟨d⁻¹, New.mem_LocInt.mpr hd_inv_val.le⟩
    (Subtype.ext (mul_inv_cancel₀ hd_ne)) (Subtype.ext (inv_mul_cancel₀ hd_ne))
  let tR : R := ⟨t, New.mem_LocInt.mpr ht_le⟩
  let piM : R := ⟨ϖ ^ (m : ℤ), New.mem_LocInt.mpr (by
    rw [map_zpow₀, hϖ_val, withZero_exp_zpow]; exact WithZero.exp_le_exp.mpr (by omega))⟩
  let qyR : R := ⟨qy_v, New.mem_LocInt.mpr hqy_le⟩
  let Mmat : Matrix (Fin 2) (Fin 2) R := !![-y, qyR; piM, y + tR]
  let Minv : Matrix (Fin 2) (Fin 2) R := dR.inv • !![y + tR, -qyR; -piM, -y]
  have hM_pair := companion_conj_mat_inv_R R d hd_ne dR rfl tR y piM qyR (ϖ ^ (m : ℤ)) rfl
    (zpow_ne_zero (m : ℤ) hϖ_ne)
    (show qyR.1 = -((ϖ ^ (m : ℤ))⁻¹ * (y.1 ^ 2 + tR.1 * y.1 + d)) by
      change qy_v = -((ϖ ^ (m : ℤ))⁻¹ * (y.1 ^ 2 + t * y.1 + d))
      simp [qy_v, _root_.zpow_neg])
  let M : GL (Fin 2) R := ⟨Mmat, Minv, hM_pair.1, hM_pair.2⟩
  refine ⟨M, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change Mmat.det.1 = d
    rw [Matrix.det_fin_two]
    change -y.1 * (y.1 + t) - qy_v * ϖ ^ (m : ℤ) = d
    dsimp [qy_v]
    have hm_mul : ϖ ^ (-(m : ℤ)) * ϖ ^ (m : ℤ) = 1 := by
      rw [← zpow_add₀ hϖ_ne, neg_add_cancel, zpow_zero]
    calc -y.1 * (y.1 + t) - -(ϖ ^ (-(m : ℤ)) * (y.1 ^ 2 + t * y.1 + d)) * ϖ ^ (m : ℤ)
        = -y.1 * (y.1 + t) + (ϖ ^ (-(m : ℤ)) * ϖ ^ (m : ℤ)) * (y.1 ^ 2 + t * y.1 + d) := by ring
      _ = d := by rw [hm_mul]; ring
  · have hconj : ((aMat v₀ (m : ℤ) (y : K))⁻¹ * C * aMat v₀ (m : ℤ) (y : K)).1 =
        !![-y.1, qy_v; ϖ ^ (m : ℤ), y.1 + t] := by
      dsimp only [aMat]
      rw [upperMat_inv, _root_.Units.val_mul, _root_.Units.val_mul]
      refine Matrix.ext fun i j => ?_
      have hinv_n : ((New.uniformizer v₀ : K) ^ m)⁻¹ = ϖ ^ (-(m : ℤ)) := by
        rw [← zpow_natCast, _root_.zpow_neg]
      have hC_val : C.1 = !![0, -d; 1, t] := rfl
      rw [hC_val]
      fin_cases i <;> fin_cases j <;>
        simp [upperMat, Matrix.mul_apply, Fin.sum_univ_two]
      · have hne_n : (New.uniformizer v₀ : K) ^ m ≠ 0 := pow_ne_zero m hϖ_ne
        rw [mul_comm _ y.1, mul_assoc, inv_mul_cancel₀ hne_n, mul_one]
      · dsimp [qy_v]; rw [hinv_n]; ring
      · ring
    have hMeq : (aMat v₀ (m : ℤ) (y : K))⁻¹ * C * aMat v₀ (m : ℤ) (y : K) =
        Matrix.GeneralLinearGroup.map (algebraMap R K) M := by
      apply Units.ext; refine Matrix.ext fun i j => ?_
      rw [hconj]
      change !![-y.1, qy_v; ϖ ^ (m : ℤ), y.1 + t] i j = (Mmat i j : K)
      fin_cases i <;> fin_cases j <;> rfl
    rw [hMeq, localGL2Depth0TestFn_eval_int]

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_k_m0 (v₀ : New.FinPlace F)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂] [Finite K₂]
    (θ : K₂ˣ →* ℂˣ)
    {t d : New.LocField v₀} (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    [Fintype (New.LocInt v₀ ⧸ locIntPowIdeal v₀ 0)]
    (hrep_indep0 : ∀ r₁ r₂ : New.LocInt v₀,
      (QuotientAddGroup.mk r₁ : New.LocInt v₀ ⧸ locIntPowIdeal v₀ 0) = QuotientAddGroup.mk r₂ →
      localGL2Depth0TestFn v₀ K₂ θ
        ((aMat v₀ (0 : ℤ) (r₁ : New.LocField v₀))⁻¹ *
          Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t]
            (by rw [Matrix.det_fin_two]; simpa using hd_ne) *
          aMat v₀ (0 : ℤ) (r₁ : New.LocField v₀)) =
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (0 : ℤ) (r₂ : New.LocField v₀))⁻¹ *
            Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t]
              (by rw [Matrix.det_fin_two]; simpa using hd_ne) *
            aMat v₀ (0 : ℤ) (r₂ : New.LocField v₀)))
    (r_kU : (New.ResField v₀)ˣ)
    (ht_rk : IsLocalRing.residue (New.LocInt v₀) ⟨t, New.mem_LocInt.mpr ht_le⟩ = 2 * r_kU.1)
    (hd_rk : IsLocalRing.residue (New.LocInt v₀) ⟨d, New.mem_LocInt.mpr hd_val.le⟩ = r_kU.1 ^ 2) :
    let K := New.LocField v₀
    let R := New.LocInt v₀
    let k := New.ResField v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    (∑ q : R ⧸ locIntPowIdeal v₀ 0,
        localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (0 : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (0 : ℤ) (q.out : K))) =
      -((θ (Units.map (algebraMap k K₂).toMonoidHom r_kU))⁻¹ : ℂ) := by
  intro K R k C
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Fintype K₂ := Fintype.ofFinite K₂
  have _ : Finite K₂ˣ := inferInstance
  have hI0 : locIntPowIdeal v₀ 0 = ⊤ := eq_top_iff.mpr fun r _ => New.mem_LocInt.mp r.2
  have : Subsingleton (R ⧸ locIntPowIdeal v₀ 0) := by
    rw [hI0]; exact QuotientAddGroup.subsingleton_quotient_top
  have h1 : (∑ q : R ⧸ locIntPowIdeal v₀ 0,
        localGL2Depth0TestFn v₀ K₂ θ
          ((aMat v₀ (0 : ℤ) (q.out : K))⁻¹ * C * aMat v₀ (0 : ℤ) (q.out : K))) =
      localGL2Depth0TestFn v₀ K₂ θ
        ((aMat v₀ (0 : ℤ) ((0 : R) : K))⁻¹ * C * aMat v₀ (0 : ℤ) ((0 : R) : K)) := by
    rw [Fintype.sum_eq_single (0 : R ⧸ locIntPowIdeal v₀ 0) (fun q hq => absurd (Subsingleton.elim q 0) hq)]
    exact hrep_indep0 _ 0 (QuotientAddGroup.out_eq' 0)
  rw [h1]
  have hQ0 : Valued.v ((0 : R).1 ^ 2 + t * (0 : R).1 + d) ≤ WithZero.exp (-(0 : ℕ) : ℤ) := by
    change Valued.v (0 ^ 2 + t * 0 + d) ≤ 1; simpa using hd_val.le
  obtain ⟨M, h00, _, h10, h11, hdet, heval⟩ := ell_eval_mat_R v₀ θ ht_le hd_val hd_ne 0 0 hQ0
  simp only [Nat.cast_zero] at heval
  rw [heval]
  let M_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) M
  have h_not_sc : ¬ ∃ c : kˣ, M_bar = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
    rintro ⟨c, hc⟩
    have h10_eq := congrArg (fun X : GL (Fin 2) k => (X : Matrix (Fin 2) (Fin 2) k) 1 0) hc
    have h10_1 : (M_bar : Matrix (Fin 2) (Fin 2) k) 1 0 = 1 := by
      have hM10 : (M : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 :=
        Subtype.ext (by rw [h10, Nat.cast_zero, zpow_zero]; rfl)
      change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 1 0) = 1
      rw [hM10, map_one]
    have h10_0 : (Matrix.GeneralLinearGroup.scalar (Fin 2) c : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
      simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
    rw [h10_1, h10_0] at h10_eq
    exact one_ne_zero h10_eq
  have h_nilp : ((M_bar : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) r_kU.1) ^ 2 = 0 := by
    have hcp : (M_bar : Matrix (Fin 2) (Fin 2) k).charpoly = (Polynomial.X - Polynomial.C r_kU.1) ^ 2 := by
      have htr_m : (M_bar : Matrix (Fin 2) (Fin 2) k).trace = 2 * r_kU.1 := by
        rw [Matrix.trace, Fin.sum_univ_two]
        change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 0 0) +
            IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 1 1) = 2 * r_kU.1
        rw [← map_add]
        have hsum : (M : Matrix (Fin 2) (Fin 2) R) 0 0 + (M : Matrix (Fin 2) (Fin 2) R) 1 1 =
            ⟨t, New.mem_LocInt.mpr ht_le⟩ := Subtype.ext (by
          rw [Subring.coe_add, h00, Subring.coe_neg, ZeroMemClass.coe_zero, neg_zero, h11,
            ZeroMemClass.coe_zero, zero_add, zero_add])
        rw [hsum]; exact ht_rk
      have hdet_m : (M_bar : Matrix (Fin 2) (Fin 2) k).det = r_kU.1 ^ 2 := by
        rw [← GeneralLinearGroup.val_det_apply]
        change IsLocalRing.residue R M.det.1 = r_kU.1 ^ 2
        have hd_eq : M.det.1 = ⟨d, New.mem_LocInt.mpr hd_val.le⟩ := Subtype.ext hdet
        rw [hd_eq]; exact hd_rk
      rw [Matrix.charpoly_fin_two, htr_m, hdet_m]
      simp only [map_mul, map_ofNat, map_pow]
      ring
    have hch := Matrix.aeval_self_charpoly (M_bar : Matrix (Fin 2) (Fin 2) k)
    change Polynomial.aeval (M_bar : Matrix (Fin 2) (Fin 2) k) _ = 0 at hch
    rw [hcp, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_one_eq_diagonal] at hch
    exact hch
  change starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ M_bar) = _
  rw [depth0CuspidalChar_parabolic v₀ K₂ θ h_not_sc h_nilp, map_neg,
    finite_hom_conj_eq_inv θ (Units.map (algebraMap k K₂).toMonoidHom r_kU)]

omit [NumberField.IsTotallyReal F] in
lemma ell_match_case_k_m_eval (v₀ : New.FinPlace F)
    {K₂ : Type} [Field K₂] [Algebra (New.ResField v₀) K₂] [Finite K₂]
    (θ : K₂ˣ →* ℂˣ)
    {t d : New.LocField v₀} (ht_le : Valued.v t ≤ 1) (hd_val : Valued.v d = 1) (hd_ne : d ≠ 0)
    (r_kU : (New.ResField v₀)ˣ) (c₀ : New.LocInt v₀)
    (hc₀_res : IsLocalRing.residue (New.LocInt v₀) c₀ = -r_kU.1)
    (ht_rk : IsLocalRing.residue (New.LocInt v₀) ⟨t, New.mem_LocInt.mpr ht_le⟩ = 2 * r_kU.1)
    (m : ℕ) (hm1 : 1 ≤ m) (z : New.LocInt v₀) (hz_lt1 : Valued.v (z : New.LocField v₀) < 1)
    (hQ_le : Valued.v ((c₀ + z).1 ^ 2 + t * (c₀ + z).1 + d) ≤ WithZero.exp (-(m : ℤ))) :
    let K := New.LocField v₀
    let k := New.ResField v₀
    let C : GL (Fin 2) K := Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -d; 1, t] (by
      rw [Matrix.det_fin_two]; simpa using hd_ne)
    let α : ℂ := ((θ (Units.map (algebraMap k K₂).toMonoidHom r_kU))⁻¹ : ℂ)
    let y := c₀ + z
    localGL2Depth0TestFn v₀ K₂ θ ((aMat v₀ (m : ℤ) (y : K))⁻¹ * C * aMat v₀ (m : ℤ) (y : K)) =
      if Valued.v (y.1 ^ 2 + t * y.1 + d) < WithZero.exp (-(m : ℤ))
      then ((v₀.q : ℂ) - 1) * α else -α := by
  intro K k C α y
  have _ : Finite k := New.instFiniteResField v₀
  have _ : Fintype k := Fintype.ofFinite k
  have _ : Fintype K₂ := Fintype.ofFinite K₂
  have _ : Finite K₂ˣ := inferInstance
  have hϖ_val : Valued.v (New.uniformizer v₀ : K) = WithZero.exp (-1) := New.v_uniformizer v₀
  obtain ⟨M, h00, h01, h10, h11, _, heval⟩ := ell_eval_mat_R v₀ θ ht_le hd_val hd_ne m y hQ_le
  rw [heval]
  let R := New.LocInt v₀
  let M_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue R) M
  have hz_res : IsLocalRing.residue R z = 0 := (locInt_residue_eq_zero_iff v₀ z).mpr hz_lt1
  have h00_res : (M_bar : Matrix (Fin 2) (Fin 2) k) 0 0 = r_kU.1 := by
    change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 0 0) = r_kU.1
    rw [h00]
    dsimp [y]
    rw [map_neg, map_add, hc₀_res, hz_res, add_zero, neg_neg]
  have h11_res : (M_bar : Matrix (Fin 2) (Fin 2) k) 1 1 = r_kU.1 := by
    have hM11 : (M : Matrix (Fin 2) (Fin 2) R) 1 1 = y + ⟨t, New.mem_LocInt.mpr ht_le⟩ :=
      Subtype.ext h11
    change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 1 1) = r_kU.1
    rw [hM11, map_add]
    dsimp [y]
    rw [map_add, hc₀_res, hz_res, add_zero, ht_rk]
    ring
  have h10_res : (M_bar : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := by
    change IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 1 0) = 0
    rw [locInt_residue_eq_zero_iff, h10, map_zpow₀, hϖ_val, withZero_exp_zpow]
    exact WithZero.exp_lt_exp.mpr (by omega)
  have hqy_res_iff : IsLocalRing.residue R ((M : Matrix (Fin 2) (Fin 2) R) 0 1) = 0 ↔
      Valued.v (y.1 ^ 2 + t * y.1 + d) < WithZero.exp (-(m : ℤ)) := by
    rw [locInt_residue_eq_zero_iff, h01, Valuation.map_neg, map_mul, map_zpow₀, hϖ_val,
      withZero_exp_zpow, show -(m : ℤ) * -1 = (m : ℤ) from by ring]
    calc WithZero.exp (m : ℤ) * Valued.v (y.1 ^ 2 + t * y.1 + d) < 1
        ↔ WithZero.exp (m : ℤ) * Valued.v (y.1 ^ 2 + t * y.1 + d) <
            WithZero.exp (m : ℤ) * WithZero.exp (-(m : ℤ)) := by
          rw [← WithZero.exp_add]; simp
      _ ↔ Valued.v (y.1 ^ 2 + t * y.1 + d) < WithZero.exp (-(m : ℤ)) :=
          mul_lt_mul_iff_right₀ (by simp)
  change starRingEnd ℂ (depth0CuspidalChar v₀ K₂ θ M_bar) = _
  by_cases hlt : Valued.v (y.1 ^ 2 + t * y.1 + d) < WithZero.exp (-(m : ℤ))
  · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    have h01_res : (M_bar : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := hqy_res_iff.mpr hlt
    have hsc : M_bar = Matrix.GeneralLinearGroup.scalar (Fin 2) r_kU := by
      apply Units.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, h00_res, h01_res, h10_res, h11_res]
    rw [hsc, depth0CuspidalChar_scalar, map_mul, map_sub, Complex.conj_natCast, map_one,
      finite_hom_conj_eq_inv θ (Units.map (algebraMap k K₂).toMonoidHom r_kU)]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
    have h01_ne : (M_bar : Matrix (Fin 2) (Fin 2) k) 0 1 ≠ 0 := by
      intro h0; exact hlt (hqy_res_iff.mp h0)
    have h_not_sc : ¬ ∃ c : kˣ, M_bar = Matrix.GeneralLinearGroup.scalar (Fin 2) c := by
      rintro ⟨c, hc⟩
      have h01_eq := congrArg (fun X : GL (Fin 2) k => (X : Matrix (Fin 2) (Fin 2) k) 0 1) hc
      have h01_0 : (Matrix.GeneralLinearGroup.scalar (Fin 2) c : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by
        simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply]
      rw [h01_0] at h01_eq
      exact h01_ne h01_eq
    have h_nilp : ((M_bar : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) r_kU.1) ^ 2 = 0 := by
      have hsub : (M_bar : Matrix (Fin 2) (Fin 2) k) - Matrix.scalar (Fin 2) r_kU.1 =
          !![0, (M_bar : Matrix (Fin 2) (Fin 2) k) 0 1; 0, 0] := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.scalar_apply, h00_res, h10_res, h11_res]
      rw [hsub, sq]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [depth0CuspidalChar_parabolic v₀ K₂ θ h_not_sc h_nilp, map_neg,
      finite_hom_conj_eq_inv θ (Units.map (algebraMap k K₂).toMonoidHom r_kU)]

end EllMatch

end Lib.HilbertGalois.LCO
