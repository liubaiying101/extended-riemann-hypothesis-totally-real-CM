module

public import Lib.Adelic.Unitary.Defs
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP25
import Lib.Adelic.Unitary.ComponentsAndBlockSums
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP01
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP02
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP27
import Lib.HilbertGalois.Quaternion.QuadBaseChangeRamMatchP28Aux1
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Ring.Ultra

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.QBCR

section CentralizerAndFiniteness
open scoped Pointwise
variable {F : Type} [Field F] [NumberField F] [Algebra F New.Ω]

lemma finite_twistedDC_ell_split {d : ℕ} (hd : 0 < d) (hd8 : d % 8 = 1)
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (w : New.FinPlace (quadExtField F d))
    (hwσ : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w)
    (hram : w.asIdeal.ramificationIdx (𝓞 F) = 2)
    (γ : GL (Fin 2) (New.LocField w)) (δ : GL (Fin 2) (New.LocField (w.below F)))
    (hreg : (δ : Matrix (Fin 2) (Fin 2) (New.LocField (w.below F))).trace ^ 2 ≠
      4 * (δ.det : New.LocField (w.below F)))
    (hnorm : Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F (quadExtField F d)) rfl) δ =
      γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) γ)
    (S : Set (GL (Fin 2) (New.LocField w))) (hS : IsCompact S)
    (P : GL (Fin 2) (New.LocField (w.below F)))
    {t Δ : New.LocField (w.below F)}
    (hΔ_ns : ¬ IsSquare Δ)
    (hP_eq : (P⁻¹ * δ * P).1 = !![t, Δ; 1, t])
    (hιΔ_sq : IsSquare (New.locMap (algebraMap F (quadExtField F d)) rfl Δ)) :
    {q : DoubleCoset.Quotient (twistedCentralizer w hwσ γ : Set _) (New.localIntGL (Fin 2) w : Set _) |
      q.out⁻¹ * γ * Matrix.GeneralLinearGroup.map (New.locMap (quadExtGalAut F d).toRingHom hwσ) q.out ∈ S}.Finite := by
  let v := w.below F
  let ι : New.LocField v →+* New.LocField w := New.locMap (algebraMap F (quadExtField F d)) rfl
  let σ : New.LocField w →+* New.LocField w := New.locMap (quadExtGalAut F d).toRingHom hwσ
  let ι_loc : GL (Fin 2) (New.LocField v) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map ι
  let σ_loc : GL (Fin 2) (New.LocField w) →* GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.map σ
  let K_w := New.localIntGL (Fin 2) w
  let Z_γ := twistedCentralizer w hwσ γ
  let P_w : GL (Fin 2) (New.LocField w) := ι_loc P
  let δ₀ : GL (Fin 2) (New.LocField v) := P⁻¹ * δ * P
  let γ₀ : GL (Fin 2) (New.LocField w) := P_w⁻¹ * γ * P_w
  let ϖ_w := New.uniformizer w
  have hσv : ∀ x : New.LocField w, Valued.v (σ x) = Valued.v x :=
    New.v_locMap_eq_of_surjective _ hwσ (quadExtGalAut F d).surjective
  obtain ⟨π, hπv, hπσ⟩ := exists_anti_uniformizer hd.pos hd8 hσ w hwσ hram
  have hδ₀_eq : (ι_loc δ₀).1 = !![ι t, ι Δ; 1, ι t] := by
    refine Matrix.ext fun i j ↦ ?_
    change ι (δ₀.1 i j) = (!![ι t, ι Δ; 1, ι t] : Matrix (Fin 2) (Fin 2) (New.LocField w)) i j
    rw [show δ₀.1 = !![t, Δ; 1, t] from hP_eq]
    fin_cases i <;> fin_cases j <;> simp
  let w₀ : GL (Fin 2) (New.LocField w) :=
    Matrix.GeneralLinearGroup.mk'' !![0, 1; 1, 0] (by rw [Matrix.det_fin_two_of]; norm_num)
  obtain ⟨Pw, ν₁, ν₂, k_low, k_ν₂, hσPw, hγ₁_eq, hcomm_D, hk_ν₂, h_sub_ge⟩ :=
    finite_twistedDC_ell_split_setup hd hd8 hσ w hwσ hram γ δ hnorm π hπv hπσ P hΔ_ns
      hδ₀_eq hιΔ_sq
  change σ_loc Pw = Pw * w₀ at hσPw
  let P_tot : GL (Fin 2) (New.LocField w) := P_w * Pw
  let S₁ : Set (GL (Fin 2) (New.LocField w)) := (K_w : Set _) * S * (K_w : Set _)
  have hS₁ : IsCompact S₁ :=
    ((New.isCompact_localIntGL w).mul hS).mul (New.isCompact_localIntGL w)
  obtain ⟨N, hN⟩ := compact_entry_bound w hS₁
  let γ₁ : GL (Fin 2) (New.LocField w) := Pw⁻¹ * γ₀ * Pw
  let L_lo : ℤ := Multiplicative.toAdd k_ν₂ - (N : ℤ)
  let U_hi : ℤ := (N : ℤ) - Multiplicative.toAdd k_low
  let B : ℤ := 2 * (N : ℤ) - Multiplicative.toAdd k_ν₂ - Multiplicative.toAdd k_low
  refine finite_doubleCoset_of_upperTri_bounds w Z_γ P_tot {0} (Finset.Icc (-U_hi) (-L_lo)) B _ fun q hq ↦ ?_
  obtain ⟨b, k, hb10, hk_mem, hbk⟩ := exists_upperTri_mul_K w (P_tot⁻¹ * q.out)
  have hb00_ne : b.1 0 0 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  have hb11_ne : b.1 1 1 ≠ 0 := fun h0 ↦ b.det.ne_zero (by
    change b.1.det = 0; rw [Matrix.det_fin_two, h0, hb10]; ring)
  let u_y1 := Units.mk0 (b.1 0 0) hb00_ne
  let σ_u1 : (New.LocField w)ˣ := Units.map σ.toMonoidHom u_y1
  let D_z := glDiagUnit w u_y1 σ_u1
  let z_w : GL (Fin 2) (New.LocField w) := Pw * D_z * Pw⁻¹
  let z : GL (Fin 2) (New.LocField w) := P_w * z_w * P_w⁻¹
  have hz_mem : z ∈ Z_γ := by
    have hσDz : σ_loc D_z = glDiagUnit w σ_u1 u_y1 := by
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      change σ (D_z.1 i j) = (glDiagUnit w σ_u1 u_y1).1 i j
      fin_cases i <;> fin_cases j <;> simp [D_z, glDiagUnit, σ_u1]
      exact locMap_gal_sq hσ w hwσ _
    have hwDz : w₀ * glDiagUnit w σ_u1 u_y1 * w₀⁻¹ = D_z := by
      have hw₀_inv : w₀⁻¹ = w₀ := Units.ext (Matrix.ext fun i j ↦ by
        rw [show (w₀⁻¹).1 = !![0, 1; 1, 0] from Matrix.inv_eq_right_inv (Matrix.ext fun a b ↦ by
          fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two])]
        rfl)
      apply Units.ext; refine Matrix.ext fun i j ↦ ?_
      rw [hw₀_inv]
      fin_cases i <;> fin_cases j <;> simp [w₀, D_z, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two]
    have hσzw : σ_loc z_w = z_w := by
      calc σ_loc z_w = σ_loc Pw * σ_loc D_z * (σ_loc Pw)⁻¹ := by simp [z_w, map_mul, map_inv]
        _ = Pw * (w₀ * glDiagUnit w σ_u1 u_y1 * w₀⁻¹) * Pw⁻¹ := by
            rw [hσPw, hσDz]; group
        _ = z_w := by rw [hwDz]
    have hσP : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
    refine finite_twistedDC_mem_Zγ hσ w hwσ γ δ hreg hnorm z
      (by change σ_loc z = z; simp [z, map_mul, map_inv, hσP, hσzw]) ?_
    have hcomm_zw : z_w * ι_loc δ₀ = ι_loc δ₀ * z_w := by
      calc z_w * ι_loc δ₀ = Pw * (D_z * (Pw⁻¹ * ι_loc δ₀ * Pw)) * Pw⁻¹ := by simp [z_w]; group
        _ = Pw * ((Pw⁻¹ * ι_loc δ₀ * Pw) * D_z) * Pw⁻¹ := by rw [hcomm_D u_y1 σ_u1]
        _ = ι_loc δ₀ * z_w := by simp [z_w]; group
    calc z * ι_loc δ = P_w * (z_w * ι_loc δ₀) * P_w⁻¹ := by
          dsimp only [z, δ₀, P_w]; simp only [map_mul, map_inv]; group
      _ = P_w * (ι_loc δ₀ * z_w) * P_w⁻¹ := by rw [hcomm_zw]
      _ = ι_loc δ * z := by
          dsimp only [z, δ₀, P_w]; simp only [map_mul, map_inv]; group
  let y' : (New.LocField w)ˣ := Units.mk0 (b.1 1 1) hb11_ne * σ_u1⁻¹
  let x' : New.LocField w := b.1 0 1 * (u_y1 : New.LocField w)⁻¹
  let b' := glUpperBot w 1 y' x'
  have hb_eq : b = D_z * b' := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [D_z, glDiagUnit, b', glUpperBot, Matrix.mul_apply, Fin.sum_univ_two, hb10,
        u_y1, x', y', Units.val_mul, Units.val_inv_eq_inv_val]
    · rw [mul_comm (b.1 0 1), ← mul_assoc, mul_inv_cancel₀ hb00_ne, one_mul]
    · field_simp [σ_u1.ne_zero]
  let M_q := b'⁻¹ * γ₁ * w₀ * σ_loc b'
  have hMq_mem : M_q ∈ S₁ := by
    have hzγ : z⁻¹ * γ * σ_loc z = γ := by
      have hcz : z * γ * (σ_loc z)⁻¹ = γ := hz_mem
      calc z⁻¹ * γ * σ_loc z = z⁻¹ * (z * γ * (σ_loc z)⁻¹) * σ_loc z := by
            conv_lhs => rw [← hcz]
        _ = γ := by group
    have hq2 : q.out * k⁻¹ = z * (P_tot * b') := by
      calc q.out * k⁻¹ = P_tot * (b * k) * k⁻¹ := by rw [← hbk]; group
        _ = P_tot * (D_z * b') := by rw [hb_eq]; group
        _ = (P_w * (Pw * D_z * Pw⁻¹) * P_w⁻¹) * (P_w * Pw * b') := by
            dsimp only [P_tot]; group
        _ = z * (P_tot * b') := rfl
    have hσP : σ_loc P_tot = P_tot * w₀ := by
      have hσPw_w : σ_loc P_w = P_w := gl_map_gal_comp_incl w hwσ P
      simp only [P_tot, map_mul, hσPw_w, hσPw, mul_assoc]
    have heq : M_q = k * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc k)⁻¹ := by
      calc M_q = b'⁻¹ * (P_tot⁻¹ * γ * P_tot) * w₀ * σ_loc b' := by
            dsimp only [M_q, γ₁, γ₀, P_tot]; group
        _ = (P_tot * b')⁻¹ * γ * (σ_loc P_tot * σ_loc b') := by
            rw [hσP]; group
        _ = (P_tot * b')⁻¹ * γ * σ_loc (P_tot * b') := by rw [← map_mul σ_loc P_tot b']
        _ = (P_tot * b')⁻¹ * (z⁻¹ * γ * σ_loc z) * σ_loc (P_tot * b') := by
            conv_lhs => rw [← hzγ]
        _ = (z * (P_tot * b'))⁻¹ * γ * σ_loc (z * (P_tot * b')) := by
            rw [map_mul σ_loc z (P_tot * b')]; group
        _ = (q.out * k⁻¹)⁻¹ * γ * σ_loc (q.out * k⁻¹) := by rw [← hq2]
        _ = k * (q.out⁻¹ * γ * σ_loc q.out) * (σ_loc k)⁻¹ := by
            rw [map_mul, map_inv]; group
    rw [heq]
    exact ⟨k * (q.out⁻¹ * γ * σ_loc q.out),
      ⟨k, hk_mem, q.out⁻¹ * γ * σ_loc q.out, hq, rfl⟩,
      (σ_loc k)⁻¹, K_w.inv_mem (finite_twistedDC_σ_Kw w hwσ k hk_mem), rfl⟩
  have hb'_inv : b'⁻¹.1 = !![1, -x' * (y'⁻¹ : (New.LocField w)ˣ).1;
      0, (y'⁻¹ : (New.LocField w)ˣ).1] := by
    apply Matrix.inv_eq_right_inv
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, y'.ne_zero]
  have hw₀_val : w₀.1 = !![0, 1; 1, 0] := rfl
  have hMq_10 : M_q.1 1 0 = (ν₂ : New.LocField w) * (y' : New.LocField w)⁻¹ := by
    rw [show M_q = b'⁻¹ * γ₁ * w₀ * σ_loc b' from rfl, Units.val_mul, Units.val_mul,
      Units.val_mul, hb'_inv, hγ₁_eq, hw₀_val]
    simp [b', glUpperBot, σ_loc, Matrix.GeneralLinearGroup.map, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Units.val_inv_eq_inv_val, mul_comm]
  have hMq_00 : M_q.1 0 0 = -((ν₂ : New.LocField w) * (x' * (y' : New.LocField w)⁻¹)) := by
    rw [show M_q = b'⁻¹ * γ₁ * w₀ * σ_loc b' from rfl, Units.val_mul, Units.val_mul,
      Units.val_mul, hb'_inv, hγ₁_eq, hw₀_val]
    simp [b', glUpperBot, σ_loc, Matrix.GeneralLinearGroup.map, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Units.val_inv_eq_inv_val]
    ring
  have hMq_01 : M_q.1 0 1 = ((ν₁ : New.LocField w) - (ν₂ : New.LocField w) *
      ((x' * (y' : New.LocField w)⁻¹) * σ (x' * (y' : New.LocField w)⁻¹))) *
      σ (y' : New.LocField w) := by
    rw [show M_q = b'⁻¹ * γ₁ * w₀ * σ_loc b' from rfl, Units.val_mul, Units.val_mul,
      Units.val_mul, hb'_inv, hγ₁_eq, hw₀_val]
    simp [b', glUpperBot, σ_loc, Matrix.GeneralLinearGroup.map, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMul, dotProduct, Units.val_inv_eq_inv_val]
    field_simp [y'.ne_zero, ((map_ne_zero σ).mpr y'.ne_zero)]
    ring
  have hy'_ge : WithZero.exp L_lo ≤ Valued.v (y' : New.LocField w) := by
    have h10_le : Valued.v (M_q.1 1 0) ≤ WithZero.exp (N : ℤ) := (hN _ hMq_mem).1 1 0
    rw [hMq_10, map_mul, map_inv₀] at h10_le
    have hmul := mul_le_mul_of_nonneg_left h10_le (zero_le : 0 ≤ Valued.v (y' : New.LocField w))
    have hy'ne : Valued.v (y' : New.LocField w) ≠ 0 := Valued.v.zero_iff.not.mpr y'.ne_zero
    rw [mul_left_comm, mul_inv_cancel₀ hy'ne, mul_one, hk_ν₂, mul_comm (Valued.v _)] at hmul
    calc WithZero.exp L_lo = (k_ν₂ : WithZero (Multiplicative ℤ)) * WithZero.exp (-(N : ℤ)) := by
          simp only [WithZero.exp, ← WithZero.coe_mul, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective; simp [L_lo]; omega
      _ ≤ (WithZero.exp (N : ℤ) * Valued.v (y' : New.LocField w)) * WithZero.exp (-(N : ℤ)) :=
          mul_le_mul_of_nonneg_right hmul zero_le
      _ = Valued.v (y' : New.LocField w) := by
          rw [mul_right_comm, ← WithZero.exp_add]; simp
  have hy'_le : Valued.v (y' : New.LocField w) ≤ WithZero.exp U_hi := by
    have h01_le : Valued.v (M_q.1 0 1) ≤ WithZero.exp (N : ℤ) := (hN _ hMq_mem).1 0 1
    rw [hMq_01, map_mul, hσv] at h01_le
    have hlow_le : (k_low : WithZero (Multiplicative ℤ)) * Valued.v (y' : New.LocField w) ≤
        WithZero.exp (N : ℤ) :=
      (mul_le_mul_of_nonneg_right (h_sub_ge _) zero_le).trans h01_le
    calc Valued.v (y' : New.LocField w)
        = (k_low : WithZero (Multiplicative ℤ))⁻¹ *
            ((k_low : WithZero (Multiplicative ℤ)) * Valued.v (y' : New.LocField w)) := by
          rw [← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
      _ ≤ (k_low : WithZero (Multiplicative ℤ))⁻¹ * WithZero.exp (N : ℤ) :=
          mul_le_mul_of_nonneg_left hlow_le zero_le
      _ = WithZero.exp U_hi := by
          simp only [WithZero.exp, ← WithZero.coe_inv, ← WithZero.coe_mul, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective; simp [U_hi]; omega
  have hxy'_le : Valued.v (x' * (y' : New.LocField w)⁻¹) ≤
      WithZero.exp ((N : ℤ) - Multiplicative.toAdd k_ν₂) := by
    have h00_le : Valued.v (M_q.1 0 0) ≤ WithZero.exp (N : ℤ) := (hN _ hMq_mem).1 0 0
    rw [hMq_00, Valuation.map_neg, map_mul, hk_ν₂] at h00_le
    calc Valued.v (x' * (y' : New.LocField w)⁻¹)
        = (k_ν₂ : WithZero (Multiplicative ℤ))⁻¹ *
            (k_ν₂ * Valued.v (x' * (y' : New.LocField w)⁻¹)) := by
          rw [← mul_assoc, inv_mul_cancel₀ WithZero.coe_ne_zero, one_mul]
      _ ≤ (k_ν₂ : WithZero (Multiplicative ℤ))⁻¹ * WithZero.exp (N : ℤ) :=
          mul_le_mul_of_nonneg_left h00_le zero_le
      _ = WithZero.exp ((N : ℤ) - Multiplicative.toAdd k_ν₂) := by
          simp only [WithZero.exp, ← WithZero.coe_inv, ← WithZero.coe_mul, WithZero.coe_inj]
          apply Multiplicative.toAdd.injective; simp; omega
  have hx'_le : Valued.v x' ≤ WithZero.exp B := by
    have hx_eq : x' = (x' * (y' : New.LocField w)⁻¹) * (y' : New.LocField w) := by
      field_simp [y'.ne_zero]
    rw [hx_eq, map_mul, show B = ((N : ℤ) - Multiplicative.toAdd k_ν₂) + U_hi by
      dsimp only [B, U_hi]; omega, WithZero.exp_add]
    exact mul_le_mul' hxy'_le hy'_le
  obtain ⟨m₂, u_y, huy_v, hy'_eq⟩ := val_unit_decomp w y'
  have hm₂_mem : m₂ ∈ Finset.Icc (-U_hi) (-L_lo) := by
    have hv_y' : Valued.v (y' : New.LocField w) = WithZero.exp (-m₂) := by
      rw [hy'_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀,
        New.v_uniformizer w, huy_v, mul_one, ← WithZero.exp_zsmul]
      simp
    rw [hv_y'] at hy'_ge hy'_le
    rw [WithZero.exp_le_exp] at hy'_ge hy'_le
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  let x_fin : New.LocField w := x' * (u_y : New.LocField w)⁻¹
  have hx_fin_le : Valued.v x_fin ≤ WithZero.exp B := by
    dsimp only [x_fin]
    rw [map_mul, map_inv₀, huy_v, inv_one, mul_one]
    exact hx'_le
  have hb'_split : b' = glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin * glDiagUnit w 1 u_y := by
    apply Units.ext; refine Matrix.ext fun i j ↦ ?_
    have hy'_v : (y' : New.LocField w) = (ϖ_w ^ m₂ : (New.LocField w)ˣ).1 * (u_y : New.LocField w) := by
      simpa [Units.val_mul] using congrArg Units.val hy'_eq
    fin_cases i <;> fin_cases j <;>
      simp [b', glUpperBot, glDiagUnit, Matrix.mul_apply, Fin.sum_univ_two, x_fin, hy'_v]
  have hmk : q = DoubleCoset.mk Z_γ K_w
      (P_tot * glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin) := by
    have hq_rep : q.out = z * (P_tot * glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin) *
        (glDiagUnit w 1 u_y * k) := by
      calc q.out = P_tot * (b * k) := by rw [← hbk]; group
        _ = P_tot * (D_z * (glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin * glDiagUnit w 1 u_y) * k) := by
            rw [hb_eq, hb'_split]
        _ = (P_w * (Pw * D_z * Pw⁻¹) * P_w⁻¹) *
            ((P_w * Pw) * glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin) * (glDiagUnit w 1 u_y * k) := by
            dsimp only [P_tot]; group
        _ = z * (P_tot * glUpperBot w (ϖ_w ^ (0 : ℤ)) (ϖ_w ^ m₂) x_fin) * (glDiagUnit w 1 u_y * k) := rfl
    rw [← DoubleCoset.out_eq' q]
    exact DoubleCoset.eq.mpr ⟨z⁻¹, Z_γ.inv_mem hz_mem, (glDiagUnit w 1 u_y * k)⁻¹,
      K_w.inv_mem (K_w.mul_mem (glDiagUnit_mem w (by simp) huy_v) hk_mem),
      by rw [hq_rep]; dsimp only [ϖ_w]; group⟩
  exact ⟨0, Finset.mem_singleton_self 0, m₂, hm₂_mem, x_fin, hx_fin_le, hmk⟩

end CentralizerAndFiniteness

end Lib.HilbertGalois.QBCR
