module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CyclotomicClosure
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.HermiteDoublePoisson
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorDVR
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorPowerRoot
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cyclotomic-Integer Rational `q`-Series for General-`γ` Theta Minors (`BruhatMinorRatio`)

Proves `bruhat_minor_cyclotomic_ratio` and `exists_integral_dvr_of_pow_and_cyclotomic_ratio`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain Module NumberField NumberField.InfinitePlace Submodule TauCeti
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section BruhatMinorRatio

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Cyclotomic-integer rational `q`-series representation of
`θ₀(γ' • τ)⁻² * det_{i,l}(∂_{z_{w_i}}(θ_{m l}/θ₀)(γ' • τ, 0))` for any orbit factor `k` of `cp`. -/
theorem bruhat_minor_cyclotomic_ratio {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F} (hg_gl2 : g ∈ GL2Plus F)
    (cp : OrbitCuspParams M 𝔫 c₀ g) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
    (m : Fin (Module.finrank ℚ F) → OrbitT M (orbitClass 𝔫 c₀ k.2)) :
    let c_k := orbitClass 𝔫 c₀ k.2
    let γ' := E12 (cp.m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
    ∃ (c_b : ℂˣ) (N_m D_0 : FormalQSeries F cp.M_big ℂ)
      (n_fn d_fn : HilbertHalfSpace F → ℂ),
      (∀ ν, N_m.coeff ν ∈ Subring.closure ({zetaC cp.D} : Set ℂ)) ∧
      (∀ ν, D_0.coeff ν ∈ Subring.closure ({zetaC cp.D} : Set ℂ)) ∧
      IsConvergentQSeries N_m n_fn ∧
      IsConvergentQSeries D_0 d_fn ∧
      (∀ τ, rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' • τ) 0 0 ≠ 0 →
        d_fn τ ≠ 0 ∧
        d_fn τ * ((rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' • τ) 0 0)⁻¹ ^ 2 *
          Matrix.det (Matrix.of fun (i l : Fin (Module.finrank ℚ F)) ↦
            fderiv ℂ (fun z ↦
              rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' • τ) (m l) z /
              rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' • τ) 0 z)
              0 (Pi.single (rmPlaceEquiv F i) 1))) = (c_b : ℂ) * n_fn τ) := by
  classical
  intro c_k γ'
  let gd := Module.finrank ℚ F
  let e := M.e c_k; let r := M.r c_k; let he := M.he c_k; let hr := M.hr c_k
  have hγ'_gl2 : γ' ∈ GL2Plus F :=
    Subgroup.mul_mem _ (E12_mem_GL2Plus _) (Subgroup.mul_mem _ (orbitElem_mem_GL2Plus M 𝔫 c₀ k.1 k.2) hg_gl2)
  have hα : (γ' : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 := cp.hγ'_00 k
  let α := (γ' : Matrix (Fin 2) (Fin 2) F) 0 0
  let β := (γ' : Matrix (Fin 2) (Fin 2) F) 0 1
  let cm := (γ' : Matrix (Fin 2) (Fin 2) F) 1 0
  let Δ : F := (γ'.det : F)
  let ce := cm / α
  let sb := α ^ 2 / Δ; let tb := α * β / Δ
  have hsb : NumberField.IsTotallyPositive sb :=
    isTotallyPositive_div (NumberField.isTotallyPositive_sq hα) (mem_GL2Plus_iff.mp hγ'_gl2)
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hM0.ne')))
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hMW.ne')))
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) := Fintype.ofFinite _
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) := Fintype.ofFinite _
  have : Finite (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := finite_dualOne_quot F cp.hMW
  let : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := Fintype.ofFinite _
  let S := Subring.closure ({zetaC cp.D} : Set ℂ)
  have hU0_0 : rmLevelU0 (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2))
      (M.r (orbitClass 𝔫 c₀ k.2) ^ M.i (orbitClass 𝔫 c₀ k.2) *
        (M.r (orbitClass 𝔫 c₀ k.2) * M.r (orbitClass 𝔫 c₀ k.2) * 1)) 0 = 0 := by simp [rmLevelU0]
  have hU1_0 : rmLevelU1 (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2))
      (M.r (orbitClass 𝔫 c₀ k.2) ^ M.i (orbitClass 𝔫 c₀ k.2) *
        (M.r (orbitClass 𝔫 c₀ k.2) * M.r (orbitClass 𝔫 c₀ k.2) * 1)) 0 = 0 := by simp [rmLevelU1]
  have hU1_s0 : rmLevelU1 (P.t (orbitClass 𝔫 c₀ k.2)) (M.e (orbitClass 𝔫 c₀ k.2))
      (M.r (orbitClass 𝔫 c₀ k.2) * M.r (orbitClass 𝔫 c₀ k.2) * 1) 0 = 0 := by simp [rmLevelU1]
  have hb_s (s : OrbitT M c_k) :
      (cp.M₀ : F) * (((1 : ℕ) : F) * e * ((r : F) * rmLevelU1 (P.t c_k) e (r * r * 1) s)) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := cp.hlev_hb k 0 s; dsimp only at h; rwa [hU1_0, zero_add] at h
  have ha_s (s : OrbitT M c_k) :
      (cp.M_W : F) * ((r : F) * rmLevelU0 (P.t c_k) e (r * r * 1) s) ∈
        (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := cp.hlev_ha k 0 s; dsimp only at h; rwa [hU0_0, zero_add] at h
  have hc1_1 :
      (cp.M_W : F) ^ 2 * ce * ((2 * ((1 : ℕ) : F) * e)⁻¹) * (1 : F) ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have h := cp.hc1 k 1; dsimp only at h; rw [Nat.cast_one, one_mul] at h; rwa [Nat.cast_one]
  have hcc_s (s : OrbitT M c_k) (r₀ : dualOneZ F) :
      ((r₀ : F) - ((1 : ℕ) : F) * e * ((r : F) * rmLevelU1 (P.t c_k) e (r * r * 1) s)) *
        (cp.M_W : F) * ce * (((1 : ℕ) : F) * e)⁻¹ ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) *
          (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have h := cp.hlev_hc_cross k 1 0 s r₀; dsimp only at h
    rw [hU1_0, zero_add, Nat.cast_one, one_mul, one_mul] at h
    rwa [Nat.cast_one, one_mul]
  have hDq_s (s : OrbitT M c_k) (r₀ : dualOneZ F) :
      ((cp.D / 2 : ℕ) : F) *
        (((r₀ : F) - ((1 : ℕ) : F) * e * ((r : F) * rmLevelU1 (P.t c_k) e (r * r * 1) s)) ^ 2 /
          (((1 : ℕ) : F) * e) * ce) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := cp.hlev_hD_quad k 0 s r₀; dsimp only at h; rwa [hU1_0, zero_add] at h
  have hMWC : (cp.M_W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr cp.hMW.ne'
  have hcard : Fintype.card (InfinitePlace F) = gd :=
    (Fintype.card_congr (rmPlaceEquiv F).symm).trans (Fintype.card_fin gd)
  let Q₀_L : FormalQSeries F (cp.M_L k) ℂ :=
    FormalQSeries.constHom ((cp.M_W : ℂ) ^ gd) *
      e21ThetaQSeries e he.2.1 1 cp.M_W one_ne_zero 0 0 ce (cp.M_L k)
  let Q₀ : FormalQSeries F cp.M_big ℂ := borelQSeriesHom hsb tb (cp.hMs k) Q₀_L
  have hQ₀_mem (ν) : Q₀.coeff ν ∈ S := by
    refine borelQSeriesHom_coeff_mem_zeta_closure cp.hD_pos hsb tb (cp.hMs k) (cp.hDt k) (fun μ ↦ ?_) ν
    rw [coeff_constHom_mul_q]; dsimp only [e21ThetaQSeries]
    rw [hcard, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hMWC, one_pow, one_mul]
    refine S.sum_mem fun x₀ _ ↦ S.sum_mem fun y _ ↦ ?_
    exact coeffE21Term_mem_zeta_closure cp.hD_pos cp.hD_even cp.hMW cp.hMW_D cp.hM0W_D
      (by rw [mul_zero, mul_zero]; exact Submodule.zero_mem _)
      (by rw [mul_zero]; exact Submodule.zero_mem _)
      (fun r₀ ↦ by have h := hDq_s 0 r₀; dsimp only [c_k, e, r] at h; rwa [hU1_s0, mul_zero] at h) y x₀
  let q₀_fn (τ : HilbertHalfSpace F) : ℂ :=
    (cp.M_W : ℂ) ^ gd * ((bruhatAutomorphy hγ'_gl2 hα τ)⁻¹ *
      rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 0)
  have hQ₀_conv : IsConvergentQSeries Q₀ q₀_fn := by
    have hc1 := hasSum_formalQSeries_mul (isConvergentQSeries_constHom ((cp.M_W : ℂ) ^ gd))
      (isConvergentQSeries_e21ThetaQSeries he.2.1 one_ne_zero cp.hM0 cp.hMW (cp.hm_le k)
        (by rw [mul_zero, mul_zero]; exact Submodule.zero_mem _) hc1_1
        (fun r₀ ↦ by have h := hcc_s 0 r₀; dsimp only [c_k, e, r] at h; rwa [hU1_s0, mul_zero] at h)
        (by rw [mul_zero]; exact Submodule.zero_mem _))
    have hc2 := isConvergentQSeries_borelQSeriesHom hsb tb (cp.hMs k) hc1
    intro τ; obtain ⟨hs, hh⟩ := hc2 τ; refine ⟨hs, ?_⟩
    have hθ0_eq : rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 0 = rmThetaAb e 1 0 0 (γ' • τ) := by
      rw [rmLevelThetaCoord_zero_zero_eq_rmThetaAb (P.t c_k) he odd_one hr 0 (γ' • τ),
        rmShiftPhase_zero_zero, one_mul]; simp [rmLevelU0, rmLevelU1, e]
    have hval : q₀_fn τ = (cp.M_W : ℂ) ^ gd *
        ((bruhatAutomorphy hγ'_gl2 hα τ)⁻¹ *
          rmThetaAb e 1 0 0 (E21 ce • (borelMat sb tb (ne_zero_of_isTotallyPositive hsb) • τ))) := by
      dsimp only [q₀_fn]; rw [hθ0_eq, ← gl2_smul_eq_e21_borel hγ'_gl2 hα τ]
    rw [hval]; exact hh
  let D_0 : FormalQSeries F cp.M_big ℂ := Q₀ ^ (gd + 2)
  let d_fn (τ : HilbertHalfSpace F) : ℂ := (q₀_fn τ) ^ (gd + 2)
  have hD₀_mem : D_0 ∈ qSeriesCoeffSubring cp.M_big S := pow_mem hQ₀_mem (gd + 2)
  have hD₀_conv : IsConvergentQSeries D_0 d_fn := isConvergentQSeries_pow hQ₀_conv (gd + 2)
  let a_l (l : Fin gd) : F := (r : F) * rmLevelU0 (P.t c_k) e (r * r * 1) (m l)
  let b_l (l : Fin gd) : F := (r : F) * rmLevelU1 (P.t c_k) e (r * r * 1) (m l)
  let E_mat : Matrix (Fin gd) (Fin gd) (FormalQSeries F cp.M_big ℂ) :=
    Matrix.of fun j l ↦ borelQSeriesHom hsb tb (cp.hMs k)
      (e21ThetaDerivCoordQSeries e he.2.1 1 cp.M_W one_ne_zero (a_l l) (b_l l) ce (cp.M_L k) j)
  let S_mat (τ : HilbertHalfSpace F) : Matrix (Fin gd) (Fin gd) ℂ :=
    let τb := borelMat sb tb (ne_zero_of_isTotallyPositive hsb) • τ
    Matrix.of fun i l ↦ ∑ x₀ : 𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)},
      C_e21 e 1 cp.M_W (a_l l) (b_l l) ce x₀ *
        rmThetaAbDeriv e 1 (((Quotient.out x₀ : 𝓞 F) : F) / (cp.M_W : F)) (-(b_l l)) (rmPlaceEquiv F i) τb
  let E_fn (τ : HilbertHalfSpace F) : Matrix (Fin gd) (Fin gd) ℂ :=
    (cp.M_W : ℂ) • ((intBasisEmbMatrix F)⁻¹ * S_mat τ)
  have hE_conv (j l : Fin gd) : IsConvergentQSeries (E_mat j l) (fun τ ↦ E_fn τ j l) :=
    isConvergentQSeries_borelQSeriesHom hsb tb (cp.hMs k)
      (isConvergentQSeries_e21ThetaDerivCoordQSeries he.2.1 one_ne_zero cp.hMW (a_l l) (b_l l) ce (cp.hm_le k) j)
  have hE_mem (j l : Fin gd) : E_mat j l ∈ qSeriesCoeffSubring cp.M_big S := fun ν ↦ by
    refine borelQSeriesHom_coeff_mem_zeta_closure cp.hD_pos hsb tb (cp.hMs k) (cp.hDt k) (fun μ ↦ ?_) ν
    dsimp only [e21ThetaDerivCoordQSeries]
    exact S.sum_mem fun x₀ _ ↦ S.sum_mem fun y _ ↦
      S.mul_mem (intCast_mem S _) (coeffE21Term_mem_zeta_closure cp.hD_pos cp.hD_even cp.hMW
        cp.hMW_D cp.hM0W_D (hb_s (m l)) (ha_s (m l)) (hDq_s (m l)) y x₀)
  let N_m := E_mat.det
  let n_fn (τ : HilbertHalfSpace F) : ℂ := (E_fn τ).det
  have hN_mem : N_m ∈ qSeriesCoeffSubring cp.M_big S := by
    dsimp only [N_m]; rw [Matrix.det_apply]
    exact (qSeriesCoeffSubring cp.M_big S).sum_mem fun σ _ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
      · simp only [h, one_smul]; exact prod_mem fun i _ ↦ hE_mem (σ i) i
      · simp only [h, Units.neg_smul, one_smul]; exact neg_mem (prod_mem fun i _ ↦ hE_mem (σ i) i)
  have hN_conv : IsConvergentQSeries N_m n_fn := isConvergentQSeries_det E_mat E_fn hE_conv
  let cb_val : ℂ := (-1 : ℂ) ^ gd * (cp.M_W : ℂ) ^ gd *
    (∏ i : Fin gd, (2 * Real.pi * Complex.I * (r : ℂ) * (((1 : ℕ) : ℝ) * realEmb (rmPlaceEquiv F i) e : ℂ))) *
    (intBasisEmbMatrix F).det * (∏ l : Fin gd, rmShiftPhase (P.t c_k) e 1 r 0 (m l))
  have hcb_ne : cb_val ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hMWC)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_))
      (det_intBasisEmbMatrix_ne_zero F)) (Finset.prod_ne_zero_iff.mpr fun l _ ↦ Complex.exp_ne_zero _)
    have he0 : (realEmb (rmPlaceEquiv F i) e : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero _).mp (ne_zero_of_isTotallyPositive he.2.1))
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    exact mul_ne_zero (mul_ne_zero h2pi (Nat.cast_ne_zero.mpr hr.pos.ne')) (by simpa using he0)
  refine ⟨Units.mk0 cb_val hcb_ne, N_m, D_0, n_fn, d_fn, hN_mem, hD₀_mem, hN_conv, hD₀_conv, ?_⟩
  intro τ hθ₀
  let A := bruhatAutomorphy hγ'_gl2 hα τ
  have hA_ne : A ≠ 0 := bruhatAutomorphy_ne_zero hγ'_gl2 hα τ
  let θ0 := rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 0
  have hq0_ne : q₀_fn τ ≠ 0 := mul_ne_zero (pow_ne_zero _ hMWC) (mul_ne_zero (inv_ne_zero hA_ne) hθ₀)
  refine ⟨pow_ne_zero _ hq0_ne, ?_⟩
  let τb := borelMat sb tb (ne_zero_of_isTotallyPositive hsb) • τ
  have hA_sq : A ^ 2 = ∏ i : Fin gd, ((realEmb (rmPlaceEquiv F i) ce : ℂ) * (τb (rmPlaceEquiv F i) : ℂ) + 1) := by
    dsimp only [A, bruhatAutomorphy, τb, ce, sb, tb, α, β, cm, Δ]
    rw [← Finset.prod_pow, ← (rmPlaceEquiv F).prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hz_ne : (realEmb (rmPlaceEquiv F i) (cm / α) : ℂ) *
        ((borelMat (α ^ 2 / Δ) (α * β / Δ) (ne_zero_of_isTotallyPositive hsb) • τ) (rmPlaceEquiv F i) : ℂ) + 1 ≠ 0 := by
      intro hz0
      have him := congrArg Complex.im hz0
      simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.one_im, add_zero, Complex.zero_im,
        UpperHalfPlane.coe_im] at him
      have hre := (mul_eq_zero.mp him).resolve_right (UpperHalfPlane.im_pos _).ne'
      rw [hre, Complex.ofReal_zero, zero_mul, zero_add] at hz0; exact one_ne_zero hz0
    rw [sq, ← Complex.cpow_add _ _ hz_ne, add_halves, Complex.cpow_one]
  let row (i : Fin gd) : ℂ :=
    -((realEmb (rmPlaceEquiv F i) ce : ℂ) * (τb (rmPlaceEquiv F i) : ℂ) + 1) *
      (2 * Real.pi * Complex.I * (r : ℂ) * (((1 : ℕ) : ℝ) * realEmb (rmPlaceEquiv F i) e : ℂ))
  let col (l : Fin gd) : ℂ := (q₀_fn τ)⁻¹ * rmShiftPhase (P.t c_k) e 1 r 0 (m l)
  have hJ_eq : Matrix.of (fun (i l : Fin gd) ↦
      fderiv ℂ (fun z ↦ rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) (m l) z /
        rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 z) 0 (Pi.single (rmPlaceEquiv F i) 1)) =
      Matrix.diagonal row * S_mat τ * Matrix.diagonal col := by
    ext i l; simp only [Matrix.of_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
    rw [fderiv_thetaRatio_eq_rmThetaAbDeriv (P.t c_k) he odd_one hr (m l) (γ' • τ) hθ₀ (rmPlaceEquiv F i)]
    have hdp := rmThetaAbDeriv_e21_doublePoisson he.2.1 one_ne_zero cp.hM0 cp.hMW (a_l l) (b_l l) ce
      (hb_s (m l)) hc1_1 (hcc_s (m l)) (ha_s (m l)) (rmPlaceEquiv F i) τb
    rw [show rmThetaAbDeriv e 1 (a_l l) (b_l l) (rmPlaceEquiv F i) (γ' • τ) =
        rmThetaAbDeriv e 1 (a_l l) (b_l l) (rmPlaceEquiv F i) (E21 ce • τb) by
      rw [← gl2_smul_eq_e21_borel hγ'_gl2 hα τ], hdp, hcard]
    change θ0⁻¹ * _ * _ * (_ * A * (cp.M_W : ℂ)⁻¹ ^ gd * S_mat τ i l) = row i * S_mat τ i l * col l
    dsimp only [row, col, q₀_fn, θ0, A]
    rw [mul_inv, mul_inv, inv_inv, inv_pow]; ring
  have hB_det_ne : (intBasisEmbMatrix F).det ≠ 0 := det_intBasisEmbMatrix_ne_zero F
  have hdet_S : (S_mat τ).det = ((cp.M_W : ℂ) ^ gd)⁻¹ * (intBasisEmbMatrix F).det * n_fn τ := by
    dsimp only [n_fn, E_fn]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    field_simp [hMWC, hB_det_ne]
  have hprod_row : (∏ i : Fin gd, row i) = (-1 : ℂ) ^ gd * A ^ 2 *
      ∏ i : Fin gd, (2 * Real.pi * Complex.I * (r : ℂ) * (((1 : ℕ) : ℝ) * realEmb (rmPlaceEquiv F i) e : ℂ)) := by
    dsimp only [row]
    rw [Finset.prod_mul_distrib, Finset.prod_neg, Finset.card_fin, hA_sq]
  have hprod_col : (∏ l : Fin gd, col l) = ((q₀_fn τ) ^ gd)⁻¹ * ∏ l, rmShiftPhase (P.t c_k) e 1 r 0 (m l) := by
    dsimp only [col]; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, inv_pow]
  rw [hJ_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    hprod_row, hprod_col, hdet_S]
  dsimp only [d_fn, Units.val_mk0, cb_val]
  rw [pow_add (q₀_fn τ) gd 2]
  have hq2 : (q₀_fn τ) ^ 2 * θ0⁻¹ ^ 2 = ((cp.M_W : ℂ) ^ gd) ^ 2 * (A ^ 2)⁻¹ := by
    dsimp only [q₀_fn, θ0, A]; rw [mul_pow, mul_pow, inv_pow, inv_pow]
    have hθ_ne : rmLevelThetaCoord (P.t c_k) e 1 r (γ' • τ) 0 0 ≠ 0 := hθ₀
    field_simp [hMWC, hA_ne, hθ_ne]
  have hA2_ne : A ^ 2 ≠ 0 := pow_ne_zero 2 hA_ne
  have hMWg_ne : (cp.M_W : ℂ) ^ gd ≠ 0 := pow_ne_zero gd hMWC
  have hqg_ne : (q₀_fn τ) ^ gd ≠ 0 := pow_ne_zero gd hq0_ne
  let P1 : ℂ := ∏ i : Fin gd, (2 * Real.pi * Complex.I * (r : ℂ) * (((1 : ℕ) : ℝ) * realEmb (rmPlaceEquiv F i) e : ℂ))
  let P2 : ℂ := ∏ l : Fin gd, rmShiftPhase (P.t c_k) e 1 r 0 (m l)
  change (q₀_fn τ) ^ gd * (q₀_fn τ) ^ 2 * (θ0⁻¹ ^ 2 *
      ((-1 : ℂ) ^ gd * A ^ 2 * P1 * (((cp.M_W : ℂ) ^ gd)⁻¹ * (intBasisEmbMatrix F).det * n_fn τ) *
        (((q₀_fn τ) ^ gd)⁻¹ * P2))) =
    (-1 : ℂ) ^ gd * (cp.M_W : ℂ) ^ gd * P1 * (intBasisEmbMatrix F).det * P2 * n_fn τ
  calc (q₀_fn τ) ^ gd * (q₀_fn τ) ^ 2 * (θ0⁻¹ ^ 2 *
          ((-1 : ℂ) ^ gd * A ^ 2 * P1 * (((cp.M_W : ℂ) ^ gd)⁻¹ * (intBasisEmbMatrix F).det * n_fn τ) *
            (((q₀_fn τ) ^ gd)⁻¹ * P2)))
      = ((q₀_fn τ) ^ gd * ((q₀_fn τ) ^ gd)⁻¹) * ((q₀_fn τ) ^ 2 * θ0⁻¹ ^ 2) *
          ((-1 : ℂ) ^ gd * A ^ 2 * P1 * (((cp.M_W : ℂ) ^ gd)⁻¹ * (intBasisEmbMatrix F).det * n_fn τ) * P2) := by ring
    _ = (-1 : ℂ) ^ gd * (cp.M_W : ℂ) ^ gd * P1 * (intBasisEmbMatrix F).det * P2 * n_fn τ := by
          rw [mul_inv_cancel₀ hqg_ne, one_mul, hq2]; field_simp [hA2_ne, hMWg_ne]

end BruhatMinorRatio

section CyclotomicDVRDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Specializes `exists_integral_dvr_of_pow_and_dedekind_ratio` to `R = integralClosure O (K(ζ_D))`. -/
theorem exists_integral_dvr_of_pow_and_cyclotomic_ratio {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    (φ : O →+* ℂ) (hφ : Function.Injective φ) {D : ℕ} (hD : 0 < D)
    {f : FormalQSeries F M ℂ} (hf : f ≠ 0) {N : ℕ} (hN : 0 < N) {c₁ c_b : ℂ}
    {F₀ : FormalQSeries F M O}
    (hpow : f ^ N = FormalQSeries.constHom c₁ * TateCuspData.mapFormalQSeries φ F₀)
    {N₀ D₀ : FormalQSeries F M ℂ} (hD₀ : D₀ ≠ 0)
    (hN₀_mem : ∀ ν, N₀.coeff ν ∈ Subring.closure ({zetaC D} : Set ℂ))
    (hD₀_mem : ∀ ν, D₀.coeff ν ∈ Subring.closure ({zetaC D} : Set ℂ))
    (hrat : D₀ * f = FormalQSeries.constHom c_b * N₀) :
    ∃ (C : ℂˣ) (h : FormalQSeries F M O), h ≠ 0 ∧
      f = FormalQSeries.constHom (C : ℂ) * TateCuspData.mapFormalQSeries φ h := by
  let K := FractionRing O
  let φK : K →+* ℂ := IsFractionRing.lift hφ
  let : Algebra K ℂ := φK.toAlgebra
  let : Algebra O ℂ := φ.toAlgebra
  have : IsScalarTower O K ℂ := IsScalarTower.of_algebraMap_eq' (by
    ext a; exact (IsFractionRing.lift_algebraMap hφ a).symm)
  have : CharZero O := ⟨fun _ _ h ↦ Nat.cast_injective (R := ℂ) (by simpa using congrArg φ h)⟩
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective O K)
  have hζ_int_O : IsIntegral O (zetaC D) :=
    ⟨Polynomial.X ^ D - 1, Polynomial.monic_X_pow_sub_C 1 hD.ne', by
      simp [Polynomial.eval₂_sub, Polynomial.eval₂_pow, zetaC_pow_eq_one hD]⟩
  let L : IntermediateField K ℂ := IntermediateField.adjoin K ({zetaC D} : Set ℂ)
  have : FiniteDimensional K L :=
    IntermediateField.adjoin.finiteDimensional (hζ_int_O.tower_top (A := K))
  let R := integralClosure O L
  have : IsDedekindDomain R := IsIntegralClosure.isDedekindDomain O K L R
  let toR : O →+* R := algebraMap O R
  let ιR : R →+* ℂ := L.val.toRingHom.comp (integralClosure O L).val.toRingHom
  have hιR : Function.Injective ιR := Subtype.val_injective.comp Subtype.val_injective
  have hcomp : ιR.comp toR = φ := by ext a; rfl
  have hζ_in_R : ∃ r : R, ιR r = zetaC D := by
    let zL : L := ⟨zetaC D, IntermediateField.subset_adjoin K _ rfl⟩
    have hzL_int : IsIntegral O zL :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O L ℂ) Subtype.val_injective).mp hζ_int_O
    exact ⟨⟨zL, hzL_int⟩, rfl⟩
  have hsub : Subring.closure ({zetaC D} : Set ℂ) ≤ ιR.range :=
    Subring.closure_le.mpr (Set.singleton_subset_iff.mpr hζ_in_R)
  let N_R : FormalQSeries F M R := ⟨fun ν ↦ (hsub (hN₀_mem ν)).choose⟩
  let D_R : FormalQSeries F M R := ⟨fun ν ↦ (hsub (hD₀_mem ν)).choose⟩
  have hNR_eq : TateCuspData.mapFormalQSeries ιR N_R = N₀ :=
    FormalQSeries.ext (funext fun ν ↦ (hsub (hN₀_mem ν)).choose_spec)
  have hDR_eq : TateCuspData.mapFormalQSeries ιR D_R = D₀ :=
    FormalQSeries.ext (funext fun ν ↦ (hsub (hD₀_mem ν)).choose_spec)
  have hDR_ne : D_R ≠ 0 := fun h0 ↦ hD₀ (by rw [← hDR_eq, h0, map_zero])
  have hcap : ∀ z : ℂ, (∃ r : R, ιR r = z) → (∃ a b : O, b ≠ 0 ∧ z * φ b = φ a) → ∃ o : O, φ o = z := by
    rintro z ⟨r, rfl⟩ ⟨a, b, hb, hab⟩
    let q : K := algebraMap O K a / algebraMap O K b
    have hq_eq : φK q = ιR r := by
      dsimp only [q]; rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
        ← hab, mul_div_cancel_right₀ _ ((map_ne_zero_iff φ hφ).mpr hb)]
    have hqL : algebraMap K L q = r.1 := Subtype.ext hq_eq
    have hq_int : IsIntegral O q :=
      (isIntegral_algHom_iff (IsScalarTower.toAlgHom O K L) (algebraMap K L).injective).mp
        (by change IsIntegral O (algebraMap K L q); rw [hqL]; exact r.2)
    obtain ⟨o, ho⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq_int
    exact ⟨o, by rw [← hq_eq, ← ho, IsFractionRing.lift_algebraMap]⟩
  exact exists_integral_dvr_of_pow_and_dedekind_ratio φ hφ toR ιR hιR hcomp hcap hf hN hpow
    (N₀ := N_R) (c_b := c_b) hDR_ne (by rw [hDR_eq, hNR_eq]; exact hrat)

end CyclotomicDVRDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
