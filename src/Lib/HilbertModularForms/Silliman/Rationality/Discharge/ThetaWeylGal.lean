module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylGalAug
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Full `Gal(K_ext / ℚ)` Reciprocity of `extE21QSeries` (`ThetaWeylGal`)

Proves `tw_branch_gal`, `ev_branch_gal`, `sep_one_gal`, and the unified theorem
`extE21QSeries_gal` across all 4 branches of `ExtIndex ep`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section RemainingBranches

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

omit [NumberField.IsTotallyReal F] in
private lemma two_mul_tw0_mem (δ : RMTwoTorsionIndex (P.t cl)) :
    2 * rmTwoTorsionLift0 (P.t cl) δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  classical
  dsimp only [rmTwoTorsionLift0]; split_ifs
  · rw [mul_zero]; exact Submodule.zero_mem _
  · have h : (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (Quotient.out δ.1 : rmHalfIdeal0 F).2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

omit [NumberField.IsTotallyReal F] in
private lemma two_mul_tw1_mem_lat1 (δ : RMTwoTorsionIndex (P.t cl)) :
    2 * rmTwoTorsionLift1 (P.t cl) δ ∈ rmLatIdeal1 (P.t cl) := by
  classical
  dsimp only [rmTwoTorsionLift1]; split_ifs
  · rw [mul_zero]; exact zero_mem _
  · have h : (Quotient.out δ.2 : rmHalfIdeal1 (P.t cl)).1 ∈
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
          (TauCeti.HilbertModular.polarizationCoordinateIdeal (P.t cl) : FractionalIdeal (𝓞 F)⁰ F) :=
      (Quotient.out δ.2 : rmHalfIdeal1 (P.t cl)).2
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, hz, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma tw_branch_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inl (Sum.inr ()))) =
      FormalQSeries.constHom (ιO_ext ep (galPhaseUnit ep σ_ext (Sum.inl (Sum.inr ())) : O_ext ep)) *
        extE21QSeries ep (extE21Lattice ep M_W) M_W c (galIndexPerm ep σ_ext (Sum.inl (Sum.inr ()))) := by
  obtain ⟨t, ht⟩ : Odd c_σ := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ c_σ := fun h ↦ absurd (Nat.dvd_gcd h hyp.hEven.two_dvd) (by rw [hyp.hcop.gcd_eq_one]; norm_num)
    omega)
  rw [galIndexPerm_augE0, galPhaseUnit_augE0, Units.val_one, map_one, map_one FormalQSeries.constHom, one_mul]
  let _inst := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex (P.t cl))
  let he_tp : NumberField.IsTotallyPositive ep.e := ep.he.2.1
  let d_tw := 2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F
  have hL : extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inl (Sum.inr ())) =
      (∏ δ : RMTwoTorsionIndex (P.t cl), (Polynomial.X - Polynomial.C (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
        ((ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ) ((ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ)
        ((c_σ : F) * c) (extE21Lattice ep M_W) ^ 4))).coeff d_tw := rfl
  have hR : extE21QSeries ep (extE21Lattice ep M_W) M_W c (Sum.inl (Sum.inr ())) =
      (∏ δ : RMTwoTorsionIndex (P.t cl), (Polynomial.X - Polynomial.C (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
        ((ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ) ((ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ)
        c (extE21Lattice ep M_W) ^ 4))).coeff d_tw := rfl
  rw [hL, hR, ← Polynomial.coeff_map, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hprod : (∏ δ : RMTwoTorsionIndex (P.t cl), (Polynomial.X - Polynomial.C
        (TateCuspData.mapFormalQSeries (σ_ℂ : ℂ →+* ℂ) (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
          ((ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ) ((ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ)
          ((c_σ : F) * c) (extE21Lattice ep M_W) ^ 4)))) =
      ∏ δ : RMTwoTorsionIndex (P.t cl), (Polynomial.X - Polynomial.C
        (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
          ((ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ) ((ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ)
          c (extE21Lattice ep M_W) ^ 4)) := by
    refine Finset.prod_congr rfl fun δ _ ↦ ?_; congr 2
    let a := (ep.r' : F) * rmTwoTorsionLift0 (P.t cl) δ
    let b := (ep.r' : F) * rmTwoTorsionLift1 (P.t cl) δ
    let δ_b := (1 - (c_σ : F)) * b
    have hbσ : b = (c_σ : F) * b + δ_b := by dsimp only [δ_b]; ring
    have hδb : ((1 : ℕ) : F) * ep.e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [Nat.cast_one, one_mul]; refine e_mul_lat1_mem_dual ep ?_
      rw [show δ_b = (-(t * ep.r' : ℤ)) • (2 * rmTwoTorsionLift1 (P.t cl) δ) by
        dsimp only [δ_b, b]; rw [zsmul_eq_mul]; push_cast [ht]; ring]
      exact (rmLatIdeal1 (P.t cl)).smul_mem _ (two_mul_tw1_mem_lat1 δ)
    have h1mem : (1 : ℕ) ∈ ({1, 4} : Finset ℕ) := Finset.mem_insert_self 1 _
    have hsh := e21ThetaQSeries_gal_shift hyp.hD hyp.hEven hyp.hζσ hyp.hcop he_tp one_ne_zero
      hyp.hMW hyp.hMW_D hyp.hM0W_D (extE21Lattice ep M_W) hbσ (hyp.hb _ (mem_extAllBFam_tw ep δ) 1 h1mem)
      hδb (hyp.ha _ (mem_extAllAFam_tw ep δ)) (hyp.hc1 1 h1mem)
      (hyp.hcross _ (mem_extAllBFam_tw ep δ) 1 h1mem) (hyp.hD_quad _ (mem_extAllBFam_tw ep δ) 1 h1mem)
    have h4_mem : 4 * (((1 : ℕ) : F) * ep.e * a * δ_b) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show 4 * (((1 : ℕ) : F) * ep.e * a * δ_b) =
          ((-(2 * (t : ℤ) * ep.r' * ep.r' : ℤ) : ℤ) : F) *
            ((2 * rmTwoTorsionLift0 (P.t cl) δ) * (ep.e * (2 * rmTwoTorsionLift1 (P.t cl) δ))) by
        dsimp only [δ_b, a, b]; push_cast [ht]; ring]
      have htw_prod := FractionalIdeal.mul_mem_mul (two_mul_tw0_mem δ) (e_mul_lat1_mem_dual ep (two_mul_tw1_mem_lat1 δ))
      rw [one_mul] at htw_prod
      exact dual_intCast_smul_mem htw_prod _
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp h4_mem 1 (FractionalIdeal.one_mem_one _)
    rw [map_pow, hsh, mul_pow, ← map_pow FormalQSeries.constHom]
    have hE4 : Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((1 : ℕ) : F) * ep.e * a * δ_b) : ℂ)) ^ 4 = 1 := by
      rw [← Complex.exp_natCast_mul, show ((4 : ℕ) : ℂ) * (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
            (realEmb w (((1 : ℕ) : F) * ep.e * a * δ_b) : ℂ)) = -(2 * Real.pi * Complex.I) * ∑ w : InfinitePlace F,
            (realEmb w (4 * (((1 : ℕ) : F) * ep.e * a * δ_b)) : ℂ) by
          simp_rw [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_ofNat, ← Finset.mul_sum]; ring]
      have htrC' : ∑ w : InfinitePlace F, (realEmb w (4 * (((1 : ℕ) : F) * ep.e * a * δ_b)) : ℂ) = (k : ℂ) := by
        have hkR : ((k : ℤ) : ℝ) = Algebra.trace ℚ F (4 * (((1 : ℕ) : F) * ep.e * a * δ_b)) := by
          exact_mod_cast (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = _)
        rw [← sum_realEmb_eq_trace] at hkR; simpa [Complex.ofReal_sum] using (congrArg Complex.ofReal hkR).symm
      rw [htrC', show -(2 * Real.pi * Complex.I) * (k : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    rw [hE4, map_one, one_mul]
  rw [hprod]

private lemma ev_branch_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    (hc_mod : c_σ ≡ galCycloChar ep σ_ext [MOD m_ext ep])
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inr (Sum.inl s))) =
      FormalQSeries.constHom (ιO_ext ep (galPhaseUnit ep σ_ext (Sum.inr (Sum.inl s)) : O_ext ep)) *
        extE21QSeries ep (extE21Lattice ep M_W) M_W c (galIndexPerm ep σ_ext (Sum.inr (Sum.inl s))) := by
  let N2 := extEvenLevel F 𝔫
  let M_ev := extEvenPhaseOrder ep
  let k_ext : ℤ := (galCycloChar ep σ_ext : ℤ)
  have hs2_eq : (c_σ : ℤ) • s.2 = k_ext • s.2 :=
    zsmul_eq_of_modEq_order ep (extEvenPhaseOrder_dvd_m_ext ep) (evenPhaseOrder_nsmul_zero ep) hc_mod s.2
  let s_σ : RMLevelIndex (P.t cl) ep.e N2 := (s.1, k_ext • s.2)
  have hu0_eq : rmLevelU0 (P.t cl) ep.e N2 s_σ = rmLevelU0 (P.t cl) ep.e N2 s := rfl
  let δ_b := rmLevelU1 (P.t cl) ep.e N2 s_σ - (c_σ : ℤ) • rmLevelU1 (P.t cl) ep.e N2 s
  have hδb_lat : δ_b ∈ rmLatIdeal1 (P.t cl) := by
    change (if k_ext • s.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N2 (k_ext • s.2)) -
      (c_σ : ℤ) • (if s.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N2 s.2) ∈ rmLatIdeal1 (P.t cl)
    rw [← hs2_eq]; exact dualIndex1_lift_sub_mem ep s.2 (c_σ : ℤ)
  have hδb : ((4 : ℕ) : F) * ep.e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Nat.cast_ofNat, show (4 : F) * ep.e * δ_b = ((4 : ℤ) : F) * (ep.e * δ_b) by push_cast; ring]
    exact dual_intCast_smul_mem (e_mul_lat1_mem_dual ep hδb_lat) 4
  have hbσ : rmLevelU1 (P.t cl) ep.e N2 s_σ = (c_σ : F) * rmLevelU1 (P.t cl) ep.e N2 s + δ_b := by
    dsimp only [δ_b]; rw [zsmul_eq_mul, Int.cast_natCast]; ring
  have h4mem : (4 : ℕ) ∈ ({1, 4} : Finset ℕ) := by simp
  have hsh := e21ThetaQSeries_gal_shift hyp.hD hyp.hEven hyp.hζσ hyp.hcop ep.he.2.1 (by norm_num)
    hyp.hMW hyp.hMW_D hyp.hM0W_D (extE21Lattice ep M_W) hbσ (hyp.hb _ (mem_extAllBFam_ev ep s) 4 h4mem)
    hδb (hyp.ha _ (mem_extAllAFam_ev ep s)) (hyp.hc1 4 h4mem)
    (hyp.hcross _ (mem_extAllBFam_ev ep s_σ) 4 h4mem) (hyp.hD_quad _ (mem_extAllBFam_ev ep s) 4 h4mem)
  have hev_dual (t : RMLevelIndex (P.t cl) ep.e N2) :
      4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t * rmLevelU1 (P.t cl) ep.e N2 t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hN2F : (N2 : F) ≠ 0 := Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)
    have hu0_P : ((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      have h : rmLevelU0 (P.t cl) ep.e N2 t ∈ rmDualIdeal0 (P.t cl) ep.e N2 := by
        by_cases ht : t.1 = 0 <;> simp [rmLevelU0, ht, rmThetaLift_mem]
      rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
      obtain ⟨p, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
    have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ * (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      (polDegree_mul_inv_e_P_le (P.t cl) ep.he) (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hu0_P)
    have hu1_dual : ((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h : rmLevelU1 (P.t cl) ep.e N2 t ∈ rmDualIdeal1 ep.e N2 := by
        by_cases ht : t.2 = 0 <;> simp [rmLevelU1, ht]; exact (Quotient.out t.2 : rmDualIdeal1 ep.e N2).2
      rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
      obtain ⟨z, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero hN2F he0), one_mul]
    rw [show 4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 t * rmLevelU1 (P.t cl) ep.e N2 t =
        ((4 : ℤ) : F) * (((polDegree (P.t cl) ep.e : F) * ep.e⁻¹ * (((N2 : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N2 t)) *
          (((N2 : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N2 t)) by dsimp only [M_ev, extEvenPhaseOrder]; push_cast; field_simp [hN2F, he0]; ring]
    exact dual_intCast_smul_mem (by simpa only [one_mul] using FractionalIdeal.mul_mem_mul h1 hu1_dual) 4
  have hsplit : (M_ev : F) * (((4 : ℕ) : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * δ_b) =
      4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s_σ * rmLevelU1 (P.t cl) ep.e N2 s_σ -
      ((c_σ : ℤ) : F) * (4 * (M_ev : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * rmLevelU1 (P.t cl) ep.e N2 s) := by
    dsimp only [δ_b]; rw [hu0_eq, zsmul_eq_mul]; push_cast; ring
  have hMev_mem : (M_ev : F) * (((4 : ℕ) : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * δ_b) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hsplit]; exact Submodule.sub_mem _ (hev_dual s_σ) (dual_intCast_smul_mem (hev_dual s) _)
  have hnum : (Algebra.trace ℚ F ((M_ev : F) * (((4 : ℕ) : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * δ_b))).num =
      evConstDelta ep s (c_σ : ℤ) := by
    rw [hsplit, rat_num_sub_of_mem_dual (hev_dual s_σ) (hev_dual s) (c_σ : ℤ)]
    dsimp only [evConstDelta, s_σ]; rw [hs2_eq]
  have hE : Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((4 : ℕ) : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * δ_b) : ℂ)) =
      ιO_ext ep (ζ_ev_ext ep ^ (-evConstDelta ep s (c_σ : ℤ)) : (O_ext ep)ˣ) := by
    rw [exp_neg_trace_eq_zeta_zpow _ (Nat.pos_of_ne_zero (extEvenPhaseOrder_ne_zero ep)) hMev_mem, hnum]
    change _ = ((Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep ^ (-evConstDelta ep s (c_σ : ℤ))) : ℂˣ) : ℂ)
    rw [map_zpow, show Units.map (ιO_ext ep).toMonoidHom (ζ_ev_ext ep) = zetaEvenComplex ep from
      Units.ext (hζ_ev_ext ep), Units.val_zpow_eq_zpow_val]; rfl
  have hunit_eq : (ζ_ev_ext ep ^ (-evConstDelta ep s (c_σ : ℤ))) ^ (4 * 2 ^ Module.finrank ℚ F) =
      galPhaseUnit ep σ_ext (Sum.inr (Sum.inl s)) := by
    have hpow_mod : ζ_ev_ext ep ^ (-evConstDelta ep s (c_σ : ℤ)) = ζ_ev_ext ep ^ (-evConstDelta ep s k_ext) := by
      dsimp only [evConstDelta]; rw [hs2_eq, neg_sub, sub_eq_add_neg, zpow_add]
      conv_rhs => rw [neg_sub, sub_eq_add_neg, zpow_add]
      let e₀ : ℤ := (Algebra.trace ℚ F (4 * (M_ev : F) * ep.e *
        rmLevelU0 (P.t cl) ep.e N2 s * rmLevelU1 (P.t cl) ep.e N2 s)).num
      have hu₀ : (ζ_ev_ext ep ^ e₀) ^ M_ev = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_ev_order_eq ep, one_zpow]
      have hsub_pow : ζ_ev_ext ep ^ (e₀ * (c_σ : ℤ)) = ζ_ev_ext ep ^ (e₀ * k_ext) := by
        simpa only [zpow_mul] using
          zpow_unit_eq_of_modEq_m_ext ep (extEvenPhaseOrder_dvd_m_ext ep) hu₀ hc_mod
      congr 1; convert hsub_pow using 2 <;> (dsimp only [e₀]; ring)
    dsimp only [galPhaseUnit]; rw [hpow_mod, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast [k_ext]; ring
  have hperm_eq : galIndexPerm ep σ_ext (Sum.inr (Sum.inl s)) = Sum.inr (Sum.inl s_σ) := rfl
  have he_tp : NumberField.IsTotallyPositive ep.e := ep.he.2.1
  have hsh' : TateCuspData.mapFormalQSeries (σ_ℂ : ℂ →+* ℂ) (e21ThetaQSeries ep.e he_tp 4 M_W (by norm_num)
        (rmLevelU0 (P.t cl) ep.e N2 s) (rmLevelU1 (P.t cl) ep.e N2 s) ((c_σ : F) * c) (extE21Lattice ep M_W)) =
      FormalQSeries.constHom (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((4 : ℕ) : F) * ep.e * rmLevelU0 (P.t cl) ep.e N2 s * δ_b) : ℂ))) *
        e21ThetaQSeries ep.e he_tp 4 M_W (by norm_num)
          (rmLevelU0 (P.t cl) ep.e N2 s) (rmLevelU1 (P.t cl) ep.e N2 s_σ) c (extE21Lattice ep M_W) := hsh
  rw [hperm_eq, show extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inr (Sum.inl s)) =
        e21ThetaQSeries ep.e he_tp 4 M_W (by norm_num) (rmLevelU0 (P.t cl) ep.e N2 s)
          (rmLevelU1 (P.t cl) ep.e N2 s) ((c_σ : F) * c) (extE21Lattice ep M_W) ^ (4 * 2 ^ Module.finrank ℚ F) from rfl,
    show extE21QSeries ep (extE21Lattice ep M_W) M_W c (Sum.inr (Sum.inl s_σ)) =
        e21ThetaQSeries ep.e he_tp 4 M_W (by norm_num) (rmLevelU0 (P.t cl) ep.e N2 s_σ)
          (rmLevelU1 (P.t cl) ep.e N2 s_σ) c (extE21Lattice ep M_W) ^ (4 * 2 ^ Module.finrank ℚ F) from rfl,
    map_pow, hsh', hE, hu0_eq, mul_pow, ← map_pow FormalQSeries.constHom,
    ← map_pow (ιO_ext ep), ← Units.val_pow_eq_pow_val, hunit_eq]

private lemma sep_one_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    (hc_mod : c_σ ≡ galCycloChar ep σ_ext [MOD m_ext ep]) (j : ExtLevelPair ep)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    let j_σ := twistLevelPair j (galCycloChar ep σ_ext : ℤ)
    TateCuspData.mapFormalQSeries σ_ℂ
        (e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
          (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j)
          (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j) ((c_σ : F) * c) (extE21Lattice ep M_W)) =
      FormalQSeries.constHom (ιO_ext ep (ζ_sep_ext ep ^ (-sepBaseConstDelta ep j (galCycloChar ep σ_ext : ℤ)) : (O_ext ep)ˣ)) *
        e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
          (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j_σ)
          (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j_σ) c (extE21Lattice ep M_W) := by
  let k_ext : ℤ := (galCycloChar ep σ_ext : ℤ)
  let j_σ := twistLevelPair j k_ext
  have hrb : ep.r * ep.r * 1 ≠ 0 := mul_ne_zero (mul_ne_zero ep.hr.pos.ne' ep.hr.pos.ne') one_ne_zero
  have hrc : ep.r ^ ep.i * (ep.r * ep.r * 1) ≠ 0 := mul_ne_zero (pow_ne_zero _ ep.hr.pos.ne') hrb
  have hdvd_b : ep.r * ep.r * 1 * polDegree (P.t cl) ep.e ∣ m_ext ep :=
    dvd_trans ⟨4 * ep.r ^ (2 * ep.i), by dsimp [extSepPhaseOrder, ExtParams.r']; ring⟩ (extSepPhaseOrder_dvd_m_ext ep)
  have hdvd_c : ep.r ^ ep.i * (ep.r * ep.r * 1) * polDegree (P.t cl) ep.e ∣ m_ext ep :=
    dvd_trans ⟨4 * ep.r ^ ep.i, by dsimp [extSepPhaseOrder, ExtParams.r']; ring⟩ (extSepPhaseOrder_dvd_m_ext ep)
  have hj1_eq : (c_σ : ℤ) • j.1.2 = k_ext • j.1.2 :=
    zsmul_eq_of_modEq_order ep hdvd_b (dualIndex1_nsmul_zero ep hrb) hc_mod j.1.2
  have hj2_eq : (c_σ : ℤ) • j.2.2 = k_ext • j.2.2 :=
    zsmul_eq_of_modEq_order ep hdvd_c (dualIndex1_nsmul_zero ep hrc) hc_mod j.2.2
  have htw_eq : twistLevelPair j (c_σ : ℤ) = j_σ := by dsimp only [twistLevelPair, j_σ]; rw [hj1_eq, hj2_eq]
  have ha0 : rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j_σ = rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j := rfl
  let δ_b := rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j_σ - (c_σ : ℤ) • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j
  have hδb : ((1 : ℕ) : F) * ep.e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Nat.cast_one, one_mul]; refine e_mul_lat1_mem_dual ep ?_
    rw [show δ_b = rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair j (c_σ : ℤ)) -
        (c_σ : ℤ) • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j by rw [htw_eq]]
    have hsum : rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i (twistLevelPair j (c_σ : ℤ)) -
        (c_σ : ℤ) • rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j =
        (ep.r : ℤ) • (((if (c_σ : ℤ) • j.2.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ ((c_σ : ℤ) • j.2.2)) -
          (c_σ : ℤ) • (if j.2.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ j.2.2)) +
          ((if (c_σ : ℤ) • j.1.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ ((c_σ : ℤ) • j.1.2)) -
          (c_σ : ℤ) • (if j.1.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e _ j.1.2))) := by
      dsimp only [twistLevelPair]
      change (ep.r : F) * (_ + _) - (c_σ : ℤ) • ((ep.r : F) * (_ + _)) = _
      simp only [zsmul_eq_mul, Int.cast_natCast]; ring
    rw [hsum]
    exact (rmLatIdeal1 (P.t cl)).smul_mem _ (add_mem (dualIndex1_lift_sub_mem ep j.2.2 _)
      (dualIndex1_lift_sub_mem ep j.1.2 _))
  have hbσ : rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j_σ =
      (c_σ : F) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j + δ_b := by
    dsimp only [δ_b]; rw [zsmul_eq_mul, Int.cast_natCast]; ring
  have h1mem : (1 : ℕ) ∈ ({1, 4} : Finset ℕ) := Finset.mem_insert_self 1 _
  have hsh := e21ThetaQSeries_gal_shift hyp.hD hyp.hEven hyp.hζσ hyp.hcop ep.he.2.1 one_ne_zero
    hyp.hMW hyp.hMW_D hyp.hM0W_D (extE21Lattice ep M_W) hbσ (hyp.hb _ (mem_extAllBFam_sep ep j) 1 h1mem)
    hδb (hyp.ha _ (mem_extAllAFam_sep ep j)) (hyp.hc1 1 h1mem)
    (hyp.hcross _ (mem_extAllBFam_sep ep j_σ) 1 h1mem) (hyp.hD_quad _ (mem_extAllBFam_sep ep j) 1 h1mem)
  let M_sep := extSepPhaseOrder ep
  have hsep_dual (t : ExtLevelPair ep) : (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t *
      rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hmul : (2 * (ep.r' : F)) * ep.e = 2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e := by
      dsimp only [ExtParams.r']; push_cast; ring
    have hne : (2 * (↑ep.r ^ ep.i * ↑ep.r) * (↑(1 : ℕ) : F) * ep.e : F) ≠ 0 :=
      hmul ▸ mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr ep.hr'.pos.ne')) he0
    obtain ⟨h0, h1⟩ := rmLevelAbChar_mem (P.t cl) ep.he one_ne_zero ep.hr.pos.ne' ep.i t
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h0 h1
    have ha_P : (2 * (ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨p, _, hy⟩ := h0; rwa [hmul, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hb_dual : (2 * (ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨q, _, hy⟩ := h1; rwa [hmul, hy, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
    have hp1 := (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
      (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) ha_P)
    have hm := FractionalIdeal.mul_mem_mul hp1 hb_dual; rw [one_mul] at hm
    rwa [show (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ *
        ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t) *
        ((2 * (ep.r' : F) * ep.e) * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t) =
        (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i t * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i t by
      dsimp only [M_sep, extSepPhaseOrder]; push_cast; field_simp [he0]; ring] at hm
  have hsplit : (M_sep : F) * (((1 : ℕ) : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j * δ_b) =
      (M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j_σ * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j_σ -
      ((c_σ : ℤ) : F) * ((M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j * rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j) := by
    dsimp only [δ_b]; rw [ha0, zsmul_eq_mul]; push_cast; ring
  have hMsep_mem : (M_sep : F) * (((1 : ℕ) : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j * δ_b) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hsplit]; exact Submodule.sub_mem _ (hsep_dual j_σ) (dual_intCast_smul_mem (hsep_dual j) _)
  have hnum : (Algebra.trace ℚ F ((M_sep : F) * (((1 : ℕ) : F) * ep.e *
        rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j * δ_b))).num = sepBaseConstDelta ep j (c_σ : ℤ) := by
    rw [hsplit, rat_num_sub_of_mem_dual (hsep_dual j_σ) (hsep_dual j) (c_σ : ℤ)]
    dsimp only [sepBaseConstDelta, M_sep]; rw [htw_eq]
  have hpow_mod : ζ_sep_ext ep ^ (-sepBaseConstDelta ep j (c_σ : ℤ)) =
      ζ_sep_ext ep ^ (-sepBaseConstDelta ep j k_ext) := by
    dsimp only [sepBaseConstDelta]; rw [htw_eq, neg_sub, sub_eq_add_neg, zpow_add]
    conv_rhs => rw [neg_sub, sub_eq_add_neg, zpow_add]
    let e₀ : ℤ := (Algebra.trace ℚ F ((M_sep : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j *
      rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j)).num
    have hu₀ : (ζ_sep_ext ep ^ e₀) ^ M_sep = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_sep_order_eq ep, one_zpow]
    have hsub_pow : ζ_sep_ext ep ^ (e₀ * (c_σ : ℤ)) = ζ_sep_ext ep ^ (e₀ * k_ext) := by
      simpa only [zpow_mul] using
        zpow_unit_eq_of_modEq_m_ext ep (extSepPhaseOrder_dvd_m_ext ep) hu₀ hc_mod
    congr 1; convert hsub_pow using 2 <;> (dsimp only [e₀]; ring)
  have he_tp : NumberField.IsTotallyPositive ep.e := ep.he.2.1
  have hsh' : TateCuspData.mapFormalQSeries (σ_ℂ : ℂ →+* ℂ)
        (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
          (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j)
          (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j) ((c_σ : F) * c) (extE21Lattice ep M_W)) =
      FormalQSeries.constHom (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((1 : ℕ) : F) * ep.e * rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j * δ_b) : ℂ))) *
        e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
          (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i j_σ)
          (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i j_σ) c (extE21Lattice ep M_W) := hsh
  rw [hsh', exp_neg_trace_eq_zeta_zpow _ (Nat.pos_of_ne_zero (extSepPhaseOrder_ne_zero ep)) hMsep_mem, hnum]
  have hζ_eq : Complex.exp (2 * Real.pi * Complex.I / (M_sep : ℂ)) ^ (-sepBaseConstDelta ep j (c_σ : ℤ)) =
      ιO_ext ep (ζ_sep_ext ep ^ (-sepBaseConstDelta ep j k_ext) : (O_ext ep)ˣ) := by
    rw [← hpow_mod]; dsimp only [M_sep]
    symm
    change ((Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep ^ (-sepBaseConstDelta ep j (c_σ : ℤ))) : ℂˣ) : ℂ) = _
    rw [map_zpow, show Units.map (ιO_ext ep).toMonoidHom (ζ_sep_ext ep) = zetaSepComplex ep from
      Units.ext (hζ_sep_ext ep), Units.val_zpow_eq_zpow_val]
    dsimp only [zetaSepComplex]; rw [Units.val_mk0]
  rw [hζ_eq]

theorem extE21QSeries_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    (hc_mod : c_σ ≡ galCycloChar ep σ_ext [MOD m_ext ep]) (k : ExtIndex ep)
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) k) =
      FormalQSeries.constHom (ιO_ext ep (galPhaseUnit ep σ_ext k : O_ext ep)) *
        extE21QSeries ep (extE21Lattice ep M_W) M_W c (galIndexPerm ep σ_ext k) := by
  rcases k with (s | ⟨⟩) | s | p
  · exact aug_branch_gal ep σ_ext hyp hc_mod s
  · exact tw_branch_gal ep σ_ext hyp
  · exact ev_branch_gal ep σ_ext hyp hc_mod s
  · have h1 := sep_one_gal ep σ_ext hyp hc_mod p.1
    have h2 := sep_one_gal ep σ_ext hyp hc_mod p.2
    have hperm : galIndexPerm ep σ_ext (Sum.inr (Sum.inr p)) =
        Sum.inr (Sum.inr (twistLevelPair p.1 (galCycloChar ep σ_ext : ℤ),
          twistLevelPair p.2 (galCycloChar ep σ_ext : ℤ))) := rfl
    have hunit : ((ζ_sep_ext ep ^ (-sepBaseConstDelta ep p.1 (galCycloChar ep σ_ext : ℤ))) *
        (ζ_sep_ext ep ^ (-sepBaseConstDelta ep p.2 (galCycloChar ep σ_ext : ℤ))) ^
          (4 * 2 ^ Module.finrank ℚ F - 1)) =
        galPhaseUnit ep σ_ext (Sum.inr (Sum.inr p)) := by
      dsimp only [galPhaseUnit]; rw [← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1; ring
    let th := fun (q : ExtLevelPair ep) (d : F) ↦ e21ThetaQSeries ep.e ep.he.2.1 1 M_W one_ne_zero
      (rmLevelAbChar0 (P.t cl) ep.e 1 ep.r ep.i q) (rmLevelAbChar1 (P.t cl) ep.e 1 ep.r ep.i q) d (extE21Lattice ep M_W)
    rw [hperm, show extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inr (Sum.inr p)) =
        th p.1 ((c_σ : F) * c) * th p.2 ((c_σ : F) * c) ^ (4 * 2 ^ Module.finrank ℚ F - 1) from rfl,
      show extE21QSeries ep (extE21Lattice ep M_W) M_W c
          (Sum.inr (Sum.inr (twistLevelPair p.1 ↑(galCycloChar ep σ_ext), twistLevelPair p.2 ↑(galCycloChar ep σ_ext)))) =
        th (twistLevelPair p.1 ↑(galCycloChar ep σ_ext)) c *
        th (twistLevelPair p.2 ↑(galCycloChar ep σ_ext)) c ^ (4 * 2 ^ Module.finrank ℚ F - 1) from rfl,
      map_mul, map_pow, h1, h2, mul_pow, ← map_pow FormalQSeries.constHom,
      mul_mul_mul_comm, ← map_mul FormalQSeries.constHom, ← map_pow (ιO_ext ep),
      ← map_mul (ιO_ext ep), ← Units.val_pow_eq_pow_val, ← Units.val_mul, hunit]

end RemainingBranches

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
