module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCoord
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylExt
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaComplexGalLift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Weyl Galois Reciprocity Base & Augmented Branch (`ThetaWeylGalAug`)

Bundles the universal `E₂₁(c)` Galois reciprocity hypotheses into `E21ModHyp`, provides shared
root-of-unity and dual-lattice helpers, and proves `aug_branch_gal` for `Sum.inl (Sum.inl s)`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section WeylGalHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

/-- Universal parameter package for `E₂₁(c)` Galois reciprocity at `(M₀, M_W, D, c_σ, c)`. -/
structure E21ModHyp (ep : ExtParams P 𝔫 cl) (σ_ℂ : ℂ ≃+* ℂ)
    (M₀ M_W D c_σ : ℕ) (c : F) : Prop where
  hD : 0 < D
  hEven : Even D
  hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
    Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ
  hcop : Nat.Coprime c_σ D
  hmD : m_ext ep ∣ D
  hMW : 0 < M_W
  hMW_D : M_W ∣ (D / 2)
  hM0W_D : M₀ * M_W ∣ D
  hb : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ),
    (M₀ : F) * ((n : F) * ep.e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  ha : ∀ a ∈ extAllAFam ep, (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F)
  hc1 : ∀ n ∈ ({1, 4} : Finset ℕ),
    (M_W : F) ^ 2 * c * (2 * (n : F) * ep.e)⁻¹ * 1 ∈
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
  hcross : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
    ((r₀ : F) - (n : F) * ep.e * b) * (M_W : F) * c * ((n : F) * ep.e)⁻¹ ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) *
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))⁻¹
  hD_quad : ∀ b ∈ extAllBFam ep, ∀ n ∈ ({1, 4} : Finset ℕ), ∀ r₀ : dualOneZ F,
    ((D / 2 : ℕ) : F) * (((r₀ : F) - (n : F) * ep.e * b) ^ 2 / ((n : F) * ep.e) * c) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)

lemma zsmul_eq_of_modEq_order {A : Type*} [AddCommGroup A] (ep : ExtParams P 𝔫 cl)
    {M : ℕ} (hM_dvd : M ∣ m_ext ep) (hM_kill : ∀ a : A, (M : ℤ) • a = 0)
    {c₁ c₂ : ℕ} (hc : c₁ ≡ c₂ [MOD m_ext ep]) (x : A) :
    (c₁ : ℤ) • x = (c₂ : ℤ) • x := by
  have hdvd : (m_ext ep : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hc.symm)
  obtain ⟨q, hq⟩ := dvd_trans (Int.ofNat_dvd.mpr hM_dvd) hdvd
  rw [show (c₁ : ℤ) = (c₂ : ℤ) + (M : ℤ) * q by linear_combination hq,
    add_zsmul, mul_zsmul, zsmul_comm, hM_kill x, smul_zero, add_zero]

lemma zpow_unit_eq_of_modEq_m_ext (ep : ExtParams P 𝔫 cl) {u : (O_ext ep)ˣ} {d : ℕ}
    (hd : d ∣ m_ext ep) (hu : u ^ d = 1) {c₁ c₂ : ℕ} (hc : c₁ ≡ c₂ [MOD m_ext ep]) :
    u ^ (c₁ : ℤ) = u ^ (c₂ : ℤ) := by
  have hdvd : (d : ℤ) ∣ (c₁ : ℤ) - (c₂ : ℤ) :=
    dvd_trans (Int.ofNat_dvd.mpr hd) (Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hc.symm))
  obtain ⟨q, hq⟩ := hdvd
  have hd1 : u ^ (d : ℤ) = 1 := by rw [zpow_natCast, hu]
  rw [show (c₁ : ℤ) = (c₂ : ℤ) + (d : ℤ) * q by linear_combination hq,
    zpow_add, zpow_mul, hd1, one_zpow, mul_one]

omit [NumberField.IsTotallyReal F] in
lemma dual_intCast_smul_mem {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) (c : ℤ) :
    (c : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [show (c : F) * x = ((c : 𝓞 F) : F) * x by simp, ← Algebra.smul_def]
  exact Submodule.smul_mem _ (c : 𝓞 F) hx

lemma exp_neg_trace_eq_zeta_zpow (t : F) {M : ℕ} (hM : 0 < M)
    (ht : (M : F) * t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w t : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^
        (-(Algebra.trace ℚ F ((M : F) * t)).num) := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1
    (FractionalIdeal.one_mem_one _)
  have htr : ((Algebra.trace ℚ F ((M : F) * t)).num : ℚ) = Algebra.trace ℚ F ((M : F) * t) := by
    rw [← (by simpa [Algebra.traceForm_apply] using hk : (k : ℚ) = Algebra.trace ℚ F ((M : F) * t)),
      Rat.num_intCast]
  have htrC : (((Algebra.trace ℚ F ((M : F) * t)).num : ℤ) : ℂ) =
      (M : ℂ) * ∑ w : InfinitePlace F, (realEmb w t : ℂ) := by
    have hq : ((Algebra.trace ℚ F ((M : F) * t)).num : ℚ) = (M : ℚ) * Algebra.trace ℚ F t := by
      rw [htr, show (M : F) * t = (M : ℚ) • t by rw [Rat.smul_def, Rat.cast_natCast], map_smul, smul_eq_mul]
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) hq; push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [← Complex.exp_intCast_mul]; congr 1; push_cast; rw [htrC]; field_simp [hMC]

omit [NumberField.IsTotallyReal F] in
lemma rat_num_sub_of_mem_dual {x y : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hy : y ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) (c : ℤ) :
    (Algebra.trace ℚ F (x - (c : F) * y)).num =
      (Algebra.trace ℚ F x).num - c * (Algebra.trace ℚ F y).num := by
  have htr (z : F) (hz : z ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
      ((Algebra.trace ℚ F z).num : ℚ) = Algebra.trace ℚ F z := by
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hz 1
      (FractionalIdeal.one_mem_one _)
    have hk' : (k : ℚ) = Algebra.trace ℚ F z := by simpa [Algebra.traceForm_apply] using hk
    rw [← hk', Rat.num_intCast]
  have htr_sub := htr (x - (c : F) * y) (Submodule.sub_mem _ hx (dual_intCast_smul_mem hy c))
  have hxtr := htr x hx; have hytr := htr y hy
  refine Rat.intCast_injective ?_
  have htr_q : (((Algebra.trace ℚ F (x - (c : F) * y)).num : ℤ) : ℚ) =
      ((Algebra.trace ℚ F x).num - c * (Algebra.trace ℚ F y).num : ℤ) := by
    conv_lhs =>
      rw [htr_sub, map_sub, show (c : F) * y = (c : ℚ) • y by rw [Rat.smul_def, Rat.cast_intCast],
        map_smul, smul_eq_mul, ← hxtr, ← hytr]
    push_cast; ring
  exact htr_q

lemma e_mul_lat1_mem_dual (ep : ExtParams P 𝔫 cl) {x : F} (hx : x ∈ rmLatIdeal1 (P.t cl)) :
    ep.e * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hx' : x ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    rwa [← TauCeti.HilbertModular.coe_polarizationCoordinateIdeal]
  have hm := FractionalIdeal.mul_mem_mul ep.he.1 hx'
  rwa [← mul_assoc, mul_inv_cancel₀ (P.t cl).ne_zero, one_mul] at hm

lemma dualIndex1_lift_sub_mem {N : ℕ} (ep : ExtParams P 𝔫 cl)
    (t : RMDualIndex1 (P.t cl) ep.e N) (k : ℤ) :
    (if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
      k • (if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) ∈ rmLatIdeal1 (P.t cl) := by
  have hsub (u : RMDualIndex1 (P.t cl) ep.e N) :
      (if u = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N u) -
        (Quotient.out u : rmDualIdeal1 ep.e N).1 ∈ rmLatIdeal1 (P.t cl) := by
    by_cases hu : u = 0
    · simp only [hu, ↓reduceIte, zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N))).mp
        (by rw [← hu]; exact Quotient.out_eq u)
    · simp only [hu, ↓reduceIte, rmDualLift1, sub_self, zero_mem]
  have hq : (Quotient.out (k • t) : rmDualIdeal1 ep.e N).1 -
      k • (Quotient.out t : rmDualIdeal1 ep.e N).1 ∈ rmLatIdeal1 (P.t cl) := by
    have hmk : Submodule.Quotient.mk (Quotient.out (k • t)) =
        ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N)).mkQ
          (k • (Quotient.out t : rmDualIdeal1 ep.e N)) := by
      have hL : Submodule.Quotient.mk (Quotient.out (k • t)) = k • t := Quotient.out_eq _
      have hR : ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N)).mkQ
          (k • (Quotient.out t : rmDualIdeal1 ep.e N)) = k • t := by
        rw [map_zsmul]; exact congrArg (k • ·) (Quotient.out_eq t)
      exact hL.trans hR.symm
    exact (Submodule.Quotient.eq ((rmLatIdeal1 (P.t cl)).submoduleOf (rmDualIdeal1 ep.e N))).mp hmk
  rw [show (if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
      k • (if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) =
      ((if k • t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k • t)) -
        (Quotient.out (k • t) : rmDualIdeal1 ep.e N).1) +
      ((Quotient.out (k • t) : rmDualIdeal1 ep.e N).1 - k • (Quotient.out t : rmDualIdeal1 ep.e N).1) -
      k • ((if t = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N t) -
        (Quotient.out t : rmDualIdeal1 ep.e N).1) by rw [smul_sub]; abel]
  exact sub_mem (add_mem (hsub _) hq) ((rmLatIdeal1 (P.t cl)).smul_mem k (hsub t))

lemma aug_branch_gal (ep : ExtParams P 𝔫 cl) (σ_ext : Gal(K_ext ep / ℚ))
    {σ_ℂ : ℂ ≃+* ℂ} {M₀ M_W D c_σ : ℕ} {c : F}
    (hyp : E21ModHyp ep σ_ℂ M₀ M_W D c_σ c)
    (hc_mod : c_σ ≡ galCycloChar ep σ_ext [MOD m_ext ep])
    (s : RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1))
    [Fintype (𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})]
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    TateCuspData.mapFormalQSeries σ_ℂ
        (extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inl (Sum.inl s))) =
      FormalQSeries.constHom (ιO_ext ep (galPhaseUnit ep σ_ext (Sum.inl (Sum.inl s)) : O_ext ep)) *
        extE21QSeries ep (extE21Lattice ep M_W) M_W c (galIndexPerm ep σ_ext (Sum.inl (Sum.inl s))) := by
  let N := ep.r' * ep.r' * 1
  let M := Nat.card (RMLevelIndex (P.t cl) ep.e N)
  have hM_odd : Odd M := by
    rw [show M = (N ^ Module.finrank ℚ F * polDegree (P.t cl) ep.e) ^ 2 from
      card_rmLevelIndex (P.t cl) ep.he ep.hr2n_ne_zero]
    exact (((ep.hr'.mul ep.hr').mul odd_one).pow.mul (odd_polDegree_of_isOddPolChoice ep.he)).pow
  have hM_pos : 0 < M := hM_odd.pos
  have hM_dvd_D : M ∣ D := dvd_trans (augOrder_dvd_m_ext ep) hyp.hmD
  let k_ext : ℤ := (galCycloChar ep σ_ext : ℤ)
  have hs2_eq : (c_σ : ℤ) • s.2 = k_ext • s.2 :=
    zsmul_eq_of_modEq_order ep (augOrder_dvd_m_ext ep) (zsmul_bijective_aug ep) hc_mod s.2
  let s_σ : RMLevelIndex (P.t cl) ep.e N := (s.1, k_ext • s.2)
  have hu0_eq : rmLevelU0 (P.t cl) ep.e N s_σ = rmLevelU0 (P.t cl) ep.e N s := rfl
  have hdiff_u1 : rmLevelU1 (P.t cl) ep.e N s_σ - (c_σ : ℤ) • rmLevelU1 (P.t cl) ep.e N s ∈
      rmLatIdeal1 (P.t cl) := by
    change (if (k_ext • s.2) = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N (k_ext • s.2)) -
      (c_σ : ℤ) • (if s.2 = 0 then (0 : F) else rmDualLift1 (P.t cl) ep.e N s.2) ∈ rmLatIdeal1 (P.t cl)
    rw [← hs2_eq]; exact dualIndex1_lift_sub_mem ep s.2 (c_σ : ℤ)
  let δ_b := (ep.r' : F) * (rmLevelU1 (P.t cl) ep.e N s_σ - (c_σ : ℤ) • rmLevelU1 (P.t cl) ep.e N s)
  have hδb : ((1 : ℕ) : F) * ep.e * δ_b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Nat.cast_one, one_mul]; refine e_mul_lat1_mem_dual ep ?_
    rw [show δ_b = (ep.r' : ℤ) • _ by rw [zsmul_eq_mul, Int.cast_natCast]]
    exact (rmLatIdeal1 (P.t cl)).smul_mem _ hdiff_u1
  have hbσ : (ep.r' : F) * rmLevelU1 (P.t cl) ep.e N s_σ =
      (c_σ : F) * ((ep.r' : F) * rmLevelU1 (P.t cl) ep.e N s) + δ_b := by
    dsimp only [δ_b]; rw [zsmul_eq_mul, Int.cast_natCast]; ring
  have h1mem : (1 : ℕ) ∈ ({1, 4} : Finset ℕ) := Finset.mem_insert_self 1 _
  have hsh := e21ThetaQSeries_gal_shift hyp.hD hyp.hEven hyp.hζσ hyp.hcop ep.he.2.1 one_ne_zero
    hyp.hMW hyp.hMW_D hyp.hM0W_D (extE21Lattice ep M_W) hbσ (hyp.hb _ (mem_extAllBFam_aug ep s) 1 h1mem)
    hδb (hyp.ha _ (mem_extAllAFam_aug ep s)) (hyp.hc1 1 h1mem)
    (hyp.hcross _ (mem_extAllBFam_aug ep s_σ) 1 h1mem) (hyp.hD_quad _ (mem_extAllBFam_aug ep s) 1 h1mem)
  have ht_dual (t : RMLevelIndex (P.t cl) ep.e N) :
      ((M : F) * rmLevelU0 (P.t cl) ep.e N t) *
        (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have he0 : ep.e ≠ 0 := ne_zero_of_isTotallyPositive ep.he.2.1
    have hNe0 : (N : F) * ep.e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr ep.hr2n_ne_zero) he0
    have hu0_int : (M : F) * rmLevelU0 (P.t cl) ep.e N t ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hg : 1 ≤ Module.finrank ℚ F := Module.finrank_pos
      obtain ⟨q, hq⟩ := show N * polDegree (P.t cl) ep.e ∣ M by
        rw [show M = (N ^ Module.finrank ℚ F * polDegree (P.t cl) ep.e) ^ 2 from
          card_rmLevelIndex (P.t cl) ep.he ep.hr2n_ne_zero]
        exact dvd_trans (mul_dvd_mul (dvd_pow_self N (Module.finrank_pos (R := ℚ) (M := F)).ne') dvd_rfl)
          (dvd_pow_self _ two_ne_zero)
      have hu0_P : ((N : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N t ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) := by
        have h : rmLevelU0 (P.t cl) ep.e N t ∈ rmDualIdeal0 (P.t cl) ep.e N := by
          by_cases ht : t.1 = 0 <;> simp [rmLevelU0, ht, rmThetaLift_mem]
        rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
          FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
        obtain ⟨p, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
      have h1 : (polDegree (P.t cl) ep.e : F) * ep.e⁻¹ * (((N : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N t) ∈
          (1 : FractionalIdeal (𝓞 F)⁰ F) :=
        (polDegree_mul_inv_e_P_le (P.t cl) ep.he)
          (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hu0_P)
      rw [show (M : F) * rmLevelU0 (P.t cl) ep.e N t = (q : 𝓞 F) •
          ((polDegree (P.t cl) ep.e : F) * ep.e⁻¹ * (((N : F) * ep.e) * rmLevelU0 (P.t cl) ep.e N t)) by
        rw [Algebra.smul_def, map_natCast, show M = (N * polDegree (P.t cl) ep.e) * q by rw [hq, mul_comm]]
        push_cast; field_simp [he0]]
      exact Submodule.smul_mem _ _ h1
    have hu1_dual : ((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have h : rmLevelU1 (P.t cl) ep.e N t ∈ rmDualIdeal1 ep.e N := by
        by_cases ht : t.2 = 0 <;> simp [rmLevelU1, ht]; exact (Quotient.out t.2 : rmDualIdeal1 ep.e N).2
      rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
        FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
      obtain ⟨z, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul hu0_int hu1_dual
  have htrC (t : RMLevelIndex (P.t cl) ep.e N) :
      (((Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N t) *
        (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t))).num : ℤ) : ℂ) =
      (M : ℂ) * ∑ w : InfinitePlace F,
        (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N t * rmLevelU1 (P.t cl) ep.e N t) : ℂ) := by
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp (ht_dual t) 1
      (FractionalIdeal.one_mem_one _)
    have hk' : (k : ℚ) = Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N t) *
        (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t)) := by
      simpa [Algebra.traceForm_apply] using hk
    have htr_num : ((Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N t) *
        (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t))).num : ℚ) = (k : ℚ) := by
      rw [← hk', Rat.num_intCast]
    have htr : ((Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N t) *
        (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t))).num : ℚ) =
        (M : ℚ) * Algebra.trace ℚ F ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N t * rmLevelU1 (P.t cl) ep.e N t) := by
      rw [htr_num, hk', show ((M : F) * rmLevelU0 (P.t cl) ep.e N t) * (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N t) =
          (M : ℚ) • ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N t * rmLevelU1 (P.t cl) ep.e N t) by
          rw [Rat.smul_def, Rat.cast_natCast]; ring, map_smul, smul_eq_mul]
    have hc := congrArg (fun q : ℚ ↦ (q : ℂ)) htr; push_cast at hc
    rw [hc, ← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  have hM_div2 : M + 1 = 2 * (M / 2 + 1) := by
    have := Nat.div_add_mod M 2; have := Nat.odd_iff.mp hM_odd; omega
  have haug_expr (t : RMLevelIndex (P.t cl) ep.e N) :
      augMu ep t = Complex.exp (-2 * Real.pi * Complex.I * (((M / 2 : ℕ) + 1)) *
        ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N t *
          rmLevelU1 (P.t cl) ep.e N t) : ℂ)) := by
    dsimp only [augMu]; congr 1
    have hM1C : ((M : ℂ) + 1) = 2 * (((M / 2 : ℕ) : ℂ) + 1) := by exact_mod_cast hM_div2
    rw [hM1C]
    have hNsum : (N : ℂ) * ∑ w : InfinitePlace F,
        (realEmb w (ep.e * rmLevelU0 (P.t cl) ep.e N t * rmLevelU1 (P.t cl) ep.e N t) : ℂ) =
        ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N t *
          rmLevelU1 (P.t cl) ep.e N t) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [mul_assoc (N : F), map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [show -Real.pi * Complex.I * (2 * (↑(M / 2) + 1)) * ↑(ep.r' * ep.r' * 1) *
        ∑ w : InfinitePlace F, (realEmb w (ep.e * rmLevelU0 (P.t cl) ep.e (ep.r' * ep.r' * 1) t *
          rmLevelU1 (P.t cl) ep.e (ep.r' * ep.r' * 1) t) : ℂ) =
        -2 * Real.pi * Complex.I * (↑(M / 2) + 1) * ((N : ℂ) * ∑ w : InfinitePlace F,
          (realEmb w (ep.e * rmLevelU0 (P.t cl) ep.e N t * rmLevelU1 (P.t cl) ep.e N t) : ℂ)) by ring,
      hNsum]
  have haug_sig : σ_ℂ (augMu ep s) = Complex.exp (-2 * Real.pi * Complex.I * ((c_σ : ℂ) * ((M / 2 : ℕ) + 1)) *
      ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s *
        rmLevelU1 (P.t cl) ep.e N s) : ℂ)) := by
    let x := -(((M / 2 : ℕ) : F) + 1) *
      ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s * rmLevelU1 (P.t cl) ep.e N s)
    have hxD : (D : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      obtain ⟨q, hq⟩ := hM_dvd_D
      have hxD_eq : (D : F) * x = ((-(q : ℤ) * (((M / 2 : ℕ) : ℤ) + 1) : ℤ) : F) *
          (((M : F) * rmLevelU0 (P.t cl) ep.e N s) * (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N s)) := by
        dsimp only [x]; rw [hq]
        simp only [Int.cast_mul, Int.cast_neg, Int.cast_add, Int.cast_one, Int.cast_natCast,
          Nat.cast_mul]
        ring
      rw [hxD_eq]; exact dual_intCast_smul_mem (ht_dual s) _
    have hxsum : ∑ w : InfinitePlace F, (realEmb w x : ℂ) = -(((M / 2 : ℕ) : ℂ) + 1) *
        ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s *
          rmLevelU1 (P.t cl) ep.e N s) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [x]; simp only [map_mul, map_neg, map_add, map_natCast, map_one,
        Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_natCast,
        Complex.ofReal_one]
    have h1 : augMu ep s = Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) := by
      rw [haug_expr s, hxsum]; congr 1; ring
    rw [h1, exp_two_pi_I_sigma hyp.hD hyp.hζσ hxD]; congr 1
    have hcx : ∑ w : InfinitePlace F, (realEmb w ((c_σ : F) * x) : ℂ) =
        (c_σ : ℂ) * ∑ w : InfinitePlace F, (realEmb w x : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hcx, hxsum]; ring
  have hscalar : σ_ℂ (augMu ep s) * Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (((1 : ℕ) : F) * ep.e * ((ep.r' : F) * rmLevelU0 (P.t cl) ep.e N s) * δ_b) : ℂ)) =
      (ιO_ext ep (ζ_aug_ext ep ^ (-augConstDelta ep s (c_σ : ℤ)) : (O_ext ep)ˣ)) * augMu ep s_σ := by
    have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hEa_eq : ∑ w : InfinitePlace F,
          (realEmb w (((1 : ℕ) : F) * ep.e * ((ep.r' : F) * rmLevelU0 (P.t cl) ep.e N s) * δ_b) : ℂ) =
        ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s_σ *
            rmLevelU1 (P.t cl) ep.e N s_σ) : ℂ) -
        (c_σ : ℂ) * ∑ w : InfinitePlace F, (realEmb w ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s *
            rmLevelU1 (P.t cl) ep.e N s) : ℂ) := by
      simp_rw [δ_b, zsmul_eq_mul, Int.cast_natCast, hu0_eq,
        show ((1 : ℕ) : F) * ep.e * ((ep.r' : F) * rmLevelU0 (P.t cl) ep.e N s) *
          ((ep.r' : F) * (rmLevelU1 (P.t cl) ep.e N s_σ - (c_σ : F) * rmLevelU1 (P.t cl) ep.e N s)) =
          (N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s * rmLevelU1 (P.t cl) ep.e N s_σ -
          (c_σ : F) * ((N : F) * ep.e * rmLevelU0 (P.t cl) ep.e N s * rmLevelU1 (P.t cl) ep.e N s) by
          dsimp [N]; push_cast; ring,
        map_sub, map_mul, map_natCast, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_natCast,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hζ_eq : ιO_ext ep (ζ_aug_ext ep ^ (-augConstDelta ep s (c_σ : ℤ)) : (O_ext ep)ˣ) =
        Complex.exp (2 * Real.pi * Complex.I / (M : ℂ)) ^ (-augConstDelta ep s (c_σ : ℤ)) := by
      change ((Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep ^ (-augConstDelta ep s (c_σ : ℤ))) : ℂˣ) : ℂ) = _
      rw [map_zpow, show Units.map (ιO_ext ep).toMonoidHom (ζ_aug_ext ep) = zetaLevelComplex (P.t cl) ep.e 1 ep.r' from
        Units.ext (hζ_aug_ext ep), Units.val_zpow_eq_zpow_val]; rfl
    rw [haug_sig, hEa_eq, hζ_eq, haug_expr s_σ, ← Complex.exp_intCast_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp only [augConstDelta]; rw [hs2_eq]
    simp only [Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    have htr1 := htrC s_σ; have htr0 := htrC s
    dsimp only [N, M, s_σ] at htr1 htr0 hMC ⊢
    rw [htr1, htr0, hu0_eq]; field_simp [hMC]; ring
  have hunit_eq : (ζ_aug_ext ep ^ (-augConstDelta ep s (c_σ : ℤ))) ^ (4 * 2 ^ Module.finrank ℚ F) =
      galPhaseUnit ep σ_ext (Sum.inl (Sum.inl s)) := by
    have hpow_mod : ζ_aug_ext ep ^ (-augConstDelta ep s (c_σ : ℤ)) =
        ζ_aug_ext ep ^ (-augConstDelta ep s k_ext) := by
      dsimp only [augConstDelta]; rw [hs2_eq, neg_sub, sub_eq_add_neg, zpow_add]
      conv_rhs => rw [neg_sub, sub_eq_add_neg, zpow_add]
      let e₀ : ℤ := -((M / 2 : ℕ) : ℤ) *
        (Algebra.trace ℚ F (((M : F) * rmLevelU0 (P.t cl) ep.e N s) *
          (((N : F) * ep.e) * rmLevelU1 (P.t cl) ep.e N s))).num
      have hu₀ : (ζ_aug_ext ep ^ e₀) ^ M = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, zeta_aug_order_eq ep, one_zpow]
      have hsub_pow : ζ_aug_ext ep ^ (e₀ * (c_σ : ℤ)) = ζ_aug_ext ep ^ (e₀ * k_ext) := by
        simpa only [zpow_mul] using
          zpow_unit_eq_of_modEq_m_ext ep (augOrder_dvd_m_ext ep) hu₀ hc_mod
      congr 1; convert hsub_pow using 2 <;> (dsimp only [e₀]; ring)
    dsimp only [galPhaseUnit]; rw [hpow_mod, ← zpow_natCast, ← zpow_mul]; congr 1; push_cast [k_ext]; ring
  have hperm_eq : galIndexPerm ep σ_ext (Sum.inl (Sum.inl s)) = Sum.inl (Sum.inl s_σ) := rfl
  have he_tp : NumberField.IsTotallyPositive ep.e := ep.he.2.1
  have hsh' : TateCuspData.mapFormalQSeries σ_ℂ (e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
        (ep.r' * rmLevelU0 (P.t cl) ep.e N s) (ep.r' * rmLevelU1 (P.t cl) ep.e N s)
        ((c_σ : F) * c) (extE21Lattice ep M_W)) =
      FormalQSeries.constHom (Complex.exp (-2 * Real.pi * Complex.I * ∑ w : InfinitePlace F,
          (realEmb w (((1 : ℕ) : F) * ep.e * ((ep.r' : F) * rmLevelU0 (P.t cl) ep.e N s) * δ_b) : ℂ))) *
        e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
          (ep.r' * rmLevelU0 (P.t cl) ep.e N s) (ep.r' * rmLevelU1 (P.t cl) ep.e N s_σ)
          c (extE21Lattice ep M_W) := hsh
  have h_eq_lhs : extE21QSeries ep (extE21Lattice ep M_W) M_W ((c_σ : F) * c) (Sum.inl (Sum.inl s)) =
      (FormalQSeries.constHom (augMu ep s) * e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
        (ep.r' * rmLevelU0 (P.t cl) ep.e N s) (ep.r' * rmLevelU1 (P.t cl) ep.e N s)
        ((c_σ : F) * c) (extE21Lattice ep M_W)) ^ (4 * 2 ^ Module.finrank ℚ F) := rfl
  have h_eq_rhs : extE21QSeries ep (extE21Lattice ep M_W) M_W c (Sum.inl (Sum.inl s_σ)) =
      (FormalQSeries.constHom (augMu ep s_σ) * e21ThetaQSeries ep.e he_tp 1 M_W one_ne_zero
        (ep.r' * rmLevelU0 (P.t cl) ep.e N s_σ) (ep.r' * rmLevelU1 (P.t cl) ep.e N s_σ)
        c (extE21Lattice ep M_W)) ^ (4 * 2 ^ Module.finrank ℚ F) := rfl
  rw [hperm_eq, h_eq_lhs, h_eq_rhs, map_pow, map_mul, mapFormalQSeries_constHom,
    RingEquiv.coe_toRingHom, hsh', ← mul_assoc,
    ← map_mul FormalQSeries.constHom, hscalar, hu0_eq, map_mul FormalQSeries.constHom, mul_assoc,
    mul_pow, ← map_pow FormalQSeries.constHom, ← map_pow (ιO_ext ep),
    ← Units.val_pow_eq_pow_val, hunit_eq]

end WeylGalHelpers

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
