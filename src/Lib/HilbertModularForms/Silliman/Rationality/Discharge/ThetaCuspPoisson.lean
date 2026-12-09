module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspIdeals
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtNullClosure
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaCuspDualSum
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.RMThetaCosetIdeals
import Lib.HilbertModularForms.Geometry.Engine.RMThetaPoissonStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Cusp Limit Formulas at Level `N₂` (`c = 0` and `c ≠ 0`) (`ThetaCuspPoisson`)

Establishes:
1. `rmLevelIndex_fst_nontrivial`: `∃ s : RMLevelIndex (P.t cl) ep.e N₂, s.1 ≠ 0`.
2. `tendsto_slash_rmThetaAb4_ev_cZero_zero`: for `δ 1 0 = 0` and `s.1 ≠ 0`,
   `slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 (u0 s) (u1 s) τ ^ 4) → 0` along `atImInfty`.
3. `cuspEvBaseInt`, `cuspEvPeriodInt`, `cuspEvGaussSum`, and
   `tendsto_slash_rmThetaAb4_ev_cNeZero`: for `δ 1 0 ≠ 0`, `∃ C_δ ≠ 0` such that
   `slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 (u0 s) (u1 s) τ ^ 4) → C_δ * cuspEvGaussSum ep ac s ^ 4`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section CuspPoissonEv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

omit [NumberField F] [IsTotallyReal F] in
private lemma mem_one_of_int {a : 𝓞 F} : (a : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
  (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨a, rfl⟩

/-- Nonzero clearing denominator for `rmDualIdeal0 (P.t cl) ep.e N₂`. -/
def cuspEvDenom (ep : ExtParams P 𝔫 cl) : (𝓞 F)⁰ :=
  let I0 : FractionalIdeal (𝓞 F)⁰ F :=
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((extEvenLevel F 𝔫 : F) * ep.e))⁻¹ *
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  ⟨Classical.choose I0.isFractional, (Classical.choose_spec I0.isFractional).1⟩

lemma cuspEvDenom_ne_zero (ep : ExtParams P 𝔫 cl) : ((cuspEvDenom ep).1 : F) ≠ 0 :=
  (IsFractionRing.to_map_eq_zero_iff (K := F)).not.mpr (nonZeroDivisors.ne_zero (cuspEvDenom ep).2)

lemma cuspEvDenom_mul_u0_mem_one (ep : ExtParams P 𝔫 cl)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) :
    ((cuspEvDenom ep).1 : F) * rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  let I0 : FractionalIdeal (𝓞 F)⁰ F :=
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((extEvenLevel F 𝔫 : F) * ep.e))⁻¹ *
      (P.t cl : FractionalIdeal (𝓞 F)⁰ F)
  have hu0 : rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s ∈ I0 := by
    by_cases hs : s.1 = 0
    · simp only [rmLevelU0, hs, ↓reduceIte]; exact (I0 : Submodule (𝓞 F) F).zero_mem
    · simp only [rmLevelU0, hs, ↓reduceIte]; exact rmThetaLift_mem (P.t cl) ep.e (extEvenLevel F 𝔫) s.1
  have hspec := (Classical.choose_spec I0.isFractional).2 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) hu0
  change IsLocalization.IsInteger (𝓞 F) (((cuspEvDenom ep).1 : F) * rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s) at hspec
  exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr hspec

/-- Level-`N₂` period fractional ideal `I_ev = (2 · N₂ · d₀) · cuspBaseUnit 4 e ac ≤ 1`. -/
def cuspEvPeriodUnit (ep : ExtParams P 𝔫 cl) (ac : F) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  let he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  let c : F := 2 * (extEvenLevel F 𝔫 : F) * ((cuspEvDenom ep).1 : F)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
    (Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫))) (cuspEvDenom_ne_zero ep)
  Units.mk0 (FractionalIdeal.spanSingleton (𝓞 F)⁰ c) (FractionalIdeal.spanSingleton_ne_zero_iff.mpr hc) *
    cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac

lemma cuspEvPeriodUnit_le_one (ep : ExtParams P 𝔫 cl) (ac : F) :
    (cuspEvPeriodUnit ep ac : FractionalIdeal (𝓞 F)⁰ F) ≤ 1 := by
  let he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  change FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 * (extEvenLevel F 𝔫 : F) * ((cuspEvDenom ep).1 : F)) *
      (cuspBaseUnit he0 (by norm_num : (4 : ℕ) ≠ 0) ac : FractionalIdeal (𝓞 F)⁰ F) ≤ 1
  have h1 : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 * (extEvenLevel F 𝔫 : F) * ((cuspEvDenom ep).1 : F)) ≤ 1 :=
    FractionalIdeal.spanSingleton_le_iff_mem.mpr
      ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2 * (extEvenLevel F 𝔫 : 𝓞 F) * (cuspEvDenom ep).1, by
        simp [map_mul, map_natCast, map_ofNat]⟩)
  simpa only [mul_one] using mul_le_mul' h1 (cuspBaseUnit_le_one he0 (by norm_num) ac)

/-- Integral period ideal `I_ev ∩ 𝓞_F`. -/
def cuspEvPeriodInt (ep : ExtParams P 𝔫 cl) (ac : F) : Ideal (𝓞 F) :=
  ((cuspEvPeriodUnit ep ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).comap
    (Algebra.linearMap (𝓞 F) F)

lemma cuspEvPeriodInt_ne_bot (ep : ExtParams P 𝔫 cl) (ac : F) : cuspEvPeriodInt ep ac ≠ ⊥ :=
  fun h0 ↦ (cuspEvPeriodUnit ep ac).ne_zero <| by
    rw [← coeIdeal_comap_eq_of_le_one (cuspEvPeriodUnit_le_one ep ac)]
    change (cuspEvPeriodInt ep ac : FractionalIdeal (𝓞 F)⁰ F) = 0; rw [h0]; simp

lemma cuspCosetPhase_ev_add_period (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) (m : 𝓞 F) {z : 𝓞 F}
    (hz : z ∈ cuspEvPeriodInt ep ac) :
    cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) (m + z) =
      cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) m := by
  let he0 := ne_zero_of_isTotallyPositive ep.he.2.1
  let N₂ := extEvenLevel F 𝔫
  let d₀ := cuspEvDenom ep
  let α := rmLevelU0 (P.t cl) ep.e N₂ s
  let β := rmLevelU1 (P.t cl) ep.e N₂ s
  have hz' : (z : F) ∈ (cuspEvPeriodUnit ep ac : FractionalIdeal (𝓞 F)⁰ F) := hz
  rw [cuspEvPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
  obtain ⟨j, hj, hj_eq⟩ := hz'
  have hj1 : j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := cuspBaseUnit_le_one he0 (by norm_num) ac hj
  have hjac : (4 : F) * ep.e * ac * j ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    cuspBaseUnit_mul_ac_le_dual he0 (by norm_num : (4 : ℕ) ≠ 0) ac
      (FractionalIdeal.mem_singleton_mul.mpr ⟨j, hj, rfl⟩)
  have hβ_mem : (N₂ : F) * ep.e * β ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h1 : β ∈ rmDualIdeal1 ep.e N₂ := by
      by_cases hs : s.2 = 0
      · simp [β, rmLevelU1, hs]
      · simp only [β, rmLevelU1, hs, ↓reduceIte]; exact (Quotient.out s.2 : rmDualIdeal1 ep.e N₂).2
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h1
    obtain ⟨d, hd, hd_eq⟩ := h1
    rw [hd_eq, mul_inv_cancel_left₀ (mul_ne_zero (Nat.cast_ne_zero.mpr (extEvenLevel_ne_zero F 𝔫)) he0)]
    exact hd
  have h1_mem : ((z : F) + 2 * (m : F)) * ((N₂ : F) * (d₀.1 : F)) +
      2 * (N₂ : F) * ((d₀.1 : F) * α) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hz_m : (z : F) + 2 * (m : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := mem_one_of_int (a := z + 2 * m)
    have hNd : (N₂ : F) * (d₀.1 : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := mem_one_of_int (a := (N₂ : 𝓞 F) * d₀.1)
    have h2N : 2 * (N₂ : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := mem_one_of_int (a := 2 * (N₂ : 𝓞 F))
    exact FractionalIdeal.mem_coeToSubmodule.mp <|
      ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
        (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hz_m hNd)
        (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h2N (cuspEvDenom_mul_u0_mem_one ep s))
  have h2_mem : 8 * (d₀.1 : F) * j ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul (mem_one_of_int (a := 8 * d₀.1)) hj1
    rw [one_mul] at hm; change ((8 * d₀.1 : 𝓞 F) : F) * j ∈ _ at hm; push_cast at hm; exact hm
  let t : F := (((z : F) + 2 * (m : F)) * ((N₂ : F) * (d₀.1 : F)) +
      2 * (N₂ : F) * ((d₀.1 : F) * α)) * ((4 : F) * ep.e * ac * j) +
    (8 * (d₀.1 : F) * j) * ((N₂ : F) * ep.e * β)
  have ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mem_coeToSubmodule.mp <|
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem
        (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h1_mem hjac))
        (FractionalIdeal.mem_coeToSubmodule.mpr (by simpa [one_mul] using FractionalIdeal.mul_mem_mul h2_mem hβ_mem))
  have h1 := exp_pi_I_two_trace_eq_one' ht
  unfold cuspCosetPhase; symm; rw [← mul_one (Complex.exp _), ← h1, ← Complex.exp_add]
  congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hzw : (realEmb w (z : F) : ℂ) = 2 * (N₂ : ℂ) * (realEmb w (d₀.1 : F) : ℂ) * (realEmb w j : ℂ) := by
    rw [hj_eq]; simp only [map_mul, map_ofNat, map_natCast, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast]; ring
  simp only [t, map_add, map_mul, map_ofNat, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, hzw]
  push_cast; ring

/-- Level-`N₂` coset Gauss sum `G_ev(s)` at cusp `ac = δ 0 0 / δ 1 0`. -/
def cuspEvGaussSum (ep : ExtParams P 𝔫 cl) (ac : F)
    (s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫)) : ℂ :=
  let I := cuspEvPeriodInt ep ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspEvPeriodInt_ne_bot ep ac)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  ∑ u : 𝓞 F ⧸ I, cuspCosetPhase ep.e 4 ac (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
    (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) u.out

/-- For `δ 1 0 ≠ 0`, `slash 2 δ (rmThetaAb ep.e 4 (u0 s) (u1 s) · ^ 4) → C_δ * cuspEvGaussSum ep ac s ^ 4`. -/
theorem tendsto_slash_rmThetaAb4_ev_cNeZero (ep : ExtParams P 𝔫 cl)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) (hc : δ 1 0 ≠ 0) :
    ∃ C_δ : ℂ, C_δ ≠ 0 ∧ ∀ s : RMLevelIndex (P.t cl) ep.e (extEvenLevel F 𝔫),
      Tendsto (slash 2 δ (fun τ ↦ rmThetaAb ep.e 4 (rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s)
        (rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s) τ ^ 4)) (atImInfty (F := F))
        (𝓝 (C_δ * cuspEvGaussSum ep (δ 0 0 / δ 1 0) s ^ 4)) := by
  let ac := δ 0 0 / δ 1 0
  let Iu := cuspEvPeriodUnit ep ac
  let I := cuspEvPeriodInt ep ac
  let _ : Finite (𝓞 F ⧸ I) := finite_idealQuot (cuspEvPeriodInt_ne_bot ep ac)
  let _ : Fintype (𝓞 F ⧸ I) := Fintype.ofFinite _
  let c0 : ℂ := ((FractionalIdeal.absNorm (Iu : FractionalIdeal (𝓞 F)⁰ F) *
      Real.sqrt |(NumberField.discr F : ℝ)| : ℝ) : ℂ)⁻¹
  let C_δ : ℂ := detNormFactor 2 δ * c0 ^ 4 *
    ∏ w : InfinitePlace F, (-(realEmb w (δ 1 0) : ℂ) ^ 2 /
      (((4 : ℝ) * realEmb w ep.e : ℂ) ^ 2 * (realEmb w (δ.det : F) : ℂ) ^ 2))
  have hc0_ne : c0 ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (Rat.cast_ne_zero.mpr
    (left_ne_zero_of_mul_eq_one
      (b := FractionalIdeal.absNorm ((Iu⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F)) (by
      rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, FractionalIdeal.absNorm_one])))
    (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero F))))))
  have hne_c (w : InfinitePlace F) : ((4 : ℝ) * realEmb w ep.e : ℂ) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      (NumberField.isTotallyPositive_iff.mp ep.he.2.1 w (IsTotallyReal.isReal w)).ne')
  have hC_ne : C_δ ≠ 0 := mul_ne_zero (mul_ne_zero (by
      rw [detNormFactor, Complex.ofReal_ne_zero]
      exact (Real.rpow_pos_of_pos (abs_pos.mpr (Rat.cast_ne_zero.mpr
        ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr δ.det.ne_zero))) _).ne')
      (pow_ne_zero 4 hc0_ne)) (Finset.prod_ne_zero_iff.mpr fun w _ ↦ div_ne_zero
      (neg_ne_zero.mpr (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hc))))
      (mul_ne_zero (pow_ne_zero 2 (hne_c w))
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (realEmb_det_pos_of_mem_GL2Plus hδ w).ne'))))
  refine ⟨C_δ, hC_ne, fun s ↦ ?_⟩
  let α := rmLevelU0 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  let β := rmLevelU1 (P.t cl) ep.e (extEvenLevel F 𝔫) s
  let S (τ : HilbertHalfSpace F) : ℂ :=
    ∑ u : 𝓞 F ⧸ I, cuspCosetPhase ep.e 4 ac α β u.out *
      ∑' ξ : (FractionalIdeal.dual ℤ ℚ (Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w ep.e : ℂ) * (cuspZ hδ hc τ w : ℂ) +
            2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((u.out : F) + α) : ℂ)))
  have hslash_eq (τ : HilbertHalfSpace F) :
      slash 2 δ (fun z ↦ rmThetaAb ep.e 4 α β z ^ 4) τ = C_δ * (S τ) ^ 4 := by
    let eqvI : (I : Type) ≃ ((Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) :=
      Equiv.ofBijective (fun z ↦ ⟨(z.1 : F), z.2⟩)
        ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun x : (Iu : Submodule (𝓞 F) F) ↦ (x : F)) h)),
         fun ⟨x, hx⟩ ↦
          let ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (cuspEvPeriodUnit_le_one ep ac hx)
          ⟨⟨z, show algebraMap (𝓞 F) F z ∈ _ by rwa [hz]⟩, Subtype.ext hz⟩⟩
    let eqvCoset : ((𝓞 F ⧸ I) × I) ≃ 𝓞 F :=
      Equiv.ofBijective (fun p ↦ p.1.out + p.2.1)
        ⟨fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h ↦ by
          have hu : u₁ = u₂ := by
            rw [← Quotient.out_eq u₁, ← Quotient.out_eq u₂]
            change Submodule.Quotient.mk u₁.out = Submodule.Quotient.mk u₂.out
            rw [Submodule.Quotient.eq, show u₁.out - u₂.out = z₂.1 - z₁.1 from by linear_combination h]
            exact I.sub_mem z₂.2 z₁.2
          subst hu; exact Prod.ext rfl (Subtype.ext (add_left_cancel h)),
         fun m ↦ ⟨⟨Submodule.Quotient.mk m, ⟨m - (Submodule.Quotient.mk m : 𝓞 F ⧸ I).out,
           (Submodule.Quotient.eq I).mp (Quotient.out_eq (Submodule.Quotient.mk m : 𝓞 F ⧸ I)).symm⟩⟩, by ring⟩⟩
    have hθ_eq : rmThetaAb ep.e 4 α β (δ • τ) ^ 4 =
        (c0 * (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) *
          (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) * S τ) ^ 4 := by
      congr 1; change ∑' m : 𝓞 F, rmThetaTerm ep.e 4 (δ • τ) α (fun w ↦ (realEmb w β : ℂ)) m = _
      rw [← eqvCoset.tsum_eq (rmThetaTerm ep.e 4 (δ • τ) α fun w ↦ (realEmb w β : ℂ))]
      have hprod := (summable_rmThetaTerm ep.he.2.1 (by norm_num : (4 : ℕ) ≠ 0) (δ • τ) α
          (fun w ↦ (realEmb w β : ℂ)) |>.comp_injective eqvCoset.injective).tsum_prod' fun u ↦
        (summable_rmThetaTerm ep.he.2.1 (by norm_num : (4 : ℕ) ≠ 0) (δ • τ) α
            (fun w ↦ (realEmb w β : ℂ)) |>.comp_injective eqvCoset.injective).comp_injective
          (Prod.mk_right_injective u)
      change ∑' c : (𝓞 F ⧸ I) × I, ((rmThetaTerm ep.e 4 (δ • τ) α fun w ↦ (realEmb w β : ℂ)) ∘ eqvCoset) c = _
      rw [hprod, tsum_fintype, Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hterm_split (z : I) :
          rmThetaTerm ep.e 4 (δ • τ) α (fun w ↦ (realEmb w β : ℂ)) (u.out + z.1) =
            cuspCosetPhase ep.e 4 ac α β u.out *
              Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                ((4 : ℝ) * realEmb w ep.e : ℂ) *
                  (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ)) := by
        rw [← cuspCosetPhase_ev_add_period ep ac s u.out z.2, cuspCosetPhase, rmThetaTerm, ← Complex.exp_add]
        congr 1; rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [(smul_eq_div_add_cuspInvZeta hδ hc τ w).1]
        dsimp only [ac, α, β]; simp only [map_add, Complex.ofReal_add]; push_cast; ring
      have hsum_u :
          (∑' z : I, ((rmThetaTerm ep.e 4 (δ • τ) α fun w ↦ (realEmb w β : ℂ)) ∘ eqvCoset) (u, z)) =
          cuspCosetPhase ep.e 4 ac α β u.out *
            ∑' z : I, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
              ((4 : ℝ) * realEmb w ep.e : ℂ) *
                (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ)) := by
        rw [← tsum_mul_left]; exact tsum_congr fun z ↦ hterm_split z
      rw [hsum_u]
      have hpois := fractionalIdeal_gaussian_poisson Iu ep.he.2.1 (by norm_num : (4 : ℕ) ≠ 0)
        (cuspInvZeta hδ hc τ) ((u.out : F) + α)
      rw [← eqvI.tsum_eq] at hpois
      simp only [Nat.cast_ofNat] at hpois
      have hpois' : (∑' z : I, Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
            ((4 : ℝ) * realEmb w ep.e : ℂ) *
              (realEmb w ((z.1 : F) + ((u.out : F) + α)) : ℂ) ^ 2 * (cuspInvZeta hδ hc τ w : ℂ))) =
          c0 * (∏ w : InfinitePlace F, (-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) *
              (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) *
            ∑' ξ : (FractionalIdeal.dual ℤ ℚ (Iu : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F),
              Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
                ((realEmb w (ξ : F) : ℂ) ^ 2 / ((4 : ℝ) * realEmb w ep.e : ℂ) * (cuspZ hδ hc τ w : ℂ) +
                  2 * (realEmb w (ξ : F) : ℂ) * (realEmb w ((u.out : F) + α) : ℂ))) := by
        refine (tsum_congr fun z ↦ by dsimp only [eqvI, Equiv.coe_fn_mk]; rfl).trans (hpois.trans ?_)
        congr 1; refine tsum_congr fun ξ ↦ congrArg Complex.exp
          (congrArg (Real.pi * Complex.I * ·) (Finset.sum_congr rfl fun w _ ↦ ?_))
        rw [(smul_eq_div_add_cuspInvZeta hδ hc τ w).2]
      rw [hpois']; ring
    rw [slash, hθ_eq, automorphyFactor, mul_pow, mul_pow, ← Finset.prod_pow]
    have hprod_cancel :
        (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w δ) (τ w)) ^ (-(2 : ℤ))) *
          (∏ w : InfinitePlace F, ((-Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) *
            (cuspInvZeta hδ hc τ w : ℂ)) ^ (-(1 / 2 : ℂ))) ^ 4) =
        ∏ w : InfinitePlace F, (-(realEmb w (δ 1 0) : ℂ) ^ 2 /
          (((4 : ℝ) * realEmb w ep.e : ℂ) ^ 2 * (realEmb w (δ.det : F) : ℂ) ^ 2)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun w _ ↦ ?_
      let A : ℂ := -Complex.I * ((4 : ℝ) * realEmb w ep.e : ℂ) * (cuspInvZeta hδ hc τ w : ℂ)
      have hA_ne : A ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (hne_c w))
        (UpperHalfPlane.ne_zero _)
      have hpow4 : (A ^ (-(1 / 2 : ℂ))) ^ 4 = A⁻¹ ^ 2 := by
        calc (A ^ (-(1 / 2 : ℂ))) ^ 4 = ((A ^ (-(1 / 2 : ℂ))) * (A ^ (-(1 / 2 : ℂ)))) ^ 2 := by ring
          _ = (A ^ (-(1 / 2 : ℂ) + -(1 / 2 : ℂ))) ^ 2 := by rw [← Complex.cpow_add _ _ hA_ne]
          _ = (A ^ (-1 : ℂ)) ^ 2 := by norm_num
          _ = A⁻¹ ^ 2 := by rw [Complex.cpow_neg_one]
      have hA_inv : A⁻¹ = -Complex.I * (cuspZ hδ hc τ w : ℂ) / ((4 : ℝ) * realEmb w ep.e : ℂ) := by
        have hζ : (cuspInvZeta hδ hc τ w : ℂ) = -1 / (cuspZ hδ hc τ w : ℂ) := rfl
        have hZne : (cuspZ hδ hc τ w : ℂ) ≠ 0 := UpperHalfPlane.ne_zero _
        dsimp [A]; rw [hζ]; field_simp [hZne, hne_c w, Complex.I_ne_zero]; rw [Complex.I_sq]; ring
      have hden_ne : UpperHalfPlane.denom (toGLReal w δ) (τ w) ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
      have hden_eq : UpperHalfPlane.denom (toGLReal w δ) (τ w) =
          (realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ) := by
        simp [toGLReal, UpperHalfPlane.denom]
      have hdw : (realEmb w (δ.det : F) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (realEmb_det_pos_of_mem_GL2Plus hδ w).ne'
      change (UpperHalfPlane.denom (toGLReal w δ) (τ w)) ^ (-(2 : ℤ)) * (A ^ (-(1 / 2 : ℂ))) ^ 4 = _
      rw [hpow4, hA_inv, zpow_neg, zpow_two, hden_eq]
      change (((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (δ 1 1) : ℂ)) * _)⁻¹ *
        (-Complex.I * ((realEmb w (δ 1 0) : ℂ) * ((realEmb w (δ 1 0) : ℂ) * (τ w : ℂ) +
          (realEmb w (δ 1 1) : ℂ)) / (realEmb w (δ.det : F) : ℂ)) / ((4 : ℝ) * realEmb w ep.e : ℂ)) ^ 2 = _
      rw [hden_eq] at hden_ne; field_simp [hden_ne, hdw, hne_c w]; rw [Complex.I_sq]; ring
    dsimp only [C_δ]; linear_combination (c0 ^ 4 * (S τ) ^ 4 * detNormFactor 2 δ) * hprod_cancel
  rw [show slash 2 δ (fun z ↦ rmThetaAb ep.e 4 α β z ^ 4) = fun τ ↦ C_δ * (S τ) ^ 4 from funext hslash_eq]
  have hS : Tendsto S (atImInfty (F := F)) (𝓝 (cuspEvGaussSum ep ac s)) := by
    have hsum : Tendsto S (atImInfty (F := F))
        (𝓝 (∑ u : 𝓞 F ⧸ I, cuspCosetPhase ep.e 4 ac α β u.out * 1)) :=
      tendsto_finsetSum Finset.univ fun u _ ↦
        ((tendsto_dual_gaussian_sum_ev Iu ep.he.2.1 (by norm_num) ((u.out : F) + α)).comp
          (tendsto_cuspZ_atImInfty hδ hc)).const_mul _
    simpa [cuspEvGaussSum, I, ac, α, β] using hsum
  exact (hS.pow 4).const_mul C_δ

end CuspPoissonEv

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
