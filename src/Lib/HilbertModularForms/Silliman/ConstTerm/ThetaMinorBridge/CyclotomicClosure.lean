module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpParams
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.BruhatThetaZDeriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorDVR
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaWeylBase
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Voronoi.LeadingTerm
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.ThetaMinorPowerRoot
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Cyclotomic-Integer Rational `q`-Series for General-`γ` Theta Minors (`BruhatMinorRatio`)

1. `exp_two_pi_I_trace_mem_zeta_closure`, `coeffE21Term_mem_zeta_closure`, and
   `borelQSeriesHom_coeff_mem_zeta_closure`: coefficients lie in `Subring.closure {ζ_D}`.
2. `bruhat_minor_cyclotomic_ratio`: for any `cp : OrbitCuspParams M 𝔫 c₀ g`, orbit factor `k`, and
   tuple `m : Fin g → OrbitT M c_k`, constructs `c_b : ℂˣ` and `N_m, D_0 : FormalQSeries F cp.M_big ℂ`
   with coefficients in `Subring.closure {exp (2πi / cp.D)}` representing
   `θ₀(γ' • τ)⁻² * det_{i,l}(∂_{z_{w_i}}(θ_{m l}/θ₀)(γ' • τ, 0))` as `c_b * n(τ) / d(τ)`.
3. `exists_integral_dvr_of_pow_and_cyclotomic_ratio`: specializes `exists_integral_dvr_of_pow_and_dedekind_ratio`
   to `R = integralClosure O (K(ζ_D))`.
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

section CyclotomicClosure

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Primitive `D`-th root of unity `exp (2πi / D)` in `ℂ`. -/
def zetaC (D : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))

lemma zetaC_pow_eq_one {D : ℕ} (hD : 0 < D) : zetaC D ^ D = 1 := by
  dsimp only [zetaC]
  rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hD.ne'), Complex.exp_two_pi_mul_I]

lemma zetaC_zpow_mem_closure {D : ℕ} (hD : 0 < D) (k : ℤ) :
    zetaC D ^ k ∈ Subring.closure ({zetaC D} : Set ℂ) := by
  have hζ_mem : zetaC D ∈ Subring.closure ({zetaC D} : Set ℂ) := Subring.subset_closure rfl
  have hinv : (zetaC D)⁻¹ = zetaC D ^ (D - 1) := by
    have hpow : zetaC D * zetaC D ^ (D - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel hD, zetaC_pow_eq_one hD]
    exact inv_eq_of_mul_eq_one_right hpow
  cases k with
  | ofNat n => exact pow_mem hζ_mem n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, hinv, ← pow_mul]; exact pow_mem hζ_mem _

lemma exp_two_pi_I_trace_mem_zeta_closure {D : ℕ} (hD : 0 < D) {x : F}
    (hx : (D : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) ∈
      Subring.closure ({zetaC D} : Set ℂ) := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  have htr : (D : ℚ) * Algebra.trace ℚ F x = (k : ℚ) := by
    have h1 : Algebra.trace ℚ F ((D : F) * x) = (k : ℚ) := by simpa [Algebra.traceForm_apply] using hk.symm
    rw [← h1, show (D : F) * x = (D : ℚ) • x by simp [Algebra.smul_def], map_smul, smul_eq_mul]
  have hsum : (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = (k : ℂ) / (D : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, Complex.ofReal_ratCast]
    have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    have htrC : (D : ℂ) * (Algebra.trace ℚ F x : ℂ) = (k : ℂ) := by exact_mod_cast htr
    rw [eq_div_iff hD0, mul_comm]; exact htrC
  have heq : Complex.exp (2 * Real.pi * Complex.I * ((k : ℂ) / (D : ℂ))) = zetaC D ^ k := by
    dsimp only [zetaC]; rw [← Complex.exp_intCast_mul]; congr 1; ring
  rw [hsum, heq]; exact zetaC_zpow_mem_closure hD k

lemma exp_pi_I_trace_mem_zeta_closure {D : ℕ} (hD : 0 < D) (hEven : Even D) {x : F}
    (hx : ((D / 2 : ℕ) : F) * x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ)) ∈
      Subring.closure ({zetaC D} : Set ℂ) := by
  have hD2 : (D : F) = 2 * ((D / 2 : ℕ) : F) := by
    exact_mod_cast (show D = 2 * (D / 2) by obtain ⟨k, rfl⟩ := hEven; omega)
  have hx' : (D : F) * (x / 2) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rwa [hD2, mul_comm (2 : F), mul_assoc, mul_div_cancel₀ _ two_ne_zero]
  have heq : Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w x : ℂ) =
      2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (x / 2) : ℂ) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [map_div₀, map_ofNat]; ring
  rw [heq]; exact exp_two_pi_I_trace_mem_zeta_closure hD hx'

lemma coeffE21Term_mem_zeta_closure {D M₀ M_W : ℕ} (hD : 0 < D) (hEven : Even D)
    (hMW : 0 < M_W) (hMW_D : M_W ∣ D / 2) (hM0W_D : M₀ * M_W ∣ D)
    {e a b c : F}
    (hb_M0 : (M₀ : F) * (((1 : ℕ) : F) * e * b) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (ha_MW : (M_W : F) * a ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hD_quad : ∀ r₀ : dualOneZ F, ((D / 2 : ℕ) : F) *
      (((r₀ : F) - ((1 : ℕ) : F) * e * b) ^ 2 / (((1 : ℕ) : F) * e) * c) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (m : 𝓞 F) (x₀ : 𝓞 F ⧸ Ideal.span {(M_W : 𝓞 F)})
    [Fintype (dualOneZ F ⧸ dualOneMulSubmod F M_W)] :
    coeffE21Term e 1 M_W a b c m x₀ ∈ Subring.closure ({zetaC D} : Set ℂ) := by
  let S := Subring.closure ({zetaC D} : Set ℂ)
  have hMWF : (M_W : F) ≠ 0 := Nat.cast_ne_zero.mpr hMW.ne'
  obtain ⟨q₁, hq₁⟩ : M_W ∣ D := hMW_D.trans ⟨2, by obtain ⟨k, rfl⟩ := hEven; omega⟩
  obtain ⟨q₂, hq₂⟩ := hM0W_D
  dsimp only [coeffE21Term, C_e21]
  refine S.mul_mem (S.sum_mem fun r₀ _ ↦ ?_) ?_
  · let rF : F := ((Quotient.out r₀ : dualOneZ F) : F)
    have hsplit : Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (-(realEmb w (rF - ((1 : ℕ) : F) * e * b) : ℂ) ^ 2 / (((1 : ℕ) : ℝ) * realEmb w e : ℂ) * (realEmb w c : ℂ) +
          2 * (realEmb w rF : ℂ) * (realEmb w a : ℂ) +
          2 * (realEmb w rF : ℂ) * (realEmb w (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F)) : ℂ))) =
        Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (-((rF - ((1 : ℕ) : F) * e * b) ^ 2 / (((1 : ℕ) : F) * e) * c)) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (rF * a) : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [map_neg, map_mul, map_div₀, map_pow, map_sub, map_natCast, Complex.ofReal_neg,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_natCast]
      ring
    rw [hsplit]
    refine S.mul_mem (S.mul_mem ?_ ?_) ?_
    · refine exp_pi_I_trace_mem_zeta_closure hD hEven ?_
      rw [mul_neg]; exact Submodule.neg_mem _ (hD_quad (Quotient.out r₀))
    · refine exp_two_pi_I_trace_mem_zeta_closure hD ?_
      have h1 : ((M_W : F) * a) * rF ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        simpa only [one_mul, show (dualOneUnit F : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) from rfl] using
          FractionalIdeal.mul_mem_mul ha_MW (Quotient.out r₀ : dualOneZ F).2
      rw [show (D : F) * (rF * a) = (q₁ : 𝓞 F) • (((M_W : F) * a) * rF) by
        rw [Algebra.smul_def, map_natCast, hq₁, Nat.cast_mul]; ring]
      exact Submodule.smul_mem _ (q₁ : 𝓞 F) h1
    · refine exp_two_pi_I_trace_mem_zeta_closure hD ?_
      rw [show (D : F) * (rF * (((Quotient.out x₀ : 𝓞 F) : F) / (M_W : F))) =
          ((q₁ : 𝓞 F) * Quotient.out x₀) • rF by
        rw [Algebra.smul_def, map_mul, map_natCast, hq₁, Nat.cast_mul]; field_simp [hMWF]]
      exact Submodule.smul_mem _ _ (Quotient.out r₀ : dualOneZ F).2
  · refine exp_two_pi_I_trace_mem_zeta_closure hD ?_
    rw [show (D : F) * (((1 : ℕ) : F) * e * ((m : F) + (Quotient.out x₀ : 𝓞 F) / (M_W : F)) * (-b)) =
        (-((q₂ : 𝓞 F) * ((M_W : 𝓞 F) * m + Quotient.out x₀))) • ((M₀ : F) * (((1 : ℕ) : F) * e * b)) by
      rw [Algebra.smul_def, map_neg, map_mul, map_add, map_mul, map_natCast, map_natCast,
        hq₂, Nat.cast_mul, Nat.cast_mul]; field_simp [hMWF]]
    exact Submodule.smul_mem _ _ hb_M0

lemma borelQSeriesHom_coeff_mem_zeta_closure {D : ℕ} (hD : 0 < D)
    {s : F} (hs : NumberField.IsTotallyPositive s) (t : F)
    {M M' : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (hMs : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F), s * ν ∈ (M' : FractionalIdeal (𝓞 F)⁰ F))
    (hDt : ∀ ν ∈ (M : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * (ν * t) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F))
    {f : FormalQSeries F M ℂ} (hf : ∀ ν, f.coeff ν ∈ Subring.closure ({zetaC D} : Set ℂ))
    (ν' : PosSupport M') :
    (borelQSeriesHom hs t hMs f).coeff ν' ∈ Subring.closure ({zetaC D} : Set ℂ) := by
  classical
  change (if h : s⁻¹ * ν'.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) then _ else 0) ∈ _
  split_ifs with h
  · exact (Subring.closure _).mul_mem (hf _) (exp_two_pi_I_trace_mem_zeta_closure hD (hDt _ h))
  · exact (Subring.closure _).zero_mem

/-- Subring of `FormalQSeries F M ℂ` with coefficients in `S : Subring ℂ`. -/
def qSeriesCoeffSubring (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (S : Subring ℂ) :
    Subring (FormalQSeries F M ℂ) where
  carrier := {q | ∀ ν, q.coeff ν ∈ S}
  zero_mem' _ := S.zero_mem
  one_mem' ν := by
    classical
    change (if ν = PosSupport.zero M then (1 : ℂ) else 0) ∈ S
    split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  add_mem' ha hb ν := S.add_mem (ha ν) (hb ν)
  neg_mem' ha ν := S.neg_mem (ha ν)
  mul_mem' ha hb ν := S.sum_mem fun p _ ↦ S.mul_mem (ha p.1) (hb p.2)

lemma isConvergentQSeries_pow {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {q : FormalQSeries F M ℂ} {f : HilbertHalfSpace F → ℂ} (hq : IsConvergentQSeries q f) (k : ℕ) :
    IsConvergentQSeries (q ^ k) (fun τ ↦ (f τ) ^ k) := by
  induction k with
  | zero => simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ)
  | succ k ih => simpa only [pow_succ] using hasSum_formalQSeries_mul ih hq

lemma isConvergentQSeries_det {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {d : ℕ}
    (A : Matrix (Fin d) (Fin d) (FormalQSeries F M ℂ))
    (Fmat : HilbertHalfSpace F → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ i j, IsConvergentQSeries (A i j) (fun τ ↦ Fmat τ i j)) :
    IsConvergentQSeries A.det (fun τ ↦ (Fmat τ).det) := by
  have hprod (s : Finset (Fin d)) (σ : Equiv.Perm (Fin d)) :
      IsConvergentQSeries (∏ i ∈ s, A (σ i) i) (fun τ ↦ ∏ i ∈ s, Fmat τ (σ i) i) := by
    induction s using Finset.induction_on with
    | empty => simpa using isConvergentQSeries_constHom (M := M) (1 : ℂ)
    | @insert a s ha ih =>
      simpa only [Finset.prod_insert ha] using hasSum_formalQSeries_mul (hA (σ a) a) ih
  have hterm (σ : Equiv.Perm (Fin d)) :
      IsConvergentQSeries (Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        (fun τ ↦ Equiv.Perm.sign σ • ∏ i, Fmat τ (σ i) i) := by
    have hs := hasSum_formalQSeries_mul
      (isConvergentQSeries_constHom (M := M) (((Equiv.Perm.sign σ : ℤ) : ℂ)))
      (hprod Finset.univ σ)
    have hq_eq : FormalQSeries.constHom (((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, A (σ i) i =
        Equiv.Perm.sign σ • ∏ i, A (σ i) i := by
      ext ν; rw [coeff_constHom_mul_q]
      change ((Equiv.Perm.sign σ : ℤ) : ℂ) * _ = ((Equiv.Perm.sign σ : ℤ) • (∏ i, A (σ i) i)).coeff ν
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hf_eq : (fun τ ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, Fmat τ (σ i) i) =
        fun τ ↦ Equiv.Perm.sign σ • ∏ i, Fmat τ (σ i) i := funext fun τ ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rwa [← hq_eq, ← hf_eq]
  rw [Matrix.det_apply]; simp_rw [Matrix.det_apply]
  have hsum_all (s : Finset (Equiv.Perm (Fin d))) :
      IsConvergentQSeries (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i, A (σ i) i)
        (fun τ ↦ ∑ σ ∈ s, Equiv.Perm.sign σ • ∏ i, Fmat τ (σ i) i) := by
    induction s using Finset.induction_on with
    | empty =>
      intro τ; exact ⟨by simp [summable_zero], by simp⟩
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      intro τ
      exact ⟨Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ by
          change ‖(_ + _) * eF ν.1 τ‖ ≤ _; rw [add_mul]; exact norm_add_le _ _)
          ((hterm a τ).1.add (ih τ).1),
        ((hterm a τ).2.add (ih τ).2).congr_fun fun ν ↦ by
          change (_ + _) * eF ν.1 τ = _ + _; rw [add_mul]⟩
  exact hsum_all Finset.univ

end CyclotomicClosure

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
