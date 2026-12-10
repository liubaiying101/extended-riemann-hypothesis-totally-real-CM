module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonPhase
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.EvenCuspParity
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SinglePoissonAux
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Coherent.Basic

/-!
# Single-Poisson `θ₀` and `∂_z(θ_s/θ₀)` Gauss-Sum Identities

For any even cusp `γ` (`IsEvenCuspMat P cl γ`), constructs `evenCuspTheta0Fn`, `evenCuspDerivFn`,
and `evenCusp_gaussSum_ne_zero` via single Poisson summation on `cuspBaseUnit` (for `γ 1 0 ≠ 0`)
and direct `x ↦ -x` reindexing (for `γ 1 0 = 0`), with `M.OGlobˣ` phase units.
-/

@[expose] public section

noncomputable section

open Complex FractionalIdeal NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section SinglePoissonFormulas

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- First-column shifted characteristic `y_s = a_s * γ 0 0 + b_s * γ 1 0`. -/
def evenCuspShiftY (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1)) : F :=
  ((M.r cl : F) * rmLevelU0 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s) *
      (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
    ((M.r cl : F) * rmLevelU1 (P.t cl) (M.e cl) (M.r cl * M.r cl * 1) s) *
      (γ : Matrix (Fin 2) (Fin 2) F) 1 0

lemma evenCuspShiftY_zero (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    (γ : GL (Fin 2) F) : evenCuspShiftY M cl γ 0 = 0 := by
  simp [evenCuspShiftY, rmLevelU0, rmLevelU1]

/-- Quadratic Fourier exponent `(e / (2 Δ)) * (y - y_s)²` at cusp `γ`. -/
def evenCuspQuad (e : F) (γ : GL (Fin 2) F) (x : F) : F :=
  (e / (2 * (γ.det : F))) * x ^ 2

/-- Normalized theta-null series `ϑ₀(τ) = ∑_{y ∈ 𝔘₁'} ε₀(y) eF((e/(2Δ)) y², τ) ∈ 1 + O(q)`. -/
def evenCuspTheta0Fn (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ) (τ : HilbertHalfSpace F) : ℂ :=
  ∑' y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F),
    M.ιO (evenCuspPhaseUnit M cl hγ 0 y : M.OGlob) *
      eF (evenCuspQuad (M.e cl) γ (y : F)) τ

/-- Normalized Hermite-1 series `∑_{y ∈ 𝔘₁'} ε_s(y) ((r e / Δ)(y - y_s))_{w₀} eF((e/(2Δ))(y - y_s)², τ)`. -/
def evenCuspDerivFn (M : S7CommonGlobalModels P p m_aux hpm) (cl : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (s : RMLevelIndex (P.t cl) (M.e cl) (M.r cl * M.r cl * 1))
    (w₀ : InfinitePlace F) (τ : HilbertHalfSpace F) : ℂ :=
  ∑' y : (cuspDualU1 (ne_zero_of_isTotallyPositive (M.he cl).2.1) γ : Submodule (𝓞 F) F),
    M.ιO (evenCuspPhaseUnit M cl hγ s y : M.OGlob) *
      (realEmb w₀ (((M.r cl : F) * M.e cl / (γ.det : F)) * ((y : F) - evenCuspShiftY M cl γ s)) : ℂ) *
      eF (evenCuspQuad (M.e cl) γ ((y : F) - evenCuspShiftY M cl γ s)) τ

lemma exp_pi_I_quad_eq_eF (e : F) (γ : GL (Fin 2) F) (x : F) (τ : HilbertHalfSpace F) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w ((e / (γ.det : F)) * x ^ 2) : ℂ) * (τ w : ℂ)) =
    eF (evenCuspQuad e γ x) τ := by
  dsimp only [eF, evenCuspQuad]; congr 1
  simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hΔ : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp γ.det.ne_zero)
  simp only [map_mul, map_div₀, map_ofNat, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
  field_simp [hΔ]

/-- Integral ideal `H = {h ∈ 𝓞_F : (h : F) ∈ cuspBaseUnit he0 one_ne_zero ac}`. -/
def evenCuspBaseIdeal {e : F} (he0 : e ≠ 0) (ac : F) : Ideal (𝓞 F) :=
  (cuspBaseUnit he0 (n := 1) one_ne_zero ac : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F)

omit [IsTotallyReal F] in
lemma evenCuspBaseIdeal_ne_bot {e : F} (he0 : e ≠ 0) (ac : F) :
    evenCuspBaseIdeal he0 ac ≠ ⊥ := by
  intro hbot
  apply (cuspBaseUnit he0 (n := 1) one_ne_zero ac).ne_zero
  refine le_antisymm (fun x hx ↦ ?_) (FractionalIdeal.zero_le _)
  obtain ⟨r, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp (cuspBaseUnit_le_one he0 one_ne_zero ac hx)
  have hr : r ∈ evenCuspBaseIdeal he0 ac := hx
  rw [hbot, Submodule.mem_bot] at hr; rw [hr, map_zero]; exact zero_mem _

omit [Fact p.Prime] in
lemma evenCusp_quad_phase_periodic {cl : NarrowClassGroup F}
    {e : F} (he : IsOddPolChoice (P.t cl) p e) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0) (t h : 𝓞 F)
    (hh : h ∈ evenCuspBaseIdeal (ne_zero_of_isTotallyPositive he.2.1)
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0)) :
    let ac := (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w (e * ac * ((t + h : 𝓞 F) : F) ^ 2) : ℂ)) =
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      (realEmb w (e * ac * (t : F) ^ 2) : ℂ)) := by
  let he0 := ne_zero_of_isTotallyPositive he.2.1
  let ac := (γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  have hh_dual : e * ac * (h : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have := cuspBaseUnit_mul_ac_le_dual he0 (n := 1) one_ne_zero ac
      (mem_singleton_mul.mpr ⟨(h : F), hh, rfl⟩)
    rwa [Nat.cast_one, one_mul] at this
  have hhalf : (2 : F)⁻¹ * (e * ac * (h : F) ^ 2) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    evenCusp_quad_mem_two_dual he hγ hc h hh_dual
  have hth : e * ac * (t : F) * (h : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show e * ac * (t : F) * (h : F) = (t : F) * (e * ac * (h : F)) by ring, ← Algebra.smul_def]
    exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem t hh_dual
  have h1 := exp_two_pi_I_trace_eq_one_of_mem_dual
    ((dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hhalf hth)
  calc _ = Complex.exp (2 * Real.pi * Complex.I * ∑ w,
          (realEmb w ((2 : F)⁻¹ * (e * ac * (h : F) ^ 2) + e * ac * (t : F) * (h : F)) : ℂ)) *
        Complex.exp (Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (t : F) ^ 2) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hF : e * ac * ((t + h : 𝓞 F) : F) ^ 2 =
            2 * ((2 : F)⁻¹ * (e * ac * (h : F) ^ 2) + e * ac * (t : F) * (h : F)) +
              e * ac * (t : F) ^ 2 := by
          push_cast; field_simp; ring
        rw [hF, map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_ofNat]; ring
    _ = _ := by rw [h1, one_mul]

omit [Fact p.Prime] in
lemma evenCusp_gaussSum_ne_zero {cl : NarrowClassGroup F}
    {e : F} (he : IsOddPolChoice (P.t cl) p e) {γ : GL (Fin 2) F} (hγ : IsEvenCuspMat P cl γ)
    (hc : (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0)
    [Fintype (𝓞 F ⧸ evenCuspBaseIdeal (ne_zero_of_isTotallyPositive he.2.1)
      ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0))] :
    (∑ t : 𝓞 F ⧸ evenCuspBaseIdeal (ne_zero_of_isTotallyPositive he.2.1)
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 / (γ : Matrix (Fin 2) (Fin 2) F) 1 0),
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        (realEmb w (e * ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 /
          (γ : Matrix (Fin 2) (Fin 2) F) 1 0) * (t.out : F) ^ 2) : ℂ))) ≠ 0 := by
  classical
  let he0 := ne_zero_of_isTotallyPositive he.2.1
  let a := (γ : Matrix (Fin 2) (Fin 2) F) 0 0; let c := (γ : Matrix (Fin 2) (Fin 2) F) 1 0
  let ac := a / c; let H := evenCuspBaseIdeal he0 ac
  let qf (x : 𝓞 F) : ℂ :=
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (e * ac * (x : F) ^ 2) : ℂ))
  have hqf_eq {x y : 𝓞 F} (hxy : x - y ∈ H) : qf x = qf y := by
    have := evenCusp_quad_phase_periodic he hγ hc y (x - y) hxy
    simpa only [qf, add_sub_cancel] using this
  have hconj (x : 𝓞 F) : starRingEnd ℂ (qf x) =
      Complex.exp (-(Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (x : F) ^ 2) : ℂ))) := by
    dsimp only [qf]; rw [← Complex.exp_conj]; congr 1
    simp [map_mul, map_sum, Complex.conj_ofReal, Complex.conj_I]
  let G := ∑ t : 𝓞 F ⧸ H, qf t.out
  have hnorm_sq : G * starRingEnd ℂ G = (Fintype.card (𝓞 F ⧸ H) : ℂ) := by
    dsimp only [G]; rw [map_sum, Finset.sum_mul]
    rw [show (∑ t₁ : 𝓞 F ⧸ H, qf t₁.out * ∑ t₂ : 𝓞 F ⧸ H, starRingEnd ℂ (qf t₂.out)) =
        ∑ s : 𝓞 F ⧸ H, qf s.out * ∑ t₂ : 𝓞 F ⧸ H,
          Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (t₂.out : F)) : ℂ)) by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t₂ _ ↦ ?_
      rw [← Equiv.sum_comp (Equiv.addRight t₂)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hrep : (s + t₂).out - (s.out + t₂.out) ∈ H :=
        (Submodule.Quotient.eq H).mp (by
          rw [Submodule.Quotient.mk_add]
          exact (Quotient.out_eq (s + t₂)).trans
            (congrArg₂ (· + ·) (Quotient.out_eq s).symm (Quotient.out_eq t₂).symm))
      change qf (s + t₂).out * starRingEnd ℂ (qf t₂.out) = _
      rw [hqf_eq hrep, hconj]; dsimp only [qf]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hF : e * ac * ((s.out + t₂.out : 𝓞 F) : F) ^ 2 =
          e * ac * (s.out : F) ^ 2 + 2 * (e * ac * (s.out : F) * (t₂.out : F)) +
            e * ac * (t₂.out : F) ^ 2 := by push_cast; ring
      rw [hF]; simp only [map_add, map_mul, map_ofNat, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_ofNat]; ring]
    rw [Finset.sum_eq_single (0 : 𝓞 F ⧸ H)]
    · have h0 : (0 : 𝓞 F ⧸ H).out ∈ H :=
        (Submodule.Quotient.mk_eq_zero H).mp (Quotient.out_eq (0 : 𝓞 F ⧸ H))
      have hq0 : qf (0 : 𝓞 F ⧸ H).out = 1 := by
        rw [hqf_eq (by simpa using h0 : (0 : 𝓞 F ⧸ H).out - 0 ∈ H)]; simp [qf]
      have ht1 (t₂ : 𝓞 F ⧸ H) :
          Complex.exp (2 * Real.pi * Complex.I *
            ∑ w, (realEmb w (e * ac * ((0 : 𝓞 F ⧸ H).out : F) * (t₂.out : F)) : ℂ)) = 1 := by
        refine exp_two_pi_I_trace_eq_one_of_mem_dual ?_
        have hd : e * ac * ((0 : 𝓞 F ⧸ H).out : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have := cuspBaseUnit_mul_ac_le_dual he0 (n := 1) one_ne_zero ac
            (mem_singleton_mul.mpr ⟨((0 : 𝓞 F ⧸ H).out : F), h0, rfl⟩)
          rwa [Nat.cast_one, one_mul] at this
        rw [mul_comm, ← Algebra.smul_def]
        exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem t₂.out hd
      rw [hq0, one_mul, Finset.sum_congr rfl fun t₂ _ ↦ ht1 t₂,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    · intro s _ hs0
      have hnot_dual : e * ac * (s.out : F) ∉ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        intro hd; apply hs0
        rw [← Quotient.out_eq s]; change Submodule.Quotient.mk s.out = Submodule.Quotient.mk 0
        rw [Submodule.Quotient.eq, sub_zero]
        show (s.out : F) ∈ (cuspBaseUnit he0 (n := 1) one_ne_zero ac : FractionalIdeal (𝓞 F)⁰ F)
        rw [← dual_dual (A := ℤ) (K := ℚ)
            (cuspBaseUnit he0 (n := 1) one_ne_zero ac : FractionalIdeal (𝓞 F)⁰ F),
          mem_dual (A := ℤ) (K := ℚ) (dual_ne_zero ℤ ℚ (cuspBaseUnit he0 (n := 1) one_ne_zero ac).ne_zero),
          dual_cuspBaseUnit_eq_mul_cuspDualU1 he0 hc]
        intro x hx
        obtain ⟨y, hy, rfl⟩ := mem_singleton_mul.mp hx
        obtain ⟨u₀, u₁, hu₁, rfl⟩ := exists_cuspDualU1_decomp he0 γ hy
        rw [Algebra.traceForm_apply]
        have hmem : (s.out : F) * ((e / c) * ((u₀ : F) * a + u₁ * c)) ∈
            dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [show (s.out : F) * ((e / c) * ((u₀ : F) * a + u₁ * c)) =
              (u₀ : F) * (e * ac * (s.out : F)) + (s.out : F) * (e * u₁) by
            dsimp only [ac, c]; field_simp [hc]]
          refine (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
          · rw [← Algebra.smul_def]
            exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem u₀ hd
          · obtain ⟨d₁, hd₁, rfl⟩ := mem_singleton_mul.mp hu₁
            rw [mul_inv_cancel_left₀ he0, ← Algebra.smul_def]
            exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem s.out hd₁
        obtain ⟨m, hm⟩ := (mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mp
          hmem 1 (one_mem_one (𝓞 F)⁰)
        exact ⟨m, by rwa [Algebra.traceForm_apply, mul_one] at hm⟩
      have hex : ∃ r : 𝓞 F, ∀ m : ℤ, Algebra.trace ℚ F (e * ac * (s.out : F) * (r : F)) ≠ m := by
        by_contra hall; push Not at hall; apply hnot_dual
        exact (mem_dual (A := ℤ) (K := ℚ) (one_ne_zero : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0)).mpr fun x hx ↦ by
          obtain ⟨r, rfl⟩ := (mem_one_iff (𝓞 F)⁰).mp hx
          obtain ⟨m, hm⟩ := hall r
          exact ⟨m, by rw [Algebra.traceForm_apply]; exact hm.symm⟩
      obtain ⟨r, hr⟩ := hex
      let χ (t : 𝓞 F ⧸ H) : ℂ :=
        Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (t.out : F)) : ℂ))
      have hχ_well {x y : 𝓞 F} (hxy : x - y ∈ H) :
          Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (x : F)) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (y : F)) : ℂ)) := by
        have hd : e * ac * (s.out : F) * ((x - y : 𝓞 F) : F) ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have h1 := cuspBaseUnit_mul_ac_le_dual he0 (n := 1) one_ne_zero ac
            (mem_singleton_mul.mpr ⟨((x - y : 𝓞 F) : F), hxy, rfl⟩)
          simp only [Nat.cast_one, one_mul] at h1
          rw [show e * ac * (s.out : F) * ((x - y : 𝓞 F) : F) =
              (s.out : F) * (e * ac * ((x - y : 𝓞 F) : F)) by ring, ← Algebra.smul_def]
          exact (dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem s.out h1
        calc Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (x : F)) : ℂ))
            = Complex.exp (2 * Real.pi * Complex.I *
                  ∑ w, (realEmb w (e * ac * (s.out : F) * ((x - y : 𝓞 F) : F)) : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (y : F)) : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              push_cast; rw [mul_sub, map_sub, Complex.ofReal_sub]; ring
          _ = _ := by rw [exp_two_pi_I_trace_eq_one_of_mem_dual hd, one_mul]
      let r₀ : 𝓞 F ⧸ H := Submodule.Quotient.mk r
      have hχ_ne : χ r₀ ≠ 1 := by
        have heq : χ r₀ = Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (e * ac * (s.out : F) * (r : F)) : ℂ)) :=
          hχ_well ((Submodule.Quotient.eq H).mp (Quotient.out_eq r₀))
        rw [heq, ne_eq, exp_two_pi_I_trace_eq_one_iff]; rintro ⟨m, hm⟩; exact hr m hm
      have hmul : χ r₀ * ∑ t, χ t = ∑ t, χ t := by
        rw [Finset.mul_sum]
        conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft r₀)]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hrep : (r₀ + t).out - (r₀.out + t.out) ∈ H :=
          (Submodule.Quotient.eq H).mp (by
            rw [Submodule.Quotient.mk_add]
            exact (Quotient.out_eq (r₀ + t)).trans
              (congrArg₂ (· + ·) (Quotient.out_eq r₀).symm (Quotient.out_eq t).symm))
        change χ r₀ * χ t = χ (r₀ + t)
        rw [show χ (r₀ + t) = _ from hχ_well hrep]; dsimp only [χ]; rw [← Complex.exp_add]; congr 1
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        push_cast; rw [mul_add, map_add, Complex.ofReal_add]; ring
      have h0 : ∑ t, χ t = 0 :=
        (mul_eq_zero.mp (show (χ r₀ - 1) * ∑ t, χ t = 0 by linear_combination hmul)).resolve_left
          (sub_ne_zero.mpr hχ_ne)
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  intro hG0; have hG0' : G = 0 := hG0; rw [hG0', zero_mul] at hnorm_sq
  exact (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := 𝓞 F ⧸ H)).ne') hnorm_sq.symm


end SinglePoissonFormulas

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
