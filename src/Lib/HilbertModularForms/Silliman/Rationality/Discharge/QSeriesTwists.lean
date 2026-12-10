module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.DedekindWhiteheadAux
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGlobalCyclotomic
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtQExpPeriod
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.FormalQEmbed
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.GammaWhitehead
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.Coherent.Basic

/-!
# Formal `q`-Series Twists for `E₁₂(b)` and `diag(u, 1)` (`QSeriesTwists`)

Defines `twistQ` and `unitTwistQ` on `FormalQSeries`, proves their convergence under
`E₁₂(b) • τ` and `diagU1 u • τ`, and records `slash_E12_eq` and `slash_diagU1_eq`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain NumberField NumberField.InfinitePlace Submodule TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section FormalTwists

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Additive shift character `χ_b(ν) = exp(2πi Tr(ν b))` twisting a formal `q`-series under `E₁₂(b)`. -/
def twistQ {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (b : F) :
    FormalQSeries F M ℂ →+* FormalQSeries F M ℂ where
  toFun S := ⟨fun ν ↦ S.coeff ν *
    Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν.1 * b) : ℂ))⟩
  map_one' := by
    ext ν; change (if ν = PosSupport.zero M then (1 : ℂ) else 0) * _ = if ν = PosSupport.zero M then 1 else 0
    split_ifs with h
    · have h0 : ν.1 = 0 := congrArg Subtype.val h
      simp [h0]
    · simp
  map_zero' := by ext ν; change (0 : ℂ) * _ = 0; simp
  map_add' f g := by
    ext ν
    change (f.coeff ν + g.coeff ν) * _ = f.coeff ν * _ + g.coeff ν * _
    ring
  map_mul' f g := by
    ext ν
    have hχ (μ₁ μ₂ : PosSupport M) (h : μ₁.1 + μ₂.1 = ν.1) :
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν.1 * b) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (μ₁.1 * b) : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (μ₂.1 * b) : ℂ)) := by
      rw [← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]; congr 2
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [← h, add_mul, map_add, Complex.ofReal_add]
    change (∑ p ∈ posPairs M ν, f.coeff p.1 * g.coeff p.2) * _ =
      ∑ p ∈ posPairs M ν, (f.coeff p.1 * _) * (g.coeff p.2 * _)
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hχ p.1 p.2 (FormalQSeries.mem_posPairs.mp hp)]; ring

lemma eF_E12_smul (b ν : F) (τ : HilbertHalfSpace F) :
    eF ν (E12 b • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν * b) : ℂ)) *
        eF ν τ := by
  have hact (w : InfinitePlace F) : ((E12 b • τ) w : ℂ) = (τ w : ℂ) + (realEmb w b : ℂ) := by
    have hdet : 0 < ((toGLReal w (E12 b)).det : ℝ) := toGLReal_det_pos (E12_mem_GL2Plus b) w
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, E12_coe]
  simp only [eF, hact, mul_add, Finset.sum_add_distrib, Complex.exp_add]
  have heq : ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (realEmb w b : ℂ) =
      ∑ w : InfinitePlace F, (realEmb w (ν * b) : ℂ) :=
    Finset.sum_congr rfl fun w _ ↦ by simp [map_mul]
  rw [mul_comm, heq]

lemma isConvergentQSeries_twistQ {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (b : F)
    {S : FormalQSeries F M ℂ} {G : HilbertHalfSpace F → ℂ} (hS : IsConvergentQSeries S G) :
    IsConvergentQSeries (twistQ b S) (fun τ ↦ G (E12 b • τ)) := fun τ ↦ by
  have h := hS (E12 b • τ)
  refine ⟨?_, ?_⟩
  · simpa only [twistQ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      eF_E12_smul, mul_assoc] using h.1
  · simpa only [twistQ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      eF_E12_smul, mul_assoc] using h.2

lemma twistQ_embed_eq_self (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (cl : NarrowClassGroup F)
    {b : F} (hb : b ∈ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F))
    (S : FormalQSeries F (P.t cl) ℂ) :
    twistQ b (formalQSeriesEmbed (polarization_le_rmExtQLattice (ep_fn P 𝔫 cl)) ℂ S) =
      formalQSeriesEmbed (polarization_le_rmExtQLattice (ep_fn P 𝔫 cl)) ℂ S := by
  ext ν; change (if h : _ then S.coeff ⟨ν.1, h, ν.2.2⟩ else 0) * _ = _
  split_ifs with hν
  · have hν_dual : ν.1 ∈ FractionalIdeal.dual ℤ ℚ (periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [dual_periodIdeal P cl]; exact hν
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ)
      (Units.ne_zero (periodIdeal P cl))).mp hν_dual b hb
    have htr : ∑ w : InfinitePlace F, (realEmb w (ν.1 * b) : ℂ) = (k : ℤ) := by
      have hq : Algebra.trace ℚ F (ν.1 * b) = (k : ℚ) := by
        simpa [Algebra.traceForm_apply] using hk.symm
      rw [← trace_eq_sum_realEmb, hq]; norm_cast
    rw [htr, show 2 * (Real.pi : ℂ) * Complex.I * (k : ℤ) = (k : ℤ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
    change S.coeff ⟨ν.1, hν, ν.2.2⟩ =
      if h : ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) then S.coeff ⟨ν.1, h, ν.2.2⟩ else 0
    split_ifs; rfl
  · rw [zero_mul]
    change (0 : ℂ) =
      if h : ν.1 ∈ (P.t cl : FractionalIdeal (𝓞 F)⁰ F) then S.coeff ⟨ν.1, h, ν.2.2⟩ else 0
    split_ifs; rfl

omit [NumberField.IsTotallyReal F] in
lemma mul_posSupport_mem {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) (ν : PosSupport M) :
    (u : F) * ν.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
      ((u : F) * ν.1 = 0 ∨ NumberField.IsTotallyPositive ((u : F) * ν.1)) := by
  refine ⟨?_, ?_⟩
  · rw [show (u : F) * ν.1 = (u : 𝓞 F) • ν.1 from (Algebra.smul_def _ _).symm]
    exact Submodule.smul_mem _ _ ν.2.1
  · rcases ν.2.2 with h0 | hp
    · exact Or.inl (by simp [h0])
    · have hutp : NumberField.IsTotallyPositive ((u : 𝓞 F) : F) := by
        simpa [diagU1_coe, Matrix.det_fin_two] using mem_GL2Plus_iff.mp (diagU1_mem_GL2Plus hu)
      exact Or.inr (IsTotallyPositive.mul hutp hp)

/-- Unit rescaling `(unitTwistQ u S).coeff ν = S.coeff (u⁻¹ * ν)` matching `diag(u, 1) • τ`. -/
def unitTwistQ {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F)) :
    FormalQSeries F M ℂ →+* FormalQSeries F M ℂ where
  toFun S := ⟨fun ν ↦ S.coeff ⟨(u⁻¹ : (𝓞 F)ˣ) * ν.1, mul_posSupport_mem (inv_mem hu) ν⟩⟩
  map_one' := by
    ext ν
    have h0 : (⟨((u⁻¹ : (𝓞 F)ˣ) : F) * ν.1, mul_posSupport_mem (inv_mem hu) ν⟩ = PosSupport.zero M) ↔
        ν = PosSupport.zero M := by
      simp only [PosSupport.zero, Subtype.ext_iff, mul_eq_zero]
      simp
    change (if _ then (1 : ℂ) else 0) = if _ then 1 else 0; simp only [h0]
  map_zero' := by ext ν; change FormalQSeries.coeff 0 _ = FormalQSeries.coeff 0 ν; rfl
  map_add' f g := by ext ν; rfl
  map_mul' f g := by
    ext ν
    let fwd : PosSupport M × PosSupport M → PosSupport M × PosSupport M := fun p ↦
      (⟨(u⁻¹ : (𝓞 F)ˣ) * p.1.1, mul_posSupport_mem (inv_mem hu) p.1⟩,
       ⟨(u⁻¹ : (𝓞 F)ˣ) * p.2.1, mul_posSupport_mem (inv_mem hu) p.2⟩)
    let bwd : PosSupport M × PosSupport M → PosSupport M × PosSupport M := fun p ↦
      (⟨(u : F) * p.1.1, mul_posSupport_mem hu p.1⟩,
       ⟨(u : F) * p.2.1, mul_posSupport_mem hu p.2⟩)
    have hcancel : ∀ x : F, (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((u : F) * x) = x := fun x ↦ by
      rw [← mul_assoc]; norm_cast; simp
    have hcancel' : ∀ x : F, (u : F) * ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x) = x := fun x ↦ by
      rw [← mul_assoc]; norm_cast; simp
    change (∑ p ∈ posPairs M ⟨_, _⟩, f.coeff p.1 * g.coeff p.2) =
      ∑ p ∈ posPairs M ν, f.coeff (fwd p).1 * g.coeff (fwd p).2
    symm
    refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp
      rw [FormalQSeries.mem_posPairs] at hp ⊢
      change _ * p.1.1 + _ * p.2.1 = _ * ν.1
      rw [← mul_add, hp]
    · intro p hp
      rw [FormalQSeries.mem_posPairs] at hp ⊢
      have h1 : (u⁻¹ : (𝓞 F)ˣ) * (u : F) * p.1.1 = p.1.1 := by norm_cast; simp
      change (u : F) * p.1.1 + (u : F) * p.2.1 = ν.1
      have h2 := congrArg ((u : F) * ·) hp
      simpa [mul_add, hcancel'] using h2
    · intro p _; exact Prod.ext (Subtype.ext (hcancel' p.1.1)) (Subtype.ext (hcancel' p.2.1))
    · intro p _; exact Prod.ext (Subtype.ext (hcancel p.1.1)) (Subtype.ext (hcancel p.2.1))

lemma eF_diagU1_smul {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (ν : F) (τ : HilbertHalfSpace F) :
    eF ν (diagU1 u • τ) = eF ((u : F) * ν) τ := by
  have hact (w : InfinitePlace F) : ((diagU1 u • τ) w : ℂ) = (realEmb w (u : F) : ℂ) * (τ w : ℂ) := by
    have hdet : 0 < ((toGLReal w (diagU1 u)).det : ℝ) := toGLReal_det_pos (diagU1_mem_GL2Plus hu) w
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, diagU1_coe]
  simp only [eF, hact]; congr 2; refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_mul, Complex.ofReal_mul]; ring

lemma isConvergentQSeries_unitTwistQ {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    {S : FormalQSeries F M ℂ} {G : HilbertHalfSpace F → ℂ} (hS : IsConvergentQSeries S G) :
    IsConvergentQSeries (unitTwistQ hu S) (fun τ ↦ G (diagU1 u • τ)) := fun τ ↦ by
  let bwd : PosSupport M → PosSupport M := fun ν ↦ ⟨(u⁻¹ : (𝓞 F)ˣ) * ν.1, mul_posSupport_mem (inv_mem hu) ν⟩
  let fwd : PosSupport M → PosSupport M := fun μ ↦ ⟨(u : F) * μ.1, mul_posSupport_mem hu μ⟩
  have hbwd_inj : Function.Injective bwd := fun a b h ↦ Subtype.ext <| by
    have h1 := congrArg (fun x : PosSupport M ↦ (u : F) * x.1) h
    have hc (x : F) : (u : F) * ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * x) = x := by rw [← mul_assoc]; norm_cast; simp
    simpa [bwd, hc] using h1
  have hbwd_surj : Function.Surjective bwd := fun μ ↦ ⟨fwd μ, Subtype.ext <| by
    have hc (x : F) : (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ((u : F) * x) = x := by rw [← mul_assoc]; norm_cast; simp
    exact hc μ.1⟩
  let e : PosSupport M ≃ PosSupport M := Equiv.ofBijective bwd ⟨hbwd_inj, hbwd_surj⟩
  have he (ν : PosSupport M) : e ν = bwd ν := rfl
  have heF (ν : PosSupport M) : S.coeff (e ν) * eF (e ν).1 (diagU1 u • τ) =
      (unitTwistQ hu S).coeff ν * eF ν.1 τ := by
    rw [he, eF_diagU1_smul hu]
    have hc : (u : F) * ((((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) * ν.1) = ν.1 := by rw [← mul_assoc]; norm_cast; simp
    change S.coeff (bwd ν) * eF _ τ = S.coeff (bwd ν) * eF ν.1 τ
    rw [hc]
  have h1 := (Equiv.summable_iff e).mpr (hS (diagU1 u • τ)).1
  have h2 := e.hasSum_iff.mpr (hS (diagU1 u • τ)).2
  exact ⟨(funext fun ν ↦ congrArg norm (heF ν)) ▸ h1, (funext fun ν ↦ heF ν) ▸ h2⟩

lemma unitTwistQ_map {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {u : (𝓞 F)ˣ} (hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (σ_ℂ : ℂ ≃+* ℂ) (S : FormalQSeries F M ℂ) :
    unitTwistQ hu (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom S) =
      TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (unitTwistQ hu S) := rfl

lemma slash_E12_eq (W : ℤ) (b : F) (φ : HilbertHalfSpace F → ℂ) (τ : HilbertHalfSpace F) :
    slash W (E12 b) φ τ = φ (E12 b • τ) := by
  have hdet1 : detNormFactor W (E12 b) = 1 := by
    have h : ((E12 b).det : F) = 1 := by simp [E12_coe, Matrix.det_fin_two]
    simp [detNormFactor, h]
  simp [slash, automorphyFactor, hdet1, toGLReal, UpperHalfPlane.denom, E12_coe]

lemma slash_diagU1_eq (W : ℤ) {u : (𝓞 F)ˣ}
    (_hu : u ∈ NumberField.totallyPositiveIntegerUnits (K := F))
    (φ : HilbertHalfSpace F → ℂ) (τ : HilbertHalfSpace F) :
    slash W (diagU1 u) φ τ = φ (diagU1 u • τ) := by
  have hdet1 : detNormFactor W (diagU1 u) = 1 := by
    have h : ((diagU1 u).det : F) = (u : F) := by simp [diagU1_coe, Matrix.det_fin_two]
    have hnmR : |(Algebra.norm ℚ ((u : 𝓞 F) : F) : ℝ)| = 1 := by
      have hi₁ : IsIntegral ℤ (Algebra.norm ℚ ((u : 𝓞 F) : F)) :=
        Algebra.isIntegral_norm ℚ (NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 F))
      have hi₂ : IsIntegral ℤ (Algebra.norm ℚ (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) :=
        Algebra.isIntegral_norm ℚ (NumberField.RingOfIntegers.isIntegral_coe _)
      obtain ⟨m₁, hm₁⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi₁
      obtain ⟨m₂, hm₂⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi₂
      have hm12 : m₁ * m₂ = 1 := Int.cast_injective (α := ℚ) <| by
        have hnorm : Algebra.norm ℚ ((u : 𝓞 F) : F) *
            Algebra.norm ℚ (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
          rw [← map_mul]
          have h1 : ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by norm_cast; simp
          rw [h1, map_one]
        change (algebraMap ℤ ℚ) (m₁ * m₂) = (algebraMap ℤ ℚ) 1
        rw [map_mul, map_one, hm₁, hm₂, hnorm]
      have hunit : IsUnit m₁ := ⟨⟨m₁, m₂, hm12, mul_comm m₁ m₂ ▸ hm12⟩, rfl⟩
      have hm1_abs : |((algebraMap ℤ ℚ m₁ : ℚ) : ℝ)| = 1 := by
        rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> simp
      rwa [hm₁] at hm1_abs
    simp [detNormFactor, h, hnmR]
  simp [slash, automorphyFactor, hdet1, toGLReal, UpperHalfPlane.denom, diagU1_coe]

end FormalTwists

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
