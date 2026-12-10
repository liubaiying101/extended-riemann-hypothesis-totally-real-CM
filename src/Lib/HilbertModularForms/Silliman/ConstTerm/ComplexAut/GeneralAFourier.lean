module

public import Lib.HilbertModularForms.Geometry.Engine.RMKoecherPrinciple
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.QSeriesTwists
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherFourier
import Lib.HilbertModularForms.Geometry.Engine.RMKoecherTorus
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Upper-Triangular Scale-Twist `q`-Series and Finite-Index Unit Convergence (`GeneralAFourier`)

1. `borelDiagFactor_rat` & `automorphyFactor_E12_mul_diagGLF`: even-weight automorphy factor of
   `E₁₂(t) * diag(a, d)` is rational (`ℚ`), constant in `τ`, and independent of `t`.
2. `scaleQ`, `scaleQ_map`, `isConvergentQSeries_scaleQ_twistQ`, and `twistQ_map_of_mem`:
   exact `q`-series transformation under `E₁₂(t) * diag(a, δ / a)` and its `τ : ℂ ≃+* ℂ`
   equivariance sending `t ↦ c_σ * t`.
3. `dualFracUnit` & `isConvergentQSeries_of_unitInv`: convergent `q`-series for `I`-periodic
   holomorphic functions invariant under `u²` (`u ∈ U` finite-index).
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain Module NumberField NumberField.InfinitePlace Submodule
  TauCeti UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

section ScaleAndTwistQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma prod_realEmb_eq_norm' (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _ fun _ ↦ rfl
  exact_mod_cast h

lemma isTotallyPositive_ne_zero {x : F} (hx : NumberField.IsTotallyPositive x) : x ≠ 0 :=
  fun h ↦ by
    have := NumberField.isTotallyPositive_iff.mp hx (Classical.arbitrary _) (IsTotallyReal.isReal _)
    simp [h] at this

/-- Rational automorphy factor of `E₁₂ t * diag(a, d)` at even weight `K`. -/
def borelDiagFactor_rat (K : ℤ) (a d : F) : ℚ :=
  |Algebra.norm ℚ (a * d)| ^ (K / 2) * (Algebra.norm ℚ d) ^ (-K)

lemma automorphyFactor_E12_mul_diagGLF {K : ℤ} (hK : Even K) {a d : F} (ha : a ≠ 0) (hd : d ≠ 0)
    (t : F) (τ : HilbertHalfSpace F) :
    automorphyFactor K (E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 d hd)) τ =
      (borelDiagFactor_rat K a d : ℂ) := by
  let γ := E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 d hd)
  have hdet : (γ.det : F) = a * d := by
    simp [γ, map_mul, E12_coe, diagGLF, TauCeti.det_diagGL, Matrix.det_fin_two]
  obtain ⟨m, rfl⟩ := hK
  have hdiv2 : ((m + m : ℤ) : ℝ) / 2 = (m : ℝ) := by push_cast; ring
  have hdetN : detNormFactor (m + m) γ = ((|Algebra.norm ℚ (a * d)| ^ m : ℚ) : ℂ) := by
    rw [detNormFactor, hdet, hdiv2, Real.rpow_intCast]; simp [← Rat.cast_abs]
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ) (τ w) = (realEmb w d : ℂ) := by
    have hm10 : ((toGLReal w γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := by
      simp [γ, toGLReal, E12_coe, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
    have hm11 : ((toGLReal w γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = realEmb w d := by
      simp [γ, toGLReal, E12_coe, diagGLF, Matrix.mul_apply, Fin.sum_univ_two]
    simp [UpperHalfPlane.denom, hm10, hm11]
  have hprod : ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ (-(m + m)) =
      (((Algebra.norm ℚ d) ^ (-(m + m)) : ℚ) : ℂ) := by
    calc ∏ w : InfinitePlace F, UpperHalfPlane.denom (toGLReal w γ) (τ w) ^ (-(m + m))
        = ∏ w : InfinitePlace F, (realEmb w d : ℂ) ^ (-(m + m)) :=
          Finset.prod_congr rfl fun w _ ↦ by rw [hden w]
      _ = (∏ w : InfinitePlace F, (realEmb w d : ℂ)) ^ (-(m + m)) := by rw [← Finset.prod_zpow]
      _ = (((Algebra.norm ℚ d) ^ (-(m + m)) : ℚ) : ℂ) := by
          rw [← Complex.ofReal_prod, prod_realEmb_eq_norm']; push_cast; rfl
  rw [automorphyFactor, hdetN, hprod]
  dsimp only [borelDiagFactor_rat]
  rw [show (m + m : ℤ) / 2 = m by omega]; push_cast; rfl

omit [NumberField F] [IsTotallyReal F] in
lemma isTotallyPositive_inv' {u : F} (hu : NumberField.IsTotallyPositive u) :
    NumberField.IsTotallyPositive u⁻¹ :=
  NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
    rw [map_inv₀]; exact inv_pos.mpr (NumberField.isTotallyPositive_iff.mp hu w hw)

lemma eF_E12_mul_diagGLF_smul {a δ : F} (ha : a ≠ 0) (hδ : NumberField.IsTotallyPositive δ)
    (t ν : F) (τ : HilbertHalfSpace F) :
    let hda : δ / a ≠ 0 := div_ne_zero (isTotallyPositive_ne_zero hδ) ha
    let u : F := a ^ 2 / δ
    eF ν ((E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)) • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w (ν * t) : ℂ)) *
        eF (u * ν) τ := by
  intro hda u
  let Dmat := diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)
  have hDpos : Dmat ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff]
    simpa [Dmat, diagGLF, TauCeti.det_diagGL, mul_div_cancel₀ _ ha] using hδ
  have hEpos : E12 t ∈ GL2Plus F := E12_mem_GL2Plus t
  have hact (w : InfinitePlace F) :
      (((E12 t * Dmat) • τ) w : ℂ) = (realEmb w u : ℂ) * (τ w : ℂ) + (realEmb w t : ℂ) := by
    rw [mul_smul, smul_apply, smul_apply,
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hEpos w)]
    have hδw : realEmb w δ ≠ 0 := (map_ne_zero _).mpr (isTotallyPositive_ne_zero hδ)
    have haw : realEmb w a ≠ 0 := (map_ne_zero _).mpr ha
    have he1 : UpperHalfPlane.num (toGLReal w (E12 t))
        ((toGLReal w Dmat • τ w : UpperHalfPlane) : ℂ) =
        ((toGLReal w Dmat • τ w : UpperHalfPlane) : ℂ) + (realEmb w t : ℂ) := by
      simp [toGLReal, UpperHalfPlane.num, E12_coe]
    have he2 : UpperHalfPlane.denom (toGLReal w (E12 t))
        ((toGLReal w Dmat • τ w : UpperHalfPlane) : ℂ) = 1 := by
      simp [toGLReal, UpperHalfPlane.denom, E12_coe]
    have hd1 : UpperHalfPlane.num (toGLReal w Dmat) ((τ w : UpperHalfPlane) : ℂ) =
        (realEmb w a : ℂ) * (τ w : ℂ) := by
      simp [Dmat, toGLReal, UpperHalfPlane.num, diagGLF]
    have hd2 : UpperHalfPlane.denom (toGLReal w Dmat) ((τ w : UpperHalfPlane) : ℂ) =
        (realEmb w (δ / a) : ℂ) := by
      simp [Dmat, toGLReal, UpperHalfPlane.denom, diagGLF]
    rw [he1, he2, div_one, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hDpos w), hd1, hd2]
    have hu_eq : (realEmb w u : ℂ) = (realEmb w a : ℂ) / (realEmb w (δ / a) : ℂ) := by
      dsimp only [u]; rw [map_div₀, map_div₀, map_pow, Complex.ofReal_div, Complex.ofReal_div,
        Complex.ofReal_pow]
      field_simp [haw, hδw]
    rw [hu_eq]; ring
  have hsum : ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (((E12 t * Dmat) • τ) w : ℂ) =
      (∑ w : InfinitePlace F, (realEmb w (ν * t) : ℂ)) +
        ∑ w : InfinitePlace F, (realEmb w (u * ν) : ℂ) * (τ w : ℂ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [hact w]; simp only [map_mul, Complex.ofReal_mul]; ring
  change Complex.exp (2 * Real.pi * Complex.I *
      ∑ w : InfinitePlace F, (realEmb w ν : ℂ) * (((E12 t * Dmat) • τ) w : ℂ)) = _
  rw [hsum, mul_add, Complex.exp_add]; rfl

omit [NumberField.IsTotallyReal F] in
lemma inv_mul_mem_of_span_mul {u : F} (hu0 : u ≠ 0) (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {x : F} (hx : x ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (M : FractionalIdeal (𝓞 F)⁰ F)) :
    u⁻¹ * x ∈ (M : FractionalIdeal (𝓞 F)⁰ F) := by
  have hm := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ u⁻¹) hx
  rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu0, map_one, one_mul] at hm

/-- Scale a formal `q`-series lattice by a totally positive element `u ≫ 0`:
`(scaleQ u hu M uM S).coeff ν = S.coeff (u⁻¹ * ν)`. -/
def scaleQ {R : Type*} [CommRing R] (u : F) (hu : NumberField.IsTotallyPositive u)
    (M uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (M : FractionalIdeal (𝓞 F)⁰ F)) :
    FormalQSeries F M R →+* FormalQSeries F uM R where
  toFun S := ⟨fun ν ↦ S.coeff ⟨u⁻¹ * ν.1,
    inv_mul_mem_of_span_mul (isTotallyPositive_ne_zero hu) M (huM ▸ ν.2.1),
    ν.2.2.elim (fun h ↦ Or.inl (by simp [h]))
      (fun hp ↦ Or.inr ((isTotallyPositive_inv' hu).mul hp))⟩⟩
  map_one' := by
    ext ν; change (if _ then (1 : R) else 0) = if _ then 1 else 0
    have h0 : (⟨u⁻¹ * ν.1,
        inv_mul_mem_of_span_mul (isTotallyPositive_ne_zero hu) M (huM ▸ ν.2.1),
        ν.2.2.elim (fun h ↦ Or.inl (by simp [h]))
          (fun hp ↦ Or.inr ((isTotallyPositive_inv' hu).mul hp))⟩ = PosSupport.zero M) ↔
        ν = PosSupport.zero uM := by
      simp [PosSupport.zero, Subtype.ext_iff, isTotallyPositive_ne_zero hu]
    simp only [h0]
  map_zero' := by ext ν; rfl
  map_add' f g := by ext ν; rfl
  map_mul' f g := by
    ext ν
    have hu0 : u ≠ 0 := isTotallyPositive_ne_zero hu
    have hmemM (x : PosSupport uM) : u⁻¹ * x.1 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧
        (u⁻¹ * x.1 = 0 ∨ NumberField.IsTotallyPositive (u⁻¹ * x.1)) :=
      ⟨inv_mul_mem_of_span_mul hu0 M (huM ▸ x.2.1),
        x.2.2.elim (fun h ↦ Or.inl (by simp [h])) (fun hp ↦ Or.inr ((isTotallyPositive_inv' hu).mul hp))⟩
    have hmemuM (x : PosSupport M) : u * x.1 ∈ (uM : FractionalIdeal (𝓞 F)⁰ F) ∧
        (u * x.1 = 0 ∨ NumberField.IsTotallyPositive (u * x.1)) :=
      ⟨huM ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u) x.2.1,
        x.2.2.elim (fun h ↦ Or.inl (by simp [h])) (fun hp ↦ Or.inr (hu.mul hp))⟩
    let fwd : PosSupport uM × PosSupport uM → PosSupport M × PosSupport M := fun p ↦
      (⟨u⁻¹ * p.1.1, hmemM p.1⟩, ⟨u⁻¹ * p.2.1, hmemM p.2⟩)
    let bwd : PosSupport M × PosSupport M → PosSupport uM × PosSupport uM := fun p ↦
      (⟨u * p.1.1, hmemuM p.1⟩, ⟨u * p.2.1, hmemuM p.2⟩)
    change (∑ p ∈ posPairs M ⟨_, _⟩, f.coeff p.1 * g.coeff p.2) =
      ∑ p ∈ posPairs uM ν, f.coeff (fwd p).1 * g.coeff (fwd p).2
    symm
    refine Finset.sum_nbij' fwd bwd ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    · intro p hp; rw [FormalQSeries.mem_posPairs] at hp ⊢
      change u⁻¹ * p.1.1 + u⁻¹ * p.2.1 = u⁻¹ * ν.1; rw [← mul_add, hp]
    · intro p hp; rw [FormalQSeries.mem_posPairs] at hp ⊢
      have h2 := congrArg (u * ·) hp
      simpa [bwd, mul_add, ← mul_assoc, mul_inv_cancel₀ hu0] using h2
    · intro p _; exact Prod.ext (Subtype.ext (by simp [fwd, bwd, ← mul_assoc, mul_inv_cancel₀ hu0]))
        (Subtype.ext (by simp [fwd, bwd, ← mul_assoc, mul_inv_cancel₀ hu0]))
    · intro p _; exact Prod.ext (Subtype.ext (by simp [fwd, bwd, ← mul_assoc, inv_mul_cancel₀ hu0]))
        (Subtype.ext (by simp [fwd, bwd, ← mul_assoc, inv_mul_cancel₀ hu0]))

lemma scaleQ_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (u : F) (hu : NumberField.IsTotallyPositive u) (M uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ u * (M : FractionalIdeal (𝓞 F)⁰ F))
    (f : FormalQSeries F M R) :
    TateCuspData.mapFormalQSeries φ (scaleQ u hu M uM huM f) =
      scaleQ u hu M uM huM (TateCuspData.mapFormalQSeries φ f) := rfl

lemma isConvergentQSeries_scaleQ_twistQ {a δ : F} (ha : a ≠ 0) (hδ : NumberField.IsTotallyPositive δ)
    (t : F) (M uM : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (huM : (uM : FractionalIdeal (𝓞 F)⁰ F) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ (a ^ 2 / δ) * (M : FractionalIdeal (𝓞 F)⁰ F))
    {S : FormalQSeries F M ℂ} {G : HilbertHalfSpace F → ℂ} (hS : IsConvergentQSeries S G) :
    let hda : δ / a ≠ 0 := div_ne_zero (isTotallyPositive_ne_zero hδ) ha
    let hu : NumberField.IsTotallyPositive (a ^ 2 / δ) :=
      NumberField.isTotallyPositive_iff.mpr fun w hw ↦ by
        rw [map_div₀, map_pow]
        exact div_pos (sq_pos_of_ne_zero ((map_ne_zero _).mpr ha))
          (NumberField.isTotallyPositive_iff.mp hδ w hw)
    IsConvergentQSeries (scaleQ (a ^ 2 / δ) hu M uM huM (twistQ t S))
      (fun τ ↦ G ((E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)) • τ)) := by
  intro hda hu τ
  let u := a ^ 2 / δ
  have hu0 : u ≠ 0 := isTotallyPositive_ne_zero hu
  let γ := E12 t * diagGLF (Units.mk0 a ha) (Units.mk0 (δ / a) hda)
  have hmemuM (ν : PosSupport M) : u * ν.1 ∈ (uM : FractionalIdeal (𝓞 F)⁰ F) ∧
      (u * ν.1 = 0 ∨ NumberField.IsTotallyPositive (u * ν.1)) :=
    ⟨huM ▸ FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ u) ν.2.1,
      ν.2.2.elim (fun h ↦ Or.inl (by simp [h])) (fun hp ↦ Or.inr (hu.mul hp))⟩
  let fwd : PosSupport M → PosSupport uM := fun ν ↦ ⟨u * ν.1, hmemuM ν⟩
  let bwd : PosSupport uM → PosSupport M := fun μ ↦
    ⟨u⁻¹ * μ.1, inv_mul_mem_of_span_mul hu0 M (huM ▸ μ.2.1),
      μ.2.2.elim (fun h ↦ Or.inl (by simp [h])) (fun hp ↦ Or.inr ((isTotallyPositive_inv' hu).mul hp))⟩
  let e : PosSupport uM ≃ PosSupport M :=
    { toFun := bwd, invFun := fwd
      left_inv μ := Subtype.ext (by simp [bwd, fwd, ← mul_assoc, mul_inv_cancel₀ hu0])
      right_inv ν := Subtype.ext (by simp [bwd, fwd, ← mul_assoc, inv_mul_cancel₀ hu0]) }
  have heF (μ : PosSupport uM) :
      ((scaleQ u hu M uM huM (twistQ t S)).coeff μ) * eF μ.1 τ = S.coeff (e μ) * eF (e μ).1 (γ • τ) := by
    change S.coeff (e μ) *
        Complex.exp (2 * Real.pi * Complex.I * ∑ w : InfinitePlace F, (realEmb w ((e μ).1 * t) : ℂ)) *
        eF μ.1 τ =
      S.coeff (e μ) * eF (e μ).1 (γ • τ)
    rw [eF_E12_mul_diagGLF_smul ha hδ t (e μ).1 τ]
    have hmul : u * (e μ).1 = μ.1 := by simp [e, bwd, ← mul_assoc, mul_inv_cancel₀ hu0]
    rw [hmul]; ring
  exact ⟨(e.summable_iff.mpr (hS (γ • τ)).1).congr fun μ ↦ congrArg norm (heF μ).symm,
    (e.hasSum_iff.mpr (hS (γ • τ)).2).congr_fun fun μ ↦ heF μ⟩

lemma twistQ_map_of_mem {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {σ_ℂ : ℂ ≃+* ℂ}
    {D c_σ M_t : ℕ} (hDt : 0 < M_t) (hMD : M_t ∣ D) (hD : 0 < D)
    (hζσ : σ_ℂ (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ c_σ)
    {t : F} (ht : (M_t : F) * t ∈ FractionalIdeal.dual ℤ ℚ (M : FractionalIdeal (𝓞 F)⁰ F))
    (S : FormalQSeries F M ℂ) :
    TateCuspData.mapFormalQSeries σ_ℂ.toRingHom (twistQ t S) =
      twistQ ((c_σ : F) * t) (TateCuspData.mapFormalQSeries σ_ℂ.toRingHom S) := by
  ext ν
  change σ_ℂ (S.coeff ν * Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ν.1 * t) : ℂ))) =
    σ_ℂ (S.coeff ν) * Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ν.1 * ((c_σ : F) * t)) : ℂ))
  rw [map_mul]; congr 1
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (Units.ne_zero M)).mp ht ν.1 ν.2.1
  have htr : ∑ w : InfinitePlace F, (realEmb w ((M_t : F) * t * ν.1) : ℂ) = (k : ℤ) := by
    have hq : Algebra.trace ℚ F ((M_t : F) * t * ν.1) = (k : ℚ) := by
      simpa [Algebra.traceForm_apply] using hk.symm
    rw [← trace_eq_sum_realEmb, hq]; norm_cast
  have hMtr : ∑ w : InfinitePlace F, (realEmb w (ν.1 * t) : ℂ) = (k : ℂ) / (M_t : ℂ) := by
    have hmul : (M_t : ℂ) * ∑ w, (realEmb w (ν.1 * t) : ℂ) = (k : ℂ) := by
      calc (M_t : ℂ) * ∑ w, (realEmb w (ν.1 * t) : ℂ)
          = ∑ w, (realEmb w ((M_t : F) * t * ν.1) : ℂ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
            simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
        _ = (k : ℂ) := htr
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hDt.ne') (by linear_combination hmul)
  obtain ⟨q, hq⟩ := hMD
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 ↦ by rw [h0, mul_zero] at hq; omega
  have hD0 : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hMt0 : (M_t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hDt.ne'
  have hD_cast : (D : ℂ) = (M_t : ℂ) * (q : ℂ) := by exact_mod_cast hq
  have hexp1 : Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ν.1 * t) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ ((q : ℤ) * k) := by
    rw [hMtr, ← Complex.exp_intCast_mul, hD_cast]
    congr 1; push_cast; field_simp [hMt0, hq0]
  have htr2 : ∑ w : InfinitePlace F, (realEmb w (ν.1 * ((c_σ : F) * t)) : ℂ) =
      (c_σ : ℂ) * ∑ w, (realEmb w (ν.1 * t) : ℂ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]; ring
  have hexp2 : Complex.exp (2 * Real.pi * Complex.I * ∑ w, (realEmb w (ν.1 * ((c_σ : F) * t)) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (D : ℂ)) ^ (((q : ℤ) * k) * (c_σ : ℤ)) := by
    rw [htr2, hMtr, ← Complex.exp_intCast_mul, hD_cast]
    congr 1; push_cast; field_simp [hMt0, hq0]
  rw [hexp1, map_zpow₀, hζσ, ← zpow_natCast, ← zpow_mul, mul_comm (c_σ : ℤ), hexp2]

end ScaleAndTwistQSeries

section UnitInvConvergentQSeries

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- The dual fractional ideal `I^∨` as an element of `(FractionalIdeal (𝓞 F)⁰ F)ˣ`. -/
def dualFracUnit (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : (FractionalIdeal (𝓞 F)⁰ F)ˣ :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F))
    (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero I))

/-- For `2 ≤ [F : ℚ]`, any `I`-periodic holomorphic function invariant under `u²` for a finite-index
subgroup `U ≤ (𝓞 F)ˣ` has a convergent formal `q`-series in `FormalQSeries F (dualFracUnit I) ℂ`. -/
theorem isConvergentQSeries_of_unitInv (hF : 2 ≤ Module.finrank ℚ F)
    {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} (hU : U.index ≠ 0)
    {ψ : HilbertHalfSpace F → ℂ} (hhol : IsHolomorphic ψ) (hper : IsPeriodic I ψ)
    (hunit : ∀ u ∈ U, ∀ z,
      ψ (diagGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom (u ^ 2)) 1 • z) = ψ z) :
    IsConvergentQSeries
      (⟨fun ν ↦ fourierCoeff I ψ ν.1⟩ : FormalQSeries F (dualFracUnit I) ℂ) ψ := by
  have hsupp : ∀ b : F, fourierCoeff I ψ b ≠ 0 → b = 0 ∨ NumberField.IsTotallyPositive b :=
    fun b hb ↦ fourierCoeff_support_totallyPositive_of_unitInv hF hU hhol hper hunit hb
  intro τ
  have hhas := hasSum_fourier_of_support hhol hper hsupp τ
  let emb : PosSupport (dualFracUnit I) →
      {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} :=
    fun μ ↦ ⟨μ.1, μ.2.1⟩
  have hemb : Function.Injective emb := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hnorm0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → ‖fourierCoeff I ψ b.1 * eF b.1 τ‖ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I ψ b.1 = 0
    · simp [h0]
    · exact absurd ⟨⟨b.1, b.2, hsupp b.1 h0⟩, rfl⟩ hb
  have hval0 : ∀ b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)},
      b ∉ Set.range emb → fourierCoeff I ψ b.1 * eF b.1 τ = 0 := fun b hb ↦ by
    by_cases h0 : fourierCoeff I ψ b.1 = 0
    · simp [h0]
    · exact absurd ⟨⟨b.1, b.2, hsupp b.1 h0⟩, rfl⟩ hb
  have hsum_b : Summable fun b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)} ↦
      ‖fourierCoeff I ψ b.1 * eF b.1 τ‖ := by
    let y' : InfinitePlace F → ℝ := fun w ↦ (τ w).im / 2
    have hy' (w) : 0 < y' w := half_pos (τ w).im_pos
    obtain ⟨t₁, _, ht₁⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩ (continuous_comp_realLinCombAt hhol y' hy').norm.continuousOn
    obtain ⟨K_d, hK_d, hKb⟩ := sum_abs_dualEquiv_le_of_pos I
    let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty y'
    have hδ : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun w _ ↦ hy' w
    let C : ℝ := ‖ψ (realLinCombAt I y' hy' t₁)‖
    have hC0 : 0 ≤ C := norm_nonneg _
    have hle_b (b : {x : F // x ∈ FractionalIdeal.dual ℤ ℚ (I : FractionalIdeal (𝓞 F)⁰ F)}) :
        ‖fourierCoeff I ψ b.1 * eF b.1 τ‖ ≤
          C * Real.exp (-(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)|) := by
      by_cases h0 : fourierCoeff I ψ b.1 = 0
      · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg hC0 (Real.exp_pos _).le
      have hbpos := hsupp b.1 h0
      have hnn (w) : 0 ≤ realEmb w b.1 := hbpos.elim (fun h ↦ by simp [h]) fun hp ↦
        (NumberField.isTotallyPositive_iff.mp hp w (NumberField.IsTotallyReal.isReal w)).le
      have heF_eq : ‖eF b.1 τ‖ = Real.exp (-2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im) := by
        simp [eF, Complex.norm_exp, Complex.mul_re, Finset.mul_sum]
      rw [norm_mul, heF_eq]
      refine (mul_le_mul_of_nonneg_right (norm_fourierCoeff_le_exp hhol hper y' hy' (fun _ ht ↦ ht₁ ht) b.1)
        (Real.exp_pos _).le).trans ?_
      rw [mul_assoc, ← Real.exp_add]; refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC0
      have h1 : δ * ∑ w, realEmb w b.1 ≤ ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun w _ ↦ by
          have hyw : y' w + y' w = (τ w).im := add_halves _
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [Finset.inf'_le y' (Finset.mem_univ w), hyw]) (hnn w)
      have hck : 2 * Real.pi * δ / K_d * K_d = 2 * Real.pi * δ := div_mul_cancel₀ _ hK_d.ne'
      calc 2 * Real.pi * ∑ w, realEmb w b.1 * y' w + -2 * Real.pi * ∑ w, realEmb w b.1 * (τ w).im
          = -2 * Real.pi * ∑ w, realEmb w b.1 * ((τ w).im - y' w) := by simp only [mul_sub, Finset.sum_sub_distrib]; ring
        _ ≤ -(2 * Real.pi * (δ * ∑ w, realEmb w b.1)) := by nlinarith [Real.pi_pos]
        _ = -(2 * Real.pi * δ / K_d * (K_d * ∑ w, realEmb w b.1)) := by rw [← mul_assoc (2 * Real.pi * δ / K_d), hck]; ring
        _ ≤ -(2 * Real.pi * δ / K_d) * ∑ j, |(dualEquiv I b j : ℝ)| := by
            rw [neg_mul]; exact neg_le_neg (mul_le_mul_of_nonneg_left (hKb b hbpos) (by positivity))
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle_b
      (((dualEquiv I).summable_iff.mpr (summable_exp_neg_abs_pi_pos (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hδ) hK_d))).mul_left _)
  exact ⟨(Function.Injective.summable_iff hemb hnorm0).mpr hsum_b,
    (Function.Injective.hasSum_iff hemb hval0).mpr hhas⟩

end UnitInvConvergentQSeries

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
