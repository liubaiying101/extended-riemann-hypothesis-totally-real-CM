module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
public import Lib.HilbertModularForms.Geometry.Engine.RMRiemannRelation
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.Lemma

/-!
# Congruence Modular Transformation Law for RM Level Theta Coordinates (`c = 0` Case)

Proves weight-`4` modular invariance of `rmThetaAb ^ 8` and `rmLevelThetaCoord P e n r · s 0 ^ 8`
under every upper-triangular `γ : GL (Fin 2) F` satisfying `IsThetaCongruence P e n r γ` and
`γ 1 0 = 0` (the `c = 0` case only).
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section Helpers

private lemma exp_pi_I_two_trace_eq_one {t : F}
    (ht : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp ht 1 (FractionalIdeal.one_mem_one _)
  have htr : ∑ w : InfinitePlace F, (realEmb w t : ℂ) = (m : ℂ) := by
    rw [← Complex.ofReal_sum, sum_realEmb_eq_trace, show t = t * 1 from (mul_one t).symm, ← Algebra.traceForm_apply, ← hm]; simp
  rw [show Real.pi * Complex.I * ∑ w : InfinitePlace F, 2 * (realEmb w t : ℂ) = m * (2 * Real.pi * Complex.I) by
    rw [← Finset.mul_sum, htr]; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

omit [NumberField.IsTotallyReal F] in
private lemma abs_norm_unit_eq_one (u : (𝓞 F)ˣ) : |Algebra.norm ℚ ((u : 𝓞 F) : F)| = 1 := by
  have hu : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((u : 𝓞 F) : F) = 1 := by
    ext x; simp only [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_one_iff]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * u, by simp [← ha, Algebra.smul_def]⟩,
      fun ⟨a, ha⟩ ↦ ⟨a * u⁻¹, by simp [← ha, Algebra.smul_def]⟩⟩
  have h := congrArg FractionalIdeal.absNorm hu; simp only [FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_one] at h; exact_mod_cast h

private lemma prod_realEmb_eq_norm' (x : F) : ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]; simp only [realEmb, embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x) (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun _ ↦ rfl)]
    exact Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
      ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
      (fun w : InfinitePlace F ↦ InfinitePlace.embedding w x) (fun φ : F →+* ℂ ↦ φ x) fun _ ↦ rfl
  exact_mod_cast h

omit [NumberField.IsTotallyReal F] in
private lemma absNorm_dual_one :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) =
      (|(NumberField.discr F : ℚ)|)⁻¹ := by
  have h1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
  rw [h1, map_inv₀, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F),
    ← Int.cast_natCast, Int.natCast_natAbs]; simp

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma coeIdeal_comap_eq_of_le_one {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≤ 1) :
    (((J : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = J := by
  ext x; simp only [FractionalIdeal.mem_coeIdeal, Submodule.mem_comap, Algebra.linearMap_apply,
    FractionalIdeal.mem_coeToSubmodule]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ hx)
  exact ⟨y, hy.symm ▸ hx, hy⟩

private lemma scale_unit_reduction {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F} {n r : ℕ}
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) :
    ∃ (v : (𝓞 F)ˣ) (γ' : GL (Fin 2) F),
      (∀ i j, γ' i j = ((v⁻¹ : (𝓞 F)ˣ) : F) * γ i j) ∧ (γ'.det : F) = 1 ∧
      (∀ τ : HilbertHalfSpace F, γ' • τ = γ • τ) ∧ (∀ f : HilbertHalfSpace F → ℂ, slash 4 γ' f = slash 4 γ f) ∧
      (∃ a₀ d₀ : 𝓞 F, γ' 0 0 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * a₀ ∧
        γ' 1 1 = 1 + ((8 * (r * r * n) * polDegree P e : ℕ) : F) * d₀) ∧
      γ' 0 1 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
        ((P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1) ∧
      γ' 1 0 ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((8 * (r * r * n) * polDegree P e : ℕ) : F) *
        ((P : FractionalIdeal (𝓞 F)⁰ F) * (FractionalIdeal.dual ℤ ℚ 1)⁻¹) := by
  obtain ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb₀, hc₀⟩ := hγ
  have hv0 : ((v : 𝓞 F) : F) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 F) F) (FaithfulSMul.algebraMap_injective _ _)).mpr v.ne_zero
  let sc : GL (Fin 2) F := Units.map (Matrix.scalar (Fin 2)).toMonoidHom
    (Units.map (algebraMap (𝓞 F) F).toMonoidHom v⁻¹)
  let γ' : GL (Fin 2) F := sc * γ
  have hentry (i j : Fin 2) : γ' i j = ((v⁻¹ : (𝓞 F)ˣ) : F) * γ i j := by
    simp [γ', sc, Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal]
  have hdet' : (γ'.det : F) = 1 := by
    change (γ' : Matrix (Fin 2) (Fin 2) F).det = 1
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (v : F) ^ 2 := by simpa [Matrix.det_fin_two] using hdet
    have hmul_v : ((v⁻¹ : (𝓞 F)ˣ) : F) ^ 2 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) = 1 := by
      rw [hd]; simp only [map_units_inv]; field_simp [hv0]
    rw [Matrix.det_fin_two, hentry, hentry, hentry, hentry]
    linear_combination hmul_v
  have hγplus := isThetaCongruence_mem_GL2Plus ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb₀, hc₀⟩
  have hγ'plus : γ' ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hdet']; exact NumberField.isTotallyPositive_one
  have hsmul (τ : HilbertHalfSpace F) : γ' • τ = γ • τ := by
    ext w; rw [smul_apply, smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ'plus w),
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγplus w)]
    have hvw : (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp (by simp [hv0]))
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
      hentry, map_mul, Complex.ofReal_mul]
    simp_rw [show ∀ a b c d : ℂ, a * b * c + a * d = a * (b * c + d) from fun _ _ _ _ ↦ by ring]
    exact mul_div_mul_left _ _ hvw
  have hslash (f : HilbertHalfSpace F → ℂ) : slash 4 γ' f = slash 4 γ f := by
    ext τ; rw [slash, slash, hsmul, automorphyFactor, automorphyFactor]
    have hnv : |(Algebra.norm ℚ (γ : Matrix (Fin 2) (Fin 2) F).det : ℝ)| = 1 := by
      have hdet_m : (γ : Matrix (Fin 2) (Fin 2) F).det = (v : F) ^ 2 := hdet
      exact_mod_cast (by rw [hdet_m, map_pow, abs_pow, abs_norm_unit_eq_one, one_pow] :
        |Algebra.norm ℚ (γ : Matrix (Fin 2) (Fin 2) F).det| = 1)
    have hdet'_m : (γ' : Matrix (Fin 2) (Fin 2) F).det = 1 := hdet'
    have hdetN : detNormFactor 4 γ' = detNormFactor 4 γ := by simp [detNormFactor, hdet'_m, hnv]
    have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ') (τ w)) ^ (-4 : ℤ) =
        ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ^ (-4 : ℤ) := by
      have hfac (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w γ') (τ w) =
          (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) * UpperHalfPlane.denom (toGLReal w γ) (τ w) := by
        simp only [toGLReal, UpperHalfPlane.denom, Matrix.GeneralLinearGroup.map_apply,
          hentry, map_mul, Complex.ofReal_mul]; ring
      simp_rw [hfac, mul_zpow, Finset.prod_mul_distrib]
      have hv4 : ∏ w : InfinitePlace F, (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) ^ (-4 : ℤ) = 1 := by
        simp_rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, Finset.prod_inv_distrib,
          ← Complex.ofReal_pow, ← Complex.ofReal_prod, Finset.prod_pow, prod_realEmb_eq_norm']
        rcases abs_eq zero_le_one |>.mp (show |(Algebra.norm ℚ ((v⁻¹ : (𝓞 F)ˣ) : F) : ℝ)| = 1 by
          exact_mod_cast abs_norm_unit_eq_one v⁻¹) with h | h <;> rw [h] <;> norm_num
      rw [hv4, one_mul]
    rw [hdetN, hprod]
  have hum {I : FractionalIdeal (𝓞 F)⁰ F} {x : F} (hx : x ∈ I) : ((v⁻¹ : (𝓞 F)ˣ) : F) * x ∈ I := by
    simpa [Algebra.smul_def] using (I : Submodule (𝓞 F) F).smul_mem ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hx
  refine ⟨v, γ', hentry, hdet', hsmul, hslash,
    ⟨((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * a₀, ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * d₀, ?_, ?_⟩, hentry 0 1 ▸ hum hb₀, hentry 1 0 ▸ hum hc₀⟩
  · rw [hentry, ha₀]; simp only [map_mul, map_units_inv]; field_simp [hv0]
  · rw [hentry, hd₀]; simp only [map_mul, map_units_inv]; field_simp [hv0]

end Helpers

section ModularLawCZero

/-- Upper-triangular (`γ 1 0 = 0`) congruence invariance of `rmThetaAb`. -/
theorem rmThetaAb_c_zero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) (hc0 : γ 1 0 = 0)
    {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1)
    (τ : HilbertHalfSpace F) :
    rmThetaAb e n a b (γ • τ) = rmThetaAb e n a b τ := by
  obtain ⟨_, γ', hentry, hdet', hsmul, _, ⟨a₀, d₀, ha₀, hd₀⟩, hb₀, _⟩ := scale_unit_reduction hγ
  rw [← hsmul τ]; have hc0' : γ' 1 0 = 0 := by rw [hentry, hc0, mul_zero]
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hprod : γ' 0 0 * γ' 1 1 = 1 := by
    change (γ' : Matrix (Fin 2) (Fin 2) F).det = 1 at hdet'; rwa [Matrix.det_fin_two, hc0', mul_zero, sub_zero] at hdet'
  let M : ℕ := 8 * (r * r * n) * polDegree P e
  let u₁ : 𝓞 F := 1 + (M : 𝓞 F) * a₀; let u₂ : 𝓞 F := 1 + (M : 𝓞 F) * d₀
  have hu1 : (u₁ : F) = γ' 0 0 := by simp only [u₁, M, ha₀, map_add, map_mul, map_one, map_natCast]
  have hu2 : (u₂ : F) = γ' 1 1 := by simp only [u₂, M, hd₀, map_add, map_mul, map_one, map_natCast]
  have hmul : u₁ * u₂ = 1 := FaithfulSMul.algebraMap_injective (𝓞 F) F (by
    change (u₁ : F) * (u₂ : F) = 1; rw [hu1, hu2, hprod])
  have hpol := polDegree_mul_inv_e_P_le P he
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ha hb
  obtain ⟨p, hp, rfl⟩ := ha; obtain ⟨d, hd, rfl⟩ := hb; obtain ⟨q, hq, hq_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hb₀
  have hshift_int : ((u₂ : F) - 1) * (((2 * r * n : F) * e)⁻¹ * p) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨k, hk⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp
      (hpol (FractionalIdeal.mul_mem_mul (FractionalIdeal.spanSingleton_le_iff_mem.mp le_rfl) hp))
    refine (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨(4 * r : 𝓞 F) * k * d₀, ?_⟩
    have hk' : (k : F) = (polDegree P e : F) * e⁻¹ * p := hk
    change (((4 * r : 𝓞 F) * k * d₀ : 𝓞 F) : F) = _
    rw [hu2, hd₀]; simp only [map_mul, map_natCast, map_ofNat, hk']
    push_cast; field_simp [hr, hn, he0]; ring
  obtain ⟨s₀, hs₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hshift_int
  have hγ'plus : γ' ∈ GL2Plus F := by rw [mem_GL2Plus_iff, hdet']; exact NumberField.isTotallyPositive_one
  let eqv : 𝓞 F ≃ 𝓞 F := ⟨fun x ↦ u₂ * x + s₀, fun y ↦ u₁ * (y - s₀),
    fun x ↦ by simp [← mul_assoc, hmul], fun y ↦ by simp [mul_sub, ← mul_assoc, mul_comm u₂ u₁, hmul]⟩
  rw [rmThetaAb, rmClassicalTheta, rmThetaAb, rmClassicalTheta, ← eqv.tsum_eq]
  refine tsum_congr fun x ↦ ?_
  have h11_ne : γ' 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hprod
  have hxp_eq : ((eqv x : 𝓞 F) : F) + ((2 * r * n : F) * e)⁻¹ * p = (u₂ : F) * ((x : F) + ((2 * r * n : F) * e)⁻¹ * p) := by
    change ((u₂ * x + s₀ : 𝓞 F) : F) + _ = _; simp only [map_add, map_mul, hs₀]; ring
  let xa := (x : F) + ((2 * r * n : F) * e)⁻¹ * p
  have hxa_mem : xa ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [FractionalIdeal.spanSingleton_inv]
    refine Submodule.add_mem _ ?_ (FractionalIdeal.mem_singleton_mul.mpr ⟨p, hp, rfl⟩)
    rw [← FractionalIdeal.spanSingleton_inv]
    have hx_le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) := by
      have h2rn : (2 * r * n : F) * e ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hr)) (Nat.cast_ne_zero.mpr hn)) he0
      rw [← mul_inv_cancel₀ (FractionalIdeal.spanSingleton_ne_zero_iff.mpr h2rn), mul_comm]
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e) ≤ (P : FractionalIdeal (𝓞 F)⁰ F) :=
        FractionalIdeal.spanSingleton_le_iff_mem.mpr <| by
          simpa [Algebra.smul_def, map_ofNat] using
            ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (2 * r * n : 𝓞 F) he.1
      exact mul_le_mul' le_rfl hle
    exact hx_le ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩)
  obtain ⟨px, hpx, hpx_eq⟩ := FractionalIdeal.mem_singleton_mul.mp (by rwa [FractionalIdeal.spanSingleton_inv] at hxa_mem)
  let t := (n : F) * e * (u₂ : F) ^ 2 * xa ^ 2 * (γ' 0 1 / (2 * γ' 1 1)) +
    (n : F) * e * ((u₂ : F) - 1) * xa * (((2 * r * n : F) * e)⁻¹ * d)
  have ht_dual : t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    refine (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)).val.add_mem ?_ ?_
    · rw [show (n : F) * e * (u₂ : F) ^ 2 * xa ^ 2 * (γ' 0 1 / (2 * γ' 1 1)) =
          ((polDegree P e : F) * e⁻¹ * px) * (px * q) * (u₂ : F) by
        rw [hpx_eq, hq_eq, ← hu2]; push_cast; field_simp [hr, hn, he0, hu2 ▸ h11_ne]; ring]
      exact FractionalIdeal.mem_coeToSubmodule.mpr <| by
        simpa only [one_mul, mul_one] using FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul
          (hpol (FractionalIdeal.mul_mem_mul (FractionalIdeal.spanSingleton_le_iff_mem.mp le_rfl) hpx))
          (by simpa [← mul_assoc, mul_inv_cancel₀ P.ne_zero] using FractionalIdeal.mul_mem_mul hpx hq))
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨u₂, rfl⟩)
    · rw [show (n : F) * e * ((u₂ : F) - 1) * xa * (((2 * r * n : F) * e)⁻¹ * d) =
          (2 : F) * ((polDegree P e : F) * e⁻¹ * px) * d * (d₀ : F) by
        rw [hu2, hd₀, hpx_eq]; push_cast; field_simp [hr, hn, he0]; ring]
      exact FractionalIdeal.mem_coeToSubmodule.mpr <| by
        simpa only [one_mul, mul_one] using FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul
          (FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨2, map_ofNat _ 2⟩)
          (hpol (FractionalIdeal.mul_mem_mul (FractionalIdeal.spanSingleton_le_iff_mem.mp le_rfl) hpx))) hd)
          ((FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨d₀, rfl⟩)
  rw [rmThetaTerm, rmThetaTerm]
  conv_rhs => rw [← mul_one (Complex.exp _), ← exp_pi_I_two_trace_eq_one ht_dual, ← Complex.exp_add]
  congr 1; rw [← mul_add]; congr 1; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsmul_w : ((γ' • τ) w : ℂ) = ((realEmb w (γ' 0 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ' 0 1) : ℂ)) / (realEmb w (γ' 1 1) : ℂ) := by
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγ'plus w)]; simp [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom, hc0']
  have hw11 : (realEmb w (γ' 1 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp h11_ne)
  have hwe : (realEmb w e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp he0)
  have hwn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hwr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  have hu_w : (realEmb w (u₂ : F) : ℂ) ^ 2 * (realEmb w (γ' 0 0) : ℂ) = (realEmb w (γ' 1 1) : ℂ) := by
    have h := congrArg (fun z : F ↦ (realEmb w z : ℂ))
      (show (u₂ : F) ^ 2 * γ' 0 0 = γ' 1 1 by rw [hu2]; linear_combination γ' 1 1 * hprod)
    simpa only [map_mul, map_pow, Complex.ofReal_mul, Complex.ofReal_pow] using h
  rw [hsmul_w, hxp_eq]; simp only [t, xa, map_add, map_sub, map_mul, map_div₀, map_inv₀, map_pow, map_one,
    map_ofNat, map_natCast, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast]
  field_simp [hw11, hwe, hwn, hwr]
  rw [← hu_w]; ring

/-- Weight-`4` modular invariance of `rmThetaAb ^ 8` under upper-triangular congruence matrices. -/
theorem slash_rmThetaAb_pow_eight_of_c_zero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) (hc0 : γ 1 0 = 0)
    {a b : F}
    (ha : a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F))
    (hb : b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1) :
    slash 4 γ (fun τ ↦ rmThetaAb e n a b τ ^ 8) = fun τ ↦ rmThetaAb e n a b τ ^ 8 := by
  obtain ⟨_, γ', hentry, hdet', hsmul, hslash, ⟨a₀, d₀, ha₀, hd₀⟩, _, _⟩ := scale_unit_reduction hγ
  rw [← hslash]; ext τ; have hc0' : γ' 1 0 = 0 := by rw [hentry, hc0, mul_zero]
  have hprod : γ' 0 0 * γ' 1 1 = 1 := by
    change (γ' : Matrix (Fin 2) (Fin 2) F).det = 1 at hdet'; rwa [Matrix.det_fin_two, hc0', mul_zero, sub_zero] at hdet'
  let M : ℕ := 8 * (r * r * n) * polDegree P e
  let u₁ : 𝓞 F := 1 + (M : 𝓞 F) * a₀; let u₂ : 𝓞 F := 1 + (M : 𝓞 F) * d₀
  have hu1 : (u₁ : F) = γ' 0 0 := by simp only [u₁, M, ha₀, map_add, map_mul, map_one, map_natCast]
  have hu2 : (u₂ : F) = γ' 1 1 := by simp only [u₂, M, hd₀, map_add, map_mul, map_one, map_natCast]
  have hmul : u₁ * u₂ = 1 := FaithfulSMul.algebraMap_injective (𝓞 F) F (by
    change (u₁ : F) * (u₂ : F) = 1; rw [hu1, hu2, hprod])
  let u₀ : (𝓞 F)ˣ := ⟨u₁, u₂, hmul, mul_comm u₁ u₂ ▸ hmul⟩
  have hprod_den : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ') (τ w)) ^ (-4 : ℤ) = 1 := by
    have hden (w : InfinitePlace F) : UpperHalfPlane.denom (toGLReal w γ') (τ w) = (realEmb w (γ' 1 1) : ℂ) := by
      simp [toGLReal, UpperHalfPlane.denom, hc0']
    simp_rw [hden, zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, Finset.prod_inv_distrib,
      ← Complex.ofReal_pow, ← Complex.ofReal_prod, Finset.prod_pow, ← hu2, prod_realEmb_eq_norm']
    rcases abs_eq zero_le_one |>.mp (show |(Algebra.norm ℚ (u₂ : F) : ℝ)| = 1 by
      exact_mod_cast abs_norm_unit_eq_one u₀⁻¹) with h | h <;> rw [h] <;> norm_num
  rw [slash, automorphyFactor, show detNormFactor 4 γ' = 1 by simp [detNormFactor, hdet'], hprod_den,
    mul_one, one_mul, hsmul, rmThetaAb_c_zero he hn hr hγ hc0 ha hb τ]

/-- Every `rmLevelThetaCoord P e n r τ s 0` equals a `τ`-independent constant times `rmThetaAb`. -/
theorem rmLevelThetaCoord_eq_const_mul_rmThetaAb (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    (s : RMLevelIndex P e (r * r * n)) :
    ∃ (C : ℂ) (a b : F),
      a ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) ∧
      b ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 ∧
      ∀ τ : HilbertHalfSpace F, rmLevelThetaCoord P e n r τ s 0 = C * rmThetaAb e n a b τ := by
  let y₀ : F := if s.1 = 0 then 0 else rmThetaLift P e (r * r * n) s.1
  let y₁ : F := if s.2 = 0 then 0 else rmDualLift1 P e (r * r * n) s.2
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  have hy0 : (r : F) * y₀ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * (P : FractionalIdeal (𝓞 F)⁰ F) := by
    have hy : y₀ ∈ rmDualIdeal0 P e (r * r * n) := by dsimp [y₀]; split_ifs <;> [exact zero_mem _; exact rmThetaLift_mem P e _ s.1]
    rw [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy
    obtain ⟨p, hp, hpy⟩ := hy; rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨(2 : 𝓞 F) • p, (P : Submodule (𝓞 F) F).smul_mem 2 hp, by
      rw [hpy, show ((2 : 𝓞 F) • p) = 2 * p by rw [Algebra.smul_def, map_ofNat]]; push_cast; field_simp [hr, hn, he0]⟩
  have hy1 : (r : F) * y₁ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((2 * r * n : F) * e))⁻¹ * FractionalIdeal.dual ℤ ℚ 1 := by
    have hy : y₁ ∈ rmDualIdeal1 e (r * r * n) := by dsimp [y₁]; split_ifs <;> [exact zero_mem _; exact (Quotient.out s.2 : rmDualIdeal1 e _).2]
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy
    obtain ⟨d, hd, hdy⟩ := hy; rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul]
    exact ⟨(2 : 𝓞 F) • d, (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem 2 hd, by
      rw [hdy, show ((2 : 𝓞 F) • d) = 2 * d by rw [Algebra.smul_def, map_ofNat]]; push_cast; field_simp [hr, hn, he0]⟩
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
  let Φ : ℂ := Real.pi * Complex.I * ∑ w : InfinitePlace F, (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) * (realEmb w y₀ : ℂ) * (realEmb w y₁ : ℂ)
  refine ⟨(rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]))⁻¹ * Complex.exp (-Φ), (r : F) * y₀, (r : F) * y₁, hy0, hy1, fun τ ↦ ?_⟩
  have hmult : rmRescaledMult P e n r τ (rmPeriodMap τ ![y₀, y₁]) = rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]) := by
    simp only [rmRescaledMult, rmMultiplier_rmPeriodMap_const e (r * r * n) τ τ₀ ![y₀, y₁]]
  obtain ⟨m₀, hm₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (rmThetaLift_zero_mem_lat P e n)
  have hθ0 : rmClassicalTheta e n τ (rmThetaLift P e n 0) ((r : ℂ) • rmPeriodMap τ ![y₀, y₁]) =
      rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ ![y₀, y₁]) := by
    change (m₀ : F) = rmThetaLift P e n 0 at hm₀; rw [← hm₀, ← zero_add (m₀ : F), rmClassicalTheta_add_int]
  have harg : Complex.exp (-(rmAutomorphyForm e (r * r * n) τ (rmPeriodMap τ ![y₀, y₁]) (rmPeriodMap τ ![y₀, y₁]) / 2)) *
      rmGaussFactor e n τ ((r : ℂ) • rmPeriodMap τ ![y₀, y₁]) =
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, (((r * r * n : ℕ) : ℝ) * realEmb w e : ℂ) *
        ((realEmb w y₀ : ℂ) ^ 2 * (τ w : ℂ) + (realEmb w y₀ : ℂ) * (realEmb w y₁ : ℂ))) := by
    have hg : rmGaussFactor e n τ ((r : ℂ) • rmPeriodMap τ ![y₀, y₁]) = rmGaussFactor e (r * r * n) τ (rmPeriodMap τ ![y₀, y₁]) := by
      simp only [rmGaussFactor, Pi.smul_apply, smul_eq_mul]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    rw [hg, rmGaussFactor, ← Complex.exp_add]; congr 1
    simp only [rmAutomorphyForm_apply, Finset.sum_div, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have him : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have htau : (τ w : ℂ) = (τ w).re + Complex.I * (τ w).im := by rw [← Complex.re_add_im (τ w)]; simp [mul_comm Complex.I]
    have haw : rmPeriodMap τ ![y₀, y₁] w = (realEmb w y₀ : ℂ) * (τ w : ℂ) + (realEmb w y₁ : ℂ) := by simp [rmPeriodMap]
    have hconj : starRingEnd ℂ (rmPeriodMap τ ![y₀, y₁] w) = (realEmb w y₀ : ℂ) * ((τ w).re - Complex.I * (τ w).im) + (realEmb w y₁ : ℂ) := by
      rw [haw, htau]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj, haw, htau]; push_cast; field_simp [him]; ring
  simp only [rmLevelThetaCoord, show rmLevelLift P e (r * r * n) τ s = rmPeriodMap τ ![y₀, y₁] from rfl, hmult,
    Pi.smul_apply, smul_eq_mul, New.thetaShift_apply_apply, map_zero, zero_add, rmLagTheta0, rmThetaCoord, hθ0]
  rw [show (rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]))⁻¹ * (Complex.exp _ * (rmGaussFactor e n τ _ * _)) =
      (rmRescaledMult P e n r τ₀ (rmPeriodMap τ₀ ![y₀, y₁]))⁻¹ *
        ((Complex.exp _ * rmGaussFactor e n τ _) * rmClassicalTheta e n τ 0 ((r : ℂ) • rmPeriodMap τ ![y₀, y₁])) by ring,
    harg]
  conv_rhs => rw [mul_assoc]
  congr 1
  simp only [rmClassicalTheta, rmThetaAb]
  rw [← (summable_rmThetaTerm he.2.1 hn τ 0 ((r : ℂ) • rmPeriodMap τ ![y₀, y₁])).tsum_mul_left,
    ← (summable_rmThetaTerm he.2.1 hn τ ((r : F) * y₀) (fun w ↦ (realEmb w ((r : F) * y₁) : ℂ))).tsum_mul_left]
  refine tsum_congr fun m ↦ ?_; rw [rmThetaTerm, rmThetaTerm, ← Complex.exp_add, ← Complex.exp_add]; congr 1
  simp only [Φ, Pi.smul_apply, smul_eq_mul, rmPeriodMap, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [map_add, map_mul, map_natCast, map_zero]; push_cast; ring

/-- Weight-`4` modular invariance of `rmLevelThetaCoord P e n r · s 0 ^ 8` under upper-triangular
congruence matrices. -/
theorem slash_rmLevelThetaCoord_pow_eight_of_c_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : n ≠ 0) (hr : r ≠ 0)
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) (hc0 : γ 1 0 = 0)
    (s : RMLevelIndex P e (r * r * n)) :
    slash 4 γ (fun τ ↦ rmLevelThetaCoord P e n r τ s 0 ^ 8) =
      fun τ ↦ rmLevelThetaCoord P e n r τ s 0 ^ 8 := by
  obtain ⟨C, a, b, ha, hb, hC⟩ := rmLevelThetaCoord_eq_const_mul_rmThetaAb P he hn hr s
  ext τ; simp only [slash]; rw [hC (γ • τ), hC τ, mul_pow, mul_pow]
  have h := congrFun (slash_rmThetaAb_pow_eight_of_c_zero he hn hr hγ hc0 ha hb) τ
  simp only [slash] at h; linear_combination C ^ 8 * h

end ModularLawCZero

end Lib.HilbertModularForms.Geometry.Engine
