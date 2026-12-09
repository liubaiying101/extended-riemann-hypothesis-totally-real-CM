module

public import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# Coset Ideals and Character Orthogonality for the `c ≠ 0` Theta Transformation

Constructs the fractional ideals `J₀ = (C / (n e)) · 𝔡⁻¹` and `J = N · J₀` (`N = 2 r n polDegree P e`)
attached to `γ ∈ rmThetaCongSubgroup P e n r` with `γ 1 0 ≠ 0`, proves ideal inclusions, quotient
splitting equivalences and cardinalities, and additive-character orthogonality modulo `J₀ / J`.
-/

@[expose] public section

noncomputable section

open Complex Function Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Geometry.Engine

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section UnitScale

/-- Scales `γ` satisfying `IsThetaCongruence P e n r γ` and `γ 1 0 ≠ 0` by `v⁻¹` to obtain
`γ'` with `det γ' = 1`, `γ' 1 0 ≠ 0`, identical action and weight-`4` slash, and principal
congruence entries. -/
theorem scale_unit_reduction_cNeZero {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F} {n r : ℕ}
    {γ : GL (Fin 2) F} (hγ : IsThetaCongruence P e n r γ) (hc : γ 1 0 ≠ 0) :
    ∃ (γ' : GL (Fin 2) F), (γ'.det : F) = 1 ∧ γ' ∈ GL2Plus F ∧ γ' 1 0 ≠ 0 ∧
      (∀ τ : HilbertHalfSpace F, γ' • τ = γ • τ) ∧
      (∀ f : HilbertHalfSpace F → ℂ, slash 4 γ' f = slash 4 γ f) ∧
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
    have hd : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (v : F) ^ 2 := by
      simpa [Matrix.det_fin_two] using hdet
    have hmul_v : ((v⁻¹ : (𝓞 F)ˣ) : F) ^ 2 * (γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0) = 1 := by
      rw [hd]; simp only [map_units_inv]; field_simp [hv0]
    simpa [Matrix.det_fin_two, hentry] using (show ((v⁻¹ : (𝓞 F)ˣ) : F) * γ 0 0 *
      (((v⁻¹ : (𝓞 F)ˣ) : F) * γ 1 1) - ((v⁻¹ : (𝓞 F)ˣ) : F) * γ 0 1 *
      (((v⁻¹ : (𝓞 F)ˣ) : F) * γ 1 0) = 1 by linear_combination hmul_v)
  have hGL : γ' ∈ GL2Plus F := by
    rw [mem_GL2Plus_iff, hdet']; exact NumberField.isTotallyPositive_one
  have hc' : γ' 1 0 ≠ 0 := by
    rw [hentry]; exact mul_ne_zero (by simp [map_units_inv, hv0]) hc
  have hγplus := isThetaCongruence_mem_GL2Plus ⟨v, hdet, ⟨a₀, d₀, ha₀, hd₀⟩, hb₀, hc₀⟩
  have hsmul (τ : HilbertHalfSpace F) : γ' • τ = γ • τ := by
    ext w; rw [smul_apply, smul_apply,
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hGL w),
      UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hγplus w)]
    have hvw : (realEmb w ((v⁻¹ : (𝓞 F)ˣ) : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp (by simp [hv0]))
    simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
      Matrix.GeneralLinearGroup.map_apply, hentry, map_mul, Complex.ofReal_mul]
    simp_rw [show ∀ a b c d : ℂ, a * b * c + a * d = a * (b * c + d) from fun _ _ _ _ ↦ by ring]
    exact mul_div_mul_left _ _ hvw
  have hslash (f : HilbertHalfSpace F → ℂ) : slash 4 γ' f = slash 4 γ f := by
    ext τ; rw [slash, slash, hsmul, automorphyFactor, automorphyFactor]
    have hnv : |(Algebra.norm ℚ (γ : Matrix (Fin 2) (Fin 2) F).det : ℝ)| = 1 := by
      have hdet_m : (γ : Matrix (Fin 2) (Fin 2) F).det = (v : F) ^ 2 := hdet
      have hu : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((v : 𝓞 F) : F) = 1 := by
        ext x; simp only [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_one_iff]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * v, by simp [← ha, Algebra.smul_def]⟩,
          fun ⟨a, ha⟩ ↦ ⟨a * v⁻¹, by simp [← ha, Algebra.smul_def]⟩⟩
      have hnu : |Algebra.norm ℚ ((v : 𝓞 F) : F)| = 1 := by
        have h := congrArg FractionalIdeal.absNorm hu
        simp only [FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_one] at h
        exact_mod_cast h
      exact_mod_cast (by rw [hdet_m, map_pow, abs_pow, hnu, one_pow] :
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
        have hu : FractionalIdeal.spanSingleton (𝓞 F)⁰ (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) = 1 := by
          ext x; simp only [FractionalIdeal.mem_spanSingleton, FractionalIdeal.mem_one_iff]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨a * v⁻¹, by simp [← ha, Algebra.smul_def]⟩,
            fun ⟨a, ha⟩ ↦ ⟨a * v, by simp [← ha, Algebra.smul_def]⟩⟩
        have hnu : |Algebra.norm ℚ (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)| = 1 := by
          have h := congrArg FractionalIdeal.absNorm hu
          simp only [FractionalIdeal.absNorm_span_singleton, FractionalIdeal.absNorm_one] at h
          exact_mod_cast h
        have hprod_n : (∏ w : InfinitePlace F, realEmb w (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F)) =
            (Algebra.norm ℚ (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℝ) := by
          have h : ((∏ w : InfinitePlace F, realEmb w (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℝ) : ℂ) =
              ((Algebra.norm ℚ (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) : ℚ) : ℂ) := by
            rw [Complex.ofReal_prod]; simp only [realEmb, embedding_of_isReal_apply]
            rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ _),
              Algebra.norm_eq_prod_embeddings ℚ ℂ _,
              ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ)
                (fun φ : F →+* ℂ ↦ φ _) (fun σ : F →ₐ[ℚ] ℂ ↦ σ _) (fun _ ↦ rfl)]
            exact Fintype.prod_bijective InfinitePlace.embedding ⟨embedding_injective F, fun φ ↦
              ⟨mk φ, embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩
              (fun w : InfinitePlace F ↦ InfinitePlace.embedding w _) (fun φ : F →+* ℂ ↦ φ _)
              fun _ ↦ rfl
          exact_mod_cast h
        simp_rw [zpow_neg, show (4 : ℤ) = (4 : ℕ) from rfl, zpow_natCast, Finset.prod_inv_distrib,
          ← Complex.ofReal_pow, ← Complex.ofReal_prod, Finset.prod_pow, hprod_n]
        rcases abs_eq zero_le_one |>.mp (show |(Algebra.norm ℚ (((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) : F) :
            ℝ)| = 1 by exact_mod_cast hnu) with h | h <;> rw [h] <;> norm_num
      rw [hv4, one_mul]
    rw [hdetN, hprod]
  have hsmul_ideal (I : FractionalIdeal (𝓞 F)⁰ F) {x : F} (hx : x ∈ I) :
      ((v⁻¹ : (𝓞 F)ˣ) : F) * x ∈ I := by
    simpa [Algebra.smul_def] using (I : Submodule (𝓞 F) F).smul_mem ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) hx
  refine ⟨γ', hdet', hGL, hc', hsmul, hslash,
    ⟨((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * a₀, ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * d₀, ?_, ?_⟩,
    hentry 0 1 ▸ hsmul_ideal _ hb₀, hentry 1 0 ▸ hsmul_ideal _ hc₀⟩
  · rw [hentry, ha₀]; simp only [map_mul, map_units_inv]; field_simp [hv0]
  · rw [hentry, hd₀]; simp only [map_mul, map_units_inv]; field_simp [hv0]

end UnitScale

section IdealHelpers

omit [NumberField.IsTotallyReal F] in
/-- `absNorm (dual ℤ ℚ 1) = |discr F|⁻¹` as a rational number. -/
theorem absNorm_dual_one_rat :
    FractionalIdeal.absNorm (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) =
      (|(NumberField.discr F : ℚ)|)⁻¹ := by
  have h1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) =
      (differentIdeal ℤ (𝓞 F) : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    rw [coeIdeal_differentIdeal (A := ℤ) (K := ℚ) (L := F) (B := 𝓞 F), inv_inv]
  rw [h1, map_inv₀, FractionalIdeal.coeIdeal_absNorm, NumberField.absNorm_differentIdeal F (𝓞 F),
    ← Int.cast_natCast, Int.natCast_natAbs]; simp

omit [NumberField.IsTotallyReal F] in
/-- `dual ℤ ℚ (spanSingleton α * dual ℤ ℚ 1) = spanSingleton α⁻¹`. -/
theorem dual_spanSingleton_mul_dual_one (α : F) :
    FractionalIdeal.dual ℤ ℚ
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ α * FractionalIdeal.dual ℤ ℚ 1) =
      FractionalIdeal.spanSingleton (𝓞 F)⁰ α⁻¹ := by
  rw [FractionalIdeal.dual_eq_mul_inv, mul_inv, mul_left_comm,
    mul_inv_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero), mul_one,
    FractionalIdeal.spanSingleton_inv]

omit [NumberField F] [NumberField.IsTotallyReal F] in
/-- Reconstructs a `FractionalIdeal` contained in `1` from its comap ideal in `𝓞 F`. -/
theorem coeIdeal_comap_eq_of_le_one {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≤ 1) :
    (((J : Submodule (𝓞 F) F).comap (Algebra.linearMap (𝓞 F) F) : Ideal (𝓞 F)) :
      FractionalIdeal (𝓞 F)⁰ F) = J := by
  ext x; simp only [FractionalIdeal.mem_coeIdeal, Submodule.mem_comap, Algebra.linearMap_apply,
    FractionalIdeal.mem_coeToSubmodule]
  refine ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (hJ hx)
  exact ⟨y, hy.symm ▸ hx, hy⟩

/-- Splits `𝓞 F` into `(𝓞 F ⧸ I₀) × I₀` via `Quotient.out`. -/
def idealQuotSplitEquiv (I₀ : Ideal (𝓞 F)) : (𝓞 F ⧸ I₀) × I₀ ≃ 𝓞 F where
  toFun p := Quotient.out p.1 + p.2.1
  invFun x := (Ideal.Quotient.mk I₀ x, ⟨x - Quotient.out (Ideal.Quotient.mk I₀ x), by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]⟩)
  left_inv p := by
    apply Prod.ext
    · change Ideal.Quotient.mk I₀ (Quotient.out p.1 + p.2.1) = p.1
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2, add_zero, Ideal.Quotient.mk_out]
    · apply Subtype.ext
      change Quotient.out p.1 + p.2.1 -
          Quotient.out (Ideal.Quotient.mk I₀ (Quotient.out p.1 + p.2.1)) = p.2.1
      rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr p.2.2, add_zero, Ideal.Quotient.mk_out]
      ring
  right_inv x := by dsimp only; ring

/-- Splits `I₀` into `(I₀ ⧸ I.submoduleOf I₀) × I` via `Quotient.out` when `I ≤ I₀`. -/
def subIdealQuotSplitEquiv {I I₀ : Ideal (𝓞 F)} (hI : I ≤ I₀) :
    (I₀ ⧸ I.submoduleOf I₀) × I ≃ I₀ :=
  let toF : (I₀ ⧸ I.submoduleOf I₀) × I → I₀ := fun p ↦ Quotient.out p.1 + ⟨p.2.1, hI p.2.2⟩
  let invF : I₀ → (I₀ ⧸ I.submoduleOf I₀) × I := fun y ↦
    (Submodule.Quotient.mk y, ⟨y.1 - (Quotient.out (Submodule.Quotient.mk y)).1,
      (Submodule.Quotient.eq (p := I.submoduleOf I₀)).mp (Quotient.out_eq _).symm⟩)
  { toFun := toF
    invFun := invF
    left_inv := fun p ↦ by
      have hmk : Submodule.Quotient.mk (Quotient.out p.1 + ⟨p.2.1, hI p.2.2⟩) = p.1 := by
        rw [Submodule.Quotient.mk_add,
          show (Submodule.Quotient.mk ⟨p.2.1, hI p.2.2⟩ : I₀ ⧸ I.submoduleOf I₀) = 0 from
            (Submodule.Quotient.mk_eq_zero _).mpr p.2.2, add_zero]
        exact Quotient.out_eq p.1
      apply Prod.ext
      · exact hmk
      · apply Subtype.ext; dsimp only [toF, invF]
        rw [hmk, Submodule.coe_add]
        dsimp only; ring
    right_inv := fun y ↦ Subtype.ext <| by
      dsimp only [toF, invF]
      rw [Submodule.coe_add]
      dsimp only; ring }

omit [NumberField.IsTotallyReal F] in
/-- Finiteness of `𝓞 F ⧸ I₀` for a nonzero ideal `I₀ : Ideal (𝓞 F)`. -/
theorem finite_idealQuot {I₀ : Ideal (𝓞 F)} (hI₀ : I₀ ≠ 0) : Finite (𝓞 F ⧸ I₀) := by
  have hpos : 0 < Nat.card (𝓞 F ⧸ I₀) := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI₀)
  exact Nat.finite_of_card_ne_zero hpos.ne'

omit [NumberField.IsTotallyReal F] in
/-- Cardinality of `𝓞 F ⧸ I₀` equals `Ideal.absNorm I₀`. -/
theorem natCard_idealQuot (I₀ : Ideal (𝓞 F)) :
    Nat.card (𝓞 F ⧸ I₀) = Ideal.absNorm I₀ := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]

omit [NumberField.IsTotallyReal F] in
/-- Finiteness and cardinality `N ^ [F : ℚ]` of `I₀ ⧸ (span {N} * I₀).submoduleOf I₀`. -/
theorem card_subIdealQuot {I₀ : Ideal (𝓞 F)} (hI₀ : I₀ ≠ 0) {N : ℕ} (hN : N ≠ 0) :
    let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)} * I₀
    Finite (I₀ ⧸ I.submoduleOf I₀) ∧
      Nat.card (I₀ ⧸ I.submoduleOf I₀) = N ^ Module.finrank ℚ F := by
  intro I
  have hI_le : I ≤ I₀ := Ideal.mul_le_right
  have hN0 : ((N : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hI0 : I ≠ 0 := mul_ne_zero (mt Ideal.span_singleton_eq_bot.mp hN0) hI₀
  have hfinI : Finite (𝓞 F ⧸ I) := finite_idealQuot hI0
  let e₁ : (𝓞 F ⧸ I₀) × (I₀ ⧸ I.submoduleOf I₀) ≃ (𝓞 F ⧸ I) :=
    { toFun := fun p ↦ Ideal.Quotient.mk I ((Quotient.out p.1) + (Quotient.out p.2).1)
      invFun := fun q ↦
        let x := Quotient.out q
        (Ideal.Quotient.mk I₀ x,
          Submodule.Quotient.mk ⟨x - Quotient.out (Ideal.Quotient.mk I₀ x), by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have ha' : Ideal.Quotient.mk I₀ (Quotient.out a + (Quotient.out b).1) = a := by
          rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (Quotient.out b).2, add_zero,
            Ideal.Quotient.mk_out]
        let x := Quotient.out (Ideal.Quotient.mk I (Quotient.out a + (Quotient.out b).1))
        have hmem : x - (Quotient.out a + (Quotient.out b).1) ∈ I := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]
          change Ideal.Quotient.mk I x - Ideal.Quotient.mk I (Quotient.out a + (Quotient.out b).1) = 0
          rw [Ideal.Quotient.mk_out, sub_self]
        have hmk0 : Ideal.Quotient.mk I₀ x = a := by
          rw [← ha', ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
          exact hI_le hmem
        apply Prod.ext
        · exact hmk0
        · change Submodule.Quotient.mk ⟨x - Quotient.out (Ideal.Quotient.mk I₀ x), _⟩ = b
          conv_rhs => rw [← Quotient.out_eq b]
          change Submodule.Quotient.mk _ = Submodule.Quotient.mk (Quotient.out b)
          rw [Submodule.Quotient.eq]
          change x - Quotient.out (Ideal.Quotient.mk I₀ x) - (Quotient.out b).1 ∈ I
          rw [hmk0]
          simpa [sub_sub, add_sub_cancel_left] using hmem
      right_inv := fun q ↦ by
        let x := Quotient.out q
        let y₀ : I₀ := ⟨x - Quotient.out (Ideal.Quotient.mk I₀ x), by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, Ideal.Quotient.mk_out, sub_self]⟩
        have hy : (Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀)).1 - y₀.1 ∈ I := by
          have hm : Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀) - y₀ ∈
              I.submoduleOf I₀ := by
            rw [← Submodule.Quotient.eq]; simp
          exact hm
        have hx' : (Quotient.out (Ideal.Quotient.mk I₀ x) +
            (Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀)).1) - x ∈ I := by
          rw [show Quotient.out (Ideal.Quotient.mk I₀ x) +
              (Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀)).1 - x =
              (Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀)).1 - y₀.1 by
            dsimp only [y₀]; ring]
          exact hy
        change Ideal.Quotient.mk I (Quotient.out (Ideal.Quotient.mk I₀ x) +
          (Quotient.out (Submodule.Quotient.mk y₀ : I₀ ⧸ I.submoduleOf I₀)).1) = q
        rw [← Ideal.Quotient.mk_out q, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
        exact hx' }
  have : Finite (𝓞 F ⧸ I) := hfinI
  have : Nonempty (𝓞 F ⧸ I₀) := ⟨0⟩
  have : Finite ((𝓞 F ⧸ I₀) × (I₀ ⧸ I.submoduleOf I₀)) := Finite.of_equiv _ e₁.symm
  have hfin_sub : Finite (I₀ ⧸ I.submoduleOf I₀) := Finite.prod_right (𝓞 F ⧸ I₀)
  have hprod : Nat.card (𝓞 F ⧸ I) =
      Nat.card (𝓞 F ⧸ I₀) * Nat.card (I₀ ⧸ I.submoduleOf I₀) := by
    rw [← Nat.card_congr e₁, Nat.card_prod]
  have hnormI : Nat.card (𝓞 F ⧸ I) = N ^ Module.finrank ℚ F * Nat.card (𝓞 F ⧸ I₀) := by
    rw [natCard_idealQuot, natCard_idealQuot, show I = Ideal.span {(N : 𝓞 F)} * I₀ from rfl,
      map_mul, Ideal.absNorm_span_singleton,
      show (N : 𝓞 F) = algebraMap ℤ (𝓞 F) N by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank, Int.natAbs_pow, Int.natAbs_natCast]
  have hpos : 0 < Nat.card (𝓞 F ⧸ I₀) := by
    rw [natCard_idealQuot]
    exact Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hI₀)
  exact ⟨hfin_sub, mul_left_cancel₀ hpos.ne' (hprod.symm.trans (hnormI.trans (mul_comm _ _)))⟩

end IdealHelpers

end Lib.HilbertModularForms.Geometry.Engine
