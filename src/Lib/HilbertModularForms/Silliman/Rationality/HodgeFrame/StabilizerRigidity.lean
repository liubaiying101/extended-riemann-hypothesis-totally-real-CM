module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma

/-!
# Congruence Stabilizer Rigidity (`StabilizerRigidity`)

For `K ≥ 3`, every stabilizer `δ ∈ GammaPrincipal P (natIdeal F hK) cl` fixing a point `τ ∈ ℍ^F`
is a scalar matrix `a • I` with `a ∈ (𝓞 F)ˣ` and `Algebra.norm ℚ (a : F) = 1`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  TauCeti TauCeti.HilbertModular
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Product of real embeddings equals the rational norm. -/
lemma prod_realEmb_eq_norm_rat (x : F) :
    ∏ w : InfinitePlace F, realEmb w x = (Algebra.norm ℚ x : ℝ) := by
  have h : ((∏ w : InfinitePlace F, realEmb w x : ℝ) : ℂ) = ((Algebra.norm ℚ x : ℚ) : ℂ) := by
    rw [Complex.ofReal_prod]
    simp only [realEmb, InfinitePlace.embedding_of_isReal_apply]
    rw [← eq_ratCast (algebraMap ℚ ℂ) (Algebra.norm ℚ x), Algebra.norm_eq_prod_embeddings ℚ ℂ x,
      ← Fintype.prod_equiv (RingHom.equivRatAlgHom F ℂ) (fun φ : F →+* ℂ ↦ φ x)
        (fun σ : F →ₐ[ℚ] ℂ ↦ σ x) (fun φ ↦ by simp [RingHom.equivRatAlgHom])]
    refine Fintype.prod_bijective InfinitePlace.embedding ⟨InfinitePlace.embedding_injective F,
      fun φ ↦ ⟨InfinitePlace.mk φ,
        InfinitePlace.embedding_mk_eq_of_isReal (IsTotallyReal.complexEmbedding_isReal φ)⟩⟩ _ _
      fun _ ↦ rfl
  exact_mod_cast h

/-- For `K ≥ 3`, any stabilizer `δ ∈ GammaPrincipal P (natIdeal F hK) cl` fixing `τ : ℍ^F` is a
scalar matrix `a • I` with `a ∈ (𝓞 F)ˣ` and `Algebra.norm ℚ (a : F) = 1`. -/
theorem stabilizer_congruence_scalar_norm_one (P : PolarizationData F)
    (cl : NarrowClassGroup F) {K : ℕ} (hK3 : 3 ≤ K) (hK : K ≠ 0)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GammaPrincipal P (natIdeal F hK) cl)
    {τ : HilbertHalfSpace F} (hfix : δ • τ = τ) :
    ∃ a : (𝓞 F)ˣ, Algebra.norm ℚ ((a : 𝓞 F) : F) = 1 ∧
      (δ : Matrix (Fin 2) (Fin 2) F) = !![((a : 𝓞 F) : F), 0; 0, ((a : 𝓞 F) : F)] := by
  obtain ⟨hδ_pos, ha_int, ha_cong, hb_cong, hc_cong, hd_int, hd_cong, ⟨u, hu⟩⟩ :=
    (mem_GammaPrincipal_iff P (natIdeal F hK) cl).mp hδ
  set a : F := (δ : Matrix (Fin 2) (Fin 2) F) 0 0
  set b : F := (δ : Matrix (Fin 2) (Fin 2) F) 0 1
  set c : F := (δ : Matrix (Fin 2) (Fin 2) F) 1 0
  set d : F := (δ : Matrix (Fin 2) (Fin 2) F) 1 1
  have hdet_u : (δ.det : F) = ((u : 𝓞 F) : F) := by
    have := congrArg (Units.val : Fˣ → F) hu; exact this.symm
  have hdet_mat : a * d - b * c = ((u : 𝓞 F) : F) := by
    rw [← hdet_u, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]
  have hu_pos (w : InfinitePlace F) : 0 < realEmb w ((u : 𝓞 F) : F) := by
    rw [← hdet_u]
    exact isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hδ_pos) w (IsTotallyReal.isReal w)
  have hquad (w : InfinitePlace F) :
      (2 * (realEmb w c : ℂ) * (τ w : ℂ) + ((realEmb w d : ℂ) - (realEmb w a : ℂ))) ^ 2 =
        ((realEmb w ((a - d) ^ 2 + 4 * b * c) : ℝ) : ℂ) := by
    have hfix_w := congrArg (fun z : HilbertHalfSpace F ↦ (z w : ℂ)) hfix
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ_pos w)] at hfix_w
    have hden_ne : (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (toGLReal w δ) (τ w)
    have hnum : UpperHalfPlane.num (toGLReal w δ) (τ w) =
        (realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ) := rfl
    have hden : UpperHalfPlane.denom (toGLReal w δ) (τ w) =
        (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := rfl
    rw [hnum, hden, div_eq_iff hden_ne] at hfix_w
    have h4 : realEmb w 4 = 4 := map_ofNat (realEmb w) 4
    simp only [map_add, map_sub, map_mul, map_pow, h4, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_mul, Complex.ofReal_pow]
    push_cast
    linear_combination -4 * (realEmb w c : ℂ) * hfix_w
  have hΔ_le (w : InfinitePlace F) : realEmb w ((a - d) ^ 2 + 4 * b * c) ≤ 0 := by
    let z : ℂ := 2 * (realEmb w c : ℂ) * (τ w : ℂ) + ((realEmb w d : ℂ) - (realEmb w a : ℂ))
    have hz2 : z ^ 2 = ((realEmb w ((a - d) ^ 2 + 4 * b * c) : ℝ) : ℂ) := hquad w
    have him : (z ^ 2).im = 0 := by rw [hz2, Complex.ofReal_im]
    have hre : (z ^ 2).re = realEmb w ((a - d) ^ 2 + 4 * b * c) := by rw [hz2, Complex.ofReal_re]
    rw [sq, Complex.mul_im] at him
    rcases mul_eq_zero.mp (by linear_combination him / 2 : z.re * z.im = 0) with hr | hi
    · rw [← hre, sq, Complex.mul_re, hr, zero_mul, zero_sub]
      exact neg_nonpos.mpr (mul_self_nonneg z.im)
    · have hc0 : realEmb w c = 0 := by
        have hzim : z.im = 2 * realEmb w c * (τ w).im := by
          simp [z, Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im]
        rw [hi] at hzim
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hzim.symm).resolve_right (τ w).im_pos.ne')).resolve_left
          two_ne_zero
      have hre_z : z.re = realEmb w d - realEmb w a := by simp [z, hc0]
      have hfix_w := congrArg (fun x : HilbertHalfSpace F ↦ (x w : ℂ)) hfix
      rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ_pos w)] at hfix_w
      have hden_ne : (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) ≠ 0 :=
        UpperHalfPlane.denom_ne_zero (toGLReal w δ) (τ w)
      have hnum : UpperHalfPlane.num (toGLReal w δ) (τ w) =
          (realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ) := rfl
      have hden : UpperHalfPlane.denom (toGLReal w δ) (τ w) =
          (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := rfl
      rw [hnum, hden, div_eq_iff hden_ne, hc0] at hfix_w
      have hda_im := congrArg Complex.im hfix_w
      simp [Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im] at hda_im
      have hda : realEmb w d = realEmb w a := by nlinarith [(τ w).im_pos]
      have hz0 : z = 0 := Complex.ext (by rw [hre_z, hda, sub_self, Complex.zero_re]) hi
      rw [← hre, hz0]; norm_num
  have hΔ_ge (w : InfinitePlace F) : -4 * realEmb w ((u : 𝓞 F) : F) ≤
      realEmb w ((a - d) ^ 2 + 4 * b * c) := by
    have hid : (a - d) ^ 2 + 4 * b * c = (a + d) ^ 2 - 4 * ((u : 𝓞 F) : F) := by
      linear_combination -4 * hdet_mat
    rw [hid, map_sub, map_pow, map_mul, map_ofNat]
    nlinarith [sq_nonneg (realEmb w (a + d))]
  let y : F := ((a - d) ^ 2 + 4 * b * c) * ((u⁻¹ : (𝓞 F)ˣ) : F)
  have hy_mem : y ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
    have had : a - d ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show a - d = (a - 1) - (d - 1) by ring]
      exact (((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem
        ha_cong hd_cong
    have h4bc : 4 * b * c ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
      have hbc_mem : b * c ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
        have hm := FractionalIdeal.mul_mem_mul hb_cong hc_cong
        rwa [show ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F) *
            ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F)) *
            ((periodIdeal P cl : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F)) =
            ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 by
          rw [mul_mul_mul_comm, mul_inv_cancel₀ (periodIdeal P cl).ne_zero, one_mul, sq]] at hm
      rw [show 4 * b * c = (4 : 𝓞 F) • (b * c) by rw [Algebra.smul_def, map_ofNat]; ring]
      exact Submodule.smul_mem _ _ hbc_mem
    have hsum : (a - d) ^ 2 + 4 * b * c ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
      have had2 : (a - d) ^ 2 ∈ ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by
        rw [sq, sq]; exact FractionalIdeal.mul_mem_mul had had
      exact ((((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 :
          FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem had2 h4bc
    rw [show y = ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) • ((a - d) ^ 2 + 4 * b * c) by
      rw [Algebra.smul_def]; dsimp only [y]; rw [mul_comm]]
    exact Submodule.smul_mem _ _ hsum
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : 𝓞 F, y = ((K : F) ^ 2) * ((y₀ : 𝓞 F) : F) := by
    have hsq : ((natIdeal F hK).1 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 =
        FractionalIdeal.spanSingleton (𝓞 F)⁰ ((K : F) ^ 2) := by
      rw [natIdeal, ← FractionalIdeal.coeIdeal_pow, Ideal.span_singleton_pow,
        FractionalIdeal.coeIdeal_span_singleton, map_pow, map_natCast]
    rw [hsq, FractionalIdeal.mem_spanSingleton] at hy_mem
    obtain ⟨y₀, hy₀⟩ := hy_mem
    exact ⟨y₀, hy₀.symm.trans (by rw [Algebra.smul_def, mul_comm])⟩
  have hy₀_zero : y₀ = 0 := by
    by_contra hy₀0
    have hy_emb (w : InfinitePlace F) : |realEmb w y| ≤ 4 := by
      have hu_eq : realEmb w ((u⁻¹ : (𝓞 F)ˣ) : F) = (realEmb w ((u : 𝓞 F) : F))⁻¹ := by
        rw [← map_inv₀]; congr 1
        exact Units.val_inv_eq_inv_val (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)
      dsimp only [y]
      rw [map_mul, hu_eq, abs_le]
      have hp := hu_pos w
      constructor <;> [nlinarith [hΔ_ge w, mul_inv_cancel₀ hp.ne'];
        nlinarith [hΔ_le w, inv_pos.mpr hp]]
    have hprod_bd (s : Finset (InfinitePlace F)) : ∏ w ∈ s, |realEmb w y| ≤ (4 : ℝ) ^ s.card := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert w s hw ih =>
        rw [Finset.prod_insert hw, Finset.card_insert_of_notMem hw, pow_succ']
        exact mul_le_mul (hy_emb w) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
    have hnorm_le : |Algebra.norm ℚ y| ≤ (4 : ℚ) ^ Fintype.card (InfinitePlace F) := by
      have hreal : (|Algebra.norm ℚ y| : ℝ) ≤ (4 : ℝ) ^ Fintype.card (InfinitePlace F) := by
        rw [← prod_realEmb_eq_norm_rat, Finset.abs_prod]
        simpa [Finset.card_univ] using hprod_bd Finset.univ
      exact_mod_cast hreal
    have hy_norm : |Algebra.norm ℚ y| =
        (K : ℚ) ^ (2 * Module.finrank ℚ F) * |Algebra.norm ℚ ((y₀ : 𝓞 F) : F)| := by
      rw [hy₀, map_mul, abs_mul, map_pow, ← map_natCast (algebraMap ℚ F) K,
        Algebra.norm_algebraMap, abs_pow, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg K) _),
        ← pow_mul, mul_comm 2]
    have hy₀_ge : (1 : ℚ) ≤ |Algebra.norm ℚ ((y₀ : 𝓞 F) : F)| := by
      rw [← Algebra.coe_norm_int]
      have hz0 : Algebra.norm ℤ y₀ ≠ 0 := fun h0 ↦ hy₀0 (IsFractionRing.injective (𝓞 F) F
        ((Algebra.norm_eq_zero_iff_of_basis (Module.finBasis ℚ F)).mp
          (by rw [← Algebra.coe_norm_int, h0, Int.cast_zero])))
      exact_mod_cast Int.one_le_abs hz0
    have hK9 : (9 : ℚ) ≤ (K : ℚ) ^ 2 := by
      have : (3 : ℚ) ≤ K := by exact_mod_cast hK3
      nlinarith
    have hdeg : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      classical
      have hcard := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F
      have hc0 : NumberField.InfinitePlace.nrComplexPlaces F = 0 :=
        NumberField.IsTotallyReal.nrComplexPlaces_eq_zero F
      have hr : NumberField.InfinitePlace.nrRealPlaces F = Fintype.card (InfinitePlace F) := by
        rw [NumberField.InfinitePlace.nrRealPlaces]
        exact Fintype.card_of_subtype _ fun w ↦ by simp [IsTotallyReal.isReal w]
      omega
    have hgt : (4 : ℚ) ^ Module.finrank ℚ F < (K : ℚ) ^ (2 * Module.finrank ℚ F) := by
      rw [pow_mul]
      exact pow_lt_pow_left₀ (by linarith) (by positivity)
        (Module.finrank_pos (R := ℚ) (M := F)).ne'
    have hle_mul : (K : ℚ) ^ (2 * Module.finrank ℚ F) ≤ |Algebra.norm ℚ y| := by
      rw [hy_norm]
      exact le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg K) _) hy₀_ge
    rw [hdeg] at hnorm_le
    linarith
  have hy_zero : y = 0 := by rw [hy₀, hy₀_zero]; simp
  have hΔ_zero : (a - d) ^ 2 + 4 * b * c = 0 := by
    have hu0 : algebraMap (𝓞 F) F (u⁻¹ : (𝓞 F)ˣ) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero _)
    exact (mul_eq_zero.mp hy_zero).resolve_right hu0
  have hc_zero : c = 0 := by
    by_contra hc0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hzw := hquad w
    rw [hΔ_zero, map_zero, Complex.ofReal_zero, sq_eq_zero_iff] at hzw
    have hzim := congrArg Complex.im hzw
    simp [Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_im] at hzim
    exact hc0 (hzim.resolve_right (τ w).im_pos.ne')
  have had_zero : a = d := by
    rw [hc_zero, mul_zero, add_zero, sq_eq_zero_iff] at hΔ_zero
    exact sub_eq_zero.mp hΔ_zero
  have hb_zero : b = 0 := by
    by_contra hb0
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have hfix_w := congrArg (fun x : HilbertHalfSpace F ↦ (x w : ℂ)) hfix
    rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ_pos w)] at hfix_w
    have hden_ne : (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (toGLReal w δ) (τ w)
    have hnum : UpperHalfPlane.num (toGLReal w δ) (τ w) =
        (realEmb w a : ℂ) * (τ w : ℂ) + (realEmb w b : ℂ) := rfl
    have hden : UpperHalfPlane.denom (toGLReal w δ) (τ w) =
        (realEmb w c : ℂ) * (τ w : ℂ) + (realEmb w d : ℂ) := rfl
    rw [hnum, hden, div_eq_iff hden_ne] at hfix_w
    simp only [hc_zero, had_zero, map_zero, Complex.ofReal_zero, zero_mul, zero_add] at hfix_w
    have hb_eq : (realEmb w b : ℂ) = 0 := by linear_combination hfix_w
    exact hb0 ((map_eq_zero (realEmb w)).mp (Complex.ofReal_injective hb_eq))
  obtain ⟨a₀, ha₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp ha_int
  have hsq_u : a₀ ^ 2 = (u : 𝓞 F) := IsFractionRing.injective (𝓞 F) F (by
    rw [map_pow, ha₀]
    change a ^ 2 = ((u : 𝓞 F) : F)
    rw [← hdet_mat, hb_zero, hc_zero, had_zero, mul_zero, sub_zero, sq])
  let a_unit : (𝓞 F)ˣ :=
    ⟨a₀, a₀ * (u⁻¹ : (𝓞 F)ˣ),
      by rw [← mul_assoc, ← sq, hsq_u, Units.mul_inv],
      by rw [mul_comm, ← mul_assoc, ← sq, hsq_u, Units.mul_inv]⟩
  have ha_cong_int : (a_unit : 𝓞 F) - 1 ∈ Ideal.span {(K : 𝓞 F)} := by
    rw [natIdeal, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.mem_spanSingleton] at ha_cong
    obtain ⟨t, ht⟩ := ha_cong
    rw [Ideal.mem_span_singleton]
    refine ⟨t, IsFractionRing.injective (𝓞 F) F ?_⟩
    rw [map_sub, map_one, map_mul, map_natCast, ha₀, ← ht, Algebra.smul_def, map_natCast, mul_comm]
  have hnorm_a : Algebra.norm ℚ ((a_unit : 𝓞 F) : F) = 1 := by
    rw [← Algebra.coe_norm_int]
    exact_mod_cast norm_eq_one_of_sub_one_mem_span hK3 a_unit ha_cong_int
  refine ⟨a_unit, hnorm_a, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, ha₀, hb_zero, hc_zero, had_zero, a_unit]

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
