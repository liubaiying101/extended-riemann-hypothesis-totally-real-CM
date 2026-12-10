module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
import Lib.Adelic.Adeles.Basic
import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.AugCuspWitness
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspGaussNorm
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspPoisson
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# General-`δ` Cusp Nonvanishing of `rmAugE0`

Proves `exists_slash_rmAugE0_tendsto_ne_zero` for every totally real `F` and
every `δ ∈ GL2Plus F` (both `δ 1 0 = 0` and `δ 1 0 ≠ 0`):
there exists `L ≠ 0` such that
`Tendsto (slash (2 * 2^[F:ℚ]) δ (rmAugE0 P e n r)) atImInfty (𝓝 L)`.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real Topology

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section GeneralCuspNonvanishing

private lemma tendsto_prod_X_sub_C_coeff' {ι α : Type*} {l : Filter α}
    (f : ι → α → ℂ) (g : ι → ℂ) (hf : ∀ i, Tendsto (f i) l (𝓝 (g i))) (s : Finset ι) (k : ℕ) :
    Tendsto (fun x ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i x))).coeff k)
      l (𝓝 ((∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))).coeff k)) := by
  induction s using Finset.induction generalizing k with
  | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
  | @insert a s has ih =>
    simp_rw [Finset.prod_insert has, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases k with
    | zero => simp only [Polynomial.coeff_X_mul_zero, zero_sub]; exact ((hf a).mul (ih 0)).neg
    | succ k' => simp only [Polynomial.coeff_X_mul]; exact (ih k').sub ((hf a).mul (ih (k' + 1)))

private lemma coeff_prod_X_sub_C_scale' {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ℂ)
    (f : ι → ℂ) (k : ℕ) (hk : k ≤ s.card) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (c * f i))).coeff k =
      c ^ (s.card - k) * (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k := by
  induction s using Finset.induction generalizing k with
  | empty => simp only [Finset.card_empty, Nat.le_zero] at hk; subst hk; simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has, Finset.card_insert_of_notMem has,
      sub_mul, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul]
    cases k with
    | zero =>
      simp only [Polynomial.coeff_X_mul_zero, zero_sub, Nat.sub_zero, pow_succ']
      rw [ih 0 (Nat.zero_le _), Nat.sub_zero]; ring
    | succ k' =>
      simp only [Polynomial.coeff_X_mul]
      rw [Finset.card_insert_of_notMem has] at hk
      have hk' : k' ≤ s.card := Nat.le_of_succ_le_succ hk
      by_cases hk1 : k' + 1 ≤ s.card
      · rw [ih k' hk', ih (k' + 1) hk1, show s.card + 1 - (k' + 1) = s.card - k' by omega,
          show s.card - k' = (s.card - (k' + 1)) + 1 by omega, pow_succ']; ring
      · have hdeg (g : ι → ℂ) : (∏ i ∈ s, (Polynomial.X - Polynomial.C (g i))).natDegree ≤ s.card :=
          (Polynomial.natDegree_prod_le _ _).trans (by simp)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) (lt_of_not_ge hk1)),
          Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hdeg _) (lt_of_not_ge hk1)),
          ih k' hk', show s.card + 1 - (k' + 1) = 0 by omega, show s.card - k' = 0 by omega]; simp

private lemma automorphyFactor_mul_nat' (k : ℤ) (m : ℕ) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    automorphyFactor (k * m) γ τ = automorphyFactor k γ τ ^ m := by
  induction m with
  | zero => simp [automorphyFactor, detNormFactor]
  | succ m ih =>
    have h := congrFun (slash_add_weight (k * m) k γ (fun _ ↦ 1) (fun _ ↦ 1)) τ
    simp only [slash, mul_one] at h
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, pow_succ, ← ih, h]

/-- **General-`δ` Cusp Nonvanishing of `rmAugE0` (`c = 0` and `c ≠ 0`):**
for EVERY `δ ∈ GL2Plus F`, `slash (2 * 2^[F:ℚ]) δ (rmAugE0 P e n r)` tends along `atImInfty`
to a NONZERO complex limit `L ≠ 0`. -/
theorem exists_slash_rmAugE0_tendsto_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    {δ : GL (Fin 2) F} (hδ : δ ∈ GL2Plus F) :
    ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (slash ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ) δ (rmAugE0 P e n r))
        (atImInfty (F := F)) (𝓝 L) := by
  let g := Module.finrank ℚ F
  let w0 : ℤ := ((2 * 2 ^ g : ℕ) : ℤ)
  by_cases hc : δ 1 0 = 0
  · have hdet_eq : δ 0 0 * δ 1 1 = (δ.det : F) := by
      have h := Matrix.det_fin_two (δ : Matrix (Fin 2) (Fin 2) F)
      rw [hc, mul_zero, sub_zero] at h; exact h.symm
    have hd_ne : δ 1 1 ≠ 0 := fun h0 ↦ δ.det.ne_zero (by rw [← hdet_eq, h0, mul_zero])
    have haf_const (τ : HilbertHalfSpace F) :
        automorphyFactor w0 δ τ = detNormFactor w0 δ *
          ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-w0) := by
      simp [automorphyFactor, toGLReal, UpperHalfPlane.denom, hc]
    have haf_ne : detNormFactor w0 δ * ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-w0) ≠ 0 := by
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun w _ ↦
        zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr (mt (map_eq_zero (realEmb w)).mp hd_ne)))
      rw [detNormFactor, Complex.ofReal_ne_zero]
      have hnorm_ne : (Algebra.norm ℚ (δ.det : F) : ℝ) ≠ 0 := by
        rw [Rat.cast_ne_zero]
        exact (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr δ.det.ne_zero
      exact (Real.rpow_pos_of_pos (abs_pos.mpr hnorm_ne) _).ne'
    have hsmul_inf : Tendsto (fun τ : HilbertHalfSpace F ↦ δ • τ) atImInfty atImInfty := by
      rw [atImInfty, Filter.tendsto_comap_iff, Filter.tendsto_pi]
      intro w
      have him : Tendsto (fun τ : HilbertHalfSpace F ↦ (τ w).im) atImInfty atTop :=
        (Filter.tendsto_pi.mp (Filter.tendsto_comap :
          Tendsto (fun τ : HilbertHalfSpace F ↦ fun v ↦ (τ v).im) atImInfty (Filter.pi fun _ ↦ atTop))) w
      have hdet : 0 < realEmb w (δ.det : F) := realEmb_det_pos_of_mem_GL2Plus hδ w
      have hdw : realEmb w (δ 1 1) ≠ 0 := mt (map_eq_zero (realEmb w)).mp hd_ne
      have had : realEmb w (δ 0 0) / realEmb w (δ 1 1) =
          realEmb w (δ.det : F) / (realEmb w (δ 1 1)) ^ 2 := by
        have hm : realEmb w (δ 0 0) * realEmb w (δ 1 1) = realEmb w (δ.det : F) := by
          rw [← map_mul, hdet_eq]
        field_simp [hdw]; linarith
      have hpos : 0 < realEmb w (δ 0 0) / realEmb w (δ 1 1) := by rw [had]; positivity
      have him_eq : (fun τ : HilbertHalfSpace F ↦ ((δ • τ) w).im) =
          fun τ ↦ (realEmb w (δ 0 0) / realEmb w (δ 1 1)) * (τ w).im := by
        ext τ
        rw [show ((δ • τ) w).im = (((δ • τ) w : ℂ)).im from rfl, smul_apply,
          UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos hδ w)]
        have hsplit : UpperHalfPlane.num (toGLReal w δ) (τ w) / UpperHalfPlane.denom (toGLReal w δ) (τ w) =
            ((realEmb w (δ 0 0) / realEmb w (δ 1 1) : ℝ) : ℂ) * (τ w : ℂ) +
              ((realEmb w (δ 0 1) / realEmb w (δ 1 1) : ℝ) : ℂ) := by
          simp only [toGLReal, UpperHalfPlane.num, UpperHalfPlane.denom,
            Matrix.GeneralLinearGroup.map_apply, hc, map_zero, Complex.ofReal_zero, zero_mul, zero_add]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hdw]
        rw [hsplit, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, UpperHalfPlane.coe_im]
      exact him_eq ▸ him.const_mul_atTop hpos
    refine ⟨(detNormFactor w0 δ * ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-w0)) * 1,
      by simpa using haf_ne, ?_⟩
    have hfn : slash w0 δ (rmAugE0 P e n r) = fun τ ↦
        (detNormFactor w0 δ * ∏ w : InfinitePlace F, (realEmb w (δ 1 1) : ℂ) ^ (-w0)) *
          rmAugE0 P e n r (δ • τ) := funext fun τ ↦ by rw [slash, haf_const]
    rw [hfn]
    exact ((tendsto_rmAugE0_atImInfty P he hn hr).comp hsmul_inf).const_mul _
  · obtain ⟨C_δ, hC_ne, hlim⟩ := tendsto_slash_rmTwoTorsionTheta4_cNeZero P he hn hr hδ hc
    have := finite_rmTwoTorsionIndex P
    let _ : Fintype (RMTwoTorsionIndex P) := Fintype.ofFinite _
    have hcard : Fintype.card (RMTwoTorsionIndex P) = 2 ^ (2 * g) := by
      rw [← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P]
    have h2g : 2 ^ g ≤ 2 ^ (2 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
    let k := 2 ^ (2 * g) - 2 ^ g
    let Lval (δ₂ : RMTwoTorsionIndex P) : ℂ := C_δ * cuspGaussSum P he n r hn (δ 0 0 / δ 1 0) δ₂ ^ 4
    have hslash_eq (τ : HilbertHalfSpace F) :
        slash w0 δ (rmAugE0 P e n r) τ =
          (∏ δ₂ : RMTwoTorsionIndex P,
            (Polynomial.X - Polynomial.C (slash 2 δ (fun z ↦ rmTwoTorsionTheta4 P e n r z δ₂) τ))).coeff k := by
      rw [slash, rmAugE0_eq_coeff_prod]
      have hscale := coeff_prod_X_sub_C_scale' (Finset.univ : Finset (RMTwoTorsionIndex P))
        (automorphyFactor 2 δ τ) (fun δ₂ ↦ rmTwoTorsionTheta4 P e n r (δ • τ) δ₂) k
        (by rw [Finset.card_univ, hcard]; exact Nat.sub_le _ _)
      rw [Finset.card_univ, hcard, Nat.sub_sub_self h2g] at hscale
      rw [show w0 = 2 * (2 ^ g : ℕ) by dsimp only [w0]; push_cast; ring,
        automorphyFactor_mul_nat', ← hscale]; rfl
    let S₀ := Finset.univ.filter fun δ₂ : RMTwoTorsionIndex P ↦
      cuspLinChar P he n r hn (δ 0 0 / δ 1 0) δ₂ =
        cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (δ 0 0 / δ 1 0)
    let S₁ := Finset.univ.filter fun δ₂ : RMTwoTorsionIndex P ↦
      ¬ (cuspLinChar P he n r hn (δ 0 0 / δ 1 0) δ₂ =
        cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (δ 0 0 / δ 1 0))
    have hS₀ : S₀.card = 2 ^ g := by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      have heqv : {x // x ∈ S₀} ≃ {δ₂ : RMTwoTorsionIndex P //
          cuspLinChar P he n r hn (δ 0 0 / δ 1 0) δ₂ =
            cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (δ 0 0 / δ 1 0)} :=
        ⟨fun ⟨x, hx⟩ ↦ ⟨x, (Finset.mem_filter.mp hx).2⟩,
         fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [Nat.card_congr heqv]
      exact card_cuspLinChar_fiber_eq P he hn hr (δ 0 0 / δ 1 0) _
    have hS₁ : S₁.card = k := by
      have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun δ₂ : RMTwoTorsionIndex P ↦
          cuspLinChar P he n r hn (δ 0 0 / δ 1 0) δ₂ =
            cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (δ 0 0 / δ 1 0))
      change S₀.card + S₁.card = Fintype.card (RMTwoTorsionIndex P) at hsum
      omega
    have hprod_lim :
        (∏ δ₂ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C (Lval δ₂))).coeff k =
          ∏ δ₂ ∈ S₀, (-Lval δ₂) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun δ₂ : RMTwoTorsionIndex P ↦
          cuspLinChar P he n r hn (δ 0 0 / δ 1 0) δ₂ =
            cuspQuadChar (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (δ 0 0 / δ 1 0))]
      have h1 : ∏ δ₂ ∈ S₁, (Polynomial.X - Polynomial.C (Lval δ₂)) = Polynomial.X ^ k := by
        rw [← hS₁, ← Finset.prod_const]
        refine Finset.prod_congr rfl fun δ₂ hδ₂ ↦ ?_
        have hg0 : cuspGaussSum P he n r hn (δ 0 0 / δ 1 0) δ₂ = 0 :=
          not_not.mp ((cuspGaussSum_ne_zero_iff P he hn _ δ₂).not.mpr (Finset.mem_filter.mp hδ₂).2)
        simp [Lval, hg0]
      change ((∏ δ₂ ∈ S₀, (Polynomial.X - Polynomial.C (Lval δ₂))) *
          ∏ δ₂ ∈ S₁, (Polynomial.X - Polynomial.C (Lval δ₂))).coeff k = _
      rw [h1, Polynomial.coeff_mul_X_pow']
      simp only [le_refl, ↓reduceIte, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun δ₂ _ ↦ by simp
    refine ⟨∏ δ₂ ∈ S₀, (-Lval δ₂), Finset.prod_ne_zero_iff.mpr fun δ₂ hδ₂ ↦
      neg_ne_zero.mpr (mul_ne_zero hC_ne (pow_ne_zero 4
        ((cuspGaussSum_ne_zero_iff P he hn _ δ₂).mpr (Finset.mem_filter.mp hδ₂).2))), ?_⟩
    rw [show slash w0 δ (rmAugE0 P e n r) = fun τ ↦
        (∏ δ₂ : RMTwoTorsionIndex P,
          (Polynomial.X - Polynomial.C (slash 2 δ (fun z ↦ rmTwoTorsionTheta4 P e n r z δ₂) τ))).coeff k from
      funext hslash_eq, ← hprod_lim]
    exact tendsto_prod_X_sub_C_coeff' _ Lval hlim Finset.univ k

end GeneralCuspNonvanishing

end Lib.HilbertModularForms.Silliman.Rationality
