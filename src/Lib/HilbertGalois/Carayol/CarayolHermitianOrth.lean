module

public import Lib.HilbertGalois.Carayol.CarayolSignedFrame
import Lib.HilbertGalois.Carayol.CarayolBetaPeriodMap
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Orthogonalization and Ramified Positivity for Carayol `V⁺`

Proves `exists_orth_basis_nondeg`, quaternion norm/trace identities, matrix-splitting scalar
linearity over `F`, `perm_two_neg_two_pos`, and `carayol_ram_pos_and_det_sq`: at every ramified
place `τ ≠ τ₀` the diagonal entries satisfy `d_c i > 0`, and when `2 ≤ [F : ℚ]`, the Gram
determinant `∏ d_c i` is a square `(t')^2` in `Fˣ`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section OrthBasis

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
theorem exists_orth_basis_nondeg [CharZero F] : ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module F V]
    (_ : Module.finrank F V = n) (B : V →ₗ[F] V →ₗ[F] F)
    (_ : ∀ x y, B x y = B y x) (_ : ∀ x, x ≠ 0 → ∃ y, B x y ≠ 0),
    ∃ (e : Fin n → V) (d_c : Fin n → Fˣ),
      LinearIndependent F e ∧
      (∀ i j, i ≠ j → B (e i) (e j) = 0) ∧
      (∀ i, B (e i) (e i) = d_c i)
  | 0, V, _, _, _, B, _, _ =>
    ⟨Fin.elim0, Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, V, _, _, hdim, B, hB_symm, hB_nondeg => by
    have _ : Module.Finite F V := Module.finite_of_finrank_pos (by rw [hdim]; exact Nat.succ_pos n)
    have _ : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hdim]; exact Nat.succ_pos n)
    have hv_ex : ∃ v : V, B v v ≠ 0 := by
      by_contra h0; push Not at h0
      obtain ⟨x, hx0⟩ := exists_ne (0 : V)
      obtain ⟨y, hy⟩ := hB_nondeg x hx0
      have h2 : (2 : F) * B x y = 0 := by
        have hxy := h0 (x + y)
        rw [map_add (B (x + y)), B.map_add, LinearMap.add_apply, LinearMap.add_apply,
          h0 x, h0 y, hB_symm y x] at hxy
        linear_combination hxy
      exact hy ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
    obtain ⟨v, hv⟩ := hv_ex
    let dv : Fˣ := Units.mk0 (B v v) hv
    let W : Submodule F V := LinearMap.ker (B v)
    have hsurj : Function.Surjective (B v) := fun c ↦
      ⟨(c / B v v) • v, by simp [smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    have hdim_W : Module.finrank F W = n := by
      have hsum := LinearMap.finrank_range_add_finrank_ker (B v)
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hsum
      dsimp only [W]
      omega
    let B_W : W →ₗ[F] W →ₗ[F] F :=
      { toFun := fun x ↦ (B x.1).comp W.subtype
        map_add' := fun x y ↦ by ext z; simp [map_add]
        map_smul' := fun c x ↦ by ext z; simp }
    have hBW_symm : ∀ x y : W, B_W x y = B_W y x := fun x y ↦ hB_symm x.1 y.1
    have hBW_nondeg : ∀ x : W, x ≠ 0 → ∃ y : W, B_W x y ≠ 0 := fun x hx ↦ by
      obtain ⟨y, hy⟩ := hB_nondeg x.1 (Subtype.coe_ne_coe.mpr hx)
      let yW : V := y - (B v y / B v v) • v
      have hyW_mem : yW ∈ W := by
        change B v yW = 0
        simp [yW, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
      refine ⟨⟨yW, hyW_mem⟩, ?_⟩
      change B x.1 yW ≠ 0
      have hxv : B x.1 v = 0 := by rw [hB_symm]; exact x.2
      simpa [yW, map_sub, map_smul, hxv] using hy
    obtain ⟨eW, dW, hlinW, horthW, hdiagW⟩ :=
      exists_orth_basis_nondeg n W hdim_W B_W hBW_symm hBW_nondeg
    let e' : Fin (n + 1) → V := Fin.cases v (fun j ↦ (eW j).1)
    let d' : Fin (n + 1) → Fˣ := Fin.cases dv dW
    refine ⟨e', d', ?_, ?_, ?_⟩
    · rw [Fintype.linearIndependent_iff]
      intro c hc
      have hBv : B v (∑ i : Fin (n + 1), c i • e' i) = 0 := by
        rw [hc, map_zero]
      rw [Fin.sum_univ_succ, map_add, map_smul, smul_eq_mul, map_sum] at hBv
      have hrest : ∑ i : Fin n, B v (c i.succ • e' i.succ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          change B v (c i.succ • (eW i).1) = 0
          rw [map_smul, (eW i).2, smul_zero]
      rw [hrest, add_zero] at hBv
      change c 0 * B v v = 0 at hBv
      have hc0 : c 0 = 0 := (mul_eq_zero.mp hBv).resolve_right hv
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hc
      have hc_W : ∑ i : Fin n, c i.succ • eW i = 0 := Subtype.ext (by simpa [e'] using hc)
      have hcs := Fintype.linearIndependent_iff.mp hlinW (fun i ↦ c i.succ) hc_W
      exact Fin.forall_fin_succ.mpr ⟨hc0, hcs⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j' => simp [e']
      | succ i' =>
        induction j using Fin.cases with
        | zero => rw [hB_symm]; simp [e']
        | succ j' => exact horthW i' j' (fun h ↦ hij (congrArg Fin.succ h))
    · intro i
      induction i using Fin.cases with
      | zero => rfl
      | succ i' => exact hdiagW i'

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma quat_mul_star_eq_nrd' {R : Type} [CommRing R] {a b : R} (x : ℍ[R, a, b]) :
    x * star x = ⟨quatNrd x, 0, 0, 0⟩ := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [quatNrd] <;> ring

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma quat_smul_eq_quatMap {R : Type} [CommRing R] {a b : R} (c : R) (x : ℍ[R, a, b]) :
    c • x = ⟨c, 0, 0, 0⟩ * x := by
  rcases x with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [smul_eq_mul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma quatNrd_add_sub {R : Type} [CommRing R] {a b : R} (x y : ℍ[R, a, b]) :
    quatNrd (x + y) - quatNrd x - quatNrd y = quatTrd (x * star y) := by
  rcases x with ⟨_, _, _, _⟩; rcases y with ⟨_, _, _, _⟩; simp [quatNrd, quatTrd]; ring

end OrthBasis

section RamPositivity

lemma ramQuatToMat_smul_F {D : QuatAlg F} (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (τ : InfinitePlace F) (c : F)
    (x : carayolAlg D (cmCompositum F d)) :
    ramQuatToMat F d τ (algebraMap F (cmCompositum F d) c • x) =
      (realEmb τ c : ℂ) • ramQuatToMat F d τ x := by
  rcases x with ⟨_, _, _, _⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ramQuatToMat, Algebra.smul_def, (cmEmbAt_spec d τ).1 c] <;> ring

lemma splitQuatToMat_smul_F {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ)
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (c : F)
    (x : carayolAlg D (cmCompositum F d)) :
    splitQuatToMat F d e₀ (algebraMap F (cmCompositum F d) c • x) =
      (realEmb τ₀ c : ℂ) • splitQuatToMat F d e₀ x := by
  rcases x with ⟨_, _, _, _⟩
  simp only [splitQuatToMat, QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
    QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, map_mul,
    (cmEmbAt_spec d τ₀).1 c, smul_add, smul_smul]

omit [NumberField F] [IsTotallyReal F] [Algebra F New.Ω] in
lemma perm_two_neg_two_pos (a : Fin 4 → ℝ)
    (hne0 : ∀ i, a i ≠ 0) (hprod : 0 < a 0 * a 1 * a 2 * a 3)
    (hnot_pos : ¬ ∀ i, 0 < a i) (hnot_neg : ¬ ∀ i, a i < 0) :
    ∃ σ : Equiv.Perm (Fin 4),
      a (σ 0) < 0 ∧ a (σ 1) < 0 ∧ 0 < a (σ 2) ∧ 0 < a (σ 3) := by
  have hlt_or_gt (i : Fin 4) : a i < 0 ∨ 0 < a i := lt_or_gt_of_ne (hne0 i)
  rcases hlt_or_gt 0 with h0 | h0 <;> rcases hlt_or_gt 1 with h1 | h1 <;>
      rcases hlt_or_gt 2 with h2 | h2 <;> rcases hlt_or_gt 3 with h3 | h3
  · exact absurd (fun i ↦ by fin_cases i <;> assumption) hnot_neg
  · exfalso; nlinarith [mul_pos (neg_pos.mpr h0) (neg_pos.mpr h1), mul_neg_of_neg_of_pos h2 h3]
  · exfalso; nlinarith [mul_pos (neg_pos.mpr h0) (neg_pos.mpr h1), mul_neg_of_pos_of_neg h2 h3]
  · exact ⟨Equiv.refl _, h0, h1, h2, h3⟩
  · exfalso; nlinarith [mul_pos (neg_pos.mpr h0) (neg_pos.mpr h2), mul_neg_of_pos_of_neg h1 h3]
  · exact ⟨Equiv.swap 1 2, h0, h2, h1, h3⟩
  · exact ⟨Equiv.swap 1 3, h0, h3, h2, h1⟩
  · exfalso; nlinarith [mul_pos h1 (mul_pos h2 h3)]
  · exfalso; nlinarith [mul_pos (neg_pos.mpr h1) (neg_pos.mpr h2), mul_neg_of_pos_of_neg h0 h3]
  · exact ⟨Equiv.swap 0 2, h2, h1, h0, h3⟩
  · exact ⟨Equiv.swap 0 3, h3, h1, h2, h0⟩
  · exfalso; nlinarith [mul_pos h0 (mul_pos h2 h3)]
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), h2, h3, h0, h1⟩
  · exfalso; nlinarith [mul_pos h0 (mul_pos h1 h3)]
  · exfalso; nlinarith [mul_pos h0 (mul_pos h1 h2)]
  · exact absurd (fun i ↦ by fin_cases i <;> assumption) hnot_pos

theorem carayol_ram_pos_and_det_sq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hF2 : 2 ≤ Module.finrank ℚ F)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    {β : (carayolAlg D (cmCompositum F d))ˣ}
    (e : Fin 4 → carayolAlg D (cmCompositum F d)) (d_c : Fin 4 → Fˣ)
    (tE : (cmCompositum F d)ˣ)
    (hdiag : ∀ i : Fin 4, e i * carayolStar (e i) = algebraMap F (cmCompositum F d) (d_c i) • β.val)
    (hdet : algebraMap F (cmCompositum F d) (d_c 0 * d_c 1 * d_c 2 * d_c 3) = tE.val ^ 2)
    (hpos : IsCarayolPosBeta e₀ β) :
    ∃ t' : Fˣ, (d_c 0 * d_c 1 * d_c 2 * d_c 3 = t' ^ 2) ∧
      (∀ (τ : InfinitePlace F), τ ≠ τ₀ → ∀ i : Fin 4, 0 < realEmb τ (d_c i)) := by
  let E := cmCompositum F d
  have hram_pos (τ : InfinitePlace F) (hτ : τ ≠ τ₀) (i : Fin 4) : 0 < realEmb τ (d_c i) := by
    obtain ⟨Q, hQ⟩ := exists_gl2_mul_conjTranspose_eq (hpos.2 τ hτ)
    let R := ramQuatToMat F d τ (e i)
    let W := (Q⁻¹ : GL (Fin 2) ℂ).val * R
    have hRR : R * Rᴴ = (realEmb τ (d_c i) : ℂ) • ramQuatToMat F d τ β.val := by
      have hhom := ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)
      rw [← ramQuatToMat_star d (hindef.2 τ hτ), ← hhom.2.2.1, hdiag i, ramQuatToMat_smul_F]
    have hWW : W * Wᴴ = (realEmb τ (d_c i) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have hQinv : (Q⁻¹ : GL (Fin 2) ℂ).val * Q.val = 1 := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hQHinv : Q.valᴴ * ((Q⁻¹ : GL (Fin 2) ℂ).val)ᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, hQinv, Matrix.conjTranspose_one]
      calc W * Wᴴ = (Q⁻¹ : GL (Fin 2) ℂ).val * (R * Rᴴ) * ((Q⁻¹ : GL (Fin 2) ℂ).val)ᴴ := by
            simp [W, Matrix.conjTranspose_mul, mul_assoc]
        _ = (realEmb τ (d_c i) : ℂ) • ((Q⁻¹ : GL (Fin 2) ℂ).val * (Q.val * Q.valᴴ) * ((Q⁻¹ : GL (Fin 2) ℂ).val)ᴴ) := by
            rw [hRR, hQ, mul_smul_comm, smul_mul_assoc]
        _ = (realEmb τ (d_c i) : ℂ) • 1 := by
            rw [← mul_assoc (Q⁻¹ : _).val Q.val, hQinv, one_mul, hQHinv]
    have htr : (W * Wᴴ).trace.re = 2 * realEmb τ (d_c i) := by
      rw [hWW]; simp [Matrix.trace]
    have hnonneg : 0 ≤ (W * Wᴴ).trace.re := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.star_def, Fin.sum_univ_two, Complex.add_re, Complex.mul_re,
        Complex.conj_re, Complex.conj_im]
      ring_nf
      positivity
    have hne : realEmb τ (d_c i) ≠ 0 :=
      (map_ne_zero_iff _ (realEmb τ).injective).mpr (d_c i).ne_zero
    exact lt_of_le_of_ne (by linarith) hne.symm
  have hcard : 1 < Fintype.card (InfinitePlace F) := by
    have hc : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
      rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
        IsTotallyReal.nrComplexPlaces_eq_zero, add_zero, ← IsTotallyReal.finrank]
    omega
  obtain ⟨τ₁, hτ₁⟩ := Fintype.exists_ne_of_one_lt_card hcard τ₀
  have hP1 : 0 < realEmb τ₁ (d_c 0 * d_c 1 * d_c 2 * d_c 3) := by
    simp only [map_mul]
    exact mul_pos (mul_pos (mul_pos (hram_pos τ₁ hτ₁ 0) (hram_pos τ₁ hτ₁ 1)) (hram_pos τ₁ hτ₁ 2))
      (hram_pos τ₁ hτ₁ 3)
  have htE_star : star tE.val = tE.val := by
    have hsq_star : star (tE.val ^ 2) = tE.val ^ 2 := by rw [← hdet, cmCompositum_star_algebraMap]
    rw [star_pow] at hsq_star
    rcases mul_eq_zero.mp (show (star tE.val - tE.val) * (star tE.val + tE.val) = 0 by
      linear_combination hsq_star) with h | h
    · exact sub_eq_zero.mp h
    · exfalso
      have hneg : star tE.val = -tE.val := eq_neg_of_add_eq_zero_left h
      let z : ℂ := cmEmbAt F d τ₁ tE.val
      have hz_re : z.re = 0 := by
        have hc := congrArg (cmEmbAt F d τ₁) hneg
        rw [(cmEmbAt_spec d τ₁).2.2, map_neg] at hc
        have hre := congrArg Complex.re hc
        simp [Complex.star_def] at hre; linarith [hre]
      have hz2 : cmEmbAt F d τ₁ (tE.val ^ 2) = (realEmb τ₁ (d_c 0 * d_c 1 * d_c 2 * d_c 3) : ℂ) := by
        rw [← hdet, (cmEmbAt_spec d τ₁).1]
      rw [map_pow] at hz2
      have hre2 := congrArg Complex.re hz2
      change (z ^ 2).re = _ at hre2
      rw [sq, Complex.mul_re, hz_re] at hre2
      simp only [Complex.ofReal_re] at hre2
      linarith [sq_nonneg z.im]
  let t'0 : F := cmRealPart d tE.val
  have ht'0_eq : algebraMap F E t'0 = tE.val := by
    have h := (cmPart_spec d tE.val).1; rw [htE_star] at h; simpa [t'0, two_mul] using h
  have ht'0_ne : t'0 ≠ 0 := fun h0 ↦ tE.ne_zero (by rw [← ht'0_eq, h0, map_zero])
  refine ⟨Units.mk0 t'0 ht'0_ne, Units.ext ?_, hram_pos⟩
  exact (algebraMap F E).injective (by
    change algebraMap F E (↑(d_c 0) * ↑(d_c 1) * ↑(d_c 2) * ↑(d_c 3)) = algebraMap F E (t'0 ^ 2)
    rw [hdet, map_pow, ht'0_eq])

end RamPositivity

end Lib.HilbertGalois.Carayol
