module

public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.CuspStabilizer
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.DimBound
import Mathlib.Tactic.Lemma

/-!
# Siegel Pigeonhole Algebraicity from `DimBound`

1. `classicalModularForm_mul` / `classicalModularForm_pow`: graded ring closure.
2. `exists_poly_relation_of_classicalModularForms`: pigeonhole algebraicity over `ℂ(t₁, ..., t_g)`
   from `DimBound.exists_finrank_classicalModularFormSpace_le` (`O((N + 1)^g)`).
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  Metric Module NumberField Polynomial UpperHalfPlane
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField Topology UpperHalfPlane Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section SiegelAlgebraicRel

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-! ### 1. Graded ring closure of `ClassicalModularForm` -/

lemma automorphyFactor_add (k₁ k₂ : ℤ) (γ : GL (Fin 2) F) (z : HilbertHalfSpace F) :
    automorphyFactor (k₁ + k₂) γ z = automorphyFactor k₁ γ z * automorphyFactor k₂ γ z := by
  unfold automorphyFactor detNormFactor
  have hdet_pos : 0 < |(Algebra.norm ℚ (γ.det : F) : ℝ)| :=
    abs_pos.mpr (Rat.cast_ne_zero.mpr ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ F)).mpr
      γ.det.ne_zero))
  have h1 : |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ (((k₁ + k₂ : ℤ) : ℝ) / 2) =
      |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k₁ : ℝ) / 2) *
        |(Algebra.norm ℚ (γ.det : F) : ℝ)| ^ ((k₂ : ℝ) / 2) := by
    rw [← Real.rpow_add hdet_pos]; congr 1; push_cast; ring
  have h2 : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-(k₁ + k₂)) =
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k₁)) *
        (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ) (z w)) ^ (-k₂)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero _ _)]
  rw [h1, Complex.ofReal_mul, h2]; ring

lemma classicalModularForm_one (Γ : Subgroup (GL (Fin 2) F)) :
    ClassicalModularForm Γ 0 (fun _ ↦ (1 : ℂ)) := by
  refine ⟨fun _ _ ↦ differentiableWithinAt_const _, fun γ _ ↦ ?_, fun γ₀ _ ↦ ?_⟩
  · ext z; simp [slash, automorphyFactor, detNormFactor]
  · have h1 : slash 0 γ₀ (fun _ ↦ (1 : ℂ)) = fun _ ↦ (1 : ℂ) := by
      ext z; simp [slash, automorphyFactor, detNormFactor]
    rw [h1]

lemma classicalModularForm_mul {Γ : Subgroup (GL (Fin 2) F)} {k₁ k₂ : ℤ}
    {φ₁ φ₂ : HilbertHalfSpace F → ℂ}
    (h₁ : ClassicalModularForm Γ k₁ φ₁) (h₂ : ClassicalModularForm Γ k₂ φ₂) :
    ClassicalModularForm Γ (k₁ + k₂) (fun z ↦ φ₁ z * φ₂ z) := by
  refine ⟨h₁.1.mul h₂.1, fun γ hγ ↦ ?_, fun γ₀ hγ₀ ↦ ?_⟩
  · ext z
    change automorphyFactor (k₁ + k₂) γ z * (φ₁ (γ • z) * φ₂ (γ • z)) = φ₁ z * φ₂ z
    rw [automorphyFactor_add, mul_mul_mul_comm,
      show automorphyFactor k₁ γ z * φ₁ (γ • z) = φ₁ z from congrFun (h₁.2.1 γ hγ) z,
      show automorphyFactor k₂ γ z * φ₂ (γ • z) = φ₂ z from congrFun (h₂.2.1 γ hγ) z]
  · have hmul : slash (k₁ + k₂) γ₀ (fun z ↦ φ₁ z * φ₂ z) =
        fun z ↦ slash k₁ γ₀ φ₁ z * slash k₂ γ₀ φ₂ z := by
      ext z; unfold slash; rw [automorphyFactor_add]; ring
    rw [hmul]
    simpa only [mul_one] using (h₁.2.2 γ₀ hγ₀).mul (h₂.2.2 γ₀ hγ₀)

lemma classicalModularForm_pow {Γ : Subgroup (GL (Fin 2) F)} {k : ℤ}
    {φ : HilbertHalfSpace F → ℂ} (hφ : ClassicalModularForm Γ k φ) (n : ℕ) :
    ClassicalModularForm Γ ((n : ℤ) * k) (fun z ↦ φ z ^ n) := by
  induction n with
  | zero => simpa using classicalModularForm_one Γ
  | succ n ih =>
    have h := classicalModularForm_mul ih hφ
    have hk : ((n : ℤ) * k + k) = (((n + 1 : ℕ) : ℤ) * k) := by push_cast; ring
    rw [hk] at h
    simpa only [pow_succ] using h

/-! ### 2. Pigeonhole algebraicity from `DimBound` -/

/-- **Pigeonhole Algebraicity:** given `g = [F : ℚ]` weight-`w₀` modular forms `N_i` and `Δ` whose
ratios `t_i = N_i / Δ` are algebraically independent on `{Δ ≠ 0}`, any ratio `f / E_k` of weight-`k`
modular forms satisfies a nontrivial polynomial relation over `ℂ[t₁, ..., t_g]` with nonzero
leading coefficient. -/
theorem exists_poly_relation_of_classicalModularForms {Γ : Subgroup (GL (Fin 2) F)}
    (hΓ_pos : Γ ≤ GL2Plus F) (M_cong : (Ideal (𝓞 F))⁰)
    (hcong_le : ∀ γ : GL (Fin 2) F, γ ∈ GL2Plus F →
      diagEmb γ ∈ principalLevel F (Fin 2) M_cong.1 → γ ∈ Γ)
    {w₀ : ℕ} {Δ : HilbertHalfSpace F → ℂ} (hΔ : ClassicalModularForm Γ (w₀ : ℤ) Δ)
    {N : Fin (Module.finrank ℚ F) → HilbertHalfSpace F → ℂ}
    (hN : ∀ i, ClassicalModularForm Γ (w₀ : ℤ) (N i))
    {k : ℕ} {f E_k : HilbertHalfSpace F → ℂ}
    (hf : ClassicalModularForm Γ (k : ℤ) f) (hEk : ClassicalModularForm Γ (k : ℤ) E_k)
    (hnonempty : ∀ Q : MvPolynomial (Fin (Module.finrank ℚ F)) ℂ, Q ≠ 0 →
      ∃ z : HilbertHalfSpace F, Δ z ≠ 0 ∧ E_k z ≠ 0 ∧
        MvPolynomial.eval (fun i ↦ N i z / Δ z) Q ≠ 0) :
    ∃ (d_deg : ℕ) (P : Fin (d_deg + 1) → MvPolynomial (Fin (Module.finrank ℚ F)) ℂ),
      1 ≤ d_deg ∧ P (Fin.last d_deg) ≠ 0 ∧
      ∀ z : HilbertHalfSpace F, Δ z ≠ 0 → E_k z ≠ 0 →
        ∑ j : Fin (d_deg + 1), MvPolynomial.eval (fun i ↦ N i z / Δ z) (P j) *
          (f z / E_k z) ^ j.1 = 0 := by
  classical
  let g : ℕ := Module.finrank ℚ F
  obtain ⟨C_Γ, hdim⟩ := exists_finrank_classicalModularFormSpace_le hΓ_pos M_cong hcong_le
  let M : ℕ := C_Γ * (g * w₀ + 1) ^ g
  let D : ℕ := M * k + 1
  let W_tot : ℕ := M * k + g * D * w₀
  have hcard_lt : Module.finrank ℂ (ClassicalModularFormSpace Γ (W_tot : ℤ)) <
      (M + 1) * (D + 1) ^ g := by
    have h1 := (hdim W_tot).2
    have hW_eq : W_tot + 1 = (g * w₀ + 1) * D := by dsimp only [W_tot, D]; ring
    have h2 : C_Γ * (W_tot + 1) ^ g = M * D ^ g := by rw [hW_eq, mul_pow]; dsimp only [M]; ring
    have h3 : M * D ^ g < (M + 1) * D ^ g := by
      have hDg : 0 < D ^ g := pow_pos (by dsimp only [D]; omega) g
      nlinarith
    have h4 : (M + 1) * D ^ g ≤ (M + 1) * (D + 1) ^ g :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ D) g)
    exact lt_of_le_of_lt (h1.trans_eq h2) (lt_of_lt_of_le h3 h4)
  let Idx := Fin (M + 1) × (Fin g → Fin (D + 1))
  have hmon_mem (p : Idx) :
      ClassicalModularForm Γ (W_tot : ℤ) (fun z ↦
        f z ^ p.1.1 * E_k z ^ (M - p.1.1) *
          ∏ i : Fin g, (N i z ^ (p.2 i).1 * Δ z ^ (D - (p.2 i).1))) := by
    have h1 : ClassicalModularForm Γ ((M * k : ℕ) : ℤ)
        (fun z ↦ f z ^ p.1.1 * E_k z ^ (M - p.1.1)) := by
      have hm := classicalModularForm_mul (classicalModularForm_pow hf p.1.1)
        (classicalModularForm_pow hEk (M - p.1.1))
      have hk_eq : (p.1.1 : ℤ) * (k : ℤ) + ((M - p.1.1 : ℕ) : ℤ) * (k : ℤ) = ((M * k : ℕ) : ℤ) := by
        have hle : p.1.1 ≤ M := Nat.lt_succ_iff.mp p.1.2
        have : (p.1.1 : ℤ) + ((M - p.1.1 : ℕ) : ℤ) = (M : ℤ) := by omega
        push_cast; linear_combination k * this
      rwa [hk_eq] at hm
    have h2 : ∀ s : Finset (Fin g), ClassicalModularForm Γ ((s.card * D * w₀ : ℕ) : ℤ)
        (fun z ↦ ∏ i ∈ s, (N i z ^ (p.2 i).1 * Δ z ^ (D - (p.2 i).1))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using classicalModularForm_one Γ
      | @insert a s ha ih =>
        have hia : ClassicalModularForm Γ ((D * w₀ : ℕ) : ℤ)
            (fun z ↦ N a z ^ (p.2 a).1 * Δ z ^ (D - (p.2 a).1)) := by
          have hm := classicalModularForm_mul (classicalModularForm_pow (hN a) (p.2 a).1)
            (classicalModularForm_pow hΔ (D - (p.2 a).1))
          have hw_eq : ((p.2 a).1 : ℤ) * (w₀ : ℤ) + ((D - (p.2 a).1 : ℕ) : ℤ) * (w₀ : ℤ) =
              ((D * w₀ : ℕ) : ℤ) := by
            have hle : (p.2 a).1 ≤ D := Nat.lt_succ_iff.mp (p.2 a).2
            have : ((p.2 a).1 : ℤ) + ((D - (p.2 a).1 : ℕ) : ℤ) = (D : ℤ) := by omega
            push_cast; linear_combination w₀ * this
          rwa [hw_eq] at hm
        have hm := classicalModularForm_mul hia ih
        have hcard : (((insert a s).card * D * w₀ : ℕ) : ℤ) =
            ((D * w₀ : ℕ) : ℤ) + ((s.card * D * w₀ : ℕ) : ℤ) := by
          rw [Finset.card_insert_of_notMem ha]; push_cast; ring
        rw [hcard]
        simpa only [Finset.prod_insert ha] using hm
    have h2' := h2 Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at h2'
    have hm := classicalModularForm_mul h1 h2'
    have hW_eq : ((M * k : ℕ) : ℤ) + ((g * D * w₀ : ℕ) : ℤ) = (W_tot : ℤ) := by
      dsimp only [W_tot]; push_cast; ring
    rwa [hW_eq] at hm
  let monForm (p : Idx) : ClassicalModularFormSpace Γ (W_tot : ℤ) := ⟨_, hmon_mem p⟩
  let Φ : (Idx → ℂ) →ₗ[ℂ] ClassicalModularFormSpace Γ (W_tot : ℤ) :=
    { toFun := fun c ↦ ∑ p : Idx, c p • monForm p
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have _ : FiniteDimensional ℂ (ClassicalModularFormSpace Γ (W_tot : ℤ)) := (hdim W_tot).1
  have hrank_lt : Module.finrank ℂ (ClassicalModularFormSpace Γ (W_tot : ℤ)) <
      Module.finrank ℂ (Idx → ℂ) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Module.finrank_self,
      smul_eq_mul, mul_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    exact hcard_lt
  have hker_ne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦
    not_lt_of_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)) hrank_lt
  obtain ⟨c, hc_ker, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let Q_all (j : Fin (M + 1)) : MvPolynomial (Fin g) ℂ :=
    ∑ α : Fin g → Fin (D + 1),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1) (c (j, α))
  have hQ_ne : ∃ j : Fin (M + 1), Q_all j ≠ 0 := by
    obtain ⟨⟨j, α⟩, hjα⟩ := Function.ne_iff.mp hc_ne
    refine ⟨j, fun h0 ↦ hjα ?_⟩
    let deg : Fin g →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1
    have hcoeff : (Q_all j).coeff deg = 0 := by rw [h0]; simp
    dsimp only [Q_all] at hcoeff
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single α] at hcoeff
    · simpa [deg, MvPolynomial.coeff_monomial] using hcoeff
    · intro β _ hβα
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq; apply hβα; funext i
      exact Fin.ext (congrFun (congrArg Finsupp.equivFunOnFinite heq) i)
    · intro h; exact absurd (Finset.mem_univ α) h
  have hrel_all (z : HilbertHalfSpace F) (hΔz : Δ z ≠ 0) (hEz : E_k z ≠ 0) :
      ∑ j : Fin (M + 1), MvPolynomial.eval (fun i ↦ N i z / Δ z) (Q_all j) * (f z / E_k z) ^ j.1 = 0 := by
    have hΦ0 : (Φ c).1 z = 0 := congrFun (congrArg Subtype.val hc_ker) z
    have hsum_val : (Φ c).1 z = ∑ p : Idx, c p * (monForm p).1 z := by
      change (∑ p : Idx, c p • monForm p).1 z = _
      induction (Finset.univ : Finset Idx) using Finset.induction_on with
      | empty => simp
      | @insert a s ha _ => simp [Finset.sum_insert ha]
    rw [hsum_val] at hΦ0
    have hden_ne : E_k z ^ M * Δ z ^ (g * D) ≠ 0 :=
      mul_ne_zero (pow_ne_zero M hEz) (pow_ne_zero (g * D) hΔz)
    apply mul_right_cancel₀ hden_ne
    rw [zero_mul, Finset.sum_mul, ← hΦ0, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [Q_all]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [MvPolynomial.eval_monomial]
    have hprod_eval : (Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).1)).prod
          (fun i n ↦ (N i z / Δ z) ^ n) * Δ z ^ (g * D) =
        ∏ i : Fin g, (N i z ^ (α i).1 * Δ z ^ (D - (α i).1)) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hΔ_prod : Δ z ^ (g * D) = ∏ _i : Fin g, Δ z ^ D := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
      rw [hΔ_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (N i z / Δ z) ^ (α i).1 * Δ z ^ D = _
      have hD_pow : Δ z ^ D = Δ z ^ (α i).1 * Δ z ^ (D - (α i).1) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (α i).2)]
      rw [div_pow, div_mul_eq_mul_div, hD_pow, mul_comm (Δ z ^ (α i).1), ← mul_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hΔz)]
    have hf_eval : (f z / E_k z) ^ j.1 * E_k z ^ M = f z ^ j.1 * E_k z ^ (M - j.1) := by
      have hM_pow : E_k z ^ M = E_k z ^ j.1 * E_k z ^ (M - j.1) := by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp j.2)]
      rw [div_pow, div_mul_eq_mul_div, hM_pow, mul_comm (E_k z ^ j.1), ← mul_assoc,
        mul_div_cancel_right₀ _ (pow_ne_zero _ hEz)]
    dsimp only [monForm]
    calc c (j, α) * (Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1).prod (fun i n ↦ (N i z / Δ z) ^ n) *
            (f z / E_k z) ^ j.1 * (E_k z ^ M * Δ z ^ (g * D))
        = c (j, α) * ((f z / E_k z) ^ j.1 * E_k z ^ M) *
            ((Finsupp.equivFunOnFinite.symm fun i ↦ (α i).1).prod (fun i n ↦ (N i z / Δ z) ^ n) *
              Δ z ^ (g * D)) := by ring
      _ = c (j, α) * (f z ^ j.1 * E_k z ^ (M - j.1) *
            ∏ i : Fin g, (N i z ^ (α i).1 * Δ z ^ (D - (α i).1))) := by
          rw [hf_eval, hprod_eval]; ring
  let S_nz : Finset (Fin (M + 1)) := Finset.univ.filter fun j ↦ Q_all j ≠ 0
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨j, hj⟩ := hQ_ne; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let j_max : Fin (M + 1) := S_nz.max' hS_ne
  have hj_max_ne : Q_all j_max ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S_nz hS_ne)).2
  have hgt_zero (j : Fin (M + 1)) (hgt : j_max.1 < j.1) : Q_all j = 0 := by
    by_contra hne
    have hle := Finset.le_max' S_nz j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
    exact Nat.not_lt_of_ge hle hgt
  let d_deg : ℕ := j_max.1
  have hd_ge1 : 1 ≤ d_deg := by
    by_contra h0
    have hd0 : d_deg = 0 := by omega
    obtain ⟨z, hΔz, hEz, hQz⟩ := hnonempty (Q_all j_max) hj_max_ne
    have hrel := hrel_all z hΔz hEz
    rw [Finset.sum_eq_single j_max] at hrel
    · simp only [show j_max.1 = 0 from hd0, pow_zero, mul_one] at hrel
      exact hQz hrel
    · intro j _ hne
      have hgt : j_max.1 < j.1 := by have : j.1 ≠ j_max.1 := fun h ↦ hne (Fin.ext h); omega
      rw [hgt_zero j hgt, map_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j_max) h
  let P (j : Fin (d_deg + 1)) : MvPolynomial (Fin g) ℂ := Q_all ⟨j.1, by have := j_max.2; omega⟩
  refine ⟨d_deg, P, hd_ge1, hj_max_ne, fun z hΔz hEz ↦ ?_⟩
  rw [← hrel_all z hΔz hEz]
  let S_le : Finset (Fin (M + 1)) := Finset.univ.filter fun j ↦ j.1 ≤ d_deg
  have hsub_sum : ∑ j ∈ S_le, MvPolynomial.eval (fun i ↦ N i z / Δ z) (Q_all j) * (f z / E_k z) ^ j.1 =
      ∑ j : Fin (M + 1), MvPolynomial.eval (fun i ↦ N i z / Δ z) (Q_all j) * (f z / E_k z) ^ j.1 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot ↦ ?_
    have hgt : j_max.1 < j.1 := by
      have : ¬ j.1 ≤ d_deg := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
      omega
    rw [hgt_zero j hgt, map_zero, zero_mul]
  rw [← hsub_sum]
  refine Finset.sum_bij (fun (j : Fin (d_deg + 1)) _ ↦ (⟨j.1, by have := j_max.2; omega⟩ : Fin (M + 1)))
    ?_ ?_ ?_ ?_
  · intro j _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.2⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext (congrArg (Fin.val (n := M + 1)) h)
  · intro j hj
    have hle : j.1 ≤ d_deg := (Finset.mem_filter.mp hj).2
    exact ⟨⟨j.1, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩
  · intro j _; rfl

end SiegelAlgebraicRel

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
