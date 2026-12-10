module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitConstants.CommutatorWeil
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.OrbitCyclotomic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Common Odd Level Modulus `orbitMLcm` and Determinant Congruence mod `2 * orbitMLcm` (`Constants/DetCongruence`)

Defines `orbitMLcm M := lcm_c (orbitMOdd M c)` (odd, with `orbitMLcm M ^ 2 ∣ M.M_glob`) and
deduces `M_mat.det - 1 ∈ Ideal.span {(2 * orbitMLcm M : 𝓞 F)}` from `CommutatorWeil`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField Over TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section DetCongruence

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Common odd level modulus `M_lcm := lcm_c (orbitMOdd M c)` (odd and `M_lcm ^ 2 ∣ M.M_glob`). -/
def orbitMLcm (M : S7CommonGlobalModels P p m_aux hpm) : ℕ :=
  letI : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  Finset.univ.lcm fun c : NarrowClassGroup F ↦ orbitMOdd M c

lemma orbitMOdd_dvd_orbitMLcm (M : S7CommonGlobalModels P p m_aux hpm) (c : NarrowClassGroup F) :
    orbitMOdd M c ∣ orbitMLcm M := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  exact Finset.dvd_lcm (Finset.mem_univ c)

lemma orbitMLcm_odd (M : S7CommonGlobalModels P p m_aux hpm) : Odd (orbitMLcm M) := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hodd_each (c : NarrowClassGroup F) : Odd (orbitMOdd M c) :=
    (((M.hr c).pow.mul ((M.hr c).mul (M.hr c) |>.mul odd_one))).mul
      (odd_polDegree_of_isOddPolChoice (M.he c))
  dsimp only [orbitMLcm]
  refine Finset.induction_on (Finset.univ : Finset (NarrowClassGroup F)) (by simp [odd_one])
    fun a s _ ih ↦ ?_
  rw [Finset.lcm_insert]
  rw [← Nat.not_even_iff_odd]
  intro hev
  have h2_dvd : 2 ∣ orbitMOdd M a * s.lcm (orbitMOdd M) :=
    (even_iff_two_dvd.mp hev).trans (Nat.lcm_dvd_mul _ _)
  rcases Nat.prime_two.dvd_mul.mp h2_dvd with h1 | h2
  · exact (Nat.not_even_iff_odd.mpr (hodd_each a)) (even_iff_two_dvd.mpr h1)
  · exact (Nat.not_even_iff_odd.mpr ih) (even_iff_two_dvd.mpr h2)

lemma orbitMLcm_ne_zero (M : S7CommonGlobalModels P p m_aux hpm) : orbitMLcm M ≠ 0 :=
  (orbitMLcm_odd M).pos.ne'

private lemma nat_lcm_sq (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b) ^ 2 = Nat.lcm (a ^ 2) (b ^ 2) := by
  have hab : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  apply Nat.eq_of_factorization_eq (pow_ne_zero 2 hab) (Nat.lcm_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 2 hb))
  intro q
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.factorization_lcm ha hb,
    Nat.factorization_lcm (pow_ne_zero 2 ha) (pow_ne_zero 2 hb), Nat.factorization_pow,
    Nat.factorization_pow]
  simp only [Finsupp.sup_apply, Finsupp.smul_apply, smul_eq_mul]
  omega

lemma orbitMLcm_sq_dvd_M_glob (M : S7CommonGlobalModels P p m_aux hpm) :
    orbitMLcm M ^ 2 ∣ M.M_glob := by
  let : Fintype (NarrowClassGroup F) := Fintype.ofFinite _
  have hsq_lcm : orbitMLcm M ^ 2 = Finset.univ.lcm fun c : NarrowClassGroup F ↦ orbitMOdd M c ^ 2 := by
    dsimp only [orbitMLcm]
    have hne : ∀ s : Finset (NarrowClassGroup F), s.lcm (orbitMOdd M) ≠ 0 := fun s ↦ by
      refine Finset.induction_on s (by simp) fun a t _ iht ↦ ?_
      rw [Finset.lcm_insert]; exact Nat.lcm_ne_zero (orbitMOdd_ne_zero M a) iht
    refine Finset.induction_on (Finset.univ : Finset (NarrowClassGroup F)) (by simp)
      fun a s _ ih ↦ ?_
    rw [Finset.lcm_insert, Finset.lcm_insert]
    exact (nat_lcm_sq _ _ (orbitMOdd_ne_zero M a) (hne s)).trans (by rw [ih]; rfl)
  rw [hsq_lcm]
  refine Finset.lcm_dvd fun c _ ↦ ?_
  let L_lev := M.r c ^ M.i c * (M.r c * M.r c * 1)
  have hL0 : L_lev ≠ 0 := mul_ne_zero (pow_ne_zero _ (M.hr c).pos.ne')
    (mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero)
  have h1 : orbitMOdd M c ∣ L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c) :=
    mul_dvd_mul_right (dvd_pow_self _ Module.finrank_pos.ne') _
  have h2 : orbitMOdd M c ^ 2 ∣ (L_lev ^ Module.finrank ℚ F * polDegree (P.t c) (M.e c)) ^ 2 :=
    pow_dvd_pow_of_dvd h1 2
  rw [← card_rmLevelIndex (P.t c) (M.he c) hL0] at h2
  exact h2.trans (M.hM_dvd_lev c)

lemma orbitMLcm_mul_polDegree_dvd_M_glob (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) :
    orbitMLcm M * polDegree (P.t c) (M.e c) ∣ M.M_glob :=
  (mul_dvd_mul_left (orbitMLcm M) ((dvd_mul_left _ _).trans (orbitMOdd_dvd_orbitMLcm M c))).trans
    (by rw [← sq]; exact orbitMLcm_sq_dvd_M_glob M)

/-- Unconditional determinant congruence `M_mat.det - 1 ∈ Ideal.span {(2 * orbitMLcm M : 𝓞 F)}`
when `σ` fixes `orbitKGlobToComplex M`. -/
theorem det_sub_one_mem_two_mul_lcm (M : S7CommonGlobalModels P p m_aux hpm)
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hσ_K : ∀ k : M.KGlob, σ (orbitKGlobToComplex M k) = orbitKGlobToComplex M k)
    (hx : specMap σ.toRingHom ≫ (M.X c).ηU τ = (M.X c).ηU τ)
    {N_big : ℕ} (hN_big : N_big ≠ 0)
    (hdvd_N : 2 * orbitMLcm M * polDegree (P.t c) (M.e c) * (M.r c * M.r c * 1) ∣ N_big)
    {π₀ : F} (hπ₀_mem : π₀ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F))
    (hπ₀_int : (((P.ϖ c)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) * algebraMap F 𝔸ᶠ[𝓞 F, F] π₀ ∈
      integralAdeles (𝓞 F) F)
    (hπ₀_cong : (⟨_, hπ₀_int⟩ - 1 : integralAdeles (𝓞 F) F) ∈
      completedIdeal F (natIdeal F hN_big).1)
    (M_mat : Matrix (Fin 2) (Fin 2) (𝓞 F))
    (hM_act :
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![(N_big : F)⁻¹, 0])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 0 0 : F) / (N_big : F), (M_mat 0 1 : F) * π₀ / (N_big : F)]) ∧
      (rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx).pullSection
          (((M.X c).u τ).expMap (rmPeriodMap τ ![0, (N_big : F)⁻¹ * π₀])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 1 0 : F) / (N_big : F), (M_mat 1 1 : F) * π₀ / (N_big : F)])) :
    M_mat.det - 1 ∈ Ideal.span {((2 * orbitMLcm M : ℕ) : 𝓞 F)} := by
  let hbc := rmConcreteFamily_fiberMap_isGroupBaseChange (M.X c) hx
  have hr20 : M.r c * M.r c * 1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (M.hr c).pos.ne' (M.hr c).pos.ne') one_ne_zero
  -- Restrict `hM_act` from `N_big` to any divisor `m ∣ N_big` by scaling by `N_big / m`.
  have hM_sub {m : ℕ} (hm0 : m ≠ 0) (hm_dvd : m ∣ N_big) :
      hbc.pullSection (((M.X c).u τ).expMap (rmPeriodMap τ ![(m : F)⁻¹, 0])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 0 0 : F) / (m : F), (M_mat 0 1 : F) * π₀ / (m : F)]) ∧
      hbc.pullSection (((M.X c).u τ).expMap (rmPeriodMap τ ![0, (m : F)⁻¹ * π₀])) =
        ((M.X c).u τ).expMap (rmPeriodMap τ
          ![(M_mat 1 0 : F) / (m : F), (M_mat 1 1 : F) * π₀ / (m : F)]) := by
    obtain ⟨q, hq⟩ := hm_dvd
    have hmF : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hqF : (q : F) ≠ 0 := fun h0 ↦ hN_big (by rw [hq, Nat.cast_eq_zero.mp h0, mul_zero])
    have hq_div : (q : F) * (N_big : F)⁻¹ = (m : F)⁻¹ := by
      rw [hq, Nat.cast_mul]; field_simp [hmF, hqF]
    have hscale (v : Fin 2 → F) :
        q • ((M.X c).u τ).expMap (rmPeriodMap τ v) =
          ((M.X c).u τ).expMap (rmPeriodMap τ ((q : F) • v)) := by
      rw [← map_nsmul, ← map_nsmul, Nat.cast_smul_eq_nsmul]
    have hq_vec (a b : F) : (q : F) • ![a / (N_big : F), b / (N_big : F)] = ![a / (m : F), b / (m : F)] := by
      ext i; fin_cases i <;> simp [div_eq_mul_inv, mul_left_comm (q : F), hq_div]
    constructor
    · have h1 := congrArg (fun z ↦ q • z) hM_act.1
      rw [← map_nsmul, hscale, hscale, hq_vec] at h1
      have hv0 : (q : F) • ![(N_big : F)⁻¹, 0] = ![(m : F)⁻¹, 0] := by
        ext i; fin_cases i <;> simp [hq_div]
      rwa [hv0] at h1
    · have h2 := congrArg (fun z ↦ q • z) hM_act.2
      rw [← map_nsmul, hscale, hscale, hq_vec] at h2
      have hv1 : (q : F) • ![0, (N_big : F)⁻¹ * π₀] = ![0, (m : F)⁻¹ * π₀] := by
        ext i; fin_cases i <;> simp [← mul_assoc, hq_div]
      rwa [hv1] at h2
  -- (a) Mod `2`: `exp(2πi / 2) = -1` is fixed by every ring automorphism `σ`.
  have h2_mem : M_mat.det - 1 ∈ Ideal.span {(2 : 𝓞 F)} := by
    have hζ2 : Complex.exp (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = -1 := by
      rw [Nat.cast_ofNat, mul_assoc (2 : ℂ), mul_div_cancel_left₀ _ (by norm_num : (2 : ℂ) ≠ 0),
        Complex.exp_pi_mul_I]
    have h2m_dvd : 2 * (M.r c * M.r c * 1) ∣ N_big :=
      dvd_trans ⟨orbitMLcm M * polDegree (P.t c) (M.e c), by ring⟩ hdvd_N
    have hpol2 := polDegree_mul_det_sub_one_mem M c τ σ hx two_ne_zero hN_big
      ((dvd_mul_right 2 _).trans h2m_dvd) (by rw [hζ2, map_neg, map_one])
      hπ₀_mem hπ₀_int hπ₀_cong M_mat (hM_sub (mul_ne_zero two_ne_zero hr20) h2m_dvd)
    obtain ⟨k, hk⟩ := odd_polDegree_of_isOddPolChoice (M.he c)
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, add_mul, one_mul] at hpol2
    have h2k : (2 : 𝓞 F) * (k : 𝓞 F) * (M_mat.det - 1) ∈ Ideal.span {(2 : 𝓞 F)} := by
      rw [mul_assoc]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))
    simpa using Ideal.sub_mem _ hpol2 h2k
  -- (b) Mod `orbitMLcm M`: apply with `d = orbitMLcm M * polDegree (P.t c) (M.e c) ∣ M.M_glob`.
  have hlcm_mem : M_mat.det - 1 ∈ Ideal.span {(orbitMLcm M : 𝓞 F)} := by
    let p_deg := polDegree (P.t c) (M.e c)
    have hp_deg0 : p_deg ≠ 0 := (odd_polDegree_of_isOddPolChoice (M.he c)).pos.ne'
    let d₁ := orbitMLcm M * p_deg
    have hd₁0 : d₁ ≠ 0 := mul_ne_zero (orbitMLcm_ne_zero M) hp_deg0
    have hd₁_dvd_D : d₁ ∣ M.M_glob * m_aux :=
      (orbitMLcm_mul_polDegree_dvd_M_glob M c).trans (dvd_mul_right _ _)
    obtain ⟨kζ, hkζ⟩ := exists_zeta_in_KGlob_of_dvd M hd₁0 hd₁_dvd_D
    have hσ_z : σ (Complex.exp (2 * Real.pi * Complex.I / (d₁ : ℂ))) =
        Complex.exp (2 * Real.pi * Complex.I / (d₁ : ℂ)) := by
      rw [← hkζ]; exact hσ_K kζ
    have hd₁m_dvd : d₁ * (M.r c * M.r c * 1) ∣ N_big :=
      dvd_trans ⟨2, by dsimp [d₁]; ring⟩ hdvd_N
    have hpol_d₁ := polDegree_mul_det_sub_one_mem M c τ σ hx hd₁0 hN_big
      ((dvd_mul_right d₁ _).trans hd₁m_dvd) hσ_z hπ₀_mem hπ₀_int hπ₀_cong M_mat
      (hM_sub (mul_ne_zero hd₁0 hr20) hd₁m_dvd)
    rw [Ideal.mem_span_singleton] at hpol_d₁ ⊢
    obtain ⟨q, hq⟩ := hpol_d₁
    refine ⟨q, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp_deg0 : (p_deg : 𝓞 F) ≠ 0) ?_⟩
    simpa [d₁, mul_assoc, mul_left_comm] using hq
  -- Combine mod `2` and mod `orbitMLcm M` (`Odd (orbitMLcm M)`).
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp h2_mem
  obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp hlcm_mem
  obtain ⟨t, ht⟩ := orbitMLcm_odd M
  have ht' : (orbitMLcm M : 𝓞 F) = 2 * (t : 𝓞 F) + 1 := by exact_mod_cast ht
  rw [Ideal.mem_span_singleton]
  refine ⟨u - (t : 𝓞 F) * v, ?_⟩
  push_cast
  linear_combination (orbitMLcm M : 𝓞 F) * hu - (2 * (t : 𝓞 F)) * hv - (M_mat.det - 1) * ht'

end DetCongruence

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
