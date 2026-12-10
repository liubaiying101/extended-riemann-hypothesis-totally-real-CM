module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.SplitStabTwoAdicAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# 2-Adic Congruence `v - v⁻¹ ∈ 2 𝓞_F` for Cusp-Stabilizer Units (`SplitStabTwoAdic`)

Proves `unit_sub_inv_mem_two_of_theta_conj`: for any `p`-unramified cusp `g_q` and prime-to-`p`
squarefree level `𝔫`, if `β' = g_q * [[v, b₁], [0, v⁻¹]] * g_q⁻¹ ∈ GammaPrincipal P 1 c₀`
satisfies the two Appell–Humbert 2-adic trace congruences after conjugation by every
`δ ∈ Gamma P 𝔫 c₀`, then `(v : F) - (v⁻¹ : F) ∈ 2 · 𝓞_F` (for ALL primes `p`, including `p = 2`
and ramified `p ∣ discr F`).
-/

@[expose] public section

noncomputable section

open FractionalIdeal IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum NumberField TauCeti TauCeti.GlobalNumberFields
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section TwoAdic

variable {F : Type} [Field F] [NumberField F]

/-- **Global 2-Adic Unit Congruence**: under `hsqf : PrimeToPSquarefreeProp F p 𝔫`, for any
`p`-unramified cusp `g_q` and `γ₁ = [[v, b₁], [0, v⁻¹]]`, if `β' = g_q * γ₁ * g_q⁻¹ ∈ GammaPrincipal P 1 c₀`
satisfies the two Appell–Humbert trace congruences after conjugation by all `δ ∈ Gamma P 𝔫 c₀`,
then `v - v⁻¹ ∈ 2 · 𝓞_F`. -/
theorem unit_sub_inv_mem_two_of_theta_conj [NumberField.IsTotallyReal F]
    {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (hsqf : PrimeToPSquarefreeProp F p 𝔫) {c₀ : NarrowClassGroup F}
    {e : F} (he : IsOddPolChoice (P.t c₀) p e)
    {g_q : GL (Fin 2) F} (hpu : IsPUnramCuspMat P p 𝔫 c₀ g_q)
    {v : (𝓞 F)ˣ} {γ₁ : GL (Fin 2) F}
    (hγ00 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F v)
    (hγ10 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (hγ11 : (γ₁ : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ))
    (hβ'_gp : g_q * γ₁ * g_q⁻¹ ∈ GammaPrincipal P 1 c₀)
    (hconj_tr : ∀ δ ∈ Gamma P 𝔫 c₀,
      let M := δ * (g_q * γ₁ * g_q⁻¹) * δ⁻¹
      (∀ u₀ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F),
        ∃ m : ℤ, Algebra.trace ℚ F (e * ((M : Matrix (Fin 2) (Fin 2) F) 0 1 * (M : Matrix (Fin 2) (Fin 2) F) 1 1) * u₀ ^ 2) = 2 * m) ∧
      (∀ u₁ ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F),
        ∃ m : ℤ, Algebra.trace ℚ F (e * ((M : Matrix (Fin 2) (Fin 2) F) 0 0 * (M : Matrix (Fin 2) (Fin 2) F) 1 0) * u₁ ^ 2) = 2 * m)) :
    (algebraMap (𝓞 F) F v - algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ)) ∈
      spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let β' := g_q * γ₁ * g_q⁻¹
  let a := (β' : Matrix (Fin 2) (Fin 2) F) 0 0
  let bF := (β' : Matrix (Fin 2) (Fin 2) F) 0 1
  let cF := (β' : Matrix (Fin 2) (Fin 2) F) 1 0
  let d := (β' : Matrix (Fin 2) (Fin 2) F) 1 1
  let vF := algebraMap (𝓞 F) F v; let viF := algebraMap (𝓞 F) F (v⁻¹ : (𝓞 F)ˣ)
  have hdet1 : a * d - bF * cF = 1 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul,
      Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, hγ00, hγ10, hγ11, mul_zero, sub_zero]
    exact_mod_cast Units.mul_inv v
  obtain ⟨-, ha, -, hbF, hcF, hd, -, -⟩ := (mem_GammaPrincipal_iff P 1 c₀).mp hβ'_gp
  simp only [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top, mul_one] at hbF hcF
  let 𝔟 : (FractionalIdeal (𝓞 F)⁰ F)ˣ := periodIdeal P c₀
  have h𝔟0 : (𝔟 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := 𝔟.ne_zero
  have h𝔫0 : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔫
  obtain ⟨htr_bd, htr_ac⟩ := hconj_tr 1 (one_mem _)
  simp only [one_mul, inv_one, mul_one] at htr_bd htr_ac
  -- Helper for E12(t) conjugation
  have hE12_coe (t : F) : ((E12 t * β' * (E12 t)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![a + t * cF, bF + t * (d - a) - t ^ 2 * cF; cF, d - t * cF] := by
    have hinv : (((E12 t)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, -t; 0, 1] := by
      have hd1 : ((E12 t).det : F) = 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply, E12_coe, Matrix.det_fin_two_of]; ring
      rw [inv_of_det_one hd1, E12_coe]; simp
    rw [Units.val_mul, Units.val_mul, E12_coe, hinv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, a, bF, cF, d] <;> ring
  -- Step 1: ∀ u₁ ∈ 𝔟, cF^2 * u₁^2 ∈ 2 · 1
  have hcF_sq (u₁ : F) (hu₁ : u₁ ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F)) :
      cF ^ 2 * u₁ ^ 2 ∈ spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmem1 : cF ^ 2 * u₁ ^ 2 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [← mul_pow, sq]
      have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hcF hu₁)
        (FractionalIdeal.mul_mem_mul hcF hu₁)
      rwa [inv_mul_cancel₀ h𝔟0, mul_one] at h
    refine cancel_odd_pol_two (P.t c₀) he he0 hmem1 ?_
    rw [mul_one, ← dual_periodIdeal P c₀]
    refine mem_two_mul_dual_of_trace_even h𝔟0 fun t ht ↦ ?_
    obtain ⟨m₁, hm₁⟩ := (hconj_tr (E12 t) (E12_mem_Gamma P 𝔫 c₀ ht)).2 u₁ hu₁
    obtain ⟨m₀, hm₀⟩ := htr_ac u₁ hu₁
    rw [hE12_coe t] at hm₁; dsimp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hm₁
    refine ⟨m₁ - m₀, ?_⟩
    rw [show e * (cF ^ 2 * u₁ ^ 2) * t = e * ((a + t * cF) * cF) * u₁ ^ 2 - e * (a * cF) * u₁ ^ 2 by ring,
      map_sub, hm₁, hm₀]; push_cast; ring
  -- Step 2: d^2 - 1 ∈ 2 · 1
  have hd_sq : d ^ 2 - 1 ∈ spanSingleton (𝓞 F)⁰ (2 : F) * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmem1 : d ^ 2 - 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have := FractionalIdeal.mul_mem_mul hd hd; rw [mul_one, ← sq] at this
      exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).sub_mem this (one_mem_one _)
    refine cancel_odd_pol_two (P.t c₀) he he0 hmem1 ?_
    rw [mul_one, ← dual_periodIdeal P c₀]
    refine mem_two_mul_dual_of_trace_even h𝔟0 fun t ht ↦ ?_
    obtain ⟨m₁, hm₁⟩ := (hconj_tr (E12 t) (E12_mem_Gamma P 𝔫 c₀ ht)).1 1 (one_mem_one _)
    obtain ⟨m₀, hm₀⟩ := htr_bd 1 (one_mem_one _)
    obtain ⟨m₂, hm₂⟩ := htr_ac t ht
    rw [hE12_coe t] at hm₁
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at hm₁ hm₀
    obtain ⟨m₃, hm₃⟩ := trace_mem_int_of_mem_dual (e_mul_period_le_dual P c₀ he.1 (x := bF * cF * t) <| by
      have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hbF hcF) ht
      rwa [mul_inv_cancel₀ h𝔟0, one_mul] at h)
    obtain ⟨m₄, hm₄⟩ := trace_mem_int_of_mem_dual (e_mul_period_le_dual P c₀ he.1 (x := d * cF * t ^ 2) <| by
      rw [sq]; have h := FractionalIdeal.mul_mem_mul (FractionalIdeal.mul_mem_mul hd hcF) (FractionalIdeal.mul_mem_mul ht ht)
      rwa [one_mul, ← mul_assoc, inv_mul_cancel₀ h𝔟0, one_mul] at h)
    obtain ⟨q, hq1, hq_eq⟩ := mem_singleton_mul.mp (hcF_sq t ht)
    obtain ⟨m₅, hm₅⟩ := trace_mem_int_of_mem_dual (e_mul_period_le_dual P c₀ he.1 (x := q * t) <| by
      have h := FractionalIdeal.mul_mem_mul hq1 ht; rwa [one_mul] at h)
    have htr2 (x : F) (m : ℤ) (hm : Algebra.trace ℚ F x = m) : Algebra.trace ℚ F (2 * x) = 2 * m := by
      rw [show (2 : F) * x = (2 : ℚ) • x by rw [Algebra.smul_def, map_ofNat], map_smul, smul_eq_mul, hm]
    refine ⟨m₁ - m₀ - m₂ + m₃ + m₄ - m₅, ?_⟩
    have hid : e * (d ^ 2 - 1) * t =
        e * ((bF + t * (d - a) - t ^ 2 * cF) * (d - t * cF)) - e * (bF * d) - e * (a * cF) * t ^ 2 +
          2 * (e * (bF * cF * t)) + 2 * (e * (d * cF * t ^ 2)) - 2 * (e * (q * t)) := by
      linear_combination e * t * hdet1 - e * t * hq_eq
    rw [hid, map_sub, map_add, map_add, map_sub, map_sub, hm₁, hm₀, hm₂,
      htr2 _ _ hm₃, htr2 _ _ hm₄, htr2 _ _ hm₅]; push_cast; ring
  -- Step 3: bF^2 ∈ 2 · (𝔟^2 * 𝔫⁻¹)
  have hbF_sq : bF ^ 2 ∈ spanSingleton (𝓞 F)⁰ (2 : F) *
      ((𝔟 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹) := by
    have h1le : (1 : FractionalIdeal (𝓞 F)⁰ F) ≤ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      calc (1 : FractionalIdeal (𝓞 F)⁰ F) = (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ :=
            (mul_inv_cancel₀ h𝔫0).symm
        _ ≤ 1 * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by gcongr; exact coeIdeal_le_one
        _ = _ := one_mul _
    have hmem : bF ^ 2 ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have h1 : bF ^ 2 ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 := by rw [sq, sq]; exact FractionalIdeal.mul_mem_mul hbF hbF
      have h2 := FractionalIdeal.mul_mem_mul h1 (h1le (one_mem_one _)); rwa [mul_one] at h2
    refine cancel_odd_pol_two (P.t c₀) he he0 hmem ?_
    rw [← dual_inv_period_mul P c₀ 𝔫]
    refine mem_two_mul_dual_of_trace_even (mul_ne_zero (inv_ne_zero h𝔟0) h𝔫0) fun s hs ↦ ?_
    obtain ⟨m₁, hm₁⟩ := (hconj_tr (E21F s) (E21F_mem_Gamma P 𝔫 c₀ hs)).1 1 (one_mem_one _)
    obtain ⟨m₀, hm₀⟩ := htr_bd 1 (one_mem_one _)
    have hE21_coe : ((E21F s * β' * (E21F s)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        !![a - s * bF, bF; cF + s * (a - d) - s ^ 2 * bF, d + s * bF] := by
      have hd1 : ((E21F s).det : F) = 1 := by
        rw [Matrix.GeneralLinearGroup.val_det_apply]; change (!![(1 : F), 0; s, 1]).det = 1
        rw [Matrix.det_fin_two_of]; ring
      have hinv : (((E21F s)⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![1, 0; -s, 1] := by
        rw [inv_of_det_one hd1]; simp [E21F]
      rw [Units.val_mul, Units.val_mul, hinv]
      change (!![(1 : F), 0; s, 1] : Matrix (Fin 2) (Fin 2) F) * (β' : Matrix (Fin 2) (Fin 2) F) * !![1, 0; -s, 1] = _
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, a, bF, cF, d] <;> ring
    rw [hE21_coe] at hm₁
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one] at hm₁ hm₀
    refine ⟨m₁ - m₀, ?_⟩
    rw [show e * bF ^ 2 * s = e * (bF * (d + s * bF)) - e * (bF * d) by ring, map_sub, hm₁, hm₀]
    push_cast; ring
  -- Step 4: check `𝔮.valuation F (vF - viF) ≤ 𝔮.valuation F 2` at every prime `𝔮`
  obtain ⟨htrace, hquad_id⟩ := upper_conj_identities g_q γ₁ hγ10
  rw [hγ00, hγ11] at htrace hquad_id
  change a + d = vF + viF at htrace
  have hval_all (𝔮 : HeightOneSpectrum (𝓞 F)) : 𝔮.valuation F (vF - viF) ≤ 𝔮.valuation F (2 : F) := by
    have hv_le : 𝔮.valuation F vF ≤ 1 := 𝔮.valuation_le_one v
    have hvi_le : 𝔮.valuation F viF ≤ 1 := 𝔮.valuation_le_one (v⁻¹ : (𝓞 F)ˣ)
    have h2_le : 𝔮.valuation F (2 : F) ≤ 1 := by simpa only [map_ofNat] using 𝔮.valuation_le_one (2 : 𝓞 F)
    by_cases h𝔮2 : (2 : 𝓞 F) ∈ 𝔮.asIdeal
    · have h2_lt : 𝔮.valuation F (2 : F) < 1 := by
        simpa only [map_ofNat] using (𝔮.valuation_lt_one_iff_mem (2 : 𝓞 F)).mpr h𝔮2
      have hd_le : 𝔮.valuation F d ≤ 1 := by
        simpa only [FractionalIdeal.count_one, neg_zero, WithZero.exp_zero] using
          valuation_le_of_mem_fracIdeal one_ne_zero hd 𝔮
      have hd2_le : 𝔮.valuation F (d ^ 2 - 1) ≤ 𝔮.valuation F (2 : F) := by
        simpa only [FractionalIdeal.count_one, neg_zero, WithZero.exp_zero, mul_one] using
          valuation_le_of_mem_span_two_mul one_ne_zero hd_sq 𝔮
      have hd_eq1 : 𝔮.valuation F d = 1 := by
        have hd2_eq1 : 𝔮.valuation F (d ^ 2) = 1 := by
          rw [show d ^ 2 = 1 + (d ^ 2 - 1) by ring,
            (𝔮.valuation F).map_add_eq_of_lt_left (by rw [map_one]; exact lt_of_le_of_lt hd2_le h2_lt),
            map_one]
        rw [map_pow] at hd2_eq1
        refine le_antisymm hd_le (not_lt.mp fun hlt ↦ ?_)
        have hsq_lt : 𝔮.valuation F d ^ 2 < 1 := by
          rw [sq]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hd_le) hlt
        exact hsq_lt.ne hd2_eq1
      let cb : ℤ := FractionalIdeal.count (K := F) 𝔮 𝔟
      let m : ℕ := (narrowRayModulus 𝔫).exponent 𝔮
      have hbF2_le : 𝔮.valuation F (bF ^ 2) ≤ 𝔮.valuation F (2 : F) * WithZero.exp (-2 * cb + m) := by
        have h := valuation_le_of_mem_span_two_mul
          (mul_ne_zero (pow_ne_zero 2 h𝔟0) (inv_ne_zero h𝔫0)) hbF_sq 𝔮
        rw [FractionalIdeal.count_mul (K := F) (v := 𝔮) (pow_ne_zero 2 h𝔟0) (inv_ne_zero h𝔫0),
          pow_two (𝔟 : FractionalIdeal (𝓞 F)⁰ F),
          FractionalIdeal.count_mul (K := F) (v := 𝔮) h𝔟0 h𝔟0,
          FractionalIdeal.count_inv (K := F) (v := 𝔮), count_coeIdeal_eq_exponent] at h
        change 𝔮.valuation F (bF ^ 2) ≤ 𝔮.valuation F (2 : F) * WithZero.exp (-(cb + cb + -(m : ℤ))) at h
        rwa [show -(cb + cb + -(m : ℤ)) = -2 * cb + m by omega] at h
      by_cases hm1 : m ≤ 1
      · obtain ⟨u₁, hu₁, hu₁_v⟩ := exists_mem_valuation_eq_count 𝔟 𝔮
        have hcu : 𝔮.valuation F (cF ^ 2 * u₁ ^ 2) ≤ 𝔮.valuation F (2 : F) := by
          simpa only [FractionalIdeal.count_one, neg_zero, WithZero.exp_zero, mul_one] using
            valuation_le_of_mem_span_two_mul one_ne_zero (hcF_sq u₁ hu₁) 𝔮
        have hcF2_le : 𝔮.valuation F (cF ^ 2) ≤ 𝔮.valuation F (2 : F) * WithZero.exp (2 * cb) := by
          rw [map_mul, map_pow _ u₁, hu₁_v, ← WithZero.exp_nsmul] at hcu
          have h := mul_le_mul_of_nonneg_right hcu (zero_le (a := WithZero.exp (2 * cb)))
          rwa [mul_assoc, ← WithZero.exp_add, show 2 • (-cb) + 2 * cb = 0 by rw [two_nsmul]; omega,
            WithZero.exp_zero, mul_one] at h
        have hbc_le : 𝔮.valuation F (bF * cF) ≤ 𝔮.valuation F (2 : F) := by
          by_cases hbc0 : bF * cF = 0
          · simp [hbc0]
          · have h20 : 𝔮.valuation F (2 : F) ≠ 0 := (_root_.map_ne_zero _).mpr two_ne_zero
            have hbc_v0 : 𝔮.valuation F (bF * cF) ≠ 0 := (_root_.map_ne_zero _).mpr hbc0
            have hsq : 𝔮.valuation F ((bF * cF) ^ 2) ≤
                𝔮.valuation F (2 : F) ^ 2 * WithZero.exp (m : ℤ) := by
              rw [mul_pow, map_mul]
              calc 𝔮.valuation F (bF ^ 2) * 𝔮.valuation F (cF ^ 2)
                  ≤ (𝔮.valuation F (2 : F) * WithZero.exp (-2 * cb + m)) *
                      (𝔮.valuation F (2 : F) * WithZero.exp (2 * cb)) :=
                    mul_le_mul' hbF2_le hcF2_le
                _ = 𝔮.valuation F (2 : F) ^ 2 * (WithZero.exp (-2 * cb + m) * WithZero.exp (2 * cb)) := by
                    rw [sq, mul_mul_mul_comm]
                _ = _ := by rw [← WithZero.exp_add]; congr 2; omega
            rw [map_pow, ← WithZero.exp_log hbc_v0, ← WithZero.exp_log h20,
              ← WithZero.exp_nsmul, ← WithZero.exp_nsmul, ← WithZero.exp_add,
              WithZero.exp_le_exp, two_nsmul, two_nsmul] at hsq
            rw [← WithZero.exp_log hbc_v0, ← WithZero.exp_log h20, WithZero.exp_le_exp]; omega
        have had_le : 𝔮.valuation F (a - d) ≤ 𝔮.valuation F (2 : F) := by
          have hmul : 𝔮.valuation F (d * (a - d)) ≤ 𝔮.valuation F (2 : F) := by
            rw [show d * (a - d) = bF * cF - (d ^ 2 - 1) by linear_combination hdet1]
            exact (𝔮.valuation F).map_sub_le hbc_le hd2_le
          rwa [map_mul, hd_eq1, one_mul] at hmul
        rw [show vF - viF = (a - d) + 2 * (d - viF) by linear_combination -htrace]
        refine (𝔮.valuation F).map_add_le had_le ?_
        rw [map_mul]
        exact mul_le_of_le_one_right zero_le ((𝔮.valuation F).map_sub_le hd_le hvi_le)
      · have hm2 : 2 ≤ m := by omega
        have h𝔮p : (p : 𝓞 F) ∈ 𝔮.asIdeal := by by_contra hnp; exact hm1 (hsqf 𝔮 hnp)
        have hcntP : FractionalIdeal.count (K := F) 𝔮 ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) = m := by
          rw [count_coeIdeal_eq_exponent, count_pPartIdeal_of_mem 𝔫 h𝔮p]
        obtain ⟨hbg, -, hgd⟩ := isPUnramCuspMat_ratios hpu
        let α := (g_q : Matrix (Fin 2) (Fin 2) F) 0 0
        let β₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 0 1
        let g₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 1 0
        let δ₀ := (g_q : Matrix (Fin 2) (Fin 2) F) 1 1
        let Δ := (g_q.det : F)
        have hΔ_ne : Δ ≠ 0 := g_q.det.ne_zero
        have hΔ_eq : α * δ₀ - β₀ * g₀ = Δ := by
          rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply g_q).symm
        have hexp_m_lt : WithZero.exp (-(m : ℤ)) < 1 := by
          rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
        have hbg_le : 𝔮.valuation F (β₀ * g₀ / Δ) ≤ WithZero.exp (-(m : ℤ)) := by
          simpa only [hcntP] using
            valuation_le_of_mem_fracIdeal (coeIdeal_nz_ne_zero (pPartIdeal p 𝔫)) hbg 𝔮
        have hαδ_eq1 : 𝔮.valuation F (α * δ₀ / Δ) = 1 := by
          have hid : α * δ₀ / Δ = 1 + β₀ * g₀ / Δ := by
            field_simp [hΔ_ne]; linear_combination hΔ_eq
          rw [hid, (𝔮.valuation F).map_add_eq_of_lt_left
            (by rw [map_one]; exact lt_of_le_of_lt hbg_le hexp_m_lt), map_one]
        have hαδ_ne : α * δ₀ / Δ ≠ 0 := fun h0 ↦ by simp [h0] at hαδ_eq1
        have hα_ne : α ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [← div_eq_mul_inv]))
        have hδ_ne : δ₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (by rwa [← div_eq_mul_inv]))
        have hgd_le : 𝔮.valuation F (g₀ * δ₀ / Δ) ≤ WithZero.exp (cb - m) := by
          have h := valuation_le_of_mem_fracIdeal
            (mul_ne_zero (inv_ne_zero h𝔟0) (coeIdeal_nz_ne_zero (pPartIdeal p 𝔫))) hgd 𝔮
          rw [FractionalIdeal.count_mul (K := F) (v := 𝔮) (inv_ne_zero h𝔟0)
              (coeIdeal_nz_ne_zero (pPartIdeal p 𝔫)),
            FractionalIdeal.count_inv (K := F) (v := 𝔮), hcntP] at h
          change 𝔮.valuation F (g₀ * δ₀ / Δ) ≤ WithZero.exp (-(-cb + (m : ℤ))) at h
          rwa [show -(-cb + (m : ℤ)) = cb - m by omega] at h
        have hgα_le : 𝔮.valuation F (g₀ / α) ≤ WithZero.exp (cb - m) := by
          have hid : g₀ / α = (g₀ * δ₀ / Δ) / (α * δ₀ / Δ) := by field_simp [hα_ne, hδ_ne, hΔ_ne]
          rwa [hid, map_div₀, hαδ_eq1, _root_.div_one]
        have hbF_le : 𝔮.valuation F bF ≤ WithZero.exp (-cb) :=
          valuation_le_of_mem_fracIdeal h𝔟0 hbF 𝔮
        have hcoeff_eq1 : 𝔮.valuation F (d - (g₀ / α) * bF) = 1 := by
          have hlt : 𝔮.valuation F ((g₀ / α) * bF) < 𝔮.valuation F d := by
            rw [hd_eq1, map_mul]
            exact lt_of_le_of_lt ((mul_le_mul' hgα_le hbF_le).trans_eq
              (by rw [← WithZero.exp_add]; congr 1; omega)) hexp_m_lt
          rw [(𝔮.valuation F).map_sub_eq_of_lt_left hlt, hd_eq1]
        have hkey : (d - (g₀ / α) * bF) * (vF - viF) =
            -((g₀ / α) ^ 2 * bF ^ 2) - (d ^ 2 - 1) + 2 * (d * (d - viF)) := by
          have hc_id : cF + (g₀ / α) ^ 2 * bF = (g₀ / α) * (vF - viF) := by
            field_simp [hα_ne]; linear_combination hquad_id
          linear_combination bF * hc_id + hdet1 - d * htrace
        have hrhs : 𝔮.valuation F ((d - (g₀ / α) * bF) * (vF - viF)) ≤ 𝔮.valuation F (2 : F) := by
          rw [hkey]
          refine (𝔮.valuation F).map_add_le ((𝔮.valuation F).map_sub_le ?_ hd2_le) ?_
          · rw [(𝔮.valuation F).map_neg, map_mul, map_pow]
            calc (𝔮.valuation F (g₀ / α)) ^ 2 * 𝔮.valuation F (bF ^ 2)
                ≤ (WithZero.exp (cb - m)) ^ 2 * (𝔮.valuation F (2 : F) * WithZero.exp (-2 * cb + m)) :=
                  mul_le_mul' (pow_le_pow_left' hgα_le 2) hbF2_le
              _ = 𝔮.valuation F (2 : F) * ((WithZero.exp (cb - m)) ^ 2 * WithZero.exp (-2 * cb + m)) :=
                  mul_left_comm _ _ _
              _ = 𝔮.valuation F (2 : F) * WithZero.exp (-(m : ℤ)) := by
                  rw [← WithZero.exp_nsmul, ← WithZero.exp_add, two_nsmul]; congr 2; omega
              _ ≤ 𝔮.valuation F (2 : F) := mul_le_of_le_one_right zero_le hexp_m_lt.le
          · rw [map_mul, map_mul]
            exact mul_le_of_le_one_right zero_le
              (mul_le_one' hd_le ((𝔮.valuation F).map_sub_le hd_le hvi_le))
        rwa [map_mul, hcoeff_eq1, one_mul] at hrhs
    · have h2_eq1 : 𝔮.valuation F (2 : F) = 1 :=
        le_antisymm h2_le (not_lt.mp fun hlt ↦ h𝔮2
          ((𝔮.valuation_lt_one_iff_mem (2 : 𝓞 F)).mp (by simpa only [map_ofNat] using hlt)))
      rw [h2_eq1]; exact (𝔮.valuation F).map_sub_le hv_le hvi_le
  refine mem_singleton_mul.mpr ⟨(vF - viF) / 2, ?_, by ring⟩
  rw [show (1 : FractionalIdeal (𝓞 F)⁰ F) = ((1 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) from rfl,
    mem_fracIdeal_iff_forall_valuation_le]
  intro 𝔮
  rw [Units.val_one, FractionalIdeal.count_one, neg_zero, WithZero.exp_zero, map_div₀]
  exact div_le_one_of_le₀ (hval_all 𝔮) zero_le

end TwoAdic

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
