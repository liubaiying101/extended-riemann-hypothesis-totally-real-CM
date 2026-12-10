module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
import Mathlib.Tactic.TypeStar

/-!
# Sturm-Type Dimension Bounds for Principal Congruence Subgroups `Γ_𝒫(m)`

Combines `SturmPrincipalCover` and `SturmPrincipalEmbedding` to derive the explicit dimension
growth bounds `dim_ℂ M_N(K(𝔪)) ≤ C · (N log N)^g`, `dim_ℂ M_N^{hol}(Γ_𝒫(𝔪), ℂ) ≤ C · (N log N)^g`,
and `dim_ℂ M_N^{hol}(Γ_𝒫(𝔪), ℂ) = o(N^{g+1})`.
-/

@[expose] public section

noncomputable section

open Asymptotics Complex Filter IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Compactification

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Explicit dimension bound `dim_ℂ M_N(K(𝔪)) ≤ C · (N log N)^g` for all `N ≥ 2`. -/
theorem finrank_modularForms_principal_le_mul_log (𝔪 : (Ideal (𝓞 F))⁰) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (Module.finrank ℂ (ModularForms (F := F) (N : ℤ) (KPrincipal 𝔪)) : ℝ) ≤
        C * ((N : ℝ) * Real.log N) ^ Fintype.card (InfinitePlace F) := by
  classical
  let P : PolarizationData F := Classical.arbitrary (PolarizationData F)
  obtain ⟨H, C₁, hC₁, hvan⟩ := exists_vanishing_trace_bound_principal_explicit P 𝔪
  choose C₂ hC₂_pos hC₂ using fun h : H ↦
    card_dual_pos_trace_le_bound (cuspPeriodIdealPrincipal 𝔪 h.1)
  let g : ℕ := Fintype.card (InfinitePlace F)
  let K : ℝ := C₁ + (2 * Real.log 2)⁻¹
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hK : 0 < K := add_pos hC₁ (inv_pos.mpr (mul_pos two_pos hlog2))
  let C : ℝ := 1 + (∑ h : H, C₂ h) * K ^ g
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ h : H, C₂ h := Finset.sum_nonneg fun h _ ↦ (hC₂_pos h).le
    positivity
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlogN : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log zero_lt_two hN2
  have hNlog_lb : 2 * Real.log 2 ≤ (N : ℝ) * Real.log N :=
    mul_le_mul hN2 hlogN hlog2.le (by positivity)
  let B : ℝ := C₁ * (N : ℝ) * Real.log N
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC₁.le (Nat.cast_nonneg N)) (hlog2.le.trans hlogN)
  let Fs : H → Finset F := fun h ↦
    (finite_dual_pos_trace_le (cuspPeriodIdealPrincipal 𝔪 h.1) B).toFinset
  let ev : ModularForms (F := F) (N : ℤ) (KPrincipal 𝔪) →ₗ[ℂ] ((Σ h : H, Fs h) → ℂ) :=
    { toFun := fun f idx ↦
        fourierCoeff (cuspPeriodIdealPrincipal 𝔪 idx.1.1) (fun z ↦ f.1 z idx.1.1) idx.2.1
      map_add' := fun f g ↦ funext fun idx ↦
        fourierCoeff_add (cuspPeriodIdealPrincipal 𝔪 idx.1.1) (f.2.1.2 idx.1.1)
          (g.2.1.2 idx.1.1) idx.2.1
      map_smul' := fun c f ↦ funext fun idx ↦
        fourierCoeff_smul (cuspPeriodIdealPrincipal 𝔪 idx.1.1) c (fun z ↦ f.1 z idx.1.1)
          idx.2.1 }
  have hev : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    apply Subtype.ext
    refine hvan N hN f.1 f.2 fun h hh b hb hpos htr ↦ ?_
    have hbFs : b ∈ Fs ⟨h, hh⟩ := (Set.Finite.mem_toFinset _).mpr ⟨hb, hpos, htr⟩
    exact congr_fun hf ⟨⟨h, hh⟩, ⟨b, hbFs⟩⟩
  have hfin : (Module.finrank ℂ (ModularForms (F := F) (N : ℤ) (KPrincipal 𝔪)) : ℝ) ≤
      ∑ h : H, ((Fs h).card : ℝ) := by
    have h1 := LinearMap.finrank_le_finrank_of_injective hev
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sigma] at h1
    simp only [Fintype.card_coe] at h1
    exact_mod_cast h1
  have hB1 : B + 1 ≤ K * ((N : ℝ) * Real.log N) := by
    have hinv : 1 ≤ (2 * Real.log 2)⁻¹ * ((N : ℝ) * Real.log N) := by
      rw [← div_eq_inv_mul, le_div_iff₀ (mul_pos two_pos hlog2), one_mul]
      exact hNlog_lb
    calc B + 1 = C₁ * ((N : ℝ) * Real.log N) + 1 := by simp only [B, mul_assoc]
      _ ≤ C₁ * ((N : ℝ) * Real.log N) + (2 * Real.log 2)⁻¹ * ((N : ℝ) * Real.log N) := by gcongr
      _ = K * ((N : ℝ) * Real.log N) := by simp only [K, add_mul]
  calc (Module.finrank ℂ (ModularForms (F := F) (N : ℤ) (KPrincipal 𝔪)) : ℝ)
      ≤ ∑ h : H, ((Fs h).card : ℝ) := hfin
    _ ≤ ∑ h : H, C₂ h * (B + 1) ^ g := Finset.sum_le_sum fun h _ ↦ hC₂ h B hB
    _ = (∑ h : H, C₂ h) * (B + 1) ^ g := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ h : H, C₂ h) * (K * ((N : ℝ) * Real.log N)) ^ g := by
      gcongr
      exact Finset.sum_nonneg fun h _ ↦ (hC₂_pos h).le
    _ = ((∑ h : H, C₂ h) * K ^ g) * ((N : ℝ) * Real.log N) ^ g := by rw [mul_pow, mul_assoc]
    _ ≤ C * ((N : ℝ) * Real.log N) ^ g := by
      gcongr
      exact le_add_of_nonneg_left zero_le_one

/-- Explicit dimension bound `dim_ℂ M_N^{hol}(Γ_𝒫(𝔪), ℂ) ≤ C · (N log N)^g` for all `N ≥ 2`. -/
theorem finrank_classicalPrincipalForms_le_mul_log (P : PolarizationData F)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (Module.finrank ℂ (ClassicalPrincipalForms P (N : ℤ) 𝔪 c) : ℝ) ≤
        C * ((N : ℝ) * Real.log N) ^ Fintype.card (InfinitePlace F) := by
  obtain ⟨C, hC, hbd⟩ := finrank_modularForms_principal_le_mul_log (F := F) 𝔪
  refine ⟨C, hC, fun N hN ↦ ?_⟩
  obtain ⟨T, hT⟩ := exists_injective_classicalPrincipalForms_to_modularForms P (N : ℤ) 𝔪 c
  have : FiniteDimensional ℂ (ModularForms (F := F) (N : ℤ) (KPrincipal 𝔪)) :=
    finiteDimensional_modularForms_principal (N : ℤ) 𝔪
  exact (Nat.cast_le.mpr (LinearMap.finrank_le_finrank_of_injective hT)).trans (hbd N hN)

/-- **`Audit A Gap 1` item 3:** `dim_ℂ M_N^{hol}(Γ_𝒫(𝔪), ℂ) = o(N^{g+1})` as `N → ∞`. -/
theorem finrank_classicalPrincipalForms_isLittleO (P : PolarizationData F)
    (𝔪 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) :
    (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalPrincipalForms P (N : ℤ) 𝔪 c) : ℝ)) =o[atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (Fintype.card (InfinitePlace F) + 1) := by
  let g : ℕ := Fintype.card (InfinitePlace F)
  obtain ⟨C, _, hbd⟩ := finrank_classicalPrincipalForms_le_mul_log P 𝔪 c
  have hO : (fun N : ℕ ↦ (Module.finrank ℂ (ClassicalPrincipalForms P (N : ℤ) 𝔪 c) : ℝ)) =O[atTop]
      fun N : ℕ ↦ ((N : ℝ) * Real.log N) ^ g := by
    refine IsBigO.of_bound C (eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlog : 0 ≤ Real.log (N : ℝ) := (Real.log_pos (by linarith)).le
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg N) hlog) g)]
    exact hbd N hN
  have ho_real : (fun x : ℝ ↦ (x * Real.log x) ^ g) =o[atTop] fun x : ℝ ↦ x ^ (g + 1) := by
    rcases Nat.eq_zero_or_pos g with hg0 | hg
    · simpa [hg0] using (isLittleO_const_id_atTop (1 : ℝ))
    · have h1 : Real.log =o[atTop] fun x : ℝ ↦ x ^ (1 / (g : ℝ)) :=
        isLittleO_log_rpow_atTop (by positivity)
      have hpow : (fun x : ℝ ↦ (Real.log x) ^ g) =o[atTop] fun x : ℝ ↦ (x ^ (1 / (g : ℝ))) ^ g :=
        h1.pow hg
      have heq : (fun x : ℝ ↦ (x ^ (1 / (g : ℝ))) ^ g) =ᶠ[atTop] fun x : ℝ ↦ x := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel (Nat.cast_ne_zero.mpr hg.ne'),
          Real.rpow_one]
      have hlog_id : (fun x : ℝ ↦ (Real.log x) ^ g) =o[atTop] fun x : ℝ ↦ x :=
        hpow.congr' EventuallyEq.rfl heq
      have hmul := (isBigO_refl (fun x : ℝ ↦ x ^ g) atTop).mul_isLittleO hlog_id
      simpa [mul_pow, pow_succ] using hmul
  exact hO.trans_isLittleO (ho_real.comp_tendsto tendsto_natCast_atTop_atTop)

end Lib.HilbertModularForms.Geometry.Compactification
