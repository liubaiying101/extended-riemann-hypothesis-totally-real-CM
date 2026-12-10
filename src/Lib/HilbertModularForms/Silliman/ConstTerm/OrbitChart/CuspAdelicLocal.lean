module

public import Lib.HilbertModularForms.Eisenstein.Analytic.PartialSeriesCore
public import Lib.HilbertModularForms.Interface.CuspLabels
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.CuspAdelicSL2
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Local Place Solver for Row-Congruent Cusps (`CuspAdelicLocal`)
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsLocalRing NumberField
open Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section CuspAdelicLocal


variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- Global Bezout relation for `cuspB P ⟨g, hg, c₀⟩`. -/
lemma exists_bezout_cuspB {P : PolarizationData F} {c₀ : NarrowClassGroup F}
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    ∃ r₁ r₂ : F, r₁ ∈ ((cuspB P ⟨g, hg, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ∧
      r₂ ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) *
        ((cuspB P ⟨g, hg, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) ∧
      r₁ * (g : Matrix (Fin 2) (Fin 2) F) 0 0 + r₂ * (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
  let 𝔟 := cuspB P ⟨g, hg, c₀⟩
  have h1 : (1 : F) ∈ (𝔟 : FractionalIdeal (𝓞 F)⁰ F) * ((𝔟⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; exact FractionalIdeal.one_mem_one _
  have h1' : (1 : F) ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 0 0) +
      FractionalIdeal.spanSingleton (𝓞 F)⁰ ((g : Matrix (Fin 2) (Fin 2) F) 1 0) *
        (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F)) *
      ((𝔟⁻¹ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [← FractionalIdeal.sup_eq_add]; exact h1
  rw [add_mul, ← FractionalIdeal.sup_eq_add] at h1'
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp h1'
  have hmul_s (a : F) (J : FractionalIdeal (𝓞 F)⁰ F) {w : F}
      (hw : w ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ a * J) : ∃ r ∈ J, r * a = w := by
    by_cases ha : a = 0
    · subst ha; simp only [map_zero, zero_mul, FractionalIdeal.mem_zero_iff] at hw
      exact ⟨0, J.zero_mem, by simp [hw]⟩
    · refine ⟨w * a⁻¹, ?_, inv_mul_cancel_right₀ ha w⟩
      have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ a⁻¹ *
          (FractionalIdeal.spanSingleton (𝓞 F)⁰ a * J) ≤ J := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
      rw [mul_comm w a⁻¹]
      exact hle (FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hw)
  obtain ⟨r₁, hr₁, hr₁u⟩ := hmul_s _ _ hu
  rw [mul_assoc] at hv
  obtain ⟨r₂, hr₂, hr₂v⟩ := hmul_s _ _ hv
  exact ⟨r₁, r₂, hr₁, hr₂, by rw [hr₁u, hr₂v, huv]⟩

omit [NumberField.IsTotallyReal F] in
/-- Local place solver: at every finite place `v`, finds `s_v ∈ v.adicCompletion F` placing
`g₁ * [[lam⁻¹, s_v], [0, lam Δ₂ / Δ₁]] * g₂⁻¹` into the local congruence subgroup at `v`. -/
theorem exists_local_s_of_row_congr {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} {g₁ g₂ : GL (Fin 2) F} (hg₁ : g₁ ∈ GL2Plus F) (hg₂ : g₂ ∈ GL2Plus F)
    {lam : F} (hlam0 : lam ≠ 0)
    (hb_eq : FractionalIdeal.spanSingleton (𝓞 F)⁰ lam * (cuspB P ⟨g₂, hg₂, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) =
      (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F))
    (hrow : inCosetPair ((periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩)
        (-(g₁ : Matrix (Fin 2) (Fin 2) F) 1 0) ((g₁ : Matrix (Fin 2) (Fin 2) F) 0 0)
        (lam * -(g₂ : Matrix (Fin 2) (Fin 2) F) 1 0, lam * (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0))
    {t_b t_n : 𝔸ᶠ[𝓞 F, F]ˣ}
    (ht_b : toFractionalIdeal t_b = cuspB P ⟨g₁, hg₁, c₀⟩)
    (ht_n : toFractionalIdeal t_n = FractionalIdeal.mk0 F 𝔫)
    (v : HeightOneSpectrum (𝓞 F)) :
    let t : F := lam * (g₂.det : F) / (g₁.det : F)
    let A₀ : Matrix (Fin 2) (Fin 2) F :=
      (g₁ : Matrix (Fin 2) (Fin 2) F) * !![lam⁻¹, 0; 0, t] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    let R : Matrix (Fin 2) (Fin 2) F :=
      (g₁ : Matrix (Fin 2) (Fin 2) F) * !![0, 1; 0, 0] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
    let t_p : 𝔸ᶠ[𝓞 F, F]ˣ := P.ϖ c₀
    ∃ s_v : v.adicCompletion F,
      let Av : Matrix (Fin 2) (Fin 2) (v.adicCompletion F) :=
        A₀.map (algebraMap F (v.adicCompletion F)) + s_v • R.map (algebraMap F (v.adicCompletion F))
      Av 0 0 ∈ v.adicCompletionIntegers F ∧
      (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * Av 0 1 ∈ v.adicCompletionIntegers F ∧
      (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * Av 1 0 ∈ v.adicCompletionIntegers F ∧
      (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * (Av 1 1 - 1) ∈ v.adicCompletionIntegers F := by
  let x₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0; let β₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1
  let y₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0; let δ₁ := (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1
  let x₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 0 0; let β₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 0 1
  let y₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 1 0; let δ₂ := (g₂ : Matrix (Fin 2) (Fin 2) F) 1 1
  let Δ₁ : F := (g₁.det : F); let Δ₂ : F := (g₂.det : F)
  have hΔ₁ : Δ₁ ≠ 0 := g₁.det.ne_zero; have hΔ₂ : Δ₂ ≠ 0 := g₂.det.ne_zero
  let t : F := lam * Δ₂ / Δ₁
  have ht0 : t ≠ 0 := div_ne_zero (mul_ne_zero hlam0 hΔ₂) hΔ₁
  let A₀ : Matrix (Fin 2) (Fin 2) F :=
    (g₁ : Matrix (Fin 2) (Fin 2) F) * !![lam⁻¹, 0; 0, t] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let R : Matrix (Fin 2) (Fin 2) F :=
    (g₁ : Matrix (Fin 2) (Fin 2) F) * !![0, 1; 0, 0] * ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)
  let t_p : 𝔸ᶠ[𝓞 F, F]ˣ := P.ϖ c₀
  have ht_p : toFractionalIdeal t_p = periodIdeal P c₀ := P.toFractionalIdeal_ϖ c₀
  obtain ⟨r₁, r₂, hr₁, hr₂, hbez₁⟩ := exists_bezout_cuspB hg₁
  obtain ⟨r₁', r₂', hr₁', hr₂', hbez₂⟩ := exists_bezout_cuspB hg₂
  let Kv := v.adicCompletion F
  let Ov := v.adicCompletionIntegers F
  let ι : F →+* Kv := algebraMap F Kv
  let pv : Kv := (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  let pv_inv : Kv := (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  let bv : Kv := (t_b : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  let bv_inv : Kv := (t_b⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  let nv : Kv := (t_n : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  let nv_inv : Kv := (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v
  have hpv : pv * pv_inv = 1 :=
    congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (show (t_p : 𝔸ᶠ[𝓞 F, F]ˣ).1 * (t_p⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hbv : bv * bv_inv = 1 :=
    congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (show (t_b : 𝔸ᶠ[𝓞 F, F]ˣ).1 * (t_b⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hnv : nv * nv_inv = 1 :=
    congrArg (fun a : 𝔸ᶠ[𝓞 F, F] ↦ a v) (show (t_n : 𝔸ᶠ[𝓞 F, F]ˣ).1 * (t_n⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 = 1 by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
  have hpv0 : pv ≠ 0 := left_ne_zero_of_mul_eq_one hpv
  have hbv0 : bv ≠ 0 := left_ne_zero_of_mul_eq_one hbv
  have hnv_int : nv ∈ Ov := by
    have : (t_n : 𝔸ᶠ[𝓞 F, F]ˣ).1 ∈ integralAdeles (𝓞 F) F := by
      rw [← toFractionalIdeal_le_one_iff, ht_n]; exact FractionalIdeal.coeIdeal_le_one
    exact mem_integralAdeles.mp this v
  have hmem_v {I : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : toFractionalIdeal u = I)
      {z : F} (hz : z ∈ (I : FractionalIdeal (𝓞 F)⁰ F)) : (u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * ι z ∈ Ov := by
    have h1 : algebraMap F 𝔸ᶠ[𝓞 F, F] z ∈ finiteAdelicIdeal I :=
      (algebraMap_mem_finiteAdelicIdeal_iff I z).mpr hz
    exact mem_integralAdeles.mp ((mem_finiteAdelicIdeal_iff u hu).mp h1) v
  -- Show `α, β, α', β' ∈ Ov`.
  have hy1_mem : -y₁ ∈ (((periodIdeal P c₀)⁻¹ * cuspB P ⟨g₁, hg₁, c₀⟩ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
    have hle : FractionalIdeal.spanSingleton (𝓞 F)⁰ y₁ * (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) ≤
        (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) := le_sup_right
    have hle' : FractionalIdeal.spanSingleton (𝓞 F)⁰ y₁ ≤
        (((periodIdeal P c₀)⁻¹ * cuspB P ⟨g₁, hg₁, c₀⟩ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : FractionalIdeal (𝓞 F)⁰ F) := by
      have hm := mul_le_mul_of_nonneg_left hle (FractionalIdeal.zero_le ((periodIdeal P c₀)⁻¹ : FractionalIdeal (𝓞 F)⁰ F))
      rw [mul_left_comm, inv_mul_cancel₀ (Units.ne_zero (periodIdeal P c₀)), mul_one] at hm
      simpa only [Units.val_mul, Units.val_inv_eq_inv_val] using hm
    exact Submodule.neg_mem _ (hle' (FractionalIdeal.mem_spanSingleton_self _ y₁))
  have hx1_mem : x₁ ∈ (cuspB P ⟨g₁, hg₁, c₀⟩ : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_left : FractionalIdeal.spanSingleton (𝓞 F)⁰ x₁ ≤ _) (FractionalIdeal.mem_spanSingleton_self _ x₁)
  have hα_mem : pv * bv_inv * ι (-y₁) ∈ Ov := by
    have htpb : toFractionalIdeal (t_p⁻¹ * t_b) = (periodIdeal P c₀)⁻¹ * cuspB P ⟨g₁, hg₁, c₀⟩ := by
      rw [map_mul, map_inv, ht_p, ht_b]
    have h := hmem_v htpb hy1_mem
    have hinv : ((t_p⁻¹ * t_b)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v = pv * bv_inv := by
      rw [mul_inv_rev, inv_inv, mul_comm]; rfl
    rwa [hinv] at h
  have hβ_mem : bv_inv * ι x₁ ∈ Ov := hmem_v ht_b hx1_mem
  have hα_sub : nv_inv * (pv * bv_inv * ι (lam * -y₂) - pv * bv_inv * ι (-y₁)) ∈ Ov := by
    have htid : toFractionalIdeal (t_p⁻¹ * t_n * t_b) =
        (periodIdeal P c₀)⁻¹ * FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩ := by
      rw [map_mul, map_mul, map_inv, ht_p, ht_n, ht_b]
    have h := hmem_v htid hrow.1
    have hinv : ((t_p⁻¹ * t_n * t_b)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * ι (lam * -y₂ - -y₁) =
        nv_inv * (pv * bv_inv * ι (lam * -y₂) - pv * bv_inv * ι (-y₁)) := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, map_sub]
      change bv_inv * (nv_inv * pv) * _ = _; ring
    rwa [hinv] at h
  have hβ_sub : nv_inv * (bv_inv * ι (lam * x₂) - bv_inv * ι x₁) ∈ Ov := by
    have htid : toFractionalIdeal (t_n * t_b) = FractionalIdeal.mk0 F 𝔫 * cuspB P ⟨g₁, hg₁, c₀⟩ := by
      rw [map_mul, ht_n, ht_b]
    have h := hmem_v htid hrow.2
    have hinv : ((t_n * t_b)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v * ι (lam * x₂ - x₁) =
        nv_inv * (bv_inv * ι (lam * x₂) - bv_inv * ι x₁) := by
      rw [mul_inv_rev, map_sub]; change bv_inv * nv_inv * _ = _; ring
    rwa [hinv] at h
  have hα'_mem : pv * bv_inv * ι (lam * -y₂) ∈ Ov := by
    have h := Ov.toSubring.add_mem (Ov.toSubring.mul_mem hnv_int hα_sub) hα_mem
    rwa [← mul_assoc, hnv, one_mul, sub_add_cancel] at h
  have hβ'_mem : bv_inv * ι (lam * x₂) ∈ Ov := by
    have h := Ov.toSubring.add_mem (Ov.toSubring.mul_mem hnv_int hβ_sub) hβ_mem
    rwa [← mul_assoc, hnv, one_mul, sub_add_cancel] at h
  let α : Ov := ⟨pv * bv_inv * ι (-y₁), hα_mem⟩
  let β : Ov := ⟨bv_inv * ι x₁, hβ_mem⟩
  let α' : Ov := ⟨pv * bv_inv * ι (lam * -y₂), hα'_mem⟩
  let β' : Ov := ⟨bv_inv * ι (lam * x₂), hβ'_mem⟩
  let nO : Ov := ⟨nv, hnv_int⟩
  -- Unimodularity of `(α, β)` and `(α', β')` in `Ov` from global Bezout relations.
  have h1_uni : IsUnit α ∨ IsUnit β := by
    have hu1 : bv * ι r₁ ∈ Ov := by
      have h := hmem_v (u := t_b⁻¹) (by rw [map_inv, ht_b]) hr₁
      simpa [inv_inv] using h
    have hu2 : bv * pv_inv * ι (-r₂) ∈ Ov := by
      have h := hmem_v (u := t_p * t_b⁻¹) (by rw [map_mul, map_inv, ht_p, ht_b]) (Submodule.neg_mem _ hr₂)
      have hinv : ((t_p * t_b⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v = bv * pv_inv := by
        rw [mul_inv_rev, inv_inv]; rfl
      rwa [hinv] at h
    have hsum : (⟨bv * pv_inv * ι (-r₂), hu2⟩ : Ov) * α + (⟨bv * ι r₁, hu1⟩ : Ov) * β = 1 := by
      apply Subtype.ext
      change (bv * pv_inv * ι (-r₂)) * (pv * bv_inv * ι (-y₁)) + (bv * ι r₁) * (bv_inv * ι x₁) = 1
      have hring : (bv * pv_inv * ι (-r₂)) * (pv * bv_inv * ι (-y₁)) + (bv * ι r₁) * (bv_inv * ι x₁) =
          (bv * bv_inv) * ((pv * pv_inv) * ι (r₂ * y₁) + ι (r₁ * x₁)) := by
        simp only [map_neg, map_mul]; ring
      rw [hring, hbv, hpv, one_mul, one_mul, add_comm, ← map_add, hbez₁, map_one]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hA | hB
    · exact Or.inl (isUnit_of_mul_isUnit_right hA)
    · exact Or.inr (isUnit_of_mul_isUnit_right hB)
  have h2_uni : IsUnit α' ∨ IsUnit β' := by
    have hr₁'_b1 : lam⁻¹ * r₁' ∈ ((cuspB P ⟨g₁, hg₁, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : ((cuspB P ⟨g₁, hg₁, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ lam⁻¹ * ((cuspB P ⟨g₂, hg₂, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        have := congrArg Inv.inv hb_eq
        simp only [mul_inv, FractionalIdeal.spanSingleton_inv] at this
        simpa [Units.val_inv_eq_inv_val] using this.symm
      rw [heq]; exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hr₁'
    have hr₂'_b1 : lam⁻¹ * r₂' ∈ (periodIdeal P c₀ : FractionalIdeal (𝓞 F)⁰ F) *
        ((cuspB P ⟨g₁, hg₁, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
      have heq : ((cuspB P ⟨g₁, hg₁, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) =
          FractionalIdeal.spanSingleton (𝓞 F)⁰ lam⁻¹ * ((cuspB P ⟨g₂, hg₂, c₀⟩)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) := by
        have := congrArg Inv.inv hb_eq
        simp only [mul_inv, FractionalIdeal.spanSingleton_inv] at this
        simpa [Units.val_inv_eq_inv_val] using this.symm
      rw [heq, mul_left_comm]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hr₂'
    have hu1 : bv * ι (lam⁻¹ * r₁') ∈ Ov := by
      have h := hmem_v (u := t_b⁻¹) (by rw [map_inv, ht_b]) hr₁'_b1
      simpa [inv_inv] using h
    have hu2 : bv * pv_inv * ι (-(lam⁻¹ * r₂')) ∈ Ov := by
      have h := hmem_v (u := t_p * t_b⁻¹) (by rw [map_mul, map_inv, ht_p, ht_b]) (Submodule.neg_mem _ hr₂'_b1)
      have hinv : ((t_p * t_b⁻¹)⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ).1 v = bv * pv_inv := by
        rw [mul_inv_rev, inv_inv]; rfl
      rwa [hinv] at h
    have hsum : (⟨bv * pv_inv * ι (-(lam⁻¹ * r₂')), hu2⟩ : Ov) * α' +
        (⟨bv * ι (lam⁻¹ * r₁'), hu1⟩ : Ov) * β' = 1 := by
      apply Subtype.ext
      change (bv * pv_inv * ι (-(lam⁻¹ * r₂'))) * (pv * bv_inv * ι (lam * -y₂)) +
          (bv * ι (lam⁻¹ * r₁')) * (bv_inv * ι (lam * x₂)) = 1
      have h1 : (-(lam⁻¹ * r₂')) * (lam * -y₂) = r₂' * y₂ := by field_simp [hlam0]
      have h2 : (lam⁻¹ * r₁') * (lam * x₂) = r₁' * x₂ := by field_simp [hlam0]
      have hring : (bv * pv_inv * ι (-(lam⁻¹ * r₂'))) * (pv * bv_inv * ι (lam * -y₂)) +
          (bv * ι (lam⁻¹ * r₁')) * (bv_inv * ι (lam * x₂)) =
          (bv * bv_inv) * ((pv * pv_inv) * ι ((-(lam⁻¹ * r₂')) * (lam * -y₂)) +
            ι ((lam⁻¹ * r₁') * (lam * x₂))) := by simp only [map_mul]; ring
      rw [hring, hbv, hpv, one_mul, one_mul, h1, h2, add_comm, ← map_add, hbez₂, map_one]
    rcases IsLocalRing.isUnit_or_isUnit_of_add_one hsum with hA | hB
    · exact Or.inl (isUnit_of_mul_isUnit_right hA)
    · exact Or.inr (isUnit_of_mul_isUnit_right hB)
  have hα_dvd : nO ∣ α' - α := ⟨⟨_, hα_sub⟩, Subtype.ext (by
    change pv * bv_inv * ι (lam * -y₂) - pv * bv_inv * ι (-y₁) = nv * (nv_inv * _)
    rw [← mul_assoc, hnv, one_mul])⟩
  have hβ_dvd : nO ∣ β' - β := ⟨⟨_, hβ_sub⟩, Subtype.ext (by
    change bv_inv * ι (lam * x₂) - bv_inv * ι x₁ = nv * (nv_inv * _)
    rw [← mul_assoc, hnv, one_mul])⟩
  obtain ⟨a, b, c, d, hdetB, ⟨kc, hkc⟩, ⟨kd, hkd⟩, hrow1, hrow2⟩ :=
    exists_sl2_local_congr h1_uni h2_uni hα_dvd hβ_dvd
  -- Unconjugate `B` to `Cv = diag(pv, 1) * B * diag(pv⁻¹, 1)`.
  let Cv : Matrix (Fin 2) (Fin 2) Kv := !![a.1, b.1 * pv; c.1 * pv_inv, d.1]
  let g1v : Matrix (Fin 2) (Fin 2) Kv := (g₁ : Matrix (Fin 2) (Fin 2) F).map ι
  let g1v_inv : Matrix (Fin 2) (Fin 2) Kv := ((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι
  let g2v : Matrix (Fin 2) (Fin 2) Kv := (g₂ : Matrix (Fin 2) (Fin 2) F).map ι
  let g2v_inv : Matrix (Fin 2) (Fin 2) Kv := ((g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι
  let Mv : Matrix (Fin 2) (Fin 2) Kv := g1v_inv * Cv * g2v
  -- Show `Mv = !![ι lam⁻¹, Mv 0 1; 0, ι t]`.
  have hg1_inv_mul : g1v_inv * g1v = 1 := by
    rw [← Matrix.map_mul]; change ((g₁⁻¹ * g₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι = 1
    rw [inv_mul_cancel]; exact Matrix.map_one ι (map_zero ι) (map_one ι)
  have hg1_mul_inv : g1v * g1v_inv = 1 := by
    rw [← Matrix.map_mul]; change ((g₁ * g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι = 1
    rw [mul_inv_cancel]; exact Matrix.map_one ι (map_zero ι) (map_one ι)
  have hg2_mul_inv : g2v * g2v_inv = 1 := by
    rw [← Matrix.map_mul]; change ((g₂ * g₂⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι = 1
    rw [mul_inv_cancel]; exact Matrix.map_one ι (map_zero ι) (map_one ι)
  have hdetCv : Cv.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [Cv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h1 : a.1 * d.1 - b.1 * c.1 = 1 := congrArg Subtype.val hdetB
    calc a.1 * d.1 - b.1 * pv * (c.1 * pv_inv)
        = a.1 * d.1 - b.1 * c.1 * (pv * pv_inv) := by ring
      _ = 1 := by rw [hpv, mul_one, h1]
  have hrow_Cv1 : ι (-y₁) * Cv 0 0 + ι x₁ * Cv 1 0 = ι (lam * -y₂) := by
    have h1 : α.1 * a.1 + β.1 * c.1 = α'.1 := congrArg Subtype.val hrow1
    change (pv * bv_inv * ι (-y₁)) * a.1 + (bv_inv * ι x₁) * c.1 = pv * bv_inv * ι (lam * -y₂) at h1
    have h2 := congrArg (fun z ↦ bv * pv_inv * z) h1
    have hL : bv * pv_inv * (pv * bv_inv * ι (-y₁) * a.1 + bv_inv * ι x₁ * c.1) =
        ι (-y₁) * a.1 + ι x₁ * (c.1 * pv_inv) := by
      calc bv * pv_inv * (pv * bv_inv * ι (-y₁) * a.1 + bv_inv * ι x₁ * c.1)
          = (bv * bv_inv) * ((pv * pv_inv) * (ι (-y₁) * a.1) + ι x₁ * (c.1 * pv_inv)) := by ring
        _ = _ := by rw [hbv, hpv, one_mul, one_mul]
    have hR : bv * pv_inv * (pv * bv_inv * ι (lam * -y₂)) = ι (lam * -y₂) := by
      calc bv * pv_inv * (pv * bv_inv * ι (lam * -y₂))
          = (bv * bv_inv) * (pv * pv_inv) * ι (lam * -y₂) := by ring
        _ = _ := by rw [hbv, hpv, one_mul, one_mul]
    simpa [Cv] using hL.symm.trans (h2.trans hR)
  have hrow_Cv2 : ι (-y₁) * Cv 0 1 + ι x₁ * Cv 1 1 = ι (lam * x₂) := by
    have h1 : α.1 * b.1 + β.1 * d.1 = β'.1 := congrArg Subtype.val hrow2
    change (pv * bv_inv * ι (-y₁)) * b.1 + (bv_inv * ι x₁) * d.1 = bv_inv * ι (lam * x₂) at h1
    have h2 := congrArg (fun z ↦ bv * z) h1
    have hL : bv * (pv * bv_inv * ι (-y₁) * b.1 + bv_inv * ι x₁ * d.1) =
        ι (-y₁) * (b.1 * pv) + ι x₁ * d.1 := by
      calc bv * (pv * bv_inv * ι (-y₁) * b.1 + bv_inv * ι x₁ * d.1)
          = (bv * bv_inv) * (ι (-y₁) * (b.1 * pv) + ι x₁ * d.1) := by ring
        _ = _ := by rw [hbv, one_mul]
    have hR : bv * (bv_inv * ι (lam * x₂)) = ι (lam * x₂) := by rw [← mul_assoc, hbv, one_mul]
    simpa [Cv] using hL.symm.trans (h2.trans hR)
  have hg1_inv_row1 : g1v_inv 1 0 = ι (-y₁) * (ι Δ₁)⁻¹ ∧ g1v_inv 1 1 = ι x₁ * (ι Δ₁)⁻¹ := by
    have hinv_eq : ((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = Δ₁⁻¹ • !![δ₁, -β₁; -y₁, x₁] := by
      have hmul : (g₁ : Matrix (Fin 2) (Fin 2) F) * (Δ₁⁻¹ • !![δ₁, -β₁; -y₁, x₁]) = 1 := by
        have hdet1 : (g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1 -
            (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0 = Δ₁ := by
          rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply g₁).symm
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, x₁, β₁, y₁, δ₁]
        · calc _ = ((g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1 -
                (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0) * Δ₁⁻¹ := by ring
            _ = 1 := by rw [hdet1, mul_inv_cancel₀ hΔ₁]
        · ring
        · ring
        · calc _ = ((g₁ : Matrix (Fin 2) (Fin 2) F) 0 0 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 1 -
                (g₁ : Matrix (Fin 2) (Fin 2) F) 0 1 * (g₁ : Matrix (Fin 2) (Fin 2) F) 1 0) * Δ₁⁻¹ := by ring
            _ = 1 := by rw [hdet1, mul_inv_cancel₀ hΔ₁]
      have h1 : ((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * ((g₁ : Matrix (Fin 2) (Fin 2) F) * (Δ₁⁻¹ • !![δ₁, -β₁; -y₁, x₁])) =
          ((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * 1 := congrArg _ hmul
      rw [← Matrix.mul_assoc, show ((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) * (g₁ : Matrix (Fin 2) (Fin 2) F) = 1 from by
        change ((g₁⁻¹ * g₁ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1; rw [inv_mul_cancel]; rfl,
        Matrix.one_mul, Matrix.mul_one] at h1
      exact h1.symm
    constructor <;> simp [g1v_inv, hinv_eq, mul_comm]
  have hMv10 : Mv 1 0 = 0 := by
    have h10 : Mv 1 0 = (g1v_inv 1 0 * Cv 0 0 + g1v_inv 1 1 * Cv 1 0) * g2v 0 0 +
        (g1v_inv 1 0 * Cv 0 1 + g1v_inv 1 1 * Cv 1 1) * g2v 1 0 := by
      simp [Mv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h10, hg1_inv_row1.1, hg1_inv_row1.2]
    have ha : ι (-y₁) * (ι Δ₁)⁻¹ * Cv 0 0 + ι x₁ * (ι Δ₁)⁻¹ * Cv 1 0 = ι (lam * -y₂) * (ι Δ₁)⁻¹ := by
      rw [← hrow_Cv1]; ring
    have hb' : ι (-y₁) * (ι Δ₁)⁻¹ * Cv 0 1 + ι x₁ * (ι Δ₁)⁻¹ * Cv 1 1 = ι (lam * x₂) * (ι Δ₁)⁻¹ := by
      rw [← hrow_Cv2]; ring
    rw [ha, hb']; change ι (lam * -y₂) * (ι Δ₁)⁻¹ * ι x₂ + ι (lam * x₂) * (ι Δ₁)⁻¹ * ι y₂ = 0
    simp only [map_mul, map_neg]; ring
  have hMv11 : Mv 1 1 = ι t := by
    have h11 : Mv 1 1 = (g1v_inv 1 0 * Cv 0 0 + g1v_inv 1 1 * Cv 1 0) * g2v 0 1 +
        (g1v_inv 1 0 * Cv 0 1 + g1v_inv 1 1 * Cv 1 1) * g2v 1 1 := by
      simp [Mv, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h11, hg1_inv_row1.1, hg1_inv_row1.2]
    have ha : ι (-y₁) * (ι Δ₁)⁻¹ * Cv 0 0 + ι x₁ * (ι Δ₁)⁻¹ * Cv 1 0 = ι (lam * -y₂) * (ι Δ₁)⁻¹ := by
      rw [← hrow_Cv1]; ring
    have hb' : ι (-y₁) * (ι Δ₁)⁻¹ * Cv 0 1 + ι x₁ * (ι Δ₁)⁻¹ * Cv 1 1 = ι (lam * x₂) * (ι Δ₁)⁻¹ := by
      rw [← hrow_Cv2]; ring
    rw [ha, hb']; change ι (lam * -y₂) * (ι Δ₁)⁻¹ * ι β₂ + ι (lam * x₂) * (ι Δ₁)⁻¹ * ι δ₂ = ι (lam * Δ₂ / Δ₁)
    have hdet2 : x₂ * δ₂ - β₂ * y₂ = Δ₂ := by
      rw [← Matrix.det_fin_two]; exact (Matrix.GeneralLinearGroup.val_det_apply g₂).symm
    rw [map_div₀, map_mul, ← hdet2]; simp only [map_sub, map_mul, map_neg]; ring
  have hdetMv : Mv.det = ι (Δ₂ / Δ₁) := by
    have hd1 : g1v_inv.det = ι Δ₁⁻¹ := by
      have h1 : (((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι).det =
          ι (((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det) := (RingHom.map_det ι _).symm
      rw [show g1v_inv.det = _ from h1, show (((g₁⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det) =
          ((g₁⁻¹).det : F) from (Matrix.GeneralLinearGroup.val_det_apply g₁⁻¹).symm,
          map_inv, Units.val_inv_eq_inv_val]
    have hd2 : g2v.det = ι Δ₂ := by
      have h2 : (((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).map ι).det =
          ι (((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det) := (RingHom.map_det ι _).symm
      rw [show g2v.det = _ from h2, show (((g₂ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det) =
          (g₂.det : F) from (Matrix.GeneralLinearGroup.val_det_apply g₂).symm]
    rw [show Mv.det = g1v_inv.det * Cv.det * g2v.det by simp [Mv, Matrix.det_mul], hdetCv, mul_one,
      hd1, hd2, ← map_mul, div_eq_mul_inv, mul_comm]
  have hMv00 : Mv 0 0 = ι lam⁻¹ := by
    have hdet2 : Mv.det = Mv 0 0 * Mv 1 1 - Mv 0 1 * Mv 1 0 := Matrix.det_fin_two Mv
    rw [hdetMv, hMv10, mul_zero, sub_zero, hMv11] at hdet2
    have ht_ne : ι t ≠ 0 := (map_ne_zero ι).mpr ht0
    apply mul_right_cancel₀ ht_ne
    rw [← hdet2, ← map_mul]
    congr 1; dsimp only [t]; field_simp [hlam0, hΔ₁]
  have hCv_eq : Cv = A₀.map ι + Mv 0 1 • R.map ι := by
    have hM_split : Mv = (!![lam⁻¹, 0; 0, t] : Matrix (Fin 2) (Fin 2) F).map ι +
        Mv 0 1 • (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) F).map ι := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hMv00, hMv10, hMv11]
    have hCv1 : Cv = g1v * Mv * g2v_inv := by
      dsimp only [Mv]; rw [← Matrix.mul_assoc g1v, ← Matrix.mul_assoc g1v, hg1_mul_inv,
        Matrix.one_mul, Matrix.mul_assoc, hg2_mul_inv, Matrix.mul_one]
    conv_lhs => rw [hCv1, hM_split]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    simp only [A₀, R, Matrix.map_mul, g1v, g2v_inv]
  refine ⟨Mv 0 1, ?_, ?_, ?_, ?_⟩
  · rw [← hCv_eq]; exact a.2
  · rw [← hCv_eq]; change pv_inv * (b.1 * pv) ∈ Ov
    rw [mul_comm b.1 pv, ← mul_assoc, mul_comm pv_inv pv, hpv, one_mul]; exact b.2
  · rw [← hCv_eq]; change pv * nv_inv * (c.1 * pv_inv) ∈ Ov
    have hc_eq : c.1 = nv * kc.1 := congrArg Subtype.val hkc
    rw [hc_eq]
    have hring : pv * nv_inv * (nv * kc.1 * pv_inv) = (pv * pv_inv) * (nv * nv_inv) * kc.1 := by ring
    rw [hring, hpv, hnv, one_mul, one_mul]; exact kc.2
  · rw [← hCv_eq]; change nv_inv * (d.1 - 1) ∈ Ov
    have hd_eq : d.1 - 1 = nv * kd.1 := congrArg Subtype.val hkd
    rw [hd_eq, ← mul_assoc, mul_comm nv_inv nv, hnv, one_mul]; exact kd.2

end CuspAdelicLocal

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
