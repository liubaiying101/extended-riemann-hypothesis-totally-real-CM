module

public import Lib.HilbertModularForms.Analytic.GroupRing
import Lib.HilbertModularForms.Newforms.DescentAux
import Mathlib.Tactic.Lemma

/-!
# Coprime-Level `K₁(𝔫)` Splitting (`CoprimeK1Split`)

1. `K1_le_sup_of_isCoprime`: for coprime nonzero integral ideals `𝔠₁, 𝔠₂`,
   `K1 𝔫 ≤ K1 (𝔫 * 𝔠₁) ⊔ K1 (𝔫 * 𝔠₂)` via finite-support single-place splitting.
2. `mem_ModularForms_of_coprime_levels`, `mem_CuspForms_of_coprime_levels`,
   `qExpImage_ModularForms_eq_inf_of_coprime`, and `qExpImage_CuspForms_eq_inf_of_coprime`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing IsDedekindDomain.HeightOneSpectrum
  NumberField TauCeti.GlobalNumberFields
open Lib.HilbertModularForms
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section CoprimeK1Splitting

variable {F : Type} [Field F] [NumberField F]

private lemma exists_K1_split_finset {𝔫 𝔠₂ : (Ideal (𝓞 F))⁰}
    (S : Finset (HeightOneSpectrum (𝓞 F))) (hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔠₂.1)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : g ∈ K1 𝔫) :
    ∃ g₂ ∈ K1 (𝔫 * 𝔠₂),
      (∀ v ∈ S,
        (∀ i j, (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
          (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) ∧
        (∀ i j, ((g₂⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
          ((g⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)) ∧
      (∀ v ∉ S,
        (∀ i j, (g₂ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
          (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v) ∧
        (∀ i j, ((g₂⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v =
          (1 : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) i j v)) := by
  induction S using Finset.induction with
  | empty =>
    refine ⟨1, one_mem _, fun _ h ↦ absurd h (Finset.notMem_empty _), fun v _ ↦ ⟨?_, ?_⟩⟩
    · intro i j; rfl
    · intro i j; rw [inv_one]; rfl
  | @insert v₀ S hv₀ ih =>
    obtain ⟨g₂', hg₂', hmemS, hnotS⟩ := ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
    let h := singlePlaceRep v₀ g
    have hh_at := singlePlaceRep_at v₀ g
    have hh_mem : h ∈ K1 (𝔫 * 𝔠₂) := mem_K1_of_pointwise fun v ↦ by
      by_cases hv : v = v₀
      · subst hv
        refine ⟨𝔫, g, hg, ?_, hh_at.1.1, hh_at.1.2⟩
        rw [count_mul_ideal0, count_eq_zero_of_not_dvd (hS v (Finset.mem_insert_self v S)), add_zero]
      · exact ⟨𝔫 * 𝔠₂, 1, one_mem _, le_rfl, (hh_at.2 hv).1,
          fun i j ↦ ((hh_at.2 hv).2 i j).trans (by rw [inv_one]; rfl)⟩
    refine ⟨h * g₂', mul_mem hh_mem hg₂', fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · rcases Finset.mem_insert.mp hv with rfl | hvS
      · refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · simp only [Units.val_mul]
          exact (mul_apply_eq_at hh_at.1.1 (hnotS v hv₀).1 i j).trans (by simp)
        · rw [mul_inv_rev]; simp only [Units.val_mul]
          exact (mul_apply_eq_at (hnotS v hv₀).2 hh_at.1.2 i j).trans (by simp)
      · have hne : v ≠ v₀ := fun h ↦ hv₀ (h ▸ hvS)
        refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
        · simp only [Units.val_mul]
          exact (mul_apply_eq_at (hh_at.2 hne).1 (hmemS v hvS).1 i j).trans (by simp)
        · rw [mul_inv_rev]; simp only [Units.val_mul]
          exact (mul_apply_eq_at (hmemS v hvS).2 (hh_at.2 hne).2 i j).trans (by simp)
    · have hne : v ≠ v₀ := fun h ↦ hv (h ▸ Finset.mem_insert_self v₀ S)
      have hvS : v ∉ S := fun h ↦ hv (Finset.mem_insert_of_mem h)
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp only [Units.val_mul]
        exact (mul_apply_eq_at (hh_at.2 hne).1 (hnotS v hvS).1 i j).trans (by simp)
      · rw [mul_inv_rev]; simp only [Units.val_mul]
        exact (mul_apply_eq_at (hnotS v hvS).2 (hh_at.2 hne).2 i j).trans (by simp)

/-- For coprime nonzero integral ideals `𝔠₁, 𝔠₂`, `K₁(𝔫) ≤ K₁(𝔫 𝔠₁) ⊔ K₁(𝔫 𝔠₂)`. -/
theorem K1_le_sup_of_isCoprime {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠₁.1 𝔠₂.1) :
    K1 (F := F) 𝔫 ≤ K1 (𝔫 * 𝔠₁) ⊔ K1 (𝔫 * 𝔠₂) := by
  intro g hg
  let S := (narrowRayModulus 𝔠₁).support
  have hS : ∀ v ∈ S, ¬ v.asIdeal ∣ 𝔠₂.1 := fun v hv hd₂ ↦ by
    have hd₁ : v.asIdeal ∣ 𝔠₁.1 := (Modulus.mem_support_iff (narrowRayModulus 𝔠₁) v).mp hv
    have hsup : 𝔠₁.1 ⊔ 𝔠₂.1 ≤ v.asIdeal := sup_le (Ideal.le_of_dvd hd₁) (Ideal.le_of_dvd hd₂)
    rw [Ideal.isCoprime_iff_sup_eq.mp hcop] at hsup
    exact v.isPrime.ne_top (top_le_iff.mp hsup)
  obtain ⟨g₂, hg₂, hmemS, hnotS⟩ := exists_K1_split_finset S hS hg
  have hg₁ : g₂⁻¹ * g ∈ K1 (𝔫 * 𝔠₁) := mem_K1_of_pointwise fun v ↦ by
    by_cases hv : v ∈ S
    · refine ⟨𝔫 * 𝔠₁, 1, one_mem _, le_rfl, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp only [Units.val_mul]
        have hm := mul_apply_eq_at (B := (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
          (hmemS v hv).2 (fun _ _ ↦ rfl) i j
        exact hm.trans (by simp)
      · rw [mul_inv_rev, inv_inv, inv_one]; simp only [Units.val_mul]
        have hm := mul_apply_eq_at (A := ((g⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
          (fun _ _ ↦ rfl) (hmemS v hv).1 i j
        exact hm.trans (by simp)
    · have hnd₁ : ¬ v.asIdeal ∣ 𝔠₁.1 := fun hd ↦ hv ((Modulus.mem_support_iff _ v).mpr hd)
      refine ⟨𝔫, g, hg, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [count_mul_ideal0, count_eq_zero_of_not_dvd hnd₁, add_zero]
      · simp only [Units.val_mul]
        exact (mul_apply_eq_at (B := (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
          (hnotS v hv).2 (fun _ _ ↦ rfl) i j).trans (by simp)
      · rw [mul_inv_rev, inv_inv]; simp only [Units.val_mul]
        exact (mul_apply_eq_at (A := ((g⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]))
          (fun _ _ ↦ rfl) (hnotS v hv).1 i j).trans (by simp)
  have hmul : g = g₂ * (g₂⁻¹ * g) := by group
  rw [hmul]
  exact mul_mem (Subgroup.mem_sup_right hg₂) (Subgroup.mem_sup_left hg₁)

variable [NumberField.IsTotallyReal F]

theorem mem_ModularForms_of_coprime_levels {k : ℤ} {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰}
    (hcop : IsCoprime 𝔠₁.1 𝔠₂.1) {f : AdelicFn F}
    (hf₁ : f ∈ ModularForms k (K1 (𝔫 * 𝔠₁))) (hf₂ : f ∈ ModularForms k (K1 (𝔫 * 𝔠₂))) :
    f ∈ ModularForms k (K1 𝔫) := by
  have hsup : f ∈ invariantSubmodule (K1 (𝔫 * 𝔠₁) ⊔ K1 (𝔫 * 𝔠₂)) := by
    rw [mem_invariantSubmodule_iff]
    intro u hu
    rw [Subgroup.sup_eq_closure] at hu
    refine Subgroup.closure_induction
      (p := fun w _ ↦ ∀ z g, f z (g * w) = f z g)
      (fun w hw z g ↦ by
        rcases hw with h₁ | h₂
        · exact mem_invariantSubmodule_iff.mp hf₁.1.1.2 w h₁ z g
        · exact mem_invariantSubmodule_iff.mp hf₂.1.1.2 w h₂ z g)
      (fun z g ↦ by simp)
      (fun x y _ _ hx hy z g ↦ by rw [← mul_assoc, hy, hx])
      (fun x _ hx z g ↦ by rw [← hx z (g * x⁻¹), mul_assoc, inv_mul_cancel, mul_one]) hu
  exact ⟨⟨⟨hf₁.1.1.1, mem_invariantSubmodule_iff.mpr fun u hu ↦
    mem_invariantSubmodule_iff.mp hsup u (K1_le_sup_of_isCoprime hcop hu)⟩, hf₁.1.2⟩, hf₁.2⟩

theorem mem_CuspForms_of_coprime_levels {k : ℤ} {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰}
    (hcop : IsCoprime 𝔠₁.1 𝔠₂.1) {f : AdelicFn F}
    (hf₁ : f ∈ CuspForms k (K1 (𝔫 * 𝔠₁))) (hf₂ : f ∈ CuspForms k (K1 (𝔫 * 𝔠₂))) :
    f ∈ CuspForms k (K1 𝔫) :=
  ⟨mem_ModularForms_of_coprime_levels hcop hf₁.1 hf₂.1, hf₁.2⟩

theorem qExpImage_ModularForms_eq_inf_of_coprime (P : PolarizationData F) (k : ℤ)
    {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠₁.1 𝔠₂.1) :
    qExpImage P k (ModularForms k (K1 𝔫)) =
      qExpImage P k (ModularForms k (K1 (𝔫 * 𝔠₁))) ⊓
        qExpImage P k (ModularForms k (K1 (𝔫 * 𝔠₂))) := by
  have hle1 : ModularForms k (K1 𝔫) ≤ ModularForms k (K1 (𝔫 * 𝔠₁)) :=
    ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 𝔠₁.1))
  have hle2 : ModularForms k (K1 𝔫) ≤ ModularForms k (K1 (𝔫 * 𝔠₂)) :=
    ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 𝔠₂.1))
  refine le_antisymm (le_inf (fun c hc ↦ ?_) (fun c hc ↦ ?_)) fun c ⟨hc₁, hc₂⟩ ↦ ?_
  · obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mp hc
    exact (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mpr ⟨f, hle1 hf, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mp hc
    exact (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mpr ⟨f, hle2 hf, rfl⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mp hc₁
    obtain ⟨f₂, hf₂, hq⟩ := (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mp hc₂
    have hf₁' : f₁ ∈ ModularForms k (K1 (𝔫 * 𝔠₁ * 𝔠₂)) :=
      ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right (𝔫 * 𝔠₁).1 𝔠₂.1)) hf₁
    have hf₂' : f₂ ∈ ModularForms k (K1 (𝔫 * 𝔠₁ * 𝔠₂)) :=
      ModularForms_antitone k (K1_antitone_of_dvd (by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, mul_right_comm]
        exact dvd_mul_right _ _)) hf₂
    have heq : f₁ = f₂ := qExp_injOn P k (𝔫 * 𝔠₁ * 𝔠₂) hf₁' hf₂' hq.symm
    exact (mem_qExpImage_iff P k (ModularForms_le_holomorphic _ _)).mpr
      ⟨f₁, mem_ModularForms_of_coprime_levels hcop hf₁ (heq ▸ hf₂), rfl⟩

theorem qExpImage_CuspForms_eq_inf_of_coprime (P : PolarizationData F) (k : ℤ)
    {𝔫 𝔠₁ 𝔠₂ : (Ideal (𝓞 F))⁰} (hcop : IsCoprime 𝔠₁.1 𝔠₂.1) :
    qExpImage P k (CuspForms k (K1 𝔫)) =
      qExpImage P k (CuspForms k (K1 (𝔫 * 𝔠₁))) ⊓
        qExpImage P k (CuspForms k (K1 (𝔫 * 𝔠₂))) := by
  have hle1 : CuspForms k (K1 𝔫) ≤ CuspForms k (K1 (𝔫 * 𝔠₁)) := fun f hf ↦
    ⟨ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 𝔠₁.1)) hf.1, hf.2⟩
  have hle2 : CuspForms k (K1 𝔫) ≤ CuspForms k (K1 (𝔫 * 𝔠₂)) := fun f hf ↦
    ⟨ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right 𝔫.1 𝔠₂.1)) hf.1, hf.2⟩
  have hhol (𝔪 : (Ideal (𝓞 F))⁰) :=
    (CuspForms_le_ModularForms k (K1 𝔪)).trans (ModularForms_le_holomorphic k (K1 𝔪))
  refine le_antisymm (le_inf (fun c hc ↦ ?_) (fun c hc ↦ ?_)) fun c ⟨hc₁, hc₂⟩ ↦ ?_
  · obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (hhol _)).mp hc
    exact (mem_qExpImage_iff P k (hhol _)).mpr ⟨f, hle1 hf, rfl⟩
  · obtain ⟨f, hf, rfl⟩ := (mem_qExpImage_iff P k (hhol _)).mp hc
    exact (mem_qExpImage_iff P k (hhol _)).mpr ⟨f, hle2 hf, rfl⟩
  · obtain ⟨f₁, hf₁, rfl⟩ := (mem_qExpImage_iff P k (hhol _)).mp hc₁
    obtain ⟨f₂, hf₂, hq⟩ := (mem_qExpImage_iff P k (hhol _)).mp hc₂
    have hf₁' : f₁ ∈ ModularForms k (K1 (𝔫 * 𝔠₁ * 𝔠₂)) :=
      ModularForms_antitone k (K1_antitone_of_dvd (dvd_mul_right (𝔫 * 𝔠₁).1 𝔠₂.1)) hf₁.1
    have hf₂' : f₂ ∈ ModularForms k (K1 (𝔫 * 𝔠₁ * 𝔠₂)) :=
      ModularForms_antitone k (K1_antitone_of_dvd (by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, mul_right_comm]
        exact dvd_mul_right _ _)) hf₂.1
    have heq : f₁ = f₂ := qExp_injOn P k (𝔫 * 𝔠₁ * 𝔠₂) hf₁' hf₂' hq.symm
    exact (mem_qExpImage_iff P k (hhol _)).mpr
      ⟨f₁, mem_CuspForms_of_coprime_levels hcop hf₁ (heq ▸ hf₂), rfl⟩

end CoprimeK1Splitting

end Lib.HilbertModularForms.Silliman.Rationality.Descent
