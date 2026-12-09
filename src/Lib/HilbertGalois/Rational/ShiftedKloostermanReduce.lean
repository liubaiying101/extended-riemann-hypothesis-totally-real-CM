module

public import Lib.HilbertGalois.Rational.DLevel
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelKloostermanDvd
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.ShiftedKloostermanCongr
import Lib.HilbertGalois.Rational.ShiftedKloostermanIso
import Lib.HilbertGalois.Rational.ShiftedLatticeAction
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.NumberTheory.NumberField.NarrowClassGroup.CoprimeRepresentative

/-!
# Global `λ = α' / α` reduction of `shiftedKernelKloosterman` to `kernelKloosterman`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField Lib.HilbertModularForms
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- Global norm-1 isometry reducing `shiftedKernelKloosterman` at any coprime ideal `𝔟` to the
principal Kloosterman sum `kernelKloosterman` at an integral element `ν₀ ∈ 𝓞 K_d`. -/
theorem exists_principal_kloosterman_equiv {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (h𝔟_cop : IsCoprime 𝔟.1 (liftLevel d (dLevel d 𝔫)).1)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁)
    (νB : 𝓞 (realQuadField d)) (hνB : νB ∈ shiftedSqConjIdeal d 𝔟) :
    let N := Ideal.absNorm 𝔫.1
    let B := Ideal.absNorm 𝔟.1
    ∃ ν₀ : 𝓞 (realQuadField d),
      shiftedKernelKloosterman d 𝔫 ψ 𝔟 m a₁ νB =
        kernelKloosterman d hd8 𝔫 ψ m a₁ ν₀ ∧
      (∀ r ∈ Nat.divisors a₁,
        (((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν₀ ↔
          νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟)) ∧
      (∀ r ∈ Nat.divisors a₁, ((r : ℕ) : 𝓞 (realQuadField d)) ∣ ν₀ →
        ((realQuadNorm d ν₀ / (r : ℤ) ^ 2 : ℤ) : ZMod (N * (a₁ / r))) =
          (((realQuadNorm d νB / ((B : ℤ) ^ 2)) / (r : ℤ) ^ 2 : ℤ) : ZMod (N * (a₁ / r)))) := by
  dsimp only; have hd : d.Prime := Fact.out
  set N := Ideal.absNorm 𝔫.1; set N₁' := kernelCofactor 𝔫 ψ; set M := N * a₁
  have hM_pos : 0 < M := Nat.mul_pos (Nat.pos_of_ne_zero (absNorm_ne_zero_of_mem 𝔫)) ha₁
  obtain ⟨h𝔟_d, ν₀, φ, hφ_mul, hφ_sum_eq, hφ_surj, hφ_inj, hdvd, hnorm_mod⟩ :=
    exists_shifted_kloosterman_map hd8 𝔫 hdN ψ 𝔟 h𝔟_cop m ha₁ νB hνB
  let J := Module.Free.ChooseBasisIndex ℤ (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d))
  let b := shiftedBasisElem d 𝔟; let hb_spec := shiftedBasisElem_spec hd8 𝔟
  let yOf : Fin M × Fin M → 𝓞 (realQuadField d) := fun pq ↦ (pq.1.1 : 𝓞 _) + (pq.2.1 : 𝓞 _) * realQuadOmega d hd8
  let YOf : (J → Fin M) → 𝓞 (realQuadField d) := fun f ↦ ∑ j, ((f j : ℕ) : 𝓞 _) * b j
  have hYOf_mem : ∀ f, YOf f ∈ shiftedSqConjIdeal d 𝔟 := fun f ↦ Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hb_spec.1 j).2
  have h_red_I : ∀ Y ∈ shiftedSqConjIdeal d 𝔟, ∃! f : J → Fin M, ∃ Z ∈ shiftedSqConjIdeal d 𝔟,
      Y = YOf f + (M : 𝓞 (realQuadField d)) * Z := fun Y hY ↦ ideal_mod_repr hd8 𝔟 hM_pos Y hY
  let toFun : Fin M × Fin M → (J → Fin M) := fun pq ↦ (h_red_I (φ (yOf pq)).1 (φ (yOf pq)).2).choose
  have htoFun : ∀ pq, ∃ Z ∈ shiftedSqConjIdeal d 𝔟, (φ (yOf pq)).1 = YOf (toFun pq) + (M : 𝓞 _) * Z :=
    fun pq ↦ (h_red_I (φ (yOf pq)).1 (φ (yOf pq)).2).choose_spec.1
  have htoFun_bij : Function.Bijective toFun := by
    refine ⟨fun pq₁ pq₂ h ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨Z₁, hZ₁, h1⟩ := htoFun pq₁; obtain ⟨Z₂, hZ₂, h2⟩ := htoFun pq₂
      obtain ⟨z, hz⟩ := hφ_inj _ ⟨Z₁ - Z₂, Ideal.sub_mem _ hZ₁ hZ₂, by
        rw [map_sub]; change (φ (yOf pq₁)).1 - (φ (yOf pq₂)).1 = _; rw [h1, h2, h]; ring⟩
      obtain ⟨⟨u_z, v_z⟩, hz_uv, _⟩ := exists_unique_int_omega hd hd8 z
      have hU := (exists_unique_int_omega hd hd8 (yOf pq₁)).choose_spec.2
      have h12 := (hU ((pq₁.1 : ℕ), (pq₁.2 : ℕ)) (by simp [yOf])).trans
        (hU (((pq₂.1 : ℕ) : ℤ) + (M : ℤ) * u_z, ((pq₂.2 : ℕ) : ℤ) + (M : ℤ) * v_z)
        (by rw [sub_eq_iff_eq_add.mp hz, hz_uv]; dsimp [yOf, M, N]; push_cast; ring)).symm
      have hf1 : (pq₁.1 : ℤ) = (pq₂.1 : ℤ) + (M : ℤ) * u_z := congrArg Prod.fst h12
      have hf2 : (pq₁.2 : ℤ) = (pq₂.2 : ℤ) + (M : ℤ) * v_z := congrArg Prod.snd h12
      have hu0' : u_z = 0 := by nlinarith [pq₁.1.isLt, pq₂.1.isLt]
      have hv0' : v_z = 0 := by nlinarith [pq₁.2.isLt, pq₂.2.isLt]
      rw [hu0', mul_zero, add_zero] at hf1; rw [hv0', mul_zero, add_zero] at hf2
      exact Prod.ext (Fin.ext (Nat.cast_injective hf1)) (Fin.ext (Nat.cast_injective hf2))
    · obtain ⟨y₀, Z, hZ, hy₀⟩ := hφ_surj (YOf f) (hYOf_mem f)
      obtain ⟨⟨u₀, v₀⟩, hy₀_uv, _⟩ := exists_unique_int_omega hd hd8 y₀
      let pq : Fin M × Fin M := (finMod u₀ M hM_pos, finMod v₀ M hM_pos)
      have hy_diff : y₀ = yOf pq + (M : 𝓞 (realQuadField d)) *
          (((u₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) + ((v₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) * realQuadOmega d hd8) := by
        have hdu : (u₀ : 𝓞 (realQuadField d)) = (pq.1.1 : 𝓞 (realQuadField d)) +
            (M : 𝓞 (realQuadField d)) * ((u₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) := by
          exact_mod_cast finMod_spec u₀ M hM_pos
        have hdv : (v₀ : 𝓞 (realQuadField d)) = (pq.2.1 : 𝓞 (realQuadField d)) +
            (M : 𝓞 (realQuadField d)) * ((v₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) := by
          exact_mod_cast finMod_spec v₀ M hM_pos
        rw [hy₀_uv, hdu, hdv]; dsimp [yOf]; ring
      let Z_y := (φ (((u₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) +
        ((v₀ / (M : ℤ) : ℤ) : 𝓞 (realQuadField d)) * realQuadOmega d hd8)).1
      have hφ_y₀ : (φ y₀).1 = (φ (yOf pq)).1 + (M : 𝓞 _) * Z_y := by
        rw [hy_diff, map_add, Submodule.coe_add, hφ_mul]
      refine ⟨pq, ((h_red_I (φ (yOf pq)).1 (φ (yOf pq)).2).choose_spec.2 f
        ⟨Z - Z_y, Ideal.sub_mem _ hZ (φ _).2, by linear_combination hy₀ - hφ_y₀⟩).symm⟩
  refine ⟨ν₀, ?_, hdvd, hnorm_mod⟩
  · unfold shiftedKernelKloosterman kernelKloosterman; dsimp only
    rw [← Fintype.sum_bijective toFun htoFun_bij (fun pq ↦
      if ((N₁' * a₁ : ℕ) : ℤ) ∣ realQuadNorm d (yOf pq) + (d : ℤ) * (m : ℤ) then
        kernelWeight d 𝔫 ψ ⟨(a₁ : ℤ), yOf pq, -((realQuadNorm d (yOf pq) + (d : ℤ) * (m : ℤ)) / ((N₁' * a₁ : ℕ) : ℤ))⟩ *
          Complex.exp (2 * Real.pi * Complex.I * ((realQuadSymp d ν₀ (yOf pq) : ℂ) / (M : ℂ))) else 0) _
      (fun pq ↦ by
        obtain ⟨Z, hZ, hY⟩ := htoFun pq
        exact (hφ_sum_eq (yOf pq)).symm.trans
          (shiftedSummand_congr hd8 𝔫 ψ 𝔟 h𝔟_d ha₁ νB hνB (hYOf_mem (toFun pq)) hZ hY))]
    rw [← Finset.sum_product']
    exact Finset.sum_bij (fun pq _ ↦ (pq.1.1, pq.2.1))
      (fun pq _ ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr pq.1.isLt, Finset.mem_range.mpr pq.2.isLt⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))
      (fun p hp ↦ ⟨(⟨p.1, Finset.mem_range.mp (Finset.mem_product.mp hp).1⟩,
        ⟨p.2, Finset.mem_range.mp (Finset.mem_product.mp hp).2⟩), Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

/-- Exact closed-form evaluation of `shiftedKernelKloosterman` via `kernelKloosterman_eq`. -/
theorem shiftedKernelKloosterman_eq {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰)
    (h𝔟_cop : IsCoprime 𝔟.1 (liftLevel d (dLevel d 𝔫)).1)
    (m : ℕ) {a₁ : ℕ} (ha₁ : 1 ≤ a₁)
    (νB : 𝓞 (realQuadField d)) (hνB : νB ∈ shiftedSqConjIdeal d 𝔟) :
    let N := Ideal.absNorm 𝔫.1
    let B := Ideal.absNorm 𝔟.1
    shiftedKernelKloosterman d 𝔫 ψ 𝔟 m a₁ νB =
      (kernelGaussSum d 𝔫 ψ 1 / (Real.sqrt d : ℂ)) *
        ∑ r ∈ (Nat.divisors a₁).filter
            (fun r ↦ νB ∈ Ideal.span {((r : ℕ) : 𝓞 (realQuadField d))} * shiftedSqConjIdeal d 𝔟),
          (r : ℂ) * kernelBCChar d 𝔫 ψ r *
            kloostermanSum N (⇑(ratDirichletChar 𝔫 ψ)⁻¹) (m : ℤ)
              ((realQuadNorm d νB / ((B : ℤ) ^ 2)) / (r : ℤ) ^ 2) (N * (a₁ / r)) := by
  dsimp only
  obtain ⟨ν₀, hkloo, hdvd, hnorm⟩ := exists_principal_kloosterman_equiv hd8 𝔫 hdN ψ 𝔟 h𝔟_cop m ha₁ νB hνB
  rw [hkloo, kernelKloosterman_eq hd8 𝔫 hdN ψ m ha₁ ν₀]; congr 1
  rw [Finset.filter_congr fun r hr ↦ hdvd r hr]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_filter.mp hr with ⟨hr_div, hr_mem⟩
  congr 1; set c := Ideal.absNorm 𝔫.1 * (a₁ / r)
  set n₁ := realQuadNorm d ν₀ / (r : ℤ) ^ 2; set n₂ := (realQuadNorm d νB / (Ideal.absNorm 𝔟.1 : ℤ) ^ 2) / (r : ℤ) ^ 2
  unfold kloostermanSum; split_ifs with hc0 hc1
  · rfl
  · rfl
  · refine Finset.sum_congr rfl fun x _ ↦ ?_; congr 1; simp only [mul_div_assoc]
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub n₂ n₁ c).mp (hnorm r hr_div ((hdvd r hr_div).mpr hr_mem)).symm
    exact cexp_div_congr hc0 ⟨k * (x.1.val : ℤ), by linear_combination (x.1.val : ℤ) * hk⟩

end Lib.HilbertGalois.Rational
