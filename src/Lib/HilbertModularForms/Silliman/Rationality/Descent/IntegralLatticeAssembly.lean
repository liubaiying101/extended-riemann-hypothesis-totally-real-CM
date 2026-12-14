module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.CoprimeLevelDescent
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceConstructors
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.InvarianceInterface
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.ShiftFormBdd
public import Lib.HilbertModularForms.Silliman.Rationality.Descent.WeightKDescent
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.NormNum

/-!
# Integral Lattice Descent from `S3M3InvarianceInput`

Derives `IntegralLatticeFullProp` from `S3M3InvarianceInput`:
1. `clause1_geTwo_of_m3`: proves `IntegralLatticeFull P k 𝔫` and
   `qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ` for every totally real field
   `F` with `2 ≤ [F : ℚ]`, every polarization `P`, every weight `k ≥ 2` (even via
   `exists_eisensteinShiftOne_bdd`, odd via `exists_coprime_oddQuadShiftChars` +
   `exists_eisensteinShiftOdd_bdd` + `CoprimeLevelDescent`), and every level `𝔫`.
2. `integralLatticeFullFor_of_m3`: packages `clause1_geTwo_of_m3` into
   `S3M3InvarianceInput → IntegralLatticeFullFor C` for any base-field class `C` whose totally real
   members satisfy `2 ≤ [F : ℚ]`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain NumberField
open Lib.BrumerStark Lib.HilbertModularForms
  Lib.HilbertModularForms.Silliman.Rationality
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Descent

section M4Assembly

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Milestone 4 (`g ≥ 2`, all weights `k ≥ 2`, all levels `𝔫`):**
discharges `IntegralLatticeFull P k 𝔫` and `cuspFormsOver` for every totally real `F` with
`2 ≤ [F : ℚ]`, directly from `S3M3InvarianceInput`. -/
theorem clause1_geTwo_of_m3 (hM3 : S3M3InvarianceInput) (hF : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (k : ℤ) (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰) :
    IntegralLatticeFull P k 𝔫 ∧
      qExpImage P k (CuspForms k (K1 𝔫)) ≤ cuspFormsOver P k (K1 𝔫) ℂ := by
  by_cases hke : Even k
  · have hwe : Even (w_sh_val P 𝔫 k) := by
      have htot : Even ((shift_mult P 𝔫 k * W_tot P 𝔫 : ℕ) : ℤ) :=
        (Int.even_natCast _).mpr ((even_W_tot P 𝔫).mul_left _)
      exact htot.sub hke
    obtain ⟨H_sh, hH1, hHconst, qH, dH, hdH, hqH, hbdd1, hbdd2⟩ :=
      exists_eisensteinShiftOne_bdd P (four_le_w_sh_val P 𝔫 hk) hwe
    have hH𝔫 : H_sh ∈ ModularForms (w_sh_val P 𝔫 k) (K1 𝔫) :=
      ModularForms_antitone _ (K1_antitone_of_dvd (one_dvd 𝔫.1)) hH1
    exact clause1_of_shiftForm hM3 hF P 𝔫 hk hH𝔫 hHconst hdH hqH ⟨hbdd1, hbdd2⟩
  · have hko : Odd k := Int.not_even_iff_odd.mp hke
    obtain ⟨c₁, c₂, hcop⟩ := exists_coprime_oddQuadShiftChars F
    have hlevel (c : OddQuadShiftChar F) :
        IntegralLatticeFull P k (𝔫 * c.𝔠) ∧
          qExpImage P k (CuspForms k (K1 (𝔫 * c.𝔠))) ≤ cuspFormsOver P k (K1 (𝔫 * c.𝔠)) ℂ := by
      have hwo : Odd (w_sh_val P (𝔫 * c.𝔠) k) := by
        have htot : Even ((shift_mult P (𝔫 * c.𝔠) k * W_tot P (𝔫 * c.𝔠) : ℕ) : ℤ) :=
          (Int.even_natCast _).mpr ((even_W_tot P (𝔫 * c.𝔠)).mul_left _)
        exact htot.sub_odd hko
      have hw3 : 3 ≤ w_sh_val P (𝔫 * c.𝔠) k := le_trans (by norm_num) (four_le_w_sh_val P (𝔫 * c.𝔠) hk)
      obtain ⟨H_sh, hHc, hHconst, qH, dH, hdH, hqH, hbdd1, hbdd2⟩ :=
        exists_eisensteinShiftOdd_bdd P hw3 hwo c
      have hH_mul : H_sh ∈ ModularForms (w_sh_val P (𝔫 * c.𝔠) k) (K1 (𝔫 * c.𝔠)) :=
        ModularForms_antitone _ (K1_antitone_of_dvd (dvd_mul_left c.𝔠.1 𝔫.1)) hHc
      exact clause1_of_shiftForm hM3 hF P (𝔫 * c.𝔠) hk hH_mul hHconst hdH hqH ⟨hbdd1, hbdd2⟩
    have h1 := hlevel c₁
    have h2 := hlevel c₂
    exact ⟨integralLatticeFull_of_coprime_levels P k hcop h1.1 h2.1,
      cuspFormsOver_of_coprime_levels P k hcop h1.2 h2.2⟩

/-- **End-to-End Route C++ `S3` Theorem (`g ≥ 2`):**
discharges `Lib.BrumerStark.IntegralLatticeFullFor C` for any base-field class `C` whose totally
real members satisfy `2 ≤ [F : ℚ]`, directly from `S3M3InvarianceInput`. -/
theorem integralLatticeFullFor_of_m3 (C : BaseFieldClass)
    (hge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      C.pred F → 2 ≤ Module.finrank ℚ F)
    (hM3 : S3M3InvarianceInput) :
    Lib.BrumerStark.IntegralLatticeFullFor C :=
  fun F _ _ _ hC P k hk 𝔫 ↦ clause1_geTwo_of_m3 hM3 (hge2 F hC) P k hk 𝔫

/-- One-step entry point for M3 (`rc-s3-close`): discharges `Lib.BrumerStark.IntegralLatticeFullFor C`
directly from `{±1}`-up-to-sign subgroup containment, `Aut(ℂ / K_glob)`-stability of `modSubspace`
and `cuspSubspace`, and `Gal(K_glob/ℚ)`-stability on `K_glob`-points. -/
theorem integralLatticeFullFor_of_m3_aut (C : BaseFieldClass)
    (hge2 : ∀ (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F],
      C.pred F → 2 ≤ Module.finrank ℚ F)
    (hSub :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        (cl : NarrowClassGroup F),
        ∀ γ ∈ (pkg_fn hF P 𝔫 cl).Γ₀, γ ∈ Gamma P 𝔫 cl ∨ (-1 : GL (Fin 2) F) * γ ∈ Gamma P 𝔫 cl)
    (hMod_aut :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ modSubspace hF P 𝔫 hd → autTensorAction σ z ∈ modSubspace hF P 𝔫 hd)
    (hMod_gal :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ modSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ modSubspace hF P 𝔫 hd)
    (hCusp_aut :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
          z ∈ cuspSubspace hF P 𝔫 hd → autTensorAction σ z ∈ cuspSubspace hF P 𝔫 hd)
    (hCusp_gal :
      ∀ {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
        (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
        {d_glob : ℕ} (hd : 0 < d_glob) (σ : Gal(K_glob P 𝔫/ℚ)),
        letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
        ∀ m : MFull P 𝔫 d_glob,
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] m ∈ cuspSubspace hF P 𝔫 hd →
          (1 : ℂ) ⊗ₜ[K_glob P 𝔫] galLFull_K P 𝔫 d_glob σ m ∈ cuspSubspace hF P 𝔫 hd) :
    Lib.BrumerStark.IntegralLatticeFullFor C :=
  integralLatticeFullFor_of_m3 C hge2 <|
    S3M3InvarianceInput.ofAutStable
      (fun {_} _ _ _ hF P 𝔫 {d_glob} _ {_} hf cl ↦
        component_mem_pkg_of_neg_or_mem hF P 𝔫 d_glob (hSub hF P 𝔫) hf cl)
      hMod_aut hMod_gal hCusp_aut hCusp_gal

end M4Assembly

end Lib.HilbertModularForms.Silliman.Rationality.Descent
