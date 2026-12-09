module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover.K1ScaleIdele
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.BorelQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.PUnramCuspMat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `δ_gal` Fiber Invariance for `p`-Unramified Cusps (`GeneralCuspGalCong`)

Proves `deltaGal_fiber_invariance`: under `IsPUnramCuspMat P p 𝔫 c γ`, the Galois-Bruhat transition
matrix `δ_gal = galShiftedMat γ * γ⁻¹` satisfies EVERY hypothesis of
`rm_fiber_invariance_of_orbitScaleGamma` with `a = 1` (for ALL primes `p`, including `p = 2` and
ramified `p ∣ discr F`!), hence fixes both `(M.X c).ηU (γ • τ)` and
`rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) (γ • τ)`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section DeltaGalFiberInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Main Fiber-Invariance Theorem for `δ_gal`:** under `IsPUnramCuspMat`, `galShiftedMat γ * γ⁻¹`
satisfies ALL 13 hypotheses of `rm_fiber_invariance_of_orbitScaleGamma` with `a = 1` (ALL primes `p`,
including `p = 2` and ramified `p ∣ discr F`!). -/
theorem deltaGal_fiber_invariance
    {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    {γ : GL (Fin 2) F} (hP : IsPUnramCuspMat P p 𝔫 c γ)
    (hα : (γ : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0)
    {D c_σ d_σ q₀ : ℕ} (hEven : Even D) (hcop : Nat.Coprime c_σ D) (hc1 : 1 ≤ c_σ) (hd1 : 1 ≤ d_σ)
    (hcd : c_σ * d_σ = 1 + q₀ * D)
    (hMc : orbitMOdd M c ∣ (c_σ - 1)) (hMd : orbitMOdd M c ∣ (d_σ - 1)) (hMD : orbitMOdd M c ∣ D)
    (hPc : primeToPNorm p 𝔫 ∣ (c_σ - 1)) (hPd : primeToPNorm p 𝔫 ∣ (d_σ - 1))
    (hD_clear : ∃ zD ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F),
      (D : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 ^ 2 /
          ((γ : Matrix (Fin 2) (Fin 2) F) 0 0 * (γ.det : F))) = ((2 * orbitMOdd M c : ℕ) : F) * zD) :
    ∀ τ : HilbertHalfSpace F,
      (M.X c).ηU (galShiftedMat γ hα D c_σ d_σ q₀ hcd • τ) = (M.X c).ηU (γ • τ) ∧
      ∀ t : MuTorsIdx P 𝔫 c,
        rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t)
            (galShiftedMat γ hα D c_σ d_σ q₀ hcd • τ) =
          rmTorsionComplexPt M 𝔫 c (muTorsToTorsIdx P 𝔫 c t) (γ • τ) := by
  intro τ
  set δg : GL (Fin 2) F := galShiftedMat γ hα D c_σ d_σ q₀ hcd * γ⁻¹
  obtain ⟨hdet, h00e, h01e, h10e, h11e⟩ := deltaGal_entries γ hα D c_σ d_σ q₀ hcd
  obtain ⟨hbc_P, hαβ_per, hgδ_perP⟩ := isPUnramCuspMat_ratios hP
  have hbc_one : (γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ.det : F) ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.coeIdeal_le_one hbc_P
  obtain ⟨x_bc, hx_bc⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hbc_one
  have hx_bc_P : x_bc ∈ (pPartIdeal p 𝔫).1 := by
    have := hbc_P; rw [← hx_bc, FractionalIdeal.mem_coeIdeal] at this
    obtain ⟨y, hy, hyx⟩ := this
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) F hyx) ▸ hy
  have hc_odd : Odd c_σ := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ c_σ := fun h ↦ absurd (Nat.dvd_gcd h hEven.two_dvd) (by rw [hcop.gcd_eq_one]; norm_num)
    omega)
  have hd_odd : Odd d_σ := Nat.odd_iff.mpr (by
    have hnd : ¬ 2 ∣ d_σ := fun h ↦ by
      have h1 : 2 ∣ c_σ * d_σ := dvd_mul_of_dvd_right h c_σ
      have h2 : 2 ∣ q₀ * D := dvd_mul_of_dvd_right hEven.two_dvd q₀
      rw [hcd] at h1; exact absurd ((Nat.dvd_add_left h2).mp h1) (by norm_num)
    omega)
  have h2c : 2 ∣ (c_σ - 1) := by obtain ⟨k, hk⟩ := hc_odd; exact ⟨k, by omega⟩
  have h2d : 2 ∣ (d_σ - 1) := by obtain ⟨k, hk⟩ := hd_odd; exact ⟨k, by omega⟩
  have hc_subF : ((c_σ : F) - 1) = ((c_σ - 1 : ℕ) : F) := by rw [Nat.cast_sub hc1, Nat.cast_one]
  have hd_subF : ((d_σ : F) - 1) = ((d_σ - 1 : ℕ) : F) := by rw [Nat.cast_sub hd1, Nat.cast_one]
  let α' : 𝓞 F := 1 - ((c_σ - 1 : ℕ) : 𝓞 F) * x_bc
  let ε' : 𝓞 F := 1 + (((q₀ * D : ℕ) : 𝓞 F) - ((d_σ - 1 : ℕ) : 𝓞 F)) * x_bc
  have hα'_eq : (δg : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F α' := by
    have h1 : (δg : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 - ((c_σ : F) - 1) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ.det : F)) := by
      linear_combination h00e
    rw [h1, ← hx_bc]; dsimp only [α']; rw [map_sub, map_one, map_mul, map_natCast, Nat.cast_sub hc1]; simp
  have hε'_eq : (δg : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F ε' := by
    have h1 : (δg : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 + (1 - (d_σ : F) + (q₀ : F) * (D : F)) *
        ((γ : Matrix (Fin 2) (Fin 2) F) 0 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 / (γ.det : F)) := by
      linear_combination h11e
    rw [h1, ← hx_bc]; dsimp only [ε']
    rw [map_add, map_one, map_mul, map_sub, map_natCast, map_natCast, Nat.cast_sub hd1, Nat.cast_mul]
    push_cast; ring
  have hmul_scale {I : FractionalIdeal (𝓞 F)⁰ F} {k m : ℕ} (hkm : k ∣ m) {y : F} (hy : y ∈ I) :
      ∃ z : F, (m : F) * y = (k : F) * z ∧ z ∈ I := by
    obtain ⟨q, rfl⟩ := hkm
    refine ⟨(q : F) * y, by push_cast; ring, ?_⟩
    rw [show (q : F) * y = (q : 𝓞 F) • y by rw [Algebra.smul_def, map_natCast]]
    exact Submodule.smul_mem _ _ hy
  have h01_2 : ∃ β' : F, (δg : Matrix (Fin 2) (Fin 2) F) 0 1 = 2 * β' ∧
      β' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨β', hβ', hm⟩ := hmul_scale h2c hαβ_per
    refine ⟨β', ?_, hm⟩; rw [h01e, hc_subF]; simpa using hβ'
  have h01_M : ∃ β₁ : F, (δg : Matrix (Fin 2) (Fin 2) F) 0 1 = ((orbitMOdd M c : ℕ) : F) * β₁ ∧
      β₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨β₁, hβ₁, hm⟩ := hmul_scale hMc hαβ_per
    refine ⟨β₁, ?_, hm⟩; rw [h01e, hc_subF]; exact hβ₁
  obtain ⟨zD, hzD_mem, hzD_eq'⟩ := hD_clear
  have hper_le : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    calc _ ≤ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left FractionalIdeal.coeIdeal_le_one zero_le
      _ = _ := mul_one _
  have hperP_le : (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
      ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    calc _ ≤ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left FractionalIdeal.coeIdeal_le_one zero_le
      _ = _ := mul_one _
  have h10_2 : ∃ δ' : F, (δg : Matrix (Fin 2) (Fin 2) F) 1 0 = 2 * δ' ∧
      δ' ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    obtain ⟨δ₁, hδ₁, hm₁⟩ := hmul_scale h2d (hperP_le hgδ_perP)
    refine ⟨δ₁ - ((q₀ * orbitMOdd M c : ℕ) : F) * zD, ?_, ?_⟩
    · rw [h10e, mul_assoc (q₀ : F), hzD_eq', hd_subF, hδ₁]; push_cast; ring
    · exact Submodule.sub_mem _ hm₁ (by
        rw [show ((q₀ * orbitMOdd M c : ℕ) : F) * zD = ((q₀ * orbitMOdd M c : ℕ) : 𝓞 F) • zD by
          rw [Algebra.smul_def, map_natCast]]
        exact Submodule.smul_mem _ _ (hper_le hzD_mem))
  have h10_M : ∃ δ₁ : F, (δg : Matrix (Fin 2) (Fin 2) F) 1 0 = ((orbitMOdd M c : ℕ) : F) * δ₁ ∧
      δ₁ ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    obtain ⟨δ₁, hδ₁, hm₁⟩ := hmul_scale hMd (hperP_le hgδ_perP)
    refine ⟨δ₁ - ((2 * q₀ : ℕ) : F) * zD, ?_, ?_⟩
    · rw [h10e, mul_assoc (q₀ : F), hzD_eq', hd_subF, hδ₁]; push_cast; ring
    · exact Submodule.sub_mem _ hm₁ (by
        rw [show ((2 * q₀ : ℕ) : F) * zD = ((2 * q₀ : ℕ) : 𝓞 F) • zD by rw [Algebra.smul_def, map_natCast]]
        exact Submodule.smul_mem _ _ (hper_le hzD_mem))
  have hnorm_primeToP : (primeToPNorm p 𝔫 : 𝓞 F) ∈ (primeToPPartIdeal p 𝔫).1 := by
    have hdvd : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ primeToPNorm p 𝔫 := by
      have hm := congrArg (fun x : (Ideal (𝓞 F))⁰ ↦ Ideal.absNorm x.1) (ideal_eq_primeToP_mul_pPart p 𝔫).1
      rw [Submonoid.coe_mul, map_mul] at hm
      have h1 : Ideal.absNorm (primeToPPartIdeal p 𝔫).1 ∣ pPartNorm p 𝔫 * primeToPNorm p 𝔫 := by
        rw [pPartNorm_mul_primeToPNorm]; exact ⟨Ideal.absNorm (pPartIdeal p 𝔫).1, by simpa [torsNorm] using hm⟩
      exact ((ideal_eq_primeToP_mul_pPart p 𝔫).2.1.pow_right _).dvd_of_dvd_mul_left h1
    obtain ⟨k, hk⟩ := hdvd
    rw [hk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  have h10_n : (δg : Matrix (Fin 2) (Fin 2) F) 1 0 ∈
      (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [h10e, mul_assoc (q₀ : F), hzD_eq', hd_subF]
    have ht1 : ((d_σ - 1 : ℕ) : F) * ((γ : Matrix (Fin 2) (Fin 2) F) 1 0 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 /
        (γ.det : F)) ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      have hpr_mem : ((d_σ - 1 : ℕ) : F) ∈ ((primeToPPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) := by
        obtain ⟨q, hq⟩ := hPd
        rw [hq, Nat.cast_mul]
        exact (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr
          ⟨(primeToPNorm p 𝔫 : 𝓞 F) * (q : 𝓞 F), Ideal.mul_mem_right _ _ hnorm_primeToP, by simp⟩
      have hmul := FractionalIdeal.mul_mem_mul hpr_mem hgδ_perP
      have hfac : ((primeToPPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F) *
          ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * ((pPartIdeal p 𝔫).1 : FractionalIdeal (𝓞 F)⁰ F)) =
          (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
        rw [mul_left_comm, ← FractionalIdeal.coeIdeal_mul,
          ← Submonoid.coe_mul, ← (ideal_eq_primeToP_mul_pPart p 𝔫).1]
      rwa [hfac] at hmul
    have ht2 : (q₀ : F) * (((2 * orbitMOdd M c : ℕ) : F) * zD) ∈
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (q₀ : F) * (((2 * orbitMOdd M c : ℕ) : F) * zD) =
          ((q₀ * (2 * orbitMOdd M c) : ℕ) : 𝓞 F) • zD by rw [Algebra.smul_def, map_natCast]; push_cast; ring]
      exact Submodule.smul_mem _ _ hzD_mem
    exact Submodule.sub_mem _ ht1 ht2
  have hαM : α' - 1 ∈ Ideal.span {((orbitMOdd M c : ℕ) : 𝓞 F)} := by
    obtain ⟨q, hq⟩ := hMc; rw [Ideal.mem_span_singleton]
    refine ⟨-((q : 𝓞 F) * x_bc), ?_⟩; dsimp only [α']; rw [hq, Nat.cast_mul]; ring
  have hεM : ε' - 1 ∈ Ideal.span {((orbitMOdd M c : ℕ) : 𝓞 F)} := by
    obtain ⟨q1, hq1⟩ := hMD; obtain ⟨q2, hq2⟩ := hMd; rw [Ideal.mem_span_singleton]
    refine ⟨(((q₀ * q1 : ℕ) : 𝓞 F) - (q2 : 𝓞 F)) * x_bc, ?_⟩
    dsimp only [ε']; rw [hq1, hq2]; push_cast; ring
  have hα_n : α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1) ∈ 𝔫.1 := by
    have h1 : α' - 1 ∈ 𝔫.1 := by
      rw [show α' - 1 = -(((c_σ - 1 : ℕ) : 𝓞 F) * x_bc) by dsimp only [α']; ring]
      refine 𝔫.1.neg_mem ?_
      rw [congrArg Subtype.val (ideal_eq_primeToP_mul_pPart p 𝔫).1]
      obtain ⟨q, hq⟩ := hPc
      have hpr : ((c_σ - 1 : ℕ) : 𝓞 F) ∈ (primeToPPartIdeal p 𝔫).1 := by
        rw [hq, Nat.cast_mul]; exact Ideal.mul_mem_right _ _ hnorm_primeToP
      exact Ideal.mul_mem_mul hpr hx_bc_P
    rw [show α' - crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1) = (α' - 1) - (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1) - 1) by ring]
    exact 𝔫.1.sub_mem h1 (by rw [map_one]; exact crtRep_one_sub_mem p 𝔫)
  have h01_bnd : (δg : Matrix (Fin 2) (Fin 2) F) 0 1 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨β', hβ', hm⟩ := h01_2; rw [hβ']
    simpa [Algebra.smul_def, map_ofNat] using
      Submodule.smul_mem ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (2 : 𝓞 F) hm
  have h10_bnd : (δg : Matrix (Fin 2) (Fin 2) F) 1 0 ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
    obtain ⟨δ', hδ', hm⟩ := h10_2; rw [hδ']
    simpa [Algebra.smul_def, map_ofNat] using
      Submodule.smul_mem (((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F) (2 : 𝓞 F) hm
  have hinv := rm_fiber_invariance_of_orbitScaleGamma M 𝔫 c 1 hdet hα'_eq hε'_eq h01_bnd h10_bnd
    h01_2 h10_2 hαM hεM h01_M h10_M h10_n hα_n (γ • τ)
  have hsmul : δg • (γ • τ) = galShiftedMat γ hα D c_σ d_σ q₀ hcd • τ := by
    rw [← gl2_mul_smul]; dsimp only [δg]; simp [mul_assoc]
  rw [hsmul] at hinv
  refine ⟨hinv.1, fun t ↦ ?_⟩
  have ht := (hinv.2 t).symm
  rwa [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one] at ht

end DeltaGalFiberInvariance

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
