module

public import Lib.HilbertModularForms.Eisenstein.Analytic.CuspCInftyChar
public import Lib.HilbertModularForms.Geometry.Engine.CuspPUnramBasis
public import Lib.HilbertModularForms.Geometry.Engine.RatHMFClauses12
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspSheavesCuspLabel
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.Contracts
import Lib.HilbertModularForms.Geometry.Engine.RatModularCurveEngine
import Lib.HilbertModularForms.Silliman.CuspHelper
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Adelic Cusp Helpers for `SL(2, ℤ)` Representatives over `ℚ` (`g = 1`)

Basic identities connecting `SL(2, ℤ)` matrices and `Γ₁(N)`-cusp orbits to adelic cusps
`AdelicCusp ℚ 𝔫`, `CuspPUnram p 𝔫`, and `borelSign` under `ratDefaultPolData`.
-/

@[expose] public section

noncomputable section

open CongruenceSubgroup IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Matrix.SpecialLinearGroup NumberField TauCeti
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open scoped Matrix MatrixGroups nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section Helpers

lemma rat_componentRep_default (c : NarrowClassGroup ℚ) :
    componentRep ratDefaultPolData c = 1 := by
  apply Units.ext; apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> simp [componentRep, ratDefaultPolData, diagGL]

/-- Adelic matrix `diagEmb (mapGL ℚ A)⁻¹ ∈ GL₂(𝔸ᶠ_ℚ)` corresponding to `A ∈ SL(2, ℤ)`. -/
def sl2zToAdelicGL (A : SL(2, ℤ)) : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ] :=
  diagEmb (mapGL ℚ A)⁻¹

/-- Classical cusp representative `(mapGL ℚ A, 1)` over `ℚ` attached to `A ∈ SL(2, ℤ)`. -/
def sl2zToCuspRep (A : SL(2, ℤ)) : CuspRep ℚ where
  mat := mapGL ℚ A
  det_pos := by simp [mem_GL2Plus_iff]
  cl := 1

lemma cuspRepToGL_sl2zToCuspRep (A : SL(2, ℤ)) :
    cuspRepToGL ratDefaultPolData (sl2zToCuspRep A) = sl2zToAdelicGL A := by
  simp [cuspRepToGL, sl2zToCuspRep, sl2zToAdelicGL, rat_componentRep_default]

lemma rat_int_dvd_iff_span_dvd {a b : ℤ} :
    a ∣ b ↔ Ideal.span {(a : 𝓞 ℚ)} ∣ Ideal.span {(b : 𝓞 ℚ)} := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨(k : 𝓞 ℚ), by push_cast; rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨Rat.ringOfIntegersEquiv x, ?_⟩
    have h := congrArg Rat.ringOfIntegersEquiv hx
    simpa [map_mul, map_intCast] using h

lemma rat_span_nat_mem_nonZeroDivisors {n : ℕ} (hn : n ≠ 0) :
    Ideal.span {(n : 𝓞 ℚ)} ∈ (Ideal (𝓞 ℚ))⁰ :=
  mem_nonZeroDivisors_of_ne_zero <| by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.mpr hn

lemma rat_pPartIdeal_eq_span_pe {p pe m : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) :
    (pPartIdeal p 𝔫).1 = Ideal.span {(pe : 𝓞 ℚ)} := by
  classical
  have hNpos : 0 < pe * m := hN ▸ (rat_ideal_eq_span_absNorm 𝔫).2
  have hpe0 : pe ≠ 0 := (Nat.pos_of_mul_pos_right hNpos).ne'
  have hm0 : m ≠ 0 := (Nat.pos_of_mul_pos_left hNpos).ne'
  let 𝔓₀ : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(pe : 𝓞 ℚ)}, rat_span_nat_mem_nonZeroDivisors hpe0⟩
  let 𝔪₀ : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(m : 𝓞 ℚ)}, rat_span_nat_mem_nonZeroDivisors hm0⟩
  have h𝔫_eq : 𝔫 = 𝔓₀ * 𝔪₀ := Subtype.ext <| by
    change 𝔫.1 = Ideal.span {(pe : 𝓞 ℚ)} * Ideal.span {(m : 𝓞 ℚ)}
    rw [(rat_ideal_eq_span_absNorm 𝔫).1, hN, Nat.cast_mul, Ideal.span_singleton_mul_span_singleton]
  have hexp_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (narrowRayModulus (pPartIdeal p 𝔫)).exponent v = (narrowRayModulus 𝔓₀).exponent v := by
    intro v
    rw [pPartIdeal, narrowRayModulus_exponent_prod_pow]
    by_cases hvp : (p : 𝓞 ℚ) ∈ v.asIdeal
    · have hvm : (m : 𝓞 ℚ) ∉ v.asIdeal := fun hmem ↦ by
        obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr hcop)
        have h1 : (1 : 𝓞 ℚ) ∈ v.asIdeal := by
          have heq : (a : 𝓞 ℚ) * (m : 𝓞 ℚ) + (b : 𝓞 ℚ) * (p : 𝓞 ℚ) = 1 := by exact_mod_cast hab
          exact heq ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hmem)
            (v.asIdeal.mul_mem_left _ hvp)
        exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      have hnot_m : v ∉ (narrowRayModulus 𝔪₀).support := fun hs ↦
        hvm (Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff _ v).mp hs))
      have hm_exp : (narrowRayModulus 𝔪₀).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hnot_m)
      have hsum : (narrowRayModulus 𝔫).exponent v = (narrowRayModulus 𝔓₀).exponent v := by
        rw [h𝔫_eq, narrowRayModulus_exponent_mul, hm_exp, add_zero]
      split_ifs with hf
      · exact hsum
      · have hns : v ∉ (narrowRayModulus 𝔫).support := fun hs ↦
          hf (Finset.mem_filter.mpr ⟨hs, hvp⟩)
        have hn0 : (narrowRayModulus 𝔫).exponent v = 0 :=
          not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hns)
        exact (hn0.symm.trans hsum)
    · have hnot_pe : (pe : 𝓞 ℚ) ∉ v.asIdeal := by
        obtain ⟨e, rfl⟩ := hpe_pow
        rw [Nat.cast_pow]
        exact fun hmem ↦ hvp (v.isPrime.mem_of_pow_mem e hmem)
      have hnot_s : v ∉ (narrowRayModulus 𝔓₀).support := fun hs ↦
        hnot_pe (Ideal.dvd_span_singleton.mp ((Modulus.mem_support_iff _ v).mp hs))
      have hpe_exp : (narrowRayModulus 𝔓₀).exponent v = 0 :=
        not_ne_iff.mp ((Modulus.mem_support_iff_exponent_ne_zero _ v).not.mp hnot_s)
      split_ifs with hf
      · exact absurd (Finset.mem_filter.mp hf).2 hvp
      · exact hpe_exp.symm
  exact le_antisymm
    (Ideal.le_of_dvd (narrowRayModulus_dvd_of_exponent_le fun v ↦ (hexp_eq v).symm.le))
    (Ideal.le_of_dvd (narrowRayModulus_dvd_of_exponent_le fun v ↦ (hexp_eq v).le))

lemma rat_hpos_of_hpe {p pe m : ℕ} [Fact p.Prime] [NeZero pe] {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hpe : p ∣ pe ∧ (p = 2 → 4 ∣ pe)) (hN : Ideal.absNorm 𝔫.1 = pe * m) :
    ∀ u : (𝓞 ℚ)ˣ, (u : 𝓞 ℚ) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 ℚ) : ℚ) := by
  intro u hu
  rw [rat_pPartIdeal_eq_span_pe hpe_pow hcop hN, Ideal.mem_span_singleton] at hu
  rcases Int.isUnit_iff.mp (u.isUnit.map Rat.ringOfIntegersEquiv) with h1 | hm1
  · have hu1 : (u : 𝓞 ℚ) = 1 := Rat.ringOfIntegersEquiv.injective (by simpa using h1)
    simp [hu1]
  · have hum1 : (u : 𝓞 ℚ) = -1 := Rat.ringOfIntegersEquiv.injective (by simpa using hm1)
    rw [hum1] at hu
    obtain ⟨x, hx⟩ := hu
    have hz : (-2 : ℤ) = (pe : ℤ) * Rat.ringOfIntegersEquiv x := by
      have h := congrArg Rat.ringOfIntegersEquiv hx
      simpa [map_sub, map_neg, map_one, map_mul, map_natCast] using h
    have hdvd2 : pe ∣ 2 := by
      have : (pe : ℤ) ∣ (2 : ℤ) := ⟨-Rat.ringOfIntegersEquiv x, by linarith⟩
      exact Int.natCast_dvd_natCast.mp this
    exact absurd (Nat.le_of_dvd (by decide) hdvd2)
      (by have := three_le_pe_of_hpe (Fact.out : p.Prime) hpe; omega)

lemma cuspB_sl2zToCuspRep (A : SL(2, ℤ)) :
    (cuspB ratDefaultPolData (sl2zToCuspRep A) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = 1 := by
  have hper : periodIdeal ratDefaultPolData 1 = 1 := rat_periodIdeal_eq_one ratDefaultPolData rfl
  have ha : (sl2zToCuspRep A).a = ((A 0 0 : ℤ) : ℚ) := rfl
  have hc : (sl2zToCuspRep A).c = ((A 1 0 : ℤ) : ℚ) := rfl
  have hB_def : (cuspB ratDefaultPolData (sl2zToCuspRep A) : FractionalIdeal (𝓞 ℚ)⁰ ℚ) =
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((A 0 0 : ℤ) : ℚ) ⊔
        FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ ((A 1 0 : ℤ) : ℚ) := by
    change FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (sl2zToCuspRep A).a ⊔
      FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (sl2zToCuspRep A).c *
        (periodIdeal ratDefaultPolData 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = _
    rw [ha, hc, hper, Units.val_one, mul_one]
  rw [hB_def]
  refine le_antisymm (sup_le ?_ ?_) ?_
  · rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff]
    exact ⟨(A 0 0 : 𝓞 ℚ), by simp⟩
  · rw [FractionalIdeal.spanSingleton_le_iff_mem, FractionalIdeal.mem_one_iff]
    exact ⟨(A 1 0 : 𝓞 ℚ), by simp⟩
  · rw [FractionalIdeal.one_le]
    have hdet : ((A 1 1 : ℤ) : ℚ) * ((A 0 0 : ℤ) : ℚ) +
        ((-A 0 1 : ℤ) : ℚ) * ((A 1 0 : ℤ) : ℚ) = 1 := by
      have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact A.det_coe
      have hdq : ((A 0 0 * A 1 1 - A 0 1 * A 1 0 : ℤ) : ℚ) = 1 := by exact_mod_cast hd
      push_cast at hdq ⊢; linarith
    rw [← hdet]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · exact (FractionalIdeal.mem_spanSingleton (S := (𝓞 ℚ)⁰)).mpr
        ⟨(A 1 1 : 𝓞 ℚ), by simp [Algebra.smul_def]⟩
    · exact (FractionalIdeal.mem_spanSingleton (S := (𝓞 ℚ)⁰)).mpr
        ⟨(-A 0 1 : 𝓞 ℚ), by simp [Algebra.smul_def]⟩

lemma cuspC_sl2zToCuspRep (A : SL(2, ℤ)) :
    cuspC ratDefaultPolData (sl2zToCuspRep A) = Ideal.span {(A 1 0 : 𝓞 ℚ)} := by
  have hper : periodIdeal ratDefaultPolData 1 = 1 := rat_periodIdeal_eq_one ratDefaultPolData rfl
  have hB : cuspB ratDefaultPolData (sl2zToCuspRep A) = 1 := Units.ext (cuspB_sl2zToCuspRep A)
  have hc : (sl2zToCuspRep A).c = ((A 1 0 : ℤ) : ℚ) := rfl
  ext x
  change algebraMap (𝓞 ℚ) ℚ x ∈
    (FractionalIdeal.spanSingleton (𝓞 ℚ)⁰ (sl2zToCuspRep A).c *
      (periodIdeal ratDefaultPolData 1 : FractionalIdeal (𝓞 ℚ)⁰ ℚ) *
      ((cuspB ratDefaultPolData (sl2zToCuspRep A))⁻¹ : FractionalIdeal (𝓞 ℚ)⁰ ℚ) :
        FractionalIdeal (𝓞 ℚ)⁰ ℚ) ↔ x ∈ Ideal.span {(A 1 0 : 𝓞 ℚ)}
  rw [hc, hper, hB, Units.val_one, inv_one, mul_one, mul_one,
    FractionalIdeal.mem_spanSingleton, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r, IsFractionRing.injective (𝓞 ℚ) ℚ ?_⟩
    rw [map_mul, map_intCast, mul_comm, ← Algebra.smul_def, hr]
  · rintro ⟨r, rfl⟩
    exact ⟨r, by rw [Algebra.smul_def, map_mul, map_intCast, mul_comm]⟩

lemma mkAdelicCusp_sl2zToAdelicGL_mem_CuspPUnram_iff {p pe m : ℕ} {𝔫 : (Ideal (𝓞 ℚ))⁰}
    (hpe_pow : ∃ e : ℕ, pe = p ^ e) (hcop : Nat.Coprime m p)
    (hN : Ideal.absNorm 𝔫.1 = pe * m) (A : SL(2, ℤ)) :
    mkAdelicCusp 𝔫 (sl2zToAdelicGL A) ∈ CuspPUnram p 𝔫 ↔ (pe : ℤ) ∣ A 1 0 := by
  have hNpos : 0 < pe * m := hN ▸ (rat_ideal_eq_span_absNorm 𝔫).2
  have hm0 : m ≠ 0 := (Nat.pos_of_mul_pos_left hNpos).ne'
  have hpPart := rat_pPartIdeal_eq_span_pe hpe_pow hcop hN
  let 𝔪₀ : (Ideal (𝓞 ℚ))⁰ := ⟨Ideal.span {(m : 𝓞 ℚ)}, rat_span_nat_mem_nonZeroDivisors hm0⟩
  have hmul : 𝔪₀ * pPartIdeal p 𝔫 = 𝔫 := Subtype.ext <| by
    change Ideal.span {(m : 𝓞 ℚ)} * (pPartIdeal p 𝔫).1 = 𝔫.1
    rw [hpPart, Ideal.span_singleton_mul_span_singleton, (rat_ideal_eq_span_absNorm 𝔫).1,
      hN, Nat.cast_mul, mul_comm]
  have hto : (sl2zToCuspRep A).toCusp ratDefaultPolData 𝔫 = mkAdelicCusp 𝔫 (sl2zToAdelicGL A) :=
    congrArg (mkAdelicCusp 𝔫) (cuspRepToGL_sl2zToCuspRep A)
  rw [← hto, CuspPUnram]
  have hiff := cInftySet_iff_dvd_cuspC ratDefaultPolData 𝔪₀ (pPartIdeal p 𝔫) (sl2zToCuspRep A)
  rw [hmul, hpPart, cuspC_sl2zToCuspRep] at hiff
  rw [hiff, rat_int_dvd_iff_span_dvd, Int.cast_natCast]

lemma rat_mapGL_eq_of_toGLReal_eq {γ : GL (Fin 2) ℚ} {h : SL(2, ℤ)}
    (heq : toGLReal Rat.infinitePlace γ = mapGL ℝ h) : γ = mapGL ℚ h := by
  apply Units.ext; apply Matrix.ext; intro i j
  apply (realEmb Rat.infinitePlace).injective
  have hij := congrArg (fun M : GL (Fin 2) ℝ ↦ (M : Matrix (Fin 2) (Fin 2) ℝ) i j) heq
  change realEmb Rat.infinitePlace ((γ : Matrix (Fin 2) (Fin 2) ℚ) i j) =
    (((h i j : ℤ) : ℝ)) at hij
  rw [hij, show (mapGL ℚ h : Matrix (Fin 2) (Fin 2) ℚ) i j = ((h i j : ℤ) : ℚ) by
    simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]]
  simp [realEmb]

lemma rat_toGLReal_mapGL (h : SL(2, ℤ)) :
    toGLReal Rat.infinitePlace (mapGL ℚ h) = mapGL ℝ h := by
  apply Units.ext; apply Matrix.ext; intro i j
  simp [toGLReal, realEmb, Matrix.SpecialLinearGroup.mapGL_coe_matrix]

lemma rat_gl2plus_mem_Gamma1_of_diagEmb_mem_K1 {𝔫 : (Ideal (𝓞 ℚ))⁰} {γ : GL (Fin 2) ℚ}
    (hγ : γ ∈ GL2Plus ℚ) (hK : diagEmb γ ∈ K1 𝔫) :
    ∃ h ∈ Gamma1 (Ideal.absNorm 𝔫.1), γ = mapGL ℚ h := by
  have hmem : γ ∈ Gamma ratDefaultPolData 𝔫 1 :=
    ⟨hγ, ⟨diagEmb γ, hK, by simp [rat_componentRep_default]⟩⟩
  obtain ⟨h, hh, hgl⟩ := (rat_mem_gamma_iff_mem_gamma1 ratDefaultPolData rfl 𝔫 γ).mp hmem
  exact ⟨h, hh, rat_mapGL_eq_of_toGLReal_eq hgl⟩

lemma rat_diagEmb_mapGL_mem_K1_of_mem_Gamma1 {𝔫 : (Ideal (𝓞 ℚ))⁰} {h : SL(2, ℤ)}
    (hh : h ∈ Gamma1 (Ideal.absNorm 𝔫.1)) :
    diagEmb (mapGL ℚ h) ∈ K1 𝔫 := by
  have hmem : mapGL ℚ h ∈ Gamma ratDefaultPolData 𝔫 1 :=
    (rat_mem_gamma_iff_mem_gamma1 ratDefaultPolData rfl 𝔫 (mapGL ℚ h)).mpr
      ⟨h, hh, rat_toGLReal_mapGL h⟩
  obtain ⟨u, hu, heq⟩ := hmem.2
  rw [← heq]; simpa [rat_componentRep_default] using hu

private lemma sl2z_T_zpow_mem_BorelPlus (j : ℤ) :
    mapGL ℚ (ModularGroup.T ^ j) ∈ BorelPlus ℚ :=
  ⟨by simp [mem_GL2Plus_iff], by simp⟩

private lemma sl2z_neg_T_zpow_mem_BorelPlus (j : ℤ) :
    mapGL ℚ (-(ModularGroup.T ^ j)) ∈ BorelPlus ℚ :=
  ⟨by simp [mem_GL2Plus_iff], by simp⟩

lemma borelSign_mapGL_T_zpow (k : ℤ) (R : Type*) [Ring R] (j : ℤ) :
    borelSign k R (mapGL ℚ (ModularGroup.T ^ j)) = 1 := by
  unfold borelSign; simp

lemma borelSign_mapGL_neg_T_zpow {k : ℤ} (hk : Odd k) (R : Type*) [Ring R] (j : ℤ) :
    borelSign k R (mapGL ℚ (-(ModularGroup.T ^ j))) = -1 := by
  unfold borelSign
  have hne : ¬ Even k := Int.not_even_iff_odd.mpr hk
  have hnp : ¬ (0 : ℚ) < -1 := by norm_num
  simp [hne, hnp]

lemma sl2zToAdelicGL_decomp_of_cuspOrbit_eq {𝔫 : (Ideal (𝓞 ℚ))⁰} {N : ℕ} [NeZero N]
    (hN : Ideal.absNorm 𝔫.1 = N) (hN3 : 3 ≤ N) (A₁ A₂ : SL(2, ℤ))
    (hreg : ¬ (N = 4 ∧ (2 : ℤ) ∣ A₂ 1 0 ∧ ¬ (4 : ℤ) ∣ A₂ 1 0))
    (horb : (Gamma1 N).cuspOrbitOfSL2Z A₁ = (Gamma1 N).cuspOrbitOfSL2Z A₂) :
    ∃ (b : GL (Fin 2) ℚ) (u : GL (Fin 2) 𝔸ᶠ[𝓞 ℚ, ℚ]),
      b ∈ BorelPlus ℚ ∧ u ∈ K1 𝔫 ∧
      sl2zToAdelicGL A₁ = diagEmb b * sl2zToAdelicGL A₂ * u ∧
      ∀ {k : ℤ} (_hk : Odd k) (R : Type*) [Ring R],
        borelSign k R b = ((cuspSgn N A₁ A₂ : ℤ) : R) := by
  obtain ⟨h, j, hh, hrel⟩ := exists_gamma1_mul_T_of_cuspOrbit_eq hN3 A₁ A₂ hreg horb
  have hu : diagEmb (mapGL ℚ h⁻¹) ∈ K1 𝔫 :=
    rat_diagEmb_mapGL_mem_K1_of_mem_Gamma1 (hN.symm ▸ inv_mem hh)
  by_cases hs : cuspSgn N A₁ A₂ = 1
  · rw [ite_eq_left hs] at hrel
    have hinv : A₁⁻¹ = ModularGroup.T ^ (-j) * A₂⁻¹ * h⁻¹ := by
      rw [hrel, mul_inv_rev, mul_inv_rev, ← zpow_neg, mul_assoc]
    refine ⟨mapGL ℚ (ModularGroup.T ^ (-j)), diagEmb (mapGL ℚ h⁻¹),
      sl2z_T_zpow_mem_BorelPlus (-j), hu, ?_, fun _ R _ ↦ ?_⟩
    · simp only [sl2zToAdelicGL, ← map_inv (mapGL ℚ), hinv, map_mul, mul_assoc]
    · rw [hs, borelSign_mapGL_T_zpow]; simp
  · have hsm : cuspSgn N A₁ A₂ = -1 := (Int.units_eq_one_or _).resolve_left hs
    rw [ite_eq_right hs] at hrel
    have hinv : A₁⁻¹ = -(ModularGroup.T ^ (-j)) * A₂⁻¹ * h⁻¹ := by
      have hneg_inv : (-A₂)⁻¹ = (-1 : SL(2, ℤ)) * A₂⁻¹ := by
        rw [show -A₂ = A₂ * (-1 : SL(2, ℤ)) by simp, mul_inv_rev, inv_neg, inv_one]
      rw [hrel, mul_inv_rev, mul_inv_rev, hneg_inv, ← zpow_neg]
      simp [mul_assoc]
    refine ⟨mapGL ℚ (-(ModularGroup.T ^ (-j))), diagEmb (mapGL ℚ h⁻¹),
      sl2z_neg_T_zpow_mem_BorelPlus (-j), hu, ?_, fun hk R _ ↦ ?_⟩
    · simp only [sl2zToAdelicGL, ← map_inv (mapGL ℚ), hinv, map_mul, mul_assoc]
    · rw [hsm, borelSign_mapGL_neg_T_zpow hk]; simp

private lemma sl2z_mul_T_zpow_row1 (A : SL(2, ℤ)) (j : ℤ) :
    (A * ModularGroup.T ^ j) 1 0 = A 1 0 ∧ (A * ModularGroup.T ^ j) 1 1 = A 1 1 + j * A 1 0 := by
  constructor
  · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]; simp
  · rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two, _root_.ModularGroup.coe_T_zpow]
    simp [add_comm, mul_comm]

private lemma sl2z_upper_eq_T_zpow_or_neg (s : SL(2, ℤ)) (hs : s 1 0 = 0) :
    (∃ j : ℤ, s = ModularGroup.T ^ j) ∨ (∃ j : ℤ, s = -(ModularGroup.T ^ j)) := by
  have hdet : s 0 0 * s 1 1 = 1 := by
    have hd := s.det_coe; rw [Matrix.det_fin_two] at hd
    change s 0 0 * s 1 1 - s 0 1 * s 1 0 = 1 at hd
    rwa [hs, mul_zero, sub_zero] at hd
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hdet with ⟨h00, h11⟩ | ⟨h00, h11⟩
  · left; refine ⟨s 0 1, ?_⟩
    apply Subtype.ext; apply Matrix.ext; intro i j
    rw [_root_.ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hs]
  · right; refine ⟨-s 0 1, ?_⟩
    apply Subtype.ext; apply Matrix.ext; intro i j
    rw [coe_neg, _root_.ModularGroup.coe_T_zpow]
    fin_cases i <;> fin_cases j <;> simp [h00, h11, hs]

lemma mkAdelicCusp_sl2zToAdelicGL_eq_iff {𝔫 : (Ideal (𝓞 ℚ))⁰} {N : ℕ} [NeZero N]
    (hN : Ideal.absNorm 𝔫.1 = N) (A₁ A₂ : SL(2, ℤ)) :
    mkAdelicCusp 𝔫 (sl2zToAdelicGL A₁) = mkAdelicCusp 𝔫 (sl2zToAdelicGL A₂) ↔
      (Gamma1 N).cuspOrbitOfSL2Z A₁ = (Gamma1 N).cuspOrbitOfSL2Z A₂ := by
  constructor
  · intro heq
    obtain ⟨b, hb, u, hu, hbu⟩ := Quotient.exact heq
    let γ : GL (Fin 2) ℚ := mapGL ℚ A₁ * b⁻¹ * (mapGL ℚ A₂)⁻¹
    have hγ_pos : γ ∈ GL2Plus ℚ :=
      mul_mem (mul_mem (by simp [mem_GL2Plus_iff]) (inv_mem hb.1))
        (inv_mem (by simp [mem_GL2Plus_iff]))
    have hγ_eq : diagEmb γ = u := by
      dsimp only [γ]; simp only [map_mul, map_inv]
      change diagEmb (mapGL ℚ A₁) * (diagEmb b)⁻¹ * sl2zToAdelicGL A₂ = u
      rw [hbu, sl2zToAdelicGL, map_inv]; group
    obtain ⟨h, hh, hγh⟩ := rat_gl2plus_mem_Gamma1_of_diagEmb_mem_K1 hγ_pos (hγ_eq.symm ▸ hu)
    rw [hN] at hh
    let s : SL(2, ℤ) := A₁⁻¹ * h * A₂
    have hs_eq : mapGL ℚ s = b⁻¹ := by
      have hm : mapGL ℚ h = mapGL ℚ A₁ * b⁻¹ * (mapGL ℚ A₂)⁻¹ := hγh.symm
      dsimp only [s]; simp only [map_mul, map_inv, hm]; group
    have hs10 : s 1 0 = 0 := Int.cast_injective (α := ℚ) <| by
      have h10 := (inv_mem hb).2
      rw [← hs_eq] at h10
      simpa [Matrix.SpecialLinearGroup.mapGL_coe_matrix] using h10
    have hhA : h * A₂ = A₁ * s := by dsimp only [s]; group
    obtain ⟨_, hh11, hh10⟩ := (Gamma1_mem N h).mp hh
    have hrow0 : (((h * A₂) 1 0 : ℤ) : ZMod N) = (A₂ 1 0 : ℤ) := by
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; simp [hh10, hh11]
    have hrow1 : (((h * A₂) 1 1 : ℤ) : ZMod N) = (A₂ 1 1 : ℤ) := by
      rw [coe_mul, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; simp [hh10, hh11]
    rw [cuspOrbitOfSL2Z_Gamma1_eq_iff]
    rcases sl2z_upper_eq_T_zpow_or_neg s hs10 with ⟨j, hsj⟩ | ⟨j, hsj⟩
    · refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
      · rw [← hrow0, hhA, hsj, (sl2z_mul_T_zpow_row1 A₁ j).1]
      · rw [← hrow1, hhA, hsj, (sl2z_mul_T_zpow_row1 A₁ j).2]; push_cast; rfl
    · refine ⟨j, Or.inr ⟨?_, ?_⟩⟩
      · rw [← hrow0, hhA, hsj, mul_neg, coe_neg, Matrix.neg_apply, (sl2z_mul_T_zpow_row1 A₁ j).1]
        push_cast; rfl
      · rw [← hrow1, hhA, hsj, mul_neg, coe_neg, Matrix.neg_apply, (sl2z_mul_T_zpow_row1 A₁ j).2]
        push_cast; ring
  · intro horb
    rw [cuspOrbitOfSL2Z_Gamma1_eq_iff] at horb
    obtain ⟨j, ⟨hc, hd⟩ | ⟨hc, hd⟩⟩ := horb
    · let h : SL(2, ℤ) := A₂ * (A₁ * ModularGroup.T ^ j)⁻¹
      have hh : h ∈ Gamma1 N := mul_inv_mem_Gamma1_iff_dvd_sub.mpr
        ⟨by rw [(sl2z_mul_T_zpow_row1 A₁ j).1, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hc,
         by rw [(sl2z_mul_T_zpow_row1 A₁ j).2, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hd⟩
      have hA₂ : A₂⁻¹ = ModularGroup.T ^ (-j) * A₁⁻¹ * h⁻¹ := by
        dsimp only [h]; rw [mul_inv_rev, inv_inv]; group
      refine Quotient.sound ⟨mapGL ℚ (ModularGroup.T ^ (-j)), sl2z_T_zpow_mem_BorelPlus (-j),
        diagEmb (mapGL ℚ h⁻¹), rat_diagEmb_mapGL_mem_K1_of_mem_Gamma1 (hN.symm ▸ inv_mem hh), ?_⟩
      simp only [sl2zToAdelicGL, ← map_inv (mapGL ℚ), hA₂, map_mul, mul_assoc]
    · let h : SL(2, ℤ) := A₂ * ((-A₁) * ModularGroup.T ^ j)⁻¹
      have hh : h ∈ Gamma1 N := mul_inv_mem_Gamma1_iff_dvd_sub.mpr
        ⟨by rw [(sl2z_mul_T_zpow_row1 (-A₁) j).1, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
              coe_neg, Matrix.neg_apply]; push_cast; exact sub_eq_zero.mpr hc,
         by rw [(sl2z_mul_T_zpow_row1 (-A₁) j).2, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
              coe_neg, Matrix.neg_apply, Matrix.neg_apply]; push_cast; linear_combination hd⟩
      have hA₂ : A₂⁻¹ = -(ModularGroup.T ^ (-j)) * A₁⁻¹ * h⁻¹ := by
        dsimp only [h]; rw [mul_inv_rev, inv_inv]
        simp only [neg_mul, mul_neg, neg_neg, mul_assoc, inv_mul_cancel_left]
        rw [← mul_assoc (ModularGroup.T ^ (-j)), ← zpow_add, neg_add_cancel, zpow_zero, one_mul]
      refine Quotient.sound ⟨mapGL ℚ (-(ModularGroup.T ^ (-j))), sl2z_neg_T_zpow_mem_BorelPlus (-j),
        diagEmb (mapGL ℚ h⁻¹), rat_diagEmb_mapGL_mem_K1_of_mem_Gamma1 (hN.symm ▸ inv_mem hh), ?_⟩
      simp only [sl2zToAdelicGL, ← map_inv (mapGL ℚ), hA₂, map_mul, mul_assoc]

end Helpers

end Lib.HilbertModularForms.Silliman.DegreeOne
