module

public import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.GenericPointData
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ConvergentQSeriesAnalytic
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ClassicalModularQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ComplexCompletionDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelChartComplex
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelTraceDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.TangentSurj
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.CompletedLocIso
import Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction.EvalKerMap
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.ComplexCompletionPrep
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.PoincareCuspDecay
import Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity.SiegelAlgebraicRel
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Siegel Algebraicity and Complex Cotangent Surjectivity

Combines Poincaré-series cotangent surjectivity (`TangentSurj.exists_weight_poincare_cotangent_surj`),
analytic-to-algebraic trace descent (`SiegelTraceDescent.exists_cleared_denom_in_coordRing`),
analytic continuation of convergent `q`-series (`ConvergentQSeriesAnalytic`), and faithfully flat
completion descent (`ComplexCompletionDescent.exists_loc_of_mul_eq_in_formalRingQ0Lat`) to prove
`cotangent_surj_of_siegelCuspAlgebraicity`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry Complex Filter IsLocalRing NumberField Order TauCeti
open TauCeti.AlgebraicGeometry TauCeti.Excellence UpperHalfPlane
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.BaseChange
open Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
open Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCusp
open Lib.HilbertModularForms.Silliman.ConstTerm.FormalCuspFraction
open Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField Topology Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity

section SiegelAlgebraicity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsAdicComplete (maximalIdeal O') O'] {Y : Scheme.{0}} {toBase : Y ⟶ Spec (.of O')}

/-- Complex Siegel uniformization and modular-form package at a formal cusp chart `D`
over an embedding `φ : FractionRing O' →+* ℂ`. -/
structure SiegelCuspAlgebraicityData
    (D : FormalCuspChartData (F := F) O' toBase) (φ : FractionRing O' →+* ℂ)
    (Γ : Subgroup (GL (Fin 2) F))
    (B_ℂ : Type) [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ] where
  E : ExactCuspStabilizer Γ D.L D.M_hi D.hL D.U D.hU D.hUL
  S : SiegelChartComplexData (F := F) Γ B_ℂ
  toB : Γ(Y, D.W) →+* B_ℂ
  qExp_ℂ : B_ℂ →+* FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ
  hqExp_ℂ : ∀ c : ℂ, qExp_ℂ (algebraMap ℂ B_ℂ c) = FormalRingQ0Lat.constHom ℂ c
  hqExp_compat : ∀ a : Γ(Y, D.W),
    qExp_ℂ (toB a) = formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ (D.genericChartHom a)
  hqExp_cleared : ∀ b : B_ℂ,
    ∃ (N_b D_b : FormalQSeries F D.M_hi ℂ) (fN_b fD_b : HilbertHalfSpace F → ℂ),
      D_b ≠ 0 ∧ IsConvergentQSeries N_b fN_b ∧ IsConvergentQSeries D_b fD_b ∧
      D_b * (qExp_ℂ b).1.1 = N_b ∧
      ∀ z : HilbertHalfSpace F, S.Δ z ≠ 0 → fN_b z = fD_b z * S.η z b
  hmax_gen : (FormalRingQ0Lat.augIdeal ℂ).comap qExp_ℂ ≤ (RingHom.ker D.evalHom).map toB
  k₀ : ℕ
  hk₀_pos : 0 < k₀
  hk₀_even : Even (k₀ : ℤ)
  E₀ : HilbertHalfSpace F → ℂ
  hE₀ : ClassicalModularForm Γ (k₀ : ℤ) E₀
  hE₀_unit : IsUnit (classicalModularFormQSeries E hk₀_even hE₀)

private lemma formalRingQ0Lat_pow_val {L : Submodule ℤ F}
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (x : FormalRingQ0Lat L M_hi hL U hU hUL ℂ) (m : ℕ) :
    (x ^ m).1.1 = x.1.1 ^ m := by
  induction m with
  | zero => rfl
  | succ n ih => exact congrArg (· * x.1.1) ih

private lemma sub_constHom_mem_augIdeal_complex {L : Submodule ℤ F}
    {M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {hL : L ≤ ((M_hi : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ}
    {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)}
    {hUL : ∀ u ∈ U, ∀ ν ∈ L, ((u : (𝓞 F)ˣ) : F) * ν ∈ L}
    (t : FormalRingQ0Lat L M_hi hL U hU hUL ℂ) :
    t - FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ t) ∈
      FormalRingQ0Lat.augIdeal ℂ := by
  change FormalRingQ0Lat.constCoeffHom ℂ
    (t - FormalRingQ0Lat.constHom ℂ (FormalRingQ0Lat.constCoeffHom ℂ t)) = 0
  rw [(FormalRingQ0Lat.constCoeffHom ℂ).map_sub]
  change FormalRingQ0Lat.constCoeffHom ℂ t -
    (if PosSupport.zero M_hi = PosSupport.zero M_hi then FormalRingQ0Lat.constCoeffHom ℂ t else 0) = 0
  simp

/-- **Stage 3 Master Theorem (Complex Cotangent Surjectivity from Siegel Algebraicity):**
Given `SiegelCuspAlgebraicityData` at a formal cusp chart `D` with `haug_locus`, the `ℂ`-span of
`maximalIdeal 𝒪_{Y, D.genericPoint}` covers `augIdeal ℂ / (augIdeal ℂ) ^ 2`. -/
theorem cotangent_surj_of_siegelCuspAlgebraicity (hg : 2 ≤ Module.finrank ℚ F)
    [IsLocallyNoetherian Y] (hnorm : IsNormalScheme Y)
    (D : FormalCuspChartData (F := F) O' toBase)
    [D.U.FiniteIndex] (hL_ne : D.L ≠ ⊥)
    (haug_locus :
      let f := formalRingQ0LatAdicLiftHom D.ψ
      let I_aug := FormalRingQ0Lat.augIdeal (L := D.L) (M_hi := D.M_hi) (hL_hi := D.hL)
        (U := D.U) (hU := D.hU) (hUL := D.hUL) O'
      ∀ Q : Ideal D.T, Q.IsPrime → Q.comap f = I_aug.comap f → I_aug ≤ Q)
    (φ : FractionRing O' →+* ℂ)
    {Γ : Subgroup (GL (Fin 2) F)}
    {B_ℂ : Type} [CommRing B_ℂ] [IsDomain B_ℂ] [IsIntegrallyClosed B_ℂ]
    [Algebra ℂ B_ℂ] [Algebra.FiniteType ℂ B_ℂ]
    (A : SiegelCuspAlgebraicityData D φ Γ B_ℂ) :
    letI : Algebra ℂ (FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ) :=
      (FormalRingQ0Lat.constHom ℂ).toAlgebra
    (FormalRingQ0Lat.augIdeal ℂ).restrictScalars ℂ ≤
      Submodule.span ℂ
        (((formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ).comp D.genericStalkHom) ''
          (maximalIdeal (Y.presheaf.stalk D.genericPoint) : Set _)) ⊔
        ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ := by
  classical
  let Tℂ := FormalRingQ0Lat D.L D.M_hi D.hL D.U D.hU D.hUL ℂ
  let _ : Algebra ℂ Tℂ := (FormalRingQ0Lat.constHom ℂ).toAlgebra
  let _ : IsLocalRing Tℂ := isLocalRing_formalRingQ0Lat
  let _ : IsDomain Tℂ := isDomain_formalRingQ0Lat
  let R_η := Y.presheaf.stalk D.genericPoint
  let φ_T : D.TK →+* Tℂ := formalRingQ0LatMap D.L D.M_hi D.hL D.U D.hU D.hUL φ
  let 𝔪_B : Ideal B_ℂ := (FormalRingQ0Lat.augIdeal ℂ).comap A.qExp_ℂ
  let _ : 𝔪_B.IsPrime := Ideal.IsPrime.comap A.qExp_ℂ
  let R_B := Localization.AtPrime 𝔪_B
  let ψ_B : R_B →+* Tℂ :=
    IsLocalization.lift (M := 𝔪_B.primeCompl) (S := R_B) (g := A.qExp_ℂ) fun s ↦
      (isUnit_iff_constCoeff_formalRingQ0Lat _).mpr (IsUnit.mk0 _ s.2)
  have hψ_loc : IsLocalHom ψ_B := by
    refine isLocalHom_of_map_le ψ_B ?_
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_B R_B, Ideal.map_map]
    refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_
    rw [Ideal.mem_comap, RingHom.comp_apply, IsLocalization.lift_eq,
      maximalIdeal_formalRingQ0Lat_field_eq_augIdeal ℂ]
    exact ha
  -- Step 1: Canonical local map `g_ηB : R_η →+* R_B` lifting `toB` and verifying `(augIdeal ℂ)^N ≤ 𝔪_{R_B} Tℂ`.
  let _ : Algebra Γ(Y, D.W) R_η :=
    (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem).hom.toAlgebra
  have _ : IsLocalization (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl
      R_η := D.hW.isLocalization_stalk ⟨D.genericPoint, D.genericPoint_mem⟩
  have hker_prime : (RingHom.ker D.evalHom).IsPrime := by
    change ((⊥ : Ideal O').comap D.evalHom).IsPrime; infer_instance
  have hmem_prime_iff (a : Γ(Y, D.W)) :
      a ∈ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal ↔ a ∈ RingHom.ker D.evalHom := by
    have h := congrArg PrimeSpectrum.asIdeal D.genericPrimeIdeal_eq
    exact SetLike.ext_iff.mp h a
  have htoB_const (a : Γ(Y, D.W)) :
      FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ (A.toB a)) =
        φ (algebraMap O' (FractionRing O') (D.evalHom a)) := by
    rw [A.hqExp_compat a]; rfl
  let g_ηB : R_η →+* R_B :=
    IsLocalization.lift (M := (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl)
      (S := R_η) (g := (algebraMap B_ℂ R_B).comp A.toB) fun s ↦ by
        have hs_ne : D.evalHom s.1 ≠ 0 := fun h0 ↦
          s.2 ((hmem_prime_iff s.1).mpr (RingHom.mem_ker.mpr h0))
        have hmem_compl : A.toB s.1 ∈ 𝔪_B.primeCompl := by
          change FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ (A.toB s.1)) ≠ 0
          rw [htoB_const]
          exact (map_ne_zero_iff φ φ.injective).mpr
            ((map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr hs_ne)
        exact IsLocalization.map_units R_B ⟨A.toB s.1, hmem_compl⟩
  have hcomp_B : ψ_B.comp g_ηB = φ_T.comp D.genericStalkHom := by
    refine IsLocalization.ringHom_ext
      (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl ?_
    refine RingHom.ext fun a ↦ ?_
    change ψ_B (g_ηB (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a)) =
      φ_T (D.genericStalkHom (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem a))
    rw [D.genericStalkHom_germ]
    change ψ_B (g_ηB (algebraMap Γ(Y, D.W) R_η a)) = _
    rw [IsLocalization.lift_eq, RingHom.comp_apply, IsLocalization.lift_eq]
    exact A.hqExp_compat a
  have hg_max_le : (maximalIdeal R_η).map g_ηB ≤ maximalIdeal R_B := by
    refine Ideal.map_le_iff_le_comap.mpr fun x hx ↦ ?_
    rw [Ideal.mem_comap]
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj
      (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl x
    have ha_ker : a ∈ RingHom.ker D.evalHom := by
      by_contra ha_nmem
      have ha_compl : a ∈ (D.hW.primeIdealOf ⟨D.genericPoint, D.genericPoint_mem⟩).asIdeal.primeCompl :=
        fun hmem ↦ ha_nmem ((hmem_prime_iff a).mp hmem)
      have hu : IsUnit (algebraMap Γ(Y, D.W) R_η a) := IsLocalization.map_units R_η ⟨a, ha_compl⟩
      rw [← hxs] at hu
      exact (mem_maximalIdeal _).mp hx (isUnit_of_mul_isUnit_left hu)
    have hmul_B : g_ηB x * algebraMap B_ℂ R_B (A.toB s.1) = algebraMap B_ℂ R_B (A.toB a) := by
      have h1 := congrArg g_ηB hxs
      rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
    have ha_mB : A.toB a ∈ 𝔪_B := by
      change FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ (A.toB a)) = 0
      rw [htoB_const, RingHom.mem_ker.mp ha_ker, map_zero, map_zero]
    have hs_u : IsUnit (algebraMap B_ℂ R_B (A.toB s.1)) := by
      have hmem_c : A.toB s.1 ∈ 𝔪_B.primeCompl := by
        change FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ (A.toB s.1)) ≠ 0
        rw [htoB_const]
        have hs0 : D.evalHom s.1 ≠ 0 := fun h0 ↦
          s.2 ((hmem_prime_iff s.1).mpr (RingHom.mem_ker.mpr h0))
        exact (map_ne_zero_iff φ φ.injective).mpr
          ((map_ne_zero_iff _ (IsFractionRing.injective O' (FractionRing O'))).mpr hs0)
      exact IsLocalization.map_units R_B ⟨A.toB s.1, hmem_c⟩
    have ha_RB : algebraMap B_ℂ R_B (A.toB a) ∈ maximalIdeal R_B := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪_B R_B]
      exact Ideal.mem_map_of_mem _ ha_mB
    rw [← hmul_B] at ha_RB
    simpa [mul_assoc, hs_u.mul_val_inv] using Ideal.mul_mem_right (↑hs_u.unit⁻¹) (maximalIdeal R_B) ha_RB
  have hpow_B : ∃ N : ℕ, (FormalRingQ0Lat.augIdeal ℂ) ^ N ≤ (maximalIdeal R_B).map ψ_B := by
    obtain ⟨N, hN⟩ := exists_augIdeal_pow_le_genericStalk_map hg hnorm D hL_ne haug_locus φ
    refine ⟨N, hN.trans ?_⟩
    rw [← hcomp_B, ← Ideal.map_map]
    exact Ideal.map_mono hg_max_le
  -- Step 2: Obtain Poincaré cotangent generators from Stage 2 and choose weight `k = m * A.k₀ ≥ k_min`.
  obtain ⟨reps, hreps, k_min, hk_min, hspan⟩ :=
    exists_weight_poincare_cotangent_surj A.E hg hL_ne
  let m : ℕ := Int.toNat (max 1 k_min)
  have hm_ge : k_min ≤ (m : ℤ) := by
    have h1 : (0 : ℤ) ≤ max 1 k_min := le_trans zero_le_one (le_max_left 1 k_min)
    have h2 : (m : ℤ) = max 1 k_min := Int.toNat_of_nonneg h1
    rw [h2]; exact le_max_right 1 k_min
  let k : ℕ := m * A.k₀
  have hk_ge : k_min ≤ (k : ℤ) := by
    have hk0 : (1 : ℤ) ≤ (A.k₀ : ℤ) := by exact_mod_cast A.hk₀_pos
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
    have hmul : (m : ℤ) * 1 ≤ (m : ℤ) * (A.k₀ : ℤ) := mul_le_mul_of_nonneg_left hk0 hm0
    rw [mul_one] at hmul
    exact hm_ge.trans (by simpa only [k, Nat.cast_mul] using hmul)
  have hk6 : 6 ≤ (k : ℤ) := hk_min.trans hk_ge
  have hk_even : Even (k : ℤ) := by
    obtain ⟨t, ht⟩ := A.hk₀_even
    exact ⟨(m : ℤ) * t, by push_cast [k]; rw [ht]; ring⟩
  let E_k : HilbertHalfSpace F → ℂ := fun z ↦ A.E₀ z ^ m
  have hEk : ClassicalModularForm Γ (k : ℤ) E_k := by
    simpa only [k, Nat.cast_mul] using classicalModularForm_pow A.hE₀ m
  have hEk_q : classicalModularFormQSeries A.E hk_even hEk =
      (classicalModularFormQSeries A.E A.hk₀_even A.hE₀) ^ m := by
    have hconv1 := classicalModularFormQSeries_isConvergent A.E hk_even hEk
    have hconv2 : IsConvergentQSeries ((classicalModularFormQSeries A.E A.hk₀_even A.hE₀) ^ m).1.1 E_k := by
      rw [formalRingQ0Lat_pow_val]
      exact (classicalModularFormQSeries_isConvergent A.E A.hk₀_even A.hE₀).pow m
    have hdiff0 : (classicalModularFormQSeries A.E hk_even hEk).1.1 -
        ((classicalModularFormQSeries A.E A.hk₀_even A.hE₀) ^ m).1.1 = 0 :=
      formalQSeries_eq_zero_of_isConvergentQSeries_zero (by simpa [sub_self] using hconv1.sub hconv2)
    exact Subtype.ext (Subtype.ext (sub_eq_zero.mp hdiff0))
  have hEk_unit : IsUnit (classicalModularFormQSeries A.E hk_even hEk) := by
    rw [hEk_q]; exact A.hE₀_unit.pow m
  have hEk_ne : E_k ≠ 0 := by
    intro h0
    have hconv0 : IsConvergentQSeries (classicalModularFormQSeries A.E hk_even hEk).1.1 0 := by
      simpa only [h0] using classicalModularFormQSeries_isConvergent A.E hk_even hEk
    have hq0 : classicalModularFormQSeries A.E hk_even hEk = 0 :=
      Subtype.ext (Subtype.ext (formalQSeries_eq_zero_of_isConvergentQSeries_zero hconv0))
    rw [hq0] at hEk_unit
    exact not_isUnit_zero hEk_unit
  -- Step 3: Show every generator `p_r = P_{k, r} * E_k⁻¹` lies in `M_sub`.
  let M_sub : Submodule ℂ Tℂ :=
    Submodule.span ℂ ((φ_T.comp D.genericStalkHom) '' (maximalIdeal R_η : Set R_η)) ⊔
      ((FormalRingQ0Lat.augIdeal ℂ) ^ 2).restrictScalars ℂ
  have htoB_ker_mem_M : ∀ y ∈ (RingHom.ker D.evalHom).map A.toB, A.qExp_ℂ y ∈ M_sub := by
    have hker_le_mB : (RingHom.ker D.evalHom).map A.toB ≤ 𝔪_B := by
      refine Ideal.map_le_iff_le_comap.mpr fun r hr ↦ ?_
      change FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ (A.toB r)) = 0
      rw [htoB_const, RingHom.mem_ker.mp hr, map_zero, map_zero]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨r, hr, rfl⟩ := hz
      have hr_max : Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem r ∈ maximalIdeal R_η := by
        refine (mem_maximalIdeal _).mpr fun hu ↦ ?_
        have hu' := hu.map (FormalRingQ0Lat.constCoeffHom (FractionRing O') |>.comp D.genericStalkHom)
        rw [RingHom.comp_apply, D.genericStalkHom_germ] at hu'
        have hz0 : FormalRingQ0Lat.constCoeffHom (FractionRing O') (D.genericChartHom r) = 0 := by
          change algebraMap O' (FractionRing O') (D.evalHom r) = 0
          rw [RingHom.mem_ker.mp hr, map_zero]
        rw [hz0] at hu'
        exact not_isUnit_zero hu'
      have heq : A.qExp_ℂ (A.toB r) =
          (φ_T.comp D.genericStalkHom) (Y.presheaf.germ D.W D.genericPoint D.genericPoint_mem r) := by
        rw [A.hqExp_compat r, RingHom.comp_apply, D.genericStalkHom_germ]
      rw [heq]
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨_, hr_max, rfl⟩)
    | zero => rw [map_zero]; exact Submodule.zero_mem M_sub
    | add z₁ z₂ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem M_sub ih₁ ih₂
    | smul b z hz_mem ih =>
      rw [smul_eq_mul, map_mul]
      let c_b : ℂ := FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ b)
      have hdecomp : A.qExp_ℂ b * A.qExp_ℂ z =
          c_b • A.qExp_ℂ z + (A.qExp_ℂ b - FormalRingQ0Lat.constHom ℂ c_b) * A.qExp_ℂ z := by
        change A.qExp_ℂ b * A.qExp_ℂ z =
          FormalRingQ0Lat.constHom ℂ c_b * A.qExp_ℂ z +
          (A.qExp_ℂ b - FormalRingQ0Lat.constHom ℂ c_b) * A.qExp_ℂ z
        ring
      rw [hdecomp]
      refine Submodule.add_mem M_sub (Submodule.smul_mem M_sub c_b ih) (Submodule.mem_sup_right ?_)
      change (A.qExp_ℂ b - FormalRingQ0Lat.constHom ℂ c_b) * A.qExp_ℂ z ∈ (FormalRingQ0Lat.augIdeal ℂ) ^ 2
      rw [pow_two]
      exact Ideal.mul_mem_mul (sub_constHom_mem_augIdeal_complex (A.qExp_ℂ b)) (hker_le_mB hz_mem)
  have hg_card : 2 ≤ Fintype.card (InfinitePlace F) := by rwa [card_infinitePlace_eq_finrank]
  have hgen_mem (r : reps) :
      classicalModularFormQSeries A.E hk_even
          (classicalModularForm_poincareSeries A.E hg_card hk_even hk6
            (hreps r.1 r.2).1 (hreps r.1 r.2).2) *
        ((hEk_unit.unit⁻¹ : Tℂˣ) : Tℂ) ∈ M_sub := by
    let f_r := poincareSeries A.E (k : ℤ) hk_even r.1 (hreps r.1 r.2).1
    let hf_r := classicalModularForm_poincareSeries A.E hg_card hk_even hk6
      (hreps r.1 r.2).1 (hreps r.1 r.2).2
    let P_q : Tℂ := classicalModularFormQSeries A.E hk_even hf_r
    let E_q : Tℂ := classicalModularFormQSeries A.E hk_even hEk
    let p_r : Tℂ := P_q * ((hEk_unit.unit⁻¹ : Tℂˣ) : Tℂ)
    have hPq_aug : P_q ∈ FormalRingQ0Lat.augIdeal ℂ := by
      obtain ⟨_, _, _, _, hdec⟩ :=
        poincareSeries_qSeries_split_and_decay A.E hg_card (hreps r.1 r.2).1 (hreps r.1 r.2).2
      exact (hdec (k : ℤ) hk_even hk6).1
    have hpr_aug : p_r ∈ FormalRingQ0Lat.augIdeal ℂ := Ideal.mul_mem_right _ _ hPq_aug
    obtain ⟨den, num, τ₀, hden_ne, hev⟩ := exists_cleared_denom_in_coordRing A.S hf_r hEk hEk_ne
    obtain ⟨N_d, D_d, fN_d, fD_d, hDd_ne, hNd_c, hDd_c, hDd_eq, hfNd⟩ := A.hqExp_cleared den
    obtain ⟨N_n, D_n, fN_n, fD_n, hDn_ne, hNn_c, hDn_c, hDn_eq, hfNn⟩ := A.hqExp_cleared num
    let _ : IsDomain (FormalQSeries F D.M_hi ℂ) := isDomain_formalQSeries
    let q_lhs := N_d * D_n * P_q.1.1 - D_d * N_n * E_q.1.1
    have hconv_diff : IsConvergentQSeries q_lhs
        (fun z ↦ fN_d z * fD_n z * f_r z - fD_d z * fN_n z * E_k z) :=
      (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hNd_c hDn_c)
        (classicalModularFormQSeries_isConvergent A.E hk_even hf_r)).sub
        (hasSum_formalQSeries_mul (hasSum_formalQSeries_mul hDd_c hNn_c)
          (classicalModularFormQSeries_isConvergent A.E hk_even hEk))
    have hmap_id : TateCuspData.mapFormalQSeries (RingHom.id ℂ) q_lhs = q_lhs :=
      FormalQSeries.ext (funext fun _ ↦ rfl)
    have hdiff0 : q_lhs = 0 :=
      formalQSeries_eq_zero_of_isConvergentQSeries_nhd (φ := RingHom.id ℂ) Function.injective_id
        (hmap_id.symm ▸ hconv_diff) (hev.mono fun x ⟨hΔx, hx⟩ ↦ by
          rw [hfNd _ hΔx, hfNn _ hΔx]
          have hmul : fD_d (fun w ↦ UpperHalfPlane.ofComplex (x w)) *
              fD_n (fun w ↦ UpperHalfPlane.ofComplex (x w)) *
              (A.S.η (fun w ↦ UpperHalfPlane.ofComplex (x w)) den *
                f_r (fun w ↦ UpperHalfPlane.ofComplex (x w)) -
              A.S.η (fun w ↦ UpperHalfPlane.ofComplex (x w)) num *
                E_k (fun w ↦ UpperHalfPlane.ofComplex (x w))) = 0 := by rw [sub_eq_zero.mpr hx, mul_zero]
          linear_combination hmul)
    have hrel_q : (D_d * D_n) * (A.qExp_ℂ den * P_q - A.qExp_ℂ num * E_q).1.1 = 0 := by
      have hsub : (A.qExp_ℂ den * P_q - A.qExp_ℂ num * E_q).1.1 =
          (A.qExp_ℂ den).1.1 * P_q.1.1 - (A.qExp_ℂ num).1.1 * E_q.1.1 := rfl
      rw [hsub]
      calc (D_d * D_n) * ((A.qExp_ℂ den).1.1 * P_q.1.1 - (A.qExp_ℂ num).1.1 * E_q.1.1)
          = (D_d * (A.qExp_ℂ den).1.1) * D_n * P_q.1.1 -
              D_d * (D_n * (A.qExp_ℂ num).1.1) * E_q.1.1 := by ring
        _ = q_lhs := by rw [hDd_eq, hDn_eq]
        _ = 0 := hdiff0
    have hrel_Tℂ : A.qExp_ℂ den * P_q = A.qExp_ℂ num * E_q :=
      sub_eq_zero.mp (Subtype.ext (Subtype.ext ((mul_eq_zero.mp hrel_q).resolve_left (mul_ne_zero hDd_ne hDn_ne))))
    have hmul_p : A.qExp_ℂ den * p_r = A.qExp_ℂ num := by
      calc A.qExp_ℂ den * p_r
          = (A.qExp_ℂ den * P_q) * ((hEk_unit.unit⁻¹ : Tℂˣ) : Tℂ) := by dsimp only [p_r]; ring
        _ = A.qExp_ℂ num * (E_q * ((hEk_unit.unit⁻¹ : Tℂˣ) : Tℂ)) := by rw [hrel_Tℂ]; ring
        _ = A.qExp_ℂ num := by rw [hEk_unit.mul_val_inv, mul_one]
    obtain ⟨x, hx⟩ := exists_loc_of_mul_eq_in_formalRingQ0Lat hg hL_ne A.S.ι_poly A.S.hfin_poly
      A.qExp_ℂ A.hqExp_ℂ hpow_B hden_ne hmul_p
    obtain ⟨⟨a, s⟩, hxs⟩ := IsLocalization.surj 𝔪_B.primeCompl x
    have hmul_s : p_r * A.qExp_ℂ s.1 = A.qExp_ℂ a := by
      have h1 := congrArg ψ_B hxs
      rwa [map_mul, hx, IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
    have ha_mB : a ∈ 𝔪_B := by
      change A.qExp_ℂ a ∈ FormalRingQ0Lat.augIdeal ℂ
      rw [← hmul_s]; exact Ideal.mul_mem_right _ _ hpr_aug
    have ha_M : A.qExp_ℂ a ∈ M_sub := htoB_ker_mem_M a (A.hmax_gen ha_mB)
    let c_s : ℂ := FormalRingQ0Lat.constCoeffHom ℂ (A.qExp_ℂ s.1)
    have hcs_ne : c_s ≠ 0 := s.2
    have hcs_smul : c_s • p_r = A.qExp_ℂ a - p_r * (A.qExp_ℂ s.1 - FormalRingQ0Lat.constHom ℂ c_s) := by
      change FormalRingQ0Lat.constHom ℂ c_s * p_r = _
      rw [← hmul_s]; ring
    have hcs_mem : c_s • p_r ∈ M_sub := by
      rw [hcs_smul]
      refine Submodule.sub_mem M_sub ha_M (Submodule.mem_sup_right ?_)
      change p_r * (A.qExp_ℂ s.1 - FormalRingQ0Lat.constHom ℂ c_s) ∈ (FormalRingQ0Lat.augIdeal ℂ) ^ 2
      rw [pow_two]
      exact Ideal.mul_mem_mul hpr_aug (sub_constHom_mem_augIdeal_complex (A.qExp_ℂ s.1))
    have hinv_smul : c_s⁻¹ • (c_s • p_r) = p_r := by rw [smul_smul, inv_mul_cancel₀ hcs_ne, one_smul]
    change p_r ∈ M_sub
    rw [← hinv_smul]
    exact Submodule.smul_mem M_sub c_s⁻¹ hcs_mem
  -- Step 4: Combine Stage 2 spanning with `hgen_mem`.
  have hstage2 := hspan (k : ℤ) hk_even hk_ge E_k hEk hEk_unit
  refine hstage2.trans (sup_le ?_ le_sup_right)
  rw [Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact hgen_mem r

end SiegelAlgebraicity

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelAlgebraicity
