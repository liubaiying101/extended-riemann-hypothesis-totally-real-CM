module

public import Lib.HilbertModularForms.Geometry.Compactification.TateSemiAbelian
public import Lib.HilbertModularForms.Geometry.Engine.FormalStalkSplit
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpCore
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
public import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Independence Transfer Across `mapFormalQSeries` (`QSeriesAlgIndep`)

Pushes `K`-algebraic independence of fractions of formal `q`-series across any ring embedding
`φ : K →+* ℂ` (used for `bigCycToComplex : CyclotomicField D ℚ →+* ℂ`) using a `K`-linear
functional `ℂ →ₗ[K] K`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain MvPolynomial NumberField TauCeti
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped Classical nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart

section QSeriesAlgIndep

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma coeff_finset_sum {ι : Type*} {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {R : Type*} [CommRing R] (s : Finset ι) (f : ι → FormalQSeries F M_q R) (ν : PosSupport M_q) :
    (∑ i ∈ s, f i).coeff ν = ∑ i ∈ s, (f i).coeff ν := by
  induction s using Finset.induction with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

private lemma coeff_constHom_mul' {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {R : Type*} [CommRing R]
    (c : R) (f : FormalQSeries F M_q R) (ν : PosSupport M_q) :
    (FormalQSeries.constHom c * f).coeff ν = c * f.coeff ν := by
  change ∑ p ∈ posPairs M_q ν,
    (if p.1 = PosSupport.zero M_q then c else 0) * f.coeff p.2 = c * f.coeff ν
  rw [Finset.sum_eq_single (PosSupport.zero M_q, ν)]
  · simp
  · intro p _ hp
    by_cases h1 : p.1 = PosSupport.zero M_q
    · exfalso; apply hp; ext
      · exact congrArg Subtype.val h1
      · have hs := FormalQSeries.mem_posPairs.mp ‹_›
        rw [h1] at hs; change (0 : F) + p.2.1 = ν.1 at hs; simpa using hs
    · simp [h1]
  · intro hnot; exfalso; apply hnot
    exact FormalQSeries.mem_posPairs.mpr (by change (0 : F) + ν.1 = ν.1; simp)

private lemma clear_denom_mvEval {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {d : ℕ} (N D : Fin d → R) (hD : ∀ j, D j ≠ 0) (P : MvPolynomial (Fin d) k)
    (deg : ℕ) (hdeg : ∀ s ∈ P.support, (s.sum fun _ e ↦ e) ≤ deg) :
    let K := FractionRing R
    let prodD : R := ∏ j : Fin d, D j
    algebraMap R K prodD ^ deg *
      MvPolynomial.aeval (R := k) (fun j ↦ algebraMap R K (N j) / algebraMap R K (D j)) P =
      algebraMap R K (∑ s ∈ P.support, algebraMap k R (P.coeff s) *
        (prodD ^ (deg - s.sum fun _ e ↦ e) *
          ∏ j ∈ s.support, (N j * ∏ t ∈ Finset.univ.erase j, D t) ^ s j)) := by
  intro K prodD
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_le : (∑ i ∈ s.support, s i) ≤ deg := hdeg s hs
  have hprodD : prodD ^ deg =
      prodD ^ (deg - s.sum fun _ e ↦ e) * ∏ j ∈ s.support, prodD ^ s j := by
    change prodD ^ deg = prodD ^ (deg - ∑ i ∈ s.support, s i) * ∏ j ∈ s.support, prodD ^ s j
    rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.sub_add_cancel hs_le]
  have hf : ∀ j ∈ s.support,
      algebraMap R K prodD ^ s j * (algebraMap R K (N j) / algebraMap R K (D j)) ^ s j =
        algebraMap R K (N j * ∏ t ∈ Finset.univ.erase j, D t) ^ s j := by
    intro j _
    rw [← mul_pow]
    congr 1
    have hDj0 : algebraMap R K (D j) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr (hD j)
    have hfac : prodD = D j * ∏ t ∈ Finset.univ.erase j, D t := by
      dsimp only [prodD]
      exact (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ j)).symm
    rw [hfac, map_mul, map_mul]
    field_simp [hDj0]
  have hmul : algebraMap R K (prodD ^ deg) =
      algebraMap R K (prodD ^ (deg - s.sum fun _ e ↦ e)) *
        ∏ j ∈ s.support, algebraMap R K prodD ^ s j := by
    rw [hprodD, map_mul, map_prod]; simp only [map_pow]
  calc algebraMap R K prodD ^ deg *
        (algebraMap k K (P.coeff s) *
          ∏ j ∈ s.support, (algebraMap R K (N j) / algebraMap R K (D j)) ^ s j)
      = algebraMap k K (P.coeff s) *
          (algebraMap R K (prodD ^ (deg - s.sum fun _ e ↦ e)) *
            ((∏ j ∈ s.support, algebraMap R K prodD ^ s j) *
              ∏ j ∈ s.support, (algebraMap R K (N j) / algebraMap R K (D j)) ^ s j)) := by
          rw [← map_pow, hmul]; ring
    _ = algebraMap R K (algebraMap k R (P.coeff s) *
          (prodD ^ (deg - s.sum fun _ e ↦ e) *
            ∏ j ∈ s.support, (N j * ∏ t ∈ Finset.univ.erase j, D t) ^ s j)) := by
          rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl hf, IsScalarTower.algebraMap_apply k R K,
            map_mul, map_mul, map_prod]
          simp_rw [map_pow]

/-- Pushing `K`-algebraic independence through `mapFormalQSeries φ : FormalQSeries F M_q K →+* ℂ`
via a `K`-linear functional `ℂ →ₗ[K] K`. -/
theorem algIndep_mapFormalQSeries_of_algIndep {M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    {K : Type} [Field K] (φ : K →+* ℂ) {d : ℕ}
    (N D : Fin d → FormalQSeries F M_q K) (hD : ∀ j, D j ≠ 0) :
    letI : IsDomain (FormalQSeries F M_q K) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
    Function.Injective (MvPolynomial.aeval (R := K) fun j : Fin d ↦
      algebraMap (FormalQSeries F M_q K) (FractionRing (FormalQSeries F M_q K)) (N j) /
        algebraMap _ _ (D j)) →
    Function.Injective (MvPolynomial.aeval (R := ℂ) fun j : Fin d ↦
      algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ))
        (TateCuspData.mapFormalQSeries φ (N j)) /
        algebraMap _ _ (TateCuspData.mapFormalQSeries φ (D j))) := by
  intro hind
  have : IsDomain (FormalQSeries F M_q K) := isDomain_formalQSeries
  have : IsDomain (FormalQSeries F M_q ℂ) := isDomain_formalQSeries
  suffices hzero : ∀ P : MvPolynomial (Fin d) ℂ,
      MvPolynomial.aeval (R := ℂ) (fun j : Fin d ↦
        algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ))
          (TateCuspData.mapFormalQSeries φ (N j)) /
          algebraMap (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ))
            (TateCuspData.mapFormalQSeries φ (D j))) P = 0 → P = 0 by
    intro P₁ P₂ hP
    exact sub_eq_zero.mp (hzero (P₁ - P₂) (by rw [map_sub, hP, sub_self]))
  intro P hP
  by_contra hP_ne
  let N_ℂ := fun j ↦ TateCuspData.mapFormalQSeries φ (N j)
  let D_ℂ := fun j ↦ TateCuspData.mapFormalQSeries φ (D j)
  have hD_ℂ : ∀ j, D_ℂ j ≠ 0 := fun j h0 ↦ hD j <| by
    ext ν; have hc := congrArg (fun s : FormalQSeries F M_q ℂ ↦ s.coeff ν) h0
    rw [show (0 : FormalQSeries F M_q K).coeff ν = 0 from rfl]
    exact φ.injective (by simpa [D_ℂ, TateCuspData.mapFormalQSeries, show (0 : FormalQSeries F M_q ℂ).coeff ν = 0 from rfl] using hc)
  let prodD_K : FormalQSeries F M_q K := ∏ j : Fin d, D j
  let prodD_ℂ : FormalQSeries F M_q ℂ := ∏ j : Fin d, D_ℂ j
  let mon_K (s : Fin d →₀ ℕ) : FormalQSeries F M_q K :=
    prodD_K ^ (P.totalDegree - s.sum fun _ e ↦ e) *
      ∏ j ∈ s.support, (N j * ∏ t ∈ Finset.univ.erase j, D t) ^ s j
  have hmon_map (s : Fin d →₀ ℕ) : TateCuspData.mapFormalQSeries φ (mon_K s) =
      prodD_ℂ ^ (P.totalDegree - s.sum fun _ e ↦ e) *
        ∏ j ∈ s.support, (N_ℂ j * ∏ t ∈ Finset.univ.erase j, D_ℂ t) ^ s j := by
    dsimp only [mon_K, prodD_K, prodD_ℂ, N_ℂ, D_ℂ]
    simp [map_mul, map_pow, map_prod]
  have hclear := clear_denom_mvEval (k := ℂ) (R := FormalQSeries F M_q ℂ) N_ℂ D_ℂ hD_ℂ P
    P.totalDegree (fun s hs ↦ MvPolynomial.le_totalDegree hs)
  have hsum_ℂ : (∑ s ∈ P.support, FormalQSeries.constHom (P.coeff s) *
      TateCuspData.mapFormalQSeries φ (mon_K s)) = 0 := by
    apply IsFractionRing.injective (FormalQSeries F M_q ℂ) (FractionRing (FormalQSeries F M_q ℂ))
    have hsum_rw : (∑ s ∈ P.support, FormalQSeries.constHom (P.coeff s) *
        TateCuspData.mapFormalQSeries φ (mon_K s)) =
      ∑ s ∈ P.support, algebraMap ℂ (FormalQSeries F M_q ℂ) (P.coeff s) *
        (prodD_ℂ ^ (P.totalDegree - s.sum fun _ e ↦ e) *
          ∏ j ∈ s.support, (N_ℂ j * ∏ t ∈ Finset.univ.erase j, D_ℂ t) ^ s j) :=
      Finset.sum_congr rfl fun s _ ↦ by rw [← hmon_map s]; rfl
    rw [hsum_rw, ← hclear, hP, mul_zero, map_zero]
  obtain ⟨s₀, hs₀⟩ := MvPolynomial.support_nonempty.mpr hP_ne
  let : Algebra K ℂ := φ.toAlgebra
  let b := Module.Free.chooseBasis K ℂ
  have hℓ : ∃ i, b.coord i (P.coeff s₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact (MvPolynomial.mem_support_iff.mp hs₀)
      (b.repr.injective (Finsupp.ext fun i ↦
        (hall i).trans (by simp only [map_zero, Finsupp.coe_zero, Pi.zero_apply])))
  obtain ⟨i, hi_ne⟩ := hℓ
  let ℓ : ℂ →ₗ[K] K := b.coord i
  let P' : MvPolynomial (Fin d) K := ∑ s ∈ P.support, MvPolynomial.monomial s (ℓ (P.coeff s))
  have hP'_ne : P' ≠ 0 := by
    intro h0
    have hc : (∑ s ∈ P.support, MvPolynomial.monomial s (ℓ (P.coeff s))).coeff s₀ = 0 := by
      change P'.coeff s₀ = 0
      rw [h0]
      rfl
    rw [MvPolynomial.coeff_sum] at hc
    simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hs₀, ↓reduceIte] at hc
    exact hi_ne hc
  have hsum_K : (∑ s ∈ P.support, FormalQSeries.constHom (ℓ (P.coeff s)) * mon_K s) = 0 := by
    ext ν
    have hcoeff := congrArg (fun f : FormalQSeries F M_q ℂ ↦ ℓ (f.coeff ν)) hsum_ℂ
    rw [coeff_finset_sum, map_sum, show (0 : FormalQSeries F M_q ℂ).coeff ν = 0 from rfl,
      map_zero] at hcoeff
    rw [coeff_finset_sum]
    change _ = (0 : K)
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [coeff_constHom_mul', coeff_constHom_mul']
    change ℓ (P.coeff s) * (mon_K s).coeff ν = ℓ (P.coeff s * φ ((mon_K s).coeff ν))
    symm
    rw [mul_comm (P.coeff s), show φ ((mon_K s).coeff ν) * P.coeff s =
        (mon_K s).coeff ν • P.coeff s from (Algebra.smul_def _ _).symm,
      ℓ.map_smul, smul_eq_mul, mul_comm]
  have hdeg' : ∀ s ∈ P'.support, (s.sum fun _ e ↦ e) ≤ P.totalDegree := fun s hs ↦ by
    have hmem : s ∈ P.support := by
      have hc0 : P'.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
      by_contra hnot
      apply hc0
      simp [P', MvPolynomial.coeff_monomial, hnot]
    exact MvPolynomial.le_totalDegree hmem
  have hclear' := clear_denom_mvEval (k := K) (R := FormalQSeries F M_q K) N D hD P' P.totalDegree hdeg'
  have hP'_coeff (s : Fin d →₀ ℕ) (hs : s ∈ P.support) : P'.coeff s = ℓ (P.coeff s) := by
    dsimp only [P']
    rw [MvPolynomial.coeff_sum]
    simp [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hs]
  have heq0 : algebraMap (FormalQSeries F M_q K) (FractionRing (FormalQSeries F M_q K)) prodD_K ^ P.totalDegree *
      MvPolynomial.aeval (R := K) (fun j ↦ algebraMap _ _ (N j) / algebraMap _ _ (D j)) P' = 0 := by
    rw [hclear']
    have hsub : (∑ s ∈ P'.support, algebraMap K (FormalQSeries F M_q K) (P'.coeff s) * mon_K s) =
        ∑ s ∈ P.support, FormalQSeries.constHom (ℓ (P.coeff s)) * mon_K s := by
      have hsup : P'.support ⊆ P.support := fun s hs ↦ by
        by_contra hnot
        exact (MvPolynomial.mem_support_iff.mp hs) (by
          simp [P', MvPolynomial.coeff_monomial, hnot])
      rw [Finset.sum_subset hsup]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [hP'_coeff s hs]; rfl
      · intro s hs hnot
        have hc0 : ℓ (P.coeff s) = 0 := by
          rw [← hP'_coeff s hs]
          exact Classical.not_not.mp fun hc ↦ hnot (MvPolynomial.mem_support_iff.mpr hc)
        rw [hP'_coeff s hs, hc0, map_zero, zero_mul]
    rw [show (∑ s ∈ P'.support, algebraMap K (FormalQSeries F M_q K) (P'.coeff s) * mon_K s) = 0 from
      hsub.trans hsum_K, map_zero]
  have hprod_ne : algebraMap (FormalQSeries F M_q K) (FractionRing (FormalQSeries F M_q K))
      prodD_K ^ P.totalDegree ≠ 0 :=
    pow_ne_zero _ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hD j))
  exact hP'_ne (hind (((mul_eq_zero.mp heq0).resolve_left hprod_ne).trans (map_zero _).symm))

end QSeriesAlgIndep

end Lib.HilbertModularForms.Silliman.ConstTerm.SiegelOrbitChart
