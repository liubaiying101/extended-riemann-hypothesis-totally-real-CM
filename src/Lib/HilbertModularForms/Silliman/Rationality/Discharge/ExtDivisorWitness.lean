module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtAffineDensity
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartExtend
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtDivisorSheet
public import Lib.HilbertModularForms.Silliman.Rationality.SiegelClosedRange
public import Mathlib.RingTheory.Polynomial.Tower
public import TauCeti.RingTheory.FiniteType.PointSeparation
import Lib.HilbertModularForms.Silliman.Rationality.AugCuspSheets
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtChartNorm
import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtY0Integrality
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ChartDensity
import Lib.HilbertModularForms.Silliman.Rationality.SiegelSubgroupHelpers
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Height-1 Prime Divisor Witness on `Y0ℂ (C_ext_O ep)` (`ExtDivisorWitness`)

Proves `two_le_ringKrullDim_W_ℂ` and `hevChart_divisor_ext`: for any nonempty chart `W_ℂ ep j.1`,
any height-`1` prime `P' ⊂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)` and `t_el ∉ P'`, there exists
`z₀ ∈ V_chart ep j.1` annihilating `P'` and nonvanishing at `t_el`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter NumberField NumberField.InfinitePlace
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame New New.PointFn
open scoped Classical nonZeroDivisors NumberField Polynomial Topology

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section DivisorWitness

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {𝔫 : (Ideal (𝓞 F))⁰} {cl : NarrowClassGroup F}

attribute [local instance] extOAlgebraℂ

lemma two_le_ringKrullDim_W_ℂ (hF : 2 ≤ Module.finrank ℚ F)
    (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := y0CAlgebra ep (W_ℂ ep j.1)
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  have _ := finiteType_W_ℂ ep j.1
  obtain ⟨pkg⟩ := exists_ext_sheet_lifts hF ep
  let φ_ν := extChartPullbackAlgHom ep j
  let s₀ := φ_ν (extF0C ep j pkg)
  have hf0C_ne : extF0C ep j pkg ≠ 0 := fun h0 ↦ by
    obtain ⟨z₀, hz₀⟩ := nonEmpty_V_chart_of_nonempty_W_ℂ ep j.1 j.2
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp ((isOpen_V_chart ep j.1).mem_nhds hz₀)
    obtain ⟨z₁, hz₁_b, hf0_z₁⟩ := halfSpaceSet_restrict_ne_zero pkg.hf₀_ne hr₀ fun z hz ↦ (hr₀_sub hz).1
    have h1 := extF0C_eval ep j pkg (hr₀_sub hz₁_b); rw [h0, map_zero] at h1
    exact hf0_z₁ ((div_eq_zero_iff.mp (by simpa using h1.symm)).resolve_right (hr₀_sub hz₁_b).2)
  have hs₀ : s₀ ≠ 0 := fun h0 ↦
    hf0C_ne (extChartPullbackAlgHom_injective ep j (h0.trans (map_zero φ_ν).symm))
  let B_loc := Localization.Away s₀
  let ιA := algebraMap Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) B_loc
  have _ : Algebra.FinitePresentation Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) B_loc :=
    IsLocalization.Away.finitePresentation s₀
  have _ : Algebra.FiniteType ℂ B_loc :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1))
      inferInstance
  let x_loc : Fin (Fintype.card (InfinitePlace F)) → B_loc :=
    fun k ↦ ιA (φ_ν (extFkC ep j pkg k)) * IsLocalization.Away.invSelf s₀
  have hx_indep : AlgebraicIndependent ℂ x_loc := algebraicIndependent_iff.mpr fun Q hQ ↦ by
    have hmul_Q : ιA (φ_ν (homPolyC ep j pkg Q)) = ιA s₀ ^ Q.totalDegree * MvPolynomial.aeval x_loc Q := by
      rw [homPolyC]; simp_rw [Algebra.smul_def]
      rw [map_sum φ_ν, map_sum ιA, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul φ_ν, map_mul ιA, map_mul φ_ν, map_mul ιA, map_pow φ_ν, map_pow ιA,
        map_prod φ_ν, map_prod ιA, φ_ν.commutes,
        ← IsScalarTower.algebraMap_apply ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) B_loc]
      simp_rw [map_pow φ_ν, map_pow ιA]
      have hpr : (∏ k ∈ m.support, x_loc k ^ m k) =
          (∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k) *
            IsLocalization.Away.invSelf s₀ ^ (m.sum fun _ c ↦ c) := by
        rw [Finsupp.sum_of_support_subset _ Finset.Subset.rfl _ (fun _ _ ↦ rfl),
          ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ mul_pow _ _ _
      rw [hpr]
      have h1 : ιA s₀ ^ (m.sum fun _ c ↦ c) * IsLocalization.Away.invSelf s₀ ^ (m.sum fun _ c ↦ c) = 1 := by
        rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
      change algebraMap ℂ B_loc (Q.coeff m) * (ιA s₀ ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
            ∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k) =
          ιA s₀ ^ Q.totalDegree * (algebraMap ℂ B_loc (Q.coeff m) *
            ((∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k) *
              IsLocalization.Away.invSelf s₀ ^ (m.sum fun _ c ↦ c)))
      calc algebraMap ℂ B_loc (Q.coeff m) *
            (ιA s₀ ^ (Q.totalDegree - m.sum fun _ k ↦ k) * ∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k)
          = algebraMap ℂ B_loc (Q.coeff m) *
              (ιA s₀ ^ (Q.totalDegree - m.sum fun _ k ↦ k) *
                (ιA s₀ ^ (m.sum fun _ c ↦ c) * IsLocalization.Away.invSelf s₀ ^ (m.sum fun _ c ↦ c)) *
                ∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k) := by rw [h1, mul_one]
        _ = ιA s₀ ^ Q.totalDegree * (algebraMap ℂ B_loc (Q.coeff m) *
              ((∏ k ∈ m.support, ιA (φ_ν (extFkC ep j pkg k)) ^ m k) *
                IsLocalization.Away.invSelf s₀ ^ (m.sum fun _ c ↦ c))) := by
              conv_rhs => rw [← Nat.sub_add_cancel (MvPolynomial.le_totalDegree hm), pow_add]
              ring
    rw [hQ, mul_zero] at hmul_Q
    have hhom0 : φ_ν (homPolyC ep j pkg Q) = 0 :=
      IsLocalization.injective B_loc (powers_le_nonZeroDivisors_of_noZeroDivisors hs₀)
        (hmul_Q.trans (map_zero ιA).symm)
    by_contra hQ0
    exact homPolyC_ne_zero ep j pkg hQ0 (extChartPullbackAlgHom_injective ep j (hhom0.trans (map_zero φ_ν).symm))
  have hcard : Nat.card (Fin (Fintype.card (InfinitePlace F))) = Module.finrank ℚ F := by
    rw [Nat.card_fin, NumberField.IsTotallyReal.finrank,
      NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      NumberField.IsTotallyReal.nrComplexPlaces_eq_zero, add_zero]
  have hdim := hx_indep.natCard_le_ringKrullDim (A := B_loc)
  rw [hcard, ringKrullDim_localization_away ℂ hs₀ B_loc] at hdim
  exact le_trans (by exact_mod_cast hF) hdim

private lemma tendsto_of_norm_sub_lt {f : ℕ → ℂ} {c : ℂ}
    (hf : ∀ n, ‖f n - c‖ < 1 / ((n : ℝ) + 1)) : Tendsto f atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Complex.dist_eq]
  exact lt_trans (hf n) (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)) hN)

private lemma exists_ratio_avoid_ray (ep : ExtParams P 𝔫 cl)
    (j : ExtNonemptyIdx ep) (P' : Ideal Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1))
    [hP' : P'.IsPrime] (h1 : (1 : WithBot ℕ∞) ≤ ringKrullDim (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P'))
    (ray : ExtIndex ep → ℂ) :
    let _ := y0CAlgebra ep (W_ℂ ep j.1)
    ∃ a : ExtIndex ep, extRatioA ep j a - algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) (ray a) ∉ P' := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := y0CAlgebra ep (W_ℂ ep j.1)
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) := have := j.2
    ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  have _ := finiteType_W_ℂ ep j.1
  by_contra h_all
  have h_all' : ∀ a : ExtIndex ep,
      extRatioA ep j a - algebraMap ℂ Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) (ray a) ∈ P' :=
    fun a ↦ by_contra fun hn ↦ h_all ⟨a, hn⟩
  let q := Ideal.Quotient.mkₐ ℂ P'
  let φ_ν := extChartPullbackAlgHom ep j
  have hC_ran : ∀ c : Γ(C_ext_ℂ ep, V_ℂ ep j.1),
      ∃ z : ℂ, q (φ_ν c) = algebraMap ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') z := fun c ↦ by
    have hc : c ∈ Algebra.adjoin ℂ (Set.range (extRatioC ep j)) :=
      adjoin_extRatioC_eq_top ep j ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hc
    · rintro _ ⟨a, rfl⟩
      refine ⟨ray a, sub_eq_zero.mp ?_⟩
      change Ideal.Quotient.mk P' (extRatioA ep j a - algebraMap ℂ _ (ray a)) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (h_all' a)
    · intro z; exact ⟨z, by rw [φ_ν.commutes, q.commutes]⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩; exact ⟨zx + zy, by rw [map_add, map_add, hzx, hzy, map_add]⟩
    · rintro x y _ _ ⟨zx, hzx⟩ ⟨zy, hzy⟩; exact ⟨zx * zy, by rw [map_mul, map_mul, hzx, hzy, map_mul]⟩
  have h_alg : Algebra.IsIntegral ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') := ⟨fun y ↦ by
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective y
    let _ := ((ν0ℂ ep).appLE (V_ℂ ep j.1) (W_ℂ ep j.1) (W_ℂ_eq_preimage_V_ℂ ep j.1).le).hom.toAlgebra
    obtain ⟨Pu, hPu_m, hPu_ev⟩ := (exists_integral_and_denom_W_ℂ ep j u).1
    choose coeff_C hcoeff_C using fun i : ℕ ↦ hC_ran (Pu.coeff i)
    let Q : ℂ[X] := Polynomial.X ^ Pu.natDegree +
      ∑ i ∈ Finset.range Pu.natDegree, Polynomial.C (coeff_C i) * Polynomial.X ^ i
    have hQ_m : Q.Monic := by
      by_cases h0 : Pu.natDegree = 0
      · simp [Q, h0]
      · refine (Polynomial.monic_X_pow Pu.natDegree).add_of_left ?_
        rw [Polynomial.degree_X_pow]
        refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        intro i hi
        exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (Nat.cast_lt.mpr (Finset.mem_range.mp hi))
    refine ⟨Q, hQ_m, ?_⟩
    have hq_ev : Polynomial.eval₂ (q.toRingHom.comp (algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) _))
        (q.toRingHom u) Pu = 0 := by
      rw [← Polynomial.hom_eval₂, hPu_ev, map_zero]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at hq_ev
    have hlead : Pu.coeff Pu.natDegree = 1 := hPu_m.leadingCoeff
    simp only [hlead, RingHom.comp_apply, map_one, one_mul] at hq_ev
    change (Polynomial.eval₂RingHom (algebraMap ℂ _) (q u)) Q = 0
    dsimp only [Q]
    rw [map_add, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    have hsum : (Polynomial.eval₂RingHom (algebraMap ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P')) (q u))
        (∑ i ∈ Finset.range Pu.natDegree, Polynomial.C (coeff_C i) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range Pu.natDegree,
          q.toRingHom ((algebraMap Γ(C_ext_ℂ ep, V_ℂ ep j.1) _) (Pu.coeff i)) * q u ^ i := by
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X, ← hcoeff_C]; rfl
    rw [Polynomial.coe_eval₂RingHom] at hsum
    rw [hsum, add_comm]
    exact hq_ev⟩
  have h_dim0 : ringKrullDim (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') = 0 := by
    have _ : Nontrivial (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') := Ideal.Quotient.nontrivial_iff.mpr hP'.ne_top
    have _ : IsDomain (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') := Ideal.Quotient.isDomain P'
    have _ : Algebra.FiniteType ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') :=
      Algebra.FiniteType.of_surjective q Ideal.Quotient.mk_surjective
    have _ : Algebra.IsAlgebraic ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P') := Algebra.IsIntegral.isAlgebraic
    rw [← ringKrullDim_eq_of_isAlgebraic ℂ ℂ (Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1) ⧸ P')]
    simp
  rw [h_dim0] at h1; exact absurd h1 (by decide)

theorem hevChart_divisor_ext (hF : 2 ≤ Module.finrank ℚ F)
    (ep : ExtParams P 𝔫 cl) (j : ExtNonemptyIdx ep)
    (P' : Ideal Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) [hP' : P'.IsPrime] (hht : P'.height = 1)
    (t_el : Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)) (ht_notin : t_el ∉ P') :
    ∃ (z₀ : InfinitePlace F → ℂ) (hz₀ : z₀ ∈ V_chart ep j.1),
      (∀ p ∈ P', (evChart_ext ep j p).eval hz₀ = 0) ∧
      (evChart_ext ep j t_el).eval hz₀ ≠ 0 := by
  let _ := cExtCAlgebra ep (V_ℂ ep j.1); let _ := y0CAlgebra ep (W_ℂ ep j.1)
  let A := Γ(Y0ℂ (C_ext_O ep), W_ℂ ep j.1)
  have _ : AlgebraicGeometry.IsIntegral (Y0ℂ (C_ext_O ep)) := isIntegral_Y0ℂ_ext ep
  have _ : IsDomain A := have := j.2; ((Y0ℂ (C_ext_O ep)).germToFunctionField_injective (W_ℂ ep j.1)).isDomain _
  have _ := finiteType_W_ℂ ep j.1
  have _ : Finite (ExtIndex ep) := ep.instFiniteExt
  have _ : Fintype (ExtIndex ep) := Fintype.ofFinite _
  obtain ⟨pkg⟩ := exists_ext_sheet_lifts hF ep
  obtain ⟨g_good, hg_good, hgood_pt⟩ := exists_good_section_of_sheetPackage ep j pkg
  obtain ⟨M, L, hL_nz, _, hL_cov⟩ := exists_finite_cusp_limit_rays_ext hF ep
  have h1_dim : (1 : WithBot ℕ∞) ≤ ringKrullDim (A ⧸ P') := by
    have hsum := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℂ P'
    have h2 : (2 : WithBot ℕ∞) ≤ ringKrullDim A := two_le_ringKrullDim_W_ℂ hF ep j
    rw [hht] at hsum; rw [← hsum] at h2
    by_contra hlt; rw [not_le] at hlt
    have h0 : ringKrullDim (A ⧸ P') ≤ 0 := by
      have _ : Nontrivial (A ⧸ P') := Ideal.Quotient.nontrivial_iff.mpr hP'.ne_top
      cases hd : ringKrullDim (A ⧸ P') with
      | bot => exact bot_le
      | coe d =>
        rw [hd] at hlt; simp only [WithBot.coe_lt_one] at hlt
        rw [show d = 0 from Order.lt_one_iff.mp hlt]; rfl
    have : (1 : WithBot ℕ∞) + ringKrullDim (A ⧸ P') ≤ 1 + 0 := add_le_add_right h0 (1 : WithBot ℕ∞)
    rw [add_zero] at this
    exact absurd (le_trans h2 this) (by decide)
  choose a_ray ha_ray using fun (ν : Fin M) (hν : L ν j.1 ≠ 0) ↦
    exists_ratio_avoid_ray ep j P' h1_dim (fun a ↦ L ν a / L ν j.1)
  let fac : Fin M → A := fun ν ↦ if hν : L ν j.1 = 0 then 1 else
    extRatioA ep j (a_ray ν hν) - algebraMap ℂ A (L ν (a_ray ν hν) / L ν j.1)
  have hfac_not (ν : Fin M) : fac ν ∉ P' := by
    dsimp only [fac]; split_ifs with hν
    · exact fun h ↦ hP'.ne_top (Ideal.eq_top_of_isUnit_mem P' h isUnit_one)
    · exact ha_ray ν hν
  have hprod_not : ∏ ν : Fin M, fac ν ∉ P' :=
    Finset.prod_induction fac (· ∉ P') (fun a b ha hb h ↦ (hP'.mem_or_mem h).elim ha hb)
      (fun h ↦ hP'.ne_top (Ideal.eq_top_of_isUnit_mem P' h isUnit_one)) (fun ν _ ↦ hfac_not ν)
  let t_avoid : A := t_el * ∏ ν : Fin M, fac ν
  have ht_avoid : t_avoid ∉ P' := fun h ↦ (hP'.mem_or_mem h).elim ht_notin hprod_not
  obtain ⟨χ₀, hχ₀_ker, hχ₀_t⟩ := TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := ℂ) (K := ℂ) P'
    (by rwa [hP'.isRadical.radical])
  obtain ⟨S_A, hS_A⟩ := Algebra.FiniteType.out (R := ℂ) (A := A)
  let S_eval : Finset A := insert t_avoid (Finset.image (extRatioA ep j) Finset.univ ∪ S_A)
  have hχ_seq : ∀ n : ℕ, ∃ χ : A →ₐ[ℂ] ℂ, χ g_good ≠ 0 ∧
      ∀ s ∈ S_eval, ‖χ s - χ₀ s‖ < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_hom_ne_zero_close_of_finiteType_domain g_good hg_good χ₀ S_eval
      (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose χ hχ_good hχ_close using hχ_seq
  choose τ hz_τ hev_τ using fun n ↦ hgood_pt (χ n) (hχ_good n)
  obtain ⟨φ, δ, γ, hφ_mono, hδ_pos, hγ_mem, hcases⟩ :=
    exists_subseq_compact_or_cusp_escape P 1 cl (extThetaLevelGroup_le_one ep) τ
  have hχ_tend_S (s : A) (hs : s ∈ S_eval) : Tendsto (fun n ↦ χ (φ n) s) atTop (𝓝 (χ₀ s)) :=
    (tendsto_of_norm_sub_lt fun n ↦ hχ_close n s hs).comp hφ_mono.tendsto_atTop
  have hχ_tend (u : A) : Tendsto (fun n ↦ χ (φ n) u) atTop (𝓝 (χ₀ u)) := by
    have hu : u ∈ Algebra.adjoin ℂ (S_A : Set A) := hS_A ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hu
    · intro s hs; exact hχ_tend_S s (Finset.mem_insert_of_mem (Finset.mem_union_right _ hs))
    · intro r
      have heq : (fun n ↦ χ (φ n) (algebraMap ℂ A r)) = fun _ ↦ algebraMap ℂ ℂ r :=
        funext fun n ↦ (χ (φ n)).commutes r
      rw [heq, χ₀.commutes]; exact tendsto_const_nhds
    · intro a b _ _ ha hb; simpa only [map_add] using ha.add hb
    · intro a b _ _ ha hb; simpa only [map_mul] using ha.mul hb
  let w0 : ℤ := ((2 * 2 ^ Module.finrank ℚ F : ℕ) : ℤ)
  have hτ'_ev (n : ℕ) : ∃ hz'_n : (fun w ↦ ((γ n • τ (φ n)) w : ℂ)) ∈ V_chart ep j.1,
      ∀ u : A, (evChart_ext ep j u).eval hz'_n = χ (φ n) u := by
    have hτφ : (fun w ↦ UpperHalfPlane.ofComplex (τ (φ n) w : ℂ)) = τ (φ n) :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ (φ n) w).im_pos
    obtain ⟨hz'_n, heq⟩ := extTheta_smul_eval hF ep j (hγ_mem n) (hz_τ (φ n))
    have hz'' : (fun w ↦ ((γ n • τ (φ n)) w : ℂ)) ∈ V_chart ep j.1 := by simpa only [hτφ] using hz'_n
    refine ⟨hz'', fun u ↦ ?_⟩
    rw [show (evChart_ext ep j u).eval hz'' = (evChart_ext ep j u).eval hz'_n from by
      congr 2; ext w; simp]
    exact (heq u).trans (hev_τ (φ n) u)
  choose hz'_n hev'_n using hτ'_ev
  rcases hcases with ⟨z_lim, hz_lim⟩ | h_inf
  · let τ₀ : HilbertHalfSpace F := δ⁻¹ • z_lim
    have hτ'_lim : Tendsto (fun n ↦ γ n • τ (φ n)) atTop (𝓝 τ₀) := by
      have hcont : Continuous (fun w : HilbertHalfSpace F ↦ δ⁻¹ • w) :=
        continuous_pi fun w ↦ (continuous_const_smul (toGLReal w δ⁻¹)).comp (continuous_apply w)
      have heq : (fun n ↦ γ n • τ (φ n)) = fun n ↦ δ⁻¹ • ((δ * γ n) • τ (φ n)) := by
        ext n w; simp [mul_smul, inv_smul_smul]
      rw [heq]; exact hcont.continuousAt.tendsto.comp hz_lim
    have hj_τ0 : (rmExtNullForm ep j.1).1 τ₀ ≠ 0 := fun hj0 ↦ by
      have ha₀ : ∃ a₀ : ExtIndex ep, (rmExtNullForm ep a₀).1 τ₀ ≠ 0 := by
        rcases pkg.hno_common τ₀ with hf | ⟨k, hk⟩
        · rw [pkg.hf₀_eq] at hf
          by_contra h_all; push Not at h_all
          let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
          let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
          have h_all' (a) : (rmAugNullForm P cl ep.he odd_one ep.hr' a).1 τ₀ = 0 := h_all (Sum.inl a)
          apply hf; rw [holomorphic_sum_smul_apply]; simp [h_all']
        · rw [pkg.hf_eq k] at hk
          by_contra h_all; push Not at h_all
          let _ : Finite (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := ep.instFiniteAug
          let _ : Fintype (RMLevelIndex (P.t cl) ep.e (ep.r' * ep.r' * 1)) := Fintype.ofFinite _
          have h_all' (a) : (rmAugNullForm P cl ep.he odd_one ep.hr' a).1 τ₀ = 0 := h_all (Sum.inl a)
          apply hk; rw [holomorphic_sum_smul_apply]; simp [h_all']
      obtain ⟨a₀, ha₀⟩ := ha₀
      have h_mul (n : ℕ) : χ (φ n) (extRatioA ep j a₀) * (rmExtNullForm ep j.1).1 (γ n • τ (φ n)) =
          (rmExtNullForm ep a₀).1 (γ n • τ (φ n)) := by
        have h1 := extRatioA_eval ep j a₀ (hz'_n n)
        rw [hev'_n n] at h1
        have hτe : (fun w ↦ UpperHalfPlane.ofComplex (((γ n • τ (φ n)) w : ℂ))) = γ n • τ (φ n) :=
          funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ n • τ (φ n)) w).im_pos
        have hjz : (rmExtNullForm ep j.1).1 (γ n • τ (φ n)) ≠ 0 := by
          have hz2 := (hz'_n n).2; rwa [hτe] at hz2
        rw [hτe] at h1; exact (eq_div_iff hjz).mp h1
      have htl := ((hχ_tend (extRatioA ep j a₀)).mul
        ((continuous_of_holomorphicHalfSpaceRing (rmExtNullForm ep j.1)).continuousAt.tendsto.comp hτ'_lim)).congr
        (fun n ↦ h_mul n)
      have htr := (continuous_of_holomorphicHalfSpaceRing (rmExtNullForm ep a₀)).continuousAt.tendsto.comp hτ'_lim
      have heq := tendsto_nhds_unique htl htr
      rw [hj0, mul_zero] at heq; exact ha₀ heq.symm
    let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
    have hτ₀_eq : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
    have hz₀ : z₀ ∈ V_chart ep j.1 := ⟨fun w ↦ (τ₀ w).im_pos, by rwa [hτ₀_eq]⟩
    have hz'_tend : Tendsto (fun n w ↦ ((γ n • τ (φ n)) w : ℂ)) atTop (𝓝 z₀) :=
      tendsto_pi_nhds.mpr fun w ↦
        UpperHalfPlane.continuous_coe.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hτ'_lim) w)
    refine ⟨z₀, hz₀, fun p hp ↦ ?_, ?_⟩
    · have hev_eq : (evChart_ext ep j p).eval hz₀ = χ₀ p := by
        have hcont : Tendsto (fun n ↦ (evChart_ext ep j p).eval (hz'_n n)) atTop (𝓝 ((evChart_ext ep j p).eval hz₀)) := by
          have hc := ((evChart_ext ep j p).2.continuousOn.continuousAt
            ((isOpen_V_chart ep j.1).mem_nhds hz₀)).tendsto.comp hz'_tend
          rw [extendZero_apply_of_mem _ hz₀] at hc
          exact hc.congr fun n ↦ extendZero_apply_of_mem _ (hz'_n n)
        exact tendsto_nhds_unique hcont ((hχ_tend p).congr fun n ↦ (hev'_n n p).symm)
      rw [hev_eq]; exact RingHom.mem_ker.mp (hχ₀_ker hp)
    · have hev_eq : (evChart_ext ep j t_el).eval hz₀ = χ₀ t_el := by
        have hcont : Tendsto (fun n ↦ (evChart_ext ep j t_el).eval (hz'_n n)) atTop
            (𝓝 ((evChart_ext ep j t_el).eval hz₀)) := by
          have hc := ((evChart_ext ep j t_el).2.continuousOn.continuousAt
            ((isOpen_V_chart ep j.1).mem_nhds hz₀)).tendsto.comp hz'_tend
          rw [extendZero_apply_of_mem _ hz₀] at hc
          exact hc.congr fun n ↦ extendZero_apply_of_mem _ (hz'_n n)
        exact tendsto_nhds_unique hcont ((hχ_tend t_el).congr fun n ↦ (hev'_n n t_el).symm)
      rw [hev_eq]; exact fun h0 ↦ hχ₀_t (by dsimp only [t_avoid]; rw [map_mul, h0, zero_mul])
  · exfalso
    obtain ⟨ν, c, hc_ne, hL_lim⟩ := hL_cov δ⁻¹ (inv_mem_GL2Plus hδ_pos)
    have hlim_a (a : ExtIndex ep) : Tendsto
        (fun n ↦ slash w0 δ⁻¹ (fun τ ↦ (rmExtNullForm ep a).1 τ) ((δ * γ n) • τ (φ n)))
        atTop (𝓝 (c * L ν a)) := (hL_lim a).comp h_inf
    have hrat_n (a : ExtIndex ep) (n : ℕ) :
        χ (φ n) (extRatioA ep j a) * slash w0 δ⁻¹ (fun τ ↦ (rmExtNullForm ep j.1).1 τ) ((δ * γ n) • τ (φ n)) =
          slash w0 δ⁻¹ (fun τ ↦ (rmExtNullForm ep a).1 τ) ((δ * γ n) • τ (φ n)) := by
      have hτ_eq : δ⁻¹ • ((δ * γ n) • τ (φ n)) = γ n • τ (φ n) := by simp [mul_smul, inv_smul_smul]
      have hτe : (fun w ↦ UpperHalfPlane.ofComplex (((γ n • τ (φ n)) w : ℂ))) = γ n • τ (φ n) :=
        funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ n • τ (φ n)) w).im_pos
      have hjz : (rmExtNullForm ep j.1).1 (γ n • τ (φ n)) ≠ 0 := by
        have hz2 := (hz'_n n).2; rwa [hτe] at hz2
      have h1 := extRatioA_eval ep j a (hz'_n n); rw [hev'_n n, hτe] at h1
      have hmul := (eq_div_iff hjz).mp h1
      simp only [slash, hτ_eq]
      calc χ (φ n) (extRatioA ep j a) *
            (automorphyFactor w0 δ⁻¹ ((δ * γ n) • τ (φ n)) * (rmExtNullForm ep j.1).1 (γ n • τ (φ n)))
          = automorphyFactor w0 δ⁻¹ ((δ * γ n) • τ (φ n)) *
              (χ (φ n) (extRatioA ep j a) * (rmExtNullForm ep j.1).1 (γ n • τ (φ n))) := by ring
        _ = automorphyFactor w0 δ⁻¹ ((δ * γ n) • τ (φ n)) *
              (rmExtNullForm ep a).1 (γ n • τ (φ n)) := by rw [hmul]
    by_cases hLj : L ν j.1 = 0
    · let a₀ : ExtIndex ep := Sum.inl (Sum.inr ())
      have htl := ((hχ_tend (extRatioA ep j a₀)).mul (hlim_a j.1)).congr (fun n ↦ hrat_n a₀ n)
      have heq := tendsto_nhds_unique htl (hlim_a a₀)
      rw [hLj, mul_zero, mul_zero] at heq
      exact mul_ne_zero hc_ne (hL_nz ν) heq.symm
    · let a_ν := a_ray ν hLj
      have hdiv_tend : Tendsto (fun n ↦ χ (φ n) (extRatioA ep j a_ν)) atTop (𝓝 (L ν a_ν / L ν j.1)) := by
        have hlim_div := (hlim_a a_ν).div (hlim_a j.1) (mul_ne_zero hc_ne hLj)
        rw [mul_div_mul_left _ _ hc_ne] at hlim_div
        refine hlim_div.congr' ?_
        filter_upwards [((hlim_a j.1).eventually_ne (mul_ne_zero hc_ne hLj))] with n hjn
        exact (eq_div_of_mul_eq hjn (hrat_n a_ν n)).symm
      have heq := tendsto_nhds_unique (hχ_tend (extRatioA ep j a_ν)) hdiv_tend
      apply hχ₀_t; dsimp only [t_avoid]; rw [map_mul, map_prod]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ν) ?_)
      simp only [fac, hLj, ↓reduceDIte, map_sub, sub_eq_zero]
      dsimp only [A] at *; rw [AlgHom.commutes χ₀]; exact heq

end DivisorWitness

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
