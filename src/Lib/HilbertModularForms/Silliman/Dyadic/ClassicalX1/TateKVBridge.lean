module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateSeriesO
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Coordinates
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Formal Tate Curve Invariants and Valued-Field Specialization Helpers

Proves `(j - 1728)⁻¹ ∈ X * O⟦X⟧` and specialized `evalIntSeries` / `tateUniformizationX` /
`tateUniformizationY` evaluation bridges for `powOToKV : O⟦X⟧ →+* KVal O`.
-/

@[expose] public section

noncomputable section

open PowerSeries TauCeti WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section AlgebraicInvariants

lemma c₄_pow_three_sub_c₆_sq {R : Type*} [CommRing R] (W : WeierstrassCurve R) :
    W.c₄ ^ 3 - W.c₆ ^ 2 = 1728 * W.Δ := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.Δ,
    WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

lemma constantCoeff_tateCurve_c₆ : constantCoeff tateCurve.c₆ = -1 := by
  rw [tateCurve_c₆]
  simp [constantCoeff_divisorSumSeries]

lemma isUnit_powSubstRingHom_c₆ (O : Type) [CommRing O] {e : ℕ} (he : e ≠ 0) :
    IsUnit (powSubstRingHom O he tateCurve.c₆) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, powSubstRingHom, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, PowerSeries.coe_substAlgHom, PowerSeries.constantCoeff_subst_X_pow he,
    constantCoeff_tateCurve_c₆]
  simp

lemma powSubstRingHom_Δ_eq (O : Type) [CommRing O] {e : ℕ} (he : e ≠ 0) :
    ∃ u : PowerSeries O, IsUnit u ∧ powSubstRingHom O he tateCurve.Δ = X ^ e * u := by
  obtain ⟨u₀, -, hu₀, hΔ⟩ := exists_tateCurve_Δ_eq_X_mul
  refine ⟨powSubstRingHom O he u₀, hu₀.map _, ?_⟩
  rw [hΔ, map_mul, powSubstRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    PowerSeries.coe_substAlgHom, PowerSeries.subst_X (PowerSeries.HasSubst.X_pow he)]

lemma isElliptic_tateCurvePowO_frac (O : Type) [CommRing O] [IsDomain O] {e : ℕ} (he : e ≠ 0) :
    ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).IsElliptic := by
  obtain ⟨u, hu, hΔ⟩ := powSubstRingHom_Δ_eq O he
  refine ⟨?_⟩
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, tateCurvePowO,
    WeierstrassCurve.map_Δ, hΔ, map_mul, map_pow]
  have hXF : algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) X ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries O) _)).mpr PowerSeries.X_ne_zero
  exact (pow_ne_zero e hXF).isUnit.mul (hu.map _)

lemma j_sub_1728_inv_tateCurvePowO (O : Type) [CommRing O] [IsDomain O] {e : ℕ} (he : e ≠ 0) :
    let E := (tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))
    let _ := isElliptic_tateCurvePowO_frac O he
    ∃ w : PowerSeries O, IsUnit w ∧ E.j - 1728 ≠ 0 ∧
      (E.j - 1728)⁻¹ = algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) (X ^ e * w) := by
  intro E hE
  let φ : PowerSeries O →+* FractionRing (PowerSeries O) := algebraMap (PowerSeries O) _
  obtain ⟨u, hu, hΔ⟩ := powSubstRingHom_Δ_eq O he
  have hc6_u : IsUnit (powSubstRingHom O he tateCurve.c₆) := isUnit_powSubstRingHom_c₆ O he
  let w : PowerSeries O := u * (hc6_u.unit⁻¹ : (PowerSeries O)ˣ) ^ 2
  have hc6_eq : E.c₆ = φ (powSubstRingHom O he tateCurve.c₆) := by
    simp [E, WeierstrassCurve.baseChange, tateCurvePowO, WeierstrassCurve.map_c₆, φ]
  have hΔ_eq : (E.Δ' : FractionRing (PowerSeries O)) = φ (X ^ e * u) := by
    rw [WeierstrassCurve.coe_Δ']
    simp [E, WeierstrassCurve.baseChange, tateCurvePowO, WeierstrassCurve.map_Δ, hΔ, φ]
  have hsub : (E.j - 1728) * φ (X ^ e * w) = 1 := by
    have hj : E.j = E.c₄ ^ 3 * (E.Δ'⁻¹ : (FractionRing (PowerSeries O))ˣ) := by
      rw [WeierstrassCurve.j, mul_comm]
    have hid : E.c₄ ^ 3 - 1728 * (E.Δ' : FractionRing (PowerSeries O)) = E.c₆ ^ 2 := by
      have := c₄_pow_three_sub_c₆_sq E
      rw [WeierstrassCurve.coe_Δ']; linear_combination this
    calc (E.j - 1728) * φ (X ^ e * w)
        = (E.c₄ ^ 3 * ((E.Δ'⁻¹ : (FractionRing (PowerSeries O))ˣ) * (E.Δ' : FractionRing (PowerSeries O))) -
            1728 * (E.Δ' : FractionRing (PowerSeries O))) * (φ (hc6_u.unit⁻¹ : (PowerSeries O)ˣ)) ^ 2 := by
          rw [hj]
          dsimp only [w]
          rw [← mul_assoc (X ^ e), map_mul, map_pow, ← hΔ_eq]
          ring
      _ = (E.c₄ ^ 3 - 1728 * (E.Δ' : FractionRing (PowerSeries O))) *
            (φ (hc6_u.unit⁻¹ : (PowerSeries O)ˣ)) ^ 2 := by
          rw [Units.inv_mul, mul_one]
      _ = E.c₆ ^ 2 * (φ (hc6_u.unit⁻¹ : (PowerSeries O)ˣ)) ^ 2 := by rw [hid]
      _ = (φ (powSubstRingHom O he tateCurve.c₆ * (hc6_u.unit⁻¹ : (PowerSeries O)ˣ))) ^ 2 := by
          rw [hc6_eq, map_mul, mul_pow]
      _ = 1 := by rw [hc6_u.mul_val_inv, map_one, one_pow]
  have hne : E.j - 1728 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hsub; exact zero_ne_one hsub
  exact ⟨w, hu.mul ((Units.isUnit _).pow 2), hne, inv_eq_of_mul_eq_one_right hsub⟩

end AlgebraicInvariants

section KVHelpers

abbrev KVal (O : Type) [CommRing O] [IsDomain O] :=
  WithVal (ValuationRing.valuation (PowerSeries (FractionRing O))
    (FractionRing (PowerSeries (FractionRing O))))

lemma pow_X_div_pow_X_norm {R : Type*} [CommRing R] [IsDomain R] (f : PowerSeries R)
    (N : ℕ) : ∃ p : Polynomial R, ∃ r : PowerSeries R, f = (p : PowerSeries R) + X ^ N * r := by
  let p : Polynomial R := ∑ k ∈ Finset.range N, Polynomial.monomial k (coeff k f)
  have hsub : ∀ k < N, coeff k (f - (p : PowerSeries R)) = 0 := by
    intro k hk
    rw [map_sub, Polynomial.coeff_coe]
    dsimp only [p]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range, hk, ↓reduceIte, sub_self]
  obtain ⟨r, hr⟩ := PowerSeries.X_pow_dvd_iff.mpr hsub
  exact ⟨p, r, by linear_combination hr⟩

def powOToPowK0 (O : Type) [CommRing O] [IsDomain O] :
    PowerSeries O →+* PowerSeries (FractionRing O) :=
  PowerSeries.map (algebraMap O (FractionRing O))

lemma injective_powOToPowK0 (O : Type) [CommRing O] [IsDomain O] :
    Function.Injective (powOToPowK0 O) := by
  intro f g h; ext n
  exact IsFractionRing.injective O (FractionRing O) (by simpa [powOToPowK0] using congrArg (coeff n) h)

def powOToKV (O : Type) [CommRing O] [IsDomain O] : PowerSeries O →+* KVal O :=
  (algebraMap (PowerSeries (FractionRing O)) (KVal O)).comp (powOToPowK0 O)

lemma injective_powOToKV (O : Type) [CommRing O] [IsDomain O] :
    Function.Injective (powOToKV O) :=
  (IsFractionRing.injective (PowerSeries (FractionRing O)) _).comp (injective_powOToPowK0 O)

def fracPowOToKV (O : Type) [CommRing O] [IsDomain O] :
    FractionRing (PowerSeries O) →+* KVal O :=
  IsFractionRing.lift (injective_powOToKV O)

lemma ringHom_powSubst_eq_evalIntSeries {O : Type} {K : Type*} [CommRing O] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (ψ : PowerSeries O →+* K) {e : ℕ} (he : e ≠ 0)
    (hq : ‖ψ (X ^ e)‖ < 1) (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1) (g : PowerSeries ℤ) :
    ψ (powSubstRingHom O he g) = TauCeti.evalIntSeries (ψ (X ^ e)) hq g := by
  let q : K := ψ (X ^ e)
  have heq : ∀ p : Polynomial ℤ, ψ (powSubstRingHom O he (p : PowerSeries ℤ)) =
      TauCeti.evalIntSeries q hq (p : PowerSeries ℤ) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ => simp only [Polynomial.coe_add, map_add, ih₁, ih₂]
    | monomial k a =>
      have hC : ((Polynomial.C a : Polynomial ℤ) : PowerSeries ℤ) = (a : PowerSeries ℤ) := by
        rw [Polynomial.coe_C, ← map_intCast (C : ℤ →+* PowerSeries ℤ), Int.cast_id]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, hC, Polynomial.coe_pow,
        Polynomial.coe_X, map_mul, map_mul, map_pow, map_pow, map_intCast, map_intCast]
      have hX1 : ψ (powSubstRingHom O he X) = q := by
        rw [powSubstRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, PowerSeries.coe_substAlgHom,
          PowerSeries.subst_X (PowerSeries.HasSubst.X_pow he)]
      simp only [map_mul, map_pow, map_intCast, hX1, TauCeti.evalIntSeries_X]
  by_contra hne
  have hpos : 0 < ‖ψ (powSubstRingHom O he g) - TauCeti.evalIntSeries q hq g‖ :=
    norm_sub_pos_iff.mpr hne
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq).eventually
    (eventually_lt_nhds hpos) |>.exists
  obtain ⟨p, r, hgr⟩ := pow_X_div_pow_X_norm g N
  have hsub1 : ψ (powSubstRingHom O he g) - TauCeti.evalIntSeries q hq g =
      ψ (powSubstRingHom O he (X ^ N * r)) - TauCeti.evalIntSeries q hq (X ^ N * r) := by
    have hA : ψ (powSubstRingHom O he g) = ψ (powSubstRingHom O he ↑p) + ψ (powSubstRingHom O he (X ^ N * r)) := by
      rw [hgr, map_add, map_add]
    have hB : TauCeti.evalIntSeries q hq g = TauCeti.evalIntSeries q hq ↑p + TauCeti.evalIntSeries q hq (X ^ N * r) := by
      rw [hgr, map_add]
    rw [hA, hB, heq p]; ring
  have h1 : ‖ψ (powSubstRingHom O he (X ^ N * r))‖ ≤ ‖q‖ ^ N := by
    rw [map_mul, map_pow, powSubstRingHom, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      PowerSeries.coe_substAlgHom, PowerSeries.subst_X (PowerSeries.HasSubst.X_pow he),
      map_mul, map_pow, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (hle _) (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
  have h2 : ‖TauCeti.evalIntSeries q hq (X ^ N * r)‖ ≤ ‖q‖ ^ N := by
    rw [map_mul, map_pow, TauCeti.evalIntSeries_X, norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left (TauCeti.norm_evalIntSeries_le_one q hq r)
      (pow_nonneg (norm_nonneg _) _)).trans_eq (mul_one _)
  have hmax : ‖ψ (powSubstRingHom O he g) - TauCeti.evalIntSeries q hq g‖ ≤ ‖q‖ ^ N := by
    rw [hsub1, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (by simpa only [norm_neg] using h2))
  linarith

lemma ringHom_mkOneSidedSum_eq {O : Type} {K : Type*} [CommRing O] [NormedField K]
    (ψ : PowerSeries O →+* K) (hX_pos : 0 < ‖ψ PowerSeries.X‖) (hX_lt : ‖ψ PowerSeries.X‖ < 1)
    (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1)
    (g : ℕ → PowerSeries O) (hg : ∀ n k : ℕ, k < n + 1 → coeff k (g n) = 0)
    (f : ℕ → K) (hf : Summable f) (hterm : ∀ n : ℕ, ψ (g n) = f n) :
    ψ (mkOneSidedSum g) = ∑' n : ℕ, f n := by
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ψ (g n))
      Filter.atTop (nhds (∑' n : ℕ, f n)) := by
    simpa only [hterm] using hf.hasSum.tendsto_sum_nat
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, ψ (g n))
      Filter.atTop (nhds (ψ (mkOneSidedSum g))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hX_lt).eventually
      (eventually_lt_nhds hε) |>.exists
    refine ⟨N₀, fun N hNN₀ ↦ ?_⟩
    rw [dist_comm, dist_eq_norm, ← map_sum, ← map_sub]
    obtain ⟨r, hr⟩ := PowerSeries.X_pow_dvd_iff.mpr fun k hk ↦ coeff_mkOneSidedSum_sub g hg N k hk
    rw [hr, map_mul, map_pow, norm_mul, norm_pow]
    calc ‖ψ PowerSeries.X‖ ^ N * ‖ψ r‖
        ≤ ‖ψ PowerSeries.X‖ ^ N * 1 := mul_le_mul_of_nonneg_left (hle r) (pow_nonneg (norm_nonneg _) _)
      _ = ‖ψ PowerSeries.X‖ ^ N := mul_one _
      _ ≤ ‖ψ PowerSeries.X‖ ^ N₀ := pow_le_pow_of_le_one hX_pos.le hX_lt.le hNN₀
      _ < ε := hN₀
  exact tendsto_nhds_unique ht2 ht1

lemma ringHom_inv_one_sub {R K : Type*} [CommRing R] [Field K] (ψ : R →+* K)
    (a : R) (ha : IsUnit (1 - a)) : ψ (ha.unit⁻¹ : Rˣ) = (1 - ψ a)⁻¹ := by
  have hm := congrArg ψ ha.mul_val_inv
  rw [map_mul, map_sub, map_one] at hm
  exact eq_inv_of_mul_eq_one_right hm

lemma ringHom_q_u_neg {O : Type} {K : Type*} [CommRing O] [Field K] (ψ : PowerSeries O →+* K)
    (e δ n : ℕ) (heδ : δ < e) (ζ : Oˣ) (hX0 : ψ X ≠ 0) :
    ψ (X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)) =
      ψ (X ^ e) ^ (n + 1) * (ψ (X ^ δ * C (ζ : O)))⁻¹ := by
  have hsub : δ ≤ e * (n + 1) := by have := tate_sub_le (n := n) heδ; omega
  have hζ_inv : ψ (C ((ζ⁻¹ : Oˣ) : O)) = (ψ (C (ζ : O)))⁻¹ := by
    apply eq_inv_of_mul_eq_one_right; rw [← map_mul, ← map_mul]; simp
  rw [map_mul, map_pow, map_mul, map_pow, mul_inv, hζ_inv, ← pow_mul, ← mul_assoc]
  congr 1
  rw [map_pow, ← zpow_natCast (ψ X) (e * (n + 1) - δ), ← zpow_natCast (ψ X) (e * (n + 1)),
    ← zpow_natCast (ψ X) δ, ← zpow_neg, ← zpow_add₀ hX0]
  congr 1; omega

lemma ringHom_tateCurvePowO_eq {O : Type} {K : Type*} [CommRing O] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (ψ : PowerSeries O →+* K)
    {e : ℕ} (he : e ≠ 0) (q : Kˣ) (hq_val : (q : K) = ψ (X ^ e))
    (hq : ‖(q : K)‖ < 1) (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1) :
    (tateCurvePowO O he).map ψ = tateCurveAt q hq := by
  rw [tateCurvePowO, WeierstrassCurve.map_map, tateCurveAt_def]
  congr 1
  ext g
  simpa only [RingHom.comp_apply, ← hq_val] using
    ringHom_powSubst_eq_evalIntSeries ψ he (hq_val ▸ hq) hle g

lemma ringHom_tateXPowO_eq {O : Type} {K : Type*} [CommRing O] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (ψ : PowerSeries O →+* K)
    {e δ : ℕ} (heδ : δ < e) (ζ : Oˣ) (h0 : IsUnit (1 - X ^ δ * C (ζ : O)))
    (q u : Kˣ) (hq_val : (q : K) = ψ (X ^ e)) (hu_val : (u : K) = ψ (X ^ δ * C (ζ : O)))
    (hX_pos : 0 < ‖ψ PowerSeries.X‖) (hX_lt : ‖ψ PowerSeries.X‖ < 1)
    (hq : ‖(q : K)‖ < 1) (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1) :
    ψ (tateXPowO e δ heδ ζ h0) = tateUniformizationX q u := by
  have he : e ≠ 0 := by omega
  have hsum : ψ (mkOneSidedSum (tateSeriesTermX e δ heδ ζ)) =
      (∑' n : ℕ, (q : K) ^ (n + 1) * u / (1 - (q : K) ^ (n + 1) * u) ^ 2) +
      (∑' n : ℕ, (q : K) ^ (n + 1) * (u : K)⁻¹ /
        (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 2) := by
    rw [← (summable_tateUniformizationX_nat _ hq _).tsum_add
      (summable_tateUniformizationX_nat _ hq _)]
    refine ringHom_mkOneSidedSum_eq ψ hX_pos hX_lt hle _
      (coeff_tateSeriesTermX_eq_zero e δ heδ ζ) _
      ((summable_tateUniformizationX_nat _ hq _).add (summable_tateUniformizationX_nat _ hq _))
      fun n ↦ ?_
    have ha₁ : ψ (X ^ (e * (n + 1) + δ) * C (ζ : O)) = (q : K) ^ (n + 1) * u := by
      rw [pow_add, mul_assoc, map_mul, map_pow, pow_mul, ← map_pow ψ X e, ← hq_val, hu_val]
    have ha₂ : ψ (X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)) = (q : K) ^ (n + 1) * (u : K)⁻¹ := by
      rw [ringHom_q_u_neg ψ e δ n heδ ζ (norm_pos_iff.mp hX_pos), hq_val, hu_val]
    simp only [tateSeriesTermX, map_add, map_mul, map_pow]
    rw [ringHom_inv_one_sub, ringHom_inv_one_sub,
      show ψ X ^ (e * (n + 1) + δ) * ψ (C (ζ : O)) = ψ (X ^ (e * (n + 1) + δ) * C (ζ : O)) by
        rw [map_mul, map_pow],
      show ψ X ^ (e * (n + 1) - δ) * ψ (C ((ζ⁻¹ : Oˣ) : O)) =
        ψ (X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)) by rw [map_mul, map_pow],
      ha₁, ha₂, div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]
  have hs1 : ψ (powSubstRingHom O he (divisorSumSeries 1)) = divisorSumAt 1 (q : K) := by
    have h := ringHom_powSubst_eq_evalIntSeries ψ he (hq_val ▸ hq) hle (divisorSumSeries 1)
    rw [evalIntSeries_divisorSumSeries] at h
    exact hq_val ▸ h
  have hinv0 : ψ (h0.unit⁻¹ : (PowerSeries O)ˣ) = (1 - (u : K))⁻¹ := by
    rw [ringHom_inv_one_sub ψ _ h0, hu_val]
  simp only [tateXPowO, map_sub, map_add, map_mul, map_pow, map_ofNat]
  rw [show ψ X ^ δ * ψ (C (ζ : O)) = (u : K) by rw [← map_pow, ← map_mul, hu_val], hinv0,
    show ψ (powSubstRingHom O (by omega : e ≠ 0) (divisorSumSeries 1)) = divisorSumAt 1 (q : K) from hs1,
    hsum, tateUniformizationX_eq_tsum_nat q hq u, div_eq_mul_inv, inv_pow]
  ring

lemma ringHom_tateYPowO_eq {O : Type} {K : Type*} [CommRing O] [NormedField K]
    [CompleteSpace K] [IsUltrametricDist K] (ψ : PowerSeries O →+* K)
    {e δ : ℕ} (heδ : δ < e) (ζ : Oˣ) (h0 : IsUnit (1 - X ^ δ * C (ζ : O)))
    (q u : Kˣ) (hq_val : (q : K) = ψ (X ^ e)) (hu_val : (u : K) = ψ (X ^ δ * C (ζ : O)))
    (hX_pos : 0 < ‖ψ PowerSeries.X‖) (hX_lt : ‖ψ PowerSeries.X‖ < 1)
    (hq : ‖(q : K)‖ < 1) (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1) :
    ψ (tateYPowO e δ heδ ζ h0) = tateUniformizationY q u := by
  have he : e ≠ 0 := by omega
  have hsum : ψ (mkOneSidedSum (tateSeriesTermY e δ heδ ζ)) =
      (∑' n : ℕ, ((q : K) ^ (n + 1) * u) ^ 2 / (1 - (q : K) ^ (n + 1) * u) ^ 3) +
      (∑' n : ℕ, -((q : K) ^ (n + 1) * (u : K)⁻¹) /
        (1 - (q : K) ^ (n + 1) * (u : K)⁻¹) ^ 3) := by
    rw [← (summable_tateUniformizationY_nat _ hq _).tsum_add
      (summable_tateUniformizationY_nat_neg _ hq _)]
    refine ringHom_mkOneSidedSum_eq ψ hX_pos hX_lt hle _
      (coeff_tateSeriesTermY_eq_zero e δ heδ ζ) _
      ((summable_tateUniformizationY_nat _ hq _).add (summable_tateUniformizationY_nat_neg _ hq _))
      fun n ↦ ?_
    have ha₁ : ψ (X ^ (e * (n + 1) + δ) * C (ζ : O)) = (q : K) ^ (n + 1) * u := by
      rw [pow_add, mul_assoc, map_mul, map_pow, pow_mul, ← map_pow ψ X e, ← hq_val, hu_val]
    have ha₂ : ψ (X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)) = (q : K) ^ (n + 1) * (u : K)⁻¹ := by
      rw [ringHom_q_u_neg ψ e δ n heδ ζ (norm_pos_iff.mp hX_pos), hq_val, hu_val]
    simp only [tateSeriesTermY, map_sub, map_mul, map_pow]
    rw [ringHom_inv_one_sub, ringHom_inv_one_sub,
      show ψ X ^ (e * (n + 1) + δ) * ψ (C (ζ : O)) = ψ (X ^ (e * (n + 1) + δ) * C (ζ : O)) by
        rw [map_mul, map_pow],
      show ψ X ^ (e * (n + 1) - δ) * ψ (C ((ζ⁻¹ : Oˣ) : O)) =
        ψ (X ^ (e * (n + 1) - δ) * C ((ζ⁻¹ : Oˣ) : O)) by rw [map_mul, map_pow],
      ha₁, ha₂, sub_eq_add_neg, div_eq_mul_inv, neg_div, div_eq_mul_inv, inv_pow, inv_pow]
  have hs1 : ψ (powSubstRingHom O he (divisorSumSeries 1)) = divisorSumAt 1 (q : K) := by
    have h := ringHom_powSubst_eq_evalIntSeries ψ he (hq_val ▸ hq) hle (divisorSumSeries 1)
    rw [evalIntSeries_divisorSumSeries] at h
    exact hq_val ▸ h
  have hinv0 : ψ (h0.unit⁻¹ : (PowerSeries O)ˣ) = (1 - (u : K))⁻¹ := by
    rw [ringHom_inv_one_sub ψ _ h0, hu_val]
  simp only [tateYPowO, map_add, map_mul, map_pow]
  rw [show ψ X ^ δ * ψ (C (ζ : O)) = (u : K) by rw [← map_pow, ← map_mul, hu_val], hinv0,
    show ψ (powSubstRingHom O (by omega : e ≠ 0) (divisorSumSeries 1)) = divisorSumAt 1 (q : K) from hs1,
    hsum, tateUniformizationY_eq_tsum_nat q hq u, div_eq_mul_inv, inv_pow]
  ring

end KVHelpers

end Lib.HilbertModularForms.Geometry.Classical.X1
