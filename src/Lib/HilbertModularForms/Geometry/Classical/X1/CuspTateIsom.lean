module

public import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Specialization
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Twist
import TauCeti.RingTheory.Henselian.Basic

/-!
# Tate Curve Isomorphism Criteria over Complete DVRs

Helper lemmas identifying an elliptic curve over a complete DVR whose `j`-invariant matches a
Tate curve `E_q` with `E_q` itself once `-c₆ / c₄` is a square.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing WeierstrassCurve

/-- Two nonzero elements of equal norm in the valued fraction field of a DVR differ by a unit of
the DVR. -/
theorem exists_unit_mul_of_norm_eq {V K Γ₀ : Type*} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued K Γ₀] [Algebra V K] (hv : (Valued.v : Valuation K Γ₀).Integers V)
    {a b : K} (hb : b ≠ 0) (hveq : Valued.v a = Valued.v b) :
    ∃ u : Vˣ, a = algebraMap V K u * b := by
  have ha0 : a ≠ 0 := fun h ↦ by
    rw [h, map_zero, eq_comm, Valuation.zero_iff] at hveq
    exact hb hveq
  have h1 : Valued.v (a / b) ≤ 1 := by
    rw [map_div₀, hveq, div_self ((Valuation.ne_zero_iff _).mpr hb)]
  have h2 : Valued.v (b / a) ≤ 1 := by
    rw [map_div₀, hveq, div_self ((Valuation.ne_zero_iff _).mpr hb)]
  obtain ⟨u, hu⟩ := hv.exists_of_le_one h1
  obtain ⟨v, hv'⟩ := hv.exists_of_le_one h2
  have huv : u * v = 1 := hv.hom_inj <| by
    rw [map_mul, map_one, hu, hv', div_mul_div_cancel₀ hb, div_self ha0]
  exact ⟨⟨u, v, huv, mul_comm u v ▸ huv⟩, by simp [hu, div_mul_cancel₀ _ hb]⟩

/-- For a Tate curve `E_q` over the complete valued fraction field of a DVR `W` of residue
characteristic zero, `-c₆ / c₄` is congruent to `1` modulo the maximal ideal and hence a square. -/
theorem isSquare_neg_c6_div_c4_tateCurveAt {W K₀ Γ₀ : Type} [CommRing W] [IsDomain W]
    [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    [CharZero (ResidueField W)]
    [NormedField K₀] [CompleteSpace K₀] [IsUltrametricDist K₀]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K₀ Γ₀] [Algebra W K₀]
    (hv : (Valued.v : Valuation K₀ Γ₀).Integers W)
    (hnorm_le : ∀ z : K₀, ‖z‖ ≤ 1 ↔ Valued.v z ≤ 1)
    (hnorm_eq : ∀ z : K₀, ‖z‖ = 1 ↔ Valued.v z = 1)
    (q : K₀ˣ) (hq : ‖(q : K₀)‖ < 1) :
    ∃ r : K₀, r ^ 2 = -((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄) := by
  let _ : HenselianLocalRing W := IsAdicComplete.henselianLocalRing W
  have hc4_sub : ‖(tateCurveAt q hq).c₄ - 1‖ ≤ ‖(q : K₀)‖ := by
    rw [tateCurveAt_c₄, tateCurve_c₄, map_add, map_one, add_sub_cancel_left]
    exact norm_evalIntSeries_le_of_constantCoeff_eq_zero (q : K₀) hq (by
      simp [constantCoeff_divisorSumSeries])
  have hc6_add : ‖(tateCurveAt q hq).c₆ + 1‖ ≤ ‖(q : K₀)‖ := by
    rw [tateCurveAt_def, map_c₆, tateCurve_c₆, map_add, map_neg, map_one, neg_add_cancel_comm]
    exact norm_evalIntSeries_le_of_constantCoeff_eq_zero (q : K₀) hq (by
      simp [constantCoeff_divisorSumSeries])
  have hc4_ne : (tateCurveAt q hq).c₄ ≠ 0 := by
    intro h0
    rw [h0, zero_sub, norm_neg, norm_one] at hc4_sub
    exact not_lt_of_ge hc4_sub hq
  have hdiff : ‖-((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄) - 1‖ < 1 := by
    have heq : -((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄) - 1 =
        -((tateCurveAt q hq).c₆ + 1 + ((tateCurveAt q hq).c₄ - 1)) / (tateCurveAt q hq).c₄ := by
      field_simp [hc4_ne]; ring
    rw [heq, norm_div, norm_neg, norm_tateCurveAt_c₄, div_one]
    exact lt_of_le_of_lt ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hc6_add hc4_sub)) hq
  have hle : Valued.v (-((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄) - 1) ≤ 1 :=
    (hnorm_le _).mp hdiff.le
  obtain ⟨m, hm⟩ := hv.exists_of_le_one hle
  have hm_mem : m ∈ maximalIdeal W := by
    by_contra hm_nmem
    have hmu : IsUnit m := notMem_maximalIdeal.mp hm_nmem
    have hv1 : Valued.v (algebraMap W K₀ m) = 1 := hv.one_of_isUnit hmu
    have hn1 : ‖algebraMap W K₀ m‖ = 1 := (hnorm_eq _).mpr hv1
    rw [hm] at hn1
    exact hdiff.ne hn1
  have hu2 : IsUnit (2 : W) := by
    rw [← residue_ne_zero_iff_isUnit, map_ofNat]
    exact two_ne_zero
  obtain ⟨a, ha, _⟩ :=
    HenselianRing.exists_pow_eq_and_sub_one_mem_of_sub_one_mem le_rfl hu2 (w := 1 + m)
      (by rw [add_sub_cancel_left]; exact hm_mem)
  refine ⟨algebraMap W K₀ a, ?_⟩
  rw [← map_pow, ha, map_add, map_one, hm]
  ring

/-- If an elliptic curve `E` over a complete ultrametric field `K₀` of characteristic zero has the
same `j`-invariant as `tateCurveAt q hq` and both curves have square `-c₆ / c₄`, then `E` is
isomorphic to `tateCurveAt q hq` over `K₀`. -/
theorem exists_variableChange_tateCurveAt_of_j_eq {K₀ : Type} [NormedField K₀]
    [CompleteSpace K₀] [IsUltrametricDist K₀] [CharZero K₀]
    (E : WeierstrassCurve K₀) [E.IsElliptic] (q : K₀ˣ) (hq : ‖(q : K₀)‖ < 1)
    (hj : (tateCurveAt q hq).j = E.j)
    (hsE : ∃ s : K₀, s ^ 2 = -(E.c₆ / E.c₄))
    (hsT : ∃ r : K₀, r ^ 2 = -((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄)) :
    ∃ C : VariableChange K₀, C • tateCurveAt q hq = E := by
  have h2 : (2 : K₀) ≠ 0 := two_ne_zero
  obtain ⟨η, hη, -⟩ := existsUnique_isQuadraticTwistBy_tateCurveAt h2 E q hq hj
  rw [isQuadraticTwistBy_iff] at hη
  obtain ⟨d, a, ha, ha_gal, ⟨C, hC⟩⟩ := hη
  obtain ⟨s, hs⟩ := hsE
  obtain ⟨r, hr⟩ := hsT
  have hc4_ne : (tateCurveAt q hq).c₄ ≠ 0 := fun h ↦
    tateCurveAt_j_ne_zero q hq ((tateCurveAt q hq).j_eq_zero h)
  have hE4_ne : E.c₄ ≠ 0 := fun h ↦
    (hj ▸ tateCurveAt_j_ne_zero q hq) (E.j_eq_zero h)
  have h4 := congrArg WeierstrassCurve.c₄ hC
  have h6 := congrArg WeierstrassCurve.c₆ hC
  rw [variableChange_c₄, c₄_quadraticTwistOf] at h4
  rw [variableChange_c₆, c₆_quadraticTwistOf] at h6
  simp only [zero_pow (by norm_num : 2 ≠ 0), mul_neg, zero_sub, neg_neg] at h4 h6
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_pow (by norm_num), eq_comm, neg_eq_zero, div_eq_zero_iff] at hr
    rcases hr with hc6 | hc4
    · exact tateCurveAt_j_ne_1728 q hq ((tateCurveAt q hq).j_eq_1728_iff.mpr hc6)
    · exact hc4_ne hc4
  have hd_eq : (d : K₀) = (s / (2 * (C.u⁻¹ : K₀ˣ) * r)) ^ 2 := by
    have h4' : E.c₄ = (C.u⁻¹ : K₀ˣ) ^ 4 * (4 * (d : K₀)) ^ 2 * (tateCurveAt q hq).c₄ := by
      simpa [mul_assoc] using h4.symm
    have h6' : E.c₆ = (C.u⁻¹ : K₀ˣ) ^ 6 * (4 * (d : K₀)) ^ 3 * (tateCurveAt q hq).c₆ := by
      simpa [mul_assoc] using h6.symm
    have hratio : -(E.c₆ / E.c₄) =
        (C.u⁻¹ : K₀ˣ) ^ 2 * (4 * (d : K₀)) * -((tateCurveAt q hq).c₆ / (tateCurveAt q hq).c₄) := by
      rw [h4', h6']
      have hd0 : (d : K₀) ≠ 0 := d.ne_zero
      have hu0 : ((C.u⁻¹ : K₀ˣ) : K₀) ≠ 0 := Units.ne_zero _
      field_simp [hc4_ne, hd0, hu0]
    rw [← hs, ← hr] at hratio
    have hdiv : (s / (2 * (C.u⁻¹ : K₀ˣ) * r)) ^ 2 = (d : K₀) := by
      have hu0 : ((C.u⁻¹ : K₀ˣ) : K₀) ≠ 0 := Units.ne_zero _
      rw [div_pow, mul_pow, mul_pow, div_eq_iff
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0)) (pow_ne_zero 2 hr_ne))]
      linear_combination hratio
    exact hdiv.symm
  set w : K₀ := s / (2 * (C.u⁻¹ : K₀ˣ) * r)
  have hpm : a = algebraMap K₀ (AlgebraicClosure K₀) w ∨
      a = -algebraMap K₀ (AlgebraicClosure K₀) w := by
    rw [hd_eq, map_pow] at ha
    exact sq_eq_sq_iff_eq_or_eq_neg.mp ha
  have hη1 : (tateCurveAt q hq).IsQuadraticTwistBy E 1 := by
    rw [isQuadraticTwistBy_iff]
    refine ⟨d, a, ha, fun g ↦ ?_, ⟨C, hC⟩⟩
    have hg : g a = a := by
      rcases hpm with h | h <;> simp [h]
    simp [hg]
  exact (isQuadraticTwistBy_one_iff h2).mp hη1

/-- An additive equivalence restricts to an additive equivalence on `n`-torsion subgroups. -/
def torsionByEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B] (e : A ≃+ B) (n : ℤ) :
    AddSubgroup.torsionBy A n ≃+ AddSubgroup.torsionBy B n where
  toFun P := ⟨e P.1, by
    change n • e P.1 = 0
    have hP : n • P.1 = 0 := P.2
    rw [← map_zsmul, hP, map_zero]⟩
  invFun P := ⟨e.symm P.1, by
    change n • e.symm P.1 = 0
    have hP : n • P.1 = 0 := P.2
    rw [← map_zsmul, hP, map_zero]⟩
  left_inv P := Subtype.ext (e.symm_apply_apply P.1)
  right_inv P := Subtype.ext (e.apply_symm_apply P.1)
  map_add' P Q := Subtype.ext (e.map_add P.1 Q.1)

end Lib.HilbertModularForms.Geometry.Classical.X1
