module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateIsom
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTateSplit
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.RingTheory.Henselian.Basic
import TauCeti.RingTheory.Huber.CompleteRankOneBase.FractionRing

/-!
# Splitting Elliptic-Curve `M'`-Torsion via Tate Uniformization

Using `exists_completeDVR_tate_split` from `CuspTateSplit` and `exists_variableChange_tateCurveAt_of_j_eq`
from `CuspTateIsom`, we show that for an elliptic curve `E` over a complete DVR `V` with residue
characteristic zero, `c₄, c₆ ∈ Vˣ`, and `Δ = u_Δ · x^(w · M')`, there is a finite étale complete
DVR `W / V` preserving `x` such that over `K = Frac(W)`, every `M'`-torsion point of `E` over
`AlgebraicClosure K` is already `K`-rational.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing WeierstrassCurve
open scoped AddSubgroup

private theorem exists_tate_unit_of_tate_div (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    {x : V} (hx : Irreducible x) {M' : ℕ} (hM' : 1 ≤ M')
    (E : WeierstrassCurve V) (hc4 : IsUnit E.c₄)
    (u_Δ : Vˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : V) * x ^ (w * M')) :
    ∃ u₀ : Vˣ,
      let _ : TopologicalSpace V := (Ideal.span {x}).adicTopology
      have _ := isCompleteRankOneBase_of_isDiscreteValuationRing hx
      let vV := ValuationRing.valuation V (FractionRing V)
      let K_V := WithVal vV
      let _ : (Valued.v (R := K_V)).RankOne := Classical.choice
        (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal x (FractionRing V))
      let _ : NormedField K_V := Valued.toNormedField K_V _
      have _ : CompleteSpace K_V :=
        TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal x (FractionRing V)
      have _ : IsUltrametricDist K_V := inferInstance
      ∃ (_hE_ell : (E.baseChange K_V).IsElliptic) (q_V : K_Vˣ) (hq : ‖(q_V : K_V)‖ < 1),
        (tateCurveAt q_V hq).j = (E.baseChange K_V).j ∧
        (q_V : K_V) = algebraMap V K_V (u₀ : V) * algebraMap V K_V x ^ (w * M') := by
  let _ : TopologicalSpace V := (Ideal.span {x}).adicTopology
  have _ := isCompleteRankOneBase_of_isDiscreteValuationRing hx
  let vV := ValuationRing.valuation V (FractionRing V)
  let K_V := WithVal vV
  let _ : (Valued.v (R := K_V)).RankOne := Classical.choice
    (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal x (FractionRing V))
  let _ : NormedField K_V := Valued.toNormedField K_V _
  have _ : CompleteSpace K_V :=
    TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal x (FractionRing V)
  have _ : IsUltrametricDist K_V := inferInstance
  have hvV : (Valued.v : Valuation K_V (ValuationRing.ValueGroup V (FractionRing V))).Integers V :=
    (ValuationRing.integers V (FractionRing V)).withVal
  have hxV0 : algebraMap V K_V x ≠ 0 := (map_ne_zero_iff _ hvV.hom_inj).mpr hx.ne_zero
  have hxV_lt : ‖algebraMap V K_V x‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    refine lt_of_le_of_ne (hvV.map_le_one x) fun h1 ↦
      hx.not_isUnit (hvV.isUnit_of_one (isUnit_iff_ne_zero.mpr hxV0) h1)
  have hxV_pos : 0 < ‖algebraMap V K_V x‖ := norm_pos_iff.mpr hxV0
  have hc4V : ‖(E.baseChange K_V).c₄‖ = 1 := by
    rw [baseChange, map_c₄]
    exact Valued.toNormedField.norm_eq_one_iff.mpr (hvV.one_of_isUnit hc4)
  have hΔV : ‖(E.baseChange K_V).Δ‖ = ‖algebraMap V K_V x‖ ^ (w * M') := by
    rw [baseChange, map_Δ, hΔ, map_mul, map_pow, norm_mul, norm_pow,
      Valued.toNormedField.norm_eq_one_iff.mpr (hvV.one_of_isUnit u_Δ.isUnit), one_mul]
  have hE_ell_V : (E.baseChange K_V).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ, hΔ, map_mul, map_pow]
    exact isUnit_iff_ne_zero.mpr <|
      mul_ne_zero ((map_ne_zero_iff _ hvV.hom_inj).mpr u_Δ.ne_zero) (pow_ne_zero _ hxV0)
  have hjV_norm : ‖(E.baseChange K_V).j‖ = (‖algebraMap V K_V x‖ ^ (w * M'))⁻¹ := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ', inv_mul_eq_div, norm_div, norm_pow,
      hc4V, one_pow, hΔV, one_div]
  have hjV_gt : 1 < ‖(E.baseChange K_V).j‖ := by
    rw [hjV_norm, one_lt_inv₀ (pow_pos hxV_pos _)]
    exact pow_lt_one₀ hxV_pos.le hxV_lt (by positivity)
  obtain ⟨⟨q_V, hq_V_lt⟩, hq_V_j, -⟩ := existsUnique_tateCurveAt_j (E.baseChange K_V).j hjV_gt
  have hq_V_norm : ‖(q_V : K_V)‖ = ‖algebraMap V K_V x ^ (w * M')‖ := by
    have hjn : ‖(tateCurveAt q_V hq_V_lt).j‖ = ‖(E.baseChange K_V).j‖ := congrArg norm hq_V_j
    rw [norm_tateCurveAt_j, hjV_norm] at hjn
    rw [inv_injective hjn, norm_pow]
  have hq_V_v : Valued.v (q_V : K_V) = Valued.v (algebraMap V K_V x ^ (w * M')) := by
    have hdiv1 : ‖(q_V : K_V) / algebraMap V K_V x ^ (w * M')‖ ≤ 1 := by
      rw [norm_div, hq_V_norm, div_self (norm_ne_zero_iff.mpr (pow_ne_zero _ hxV0))]
    have hdiv2 : ‖algebraMap V K_V x ^ (w * M') / (q_V : K_V)‖ ≤ 1 := by
      rw [norm_div, hq_V_norm, div_self (norm_ne_zero_iff.mpr (pow_ne_zero _ hxV0))]
    have hv1 : Valued.v (q_V : K_V) ≤ Valued.v (algebraMap V K_V x ^ (w * M')) := by
      have := Valued.toNormedField.norm_le_one_iff.mp hdiv1
      rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr
        ((Valuation.ne_zero_iff Valued.v).mpr (pow_ne_zero _ hxV0)))] at this
    have hv2 : Valued.v (algebraMap V K_V x ^ (w * M')) ≤ Valued.v (q_V : K_V) := by
      have := Valued.toNormedField.norm_le_one_iff.mp hdiv2
      rwa [map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr
        ((Valuation.ne_zero_iff Valued.v).mpr q_V.ne_zero))] at this
    exact le_antisymm hv1 hv2
  obtain ⟨u₀, hu₀⟩ := exists_unit_mul_of_norm_eq hvV (pow_ne_zero _ hxV0) hq_V_v
  exact ⟨u₀, hE_ell_V, q_V, hq_V_lt, hq_V_j, hu₀⟩

private theorem tate_torsion_card_ge (V W : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (maximalIdeal W) W]
    [Algebra V W] {x : V} (hx : Irreducible x) (hxW : Irreducible (algebraMap V W x))
    {M' : ℕ} (hM' : 5 ≤ M') (E : WeierstrassCurve V) (hc4 : IsUnit E.c₄) (hc6 : IsUnit E.c₆)
    (u_Δ : Vˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : V) * x ^ (w * M'))
    (u₀ : Vˣ)
    (hq_ex :
      let _ : TopologicalSpace V := (Ideal.span {x}).adicTopology
      have _ := isCompleteRankOneBase_of_isDiscreteValuationRing hx
      let vV := ValuationRing.valuation V (FractionRing V)
      let K_V := WithVal vV
      let _ : (Valued.v (R := K_V)).RankOne := Classical.choice
        (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal x (FractionRing V))
      let _ : NormedField K_V := Valued.toNormedField K_V _
      have _ : CompleteSpace K_V :=
        TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal x (FractionRing V)
      have _ : IsUltrametricDist K_V := inferInstance
      ∃ (_hE_ell : (E.baseChange K_V).IsElliptic) (q_V : K_Vˣ) (hq : ‖(q_V : K_V)‖ < 1),
        (tateCurveAt q_V hq).j = (E.baseChange K_V).j ∧
        (q_V : K_V) = algebraMap V K_V (u₀ : V) * algebraMap V K_V x ^ (w * M'))
    (hcharW_res : CharZero (ResidueField W))
    {s u : Wˣ} (hs : s ^ 2 = Units.map (algebraMap V W : V →* W) (-(hc6.unit * hc4.unit⁻¹)))
    (hu : u ^ M' = Units.map (algebraMap V W : V →* W) u₀)
    (hroots : Nat.card (rootsOfUnity M' (FractionRing W)) = M')
    [DecidableEq (FractionRing W)] (hE_F : (E.baseChange (FractionRing W)).IsElliptic) :
    M' ^ 2 ≤ Nat.card ((E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)]) := by
  let _ : TopologicalSpace V := (Ideal.span {x}).adicTopology
  have _ := isCompleteRankOneBase_of_isDiscreteValuationRing hx
  let vV := ValuationRing.valuation V (FractionRing V)
  let K_V := WithVal vV
  let _ : (Valued.v (R := K_V)).RankOne := Classical.choice
    (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal x (FractionRing V))
  let _ : NormedField K_V := Valued.toNormedField K_V _
  have _ : CompleteSpace K_V :=
    TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal x (FractionRing V)
  have _ : IsUltrametricDist K_V := inferInstance
  have hvV : (Valued.v : Valuation K_V (ValuationRing.ValueGroup V (FractionRing V))).Integers V :=
    (ValuationRing.integers V (FractionRing V)).withVal
  obtain ⟨_hE_ell_V, q_V, hq_V_lt, hq_V_j, hu₀⟩ := hq_ex
  let _ : TopologicalSpace W := (Ideal.span {algebraMap V W x}).adicTopology
  have _ := isCompleteRankOneBase_of_isDiscreteValuationRing hxW
  let vW := ValuationRing.valuation W (FractionRing W)
  let K₀ := WithVal vW
  let _ : (Valued.v (R := K₀)).RankOne := Classical.choice
    (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal (algebraMap V W x) (FractionRing W))
  let _ : NormedField K₀ := Valued.toNormedField K₀ _
  have _ : CompleteSpace K₀ :=
    TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal (algebraMap V W x) (FractionRing W)
  have _ : IsUltrametricDist K₀ := inferInstance
  have hvW : (Valued.v : Valuation K₀ (ValuationRing.ValueGroup W (FractionRing W))).Integers W :=
    (ValuationRing.integers W (FractionRing W)).withVal
  have hxW0 : algebraMap W K₀ (algebraMap V W x) ≠ 0 :=
    (map_ne_zero_iff _ hvW.hom_inj).mpr hxW.ne_zero
  have hxW_lt : ‖algebraMap W K₀ (algebraMap V W x)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    refine lt_of_le_of_ne (hvW.map_le_one _) fun h1 ↦
      hxW.not_isUnit (hvW.isUnit_of_one (isUnit_iff_ne_zero.mpr hxW0) h1)
  have hxW_pos : 0 < ‖algebraMap W K₀ (algebraMap V W x)‖ := norm_pos_iff.mpr hxW0
  let xW_u : K₀ˣ := Units.mk0 (algebraMap W K₀ (algebraMap V W x)) hxW0
  let q₀ : K₀ˣ := Units.map (algebraMap W K₀ : W →* K₀)
    (Units.map (algebraMap V W : V →* W) u₀) * xW_u ^ (w * M')
  have hq₀_lt : ‖(q₀ : K₀)‖ < 1 := by
    dsimp only [q₀]
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
      Units.val_mk0, norm_mul, norm_pow,
      Valued.toNormedField.norm_eq_one_iff.mpr (hvW.one_of_isUnit ((u₀.map _).isUnit)), one_mul]
    exact pow_lt_one₀ hxW_pos.le hxW_lt (by positivity)
  have hVW_inj : Function.Injective (algebraMap V W) := by
    rw [injective_iff_map_eq_zero]
    intro a ha; by_contra ha0
    obtain ⟨n, u_a, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hx
    rw [map_mul, map_pow] at ha
    rcases mul_eq_zero.mp ha with hu0 | hxn0
    · exact ((u_a.map (algebraMap V W : V →* W)).ne_zero) hu0
    · exact hxW.ne_zero (eq_zero_of_pow_eq_zero hxn0)
  let φ : K_V →+* K₀ := IsFractionRing.lift (g := algebraMap V K₀) (by
    rw [show (algebraMap V K₀ : V → K₀) = (algebraMap W K₀).comp (algebraMap V W) from
      funext fun v ↦ IsScalarTower.algebraMap_apply V W K₀ v]
    exact hvW.hom_inj.comp hVW_inj)
  have hφ_away : ∀ n : ℕ, ∀ z ∈ TauCeti.Huber.awayNhd x K_V n,
      φ z ∈ TauCeti.Huber.awayNhd (algebraMap V W x) K₀ n := by
    intro n z hz
    obtain ⟨a, rfl⟩ := TauCeti.Huber.mem_awayNhd.mp hz
    refine TauCeti.Huber.mem_awayNhd.mpr ⟨algebraMap V W a, ?_⟩
    rw [IsFractionRing.lift_algebraMap]
    simp [IsScalarTower.algebraMap_apply V W K₀]
  have hφ_cont : Continuous φ := by
    refine continuous_of_continuousAt_zero φ.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero]
    exact ((TauCeti.Huber.IsCompleteRankOneBase.hasBasis_nhds_zero_withVal x
      (FractionRing V)).tendsto_iff
      (TauCeti.Huber.IsCompleteRankOneBase.hasBasis_nhds_zero_withVal (algebraMap V W x)
        (FractionRing W))).mpr fun n _ ↦ ⟨n, trivial, hφ_away n⟩
  have hφ_q : φ (q_V : K_V) = (q₀ : K₀) := by
    rw [hu₀, map_mul, map_pow, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
    simp [q₀, xW_u, IsScalarTower.algebraMap_apply V W K₀]
  have hE_ell_K₀ : (E.baseChange K₀).IsElliptic := by
    rw [isElliptic_iff, baseChange, map_Δ, hΔ, map_mul, map_pow]
    exact isUnit_iff_ne_zero.mpr <| mul_ne_zero
      ((u_Δ.map (algebraMap V K₀ : V →* K₀)).ne_zero)
      (pow_ne_zero _ (by simpa [IsScalarTower.algebraMap_apply V W K₀] using hxW0))
  have hj₀ : (tateCurveAt q₀ hq₀_lt).j = (E.baseChange K₀).j := by
    have hsum : Summable (fun n : ℕ ↦
        ((PowerSeries.coeff n tateReciprocalJ : ℤ) : K_V) * (q_V : K_V) ^ n) := by
      refine Summable.of_norm_bounded_eventually (g := fun n : ℕ ↦ ‖(q_V : K_V)‖ ^ n)
        (summable_geometric_of_lt_one (norm_nonneg _) hq_V_lt) (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [norm_mul, norm_pow]
      refine mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) n) ?_
      rw [← map_intCast (algebraMap V K_V)]
      exact Valued.toNormedField.norm_le_one_iff.mpr (hvV.map_le_one _)
    have hjinv : (tateCurveAt q₀ hq₀_lt).j⁻¹ = φ ((tateCurveAt q_V hq_V_lt).j⁻¹) := by
      rw [← evalIntSeries_tateReciprocalJ q₀ hq₀_lt, ← evalIntSeries_tateReciprocalJ q_V hq_V_lt,
        evalIntSeries_apply, evalIntSeries_apply]
      have hmap := hsum.map_tsum φ.toAddMonoidHom hφ_cont
      change _ = φ.toAddMonoidHom _
      rw [hmap]
      refine tsum_congr fun n ↦ ?_
      simp [map_mul, map_pow, hφ_q, map_intCast]
    have hj_phi : φ ((tateCurveAt q_V hq_V_lt).j) = (E.baseChange K₀).j := by
      rw [hq_V_j, ← map_j (E.baseChange K_V) φ]
      simp_rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, coe_Δ']
      have hc4eq : ((E.baseChange K_V).map φ).c₄ = (E.baseChange K₀).c₄ := by
        rw [baseChange, baseChange, map_c₄, map_c₄, map_c₄, IsFractionRing.lift_algebraMap]
      have hΔeq : ((E.baseChange K_V).map φ).Δ = (E.baseChange K₀).Δ := by
        rw [baseChange, baseChange, map_Δ, map_Δ, map_Δ, IsFractionRing.lift_algebraMap]
      rw [hc4eq, hΔeq]
    exact inv_injective (hjinv.trans (by rw [map_inv₀, hj_phi]))
  have hsE : ∃ sK : K₀, sK ^ 2 = -((E.baseChange K₀).c₆ / (E.baseChange K₀).c₄) := by
    refine ⟨algebraMap W K₀ (s : W), ?_⟩
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hs, Units.coe_map, MonoidHom.coe_ofClass,
      ← IsScalarTower.algebraMap_apply V W K₀, baseChange, map_c₆, map_c₄]
    simp only [Units.val_neg, Units.val_mul, map_neg, map_mul, IsUnit.unit_spec]
    have hinv : algebraMap V K₀ (hc4.unit⁻¹ : Vˣ) = (algebraMap V K₀ E.c₄)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      have h1 : ((hc4.unit⁻¹ : Vˣ) : V) * E.c₄ = 1 := by
        simp
      rw [← map_mul, h1, map_one]
    rw [hinv, div_eq_mul_inv]
  have hsT := isSquare_neg_c6_div_c4_tateCurveAt hvW
    (fun _ ↦ Valued.toNormedField.norm_le_one_iff)
    (fun _ ↦ Valued.toNormedField.norm_eq_one_iff) q₀ hq₀_lt
  have hcharW : CharZero W := RingHom.charZero (residue W)
  have _ : CharZero K₀ := RingHom.charZero (WithVal.equiv vW).toRingHom
  obtain ⟨C₀, hC₀⟩ := exists_variableChange_tateCurveAt_of_j_eq (E.baseChange K₀) q₀ hq₀_lt hj₀ hsE hsT
  classical
  let u_div : K₀ˣ := Units.map (algebraMap W K₀ : W →* K₀) u * xW_u ^ w
  have hu_div : u_div ^ M' = q₀ := by
    simp [u_div, q₀, mul_pow, ← pow_mul, ← map_pow, hu, mul_comm w M']
  have hroot_K₀ : Nat.card (rootsOfUnity M' K₀) = M' := by
    let eK₀ : K₀ ≃+* FractionRing W := WithVal.equiv vW
    let er : rootsOfUnity M' K₀ ≃ rootsOfUnity M' (FractionRing W) :=
      { toFun := fun ζ ↦ ⟨Units.map eK₀.toMonoidHom ζ.1, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp ζ.2, map_one]⟩
        invFun := fun ζ ↦ ⟨Units.map eK₀.symm.toMonoidHom ζ.1, by
          rw [mem_rootsOfUnity, ← map_pow, (mem_rootsOfUnity _ _).mp ζ.2, map_one]⟩
        left_inv := fun ζ ↦ by ext; simp
        right_inv := fun ζ ↦ by ext; simp }
    rw [Nat.card_congr er, hroots]
  let P_div : ((tateCurveAt q₀ hq₀_lt)⁄K₀).toAffine.Point[(M' : ℤ)] :=
    tateDivisionPoint q₀ hq₀_lt M' u_div (by simpa using hu_div)
  let injT : Additive (rootsOfUnity M' K₀) × Fin M' →
      ((tateCurveAt q₀ hq₀_lt)⁄K₀).toAffine.Point[(M' : ℤ)] :=
    fun ⟨ζ, a⟩ ↦ tateRootsOfUnityHom K₀ q₀ hq₀_lt M' ζ + (a : ℤ) • P_div
  have hinjT : Function.Injective injT := by
    intro ⟨ζ₁, a₁⟩ ⟨ζ₂, a₂⟩ h
    have hexp := congrArg (tateTorsionExponent K₀ q₀ hq₀_lt M') h
    dsimp only [injT] at hexp
    rw [map_add, map_add, map_zsmul, map_zsmul, tateTorsionExponent_tateRootsOfUnityHom,
      tateTorsionExponent_tateRootsOfUnityHom, zero_add, zero_add,
      tateTorsionExponent_tateDivisionPoint q₀ hq₀_lt M' u_div (by simpa using hu_div),
      zsmul_one, zsmul_one, ← sub_eq_zero, ← Int.cast_sub] at hexp
    have hmem := (Submodule.Quotient.mk_eq_zero _).mp hexp
    change (a₁ : ℤ) - (a₂ : ℤ) ∈ (⊤ : Submodule ℤ ℤ).map (LinearMap.lsmul ℤ ℤ (M' : ℤ)) at hmem
    obtain ⟨k, -, hk⟩ := Submodule.mem_map.mp hmem
    simp only [LinearMap.lsmul_apply, smul_eq_mul] at hk
    have ha : (a₁ : ℤ) - (a₂ : ℤ) = 0 := by
      rcases lt_trichotomy k 0 with hk_lt | rfl | hk_gt
      · exfalso; have : (M' : ℤ) * k ≤ -(M' : ℤ) := by nlinarith
        omega
      · simp at hk; exact hk.symm
      · exfalso; have : (M' : ℤ) ≤ (M' : ℤ) * k := by nlinarith
        omega
    have ha' : a₁ = a₂ := Fin.ext (by omega)
    subst ha'
    exact Prod.ext (tateRootsOfUnityHom_injective K₀ q₀ hq₀_lt M' (by omega)
      (add_right_cancel h)) rfl
  let eW : K₀ ≃ₐ[V] FractionRing W :=
    AlgEquiv.ofRingEquiv (f := WithVal.equiv vW) fun v ↦ by
      rw [IsScalarTower.algebraMap_apply V W K₀, IsScalarTower.algebraMap_apply V W (FractionRing W)]
      rfl
  have hbase : ((tateCurveAt q₀ hq₀_lt)⁄K₀) = tateCurveAt q₀ hq₀_lt := by ext <;> simp [baseChange]
  let e_iso : ((tateCurveAt q₀ hq₀_lt)⁄K₀).toAffine.Point ≃+ (E.baseChange K₀).toAffine.Point :=
    (AddEquiv.cast (congrArg WeierstrassCurve.toAffine hbase)).trans
      ((WeierstrassCurve.Affine.Point.addEquivVariableChange (tateCurveAt q₀ hq₀_lt) C₀).symm.trans
        (AddEquiv.cast (congrArg WeierstrassCurve.toAffine hC₀)))
  let e_base : (E.baseChange K₀).toAffine.Point ≃+
      (E.baseChange (FractionRing W)).toAffine.Point :=
    { toFun := WeierstrassCurve.Affine.Point.map (R := V) (S := V) eW.toAlgHom
      invFun := WeierstrassCurve.Affine.Point.map (R := V) (S := V) eW.symm.toAlgHom
      left_inv := fun Q ↦ by
        cases Q with
        | zero => exact map_zero _
        | some h => simp [WeierstrassCurve.Affine.Point.map]
      right_inv := fun Q ↦ by
        cases Q with
        | zero => exact map_zero _
        | some h => simp [WeierstrassCurve.Affine.Point.map]
      map_add' := map_add _ }
  let e_tor := torsionByEquiv (e_iso.trans e_base) (M' : ℤ)
  have _ : Finite ((E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)]) :=
    (E.baseChange (FractionRing W)).finite_torsionBy (Int.natCast_ne_zero.mpr (by omega))
  have _ : Finite (((tateCurveAt q₀ hq₀_lt)⁄K₀).toAffine.Point[(M' : ℤ)]) :=
    Finite.of_equiv _ e_tor.symm.toEquiv
  have _ : NeZero M' := ⟨by omega⟩
  have _ : Finite (Additive (rootsOfUnity M' K₀) × Fin M') := inferInstance
  have hle := Nat.card_le_card_of_injective injT hinjT
  rw [Nat.card_prod, Nat.card_fin, Nat.card_congr Additive.toMul, hroot_K₀, ← sq] at hle
  rw [Nat.card_congr e_tor.toEquiv] at hle
  exact hle

/-- Given a complete DVR `V` with residue characteristic zero and uniformizer `x`, `5 ≤ M'`, and
an elliptic curve `E` over `V` with `c₄, c₆ ∈ Vˣ` and `Δ = u_Δ · x^(w · M')` (`1 ≤ w`), there
exists a finite étale complete DVR `W / V` preserving `x` such that over `K = Frac(W)`, every
`M'`-torsion point of `E` over `AlgebraicClosure K` is already `K`-rational. -/
theorem exists_torsion_split_of_tate_div (V : Type) [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V]
    [CharZero (ResidueField V)] {x : V} (hx : Irreducible x) {M' : ℕ} (hM' : 5 ≤ M')
    (E : WeierstrassCurve V) (hc4 : IsUnit E.c₄) (hc6 : IsUnit E.c₆)
    (u_Δ : Vˣ) {w : ℕ} (hw : 1 ≤ w) (hΔ : E.Δ = (u_Δ : V) * x ^ (w * M')) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W)
      (_ : IsAdicComplete (maximalIdeal W) W) (_ : Algebra V W) (_ : IsLocalHom (algebraMap V W)),
      Irreducible (algebraMap V W x) ∧
      CharZero (ResidueField W) ∧
      letI := Classical.decEq (FractionRing W)
      letI := Classical.decEq (AlgebraicClosure (FractionRing W))
      ∀ (_ : (E.baseChange (FractionRing W)).IsElliptic)
        (_ : (E.baseChange (AlgebraicClosure (FractionRing W))).IsElliptic)
        (P : (E.baseChange (AlgebraicClosure (FractionRing W))).toAffine.Point[(M' : ℤ)]),
        ∃ Q : (E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)],
          WeierstrassCurve.Affine.Point.map
            (IsScalarTower.toAlgHom W (FractionRing W) (AlgebraicClosure (FractionRing W))) Q.val =
              P.val := by
  obtain ⟨u₀, hq_ex⟩ := exists_tate_unit_of_tate_div V hx (by omega : 1 ≤ M') E hc4 u_Δ hw hΔ
  let u_tw : Vˣ := -(hc6.unit * hc4.unit⁻¹)
  obtain ⟨W, _, _, _, _, _, _, hxW, hcharW_res, ⟨s, hs⟩, ⟨u, hu⟩, hroots⟩ :=
    exists_completeDVR_tate_split V hx (by omega : 1 ≤ M') u_tw u₀
  refine ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hxW, hcharW_res, fun hE_F hE_Ω P ↦ ?_⟩
  let Ω_F := AlgebraicClosure (FractionRing W)
  let _ := Classical.decEq (FractionRing W)
  let _ := Classical.decEq Ω_F
  have hcard_F := tate_torsion_card_ge V W hx hxW hM' E hc4 hc6 u_Δ hw hΔ u₀ hq_ex hcharW_res
    hs hu hroots hE_F
  have _ : CharZero W := RingHom.charZero (residue W)
  have hM'_ne : (M' : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  have hM'_Ω : ((M' : ℤ) : Ω_F) ≠ 0 := by exact_mod_cast (by omega : M' ≠ 0)
  have hcard_Ω : Nat.card ((E.baseChange Ω_F).toAffine.Point[(M' : ℤ)]) = M' ^ 2 := by
    simpa using WeierstrassCurve.natCard_torsionBy (E.baseChange Ω_F) hM'_Ω
  let ιFW : FractionRing W →ₐ[W] Ω_F := IsScalarTower.toAlgHom W (FractionRing W) Ω_F
  let mapFΩ : (E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)] →
      (E.baseChange Ω_F).toAffine.Point[(M' : ℤ)] := fun Q ↦
    ⟨WeierstrassCurve.Affine.Point.map ιFW Q.1, by
      change (M' : ℤ) • WeierstrassCurve.Affine.Point.map ιFW Q.1 = 0
      have hQ : (M' : ℤ) • Q.1 = 0 := Q.2
      rw [← map_zsmul, hQ, map_zero]⟩
  have hinjFΩ : Function.Injective mapFΩ := fun Q₁ Q₂ h ↦ Subtype.ext
    (WeierstrassCurve.Affine.Point.map_injective ιFW (congrArg Subtype.val h))
  have _ : Finite ((E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)]) :=
    (E.baseChange (FractionRing W)).finite_torsionBy hM'_ne
  have _ : Finite ((E.baseChange Ω_F).toAffine.Point[(M' : ℤ)]) :=
    (E.baseChange Ω_F).finite_torsionBy hM'_ne
  have hbij : Function.Bijective mapFΩ := by
    let _ := Fintype.ofFinite ((E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)])
    let _ := Fintype.ofFinite ((E.baseChange Ω_F).toAffine.Point[(M' : ℤ)])
    refine (Fintype.bijective_iff_injective_and_card mapFΩ).mpr ⟨hinjFΩ, ?_⟩
    have hle1 := Nat.card_le_card_of_injective mapFΩ hinjFΩ
    simp_rw [Nat.card_eq_fintype_card] at hcard_F hcard_Ω hle1
    omega
  obtain ⟨Q, hQ⟩ := hbij.2 ⟨P.1, P.2⟩
  exact ⟨Q, congrArg Subtype.val hQ⟩

end Lib.HilbertModularForms.Geometry.Classical.X1
