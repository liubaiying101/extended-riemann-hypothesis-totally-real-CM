module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateKVBridge
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Tactic.Bound
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Pointed.Basic
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Homomorphism
import TauCeti.RingTheory.Huber.CompleteRankOneBase.FractionRing
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Exact Torsion Points on `tateCurvePowO` at `∞` and `γ_b • ∞`

Separates the abstract complete ultrametric field proof (`mem_exactOrder_tateCurvePowO_of_hom`)
from the concrete `KVal O` instantiation to avoid `WithVal`/`OreLocalization` unification blowups.
-/

@[expose] public section

noncomputable section

open IsLocalRing PowerSeries TauCeti WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

private lemma mem_exactOrder_tateCurvePowO_of_hom (O : Type) [CommRing O] [IsDomain O]
    {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [DecidableEq (FractionRing (PowerSeries O))] [DecidableEq K]
    (ψ : PowerSeries O →+* K) (hψ_inj : Function.Injective ψ)
    (hX_pos : 0 < ‖ψ PowerSeries.X‖) (hX_lt : ‖ψ PowerSeries.X‖ < 1)
    (hle : ∀ r : PowerSeries O, ‖ψ r‖ ≤ 1)
    {e δ N : ℕ} (he : e ≠ 0) (heδ : δ < e) (hN : 4 ≤ N) (ζ : Oˣ)
    (h0 : IsUnit (1 - X ^ δ * C (ζ : O)))
    (hpowN : ∃ m : ℤ, ψ (X ^ δ * C (ζ : O)) ^ N = ψ (X ^ e) ^ m)
    (hord : ∀ k : ℕ, 0 < k → k < N → ∀ m : ℤ,
      ψ (X ^ δ * C (ζ : O)) ^ k ≠ ψ (X ^ e) ^ m) :
    let F := FractionRing (PowerSeries O)
    let E := (tateCurvePowO O he).baseChange F
    let xF : F := algebraMap (PowerSeries O) F (tateXPowO e δ heδ ζ h0)
    let yF : F := algebraMap (PowerSeries O) F (tateYPowO e δ heδ ζ h0)
    ∃ hns : E.toAffine.Nonsingular xF yF,
      (⟨E, .some _ _ hns⟩ : PointedWeierstrassCurve F) ∈
        PointedWeierstrassCurve.exactOrder F N := by
  let fracψ : FractionRing (PowerSeries O) →+* K := IsFractionRing.lift hψ_inj
  have hX0 : ψ X ≠ 0 := norm_pos_iff.mp hX_pos
  let q_V : Kˣ := Units.mk0 (ψ (X ^ e)) (by rw [map_pow]; exact pow_ne_zero e hX0)
  have hq_lt : ‖(q_V : K)‖ < 1 := by
    change ‖ψ (X ^ e)‖ < 1
    rw [map_pow, norm_pow]; exact pow_lt_one₀ hX_pos.le hX_lt he
  let ζ_V : Kˣ := Units.map (ψ.toMonoidHom.comp (PowerSeries.C : O →+* PowerSeries O).toMonoidHom) ζ
  let u_V : Kˣ := Units.mk0 (ψ X) hX0 ^ δ * ζ_V
  have hu_eq : (u_V : K) = ψ (X ^ δ * C (ζ : O)) := by
    change (ψ X) ^ δ * ψ (C (ζ : O)) = ψ (X ^ δ * C (ζ : O))
    rw [map_mul, map_pow]
  have hx_eq : fracψ (algebraMap (PowerSeries O) _ (tateXPowO e δ heδ ζ h0)) =
      tateUniformizationX q_V u_V := by
    rw [IsFractionRing.lift_algebraMap]
    exact ringHom_tateXPowO_eq ψ heδ ζ h0 q_V u_V rfl hu_eq hX_pos hX_lt hq_lt hle
  have hy_eq : fracψ (algebraMap (PowerSeries O) _ (tateYPowO e δ heδ ζ h0)) =
      tateUniformizationY q_V u_V := by
    rw [IsFractionRing.lift_algebraMap]
    exact ringHom_tateYPowO_eq ψ heδ ζ h0 q_V u_V rfl hu_eq hX_pos hX_lt hq_lt hle
  have hqcls : (QuotientGroup.mk u_V : Kˣ ⧸ Subgroup.zpowers q_V) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff, Subgroup.mem_zpowers_iff]
    rintro ⟨m, hm⟩
    have hm' := congrArg Units.val hm
    rw [Units.val_zpow_eq_zpow_val, hu_eq, ← pow_one (ψ (X ^ δ * C (ζ : O)))] at hm'
    exact hord 1 Nat.one_pos (by omega) m hm'.symm
  have hns_V : (tateCurveAt q_V hq_lt).toAffine.Nonsingular (tateUniformizationX q_V u_V)
      (tateUniformizationY q_V u_V) :=
    ((tateCurveAt q_V hq_lt).toAffine.equation_iff_nonsingular).mp
      (equation_tateUniformizationX_tateUniformizationY_of_notMem_zpowers q_V u_V hq_lt
        fun hmem ↦ hqcls ((QuotientGroup.eq_one_iff u_V).mpr hmem))
  have hcurve_frac : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).map fracψ =
      tateCurveAt q_V hq_lt := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
    have hcomp : fracψ.comp (algebraMap (PowerSeries O) (FractionRing (PowerSeries O))) = ψ :=
      RingHom.ext fun x ↦ IsFractionRing.lift_algebraMap hψ_inj x
    rw [hcomp]
    exact ringHom_tateCurvePowO_eq ψ he q_V rfl hq_lt hle
  have hns_F : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).toAffine.Nonsingular
      (algebraMap (PowerSeries O) _ (tateXPowO e δ heδ ζ h0))
      (algebraMap (PowerSeries O) _ (tateYPowO e δ heδ ζ h0)) := by
    apply (WeierstrassCurve.Affine.map_nonsingular _ (RingHom.injective fracψ) _ _).mp
    change ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).map fracψ
      |>.toAffine.Nonsingular _ _
    rw [hcurve_frac, hx_eq, hy_eq]; exact hns_V
  refine ⟨hns_F, ?_⟩
  have _ : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).IsElliptic :=
    isElliptic_tateCurvePowO_frac O he
  rw [PointedWeierstrassCurve.mem_exactOrder_iff]
  refine ⟨inferInstance, ?_⟩
  let P_F : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).toAffine.Point :=
    .some _ _ hns_F
  let fMap : ((tateCurvePowO O he).baseChange (FractionRing (PowerSeries O))).toAffine.Point →+
      (tateCurveAt q_V hq_lt).toAffine.Point :=
    (AddEquiv.cast (M := fun W : WeierstrassCurve K ↦ W.toAffine.Point)
      hcurve_frac).toAddMonoidHom.comp
      { toFun := WeierstrassCurve.Affine.Point.mapAlong fracψ (RingHom.injective fracψ)
        map_zero' := WeierstrassCurve.Affine.Point.mapAlong_zero _ _
        map_add' := WeierstrassCurve.Affine.Point.mapAlong_add _ _ }
  have hfP : fMap P_F = tateUniformizationHom q_V hq_lt (Additive.ofMul (QuotientGroup.mk u_V)) := by
    dsimp [fMap, P_F]
    rw [WeierstrassCurve.Affine.Point.mapAlong_some, AddEquiv.cast_apply,
      WeierstrassCurve.Affine.Point.cast_some hcurve_frac, tateUniformizationHom_apply,
      toMul_ofMul, tateUniformization_of_ne_one q_V hq_lt hqcls]
    simp only [WeierstrassCurve.Affine.Point.mk, tateQuotientCoordinates_mk,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨hx_eq, hy_eq⟩
  have hfMap_inj : Function.Injective fMap := by
    intro Q₁ Q₂ hQ
    dsimp only [fMap, AddMonoidHom.coe_comp, Function.comp_apply, AddEquiv.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_ofClass, AddEquiv.coe_toAddMonoidHom] at hQ
    apply WeierstrassCurve.Affine.Point.mapAlong_injective fracψ (RingHom.injective fracψ)
    exact (AddEquiv.injective _) hQ
  have hnsmul_iff : ∀ k : ℕ, k • P_F = 0 ↔
      (u_V ^ k ∈ Subgroup.zpowers q_V) := fun k ↦ by
    rw [← hfMap_inj.eq_iff, map_nsmul, map_zero, hfP, ← map_nsmul,
      ← map_zero (tateUniformizationHom q_V hq_lt),
      (tateUniformizationHom_injective q_V hq_lt).eq_iff,
      ← Additive.toMul.injective.eq_iff, toMul_nsmul, toMul_ofMul, toMul_zero,
      ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  change addOrderOf P_F = N
  rw [addOrderOf_eq_iff (by omega)]
  refine ⟨(hnsmul_iff N).mpr ?_, fun k hk hpos ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hpowN
    refine ⟨m, ?_⟩
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hu_eq]
    exact hm.symm
  · rw [ne_eq, hnsmul_iff k, Subgroup.mem_zpowers_iff]
    rintro ⟨m, hm⟩
    have hm' := congrArg Units.val hm
    rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, hu_eq] at hm'
    exact hord k hpos hk m hm'.symm

/-- Exact `N`-torsion point on `tateCurvePowO` over `FractionRing (PowerSeries O)` via `KVal O`. -/
theorem mem_exactOrder_tateCurvePowO (O : Type) [CommRing O] [IsDomain O]
    [DecidableEq (FractionRing (PowerSeries O))]
    {e δ N : ℕ} (he : e ≠ 0) (heδ : δ < e) (hN : 4 ≤ N) (ζ : Oˣ)
    (h0 : IsUnit (1 - X ^ δ * C (ζ : O)))
    (hpowN : ∃ m : ℤ,
      ((X : PowerSeries (FractionRing O)) ^ δ * C (algebraMap O (FractionRing O) (ζ : O))) ^ N =
        ((X : PowerSeries (FractionRing O)) ^ e) ^ (Int.natAbs m) ∧ 0 ≤ m)
    (hord : ∀ k : ℕ, 0 < k → k < N → ∀ m : ℤ,
      (algebraMap (PowerSeries (FractionRing O)) (KVal O)
        (X ^ δ * C (algebraMap O (FractionRing O) (ζ : O)))) ^ k ≠
        (algebraMap (PowerSeries (FractionRing O)) (KVal O) (X ^ e)) ^ m) :
    let F := FractionRing (PowerSeries O)
    let E := (tateCurvePowO O he).baseChange F
    let xF : F := algebraMap (PowerSeries O) F (tateXPowO e δ heδ ζ h0)
    let yF : F := algebraMap (PowerSeries O) F (tateYPowO e δ heδ ζ h0)
    ∃ hns : E.toAffine.Nonsingular xF yF,
      (⟨E, .some _ _ hns⟩ : PointedWeierstrassCurve F) ∈
        PointedWeierstrassCurve.exactOrder F N := by
  let _ : DecidableEq (KVal O) := Classical.decEq (KVal O)
  let K₀ := FractionRing O; let V := PowerSeries K₀
  let _ : TopologicalSpace V := (Ideal.span {(X : V)}).adicTopology
  have _ : TauCeti.Huber.IsCompleteRankOneBase V (X : V) :=
    { ringKrullDim_eq_one := _root_.IsDiscreteValuationRing.ringKrullDim_eq_one V
      ne_zero := PowerSeries.X_ne_zero
      not_isUnit := PowerSeries.irreducible_X.not_isUnit
      isAdic := rfl
      isAdicComplete := inferInstance }
  let _ : (Valued.v (R := KVal O)).RankOne := Classical.choice
    (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal (X : V) (FractionRing V))
  let _ : NormedField (KVal O) := Valued.toNormedField (KVal O) _
  have _ : CompleteSpace (KVal O) :=
    TauCeti.Huber.IsCompleteRankOneBase.completeSpace_withVal (X : V) (FractionRing V)
  have _ : IsUltrametricDist (KVal O) := inferInstance
  have hvV : (Valued.v : Valuation (KVal O) (ValuationRing.ValueGroup V (FractionRing V))).Integers V :=
    (ValuationRing.integers V (FractionRing V)).withVal
  have hXV0 : algebraMap V (KVal O) (X : V) ≠ 0 :=
    (map_ne_zero_iff _ hvV.hom_inj).mpr PowerSeries.X_ne_zero
  have hXV_lt : ‖algebraMap V (KVal O) (X : V)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    exact lt_of_le_of_ne (hvV.map_le_one _) fun h1 ↦
      PowerSeries.irreducible_X.not_isUnit (hvV.isUnit_of_one (isUnit_iff_ne_zero.mpr hXV0) h1)
  have hX_kv : powOToKV O X = algebraMap V (KVal O) (X : V) := by
    rw [powOToKV, powOToPowK0, RingHom.comp_apply, PowerSeries.map_X]
  refine mem_exactOrder_tateCurvePowO_of_hom O (powOToKV O) (injective_powOToKV O)
    (by rw [hX_kv]; exact norm_pos_iff.mpr hXV0) (by rwa [hX_kv])
    (fun r ↦ Valued.toNormedField.norm_le_one_iff.mpr (hvV.map_le_one _))
    he heδ hN ζ h0 ?_ ?_
  · obtain ⟨m, hm, hm0⟩ := hpowN
    refine ⟨m, ?_⟩
    have hmap := congrArg (algebraMap V (KVal O)) hm
    rw [map_pow, map_pow, ← zpow_natCast (algebraMap V (KVal O) (X ^ e)) m.natAbs,
      Int.natAbs_of_nonneg hm0] at hmap
    simpa only [powOToKV, powOToPowK0, RingHom.comp_apply, map_mul, map_pow,
      PowerSeries.map_X, PowerSeries.map_C] using hmap
  · intro k hk0 hkN m
    simpa only [powOToKV, powOToPowK0, RingHom.comp_apply, map_mul, map_pow,
      PowerSeries.map_X, PowerSeries.map_C] using hord k hk0 hkN m

private lemma kv_unit_pow_ne_q_zpow (O : Type) [CommRing O] [IsDomain O]
    {e δ N : ℕ} (he : e ≠ 0) (hδ : δ = 0 ∨ δ = 1) (hN : 4 ≤ N) {ζ : O} (hζ : IsPrimitiveRoot ζ N)
    {k : ℕ} (hk0 : 0 < k) (hkN : k < N) (m : ℤ) :
    (algebraMap (PowerSeries (FractionRing O)) (KVal O)
      (X ^ δ * C (algebraMap O (FractionRing O) ζ))) ^ k ≠
      (algebraMap (PowerSeries (FractionRing O)) (KVal O) (X ^ e)) ^ m := by
  intro heq
  let K₀ := FractionRing O; let V := PowerSeries K₀
  let _ : TopologicalSpace V := (Ideal.span {(X : V)}).adicTopology
  have _ : TauCeti.Huber.IsCompleteRankOneBase V (X : V) :=
    { ringKrullDim_eq_one := _root_.IsDiscreteValuationRing.ringKrullDim_eq_one V
      ne_zero := PowerSeries.X_ne_zero
      not_isUnit := PowerSeries.irreducible_X.not_isUnit
      isAdic := rfl
      isAdicComplete := inferInstance }
  let _ : (Valued.v (R := KVal O)).RankOne := Classical.choice
    (TauCeti.Huber.IsCompleteRankOneBase.nonempty_rankOne_withVal (X : V) (FractionRing V))
  let _ : NormedField (KVal O) := Valued.toNormedField (KVal O) _
  have hvV : (Valued.v : Valuation (KVal O) (ValuationRing.ValueGroup V (FractionRing V))).Integers V :=
    (ValuationRing.integers V (FractionRing V)).withVal
  have hXV0 : algebraMap V (KVal O) (X : V) ≠ 0 :=
    (map_ne_zero_iff _ hvV.hom_inj).mpr PowerSeries.X_ne_zero
  have hXV_lt : ‖algebraMap V (KVal O) (X : V)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff]
    exact lt_of_le_of_ne (hvV.map_le_one _) fun h1 ↦
      PowerSeries.irreducible_X.not_isUnit (hvV.isUnit_of_one (isUnit_iff_ne_zero.mpr hXV0) h1)
  have hXV_pos : 0 < ‖algebraMap V (KVal O) (X : V)‖ := norm_pos_iff.mpr hXV0
  have hζ_norm : ‖algebraMap V (KVal O) (C (algebraMap O K₀ ζ))‖ = 1 :=
    Valued.toNormedField.norm_eq_one_iff.mpr (hvV.one_of_isUnit ((hζ.isUnit (by omega)).map
      ((PowerSeries.C : K₀ →+* V).comp (algebraMap O K₀))))
  have hnorm := congrArg norm heq
  change ‖(algebraMap V (KVal O) (X ^ δ * C (algebraMap O K₀ ζ))) ^ k‖ =
    ‖(algebraMap V (KVal O) (X ^ e)) ^ m‖ at hnorm
  rw [norm_pow, norm_zpow, map_mul, map_pow, norm_mul, norm_pow, hζ_norm, mul_one,
    map_pow, norm_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
    ← zpow_mul, ← zpow_mul] at hnorm
  have hexp : (δ * k : ℤ) = (e : ℤ) * m :=
    (zpow_right_injective₀ hXV_pos hXV_lt.ne) hnorm
  have hk_pow : (algebraMap V (KVal O) (C (algebraMap O K₀ ζ))) ^ k = 1 := by
    rcases hδ with rfl | rfl
    · simp only [Nat.cast_zero, zero_mul] at hexp
      have hm0 : m = 0 := (mul_eq_zero.mp hexp.symm).resolve_left (by exact_mod_cast he)
      simpa [hm0] using heq
    · have hm0 : 0 ≤ m := by
        by_contra hlt; push Not at hlt
        have : (e : ℤ) * m < 0 := mul_neg_of_pos_of_neg (by omega) hlt
        omega
      lift m to ℕ using hm0 with m₀
      have hk_eq : k = e * m₀ := by exact_mod_cast (by simpa using hexp : (k : ℤ) = e * m₀)
      have hpow_eq : (algebraMap V (KVal O) (X : V)) ^ k =
          (algebraMap V (KVal O) (X ^ e)) ^ (m₀ : ℤ) := by
        rw [zpow_natCast, hk_eq, map_pow, ← pow_mul]
      rw [pow_one, map_mul, mul_pow, hpow_eq] at heq
      have hne0 : (algebraMap V (KVal O) (X ^ e)) ^ (m₀ : ℤ) ≠ 0 := by
        rw [zpow_natCast, map_pow]; exact pow_ne_zero _ (pow_ne_zero _ hXV0)
      exact (mul_eq_left₀ hne0).mp heq
  rw [← map_pow] at hk_pow
  have h1 := (IsFractionRing.injective V (KVal O)) (hk_pow.trans (map_one _).symm)
  have h2 := congrArg PowerSeries.constantCoeff h1
  simp only [map_pow, constantCoeff_C, map_one] at h2
  have h3 : ζ ^ k = 1 := IsFractionRing.injective O K₀ (by simpa [map_pow] using h2)
  exact absurd (Nat.le_of_dvd hk0 (hζ.dvd_of_pow_eq_one k h3)) (not_le.mpr hkN)

/-- Exact `(2^b * M')`-torsion point on `tateCurvePowO O 1` at `∞` (`e = 1, δ = 0, u = ζ`). -/
theorem infTateExactOrder (O : Type) [CommRing O] [IsDomain O]
    [DecidableEq (FractionRing (PowerSeries O))]
    {b M' : ℕ} (_hb : 1 ≤ b) (hM'5 : 5 ≤ M') {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (h0 : IsUnit (1 - X ^ 0 * C ζ)) :
    let N := 2 ^ b * M'
    let F := FractionRing (PowerSeries O)
    let E := (tateCurvePowO O (by omega : 1 ≠ 0)).baseChange F
    let ζu : Oˣ := hζ.isUnit (Nat.mul_pos (pow_pos (by norm_num) b) (by omega)).ne' |>.unit
    let xF : F := algebraMap (PowerSeries O) F (tateXPowO 1 0 (by omega) ζu h0)
    let yF : F := algebraMap (PowerSeries O) F (tateYPowO 1 0 (by omega) ζu h0)
    ∃ hns : E.toAffine.Nonsingular xF yF,
      (⟨E, .some _ _ hns⟩ : PointedWeierstrassCurve F) ∈
        PointedWeierstrassCurve.exactOrder F N := by
  intro N F E ζu xF yF
  have hN : 4 ≤ N := by
    dsimp only [N]
    have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    nlinarith
  refine mem_exactOrder_tateCurvePowO O (by omega) (by omega) hN ζu h0 ?_ ?_
  · refine ⟨0, ?_, le_rfl⟩
    simp only [pow_zero, one_mul, Int.natAbs_zero, ζu, IsUnit.unit_spec, ← map_pow]
    dsimp only [N]
    rw [hζ.pow_eq_one, map_one, map_one]
  · intro k hk0 hkN m
    exact kv_unit_pow_ne_q_zpow O (by omega) (Or.inl rfl) hN hζ hk0 hkN m

/-- Exact `(2^b * M')`-torsion point on `tateCurvePowO O M'` at `γ_b • ∞` (`e = M', δ = 1, u = X * ζ`). -/
theorem gamTateExactOrder (O : Type) [CommRing O] [IsDomain O]
    [DecidableEq (FractionRing (PowerSeries O))]
    {b M' : ℕ} (_hb : 1 ≤ b) (hM'5 : 5 ≤ M') {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M'))
    (h0 : IsUnit (1 - X ^ 1 * C ζ)) :
    let N := 2 ^ b * M'
    let F := FractionRing (PowerSeries O)
    let E := (tateCurvePowO O (by omega : M' ≠ 0)).baseChange F
    let ζu : Oˣ := hζ.isUnit (Nat.mul_pos (pow_pos (by norm_num) b) (by omega)).ne' |>.unit
    let xF : F := algebraMap (PowerSeries O) F (tateXPowO M' 1 (by omega) ζu h0)
    let yF : F := algebraMap (PowerSeries O) F (tateYPowO M' 1 (by omega) ζu h0)
    ∃ hns : E.toAffine.Nonsingular xF yF,
      (⟨E, .some _ _ hns⟩ : PointedWeierstrassCurve F) ∈
        PointedWeierstrassCurve.exactOrder F N := by
  intro N F E ζu xF yF
  have hN : 4 ≤ N := by
    dsimp only [N]
    have : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by norm_num)
    nlinarith
  refine mem_exactOrder_tateCurvePowO O (by omega) (by omega) hN ζu h0 ?_ ?_
  · refine ⟨(2 ^ b : ℕ), ?_, Int.natCast_nonneg _⟩
    simp only [pow_one, mul_pow, ζu, IsUnit.unit_spec, ← map_pow, Int.natAbs_natCast]
    dsimp only [N]
    rw [hζ.pow_eq_one, map_one, map_one, mul_one, ← pow_mul, mul_comm (2 ^ b) M']
  · intro k hk0 hkN m
    exact kv_unit_pow_ne_q_zpow O (by omega) (Or.inr rfl) hN hζ hk0 hkN m

end Lib.HilbertModularForms.Geometry.Classical.X1
