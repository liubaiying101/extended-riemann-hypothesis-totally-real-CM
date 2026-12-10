module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChart
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Properties of `FormalCuspChartData.ofProperQAux` (`ProperQExpChartLemmas`)

1. `chartFuncFieldQExp_ofProperQAux`: the function-field `q`-expansion of the chart recovers `Q`.
2. `ofProperQAux_c`: the chart cusp maps to `D_Z.c`.
3. `ringKrullDim_stalk_le_ofProperQAux`: the stalk dimension bound needed for further descent.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspMap
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section ProperQExpChartLemmas

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  {Y Z : Scheme.{0}} [IsLocallyNoetherian Y] [IsLocallyNoetherian Z]
  [IsNormalScheme Y] [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z]
  {toYBase : Y ⟶ Spec (.of O)} {toZBase : Z ⟶ Spec (.of O)}
  (D_Z : FormalCuspChartData (F := F) O toZBase)
  (hdim_Z : ringKrullDim (Z.presheaf.stalk D_Z.c) ≤ ringKrullDim D_Z.T)
  (hGR_Y : ∀ y : Y, IsGRing (Y.presheaf.stalk y))
  (toZ : Y ⟶ Z) [IsDominant toZ] (htoZ_over : toZ ≫ toZBase = toYBase)
  (V : Z.Opens) [IsFinite (toZ ∣_ V)] (s : Γ(Z, D_Z.W)) (hs_le : Z.basicOpen s ≤ V)
  (hcs : D_Z.c ∈ Z.basicOpen s) (y₀ : Y) (hy₀ : toZ y₀ = D_Z.c)
  (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (hM₀ : (D_Z.M_hi : FractionalIdeal (𝓞 F)⁰ F) ≤ M)
  (hL_le : D_Z.L ≤ fullLat M)
  (U' : Subgroup (𝓞 F)ˣ) (hU' : U' ≤ NumberField.totallyPositiveIntegerUnits (K := F))
  (hU_le : U' ≤ D_Z.U) [hfi : (U'.subgroupOf D_Z.U).FiniteIndex]
  {d_lat : ℕ} (hd : 0 < d_lat) (hd_mem : ∀ ν ∈ fullLat M, (d_lat : ℤ) • ν ∈ D_Z.L)
  (Q : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    Y.functionField →+* FractionRing (FormalQSeries F M O))
  (hQ_unit : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : Y.functionField), smulUnitFrac M v (hU' hv) (Q z) = Q z)
  (hQ_FF : letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    letI : IsDomain D_Z.T := isDomain_formalRingQ0Lat
    ∀ w : Z.functionField, Q ((dominantFunctionFieldMap toZ).hom w) =
      chartFracMap (chartToFQS D_Z M hM₀) (chartToFQS_injective D_Z M hM₀) (chartFuncFieldQExp D_Z w))

/-- The function-field `q`-expansion of `ofProperQAux` recovers `Q`. -/
theorem chartFuncFieldQExp_ofProperQAux :
    letI : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    ∀ z : Y.functionField,
      chartFracMap (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU')
        (chartFuncFieldQExp (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s
          hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) z) = Q z := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  have _ : Nonempty U_Y := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
  have _ : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
  have _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have _ : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have _ : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  have _ : IsDominant U_Y.ι := isDominant_opens_ι U_Y
  have _ : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
  have _ := properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀
  let D_V := properQ_DV D_Z V s hs_le hcs
  let Q_V := Q.comp (openFFEquiv U_Y.ι).toRingHom
  have hQ_unit_V : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : U_Y.toScheme.functionField),
      smulUnitFrac M v (hU' hv) (Q_V z) = Q_V z := fun v hv z ↦ hQ_unit v hv _
  have hQ_compat_V := properQ_compat D_Z toZ V s hs_le hcs y₀ hy₀ M hM₀ Q hQ_FF
  have : (U'.subgroupOf D_V.U).FiniteIndex := hfi
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T :=
    (ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv).symm.le.trans
      hdim_Z
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  intro z
  have h1 : chartFuncFieldQExp (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s
        hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) z =
      fcQExpK (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V
        ((dominantFunctionFieldMap U_Y.ι).hom z) :=
    (chartFuncFieldQExp_chartOfOpenImmersion _ U_Y.ι rfl z).trans
      (chartFuncFieldQExp_ofFiniteCover D_V hdim_V inferInstance hGR_UY (toZ ∣_ V) he_base
        (properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀) _
        (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
        (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)
        (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le hM₀ hU_le O) _
        (fcQExpK_compat (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V hL_le hU_le) _)
  rw [h1]
  refine (fcQExpK_spec (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V _).trans ?_
  change Q (openFFEquiv U_Y.ι ((dominantFunctionFieldMap U_Y.ι).hom z)) = Q z
  rw [openFFEquiv_dominantFunctionFieldMap]

omit [NumberField.IsTotallyReal F] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [CharZero O] in
/-- Composition of induced fraction-field maps. -/
lemma chartFracMap_comp' {T₁ T₂ T₃ : Type} [CommRing T₁] [IsDomain T₁] [CommRing T₂] [IsDomain T₂]
    [CommRing T₃] [IsDomain T₃] (f : T₁ →+* T₂) (hf : Function.Injective f) (g : T₂ →+* T₃)
    (hg : Function.Injective g) (x : FractionRing T₁) :
    chartFracMap g hg (chartFracMap f hf x) = chartFracMap (g.comp f) (hg.comp hf) x := by
  have h : (chartFracMap g hg).comp (chartFracMap f hf) = chartFracMap (g.comp f) (hg.comp hf) :=
    IsFractionRing.ringHom_ext (A := T₁) fun t ↦ by
      rw [RingHom.comp_apply, chartFracMap_algebraMap, chartFracMap_algebraMap,
        chartFracMap_algebraMap]; rfl
  exact RingHom.congr_fun h x

/-- The cusp of the restricted chart maps to the cusp of the restricted base chart. -/
theorem ofProperQPre_c :
    (toZ ∣_ V) (FormalCuspChartData.ofProperQPre D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
      M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).c = (properQ_DV D_Z V s hs_le hcs).c := by
  let _ : IsDomain (FullLatT M U' hU' O) := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  have _ : Nonempty U_Y := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
  have _ : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
  have _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have _ : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  have _ : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  have _ : IsDominant U_Y.ι := isDominant_opens_ι U_Y
  have _ : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
  have _ := properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀
  let D_V := properQ_DV D_Z V s hs_le hcs
  let _ : IsDomain D_V.T := isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalRingQ0Lat D_Z.L D_Z.M_hi D_Z.hL D_Z.U D_Z.hU D_Z.hUL O) :=
    isDomain_formalRingQ0Lat
  let D_pre := FormalCuspChartData.ofProperQPre D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
    M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF
  let Q_V := Q.comp (openFFEquiv U_Y.ι).toRingHom
  have hQ_unit_V : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : U_Y.toScheme.functionField),
      smulUnitFrac M v (hU' hv) (Q_V z) = Q_V z := fun v hv z ↦ hQ_unit v hv _
  have hQ_compat_V := properQ_compat D_Z toZ V s hs_le hcs y₀ hy₀ M hM₀ Q hQ_FF
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := le_rfl)
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul M U') O
  have hι_inj : Function.Injective ι_T := OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O
  let _ : IsLocalRing D_V.T := isLocalRing_formalRingQ0Lat
  let _ : IsLocalRing (FullLatT M U' hU' O) := isLocalRing_formalRingQ0Lat
  have hloc : IsLocalHom ι_T :=
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O).isLocalHom hι_inj
  have : (U'.subgroupOf D_V.U).FiniteIndex := hfi
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T :=
    (ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv).symm.le.trans
      hdim_Z
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  have hD_pre : ∀ x, chartFuncFieldQExp D_pre x =
      fcQExpK (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V x :=
    fun x ↦ chartFuncFieldQExp_ofFiniteCover D_V hdim_V inferInstance hGR_UY (toZ ∣_ V) he_base
        (properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀) _ hι_inj
        (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)
        (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le hM₀ hU_le O) _
        (fcQExpK_compat (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V hL_le hU_le) x
  refine map_c_eq_of_chartFuncFieldQExp D_pre D_V (toZ ∣_ V) D_pre.hc_mem ι_T hι_inj hloc
    fun w ↦ ?_
  apply (chartFracMap (fullLatToFQS M U' hU' (O := O)) (fullLatToFQS_injective M U' hU')).injective
  rw [hD_pre]
  refine (fcQExpK_spec (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V _).trans ?_
  exact (properQ_FF_V D_Z toZ V s hs_le hcs y₀ hy₀ M hM₀ Q hQ_FF w).trans
    (chartFracMap_comp' ι_T hι_inj (fullLatToFQS M U' hU') (fullLatToFQS_injective M U' hU') _).symm

/-- The cusp of `ofProperQAux` lies over the cusp of `D_Z`. -/
theorem ofProperQAux_c :
    toZ (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
      M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).c = D_Z.c := by
  let x := (FormalCuspChartData.ofProperQPre D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
      M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).c
  change toZ ((toZ ⁻¹ᵁ V).ι x) = D_Z.c
  have hm : V.ι ((toZ ∣_ V) x) = toZ ((toZ ⁻¹ᵁ V).ι x) :=
    congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f x) (morphismRestrict_ι toZ V)
  rw [← hm, ofProperQPre_c]
  rfl

/-- Stalk-dimension bound at the cusp of `ofProperQAux`. -/
theorem ringKrullDim_stalk_le_ofProperQAux :
    ringKrullDim (Y.presheaf.stalk (FormalCuspChartData.ofProperQAux D_Z hdim_Z hGR_Y toZ htoZ_over V
      s hs_le hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF).c) ≤
      ringKrullDim (FullLatT M U' hU' O) := by
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  let D_V := properQ_DV D_Z V s hs_le hcs
  let D_pre := FormalCuspChartData.ofProperQPre D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le hcs y₀ hy₀
    M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T :=
    (ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv).symm.le.trans
      hdim_Z
  change ringKrullDim (Y.presheaf.stalk (U_Y.ι D_pre.c)) ≤ _
  rw [ringKrullDim_eq_of_ringEquiv (asIso (U_Y.ι.stalkMap D_pre.c)).commRingCatIsoToRingEquiv]
  refine (ringKrullDim_stalk_le_of_finite (toZ ∣_ V) D_V.hW D_pre.hc_mem).trans ?_
  rw [ofProperQPre_c]
  refine hdim_V.trans ?_
  exact ringKrullDim_le_of_isIntegral_injective _
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)

end ProperQExpChartLemmas

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
