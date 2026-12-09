module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPointFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.FiniteCoverChartFFQ
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.LatticeRefinementIntegral
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Charts Along Proper Maps From Unit-Invariant `q`-Expansions (`ProperQExpChart`)

`FormalCuspChartData.ofProperQAux`: given a proper dominant `toZ : Y ⟶ Z`, a chart `D_Z` on `Z`,
an open `V ∋ D_Z.c` over which `toZ` is finite, a basic open `Z.basicOpen s ⊆ V` around the cusp,
a point `y₀` over the cusp, and an injective unit-invariant `q`-expansion
`Q : K(Y) →+* Frac(FQS M O)` with `Q ∘ toZ^* = chartFracMap (chartToFQS D_Z M _) ∘ chartFuncFieldQExp D_Z`,
builds a chart on `Y` with target `FullLatT M U'` (restriction to `V`, `ofFiniteCover` with
`fcQExpK`, push-forward along `toZ ⁻¹ᵁ V`). Exports `chartFuncFieldQExp_ofProperQAux`.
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

section ProperQExpChart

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

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] [CharZero O]
  [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [IsNormalScheme Y] in
/-- `dominantFunctionFieldMap` respects equality of morphisms. -/
lemma dominantFunctionFieldMap_congr {X X' : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    [AlgebraicGeometry.IsIntegral X'] {f g : X ⟶ X'} [IsDominant f] [IsDominant g] (h : f = g) :
    dominantFunctionFieldMap f = dominantFunctionFieldMap g := by
  subst h; rfl

omit [CharZero O] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [IsNormalScheme Y]
  [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z] [IsDominant toZ]
  [IsFinite (toZ ∣_ V)] in
include hy₀ hs_le hcs in
lemma properQ_nonempty : Nonempty (toZ ⁻¹ᵁ V : Y.Opens) :=
  ⟨⟨y₀, show toZ y₀ ∈ V by rw [hy₀]; exact hs_le hcs⟩⟩

/-- The restricted chart `(D_Z.restrictBasicOpen s hcs).restrictToOpen V hs_le` on `V`. -/
abbrev properQ_DV : FormalCuspChartData (F := F) O (V.ι ≫ toZBase) :=
  (D_Z.restrictBasicOpen s hcs).restrictToOpen V hs_le

omit [CharZero O] [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [IsNormalScheme Y]
  [AlgebraicGeometry.IsIntegral Y] [AlgebraicGeometry.IsIntegral Z] [IsDominant toZ]
  [IsFinite (toZ ∣_ V)] in
include hy₀ in
lemma properQ_nonempty_W :
    Nonempty ((toZ ∣_ V) ⁻¹ᵁ (properQ_DV D_Z V s hs_le hcs).W) := by
  have hy₀U : y₀ ∈ toZ ⁻¹ᵁ V := show toZ y₀ ∈ V by rw [hy₀]; exact hs_le hcs
  have hy₀V : V.ι ((toZ ∣_ V) ⟨y₀, hy₀U⟩) = D_Z.c :=
    (congrArg (fun f : (toZ ⁻¹ᵁ V).toScheme ⟶ Z ↦ f ⟨y₀, hy₀U⟩) (morphismRestrict_ι toZ V)).trans hy₀
  exact ⟨⟨⟨y₀, hy₀U⟩, by
    change V.ι ((toZ ∣_ V) ⟨y₀, hy₀U⟩) ∈ Z.basicOpen s; rw [hy₀V]; exact hcs⟩⟩

omit [CharZero O] [IsLocallyNoetherian Y] [IsNormalScheme Y] [IsFinite (toZ ∣_ V)] in
include hQ_FF hy₀ in
/-- Function-field compatibility on the ZMT-restriction. -/
lemma properQ_FF_V :
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    letI := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
    letI : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
    letI : IsDominant (toZ ⁻¹ᵁ V).ι := isDominant_opens_ι _
    letI : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
    letI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
    letI : IsDomain (properQ_DV D_Z V s hs_le hcs).T := isDomain_formalRingQ0Lat
    ∀ x : V.toScheme.functionField,
      (Q.comp (openFFEquiv (toZ ⁻¹ᵁ V).ι).toRingHom) ((dominantFunctionFieldMap (toZ ∣_ V)).hom x) =
        chartFracMap (chartToFQS (properQ_DV D_Z V s hs_le hcs) M hM₀)
          (chartToFQS_injective (properQ_DV D_Z V s hs_le hcs) M hM₀)
          (chartFuncFieldQExp (properQ_DV D_Z V s hs_le hcs) x) := by
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let _ : IsDomain D_Z.T := isDomain_formalRingQ0Lat
  have _ := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
  have _ : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
  have _ : IsDominant (toZ ⁻¹ᵁ V).ι := isDominant_opens_ι _
  have _ : IsDominant V.ι := isDominant_opens_ι V
  have _ : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
  have _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  let D_s := D_Z.restrictBasicOpen s hcs
  let D_V := D_s.restrictToOpen V hs_le
  let _ : IsDomain D_V.T := isDomain_formalRingQ0Lat
  intro x
  have h2 : openFFEquiv (toZ ⁻¹ᵁ V).ι ((dominantFunctionFieldMap (toZ ∣_ V)).hom x) =
      (dominantFunctionFieldMap toZ).hom (openFFEquiv V.ι x) := by
    apply (dominantFunctionFieldMap (toZ ⁻¹ᵁ V).ι).hom.injective
    rw [dominantFunctionFieldMap_openFFEquiv, ← ConcreteCategory.comp_apply,
      ← dominantFunctionFieldMap_comp, dominantFunctionFieldMap_congr (morphismRestrict_ι toZ V).symm,
      dominantFunctionFieldMap_comp, ConcreteCategory.comp_apply, dominantFunctionFieldMap_openFFEquiv]
  have h3 : chartFuncFieldQExp D_Z (openFFEquiv V.ι x) = chartFuncFieldQExp D_V x := by
    rw [← chartFuncFieldQExp_restrictBasicOpen D_Z s hcs,
      chartFuncFieldQExp_restrictToOpen D_s V hs_le, dominantFunctionFieldMap_openFFEquiv]
  change Q (openFFEquiv (toZ ⁻¹ᵁ V).ι _) = _
  rw [h2, hQ_FF, h3]
  rfl

omit [CharZero O] [IsLocallyNoetherian Y] [IsNormalScheme Y] [IsFinite (toZ ∣_ V)] in
include hQ_FF hy₀ in
lemma properQ_compat :
    letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
    letI := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
    letI : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
    letI : IsDominant (toZ ⁻¹ᵁ V).ι := isDominant_opens_ι _
    letI : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
    letI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
    letI := properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀
    ∀ b : Γ(V.toScheme, (properQ_DV D_Z V s hs_le hcs).W),
      (Q.comp (openFFEquiv (toZ ⁻¹ᵁ V).ι).toRingHom)
          (((toZ ⁻¹ᵁ V).toScheme.germToFunctionField
            ((toZ ∣_ V) ⁻¹ᵁ (properQ_DV D_Z V s hs_le hcs).W)).hom
            ((toZ ∣_ V).app (properQ_DV D_Z V s hs_le hcs).W b)) =
        algebraMap (FormalQSeries F M O) _
          (formalQSeriesOfLe hM₀ O ((properQ_DV D_Z V s hs_le hcs).φ b).1.1) := by
  let _ : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  have _ := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
  have _ : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
  have _ : IsDominant (toZ ⁻¹ᵁ V).ι := isDominant_opens_ι _
  have _ : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
  have _ : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  have _ := properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀
  let D_V := properQ_DV D_Z V s hs_le hcs
  let _ : IsDomain D_V.T := isDomain_formalRingQ0Lat
  intro b
  have _ : Nonempty D_V.W := ⟨⟨D_V.c, D_V.hc_mem⟩⟩
  have h1 : ((toZ ⁻¹ᵁ V).toScheme.germToFunctionField ((toZ ∣_ V) ⁻¹ᵁ D_V.W)).hom
        ((toZ ∣_ V).app D_V.W b) =
      (dominantFunctionFieldMap (toZ ∣_ V)).hom ((V.toScheme.germToFunctionField D_V.W).hom b) :=
    (ConcreteCategory.congr_hom
      (germToFunctionField_comp_dominantFunctionFieldMap (toZ ∣_ V) D_V.W) b).symm
  rw [h1, properQ_FF_V D_Z toZ V s hs_le hcs y₀ hy₀ M hM₀ Q hQ_FF, chartFuncFieldQExp_germ D_V b]
  exact chartFracMap_algebraMap (chartToFQS D_V M hM₀) (chartToFQS_injective D_V M hM₀) (D_V.φ b)

/-- The chart on the ZMT-restriction `toZ ⁻¹ᵁ V`. -/
def FormalCuspChartData.ofProperQPre :
    FormalCuspChartData (F := F) O ((toZ ⁻¹ᵁ V).ι ≫ toYBase) :=
  letI : IsDomain (FormalQSeries F M O) := isDomain_formalQSeries
  let U_Y : Y.Opens := toZ ⁻¹ᵁ V
  letI : Nonempty U_Y := properQ_nonempty D_Z toZ V s hs_le hcs y₀ hy₀
  letI : Nonempty V := ⟨⟨D_Z.c, hs_le hcs⟩⟩
  letI : IsLocallyNoetherian V.toScheme := isLocallyNoetherian_of_isOpenImmersion V.ι
  letI : IsLocallyNoetherian U_Y.toScheme := isLocallyNoetherian_of_isOpenImmersion U_Y.ι
  letI : IsNormalScheme U_Y.toScheme := IsNormalScheme.of_isOpenImmersion U_Y.ι
  letI : IsDominant U_Y.ι := isDominant_opens_ι U_Y
  letI : IsDominant (toZ ∣_ V) := isDominant_morphismRestrict toZ V
  let D_V := properQ_DV D_Z V s hs_le hcs
  letI : (U'.subgroupOf D_V.U).FiniteIndex := hfi
  have hGR_UY : ∀ y : U_Y.toScheme, IsGRing (U_Y.toScheme.presheaf.stalk y) := fun y ↦
    have := hGR_Y (U_Y.ι y)
    IsGRing.of_ringEquiv (asIso (U_Y.ι.stalkMap y)).commRingCatIsoToRingEquiv
  have hdim_V : ringKrullDim (V.toScheme.presheaf.stalk D_V.c) ≤ ringKrullDim D_V.T :=
    (ringKrullDim_eq_of_ringEquiv (asIso (V.ι.stalkMap D_V.c)).commRingCatIsoToRingEquiv).symm.le.trans
      hdim_Z
  have he_base : (toZ ∣_ V) ≫ (V.ι ≫ toZBase) = U_Y.ι ≫ toYBase := by
    rw [← Category.assoc, morphismRestrict_ι, Category.assoc, htoZ_over]
  letI hW_ne : Nonempty ((toZ ∣_ V) ⁻¹ᵁ D_V.W) := properQ_nonempty_W D_Z toZ V s hs_le hcs y₀ hy₀
  let Q_V := Q.comp (openFFEquiv U_Y.ι).toRingHom
  have hQ_unit_V : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ U') (z : U_Y.toScheme.functionField),
      smulUnitFrac M v (hU' hv) (Q_V z) = Q_V z := fun v hv z ↦ hQ_unit v hv _
  have hQ_compat_V := properQ_compat D_Z toZ V s hs_le hcs y₀ hy₀ M hM₀ Q hQ_FF
  let ι_T := formalRingQ0LatOfLeUnitLe hL_le hM₀ hU_le (hL₀ := D_Z.hL) (hL₁ := le_rfl)
    (hU₀ := D_Z.hU) (hUL₀ := D_Z.hUL) (hUL₁ := fullLat_smul M U') O
  D_V.ofFiniteCover hdim_V inferInstance hGR_UY (toZ ∣_ V) he_base hW_ne ι_T
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_injective hL_le hM₀ hU_le O)
    (isIntegral_formalRingQ0LatOfLeUnitLe hL_le hM₀ hd hd_mem hU_le O)
    (OrbitQExp.formalRingQ0LatOfLeUnitLe_constHom hL_le hM₀ hU_le O)
    (fcQExpK (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V)
    (fcQExpK_compat (toZ ∣_ V) D_V M hM₀ U' hU' Q_V hQ_unit_V hQ_compat_V hL_le hU_le)

/-- Chart on `Y` from explicit ZMT-restriction data and a compatible `q`-expansion. -/
def FormalCuspChartData.ofProperQAux : FormalCuspChartData (F := F) O toYBase :=
  chartOfOpenImmersion (FormalCuspChartData.ofProperQPre D_Z hdim_Z hGR_Y toZ htoZ_over V s hs_le
    hcs y₀ hy₀ M hM₀ hL_le U' hU' hU_le hd hd_mem Q hQ_unit hQ_FF) (toZ ⁻¹ᵁ V).ι rfl

end ProperQExpChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
