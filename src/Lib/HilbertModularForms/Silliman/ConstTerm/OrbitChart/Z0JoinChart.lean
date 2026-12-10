module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQExpChartLemmas
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ProperQProps
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0C0FFCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinSurj
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinUnrQExp
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# General-Cusp Chart on the Normalized Join

`z0JoinChart U hg ch`: a `FormalCuspChartData` on `Z0JNormUnr U 𝔫 ch` lifted from the transparent
standard chart `c0CanonChart U hg ch.c_q` on `C0NormUnr` along the proper projection
`z0NormUnrToC0NormUnr` (with finite cusp fibre via `GoodReductionCover`), using the unit-invariant
`q`-expansion `z0UnrQExpO` (`FormalCuspChartData.ofProperQAux`). Exports the cusp, function-field
`q`-expansion, and stalk-dimension properties.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsLocalRing Limits NumberField Over
  TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart

section Z0JoinChart

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Common lattice refinement of the tame torsion lattice and the join ambient lattice. -/
structure Z0ChartRefine (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) where
  d_lat : ℕ
  hd_pos : 0 < d_lat
  M_hi : (FractionalIdeal (𝓞 F)⁰ F)ˣ
  hM₀ : (rmLevelTorsionQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q)
    (U.G.i ch.c_q) : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi
  hMa : (z0AmbLat ch : FractionalIdeal (𝓞 F)⁰ F) ≤ M_hi
  hd_mem : ∀ x : F, x ∈ (M_hi : FractionalIdeal (𝓞 F)⁰ F) →
    (d_lat : F) * x ∈ (rmLevelTorsionQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q)
      (U.G.i ch.c_q) : FractionalIdeal (𝓞 F)⁰ F)

/-- Chosen refinement. -/
def z0ChartRefine (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) : Z0ChartRefine U 𝔫 ch :=
  let h := exists_commonLatticeRefinement
    (rmLevelTorsionQLattice (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q) (U.G.i ch.c_q))
    (z0AmbLat ch)
  ⟨h.choose, h.choose_spec.choose_spec.1, h.choose_spec.choose, h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2⟩

/-- Unit group of the join chart. -/
abbrev z0ChartU {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) : Subgroup (𝓞 F)ˣ :=
  rmLevelTorsionUnitSubgroup (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q) (U.G.i ch.c_q) ⊓
    sqCongUnitSubgroup (F := F) ch.cp_q.C_unit

lemma z0ChartU_le_totPos {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    z0ChartU ch ≤ NumberField.totallyPositiveIntegerUnits (K := F) :=
  inf_le_left.trans (rmLevelTorsionUnitSubgroup_le_totPos _ _ _ _ _)

lemma z0ChartU_le_z0UnitSubgroup {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    z0ChartU ch ≤ z0UnitSubgroup ch := fun _ hv ↦
  ⟨rmLevelTorsionUnitSubgroup_le_aug (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q)
    (U.G.i ch.c_q) hv.1, hv.2⟩

lemma z0ChartU_finiteIndex {U : S7CommonUnramifiedSetup P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    (z0ChartU ch).FiniteIndex := by
  have _ : (rmLevelTorsionUnitSubgroup (F := F) (P.t ch.c_q) (U.G.e ch.c_q) 1 (U.G.r ch.c_q)
      (U.G.i ch.c_q)).FiniteIndex :=
    rmLevelTorsionUnitSubgroup_finiteIndex (P.t ch.c_q) (U.G.he ch.c_q) odd_one (U.G.hr ch.c_q)
      (U.G.i ch.c_q)
  have _ : (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F) (C := ch.cp_q.C_unit) ch.cp_q.hC_unit.ne'
  infer_instance

/-- The unit-invariant `q`-expansion on `K(Z0JNormUnr)` used for the join chart. -/
def z0ChartQ (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI := isIntegral_Z0JNormUnr U 𝔫 ch
    letI : IsDomain (FormalQSeries F (z0ChartRefine U 𝔫 ch).M_hi U.S.OUnr) := isDomain_formalQSeries
    (Z0JNormUnr U 𝔫 ch).functionField →+*
      FractionRing (FormalQSeries F (z0ChartRefine U 𝔫 ch).M_hi U.S.OUnr) :=
  letI := isIntegral_Z0JNormUnr U 𝔫 ch
  letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  letI : IsDomain (FormalQSeries F (z0ChartRefine U 𝔫 ch).M_hi U.S.OUnr) := isDomain_formalQSeries
  (formalQSeriesFracOfLe (z0ChartRefine U 𝔫 ch).hMa U.S.OUnr).comp (z0UnrQExpO U 𝔫 q ch)

/-- **T6: the general-cusp chart on `Z0JNormUnr U 𝔫 ch`.** -/
def z0JoinChart (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    FormalCuspChartData (F := F) U.S.OUnr (Z0JNormUnrBase U 𝔫 ch) :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  letI : CharZero U.S.OUnr := U.S.charZero_oUnr
  letI := isIntegral_Z0JNormUnr U 𝔫 ch
  letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  letI := isIntegral_C0aug U.G ch.c_q
  letI := isIntegral_C0NormUnr U ch.c_q
  letI : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  letI : IsLocallyNoetherian (Z0JNormUnr U 𝔫 ch) := isLocallyNoetherian_normUnr U _
  letI := isLocallyNoetherian_C0NormUnr U ch.c_q
  letI : IsNormalScheme (Z0JNormUnr U 𝔫 ch) := isNormalScheme_normUnr U _
  letI := isProper_z0NormUnrToC0NormUnr U 𝔫 ch
  letI := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
  letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
  let ref := z0ChartRefine U 𝔫 ch
  letI : IsDomain (FormalQSeries F ref.M_hi U.S.OUnr) := isDomain_formalQSeries
  let D_Z := c0CanonChart U hg ch.c_q
  let toZ := z0NormUnrToC0NormUnr U 𝔫 ch
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c
    (finite_preimage_z0NormUnrToC0NormUnr_c0CanonChart U hg 𝔫 ch)
  letI : IsFinite (toZ ∣_ wZ.choose) := wZ.choose_spec.2
  let hs_ex := D_Z.hW.exists_basicOpen_le ⟨D_Z.c, wZ.choose_spec.1⟩ D_Z.hc_mem
  let hy := surjective_z0NormUnrToC0NormUnr U 𝔫 ch D_Z.c
  have hL_le : D_Z.L ≤ fullLat ref.M_hi := fun ν hν ↦ ref.hM₀ hν
  have hd_mem : ∀ ν ∈ fullLat ref.M_hi, (ref.d_lat : ℤ) • ν ∈ D_Z.L :=
    fun ν hν ↦ by rw [zsmul_eq_mul, Int.cast_natCast]; exact ref.hd_mem ν hν
  letI : (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F) (C := ch.cp_q.C_unit) ch.cp_q.hC_unit.ne'
  letI hfi : ((z0ChartU ch).subgroupOf D_Z.U).FiniteIndex :=
    (show (z0ChartU ch).subgroupOf D_Z.U =
      (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).comap D_Z.U.subtype by
        ext v
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨v.2, h⟩⟩) ▸ inferInstance
  have hQ_unit : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ z0ChartU ch) (z : (Z0JNormUnr U 𝔫 ch).functionField),
      smulUnitFrac ref.M_hi v (z0ChartU_le_totPos ch hv) (z0ChartQ U 𝔫 ch z) = z0ChartQ U 𝔫 ch z :=
    fun v hv z ↦ by
      change smulUnitFrac _ _ _ (formalQSeriesFracOfLe ref.hMa U.S.OUnr (z0UnrQExpO U 𝔫 q ch z)) = _
      rw [formalQSeriesFracOfLe_comm_smulUnitFrac,
        z0UnrQExpO_unit U 𝔫 q ch v (z0ChartU_le_z0UnitSubgroup ch hv)]
      rfl
  FormalCuspChartData.ofProperQAux D_Z (ringKrullDim_stalk_le_c0CanonChart U hg ch.c_q)
    (isGRing_stalk_normUnr U _) toZ (z0NormUnrToC0NormUnr_base U 𝔫 ch) wZ.choose hs_ex.choose
    hs_ex.choose_spec.1 hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le
    (z0ChartU ch) (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit
    (z0UnrQExpO_comp_c0 U hg 𝔫 ch ref.M_hi ref.hM₀ ref.hMa)

/-- Cusp, function-field `q`-expansion and stalk-dimension properties of `z0JoinChart`. -/
theorem z0JoinChart_spec (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_Z0JNormUnr U 𝔫 ch
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
      isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
    letI : IsLocallyNoetherian (Z0JNormUnr U 𝔫 ch) := isLocallyNoetherian_normUnr U _
    letI : IsDomain (FullLatT (z0ChartRefine U 𝔫 ch).M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
      U.S.OUnr) := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F (z0ChartRefine U 𝔫 ch).M_hi U.S.OUnr) := isDomain_formalQSeries
    z0NormUnrToC0NormUnr U 𝔫 ch (z0JoinChart U hg 𝔫 ch).c = (c0CanonChart U hg ch.c_q).c ∧
    (∀ z : (Z0JNormUnr U 𝔫 ch).functionField,
      chartFracMap (fullLatToFQS (O := U.S.OUnr) (z0ChartRefine U 𝔫 ch).M_hi (z0ChartU ch)
          (z0ChartU_le_totPos ch))
        (fullLatToFQS_injective (O := U.S.OUnr) (z0ChartRefine U 𝔫 ch).M_hi (z0ChartU ch)
          (z0ChartU_le_totPos ch))
        (chartFuncFieldQExp (z0JoinChart U hg 𝔫 ch) z) = z0ChartQ U 𝔫 ch z) ∧
    ringKrullDim ((Z0JNormUnr U 𝔫 ch).presheaf.stalk (z0JoinChart U hg 𝔫 ch).c) ≤
      ringKrullDim (FullLatT (z0ChartRefine U 𝔫 ch).M_hi (z0ChartU ch) (z0ChartU_le_totPos ch)
        U.S.OUnr) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : CharZero U.S.OUnr := U.S.charZero_oUnr
  have := isIntegral_Z0JNormUnr U 𝔫 ch
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isIntegral_C0NormUnr U ch.c_q
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsLocallyNoetherian (Z0JNormUnr U 𝔫 ch) := isLocallyNoetherian_normUnr U _
  have := isLocallyNoetherian_C0NormUnr U ch.c_q
  have : IsNormalScheme (Z0JNormUnr U 𝔫 ch) := isNormalScheme_normUnr U _
  have := isProper_z0NormUnrToC0NormUnr U 𝔫 ch
  have := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
  let ref := z0ChartRefine U 𝔫 ch
  let D_Z := c0CanonChart U hg ch.c_q
  let toZ := z0NormUnrToC0NormUnr U 𝔫 ch
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c
    (finite_preimage_z0NormUnrToC0NormUnr_c0CanonChart U hg 𝔫 ch)
  have : IsFinite (toZ ∣_ wZ.choose) := wZ.choose_spec.2
  let hs_ex := D_Z.hW.exists_basicOpen_le ⟨D_Z.c, wZ.choose_spec.1⟩ D_Z.hc_mem
  let hy := surjective_z0NormUnrToC0NormUnr U 𝔫 ch D_Z.c
  have hL_le : D_Z.L ≤ fullLat ref.M_hi := fun ν hν ↦ ref.hM₀ hν
  have hd_mem : ∀ ν ∈ fullLat ref.M_hi, (ref.d_lat : ℤ) • ν ∈ D_Z.L :=
    fun ν hν ↦ by rw [zsmul_eq_mul, Int.cast_natCast]; exact ref.hd_mem ν hν
  have : (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F) (C := ch.cp_q.C_unit) ch.cp_q.hC_unit.ne'
  have hfi : ((z0ChartU ch).subgroupOf D_Z.U).FiniteIndex :=
    (show (z0ChartU ch).subgroupOf D_Z.U =
      (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).comap D_Z.U.subtype by
        ext v
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨v.2, h⟩⟩) ▸ inferInstance
  have hQ_unit : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ z0ChartU ch) (z : (Z0JNormUnr U 𝔫 ch).functionField),
      smulUnitFrac ref.M_hi v (z0ChartU_le_totPos ch hv) (z0ChartQ U 𝔫 ch z) = z0ChartQ U 𝔫 ch z :=
    fun v hv z ↦ by
      change smulUnitFrac _ _ _ (formalQSeriesFracOfLe ref.hMa U.S.OUnr (z0UnrQExpO U 𝔫 q ch z)) = _
      rw [formalQSeriesFracOfLe_comm_smulUnitFrac,
        z0UnrQExpO_unit U 𝔫 q ch v (z0ChartU_le_z0UnitSubgroup ch hv)]
      rfl
  have hdZ := ringKrullDim_stalk_le_c0CanonChart U hg ch.c_q
  have hGR := isGRing_stalk_normUnr U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have hover := z0NormUnrToC0NormUnr_base U 𝔫 ch
  have hFF := z0UnrQExpO_comp_c0 U hg 𝔫 ch ref.M_hi ref.hM₀ ref.hMa
  refine ⟨?_, ?_, ?_⟩
  · exact ofProperQAux_c D_Z hdZ hGR toZ hover wZ.choose hs_ex.choose hs_ex.choose_spec.1
      hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le (z0ChartU ch)
      (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit hFF
  · exact chartFuncFieldQExp_ofProperQAux D_Z hdZ hGR toZ hover wZ.choose hs_ex.choose
      hs_ex.choose_spec.1 hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le
      (z0ChartU ch) (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit
      hFF
  · exact ringKrullDim_stalk_le_ofProperQAux D_Z hdZ hGR toZ hover wZ.choose hs_ex.choose
      hs_ex.choose_spec.1 hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le
      (z0ChartU ch) (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit
      hFF


/-- Own-field properties of `z0JoinChart` (no unfolding of the chart needed downstream). -/
theorem z0JoinChart_props (U : S7CommonUnramifiedSetup P p m_aux hpm) (hg : 2 ≤ Module.finrank ℚ F)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)} (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_Z0JNormUnr U 𝔫 ch
    letI := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
    letI : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
      isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
    letI : IsLocallyNoetherian (Z0JNormUnr U 𝔫 ch) := isLocallyNoetherian_normUnr U _
    letI : IsDomain (z0JoinChart U hg 𝔫 ch).T := isDomain_formalRingQ0Lat
    letI : IsDomain (FormalQSeries F (z0JoinChart U hg 𝔫 ch).M_hi U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F (z0AmbLat ch) U.S.OUnr) := isDomain_formalQSeries
    ∃ hM : (z0AmbLat ch : FractionalIdeal (𝓞 F)⁰ F) ≤ (z0JoinChart U hg 𝔫 ch).M_hi,
      fullLat (z0JoinChart U hg 𝔫 ch).M_hi ≤ (z0JoinChart U hg 𝔫 ch).L ∧
      (z0JoinChart U hg 𝔫 ch).U ≤ sqCongUnitSubgroup (F := F) ch.cp_q.C_unit ∧
      ringKrullDim ((Z0JNormUnr U 𝔫 ch).presheaf.stalk (z0JoinChart U hg 𝔫 ch).c) ≤
        ringKrullDim (z0JoinChart U hg 𝔫 ch).T ∧
      z0NormUnrToC0NormUnr U 𝔫 ch (z0JoinChart U hg 𝔫 ch).c = (c0CanonChart U hg ch.c_q).c ∧
      ∀ z : (Z0JNormUnr U 𝔫 ch).functionField,
        chartFracMap (chartToFQS (z0JoinChart U hg 𝔫 ch) (z0JoinChart U hg 𝔫 ch).M_hi le_rfl)
          (chartToFQS_injective (z0JoinChart U hg 𝔫 ch) (z0JoinChart U hg 𝔫 ch).M_hi le_rfl)
          (chartFuncFieldQExp (z0JoinChart U hg 𝔫 ch) z) =
        formalQSeriesFracOfLe hM U.S.OUnr (z0UnrQExpO U 𝔫 q ch z) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : CharZero U.S.OUnr := U.S.charZero_oUnr
  have := isIntegral_Z0JNormUnr U 𝔫 ch
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isIntegral_C0NormUnr U ch.c_q
  have : IsProper (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom :=
    isProper_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have : IsLocallyNoetherian (Z0JNormUnr U 𝔫 ch) := isLocallyNoetherian_normUnr U _
  have := isLocallyNoetherian_C0NormUnr U ch.c_q
  have : IsNormalScheme (Z0JNormUnr U 𝔫 ch) := isNormalScheme_normUnr U _
  have := isProper_z0NormUnrToC0NormUnr U 𝔫 ch
  have := isDominant_z0NormUnrToC0NormUnr U 𝔫 ch
  let ref := z0ChartRefine U 𝔫 ch
  let D_Z := c0CanonChart U hg ch.c_q
  let toZ := z0NormUnrToC0NormUnr U 𝔫 ch
  let wZ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton toZ D_Z.c
    (finite_preimage_z0NormUnrToC0NormUnr_c0CanonChart U hg 𝔫 ch)
  have : IsFinite (toZ ∣_ wZ.choose) := wZ.choose_spec.2
  let hs_ex := D_Z.hW.exists_basicOpen_le ⟨D_Z.c, wZ.choose_spec.1⟩ D_Z.hc_mem
  let hy := surjective_z0NormUnrToC0NormUnr U 𝔫 ch D_Z.c
  have hL_le : D_Z.L ≤ fullLat ref.M_hi := fun ν hν ↦ ref.hM₀ hν
  have hd_mem : ∀ ν ∈ fullLat ref.M_hi, (ref.d_lat : ℤ) • ν ∈ D_Z.L :=
    fun ν hν ↦ by rw [zsmul_eq_mul, Int.cast_natCast]; exact ref.hd_mem ν hν
  have : (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).FiniteIndex :=
    sqCongUnitSubgroup_finiteIndex (F := F) (C := ch.cp_q.C_unit) ch.cp_q.hC_unit.ne'
  have hfi : ((z0ChartU ch).subgroupOf D_Z.U).FiniteIndex :=
    (show (z0ChartU ch).subgroupOf D_Z.U =
      (sqCongUnitSubgroup (F := F) ch.cp_q.C_unit).comap D_Z.U.subtype by
        ext v
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨v.2, h⟩⟩) ▸ inferInstance
  have hQ_unit : ∀ (v : (𝓞 F)ˣ) (hv : v ∈ z0ChartU ch) (z : (Z0JNormUnr U 𝔫 ch).functionField),
      smulUnitFrac ref.M_hi v (z0ChartU_le_totPos ch hv) (z0ChartQ U 𝔫 ch z) = z0ChartQ U 𝔫 ch z :=
    fun v hv z ↦ by
      change smulUnitFrac _ _ _ (formalQSeriesFracOfLe ref.hMa U.S.OUnr (z0UnrQExpO U 𝔫 q ch z)) = _
      rw [formalQSeriesFracOfLe_comm_smulUnitFrac,
        z0UnrQExpO_unit U 𝔫 q ch v (z0ChartU_le_z0UnitSubgroup ch hv)]
      rfl
  have hdZ := ringKrullDim_stalk_le_c0CanonChart U hg ch.c_q
  have hGR := isGRing_stalk_normUnr U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom
  have hover := z0NormUnrToC0NormUnr_base U 𝔫 ch
  have hFF := z0UnrQExpO_comp_c0 U hg 𝔫 ch ref.M_hi ref.hM₀ ref.hMa
  exact ofProperQAux_props D_Z hdZ hGR toZ hover wZ.choose hs_ex.choose hs_ex.choose_spec.1
    hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le (z0ChartU ch)
    (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit hFF ref.hMa
    (z0UnrQExpO U 𝔫 q ch) (fun _ ↦ rfl) inf_le_right

end Z0JoinChart

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
