module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.C0CanonAugPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.ChartPrimePoint
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.TransferAugPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinChart
import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaUnitInvar
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0C0FFCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart.Z0JoinFibreUnr
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI

/-!
# Augmentation-Ideal Prime Containment on `z0JoinChart` (`Z0AugPrime`)

Proves:
- `z0JoinChart_augPrime` (**F1**): if `chartPrimePoint (z0JoinChart U hg 𝔫 ch) Q` maps into
  `rmAugCuspLocus (U.G.C0_aug ch.c_q)` in the global `C0_aug` scheme, then `augIdeal U.S.OUnr ≤ Q`.
- `c0Cusp_of_baseCusp` (**F2**): if a point `y : Z0JNormUnr U 𝔫 ch` maps into a base-side cusp
  locus `rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2))`, then it also maps into
  `rmAugCuspLocus (U.G.C0_aug ch.c_q)`.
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

section Z0AugPrime

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- **(F1):** If `chartPrimePoint (z0JoinChart U hg 𝔫 ch) Q` maps into
`rmAugCuspLocus (U.G.C0_aug ch.c_q)` in the global `C0_aug` scheme, then
`FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q`. -/
theorem z0JoinChart_augPrime (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    letI := isIntegral_C0aug U.G ch.c_q
    ∀ (Q : Ideal (z0JoinChart U hg 𝔫 ch).T) [Q.IsPrime],
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left
          (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom
            (z0NormUnrToC0NormUnr U 𝔫 ch (chartPrimePoint (z0JoinChart U hg 𝔫 ch) Q))) ∈
        rmAugCuspLocus (U.G.C0_aug ch.c_q) →
      FormalRingQ0Lat.augIdeal U.S.OUnr ≤ Q := by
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
  exact augIdeal_le_prime_ofProperQAux D_Z hdZ hGR toZ hover wZ.choose hs_ex.choose
    hs_ex.choose_spec.1 hs_ex.choose_spec.2 hy.choose hy.choose_spec ref.M_hi ref.hM₀ hL_le
    (z0ChartU ch) (z0ChartU_le_totPos ch) inf_le_left ref.hd_pos hd_mem (z0ChartQ U 𝔫 ch) hQ_unit
    hFF (fun x ↦ selfNormTo (U.G.C0_aug ch.c_q).scheme.left
      (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom x) ∈ rmAugCuspLocus (U.G.C0_aug ch.c_q))
    (augIdeal_le_prime_of_c0CanonChart U hg ch.c_q)

/-- **(F2):** If `y : Z0JNormUnr U 𝔫 ch` maps into a base-side cusp locus
`rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2))`, then it also maps into
`rmAugCuspLocus (U.G.C0_aug ch.c_q)`. -/
theorem c0Cusp_of_baseCusp (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) {q : Quotient (cuspDiaSetoid p 𝔫)}
    (ch : GeneralCuspLiftChoice U 𝔫 q) (j₀ : OrbitG0 U.G 𝔫 ch.c₀ × OrbitQ 𝔫)
    (y : Z0JNormUnr U 𝔫 ch) :
    letI := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
    letI := isIntegral_C0aug U.G ch.c_q
    ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j₀).left
        (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
          (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y))) ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2)) →
    selfNormTo (U.G.C0_aug ch.c_q).scheme.left
        (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) ∈
      rmAugCuspLocus (U.G.C0_aug ch.c_q) := by
  intro hy
  let Z0 := (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.left
  have := isIntegral_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2
  have := isIntegral_C0aug U.G ch.c_q
  have := isIntegral_orbitBaseScheme U.G 𝔫 ch.c₀
  have := isDominant_joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  have := isDominant_joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q
  let z : Z0 := selfNormTo Z0
    (normUnrToNorm U (Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).scheme.hom y)
  have hz_C0 : (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (U.G.C0_aug ch.c_q).scheme.left
        (normUnrToNorm U (U.G.C0_aug ch.c_q).scheme.hom (z0NormUnrToC0NormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToC0 U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToC0Norm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToC0NormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have hz_base_eq : (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left z =
      selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
        (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y)) := by
    dsimp only [z]
    rw [← Scheme.Hom.comp_apply,
      ← selfNormMap_selfNormTo (joinToBase U.G 𝔫 ch.c₀ ch.c_q ch.g_q).left,
      ← z0NormToBaseNorm, Scheme.Hom.comp_apply,
      ← Scheme.Hom.comp_apply (f := normUnrToNorm U _),
      (isPullback_z0NormUnrToBaseNormUnr U 𝔫 ch).w,
      Scheme.Hom.comp_apply]
  have hz_inl : ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inl j₀)).left z ∈
      rmAugCuspLocus (U.G.C0_aug (orbitClass 𝔫 ch.c₀ j₀.2)) := by
    have heq :
        ((orbitBaseClosure U.G 𝔫 ch.c₀).proj j₀).left
            (selfNormTo (orbitBaseScheme U.G 𝔫 ch.c₀)
              (normUnrToNorm U (orbitBaseBase U.G 𝔫 ch.c₀) (z0NormUnrToBaseNormUnr U 𝔫 ch y))) =
          ((Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.g_q).proj (.inl j₀)).left z := by
      rw [← hz_base_eq, ← Scheme.Hom.comp_apply, ← Over.comp_left,
        joinToBase_proj U.G 𝔫 ch.c₀ ch.c_q ch.g_q j₀]
      rfl
    rw [← heq]
    exact hy
  by_contra hnot
  rw [← hz_C0] at hnot
  exact forall_not_mem_cuspLocus_Z0JoinGlob U.G 𝔫 ch.c₀ ch.c_q ch.hg_q_gl2 z
    (.inr ()) hnot (.inl j₀) hz_inl

end Z0AugPrime

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChart
