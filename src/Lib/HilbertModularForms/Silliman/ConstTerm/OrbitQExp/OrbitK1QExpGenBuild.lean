module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpGen
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.ThetaBridgeGalShift
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.GeneralCuspGalCong
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1FiberInv
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpLift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.SplitIfs

/-!
# Construction of `OrbitK1GenQData` (`OrbitK1QExpGenBuild`)

Proves `exists_orbitK1GenQData`: given `ch : OrbitK1ChartData M 𝔫 c₀` and
`cp : OrbitCuspParams M 𝔫 c₀ g`, constructs the `IsIntegral M.OGlob` cyclotomic `q`-series
generators `(genNum, genDen)` in `FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)`, together
with their convergent analytic limits, `g • τ` evaluation identities, and `Gal(K_D / M.KGlob)`
equivariance matching `orbitK1ScaleAct (orbitCycChar (restrictBigCycGal σ))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsDedekindDomain NumberField
  NumberField.InfinitePlace Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.Discharge
  New New.PointFn
open scoped Classical Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp

section GenBuild

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
private lemma analyticOnNhd_homogEval' {ι A : Type*} [CommRing A] (φ : A →+* ℂ) (d : ℕ)
    {gD : (InfinitePlace F → ℂ) → ℂ} {gN : ι → (InfinitePlace F → ℂ) → ℂ}
    (hD : AnalyticOnNhd ℂ gD (halfSpaceSet F)) (hN : ∀ g, AnalyticOnNhd ℂ (gN g) (halfSpaceSet F))
    (Q : MvPolynomial ι A) :
    AnalyticOnNhd ℂ (fun z ↦ homogEval φ d (gD z) (fun g ↦ gN g z) Q) (halfSpaceSet F) := by
  intro z₀ hz₀
  refine (Finset.analyticAt_sum Q.support (f := fun m z ↦
      φ (Q.coeff m) * (∏ g ∈ m.support, gN g z ^ m g) * gD z ^ (d - m.sum fun _ e ↦ e)) fun m _ ↦ ?_).congr
    (Filter.Eventually.of_forall fun z ↦ by simp [homogEval, Finset.sum_apply])
  have hprod : AnalyticAt ℂ (fun z ↦ ∏ g ∈ m.support, gN g z ^ m g) z₀ :=
    (Finset.analyticAt_prod m.support fun g _ ↦ (hN g z₀ hz₀).pow (m g)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [Finset.prod_apply])
  exact ((analyticAt_const (v := φ (Q.coeff m))).mul hprod).mul ((hD z₀ hz₀).pow _)

/-- Constructs `OrbitK1GenQData M 𝔫 c₀ ch cp` unconditionally from `ch` and `cp`. -/
theorem exists_orbitK1GenQData (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (c₀ : NarrowClassGroup F) (ch : OrbitK1ChartData M 𝔫 c₀)
    {g : GL (Fin 2) F} (cp : OrbitCuspParams M 𝔫 c₀ g) :
    Nonempty (OrbitK1GenQData M 𝔫 c₀ ch cp) := by
  classical
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : Algebra M.OGlob (CyclotomicField cp.D ℚ) := (oGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  let : Algebra M.KGlob (CyclotomicField cp.D ℚ) := (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).toAlgebra
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hM0.ne')))
  have : Finite (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) :=
    Nat.finite_of_card_ne_zero (by
      rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
      exact Ideal.absNorm_eq_zero_iff.not.mpr (mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr cp.hMW.ne')))
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M₀ : 𝓞 F)}) := Fintype.ofFinite _
  let : Fintype (𝓞 F ⧸ Ideal.span {(cp.M_W : 𝓞 F)}) := Fintype.ofFinite _
  have : Finite (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := finite_dualOne_quot F cp.hMW
  let : Fintype (dualOneZ F ⧸ dualOneMulSubmod F cp.M_W) := Fintype.ofFinite _
  let γ' (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : GL (Fin 2) F :=
    E12 (cp.m_shift k) * (orbitElem M 𝔫 c₀ k.1 k.2 * g)
  have hMW_D' : cp.M_W ∣ cp.D := cp.hMW_D.trans (by obtain ⟨m, hm⟩ := cp.hD_even; exact ⟨2, by omega⟩)
  let MWg : ℂ := (cp.M_W : ℂ) ^ Fintype.card (InfinitePlace F)
  have hMWg_ne : MWg ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr cp.hMW.ne')
  -- 1. Lifted cyclotomic series `levSeries` and `torsSeries`
  have hlev_ex (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) :=
    exists_lift_bruhatLevelThetaQSeries_int M 𝔫 cp.D cp.hD_div cp.hD_even (cp.hγ'_pu k).1 (cp.hγ'_00 k)
      (P.t (orbitClass 𝔫 c₀ k.2)) (M.he (orbitClass 𝔫 c₀ k.2)).2.1 (n := 1) (r := M.r _)
      (M₀ := cp.M₀) (M_W := cp.M_W) one_ne_zero cp.hMW hMW_D' cp.hM0W_D
      (rmLevelU0 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω)
      (rmLevelU1 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω) s
      (cp.hMs k) (cp.hDt k) (cp.hlev_hb k ω s) (cp.hlev_ha k ω s) (cp.hlev_hD_quad k ω s)
      (cp.hlev_hD_phase k ω s)
  have htors_ex (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) :=
    exists_lift_bruhatLevelThetaQSeries_int M 𝔫 cp.D cp.hD_div cp.hD_even (cp.hγ'_pu k).1 (cp.hγ'_00 k)
      (P.t (orbitClass 𝔫 c₀ k.2)) (M.he (orbitClass 𝔫 c₀ k.2)).2.1 (n := 1) (r := M.r _)
      (M₀ := cp.M₀) (M_W := cp.M_W) one_ne_zero cp.hMW hMW_D' cp.hM0W_D
      0 (muTorsRep t) s (cp.hMs k) (cp.hDt k) (cp.htors_hb k t s) (cp.htors_ha k s)
      (cp.htors_hD_quad k t s) (cp.htors_hD_phase k s)
  choose levS hlev_int_Z hlev_map using hlev_ex
  choose torsS htors_int_Z htors_map using htors_ex
  let levFn (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
    let c_k := orbitClass 𝔫 c₀ k.2;
    let u₀ := rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω;
    let u₁ := rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω;
    MWg * ((bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ)⁻¹ *
      rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1) u₀ u₁ (γ' k • τ) *
      rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' k • τ) s (rmPeriodMap (γ' k • τ) ![u₀, u₁]))
  let torsFn (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
      (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
    let c_k := orbitClass 𝔫 c₀ k.2;
    MWg * ((bruhatAutomorphy (cp.hγ'_pu k).1 (cp.hγ'_00 k) τ)⁻¹ *
      rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1) 0 (muTorsRep t) (γ' k • τ) *
      rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ' k • τ) s (rmPeriodMap (γ' k • τ) ![0, muTorsRep t]))
  have hlev_conv (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ω s : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (levS k ω s)) (levFn k ω s) := by
    rw [hlev_map k ω s]
    refine hasSum_formalQSeries_mul (isConvergentQSeries_constHom MWg) ?_
    exact isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (M.he _)
      odd_one (M.hr _) cp.hM0 cp.hMW _ _ s (cp.hMs k) (cp.hm_le k) (cp.hlev_hb k ω s)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 k 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.hlev_hc_cross k 1 ω s r₀) (cp.hlev_ha k ω s)
  have htors_conv (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) t s : IsConvergentQSeries
      (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div) (torsS k t s)) (torsFn k t s) := by
    rw [htors_map k t s]
    refine hasSum_formalQSeries_mul (isConvergentQSeries_constHom MWg) ?_
    exact isConvergentQSeries_bruhatLevelThetaQSeries (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (M.he _)
      odd_one (M.hr _) cp.hM0 cp.hMW 0 (muTorsRep t) s (cp.hMs k) (cp.hm_le k) (cp.htors_hb k t s)
      (by simpa only [Nat.cast_one, one_mul] using cp.hc1 k 1)
      (fun r₀ ↦ by simpa only [Nat.cast_one, one_mul] using cp.htors_hc_cross k 1 t s r₀) (cp.htors_ha k s)
  have hlev_an (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ω s : AnalyticOnNhd ℂ (fun z ↦ levFn k ω s (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
    fun z₀ hz₀ ↦ analyticAt_const.mul (analyticAt_bruhatLevelThetaFn (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (M.he _) _ _ _ s hz₀)
  have htors_an (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) t s : AnalyticOnNhd ℂ (fun z ↦ torsFn k t s (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
    fun z₀ hz₀ ↦ analyticAt_const.mul (analyticAt_bruhatLevelThetaFn (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (M.he _) _ _ _ s hz₀)
  -- 2. Define `genNum`, `genDen`, `genNumFn`, `genDenFn`
  let oGlobF : M.OGlob →+* FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ) :=
    FormalQSeries.constHom.comp (oGlobToBigCyc M 𝔫 cp.D cp.hD_div)
  let genNum : OrbitK1GenIdx M 𝔫 c₀ → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
    | .ab j fg => ∏ ω, levS j ω (fg ω)
    | .abInv j => (∏ ω, levS j ω ((ch.uab j).s₀ ω)) ^ (ch.uab j).P_r.totalDegree
    | .tors j t s => torsS j t s
  let genDen : OrbitK1GenIdx M 𝔫 c₀ → FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)
    | .ab j _ => ∏ ω, levS j ω ((ch.uab j).s₀ ω)
    | .abInv j => homogEval oGlobF (ch.uab j).P_r.totalDegree
        (∏ ω, levS j ω ((ch.uab j).s₀ ω)) (fun fg ↦ ∏ ω, levS j ω (fg ω)) (ch.uab j).P_r
    | .tors j t _ => torsS j t (ch.tors j t).s₀
  let genNumFn : OrbitK1GenIdx M 𝔫 c₀ → HilbertHalfSpace F → ℂ
    | .ab j fg => fun τ ↦ ∏ ω, levFn j ω (fg ω) τ
    | .abInv j => fun τ ↦ (∏ ω, levFn j ω ((ch.uab j).s₀ ω) τ) ^ (ch.uab j).P_r.totalDegree
    | .tors j t s => torsFn j t s
  let genDenFn : OrbitK1GenIdx M 𝔫 c₀ → HilbertHalfSpace F → ℂ
    | .ab j _ => fun τ ↦ ∏ ω, levFn j ω ((ch.uab j).s₀ ω) τ
    | .abInv j => fun τ ↦ homogEval M.ιO (ch.uab j).P_r.totalDegree
        (∏ ω, levFn j ω ((ch.uab j).s₀ ω) τ) (fun fg ↦ ∏ ω, levFn j ω (fg ω) τ) (ch.uab j).P_r
    | .tors j t _ => torsFn j t (ch.tors j t).s₀
  -- 3. `IsIntegral M.OGlob` via `coeffInSubring`
  let S_int : Subring (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) :=
    coeffInSubring (integralClosure M.OGlob (CyclotomicField cp.D ℚ)).toSubring
  have hlev_int k ω s : levS k ω s ∈ S_int :=
    fun ν ↦ isIntegral_oGlob_of_isIntegral_int M 𝔫 cp.D cp.hD_div (hlev_int_Z k ω s ν)
  have htors_int k t s : torsS k t s ∈ S_int :=
    fun ν ↦ isIntegral_oGlob_of_isIntegral_int M 𝔫 cp.D cp.hD_div (htors_int_Z k t s ν)
  have hNum_int : ∀ idx ν, IsIntegral M.OGlob ((genNum idx).coeff ν) := fun idx ↦ by
    cases idx with
    | ab j fg => exact S_int.prod_mem fun ω _ ↦ hlev_int j ω (fg ω)
    | abInv j => exact S_int.pow_mem (S_int.prod_mem fun ω _ ↦ hlev_int j ω _) _
    | tors j t s => exact htors_int j t s
  have hDen_int : ∀ idx ν, IsIntegral M.OGlob ((genDen idx).coeff ν) := fun idx ↦ by
    cases idx with
    | ab j _ => exact S_int.prod_mem fun ω _ ↦ hlev_int j ω _
    | abInv j =>
      refine S_int.sum_mem fun m _ ↦ S_int.mul_mem (S_int.mul_mem ?_ ?_) ?_
      · exact constHom_mem_coeffInSubring isIntegral_algebraMap
      · exact S_int.prod_mem fun fg _ ↦ S_int.pow_mem (S_int.prod_mem fun ω _ ↦ hlev_int j ω (fg ω)) _
      · exact S_int.pow_mem (S_int.prod_mem fun ω _ ↦ hlev_int j ω _) _
    | tors j t _ => exact htors_int j t _
  -- 4. Assemble `OrbitK1GenQData` using `orbitK1Gen_eval_core`
  refine ⟨⟨genNum, genDen, genNumFn, genDenFn, hNum_int, hDen_int, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro idx; cases idx with
    | ab j fg =>
      dsimp only [genNum, genNumFn]; rw [map_prod]
      exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlev_conv j ω (fg ω)
    | abInv j =>
      dsimp only [genNum, genNumFn]; rw [map_pow, map_prod]
      exact isConvergentQSeries_pow (isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlev_conv j ω _) _
    | tors j t s => exact htors_conv j t s
  · intro idx; cases idx with
    | ab j _ =>
      dsimp only [genDen, genDenFn]; rw [map_prod]
      exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlev_conv j ω _
    | abInv j =>
      dsimp only [genDen, genDenFn]
      rw [map_homogEval, map_prod]
      have hcomp : (TateCuspData.mapFormalQSeries (M := cp.M_big) (bigCycToComplex M 𝔫 cp.D cp.hD_div)).comp oGlobF =
          FormalQSeries.constHom.comp M.ιO := by
        ext o ν
        change bigCycToComplex M 𝔫 cp.D cp.hD_div (if ν = PosSupport.zero _ then oGlobToBigCyc M 𝔫 cp.D cp.hD_div o else 0) =
          if ν = PosSupport.zero _ then M.ιO o else 0
        split_ifs
        · exact RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc M 𝔫 cp.D cp.hD_div) o
        · exact map_zero _
      rw [hcomp]
      exact isConvergentQSeries_homogEval M.ιO _ (isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlev_conv j ω _)
        (fun fg ↦ by rw [map_prod]; exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlev_conv j ω (fg ω)) _
    | tors j t _ => exact htors_conv j t _
  · intro idx; cases idx with
    | ab j fg =>
      dsimp only [genNumFn]
      exact analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlev_an j ω (fg ω)
    | abInv j =>
      dsimp only [genNumFn]
      exact fun z₀ hz₀ ↦ (analyticOnNhd_finset_prod Finset.univ (fun ω _ ↦ hlev_an j ω ((ch.uab j).s₀ ω)) z₀ hz₀).pow _
    | tors j t s => exact htors_an j t s
  · intro idx; cases idx with
    | ab j _ =>
      dsimp only [genDenFn]
      exact analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlev_an j ω ((ch.uab j).s₀ ω)
    | abInv j =>
      dsimp only [genDenFn]
      have hD_an : AnalyticOnNhd ℂ (fun z ↦ ∏ ω, levFn j ω ((ch.uab j).s₀ ω) (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
        analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlev_an j ω ((ch.uab j).s₀ ω)
      have hN_an (fg : OrbitΩ M (orbitClass 𝔫 c₀ j.2) → OrbitT M (orbitClass 𝔫 c₀ j.2)) :
          AnalyticOnNhd ℂ (fun z ↦ ∏ ω, levFn j ω (fg ω) (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
        analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlev_an j ω (fg ω)
      exact analyticOnNhd_homogEval' M.ιO (ch.uab j).P_r.totalDegree hD_an hN_an (ch.uab j).P_r
    | tors j t _ => exact htors_an j t (ch.tors j t).s₀
  · intro idx τ hlands
    have h1 : LandsIn (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫
        (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom) ch.W_K1 := by
      rwa [show (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ from by rw [map_one]; rfl, Category.comp_id]
    have hfib_e12 (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := e12Shift_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (cp.hm_shift k) ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ)
    have hc := orbitK1Gen_eval_core M 𝔫 c₀ ch hMWg_ne 1 τ h1 γ' (fun k ↦ (cp.hγ'_pu k).1) cp.hγ'_00
      (fun k ↦ by simpa only [γ', gl2_mul_smul] using hfib_e12 k) idx
    cases idx with
    | ab j fg => exact hc
    | abInv j => exact hc
    | tors j t s =>
      simpa only [map_one, muTorsAct_eq_of_sub_mem (crtRep_one_sub_mem p 𝔫) t, muTorsAct_one] using hc
  · intro hpr_dvd σ idx
    obtain ⟨σ_ℂ, c_σ, d_σ, q₀, hσ_ℂ, hc1, hd1, hcop, hcd, hζ_σ, hDc, hDd, hchar⟩ :=
      exists_bigCycGal_params M 𝔫 cp.D cp.hD_div σ
    let a_σ := orbitCycChar M 𝔫 (restrictBigCycGal M 𝔫 cp.D cp.hD_div σ)
    have hMWg_fix : σ_ℂ.toRingHom ((cp.M_W : ℂ) ^ Fintype.card (InfinitePlace F)) = MWg := by
      dsimp only [MWg]; rw [map_pow, map_natCast]
    have hlev_gal (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω) (s) : TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
        (TateCuspData.mapFormalQSeries σ.toRingHom (levS k ω s)) =
        FormalQSeries.constHom MWg * bruhatLevelThetaQSeries
          (galShiftedMat_mem_GL2Plus (cp.hγ'_pu k).1 (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd)
          (galShiftedMat_00_ne_zero (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd) (P.t _) (M.e _) (M.he _).2.1 1 (M.r _) cp.M_W
          one_ne_zero (rmLevelU0 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω)
          (rmLevelU1 (P.t _) (M.e _) (M.r _ ^ M.i _ * (M.r _ * M.r _ * 1)) ω) s
          (galShiftedMat_hMs (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd (cp.hMs k)) := by
      rw [mapFormalQSeries_comp, ← hσ_ℂ, ← mapFormalQSeries_comp, hlev_map k ω s,
        map_mul, mapFormalQSeries_constHom, hMWg_fix]
      congr 1
      exact bruhatLevelThetaQSeries_gal_shift_levelLift cp.hD_pos cp.hD_even hc1 hζ_σ hcop hcd
        (cp.hγ'_pu k).1 (cp.hγ'_00 k) (P.t _) (M.he _) odd_one (M.hr _) cp.hMW cp.hMW_D cp.hM0W_D
        (cp.hMN1_D k) (((M.hM_dvd_lev _).trans (dvd_mul_right _ _)).trans hDc) ω s (cp.hMs k) (cp.hDt k)
        (cp.hlev_hb k ω s) (cp.hlev_ha k ω s) (cp.hc1 k d_σ) (cp.hlev_hc_cross k d_σ ω s) (cp.hlev_hD_quad k ω s)
    have htors_gal (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t) (s) : TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
        (TateCuspData.mapFormalQSeries σ.toRingHom (torsS k t s)) =
        FormalQSeries.constHom MWg * bruhatLevelThetaQSeries
          (galShiftedMat_mem_GL2Plus (cp.hγ'_pu k).1 (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd)
          (galShiftedMat_00_ne_zero (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd) (P.t _) (M.e _) (M.he _).2.1 1 (M.r _) cp.M_W
          one_ne_zero 0 (muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ)) t)) s
          (galShiftedMat_hMs (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd (cp.hMs k)) := by
      rw [mapFormalQSeries_comp, ← hσ_ℂ, ← mapFormalQSeries_comp, htors_map k t s,
        map_mul, mapFormalQSeries_constHom, hMWg_fix]
      congr 1
      exact bruhatLevelThetaQSeries_gal_shift_muTors cp.hD_pos cp.hD_even hc1 hζ_σ hcop hcd
        (cp.hγ'_pu k).1 (cp.hγ'_00 k) P p 𝔫 (orbitClass 𝔫 c₀ k.2) (M.he _) (M.hr _) cp.hMW cp.hMW_D cp.hM0W_D
        (cp.hMT_D k) (((M.hM_dvd_base _).trans (dvd_mul_right _ _)).trans hDc) a_σ
        (cSigma_sub_crtRep_mem p 𝔫 hc1 (hpr_dvd.trans hDc) hchar) t s (cp.hMs k) (cp.hDt k)
        (cp.htors_hb k t s) (cp.htors_ha k s) (cp.hc1 k d_σ) (cp.htors_hc_cross k d_σ _ s) (cp.htors_hD_quad k t s)
    let γ_σ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := galShiftedMat (γ' k) (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd
    have hγσ_pos (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : γ_σ k ∈ GL2Plus F := galShiftedMat_mem_GL2Plus (cp.hγ'_pu k).1 (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd
    have hγσ_00 (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : ((γ_σ k : Matrix (Fin 2) (Fin 2) F) 0 0) ≠ 0 := galShiftedMat_00_ne_zero (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd
    have hγσ_rat (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : ((γ_σ k : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ_σ k : Matrix (Fin 2) (Fin 2) F) 0 0) =
        (d_σ : F) * (((γ' k : Matrix (Fin 2) (Fin 2) F) 1 0) / ((γ' k : Matrix (Fin 2) (Fin 2) F) 0 0)) := by
      dsimp only [γ_σ]; rw [galShiftedMat_coe]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_assoc]
    let fLevσ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ k.2))
        (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
      let c_k := orbitClass 𝔫 c₀ k.2;
      let u₀ := rmLevelU0 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω;
      let u₁ := rmLevelU1 (P.t c_k) (M.e c_k) (M.r c_k ^ M.i c_k * (M.r c_k * M.r c_k * 1)) ω;
      MWg * ((bruhatAutomorphy (hγσ_pos k) (hγσ_00 k) τ)⁻¹ *
        rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1) u₀ u₁ (γ_σ k • τ) *
        rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ_σ k • τ) s (rmPeriodMap (γ_σ k • τ) ![u₀, u₁]))
    let fTorsσ (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ k.2))
        (s : OrbitT M (orbitClass 𝔫 c₀ k.2)) (τ : HilbertHalfSpace F) : ℂ :=
      let c_k := orbitClass 𝔫 c₀ k.2;
      let t' := muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 a_σ)) t;
      MWg * ((bruhatAutomorphy (hγσ_pos k) (hγσ_00 k) τ)⁻¹ *
        rmShiftScaleFactor (M.e c_k) (M.r c_k * M.r c_k * 1) 0 (muTorsRep t') (γ_σ k • τ) *
        rmLevelThetaCoord (P.t c_k) (M.e c_k) 1 (M.r c_k) (γ_σ k • τ) s (rmPeriodMap (γ_σ k • τ) ![0, muTorsRep t']))
    have hlevσ_conv (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ω s : IsConvergentQSeries
        (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
          (TateCuspData.mapFormalQSeries σ.toRingHom (levS k ω s))) (fLevσ k ω s) := by
      rw [hlev_gal k ω s]; refine hasSum_formalQSeries_mul (isConvergentQSeries_constHom MWg) ?_
      exact isConvergentQSeries_bruhatLevelThetaQSeries (hγσ_pos k) (hγσ_00 k) (P.t _) (M.he _) odd_one (M.hr _)
        cp.hM0 cp.hMW _ _ s (galShiftedMat_hMs (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd (cp.hMs k)) (cp.hm_le k)
        (cp.hlev_hb k ω s) (by rw [hγσ_rat k]; exact cp.hc1 k d_σ)
        (fun r₀ ↦ by rw [hγσ_rat k]; exact cp.hlev_hc_cross k d_σ ω s r₀) (cp.hlev_ha k ω s)
    have htorsσ_conv (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) t s : IsConvergentQSeries
        (TateCuspData.mapFormalQSeries (bigCycToComplex M 𝔫 cp.D cp.hD_div)
          (TateCuspData.mapFormalQSeries σ.toRingHom (torsS k t s))) (fTorsσ k t s) := by
      rw [htors_gal k t s]; refine hasSum_formalQSeries_mul (isConvergentQSeries_constHom MWg) ?_
      exact isConvergentQSeries_bruhatLevelThetaQSeries (hγσ_pos k) (hγσ_00 k) (P.t _) (M.he _) odd_one (M.hr _)
        cp.hM0 cp.hMW 0 _ s (galShiftedMat_hMs (cp.hγ'_00 k) cp.D c_σ d_σ q₀ hcd (cp.hMs k)) (cp.hm_le k)
        (cp.htors_hb k _ s) (by rw [hγσ_rat k]; exact cp.hc1 k d_σ)
        (fun r₀ ↦ by rw [hγσ_rat k]; exact cp.htors_hc_cross k d_σ _ s r₀) (cp.htors_ha k s)
    have hlevσ_an (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) ω s : AnalyticOnNhd ℂ (fun z ↦ fLevσ k ω s (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ analyticAt_const.mul (analyticAt_bruhatLevelThetaFn (hγσ_pos k) (hγσ_00 k) (P.t _) (M.he _) _ _ _ s hz₀)
    have htorsσ_an (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) t s : AnalyticOnNhd ℂ (fun z ↦ fTorsσ k t s (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
      fun z₀ hz₀ ↦ analyticAt_const.mul (analyticAt_bruhatLevelThetaFn (hγσ_pos k) (hγσ_00 k) (P.t _) (M.he _) _ _ _ s hz₀)
    have hfib_σ (τ : HilbertHalfSpace F) (k : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := by
      have h1 := deltaGal_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (cp.hγ'_pu k) (cp.hγ'_00 k) cp.hD_even hcop
        hc1 hd1 hcd ((orbitMOdd_dvd_orbitDGlob M _).trans hDc) ((orbitMOdd_dvd_orbitDGlob M _).trans hDd)
        (cp.hModd_D k) (hpr_dvd.trans hDc) (hpr_dvd.trans hDd) (cp.hD_clear k) τ
      have h2 := e12Shift_fiber_invariance M 𝔫 (orbitClass 𝔫 c₀ k.2) (cp.hm_shift k) ((orbitElem M 𝔫 c₀ k.1 k.2 * g) • τ)
      rw [← gl2_mul_smul] at h2
      exact And.intro (h1.1.trans h2.1) (fun t ↦ (h1.2 t).trans (h2.2 t))
    cases idx with
    | ab j fg =>
      refine ⟨fun τ ↦ ∏ ω, fLevσ j ω (fg ω) τ, fun τ ↦ ∏ ω, fLevσ j ω ((ch.uab j).s₀ ω) τ, ?_, ?_, ?_, ?_, fun τ hl ↦ ?_⟩
      · dsimp only [genNum]; rw [map_prod, map_prod]
        exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlevσ_conv j ω (fg ω)
      · dsimp only [genDen]; rw [map_prod, map_prod]
        exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlevσ_conv j ω _
      · exact analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlevσ_an j ω (fg ω)
      · exact analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlevσ_an j ω _
      · exact orbitK1Gen_eval_core M 𝔫 c₀ ch hMWg_ne a_σ τ hl γ_σ hγσ_pos hγσ_00 (hfib_σ τ) (.ab j fg)
    | abInv j =>
      refine ⟨fun τ ↦ (∏ ω, fLevσ j ω ((ch.uab j).s₀ ω) τ) ^ (ch.uab j).P_r.totalDegree,
        fun τ ↦ homogEval M.ιO (ch.uab j).P_r.totalDegree (∏ ω, fLevσ j ω ((ch.uab j).s₀ ω) τ)
          (fun fg ↦ ∏ ω, fLevσ j ω (fg ω) τ) (ch.uab j).P_r, ?_, ?_, ?_, ?_, fun τ hl ↦ ?_⟩
      · dsimp only [genNum]; rw [map_pow, map_pow, map_prod, map_prod]
        exact isConvergentQSeries_pow (isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlevσ_conv j ω _) _
      · dsimp only [genDen]
        rw [map_homogEval, map_homogEval, map_prod, map_prod]
        have hcomp : (TateCuspData.mapFormalQSeries (M := cp.M_big) (bigCycToComplex M 𝔫 cp.D cp.hD_div)).comp
            ((TateCuspData.mapFormalQSeries σ.toRingHom).comp oGlobF) = FormalQSeries.constHom.comp M.ιO := by
          ext o ν
          change bigCycToComplex M 𝔫 cp.D cp.hD_div (σ (if ν = PosSupport.zero _ then oGlobToBigCyc M 𝔫 cp.D cp.hD_div o else 0)) =
            if ν = PosSupport.zero _ then M.ιO o else 0
          split_ifs
          · have hfix : σ (oGlobToBigCyc M 𝔫 cp.D cp.hD_div o) = oGlobToBigCyc M 𝔫 cp.D cp.hD_div o :=
              σ.commutes (algebraMap M.OGlob M.KGlob o)
            rw [hfix]; exact RingHom.congr_fun (bigCycToComplex_comp_oGlobToBigCyc M 𝔫 cp.D cp.hD_div) o
          · rw [map_zero, map_zero]
        rw [hcomp]
        exact isConvergentQSeries_homogEval M.ιO _ (isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlevσ_conv j ω _)
          (fun fg ↦ by rw [map_prod, map_prod]; exact isConvergentQSeries_finset_prod Finset.univ fun ω _ ↦ hlevσ_conv j ω (fg ω)) _
      · exact fun z₀ hz₀ ↦ (analyticOnNhd_finset_prod Finset.univ (fun ω _ ↦ hlevσ_an j ω ((ch.uab j).s₀ ω)) z₀ hz₀).pow _
      · have hD_an : AnalyticOnNhd ℂ (fun z ↦ ∏ ω, fLevσ j ω ((ch.uab j).s₀ ω) (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
          analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlevσ_an j ω ((ch.uab j).s₀ ω)
        have hN_an (fg : OrbitΩ M (orbitClass 𝔫 c₀ j.2) → OrbitT M (orbitClass 𝔫 c₀ j.2)) :
            AnalyticOnNhd ℂ (fun z ↦ ∏ ω, fLevσ j ω (fg ω) (fun w ↦ UpperHalfPlane.ofComplex (z w))) (halfSpaceSet F) :=
          analyticOnNhd_finset_prod Finset.univ fun ω _ ↦ hlevσ_an j ω (fg ω)
        exact analyticOnNhd_homogEval' M.ιO (ch.uab j).P_r.totalDegree hD_an hN_an (ch.uab j).P_r
      · exact orbitK1Gen_eval_core M 𝔫 c₀ ch hMWg_ne a_σ τ hl γ_σ hγσ_pos hγσ_00 (hfib_σ τ) (.abInv j)
    | tors j t s =>
      refine ⟨fTorsσ j t s, fTorsσ j t (ch.tors j t).s₀, htorsσ_conv j t s, htorsσ_conv j t _,
        htorsσ_an j t s, htorsσ_an j t _, fun τ hl ↦ orbitK1Gen_eval_core M 𝔫 c₀ ch hMWg_ne a_σ τ hl γ_σ hγσ_pos hγσ_00 (hfib_σ τ) (.tors j t s)⟩

end GenBuild

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
