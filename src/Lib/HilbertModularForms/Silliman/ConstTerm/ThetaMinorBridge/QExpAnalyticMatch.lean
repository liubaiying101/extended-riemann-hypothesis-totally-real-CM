module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.YOrbUnrQExp
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge.CuspTubeMatch
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.OrbitK1QExpHelpers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lift
import Mathlib.Tactic.LinearCombination

/-!
# General-Cusp `q`-Expansion and `orbitK1Scheme` Analytic Matching

1. `exists_hol_detector_W_K1`: global nonzero holomorphic detector on `halfSpaceSet F` for
   `LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1`.
2. `exists_cleared_denom_qExp_of_augLevel`: general-`g` cleared-denominator convergent `q`-series
   representation of `td.qExpO (kAugToTwistedField M 𝔫 c₀ j f)`.
3. `yOrbUnrQExpO_toMinCompact_mapFrac`: transports `yOrbUnrQExpO` on `yOrbμToMinCompact` to `ℂ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsDedekindDomain IsLocalRing Limits
  NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge

section K1DetectorAndMatch

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

/-- Global nonzero holomorphic detector on `halfSpaceSet F` for
`LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1`. -/
theorem exists_hol_detector_W_K1 {M : S7CommonGlobalModels P p m_aux hpm} {𝔫 : (Ideal (𝓞 F))⁰}
    {c₀ : NarrowClassGroup F} (ch : OrbitK1ChartData M 𝔫 c₀)
    {g : GL (Fin 2) F} (hg : g ∈ GL2Plus F) :
    ∃ (H : (InfinitePlace F → ℂ) → ℂ) (z₀ : InfinitePlace F → ℂ),
      z₀ ∈ halfSpaceSet F ∧ H z₀ ≠ 0 ∧ AnalyticOnNhd ℂ H (halfSpaceSet F) ∧
      ∀ τ : HilbertHalfSpace F,
        H (fun w ↦ (τ w : ℂ)) ≠ 0 ↔
          LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 := by
  classical
  let : Fintype (OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) := Fintype.ofFinite _
  let toH (z : InfinitePlace F → ℂ) : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (z w)
  let γ (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) : GL (Fin 2) F := orbitElem M 𝔫 c₀ j.1 j.2 * g
  have hγ (j) : γ j ∈ GL2Plus F := mul_mem (orbitElem_mem_GL2Plus M 𝔫 c₀ j.1 j.2) hg
  let fScaled (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (v : Fin 2 → F)
      (s : OrbitT M (orbitClass 𝔫 c₀ j.2)) (z : InfinitePlace F → ℂ) : ℂ :=
    let c_j := orbitClass 𝔫 c₀ j.2
    let τ' := γ j • toH z
    (rmGaussFactor (M.e c_j) (M.r c_j * M.r c_j * 1) τ' (rmPeriodMap τ' v))⁻¹ *
      rmLevelThetaCoord (P.t c_j) (M.e c_j) 1 (M.r c_j) τ' s (rmPeriodMap τ' v)
  have hfScaled_an (j) (v : Fin 2 → F) (s) : AnalyticOnNhd ℂ (fScaled j v s) (halfSpaceSet F) := by
    intro z hz
    let c_j := orbitClass 𝔫 c₀ j.2
    let mob (x : InfinitePlace F → ℂ) (w : InfinitePlace F) : ℂ := ((γ j • toH x) w : ℂ)
    have hmob : AnalyticAt ℂ mob z := analyticAt_gl2Plus_mobius (hγ j) hz
    have hmob_mem : mob z ∈ halfSpaceSet F := fun w ↦ ((γ j • toH z) w).im_pos
    refine ((rmLevelThetaCoord_scaled_analyticAt_tau (P.t c_j) (M.he c_j) one_ne_zero s v
      hmob_mem).comp hmob).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    have hof : toH (mob x) = γ j • toH x :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos ((γ j • toH x) w).im_pos
    simp only [Function.comp_apply, fScaled, c_j, toH] at hof ⊢; rw [hof]
  let vLev (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (ω : OrbitΩ M (orbitClass 𝔫 c₀ j.2)) : Fin 2 → F :=
    let c_j := orbitClass 𝔫 c₀ j.2
    let N₁ := M.r c_j ^ M.i c_j * (M.r c_j * M.r c_j * 1)
    ![rmLevelU0 (P.t c_j) (M.e c_j) N₁ ω, rmLevelU1 (P.t c_j) (M.e c_j) N₁ ω]
  let fProd (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫)
      (fg : OrbitΩ M (orbitClass 𝔫 c₀ j.2) → OrbitT M (orbitClass 𝔫 c₀ j.2))
      (τ : HilbertHalfSpace F) : ℂ :=
    ∏ ω : OrbitΩ M (orbitClass 𝔫 c₀ j.2), fScaled j (vLev j ω) (fg ω) (fun w ↦ (τ w : ℂ))
  have hfProd_an (j) (fg) : AnalyticOnNhd ℂ (fun z ↦ fProd j fg (toH z)) (halfSpaceSet F) := by
    intro z hz
    refine (Finset.analyticAt_prod Finset.univ fun ω _ ↦ hfScaled_an j (vLev j ω) (fg ω) z hz).congr ?_
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hz] with x hx
    have hcoe : (fun w ↦ (toH x w : ℂ)) = x :=
      funext fun w ↦ congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hx w))
    simp only [fProd, Finset.prod_apply, hcoe]
  let vTors (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2)) : Fin 2 → F :=
    ![0, muTorsRep (muTorsAct (crtRep p 𝔫 (zmodUnitToQuot p 𝔫 1)) t)]
  let Hfac (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) (z : InfinitePlace F → ℂ) : ℂ :=
    fProd j (ch.uab j).s₀ (toH z) *
      homogEval M.ιO (ch.uab j).P_r.totalDegree (fProd j (ch.uab j).s₀ (toH z))
        (fun fg ↦ fProd j fg (toH z)) (ch.uab j).P_r *
      ∏ t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2), fScaled j (vTors j t) (ch.tors j t).s₀ z
  let H (z : InfinitePlace F → ℂ) : ℂ := ∏ j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫, Hfac j z
  have hH_an : AnalyticOnNhd ℂ H (halfSpaceSet F) := fun z hz ↦ by
    refine (Finset.analyticAt_prod (f := Hfac) Finset.univ fun j _ ↦ ?_).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [H, Finset.prod_apply])
    have h1 := hfProd_an j (ch.uab j).s₀ z hz
    have h2 := analyticOnNhd_homogEval M.ιO (ch.uab j).P_r.totalDegree
      (hfProd_an j (ch.uab j).s₀) (hfProd_an j) (ch.uab j).P_r z hz
    have h3 : AnalyticAt ℂ (fun x ↦
        ∏ t : MuTorsIdx P 𝔫 (orbitClass 𝔫 c₀ j.2), fScaled j (vTors j t) (ch.tors j t).s₀ x) z :=
      (Finset.analyticAt_prod Finset.univ fun t _ ↦
        hfScaled_an j (vTors j t) (ch.tors j t).s₀ z hz).congr
        (Filter.Eventually.of_forall fun _ ↦ by simp [Finset.prod_apply])
    exact (h1.mul h2).mul h3
  have hH_iff (τ : HilbertHalfSpace F) :
      H (fun w ↦ (τ w : ℂ)) ≠ 0 ↔
        LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ch.W_K1 := by
    have hone : (orbitK1ScaleAct M 𝔫 c₀ 1).asIso.hom = 𝟙 _ := by rw [map_one]; rfl
    have htoH : toH (fun w ↦ (τ w : ℂ)) = τ :=
      funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos
    have hsm (j) : orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ) = γ j • τ := (gl2_mul_smul _ _ _).symm
    have hgf (j) (v) : (rmGaussFactor (M.e (orbitClass 𝔫 c₀ j.2))
        (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) * 1)
        (γ j • τ) (rmPeriodMap (γ j • τ) v))⁻¹ ≠ 0 :=
      inv_ne_zero (Complex.exp_ne_zero _)
    have hD_iff (j) : fProd j (ch.uab j).s₀ τ ≠ 0 ↔
        ∀ ω, rmLevelThetaCoord (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2)) 1
          (M.r (orbitClass 𝔫 c₀ j.2)) (γ j • τ) ((ch.uab j).s₀ ω)
          (rmLevelLift (P.t (orbitClass 𝔫 c₀ j.2)) (M.e (orbitClass 𝔫 c₀ j.2))
            (M.r (orbitClass 𝔫 c₀ j.2) ^ M.i (orbitClass 𝔫 c₀ j.2) *
              (M.r (orbitClass 𝔫 c₀ j.2) * M.r (orbitClass 𝔫 c₀ j.2) * 1)) (γ j • τ) ω) ≠ 0 := by
      simp only [fProd, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, fScaled, htoH,
        ne_eq, mul_eq_zero, hgf, false_or, rmLevelLift, vLev, rmLevelU0, rmLevelU1]
    have hrat (j) (fg) : fProd j fg τ / fProd j (ch.uab j).s₀ τ =
        orbitAbRatio M (orbitClass 𝔫 c₀ j.2) (ch.uab j).s₀ (γ j • τ) fg := by
      dsimp only [fProd, orbitAbRatio]
      rw [← div_eq_mul_inv, ← Finset.prod_div_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun ω _ ↦ ?_
      dsimp only [fScaled, rmLevelLift, vLev]
      rw [htoH]
      exact mul_div_mul_left _ _ (hgf j (vLev j ω))
    rw [← Category.comp_id ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left, ← hone,
      ch.hW_K1_iff_scale 1 (g • τ)]
    simp only [H, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const, Hfac, htoH,
      ne_eq, mul_eq_zero, not_or, hsm, (ch.uab _).hW_Uab_iff, fScaled, hgf, false_or, vTors]
    constructor
    · intro hall
      refine ⟨fun j ↦ ?_, fun j t ↦ (hall j).2 t⟩
      obtain ⟨⟨hD, hP⟩, -⟩ := hall j
      have hP' : fProd j (ch.uab j).s₀ τ ^ (ch.uab j).P_r.totalDegree *
          MvPolynomial.eval₂ M.ιO
            (fun fg ↦ fProd j fg τ / fProd j (ch.uab j).s₀ τ) (ch.uab j).P_r ≠ 0 := by
        rwa [← homogEval_eq_pow_mul_eval₂ M.ιO hD _ le_rfl]
      simp_rw [hrat j] at hP'
      exact ⟨(hD_iff j).mp hD, right_ne_zero_of_mul hP'⟩
    · rintro ⟨huab, htors⟩ j
      have hD : fProd j (ch.uab j).s₀ τ ≠ 0 := (hD_iff j).mpr (huab j).1
      refine ⟨⟨hD, ?_⟩, htors j⟩
      rw [homogEval_eq_pow_mul_eval₂ M.ιO hD _ le_rfl]
      simp_rw [hrat j]
      exact mul_ne_zero (pow_ne_zero _ hD) (huab j).2
  let τ₀ : HilbertHalfSpace F := g⁻¹ • ch.τ₀
  have hgτ₀ : g • τ₀ = ch.τ₀ := by dsimp only [τ₀]; rw [← gl2_mul_smul, mul_inv_cancel, one_smul]
  exact ⟨H, fun w ↦ (τ₀ w : ℂ), fun w ↦ (τ₀ w).im_pos,
    (hH_iff τ₀).mpr (hgτ₀.symm ▸ ch.hW_K1_pt), hH_an, hH_iff⟩

/-- General-`g` cleared-denominator convergent `q`-series representation of
`td.qExpO (kAugToTwistedField M 𝔫 c₀ j f)` for any `f ∈ K(M.C_aug c_j)`. -/
theorem exists_cleared_denom_qExp_of_augLevel {M : S7CommonGlobalModels P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {c₀ : NarrowClassGroup F} {g : GL (Fin 2) F}
    {cp : OrbitCuspParams M 𝔫 c₀ g} (td : OrbitTwistedQExpData M 𝔫 c₀ cp)
    (j : OrbitG0 M 𝔫 c₀ × OrbitQ 𝔫) :
    let c_j := orbitClass 𝔫 c₀ j.2
    letI : IsDomain M.OGlob := M.isDomain_OGlob
    letI : AlgebraicGeometry.IsIntegral (M.C_aug c_j).scheme.left := isIntegral_C_aug_glob M c_j
    letI : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    ∀ f : (M.C_aug c_j).scheme.left.functionField,
      ∃ (N D : FormalQSeries F cp.M_big ℂ) (fN fD : HilbertHalfSpace F → ℂ),
        D ≠ 0 ∧ IsConvergentQSeries N fN ∧ IsConvergentQSeries D fD ∧
        mapFracFormalQSeriesRing cp.M_big M.hιO (td.qExpO (kAugToTwistedField M 𝔫 c₀ j f)) =
          algebraMap _ _ N / algebraMap _ _ D ∧
        ∀ (W_U : (M.C_aug c_j).scheme.left.Opens) [Nonempty W_U]
          (x : Γ((M.C_aug c_j).scheme.left, W_U)),
          ((M.C_aug c_j).scheme.left.germToFunctionField W_U).hom x = f →
          ∀ τ : HilbertHalfSpace F,
            LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left td.qd.ch.W_K1 →
            LandsIn ((M.C_aug c_j).point ((orbitElem M 𝔫 c₀ j.1 j.2 * g) • τ)).left W_U →
            fD τ * ofSection x (.of ℂ)
              ((M.C_aug c_j).point ((orbitElem M 𝔫 c₀ j.1 j.2 * g) • τ)).left = fN τ := by
  classical
  intro c_j
  let : NeZero cp.D := ⟨cp.hD_pos.ne'⟩
  let : IsDomain M.OGlob := M.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (M.C_aug c_j).scheme.left := isIntegral_C_aug_glob M c_j
  let U_K1 := orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  let : AlgebraicGeometry.IsIntegral U_K1 := isIntegral_orbitK1Scheme M 𝔫 c₀ (muLine P 𝔫)
  have : IsDominant (orbitK1MuToAugLevel M 𝔫 c₀ j) := isDominant_orbitK1MuToAugLevel M 𝔫 c₀ j
  let : Algebra M.KGlob U_K1.functionField := kGlobAlgOrbitK1 M 𝔫 c₀ (muLine P 𝔫)
  let : Algebra M.KGlob (OrbitEcyc M 𝔫) := kGlobAlgOrbitEcyc M 𝔫
  let : IsDomain (FormalQSeries F cp.M_big M.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  let : Nonempty td.qd.ch.W_K1 :=
    ⟨⟨((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point td.qd.ch.τ₀).left (closedPoint ℂ),
      td.qd.ch.hW_K1_pt trivial⟩⟩
  let : Algebra Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    (U_K1.germToFunctionField td.qd.ch.W_K1).hom.toAlgebra
  have : IsFractionRing Γ(U_K1, td.qd.ch.W_K1) U_K1.functionField :=
    functionField_isFractionRing_of_isAffineOpen U_K1 td.qd.ch.W_K1 td.qd.ch.hW_K1_aff
  let ιℂ : CyclotomicField cp.D ℚ →+* ℂ := bigCycToComplex M 𝔫 cp.D cp.hD_div
  have hιOD : Function.Injective (oGlobToBigCyc M 𝔫 cp.D cp.hD_div) :=
    (kGlobToBigCyc M 𝔫 cp.D cp.hD_div).injective.comp (IsFractionRing.injective M.OGlob M.KGlob)
  have hcomp_L : (mapFracFormalQSeriesRing cp.M_big ιℂ.injective).comp
      (mapFracFormalQSeriesRing cp.M_big hιOD) = mapFracFormalQSeriesRing cp.M_big M.hιO := by
    rw [mapFracFormalQSeriesRing_comp]; congr 1
    exact bigCycToComplex_comp_oGlobToBigCyc M 𝔫 cp.D cp.hD_div
  intro f
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Γ(U_K1, td.qd.ch.W_K1))
    ((dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)).hom f)
  obtain ⟨N_a, D_a, hDa_ne, -, -, hq_a, fNa, fDa, hNa_c, hDa_c, ha_ev⟩ := td.qd.hqExp_eval_W a
  obtain ⟨N_b, D_b, hDb_ne, -, -, hq_b, fNb, fDb, hNb_c, hDb_c, hb_ev⟩ := td.qd.hqExp_eval_W b
  have hNb_ne : N_b ≠ 0 := fun h0 ↦ by
    have hb_ne : ((U_K1.germToFunctionField td.qd.ch.W_K1).hom b) ≠ 0 :=
      (map_ne_zero_iff _ (U_K1.germToFunctionField_injective _)).mpr (nonZeroDivisors.ne_zero hb)
    exact hb_ne (td.qd.qExp.injective (by rw [hq_b, h0, map_zero, zero_div, map_zero]))
  let QC := FormalQSeries F cp.M_big ℂ
  let FQC := FractionRing QC
  let lift (s : FormalQSeries F cp.M_big (CyclotomicField cp.D ℚ)) : QC :=
    TateCuspData.mapFormalQSeries ιℂ s
  have hDaC : lift D_a ≠ 0 := fun h0 ↦ hDa_ne (mapFormalQSeries_injective ιℂ.injective (h0.trans (map_zero _).symm))
  have hNbC : lift N_b ≠ 0 := fun h0 ↦ hNb_ne (mapFormalQSeries_injective ιℂ.injective (h0.trans (map_zero _).symm))
  have hDbC : lift D_b ≠ 0 := fun h0 ↦ hDb_ne (mapFormalQSeries_injective ιℂ.injective (h0.trans (map_zero _).symm))
  refine ⟨lift N_a * lift D_b, lift D_a * lift N_b,
    fun τ ↦ fNa τ * fDb τ, fun τ ↦ fDa τ * fNb τ,
    mul_ne_zero hDaC hNbC, hasSum_formalQSeries_mul hNa_c hDb_c,
    hasSum_formalQSeries_mul hDa_c hNb_c, ?_, ?_⟩
  · change (U_K1.germToFunctionField td.qd.ch.W_K1).hom a /
      (U_K1.germToFunctionField td.qd.ch.W_K1).hom b = _ at hab
    rw [← RingHom.congr_fun hcomp_L, RingHom.comp_apply,
      td.hqExpO_fromK1 (kAugToTwistedField M 𝔫 c₀ j f) _ rfl,
      ← hab, map_div₀, hq_a, hq_b]
    simp only [map_div₀, mapFracFormalQSeriesRing_algebraMap, map_mul]
    have hDaF : algebraMap QC FQC (lift D_a) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective QC FQC)).mpr hDaC
    have hNbF : algebraMap QC FQC (lift N_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective QC FQC)).mpr hNbC
    have hDbF : algebraMap QC FQC (lift D_b) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective QC FQC)).mpr hDbC
    change (algebraMap QC FQC (lift N_a) / algebraMap QC FQC (lift D_a)) /
        (algebraMap QC FQC (lift N_b) / algebraMap QC FQC (lift D_b)) =
      algebraMap QC FQC (lift N_a) * algebraMap QC FQC (lift D_b) /
        (algebraMap QC FQC (lift D_a) * algebraMap QC FQC (lift N_b))
    field_simp [hDaF, hNbF, hDbF]
  · intro W_U _ x hxf τ hK1 hWU
    dsimp only
    let V : U_K1.Opens := td.qd.ch.W_K1 ⊓ (orbitK1MuToAugLevel M 𝔫 c₀ j ⁻¹ᵁ W_U)
    have hpt_comp :
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left ≫ orbitK1MuToAugLevel M 𝔫 c₀ j =
          ((M.C_aug c_j).point ((orbitElem M 𝔫 c₀ j.1 j.2 * g) • τ)).left := by
      dsimp only [orbitK1MuToAugLevel]
      rw [← Category.assoc, ← Over.comp_left, New.Variety.ReducedClosure.point_comp_proj]
      change (M.X c_j).ηU (orbitElem M 𝔫 c₀ j.1 j.2 • (g • τ)) ≫
        rmAugGraphSection (M.X c_j) (M.C_aug c_j) = _
      rw [← gl2_mul_smul, rmAugGraphSection_comp_ηU]
    have hV_l : LandsIn ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left V := fun pt _ ↦
      ⟨hK1 trivial, by
        show orbitK1MuToAugLevel M 𝔫 c₀ j
          (((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left pt) ∈ W_U
        rw [← Scheme.Hom.comp_apply, hpt_comp]; exact hWU trivial⟩
    have : Nonempty V := ⟨⟨_, hV_l (Set.mem_univ (closedPoint ℂ))⟩⟩
    have hsec_eq : U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op a =
        U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op b *
          (orbitK1MuToAugLevel M 𝔫 c₀ j).appLE W_U V inf_le_right x := by
      apply U_K1.germToFunctionField_injective V; rw [map_mul]
      have hres (s : Γ(U_K1, td.qd.ch.W_K1)) :
          (U_K1.germToFunctionField V).hom (U_K1.presheaf.map (homOfLE inf_le_left).op s) =
            (U_K1.germToFunctionField td.qd.ch.W_K1).hom s :=
        ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE inf_le_left) (genericPoint U_K1)
          (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) s
      have happ : (U_K1.germToFunctionField V).hom
            ((orbitK1MuToAugLevel M 𝔫 c₀ j).appLE W_U V inf_le_right x) =
          (dominantFunctionFieldMap (orbitK1MuToAugLevel M 𝔫 c₀ j)).hom f := by
        rw [← hxf]
        exact (ConcreteCategory.congr_hom (U_K1.presheaf.germ_res (homOfLE inf_le_right)
          (genericPoint U_K1) (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)) _).trans
          (ConcreteCategory.congr_hom (germToFunctionField_comp_dominantFunctionFieldMap _ W_U).symm x)
      change (U_K1.germToFunctionField td.qd.ch.W_K1).hom a /
        (U_K1.germToFunctionField td.qd.ch.W_K1).hom b = _ at hab
      rw [hres, hres, happ, ← hab]
      exact (mul_div_cancel₀ _ ((map_ne_zero_iff _ (U_K1.germToFunctionField_injective _)).mpr
        (nonZeroDivisors.ne_zero hb))).symm
    have hres_ev (s : Γ(U_K1, td.qd.ch.W_K1)) :
        ofSection (U_K1.presheaf.map (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op s)
            (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
          ofSection s (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left :=
      ofSection_map (i := (homOfLE (show V ≤ td.qd.ch.W_K1 from inf_le_left)).op) (s := s) hV_l
    have hmul_ev : ofSection a (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left =
        ofSection b (.of ℂ) ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left *
          ofSection x (.of ℂ) ((M.C_aug c_j).point ((orbitElem M 𝔫 c₀ j.1 j.2 * g) • τ)).left := by
      have h1' := congrArg (evalAtComplexPoint
        ((orbitK1Closure M 𝔫 c₀ (muLine P 𝔫)).point (g • τ)).left hV_l) hsec_eq
      rw [map_mul] at h1'
      change ofSection (U_K1.presheaf.map (homOfLE inf_le_left).op a) (.of ℂ) _ =
        ofSection (U_K1.presheaf.map (homOfLE inf_le_left).op b) (.of ℂ) _ *
          ofSection ((orbitK1MuToAugLevel M 𝔫 c₀ j).appLE W_U V inf_le_right x) (.of ℂ) _ at h1'
      rw [hres_ev a, hres_ev b, ofSection_appLE _ inf_le_right x hV_l, hpt_comp] at h1'
      exact h1'
    rw [(ha_ev τ hK1).2, (hb_ev τ hK1).2]
    linear_combination -(fDa τ * fDb τ) * hmul_ev

/-- Maps `yOrbUnrQExpO` on sections pulled back along `yOrbUnrToGlobal ≫ yOrbμToMinCompact j`
to `mapFrac U.G.hιO (td.qExpO (kAugToTwistedField j (ψ_Y_to_C_aug y)))`. -/
theorem yOrbUnrQExpO_toMinCompact_mapFrac {U : S7CommonUnramifiedSetup P p m_aux hpm}
    {𝔫 : (Ideal (𝓞 F))⁰} {o : OrbitIndex 𝔫} {g : GL (Fin 2) F}
    {cp : OrbitCuspParams U.G 𝔫 (orbitBaseClass 𝔫 o) g}
    (td : OrbitTwistedQExpData U.G 𝔫 (orbitBaseClass 𝔫 o) cp)
    (j : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO) :
    let c₀ := orbitBaseClass 𝔫 o
    let c_j := orbitClass 𝔫 c₀ j.2
    letI : IsDomain U.G.OGlob := U.G.isDomain_OGlob
    letI := isIntegral_yOrbUnr U 𝔫 o
    letI := isIntegral_yOrbμ U.G 𝔫 c₀
    letI := isIntegral_Y_glob U.G c_j
    letI := isIntegral_C_aug_glob U.G c_j
    letI := isDominant_yOrbUnrToGlobal U 𝔫 o
    letI := isDominant_yOrbμToMinCompact U.G 𝔫 c₀ j
    letI : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
    letI : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
    ∀ y : (U.G.Y c_j).functionField,
      mapFracFormalQSeriesRing cp.M_big (oUnr_hom_injective U φO)
          (yOrbUnrQExpO U 𝔫 o td ((dominantFunctionFieldMap (yOrbUnrToGlobal U 𝔫 o)).hom
            ((dominantFunctionFieldMap (yOrbμToMinCompact U.G 𝔫 c₀ j)).hom y))) =
        mapFracFormalQSeriesRing cp.M_big U.G.hιO
          (td.qExpO (kAugToTwistedField U.G 𝔫 c₀ j ((ψ_Y_to_C_aug U.G c_j).hom y))) := by
  intro c₀ c_j
  let : IsDomain U.G.OGlob := U.G.isDomain_OGlob
  let : AlgebraicGeometry.IsIntegral (yOrbUnr U 𝔫 o) := isIntegral_yOrbUnr U 𝔫 o
  let : AlgebraicGeometry.IsIntegral (yOrbμ U.G 𝔫 c₀) := isIntegral_yOrbμ U.G 𝔫 c₀
  let : AlgebraicGeometry.IsIntegral (U.G.Y c_j) := isIntegral_Y_glob U.G c_j
  let : AlgebraicGeometry.IsIntegral (U.G.C_aug c_j).scheme.left := isIntegral_C_aug_glob U.G c_j
  have : IsDominant (yOrbUnrToGlobal U 𝔫 o) := isDominant_yOrbUnrToGlobal U 𝔫 o
  have : IsDominant (yOrbμToMinCompact U.G 𝔫 c₀ j) := isDominant_yOrbμToMinCompact U.G 𝔫 c₀ j
  let : IsDomain (FormalQSeries F cp.M_big U.G.OGlob) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big U.S.OUnr) := isDomain_formalQSeries
  let : IsDomain (FormalQSeries F cp.M_big ℂ) := isDomain_formalQSeries
  intro y
  rw [yOrbUnrQExpO_toGlobal, yOrbμFunctionFieldEquiv_comp_toMinCompact]
  have hc : (mapFracFormalQSeriesRing cp.M_big (oUnr_hom_injective U φO)).comp
      (mapFracFormalQSeriesRing cp.M_big U.S.toUnr_injective) =
      mapFracFormalQSeriesRing cp.M_big U.G.hιO := by
    rw [mapFracFormalQSeriesRing_comp]; congr 1
  exact RingHom.congr_fun hc _

end K1DetectorAndMatch

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorBridge
