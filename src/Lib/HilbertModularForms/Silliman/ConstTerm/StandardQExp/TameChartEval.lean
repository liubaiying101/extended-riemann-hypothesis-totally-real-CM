module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.FormalQSeriesFracHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartGeom
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameChartGlobRel
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.CanonYTameUnrQExp
import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp.TateAnalyticInstantiations
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.SplitIfs

/-!
# Standard-`∞` Tame Chart Cleared-Denominator Evaluation (`TameChartEval`)

Proves `tameChart_cleared_denom_eval` on `Γ(Y_tame_unr U c, D_Z.W)` for any `φO` extending `U.G.ιO`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter IsLocalRing Limits NumberField Over
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.Engine.BaseChange
  Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
  Lib.HilbertModularForms.Geometry.Engine.GAGA Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  New New.LineBundle New.PointFn
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section TameChartClearedDenom

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

private lemma landsIn_C0_zero (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (τ : HilbertHalfSpace F) (hθ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0 ≠ 0) :
    New.LandsIn ((U.G.C0_aug c).point τ).left ((rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)) := by
  have hcoords : (rmAugC0Bundle (U.G.C0_aug c)).IsHomogeneousCoords ((U.G.C0_aug c).point τ).left
      (rmAugNullCoords (P.t c) (U.G.e c) 1 (U.G.r c) τ) := by
    dsimp only [rmAugC0Bundle]
    rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, (U.G.C0_aug c).point_comp_proj]
    exact rmAugNullCoordPoint_isHomogeneousCoords (P.t c) (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) U.G.ιO τ
  exact (hcoords.landsIn_iff_isUnit (Sum.inl 0)).mpr (pow_ne_zero _ hθ).isUnit

/-- The Segre chart open `W_seg` on `(tameGlobalSetupOfSetup U c).C_aug` for `canonYTamePkgCuspData`. -/
def tameChartSegreOpen (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    (tameGlobalSetupOfSetup U c).C_aug.scheme.left.Opens :=
  letI : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  (rmAugLevelSegreBundle (tameGlobalSetupOfSetup U c).C_aug).opens
    (canonYTamePkgCuspData U hg c).dQ.b₀

/-- The `O'`-integral formal `q`-series on `M_tor` attached to `s ∈ Γ(Y_tame_unr U c, D_Z.W)`. -/
def tameChartQSeries (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W) →+*
      FormalQSeries F (rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c))
        U.S.OUnr :=
  letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  { toFun := fun s ↦ ((canonYTameUnrChart U hg c).φ s).1.1
    map_one' := by simp; rfl
    map_mul' := fun a b ↦ by simp; rfl
    map_zero' := by simp; rfl
    map_add' := fun a b ↦ by simp; rfl }

/-- Cleared-denominator complex evaluation predicate on `s ∈ Γ(Y_tame_unr U c, D_Z.W)`. -/
def TameChartClearedDenomPred (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (B : BirationalFiniteToAbelianData U c)
    (s : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W)) : Prop :=
  let M_tor := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  ∃ N_s D_s : FormalQSeries F M_tor ℂ, D_s ≠ 0 ∧
    D_s * TateCuspData.mapFormalQSeries φO (tameChartQSeries U hg c s) = N_s ∧
    ∃ fN fD : HilbertHalfSpace F → ℂ,
      IsConvergentQSeries N_s fN ∧ IsConvergentQSeries D_s fD ∧
      ∀ (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0),
        rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0 ≠ 0 →
        New.LandsIn ((tameGlobalSetupOfSetup U c).C_aug.point τ).left
          (tameChartSegreOpen U hg c) →
        fD τ * PointFn.ofSection s (.of ℂ)
          (liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToYTame U c) = fN τ

private lemma cleared_denom_of_tameWGlob (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (B : BirationalFiniteToAbelianData U c) (x : Γ(U.G.Y c, tameWGlob U c)) :
    letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
    TameChartClearedDenomPred U hg c φO hφO B
      ((prY_tame_unr U c).appLE (tameWGlob U c) (canonYTameUnrChart U hg c).W
        (canonYTameUnrChart_W_eq U hg c).le x) := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsAdicComplete (maximalIdeal (tameLocalSetupOfSetup U c).OUnr)
      (tameLocalSetupOfSetup U c).OUnr := (tameLocalSetupOfSetup U c).isAdicComplete_oUnr
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ : TauCeti.Ring.IsUniversallyJapanese U.G.OGlob := U.G.isUniversallyJapanese_OGlob
  let _ : IsDomain (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isDomain_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : IsNoetherianRing (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    BaseChange.isNoetherianRing_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let _ : TauCeti.Ring.IsUniversallyJapanese (OGlob (tameMT U c) U.G.M_glob m_aux) :=
    isUniversallyJapanese_cycAway (U.G.M_glob * m_aux) (tameD U c)
  let Gc := tameGlobalSetupOfSetup U c; let cd := canonYTamePkgCuspData U hg c
  let iso := canonYTameGlobalIso U c; let D_Z := canonYTameUnrChart U hg c
  let M_tor := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let x_unr : Γ(Y_tame_unr U c, D_Z.W) :=
    (prY_tame_unr U c).appLE (tameWGlob U c) D_Z.W (canonYTameUnrChart_W_eq U hg c).le x
  have _ : AlgebraicGeometry.IsIntegral (Y_tame_unr U c) := isIntegral_Y_tame_unr U c
  have _ : IrreducibleSpace (Y_tame_unr U c) :=
    @AlgebraicGeometry.irreducibleSpace_of_isIntegral _ (isIntegral_Y_tame_unr U c)
  have _ : IsLocallyNoetherian (Y_tame_unr U c) :=
    have := isProper_sY_tame_unr U c; LocallyOfFiniteType.isLocallyNoetherian (sY_tame_unr U c)
  have _ : AlgebraicGeometry.IsIntegral (U.G.Y c) := isIntegral_Y_glob U.G c
  have _ : IsDominant (prY_tame_unr U c) := isDominant_prY_tame_unr U c
  have _ : AlgebraicGeometry.IsIntegral Gc.C_aug.scheme.left := isIntegral_rmAugLevelClosure Gc.X Gc.C_aug
  have _ : AlgebraicGeometry.IsIntegral (U.G.C_aug c).scheme.left := isIntegral_C_aug_glob U.G c
  have _ : IsDominant iso.eCaug.hom := isDominant_of_iso iso.eCaug
  let _ : Nonempty D_Z.W := ⟨⟨D_Z.c, D_Z.hc_mem⟩⟩
  let _ : Nonempty (tameWGlob U c) := ⟨⟨prY_tame_unr U c D_Z.c, by
    have := D_Z.hc_mem; rw [canonYTameUnrChart_W_eq] at this; exact this⟩⟩
  let W_seg := (rmAugLevelSegreBundle Gc.C_aug).opens cd.dQ.b₀
  let _ : Nonempty W_seg := cd.dQ.hW_ne
  let _ : Algebra Γ(Gc.C_aug.scheme.left, W_seg) Gc.C_aug.scheme.left.functionField :=
    (Gc.C_aug.scheme.left.germToFunctionField W_seg).hom.toAlgebra
  have _ : IsFractionRing Γ(Gc.C_aug.scheme.left, W_seg) Gc.C_aug.scheme.left.functionField :=
    functionField_isFractionRing_of_isAffineOpen Gc.C_aug.scheme.left W_seg cd.dQ.hW_aff
  let y : (U.G.Y c).functionField := ((U.G.Y c).germToFunctionField (tameWGlob U c)).hom x
  let z_C : Gc.C_aug.scheme.left.functionField :=
    (dominantFunctionFieldMap iso.eCaug.hom).hom ((ψ_Y_to_C_aug U.G c).hom y)
  obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := Γ(Gc.C_aug.scheme.left, W_seg)) z_C
  have hb_ne : b ≠ 0 := nonZeroDivisors.ne_zero hb_mem
  let _ : IsDomain (RMLevelTorsionQ0Ring (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
      (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalRingQ0
  let _ : IsDomain (RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr) :=
    isDomain_formalRingQ0Lat
  let _ : IsDomain (FormalQSeries F M_tor (OGlob (tameMT U c) U.G.M_glob m_aux)) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_tor U.S.OUnr) := isDomain_formalQSeries
  let _ : IsDomain (FormalQSeries F M_tor ℂ) := isDomain_formalQSeries
  obtain ⟨Na, Da, hDa_ne, hqa, fNa, fDa, hNa_c, hDa_c, ha_ev⟩ := cd.dQ.hqExpK_eval a
  obtain ⟨Nb, Db, hDb_ne, hqb, fNb, fDb, hNb_c, hDb_c, hb_ev⟩ := cd.dQ.hqExpK_eval b
  have hNb_ne : Nb ≠ 0 := fun h0 ↦ by
    have hgerm_ne : (Gc.C_aug.scheme.left.germToFunctionField W_seg).hom b ≠ 0 := fun hg0 ↦
      hb_ne (Gc.C_aug.scheme.left.germToFunctionField_injective W_seg (hg0.trans (map_zero _).symm))
    have hq0 : cd.dQ.qExpK ((Gc.C_aug.scheme.left.germToFunctionField W_seg).hom b) = 0 := by
      rw [hqb, h0, map_zero, zero_div]
    exact hgerm_ne (cd.dQ.qExpK.injective (hq0.trans (map_zero _).symm))
  have hφ_inj : Function.Injective φO := oUnr_hom_injective U φO
  let eUnr := oUnrEquivOfDvd (tame_not_dvd_D U c) (tame_dvd_left U c) (tame_dvd_sq U c) U.S
  let ιO_to_U : OGlob (tameMT U c) U.G.M_glob m_aux →+* U.S.OUnr :=
    eUnr.symm.toRingHom.comp (tameLocalSetupOfSetup U c).toUnr
  have hι_inj : Function.Injective ιO_to_U :=
    eUnr.symm.injective.comp (tameLocalSetupOfSetup U c).toUnr_injective
  have hφ_ιO : φO.comp ιO_to_U = Gc.ιO := by
    let eO := cycAwayIsoOfDvd (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)
    ext r; rw [RingHom.comp_apply]
    have h1 := RingHom.congr_fun (oUnrEquivOfDvd_toUnr (tame_not_dvd_D U c)
      (tame_dvd_left U c) (tame_dvd_sq U c) U.S) (eO.symm r)
    rw [RingHom.comp_apply, RingHom.comp_apply] at h1
    have h2 : ιO_to_U r = U.S.toUnr (eO.symm r) := eUnr.injective (by
      change eUnr (eUnr.symm ((tameLocalSetupOfSetup U c).toUnr r)) = eUnr (U.S.toUnr (eO.symm r))
      rw [eUnr.apply_symm_apply]
      exact (h1.trans (congrArg (tameLocalSetupOfSetup U c).toUnr (eO.apply_symm_apply r))).symm)
    rw [h2, ← RingHom.comp_apply φO, hφO]
    have h3 := RingHom.congr_fun (U.G.hιO_eq.symm ▸ cycAwayComplexHom_comp_cycAwayIsoOfDvd
      (U.G.M_glob * m_aux) (tameD U c) (tame_dvd_left U c) (tame_dvd_sq U c)) (eO.symm r)
    change U.G.ιO (eO.symm r) = Gc.ιO r; rw [← h3]; exact congrArg Gc.ιO (eO.apply_symm_apply r)
  let N_x : FormalQSeries F M_tor ℂ :=
    TateCuspData.mapFormalQSeries Gc.ιO Na.1 * TateCuspData.mapFormalQSeries Gc.ιO Db.1
  let D_x : FormalQSeries F M_tor ℂ :=
    TateCuspData.mapFormalQSeries Gc.ιO Da.1 * TateCuspData.mapFormalQSeries Gc.ιO Nb.1
  have hDa_neC : TateCuspData.mapFormalQSeries Gc.ιO Da.1 ≠ 0 := fun h0 ↦
    hDa_ne (Subtype.ext (mapFormalQSeries_injective Gc.hιO (h0.trans (map_zero _).symm)))
  have hNb_neC : TateCuspData.mapFormalQSeries Gc.ιO Nb.1 ≠ 0 := fun h0 ↦
    hNb_ne (Subtype.ext (mapFormalQSeries_injective Gc.hιO (h0.trans (map_zero _).symm)))
  have hDb_neC : TateCuspData.mapFormalQSeries Gc.ιO Db.1 ≠ 0 := fun h0 ↦
    hDb_ne (Subtype.ext (mapFormalQSeries_injective Gc.hιO (h0.trans (map_zero _).symm)))
  have h_q_mul : D_x * TateCuspData.mapFormalQSeries φO (tameChartQSeries U hg c x_unr) = N_x := by
    have hgerm_x : ((Y_tame_unr U c).germToFunctionField D_Z.W).hom x_unr =
        (dominantFunctionFieldMap (prY_tame_unr U c)).hom y := by
      have h1 := ConcreteCategory.congr_hom
        (germToFunctionField_comp_dominantFunctionFieldMap (prY_tame_unr U c) (tameWGlob U c)) x
      change ((Y_tame_unr U c).germToFunctionField D_Z.W).hom
          ((Y_tame_unr U c).presheaf.map (homOfLE (canonYTameUnrChart_W_eq U hg c).le).op
            ((prY_tame_unr U c).app (tameWGlob U c) x)) = _
      rw [TopCat.Presheaf.germ_res_apply]; exact h1.symm
    have h1 := canonYTameUnrChart_qExp_Y_glob U hg c y
    rw [← hgerm_x, chartFuncFieldQExp_germ D_Z x_unr] at h1
    let R_lat := RMLevelTorsionQ0LatRing (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr
    let t_x : R_lat := D_Z.φ x_unr
    change algebraMap R_lat (FractionRing R_lat) t_x =
      rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj (cd.dQ.qExpK z_C) at h1
    rw [← hab, map_div₀] at h1
    change algebraMap R_lat (FractionRing R_lat) t_x =
      rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj
        (cd.dQ.qExpK ((Gc.C_aug.scheme.left.germToFunctionField W_seg).hom a) /
          cd.dQ.qExpK ((Gc.C_aug.scheme.left.germToFunctionField W_seg).hom b)) at h1
    rw [hqa, hqb] at h1
    have h2 := congrArg (fun w ↦ mapFracFormalQSeriesRing M_tor hφ_inj
      (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c) U.S.OUnr w)) h1
    have hcomp_C : (mapFracFormalQSeriesRing M_tor hφ_inj).comp (mapFracFormalQSeriesRing M_tor hι_inj) =
        mapFracFormalQSeriesRing M_tor Gc.hιO := by rw [mapFracFormalQSeriesRing_comp]; congr 1
    have hL : mapFracFormalQSeriesRing M_tor hφ_inj (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
          U.S.OUnr (algebraMap R_lat (FractionRing R_lat) t_x)) =
        algebraMap (FormalQSeries F M_tor ℂ) _
          (TateCuspData.mapFormalQSeries φO (tameChartQSeries U hg c x_unr)) := by
      dsimp only [rmLevelTorsionLatToSeries]
      rw [IsFractionRing.lift_algebraMap, RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]; rfl
    have hR : mapFracFormalQSeriesRing M_tor hφ_inj (rmLevelTorsionLatToSeries (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
          U.S.OUnr (rmLevelTorsionFracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj
            ((algebraMap _ _ Na / algebraMap _ _ Da) / (algebraMap _ _ Nb / algebraMap _ _ Db)))) =
        (algebraMap (FormalQSeries F M_tor ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO Na.1) /
          algebraMap (FormalQSeries F M_tor ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO Da.1)) /
        (algebraMap (FormalQSeries F M_tor ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO Nb.1) /
          algebraMap (FormalQSeries F M_tor ℂ) _ (TateCuspData.mapFormalQSeries Gc.ιO Db.1)) := by
      rw [rmLevelTorsionLatToSeries_comp_fracToLat (U.G.he c) odd_one (U.G.hr c) (U.G.i c) hι_inj,
        ← RingHom.comp_apply (mapFracFormalQSeriesRing M_tor hφ_inj), hcomp_C]
      simp only [map_div₀]; dsimp only [rmLevelTorsionFracToSeries, M_tor]
      simp only [IsFractionRing.lift_algebraMap, RingHom.comp_apply, mapFracFormalQSeriesRing_algebraMap]; rfl
    apply IsFractionRing.injective (FormalQSeries F M_tor ℂ) (FractionRing (FormalQSeries F M_tor ℂ))
    rw [map_mul, hL.symm.trans (h2.trans hR)]; dsimp only [N_x, D_x]; rw [map_mul, map_mul]
    have hneK (q : FormalQSeries F M_tor ℂ) (hq : q ≠ 0) :
        algebraMap (FormalQSeries F M_tor ℂ) (FractionRing (FormalQSeries F M_tor ℂ)) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
    field_simp [hneK _ hDa_neC, hneK _ hNb_neC, hneK _ hDb_neC]
  have hrel_sec := tameWGlob_segre_mul_eq U hg c x a b hb_ne hab
  let U_aug := augMinCompactOpen (U.G.X c) (U.G.C_aug c)
  let V_ab : U_aug.toScheme.Opens := U_aug.ι ⁻¹ᵁ tameWGlob U c ⊓ tameAugToSegre U c ⁻¹ᵁ W_seg
  refine ⟨N_x, D_x, mul_ne_zero hDa_neC hNb_neC, h_q_mul, fun τ ↦ fNa τ * fDb τ, fun τ ↦ fDa τ * fNb τ,
    hasSum_formalQSeries_mul hNa_c hDb_c, hasSum_formalQSeries_mul hDa_c hNb_c, fun τ hτ hθ hseg ↦ ?_⟩
  let q_unr := liftComplexPtBir U c B φO hφO τ hτ
  let q_aug : Spec (.of ℂ) ⟶ U_aug.toScheme := q_unr ≫ unramifiedToOpen U c
  have hq_ι : q_aug ≫ U_aug.ι = q_unr ≫ unramifiedToYTame U c ≫ prY_tame_unr U c := by
    dsimp only [q_aug]; rw [Category.assoc, unramifiedToYTame_comp_prY, ← Category.assoc]
  have hq_r : q_aug ≫ tameAugToSegre U c = (Gc.C_aug.point τ).left := by
    dsimp only [q_aug, tameAugToSegre]
    rw [← Category.assoc, ← Category.assoc, Category.assoc q_unr,
      show unramifiedToOpen U c ≫
        finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) =
        unramifiedToUab U c from rfl,
      liftComplexPtBir_comp_uab, rmAugGraphSection_comp_ηU]
    have hpt := iso.heCaug_pt τ
    change (Gc.C_aug.point τ).left ≫ iso.eCaug.hom = ((U.G.C_aug c).point τ).left at hpt
    rw [← hpt, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hq_Wglob : New.LandsIn (q_aug ≫ U_aug.ι) (tameWGlob U c) := by
    intro w _
    change rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c) ((q_aug ≫ U_aug.ι) w) ∈
      (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)
    rw [← Scheme.Hom.comp_apply, Category.assoc,
      ← finiteToAbelianOfRmMinCompactAug_comp (U.G.X c) (U.G.C_aug c) (U.G.hA3 c),
      ← Category.assoc,
      show q_aug ≫ finiteToAbelianOfRmMinCompactAug (U.G.X c) (U.G.C_aug c) (U.G.hA3 c) =
        q_unr ≫ unramifiedToUab U c from by dsimp only [q_aug]; rw [Category.assoc]; rfl,
      liftComplexPtBir_comp_uab, rmAugNullMapToC0_comp_ηU]
    exact landsIn_C0_zero U c τ hθ (Set.mem_univ w)
  have hq_Vab : New.LandsIn q_aug V_ab := fun w hw ↦
    ⟨hq_Wglob hw, by
      change tameAugToSegre U c (q_aug w) ∈ W_seg; rw [← Scheme.Hom.comp_apply, hq_r]; exact hseg hw⟩
  have hq_DZ : New.LandsIn (q_unr ≫ unramifiedToYTame U c) D_Z.W := fun w hw ↦ by
    rw [canonYTameUnrChart_W_eq]
    change prY_tame_unr U c ((q_unr ≫ unramifiedToYTame U c) w) ∈ tameWGlob U c
    rw [← Scheme.Hom.comp_apply, Category.assoc, ← hq_ι]; exact hq_Wglob hw
  have hrel_pt := congrArg (fun sec ↦ PointFn.ofSection sec (.of ℂ) q_aug) hrel_sec
  rw [PointFn.ofSection_eq hq_Vab, map_mul, ← PointFn.ofSection_eq hq_Vab, ← PointFn.ofSection_eq hq_Vab,
    PointFn.ofSection_appLE (tameAugToSegre U c) inf_le_right b hq_Vab,
    PointFn.ofSection_appLE U_aug.ι inf_le_left x hq_Vab,
    PointFn.ofSection_appLE (tameAugToSegre U c) inf_le_right a hq_Vab,
    hq_r, hq_ι] at hrel_pt
  have hx_pt : PointFn.ofSection x_unr (.of ℂ) (q_unr ≫ unramifiedToYTame U c) =
      PointFn.ofSection x (.of ℂ) (q_unr ≫ unramifiedToYTame U c ≫ prY_tame_unr U c) := by
    dsimp only [x_unr]
    rw [PointFn.ofSection_appLE (prY_tame_unr U c) (canonYTameUnrChart_W_eq U hg c).le x hq_DZ,
      Category.assoc]
  rw [hx_pt]
  have hb' : fNb τ = fDb τ * PointFn.ofSection b (.of ℂ) (Gc.C_aug.point τ).left := (hb_ev τ hseg).2
  have ha' : fNa τ = fDa τ * PointFn.ofSection a (.of ℂ) (Gc.C_aug.point τ).left := (ha_ev τ hseg).2
  linear_combination fDa τ * PointFn.ofSection x (.of ℂ) (q_unr ≫ unramifiedToYTame U c ≫ prY_tame_unr U c) * hb'
    + fDb τ * fDa τ * hrel_pt - fDb τ * ha'

/-- Cleared-denominator complex evaluation on ANY section `s ∈ Γ(Y_tame_unr U c, D_Z.W)` for ANY
`φO : U.S.OUnr →+* ℂ` extending `U.G.ιO`. -/
theorem tameChart_cleared_denom_eval (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (hg : 2 ≤ Module.finrank ℚ F) (c : NarrowClassGroup F)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (B : BirationalFiniteToAbelianData U c)
    (s : letI : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
      Γ(Y_tame_unr U c, (canonYTameUnrChart U hg c).W)) :
    TameChartClearedDenomPred U hg c φO hφO B s := by
  let _ : IsAdicComplete (maximalIdeal U.S.OUnr) U.S.OUnr := U.S.isAdicComplete_oUnr
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let D_Z := canonYTameUnrChart U hg c
  let M_tor := rmLevelTorsionQLattice (P.t c) (U.G.he c) odd_one (U.G.hr c) (U.G.i c)
  let _ : IsDomain (FormalQSeries F M_tor ℂ) := isDomain_formalQSeries
  have hW_eq : D_Z.W = prY_tame_unr U c ⁻¹ᵁ tameWGlob U c := canonYTameUnrChart_W_eq U hg c
  let _ : Algebra U.S.OUnr Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ tameWGlob U c) :=
    (openBaseRingHom (sY_tame_unr U c) (prY_tame_unr U c ⁻¹ᵁ tameWGlob U c)).toAlgebra
  let _ : Algebra U.S.OUnr Γ(Y_tame_unr U c, D_Z.W) :=
    (openBaseRingHom (sY_tame_unr U c) D_Z.W).toAlgebra
  have hspan_pre := affinePullback_mem_span_range U.S.toUnr
    (IsPullback.of_hasPullback (U.G.sY c) (gUnr U)) (isAffineOpen_tameWGlob U c)
  have hs_span : s ∈ Submodule.span U.S.OUnr
      (Set.range ((prY_tame_unr U c).appLE (tameWGlob U c) D_Z.W hW_eq.le).hom) := by
    let eW : Γ(Y_tame_unr U c, prY_tame_unr U c ⁻¹ᵁ tameWGlob U c) ≃ₐ[U.S.OUnr]
        Γ(Y_tame_unr U c, D_Z.W) :=
      AlgEquiv.ofRingEquiv (f := ((Y_tame_unr U c).presheaf.mapIso (eqToIso hW_eq).op).commRingCatIsoToRingEquiv)
        fun r ↦ by
          change (((sY_tame_unr U c).appTop ≫ (Y_tame_unr U c).presheaf.map (homOfLE le_top).op ≫
              (Y_tame_unr U c).presheaf.map (eqToIso hW_eq).hom.op).hom)
            ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv r) = _
          rw [← Functor.map_comp]; rfl
    have himg : eW (eW.symm s) ∈ Submodule.map eW.toLinearMap
        (Submodule.span U.S.OUnr (Set.range ((prY_tame_unr U c).app (tameWGlob U c)).hom)) :=
      Submodule.mem_map_of_mem (hspan_pre (eW.symm s))
    rw [eW.apply_symm_apply, Submodule.map_span] at himg
    have hset : (eW.toLinearMap '' Set.range ((prY_tame_unr U c).app (tameWGlob U c)).hom) =
        Set.range ((prY_tame_unr U c).appLE (tameWGlob U c) D_Z.W hW_eq.le).hom := by
      ext z; simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]; rfl
    rwa [hset] at himg
  have hlands_q (τ : HilbertHalfSpace F) (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0)
      (hθ : rmLevelThetaCoord (P.t c) (U.G.e c) 1 (U.G.r c) τ 0 0 ≠ 0) :
      New.LandsIn (liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToYTame U c) D_Z.W := by
    intro w _
    rw [hW_eq]
    change rmMinCompactAugToNull (U.G.X c) (U.G.C_aug c)
        ((liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToYTame U c ≫ prY_tame_unr U c) w) ∈
      (rmAugC0Bundle (U.G.C0_aug c)).opens (Sum.inl 0)
    rw [← Scheme.Hom.comp_apply, Category.assoc, Category.assoc, unramifiedToYTame_comp_prY_toNull,
      ← Category.assoc, liftComplexPtBir_comp_uab, rmAugNullMapToC0_comp_ηU]
    exact landsIn_C0_zero U c τ hθ (Set.mem_univ w)
  refine Submodule.span_induction (p := fun s _ ↦ TameChartClearedDenomPred U hg c φO hφO B s)
    ?_ ?_ ?_ ?_ hs_span
  · rintro _ ⟨x, rfl⟩; exact cleared_denom_of_tameWGlob U hg c φO hφO B x
  · refine ⟨0, 1, one_ne_zero, by simp, fun _ ↦ 0, fun _ ↦ 1,
      isConvergentQSeries_zero, isConvergentQSeries_one, fun τ hτ hθ _ ↦ ?_⟩
    rw [PointFn.ofSection_eq (hlands_q τ hτ hθ), map_zero, mul_zero]
  · rintro s₁ s₂ - - ⟨N₁, D₁, hD₁, hm₁, fN₁, fD₁, hcN₁, hcD₁, hev₁⟩
      ⟨N₂, D₂, hD₂, hm₂, fN₂, fD₂, hcN₂, hcD₂, hev₂⟩
    refine ⟨N₁ * D₂ + N₂ * D₁, D₁ * D₂, mul_ne_zero hD₁ hD₂, ?_,
      fun τ ↦ fN₁ τ * fD₂ τ + fN₂ τ * fD₁ τ, fun τ ↦ fD₁ τ * fD₂ τ,
      (hasSum_formalQSeries_mul hcN₁ hcD₂).add (hasSum_formalQSeries_mul hcN₂ hcD₁),
      hasSum_formalQSeries_mul hcD₁ hcD₂, fun τ hτ hθ hseg ↦ ?_⟩
    · rw [map_add, map_add, mul_add]; linear_combination D₂ * hm₁ + D₁ * hm₂
    · rw [PointFn.ofSection_eq (hlands_q τ hτ hθ), map_add,
        ← PointFn.ofSection_eq (hlands_q τ hτ hθ), ← PointFn.ofSection_eq (hlands_q τ hτ hθ), mul_add]
      linear_combination fD₂ τ * hev₁ τ hτ hθ hseg + fD₁ τ * hev₂ τ hτ hθ hseg
  · rintro o s₁ - ⟨N₁, D₁, hD₁, hm₁, fN₁, fD₁, hcN₁, hcD₁, hev₁⟩
    refine ⟨FormalQSeries.constHom (φO o) * N₁, D₁, hD₁, ?_,
      fun τ ↦ φO o * fN₁ τ, fD₁,
      hasSum_formalQSeries_mul (isConvergentQSeries_constHom (φO o)) hcN₁, hcD₁,
      fun τ hτ hθ hseg ↦ ?_⟩
    · change D₁ * TateCuspData.mapFormalQSeries φO
          (tameChartQSeries U hg c (openBaseRingHom (sY_tame_unr U c) D_Z.W o * s₁)) = _
      rw [map_mul, map_mul]
      have hbase_q : TateCuspData.mapFormalQSeries φO
            (tameChartQSeries U hg c (openBaseRingHom (sY_tame_unr U c) D_Z.W o)) =
          FormalQSeries.constHom (φO o) := by
        classical
        change TateCuspData.mapFormalQSeries φO (D_Z.φ (openBaseRingHom (sY_tame_unr U c) D_Z.W o)).1.1 = _
        rw [D_Z.hφ_base o]; ext ν
        change φO (if ν = PosSupport.zero _ then o else 0) = if ν = PosSupport.zero _ then φO o else 0
        split_ifs <;> [rfl; exact map_zero φO]
      rw [hbase_q, ← mul_assoc, mul_comm D₁, mul_assoc, hm₁]
    · change fD₁ τ * PointFn.ofSection (openBaseRingHom (sY_tame_unr U c) D_Z.W o * s₁) (.of ℂ) _ = _
      rw [PointFn.ofSection_eq (hlands_q τ hτ hθ), map_mul,
        ← PointFn.ofSection_eq (hlands_q τ hτ hθ), ← PointFn.ofSection_eq (hlands_q τ hτ hθ)]
      have hbase_pt : PointFn.ofSection (openBaseRingHom (sY_tame_unr U c) D_Z.W o) (.of ℂ)
            (liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToYTame U c) = φO o := by
        have hcomp : (liftComplexPtBir U c B φO hφO τ hτ ≫ unramifiedToYTame U c) ≫ sY_tame_unr U c =
            Spec.map (CommRingCat.ofHom φO) := by
          rw [Category.assoc, unramifiedToYTame_comp_sY, liftComplexPtBir_comp_base]
        change PointFn.ofSection ((Y_tame_unr U c).presheaf.map (homOfLE le_top).op
            ((sY_tame_unr U c).appTop ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv o))) (.of ℂ) _ = _
        rw [PointFn.ofSection_map _ (homOfLE le_top).op (hlands_q τ hτ hθ),
          PointFn.ofSection_appTop, hcomp,
          PointFn.ofSection_eq (show New.LandsIn (Spec.map (CommRingCat.ofHom φO)) ⊤ from fun _ _ ↦ trivial)]
        change (((Spec.map (CommRingCat.ofHom φO)).appLE ⊤ ⊤ _ ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom)
          ((Scheme.ΓSpecIso (.of U.S.OUnr)).inv.hom o) = φO o
        rw [show (Spec.map (CommRingCat.ofHom φO)).appLE ⊤ ⊤ _ =
            (Spec.map (CommRingCat.ofHom φO)).appTop from Scheme.Hom.appLE_eq_app _,
          Scheme.ΓSpecIso_naturality]; simp
      rw [hbase_pt, ← mul_assoc, mul_comm (fD₁ τ), mul_assoc, hev₁ τ hτ hθ hseg]

end TameChartClearedDenom

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
