module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompareTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaLift
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCoh
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCompareAux
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Mathlib.Tactic.LinearCombination

/-!
# Complex Fiber Comparison for `evalHodgeRaw` at Standard `∞` (`StdHodgeCompare`)

Proves `std_evalHodgeRaw_dlog_formula`: for every `τ : HilbertHalfSpace F` with
`stdThetaZeroFn P p 𝔫 c τ ≠ 0` and `stdJacFn P p 𝔫 c τ ≠ 0`,
```
θ₀(τ)^(g*k) * (twoPiIPow (-(k:ℤ)) * (normFactor P k c * evalHodgeRaw C k s c τ))
  = (stdJacSign U c_q : ℂ)^k * ofSection (stdMinorCoordY s) (yOrbUnrComplexPt (g_std • τ)) * fJac(τ)^k.
```
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.PointFn
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp

section FiberComparison

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma std_htriv_step (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (q₀ : (famUnres_trueSetup P p 𝔫 c).Y ⟶ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme)
    (hq_p : q₀ ≫ levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
        (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) = q_glob_trueSetup P p 𝔫 c)
    (ft : (InvertibleSheaf.pullback
        ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)).obj
        (stdHodgeSheaf P p 𝔫) ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (h1_eq : ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀) ≫
        levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) =
      (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c)
    (hft : ft.hom =
      (InvertibleSheaf.pullbackComp
        ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)
        (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
          (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))).hom.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (trueCoverGluedHodgeSheaf P p 𝔫)) h1_eq) ≫
      (fiberTriv₁ (trueCoverGluedHodgeSheaf P p 𝔫) (famUnres_trueSetup P p 𝔫 c)
        (q_glob_trueSetup P p 𝔫 c) (eω_glob_trueSetup P p 𝔫 c) τ).hom)
    (η_τ : Spec (.of ℂ) ⟶ (stdThetaOpen P p 𝔫 c).toScheme)
    (hη_eq : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀ =
      η_τ ≫ stdThetaToTrueAb P p 𝔫 c)
    (hglob : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫
        ((famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) =
      η_τ ≫ stdThetaToGlobAb P p 𝔫 c)
    (hη_pL : η_τ ≫ stdThetaToUab P p 𝔫 c = ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ) :
    ft.hom =
      eqToHom (congrArg (fun x ↦ (InvertibleSheaf.pullback x).obj (stdHodgeSheaf P p 𝔫)) hη_eq) ≫
      ((InvertibleSheaf.pullbackComp η_τ (stdThetaToTrueAb P p 𝔫 c)).symm.app (stdHodgeSheaf P p 𝔫) ≪≫
        (InvertibleSheaf.pullback η_τ).mapIso (stdHodgeIsoOnTheta P p 𝔫 c) ≪≫
        (InvertibleSheaf.pullbackComp η_τ (stdThetaToUab P p 𝔫 c)).app
          (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≪≫
        (eqToIso (congrArg (fun x ↦ (InvertibleSheaf.pullback x).obj
            (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))) hη_pL) ≪≫
          rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ)).hom := by
  have _ := hq_p
  have h1_u : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫
      (((famUnres_trueSetup P p 𝔫 c).U.ι ≫
          yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) ≫
        orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c)) =
      ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hglob).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (η_τ ≫ ·) (stdThetaToUab_eq P p 𝔫 c).symm).trans hη_pL)))
  have h_lhs' := std_fiberTriv_lhs P p 𝔫 c τ h1_u
  have h_rhs' := std_fiberTriv_rhs P p 𝔫 c η_τ hη_pL
    (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ)
  have hjoin := fiberTriv₁_join_aux hη_eq
    (levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫))
    hglob
    ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
      (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι)
    (orbToAbelian (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) (1, orbitQOfClass 𝔫 c))
    h1_eq
    ((congrArg ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ ·)
        (Category.assoc (famUnres_trueSetup P p 𝔫 c).U.ι
          (yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) _).symm).trans
      (Category.assoc _ _ _).symm)
    ((Category.assoc η_τ (stdThetaToTrueAb P p 𝔫 c) _).trans
      ((congrArg (η_τ ≫ ·) (stdThetaToTrueAb_comp_proj P p 𝔫 c)).trans
        (Category.assoc η_τ (stdThetaToGlobAb P p 𝔫 c) _).symm))
    ((Category.assoc _ _ _).trans h1_u)
    ((Category.assoc η_τ (stdThetaToGlobAb P p 𝔫 c) _).trans
      ((congrArg (η_τ ≫ ·) (stdThetaToUab_eq P p 𝔫 c).symm).trans hη_pL))
    (trueCoverGluedHodgeSheaf P p 𝔫) (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
    (eω_orb_trueSetup P p 𝔫 c)
    (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ).hom
  exact (hft.trans (congrArg (fun x ↦ _ ≫ _ ≫ x) h_lhs')).trans
    (hjoin.trans (congrArg (_ ≫ ·) h_rhs'.symm))

private lemma std_evalViaTriv_theta (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ) (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤))
    (τ : HilbertHalfSpace F) (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) (hjac : stdJacFn P p 𝔫 c τ ≠ 0)
    (t_q : (InvertibleSheaf.pullback (((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ)).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :
    evalViaTriv₁ (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c)
      ((InvertibleSheaf.pullbackComp (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ)
          (stdThetaToTrueAb P p 𝔫 c)).symm.app (stdHodgeSheaf P p 𝔫) ≪≫
        (InvertibleSheaf.pullback (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ)).mapIso
          (stdHodgeIsoOnTheta P p 𝔫 c) ≪≫
        (InvertibleSheaf.pullbackComp (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ)
          (stdThetaToUab P p 𝔫 c)).app (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))) ≪≫
        (eqToIso (congrArg (fun x ↦ (InvertibleSheaf.pullback x).obj
            (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))))
          (stdThetaLiftPt_comp_toUab P p 𝔫 c φO hφO τ hθ)) ≪≫ t_q)) k s =
      PointFn.ofSection (stdMinorCoordY P p 𝔫 c k s) (.of ℂ)
          (yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) φO hφO
            (stdCuspMat P p 𝔫 c • τ)) *
        (fromUnitSpecℂ (t_q.hom.hom.app ⊤
          ((((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)).ηU τ).pullbackSectionsLE
            (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))).obj
            (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0) ⊤
            ((landsIn_iff_preimage_eq_top_gen _ _).mp
              (landsIn_rmThetaOpen_of_ne_zero (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) τ hθ)).ge
            (gluedLocalMinor ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0
              (stdVoronoiMinor (mkTrueSetup P p 𝔫) (stdClass 𝔫 c)))))) ^ k := by
  have hη_nv_lands := landsIn_stdMinorNvOpen_of_ne_zero P p 𝔫 c φO hφO τ hθ hjac
  have hη_nv : (⊤ : (Spec (.of ℂ)).Opens) ≤
      stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ⁻¹ᵁ stdMinorNvOpen P p 𝔫 c :=
    ((landsIn_iff_preimage_eq_top_gen _ _).mp hη_nv_lands).ge
  have hsmul := evalViaTriv₁_of_pullback_smul (stdHodgeSheaf P p 𝔫)
    (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
    (stdThetaToTrueAb P p 𝔫 c) (stdThetaToUab P p 𝔫 c)
    (stdHodgeIsoOnTheta P p 𝔫 c) (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ)
    (eqToIso (congrArg (fun x ↦ (InvertibleSheaf.pullback x).obj
        (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c))))
      (stdThetaLiftPt_comp_toUab P p 𝔫 c φO hφO τ hθ)) ≪≫ t_q)
    k s (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0) (fun x _ ↦ x.2)
    (gluedLocalMinor ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) 0
      (stdVoronoiMinor (mkTrueSetup P p 𝔫) (stdClass 𝔫 c)))
    (stdMinorNvOpen P p 𝔫 c) hη_nv (stdMinorCoord P p 𝔫 c k s) (stdMinorCoord_spec P p 𝔫 c k s)
  refine hsmul.trans (congrArg₂ (· * ·) ?_ (congrArg (fun z ↦ (fromUnitSpecℂ z) ^ k)
    (hodgeTriv_eqToHom_pullback (rmHodgeLine ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)))
      (stdThetaLiftPt_comp_toUab P p 𝔫 c φO hφO τ hθ) t_q _ _ _ _)))
  rw [← stdMinorCoordY_transfer P p 𝔫 c k s, openImmersionTransfer_apply]
  exact (PointFn.ofSection_appLE (stdThetaToY P p 𝔫 c) _ _ hη_nv_lands).trans
    (congrArg (PointFn.ofSection _ (.of ℂ)) (stdThetaLiftPt_comp_toY P p 𝔫 c φO hφO τ hθ))

private lemma std_dlog_scalar_combine {k : ℕ} {th p1 nd ev_p ev b j sg : ℂ}
    (hdlog : th * ev = b * j) (hcan : p1 * nd * b = sg) :
    th ^ k * (p1 ^ k * (nd ^ k * (ev_p * ev ^ k))) = sg ^ k * ev_p * j ^ k := by
  rw [← hcan, mul_pow, mul_pow]
  have h1 : (th * ev) ^ k = (b * j) ^ k := congrArg (· ^ k) hdlog
  rw [mul_pow, mul_pow] at h1
  linear_combination p1 ^ k * nd ^ k * ev_p * h1

/-- **Complex `dlog` Fiber Formula for `evalHodgeRaw` on `evalDataGlob_trueSetup`**. -/
theorem std_evalHodgeRaw_dlog_formula (hg : 2 ≤ Module.finrank ℚ F)
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (hpos : HPosProp F p 𝔫)
    (Q : S7QuotientProjModel (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫))
    (m : ℕ) (hm : 0 < m)
    (φO : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).E.O' →+* ℂ)
    (hφO : φO.comp (trueToUnr (mkTrueSetup P p 𝔫) 𝔫) = (mkTrueSetup P p 𝔫).G.ιO)
    (k : ℕ) (s : Γ((TauCeti.tensorPow (stdHodgeSheaf P p 𝔫) k).obj, ⊤))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (hθ : stdThetaZeroFn P p 𝔫 c τ ≠ 0) (hjac : stdJacFn P p 𝔫 c τ ≠ 0) :
    stdThetaZeroFn P p 𝔫 c τ ^ (Module.finrank ℚ F * k) *
        (twoPiIPow F (-(k : ℤ)) * (normFactor P (k : ℤ) c *
          evalHodgeRaw ((evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding (hg := hg)
            (mkTrueSetup P p 𝔫) 𝔫 Q (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
            (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob m hm φO hφO) k s c τ)) =
      (stdJacSign (mkTrueSetup P p 𝔫) (stdClass 𝔫 c) : ℂ) ^ k *
        PointFn.ofSection (stdMinorCoordY P p 𝔫 c k s) (.of ℂ)
          (yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) φO hφO
            (stdCuspMat P p 𝔫 c • τ)) *
        stdJacFn P p 𝔫 c τ ^ k := by
  -- Step 1: reduce `normFactor * evalHodgeRaw` to unrescaled `evalViaTriv₁`.
  obtain ⟨q₀, hq_p, hq_over, ft, hft, hev_raw⟩ := evalHodgeRaw_cast_explicit (hg := hg)
    (mkTrueSetup P p 𝔫) 𝔫 Q (trueCoverGluedHodgeSheaf P p 𝔫)
    (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob m hm φO hφO
    (evalDataGlob_trueSetup hg P p 𝔫 hpos)
    (famUnres_trueSetup P p 𝔫) (fun c' ↦ (normFactorScale P c')⁻¹ * discrScale F)
    (fun c' ↦ mul_ne_zero (inv_ne_zero (normFactorScale_ne_zero P c')) (discrScale_ne_zero F))
    (q_glob_trueSetup P p 𝔫) (hq_glob_over_trueSetup P p 𝔫) (eω_glob_trueSetup P p 𝔫)
    (hgamma₁_glob_trueSetup P p 𝔫) (hdia₁_glob_trueSetup P p 𝔫) rfl k s c τ
  have hnorm_ev : normFactor P (k : ℤ) c *
        evalHodgeRaw ((evalDataGlob_trueSetup hg P p 𝔫 hpos).ofCanonicalEmbedding (hg := hg)
          (mkTrueSetup P p 𝔫) 𝔫 Q (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob
          (trueCoverHodgeLinInput_trueSetup P p 𝔫).lin_glob m hm φO hφO) k s c τ =
      ((((FractionalIdeal.absNorm (P.t (stdClass 𝔫 c) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹ *
          ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹)) ^ k) *
        evalViaTriv₁ ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀)
          ft k s := by
    refine (congrArg (normFactor P (k : ℤ) c * ·) hev_raw).trans ?_
    rw [← mul_assoc, show stdClass 𝔫 c = c from orbitClass_orbitIdx_orbitQ 𝔫 c]
    congr 1
    change normFactor P (k : ℤ) c *
      ((((normFactorScale P c)⁻¹ * discrScale F) ^ Module.finrank ℚ F)⁻¹) ^ k = _
    rw [mul_pow, mul_inv, mul_pow, discrScale_pow_finrank F, mul_pow]
    linear_combination ((Real.sqrt |(NumberField.discr F : ℝ)| : ℂ)⁻¹) ^ k *
      normFactorScale_inv_pow_inv_mul_normFactor P c card_infinitePlace_eq_finrank k
  -- Step 2: identify complex points.
  have hglob : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫
      ((famUnres_trueSetup P p 𝔫 c).U.ι ≫
        yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) =
      stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToGlobAb P p 𝔫 c := by
    refine Eq.trans ?_ (stdThetaLiftPt_comp_toGlobAb P p 𝔫 c φO hφO τ hθ).symm
    change topLift (yOrbComplexPtC (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)
          ((classCrossMat P p 𝔫 c)⁻¹ • τ)) ≫
        (⊤ : (yOrbComplexScheme (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)).Opens).ι ≫
        yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c) = _
    rw [← Category.assoc, topLift_comp_ι, yOrbComplexPtC_proj, classCrossMat_inv_smul P p 𝔫 c τ]
  have hpOpen_ι : levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
        (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) ≫
      (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).ι =
      (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
        levelCoverTrueToGlobal (mkTrueSetup P p 𝔫) 𝔫 :=
    Scheme.Hom.resLE_comp_ι _ _
  have hq'_eq : (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q_glob_trueSetup P p 𝔫 c =
      ((famUnres_trueSetup P p 𝔫 c).U.ι ≫
        yOrbComplexProj (mkTrueSetup P p 𝔫).G 𝔫 (orbitIdxOfClass 𝔫 c)) ≫
      ((yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).inv ≫
        (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨orbitIdxOfClass 𝔫 c, orbitQOfClass 𝔫 c⟩).ι) :=
    (Category.assoc _ _ _).symm
  have h1_eq : ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀) ≫
        levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) =
      (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
        q_glob_trueSetup P p 𝔫 c :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
      (congrArg (fun x ↦ _ ≫ _ ≫ x) hq_p))
  have hη_eq : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀ =
      stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c := by
    apply (cancel_mono (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι).mp
    apply pullback.hom_ext
    · change (_ ≫ _ ≫ q₀) ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
          levelCoverTrueToGlobal (mkTrueSetup P p 𝔫) 𝔫 =
        (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c) ≫
          (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
          levelCoverTrueToGlobal (mkTrueSetup P p 𝔫) 𝔫
      have hl := h1_eq.trans ((congrArg (_ ≫ ·) hq'_eq).trans (Category.assoc _ _ _).symm)
      have hr : (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c) ≫
            levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫 (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) =
          (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToGlobAb P p 𝔫 c) ≫ _ :=
        (Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (stdThetaToTrueAb_comp_proj P p 𝔫 c)).trans (Category.assoc _ _ _).symm)
      exact (congrArg (_ ≫ ·) hpOpen_ι.symm).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).ι)
            (hl.trans ((congrArg (· ≫ _) hglob).trans hr.symm))).trans
            ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hpOpen_ι))))
    · change (_ ≫ _ ≫ q₀) ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
          (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY' =
        (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c) ≫
          (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
          (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY'
      have h1 : ((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫ q₀) ≫ _ =
          (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
            (q₀ ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
              (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY') :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
      have h2 : (famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι ≫
            ((famUnres_trueSetup P p 𝔫 c).sY ≫ Spec.map (CommRingCat.ofHom φO)) =
          (((famUnres_trueSetup P p 𝔫 c).D.η τ ≫ (famUnres_trueSetup P p 𝔫 c).U.ι) ≫
            (famUnres_trueSetup P p 𝔫 c).sY) ≫ Spec.map (CommRingCat.ofHom φO) :=
        (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Category.assoc _ _ _).symm))
      have hl := h1.trans ((congrArg (fun x ↦ _ ≫ _ ≫ x) hq_over).trans
        (h2.trans ((congrArg (· ≫ _) ((famUnres_trueSetup P p 𝔫 c).D.h_over τ)).trans
          (Category.id_comp _))))
      have hr : (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ ≫ stdThetaToTrueAb P p 𝔫 c) ≫
            (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
            (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY' =
          Spec.map (CommRingCat.ofHom φO) :=
        (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (stdThetaToTrueAb_base P p 𝔫 c)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ _) (stdThetaLiftPt_comp_toY P p 𝔫 c φO hφO τ hθ)).trans
              (yOrbUnrComplexPt_base (mkTrueSetup P p 𝔫) 𝔫 (orbitIdxOfClass 𝔫 c) φO hφO _))))
      exact hl.trans hr.symm
  -- Step 3 & 4: match fiber trivializations and combine `dlog` + `stdJacSign_cancel`.
  have htriv := std_htriv_step P p 𝔫 c τ q₀ hq_p ft h1_eq hft
    (stdThetaLiftPt P p 𝔫 c φO hφO τ hθ) hη_eq hglob
    (stdThetaLiftPt_comp_toUab P p 𝔫 c φO hφO τ hθ)
  have hev_eq := (evalViaTriv₁_congr (ω := stdHodgeSheaf P p 𝔫) hη_eq ft _ htriv k s).trans
    (std_evalViaTriv_theta P p 𝔫 c φO hφO k s τ hθ hjac
      (rmComplexFiberTriv ((mkTrueSetup P p 𝔫).G.X (stdClass 𝔫 c)) τ))
  have hpi_neg : twoPiIPow F (-(k : ℤ)) = (twoPiIPow F (-1)) ^ k := by
    dsimp only [twoPiIPow]; rw [← zpow_natCast _ k, ← zpow_mul, neg_one_mul]
  rw [hnorm_ev, hev_eq, hpi_neg, pow_mul]
  exact std_dlog_scalar_combine (std_dlog_at_triv P p 𝔫 c τ hθ)
    (stdJacSign_cancel (mkTrueSetup P p 𝔫) (stdClass 𝔫 c))

end FiberComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
