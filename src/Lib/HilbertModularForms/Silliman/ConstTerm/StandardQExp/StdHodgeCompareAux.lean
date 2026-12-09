module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge.TrueComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.DualBasisDet
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdHodgeCoh
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdQExpDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.TameKoecherHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdTensorHelpers
import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.ThetaChartCompat
import Mathlib.Tactic.HaveI

/-!
# Fiber-Trivialization and `dlog` Helpers for Standard-`∞` Comparison

`InvertibleSheaf.pullback` coherence steps, `std_minor_dlog_gen` over an
arbitrary `S7CommonUnramifiedSetup`, and `evalHodgeRaw_cast_explicit` used by `StdHodgeCompare`.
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

section FiberComparisonAux

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma fiberTriv₁_lhs_aux {X W Z Y S : Scheme.{0}}
    (η : X ⟶ W) (q' : W ⟶ Y) (f : W ⟶ Z) (j : Z ⟶ Y) (p : Z ⟶ S) (hq' : q' = f ≫ j)
    (ω : InvertibleSheaf Y) (L : InvertibleSheaf S)
    (e : (InvertibleSheaf.pullback j).obj ω ≅ (InvertibleSheaf.pullback p).obj L)
    {M₁ M₂ : InvertibleSheaf W} {T : InvertibleSheaf X}
    (u₁ : (InvertibleSheaf.pullback (f ≫ p)).obj L ⟶ M₁) (u₂ : M₁ ⟶ M₂)
    (v : (InvertibleSheaf.pullback η).obj M₂ ⟶ T)
    {u₀ : X ⟶ S} (h1 : η ≫ (f ≫ p) = u₀) (t : (InvertibleSheaf.pullback u₀).obj L ⟶ T)
    (htail : (InvertibleSheaf.pullback η).map u₁ ≫ (InvertibleSheaf.pullback η).map u₂ ≫ v =
      (InvertibleSheaf.pullbackComp η (f ≫ p)).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) h1) ≫ t) :
    (InvertibleSheaf.pullbackComp η q').inv.app ω ≫
        (InvertibleSheaf.pullback η).map
          ((eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hq') ≫
              (InvertibleSheaf.pullbackComp f j).inv.app ω) ≫
            (InvertibleSheaf.pullback f).map e.hom ≫
            (InvertibleSheaf.pullbackComp f p).hom.app L ≫ u₁ ≫ u₂) ≫ v =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω)
        ((congrArg (η ≫ ·) hq').trans (Category.assoc η f j).symm)) ≫
      (InvertibleSheaf.pullbackComp (η ≫ f) j).inv.app ω ≫
      (InvertibleSheaf.pullback (η ≫ f)).map e.hom ≫
      (InvertibleSheaf.pullbackComp (η ≫ f) p).hom.app L ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L)
        ((Category.assoc η f p).trans h1)) ≫ t := by
  simp only [Functor.map_comp, Category.assoc]
  rw [htail, reassoc_of% (pullbackComp_inv_map_eqToHom η hq' ω),
    reassoc_of% (pullback_factor_iso_eq η f j p ω L e)]
  simp only [eqToHom_trans_assoc]

lemma fiberTriv₁_rhs_aux {X W Z Y₁ Y₂ S : Scheme.{0}}
    (η : X ⟶ W) (p_ω : W ⟶ Y₁) (pOpen : Y₁ ⟶ Y₂) (f : W ⟶ Z) (j : Z ⟶ Y₂)
    (p_ab : Z ⟶ S) (p_L : W ⟶ S) (hproj : p_ω ≫ pOpen = f ≫ j) (huab : f ≫ p_ab = p_L)
    (ω : InvertibleSheaf Y₂) (L : InvertibleSheaf S)
    (e : (InvertibleSheaf.pullback j).obj ω ≅ (InvertibleSheaf.pullback p_ab).obj L)
    {u₀ : X ⟶ S} (hηL : η ≫ p_L = u₀) {T : InvertibleSheaf X}
    (t : (InvertibleSheaf.pullback u₀).obj L ⟶ T) :
    (InvertibleSheaf.pullbackComp η p_ω).inv.app ((InvertibleSheaf.pullback pOpen).obj ω) ≫
        (InvertibleSheaf.pullback η).map
          ((InvertibleSheaf.pullbackComp p_ω pOpen).hom.app ω ≫
            eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) hproj) ≫
            (InvertibleSheaf.pullbackComp f j).inv.app ω ≫
            (InvertibleSheaf.pullback f).map e.hom ≫
            (InvertibleSheaf.pullbackComp f p_ab).hom.app L ≫
            eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) huab)) ≫
        (InvertibleSheaf.pullbackComp η p_L).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hηL) ≫ t =
      (InvertibleSheaf.pullbackComp (η ≫ p_ω) pOpen).hom.app ω ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω)
        ((Category.assoc η p_ω pOpen).trans
          ((congrArg (η ≫ ·) hproj).trans (Category.assoc η f j).symm))) ≫
      (InvertibleSheaf.pullbackComp (η ≫ f) j).inv.app ω ≫
      (InvertibleSheaf.pullback (η ≫ f)).map e.hom ≫
      (InvertibleSheaf.pullbackComp (η ≫ f) p_ab).hom.app L ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L)
        ((Category.assoc η f p_ab).trans ((congrArg (η ≫ ·) huab).trans hηL))) ≫ t := by
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (invertiblePullback_assoc η p_ω pOpen ω),
    reassoc_of% (pullbackComp_inv_map_eqToHom η hproj ω),
    reassoc_of% (pullback_map_eqToHom_pullbackComp_hom η huab L),
    reassoc_of% (pullback_factor_iso_eq η f j p_ab ω L e)]
  simp only [eqToHom_trans_assoc]

lemma fiberTriv₁_join_aux {X Z Y₁ Y₂ S : Scheme.{0}}
    {a₁ a₂ : X ⟶ Y₁} (ha : a₁ = a₂) (pOpen : Y₁ ⟶ Y₂) {c₀ : X ⟶ Y₂}
    {b₁ b₂ : X ⟶ Z} (hb : b₁ = b₂) (j : Z ⟶ Y₂) (p : Z ⟶ S) {u₀ : X ⟶ S}
    (h1 : a₁ ≫ pOpen = c₀) (h2 : c₀ = b₁ ≫ j) (h3 : a₂ ≫ pOpen = b₂ ≫ j)
    (h4 : b₁ ≫ p = u₀) (h5 : b₂ ≫ p = u₀)
    (ω : InvertibleSheaf Y₂) (L : InvertibleSheaf S)
    (e : (InvertibleSheaf.pullback j).obj ω ≅ (InvertibleSheaf.pullback p).obj L)
    {T : InvertibleSheaf X} (t : (InvertibleSheaf.pullback u₀).obj L ⟶ T) :
    (InvertibleSheaf.pullbackComp a₁ pOpen).hom.app ω ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h1) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h2) ≫
        (InvertibleSheaf.pullbackComp b₁ j).inv.app ω ≫
        (InvertibleSheaf.pullback b₁).map e.hom ≫
        (InvertibleSheaf.pullbackComp b₁ p).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) h4) ≫ t =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
        ((InvertibleSheaf.pullback pOpen).obj ω)) ha) ≫
        (InvertibleSheaf.pullbackComp a₂ pOpen).hom.app ω ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω) h3) ≫
        (InvertibleSheaf.pullbackComp b₂ j).inv.app ω ≫
        (InvertibleSheaf.pullback b₂).map e.hom ≫
        (InvertibleSheaf.pullbackComp b₂ p).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) h5) ≫ t := by
  subst ha; subst hb; simp only [eqToHom_refl, Category.id_comp, eqToHom_trans_assoc]

lemma std_minor_dlog_gen {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (c_q : NarrowClassGroup F) (τ : HilbertHalfSpace F)
    (hθ : rmLevelThetaCoord (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) τ 0 0 ≠ 0) :
    let X := U.G.X c_q; let g := Module.finrank ℚ F
    letI : Fintype (RMLevelIndex (P.t c_q) (U.G.e c_q) (U.G.r c_q * U.G.r c_q * 1)) := U.G.instFin1 c_q
    letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
      smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
    let hV_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ (X.ηU τ) ⁻¹ᵁ rmThetaOpen X 0 :=
      ((landsIn_iff_preimage_eq_top_gen _ _).mp (landsIn_rmThetaOpen_of_ne_zero U c_q τ hθ)).ge
    let t_q : (InvertibleSheaf.pullback (X.ηU τ)).obj (rmHodgeLine X) ≅
        𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
      globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU τ) ≪≫
      (hodgeLineComplexIso (X.u τ) (rmZeroSectionEq X τ) g (rmCardInfinitePlace F)).symm
    rmLevelThetaCoord (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) τ 0 0 ^ g *
        fromUnitSpecℂ (t_q.hom.hom.app ⊤
          ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
            (gluedLocalMinor X 0 (stdVoronoiMinor U c_q)))) =
      ((RMChartMinorCtx.rmCoordSign F : ℂ) * twoPiIPow F 1 *
        (rmThetaDualBasisMatrix (P.t c_q) (U.G.he c_q)).det) *
        (∑' ν, (rmThetaRawJacDet (P.t c_q) (U.G.he c_q) odd_one (U.G.hr c_q)
          (stdVoronoiMinor U c_q) (zetaLevelComplex (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q))).coeff ν *
          eF ν.1 τ) := by
  intro X g hV_le t_q
  let _ : Fintype (RMLevelIndex (P.t c_q) (U.G.e c_q) (U.G.r c_q * U.G.r c_q * 1)) := U.G.instFin1 c_q
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have _ : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have _ : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver.hom :=
    smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
  have hpi : twoPiIPow F 1 = (2 * Real.pi * Complex.I : ℂ) ^ g := by
    simp [twoPiIPow, rmCardInfinitePlace F, g]
  rw [hpi]
  have hev1 := fromUnitSpecℂ_hodgeTriv_eq_eval1 X.U_ab.toScheme (rmAbelianScheme X) g
    (rmCardInfinitePlace F) (X.ηU τ) (X.u τ) (rmZeroSectionEq X τ)
    ((X.ηU τ).pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV_le
      (gluedLocalMinor X 0 (stdVoronoiMinor U c_q)))
  have h := gluedLocalMinor_complex_eq_dlog X (stdVoronoiMinor U c_q) τ
    (landsIn_rmThetaOpen_of_ne_zero U c_q τ hθ) hθ
  exact (congrArg (rmLevelThetaCoord (P.t c_q) (U.G.e c_q) 1 (U.G.r c_q) τ 0 0 ^ g * ·) hev1).trans h

lemma evalHodgeRaw_cast_explicit {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} {hg : 2 ≤ Module.finrank ℚ F}
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰)
    (Q : S7QuotientProjModel (levelCoverTrue U 𝔫))
    (ω_glob : InvertibleSheaf (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (lin_glob : SheafLinearization
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)) ω_glob.obj)
    (m : ℕ) (hm : 0 < m) (φO : (levelCoverTrue U 𝔫).E.O' →+* ℂ)
    {ι : U.G.OGlob →+* ℂ} (hφO : φO.comp (trueToUnr U 𝔫) = ι)
    (Gdata : GlobalComplexHodgeEvalData U.G 𝔫 ω_glob lin_glob ι)
    (fam₀ : NarrowClassGroup F → HodgePullbackFamily F)
    (α : NarrowClassGroup F → ℂ) (hα : ∀ c, α c ≠ 0)
    (q_g : ∀ c, (fam₀ c).Y ⟶ (yTrueAbelianOpenμ U.G 𝔫).toScheme)
    (hq_over_g : ∀ c, q_g c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι ≫ yTrueBaseμ U.G 𝔫 =
      (fam₀ c).sY ≫ Spec.map (CommRingCat.ofHom ι))
    (eω_g : ∀ c, (InvertibleSheaf.pullback ((fam₀ c).U.ι ≫ q_g c)).obj ω_glob ≅
      (InvertibleSheaf.pullback (fam₀ c).p_U).obj
        (globalHodgeLine (fam₀ c).S (fam₀ c).A (fam₀ c).g))
    (hgam_g : _) (hdia_g : _)
    (hG : Gdata = ⟨fun c' ↦ rescaleHodgePullbackFamily (fam₀ c') (α c') (hα c'),
      q_g, hq_over_g, eω_g, hgam_g, hdia_g⟩)
    (k : ℕ) (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg U 𝔫 Q ω_glob lin_glob m hm).ω k).obj, ⊤))
    (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
    let C := (hφO.symm ▸ Gdata).toComplexHodgeEvalData U 𝔫 Q ω_glob lin_glob m hm φO
    ∃ (q₀ : (fam₀ c).Y ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme)
      (hq_p : q₀ ≫ pOpen = q_g c)
      (_hq_over : q₀ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ (levelCoverTrue U 𝔫).sY' =
        (fam₀ c).sY ≫ Spec.map (CommRingCat.ofHom φO))
      (ft : (InvertibleSheaf.pullback ((fam₀ c).D.η τ ≫ (fam₀ c).U.ι ≫ q₀)).obj
          ((InvertibleSheaf.pullback pOpen).obj ω_glob) ≅
        𝟙_ (InvertibleSheaf (Spec (.of ℂ)))),
      ft.hom = (InvertibleSheaf.pullbackComp ((fam₀ c).D.η τ ≫ (fam₀ c).U.ι ≫ q₀) pOpen).hom.app ω_glob ≫
          eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω_glob)
            ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
              (congrArg (fun x ↦ _ ≫ _ ≫ x) hq_p)))) ≫
          (fiberTriv₁ ω_glob (fam₀ c) (q_g c) (eω_g c) τ).hom ∧
      evalHodgeRaw C k s c τ =
        (((α c) ^ (fam₀ c).g)⁻¹) ^ k *
          evalViaTriv₁ ((fam₀ c).D.η τ ≫ (fam₀ c).U.ι ≫ q₀) ft k s := by
  subst hG; subst hφO
  intro pOpen C
  let φO' : U.S.OUnr →+* ℂ := φO
  let q₀ : (fam₀ c).Y ⟶ (levelCoverTrueAbelianOpen U 𝔫).toScheme := C.q c
  have hq_p : q₀ ≫ pOpen = q_g c := by
    apply (cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι).mp
    have hp : pOpen ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
        (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 :=
      Scheme.Hom.resLE_comp_ι _ _
    have hfac : q₀ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι =
        pullback.lift (q_g c ≫ (yTrueAbelianOpenμ U.G 𝔫).ι)
          ((fam₀ c).sY ≫ Spec.map (CommRingCat.ofHom φO')) (by
            have h := hq_over_g c; rw [← Category.assoc] at h
            exact h.trans (by
              change (fam₀ c).sY ≫ Spec.map (CommRingCat.ofHom (φO'.comp U.S.toUnr)) = _
              rw [CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc])) :=
      IsOpenImmersion.lift_fac _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg (q₀ ≫ ·) hp).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hfac).trans (pullback.lift_fst _ _ _))))
  let ft := fiberTriv₁ ((InvertibleSheaf.pullback pOpen).obj ω_glob) (fam₀ c) q₀
    (eωOfPullback pOpen ω_glob (fam₀ c) q₀ (q_g c) hq_p (eω_g c)) τ
  refine ⟨q₀, hq_p, C.hq_over c, ft, fiberTriv₁_ofPullback pOpen ω_glob (fam₀ c) q₀ (q_g c) hq_p (eω_g c) τ, ?_⟩
  rw [evalHodgeRaw_eq_evalViaTriv₁]
  exact evalViaTriv₁_rescale ((InvertibleSheaf.pullback pOpen).obj ω_glob)
    (fam₀ c) q₀ (C.eω c) (α c) (hα c) τ k s

end FiberComparisonAux

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
