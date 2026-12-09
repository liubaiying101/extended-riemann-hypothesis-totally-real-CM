module

public import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.KoecherConstAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.HodgeThetaIsoInst
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherAffine
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison.UnramifiedKoecherTensor
import Lib.HilbertModularForms.Geometry.Compactification.TateScheme.Koecher.CanPowSections
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeFrame
import Mathlib.Tactic.HaveI

/-!
# Hodge–Theta Ratio `kConstRatioUnr`, Local Analyticity & Local Boundedness

1. `unramifiedPullPowIso`: identifies `(q_unr^* (p_unr^* L))^{⊗ k}` with `(X.ηU τ)^* (L^{⊗ k})`
   compatibly with `pullbackSectionsLE`.
2. `kConstRatioUnrAt`, `kConstRatioUnr`, `kConstRatioUnr_ne_zero`: the ratio of `e_unr((dz)^⊗N)` to
   `thetaNullCanPowSection` on `unramifiedCurve U c`.
3. `kConstRatioUnr_analyticAt` (on `{H_bir ≠ 0}`) and `kConstRatioUnr_local_bdd` (everywhere on
   `halfSpaceSet F`, via `IsFinite` monic polynomial bound over `Γ(W) ⊗_{OGlob} OUnr`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Filter IsLocalRing
  Limits MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti
  TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.LineBundle New.PointFn
open scoped Classical nonZeroDivisors NumberField TensorProduct Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison

section PullbackRatio

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

def unramifiedPullPowIso (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : InvertibleSheaf (U.G.X c).U_ab.toScheme) (k : ℕ)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) {τ : HilbertHalfSpace F}
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    ((InvertibleSheaf.pullback ((U.G.X c).ηU τ)).obj (TauCeti.tensorPow L k)).obj ≅
      ((InvertibleSheaf.pullback q_unr).obj
        (TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj L) k)).obj :=
  (eqToIso rfl :
      ((InvertibleSheaf.pullback ((U.G.X c).ηU τ)).obj (TauCeti.tensorPow L k)).obj ≅
        (Scheme.Modules.pullback ((U.G.X c).ηU τ)).obj (TauCeti.tensorPow L k).obj) ≪≫
    (Scheme.Modules.pullbackCongr hq_ab).symm.app (TauCeti.tensorPow L k).obj ≪≫
    (Scheme.Modules.pullbackComp q_unr (unramifiedToUab U c)).symm.app (TauCeti.tensorPow L k).obj ≪≫
    (Scheme.Modules.pullback q_unr).mapIso
      ((ObjectProperty.ι _).mapIso
        (monoidalTensorPowIso (InvertibleSheaf.pullback (unramifiedToUab U c)) L k)) ≪≫
    (eqToIso rfl :
      (Scheme.Modules.pullback q_unr).obj
          ((ObjectProperty.ι _).obj
            (TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj L) k)) ≅
        ((InvertibleSheaf.pullback q_unr).obj
          (TauCeti.tensorPow ((InvertibleSheaf.pullback (unramifiedToUab U c)).obj L) k)).obj)

lemma unramifiedPullPowIso_inv_app_pullbackSectionsLE
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    (L : InvertibleSheaf (U.G.X c).U_ab.toScheme) (k : ℕ)
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) {τ : HilbertHalfSpace F}
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ)
    {W : (U.G.X c).U_ab.toScheme.Opens} (hqW : ⊤ ≤ ((U.G.X c).ηU τ) ⁻¹ᵁ W)
    (s : Γ(L.obj, W)) :
    let p_unr := unramifiedToUab U c
    let L_unr := (InvertibleSheaf.pullback p_unr).obj L
    let s_unr : Γ(L_unr.obj, p_unr ⁻¹ᵁ W) := p_unr.pullbackSectionsLE L.obj W (p_unr ⁻¹ᵁ W) le_rfl s
    let hWq_unr : ⊤ ≤ q_unr ⁻¹ᵁ (p_unr ⁻¹ᵁ W) := by
      have : (q_unr ≫ p_unr) ⁻¹ᵁ W = q_unr ⁻¹ᵁ (p_unr ⁻¹ᵁ W) := rfl
      rw [← this, hq_ab]; exact hqW
    (unramifiedPullPowIso U c L k q_unr hq_ab).inv.app ⊤
        (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_unr k).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
          (sectionTensorPow L_unr k s_unr)) =
      ((U.G.X c).ηU τ).pullbackSectionsLE (TauCeti.tensorPow L k).obj W ⊤ hqW
        (sectionTensorPow L k s) := by
  intro p_unr L_unr s_unr hWq_unr
  let φ_pow := (ObjectProperty.ι _).mapIso (monoidalTensorPowIso (InvertibleSheaf.pullback p_unr) L k)
  have h1 : sectionTensorPow L_unr k s_unr =
      φ_pow.hom.app (p_unr ⁻¹ᵁ W)
        (p_unr.pullbackSectionsLE (TauCeti.tensorPow L k).obj W (p_unr ⁻¹ᵁ W) le_rfl
          (sectionTensorPow L k s)) :=
    (monoidalTensorPowIso_pullback_sectionTensorPow p_unr L k le_rfl s).symm
  have h2 : ((Scheme.Modules.pullback q_unr).map φ_pow.inv).app ⊤
      (q_unr.pullbackSectionsLE (TauCeti.tensorPow L_unr k).obj (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
        (sectionTensorPow L_unr k s_unr)) =
      q_unr.pullbackSectionsLE ((Scheme.Modules.pullback p_unr).obj (TauCeti.tensorPow L k).obj)
        (p_unr ⁻¹ᵁ W) ⊤ hWq_unr
        (p_unr.pullbackSectionsLE (TauCeti.tensorPow L k).obj W (p_unr ⁻¹ᵁ W) le_rfl
          (sectionTensorPow L k s)) := by
    erw [h1, Scheme.Hom.pullbackSectionsLE_naturality]
    congr 1
    change (φ_pow.hom ≫ φ_pow.inv).app (p_unr ⁻¹ᵁ W) _ = _
    rw [φ_pow.hom_inv_id, Scheme.Modules.Hom.id_app]; rfl
  dsimp only [unramifiedPullPowIso]
  change ((Scheme.Modules.pullbackCongr hq_ab).hom.app (TauCeti.tensorPow L k).obj).app ⊤
      (((Scheme.Modules.pullbackComp q_unr p_unr).hom.app (TauCeti.tensorPow L k).obj).app ⊤
        (((Scheme.Modules.pullback q_unr).map φ_pow.inv).app ⊤ _)) = _
  have hc1 := Scheme.Hom.pullbackSectionsLE_comp_hom (unramifiedToUab U c)
    (TauCeti.tensorPow L k).obj W q_unr (unramifiedToUab U c ⁻¹ᵁ W) le_rfl hWq_unr
    (sectionTensorPow L k s)
  have hc2 := Scheme.Hom.pullbackSectionsLE_congr (q_unr ≫ unramifiedToUab U c)
    (TauCeti.tensorPow L k).obj W ⊤ hWq_unr hq_ab (sectionTensorPow L k s)
  exact (congrArg (fun x ↦ ((Scheme.Modules.pullbackCongr hq_ab).hom.app (TauCeti.tensorPow L k).obj).app ⊤
      (((Scheme.Modules.pullbackComp q_unr p_unr).hom.app (TauCeti.tensorPow L k).obj).app ⊤ x)) h2).trans
    ((congrArg (((Scheme.Modules.pullbackCongr hq_ab).hom.app (TauCeti.tensorPow L k).obj).app ⊤) hc1).trans
      hc2)

/-- Hodge-to-theta ratio at an arbitrary `ℂ`-point `q_unr : Spec ℂ ⟶ unramifiedCurve U c` over
`(U.G.X c).ηU τ`. -/
def kConstRatioUnrAt (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) : ℂ :=
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  let e_unr := unramifiedPullbackHodgeThetaIso hg U c
  let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
    (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
    (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
  (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
    (rmThetaNull_isHomogeneousCoords X τ) (2 * N)
    (iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) X τ N))).choose

lemma kConstRatioUnrAt_spec (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
    let e_unr := unramifiedPullbackHodgeThetaIso hg U c
    let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
      (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
      (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
    letI : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
        (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
        (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) =
      kConstRatioUnrAt hg U c q_unr τ hq_ab •
        thetaNullCanPowSection (rmThetaNullProj X) (X.ηU τ)
          (rmThetaNull_isHomogeneousCoords X τ) (2 * N) :=
  (exists_unique_smul_thetaNullCanPowSection (rmThetaNullProj (U.G.X c)) ((U.G.X c).ηU τ)
    (rmThetaNull_isHomogeneousCoords (U.G.X c) τ) (2 * unramifiedHodgeThetaExp hg U c) _).choose_spec.1

lemma kConstRatioUnrAt_ne_zero (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (q_unr : Spec (.of ℂ) ⟶ unramifiedCurve U c) (τ : HilbertHalfSpace F)
    (hq_ab : q_unr ≫ unramifiedToUab U c = (U.G.X c).ηU τ) :
    kConstRatioUnrAt hg U c q_unr τ hq_ab ≠ 0 := by
  let X := U.G.X c; let N := unramifiedHodgeThetaExp hg U c
  let e_unr := unramifiedPullbackHodgeThetaIso hg U c
  let iso_unr := unramifiedPullPowIso U c (rmHodgeLine X) N q_unr hq_ab ≪≫
    (ObjectProperty.ι _).mapIso ((InvertibleSheaf.pullback q_unr).mapIso e_unr) ≪≫
    (unramifiedPullPowIso U c (rmThetaNullLine X) (2 * N) q_unr hq_ab).symm
  let _ : Module ℂ Γ(((InvertibleSheaf.pullback (X.ηU τ)).obj
      (TauCeti.tensorPow (rmThetaNullLine X) (2 * N))).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  intro h0
  have h := kConstRatioUnrAt_spec hg U c q_unr τ hq_ab
  rw [h0] at h
  replace h : iso_unr.hom.app ⊤ (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c)
      (by have := U.G.hr3 c; omega) (U.G.i c) X τ N) = 0 := by
    exact h.trans (zero_smul ℂ _)
  have hdz0 : hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
      (U.G.i c) X τ N = 0 := by
    have he2 := congrArg (iso_unr.inv.app ⊤) h
    have hc : iso_unr.inv.app ⊤ (iso_unr.hom.app ⊤
        (hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          (U.G.i c) X τ N)) =
        hodgeCanPowSection c (U.G.he c) odd_one (U.G.hr c) (by have := U.G.hr3 c; omega)
          (U.G.i c) X τ N := by
      rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id,
        Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
    rw [hc, map_zero] at he2; exact he2
  dsimp only [hodgeCanPowSection, hodgeCanPowSectionAt] at hdz0
  have : SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) (Module.finrank ℚ F) (X.ηU τ)
  let _ : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
  have hdz1 := congrArg ((globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X)
    (Module.finrank ℚ F) N ℂ (X.ηU τ)).hom.hom.app ⊤) hdz0
  have hid : (globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) N ℂ (X.ηU τ)).inv.hom ≫
      (globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X)
        (Module.finrank ℚ F) N ℂ (X.ηU τ)).hom.hom = 𝟙 _ :=
    congrArg (·.hom) (globalHodgeLinePowPullbackIso X.U_ab.toScheme (rmAbelianScheme X)
      (Module.finrank ℚ F) N ℂ (X.ηU τ)).inv_hom_id
  rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hid,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hdz1
  replace hdz1 : sectionTensorPow (hodgeLine ℂ ((rmAbelianScheme X).baseChange (X.ηU τ))
      (Module.finrank ℚ F)) N (dzWedge (X.u τ) (rmZeroSectionEq X τ)
      (Module.finrank ℚ F) (rmCardInfinitePlace F)) = 0 :=
    hdz1.trans (map_zero _)
  have h1 := hodgeLinePowComplexEval_dzWedge (A := (rmAbelianScheme X).baseChange (X.ηU τ))
    (X.u τ) (rmZeroSectionEq X τ) (Module.finrank ℚ F) (rmCardInfinitePlace F) N
  rw [hdz1, map_zero] at h1
  exact zero_ne_one h1

def kConstRatioUnr (hg : 2 ≤ Module.finrank ℚ F)
    (U : S7CommonUnramifiedSetup P p m_aux hpm) (c : NarrowClassGroup F)
    [AlgebraicGeometry.IsIntegral (unramifiedCurve U c)]
    (B : BirationalFiniteToAbelianData U c) (φO : U.S.OUnr →+* ℂ)
    (hφO : φO.comp U.S.toUnr = U.G.ιO) (τ : HilbertHalfSpace F)
    (hτ : B.H_bir (fun w ↦ (τ w : ℂ)) ≠ 0) : ℂ :=
  kConstRatioUnrAt hg U c (liftComplexPtBir U c B φO hφO τ hτ) τ
    (liftComplexPtBir_comp_uab U c B φO hφO τ hτ)

end PullbackRatio

section LocalAffineComparison

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}

omit [NumberField.IsTotallyReal F] in
lemma hodgeCanPowSectionAt_eq_of_evalOne {B : AbelianScheme (Spec (.of ℂ))}
    [New.AddObj B.toOver] (u : Uniformisation B.toOver (RMComplexSpace F))
    (h0 : B.zeroSection = (u.expMap 0).left) (g : ℕ) [SmoothOfRelativeDimension g B.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    (σ_ℂ : Γ((hodgeLine ℂ B g).obj, ⊤)) (c : ℂ)
    (h_ev1 : hodgeLinePowComplexEval u h0 g hg 1
      (((ρ_ (hodgeLine ℂ B g)).inv.hom.app ⊤) σ_ℂ) = c) :
    letI : Module ℂ Γ((hodgeLinePow ℂ B g N).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ =
      c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg) := by
  refine (hodgeLinePowComplexEval u h0 g hg N).injective ?_
  have hL : hodgeLinePowComplexEval u h0 g hg N (sectionTensorPow (hodgeLine ℂ B g) N σ_ℂ) =
      c ^ N := by rw [hodgeLinePowComplexEval_sectionTensorPow, h_ev1]
  have hR : hodgeLinePowComplexEval u h0 g hg N
      (c ^ N • sectionTensorPow (hodgeLine ℂ B g) N (dzWedge u h0 g hg)) = c ^ N := by
    rw [(hodgeLinePowComplexEval u h0 g hg N).map_smul, smul_eq_mul,
      TateScheme.hodgeLinePowComplexEval_dzWedge, mul_one]
  exact hL.trans hR.symm

omit [NumberField.IsTotallyReal F] in
lemma pull_hodgePow_of_evalOne {S : Scheme.{0}} (A : AbelianScheme S) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] (hg : Fintype.card (InfinitePlace F) = g) (N : ℕ)
    {V' W : S.Opens} (hWV : W ≤ V') (σ_S : Γ((globalHodgeLine S A g).obj, V'))
    (q : Spec (.of ℂ) ⟶ S) (hVq_le : ⊤ ≤ q ⁻¹ᵁ V') (hWq : ⊤ ≤ q ⁻¹ᵁ W)
    [New.AddObj (A.baseChange q).toOver]
    (u_q : Uniformisation (A.baseChange q).toOver (RMComplexSpace F))
    (h0_q : (A.baseChange q).zeroSection = (u_q.expMap 0).left) (c : ℂ)
    (h_ev1 : haveI := smooth_baseChange A g q
      hodgeLinePowComplexEval u_q h0_q g hg 1
        (((ρ_ (hodgeLine ℂ (A.baseChange q) g)).inv.hom.app ⊤)
          ((globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
            (q.pullbackSectionsLE (globalHodgeLine S A g).obj V' ⊤ hVq_le σ_S))) = c) :
    let L_H := globalHodgeLine S A g
    let σ_W : Γ(L_H.obj, W) := L_H.obj.presheaf.map (homOfLE hWV).op σ_S
    letI : Module ℂ Γ(((InvertibleSheaf.pullback q).obj (TauCeti.tensorPow L_H N)).obj, ⊤) :=
      Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
    haveI := smooth_baseChange A g q
    q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj W ⊤ hWq (sectionTensorPow L_H N σ_W) =
      c ^ N • (globalHodgeLinePowPullbackIso S A g N ℂ q).inv.hom.app ⊤
        (sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N (dzWedge u_q h0_q g hg)) := by
  intro L_H σ_W
  have := smooth_baseChange A g q
  have hσ_res : sectionTensorPow L_H N σ_W =
      (TauCeti.tensorPow L_H N).obj.presheaf.map (homOfLE hWV : W ⟶ V').op
        (sectionTensorPow L_H N σ_S) :=
    (map_sectionTensorPow L_H N _ σ_S).symm
  rw [hσ_res, Scheme.Hom.pullbackSectionsLE_map q (TauCeti.tensorPow L_H N).obj V' ⊤
    hVq_le (homOfLE hWV : W ⟶ V') hWq (sectionTensorPow L_H N σ_S)]
  let isoPow := globalHodgeLinePowPullbackIso S A g N ℂ q
  let _ : Module ℂ Γ((hodgeLinePow ℂ (A.baseChange q) g N).obj, ⊤) :=
    Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) _
  let σ_ℂ : Γ((hodgeLine ℂ (A.baseChange q) g).obj, ⊤) :=
    (globalHodgeLinePullbackModIso S A g ℂ q).hom.app ⊤
      (q.pullbackSectionsLE L_H.obj V' ⊤ hVq_le σ_S)
  have h_secℂ := hodgeCanPowSectionAt_eq_of_evalOne u_q h0_q g hg N σ_ℂ c h_ev1
  have h_pow : isoPow.hom.hom.app ⊤
      (q.pullbackSectionsLE (TauCeti.tensorPow L_H N).obj V' ⊤ hVq_le
        (sectionTensorPow L_H N σ_S)) =
      sectionTensorPow (hodgeLine ℂ (A.baseChange q) g) N σ_ℂ := by
    dsimp only [isoPow, globalHodgeLinePowPullbackIso, globalHodgeLinePow]
    rw [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app]
    erw [ConcreteCategory.comp_apply, monoidalTensorPowIso_pullback_sectionTensorPow,
      tensorPowMapIso_hom_app_sectionTensorPow]
    rfl
  have h_inv := congrArg (isoPow.inv.hom.app ⊤) (h_pow.trans h_secℂ)
  erw [invertIso_app_cancel isoPow ⊤ _, hom_app_smul_specC] at h_inv; exact h_inv

end LocalAffineComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
