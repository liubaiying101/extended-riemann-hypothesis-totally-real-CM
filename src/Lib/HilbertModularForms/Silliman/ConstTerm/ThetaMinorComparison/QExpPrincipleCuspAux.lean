module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Input
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexFactorEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexFactorEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexPointSheet
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CuspMatchUnconditional
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.HodgeOrbitQSeries
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.OrbComplexEvalHodgeCore
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.QExpPrincipleCuspScalar
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SubOpenChart
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.YOrbUnrClearedDenom
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexMinorEval
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.FormalFactorEval
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.SectionClearedDenomAux
import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.SpecCHodgeMul
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Complex Neighborhood and Section Helpers for `QExpPrincipleCusp`

1. `landsIn_yOrbUnrComplexPt_mobius_nhd` and `landsIn_yOrbUnr_toBase_iff`.
2. `factorSectionRel_of_res`: adapts `SheetSectionRatio.exists_chart_and_local_section_rel`
   relations to `FactorSectionRel`.
3. `pullbackSectionsLE_factorMinor_ne_zero`: nonvanishing of `(f_ab^* gluedLocalMinor)^{⊗ k}` at
   `ηSub_unconditional` whenever `rmSlash1MinorFn (γ_j * g_q) m τ ≠ 0`.
4. `evalViaTriv₁_cuspGlob_exists_convergentQSeries`: convergent `q`-series for
   `K ^ k * evalViaTriv₁ (...) k t` via `OrbComplexEvalHodgeCore` + `HodgeOrbitQSeries`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Filter FractionalIdeal MonoidalCategory NumberField
  NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
  Topology
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitChartAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitQExp
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Matrix nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ComplexNhdAndMinor

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Openness of `LandsIn (yOrbUnrComplexPt ... (g • τ)) V` around `τ₀`. -/
lemma landsIn_yOrbUnrComplexPt_mobius_nhd {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    {g : GL (Fin 2) F} (hg_pos : g ∈ GL2Plus F) (V : (yOrbUnr U 𝔫 o).Opens)
    (τ₀ : HilbertHalfSpace F)
    (hτ₀ : LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • τ₀)) V) :
    ∀ᶠ z in 𝓝 (fun w : InfinitePlace F ↦ (τ₀ w : ℂ)),
      z ∈ halfSpaceSet F ∧
        LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (g • fun w ↦ UpperHalfPlane.ofComplex (z w))) V := by
  let mob : (InfinitePlace F → ℂ) → (InfinitePlace F → ℂ) :=
    fun z w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w : ℂ)
  let z₀ : InfinitePlace F → ℂ := fun w ↦ (τ₀ w : ℂ)
  have hz₀ : z₀ ∈ halfSpaceSet F := fun w ↦ (τ₀ w).im_pos
  have hcont : ContinuousAt mob z₀ := (analyticAt_gl2Plus_mobius hg_pos hz₀).continuousAt
  have hmob_of (z : InfinitePlace F → ℂ) :
      (fun w ↦ UpperHalfPlane.ofComplex (mob z w)) = g • fun w ↦ UpperHalfPlane.ofComplex (z w) :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos
      ((g • fun v ↦ UpperHalfPlane.ofComplex (z v)) w).im_pos
  have hz₀_of : (fun w ↦ UpperHalfPlane.ofComplex (z₀ w)) = τ₀ :=
    funext fun w ↦ UpperHalfPlane.ofComplex_apply_of_im_pos (τ₀ w).im_pos
  have hmem : mob z₀ ∈ {z ∈ halfSpaceSet F |
      LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO (fun w ↦ UpperHalfPlane.ofComplex (z w))) V} :=
    ⟨fun w ↦ ((g • fun v ↦ UpperHalfPlane.ofComplex (z₀ v)) w).im_pos, by
      rw [hmob_of z₀, hz₀_of]; exact hτ₀⟩
  filter_upwards [isOpen_halfSpaceSet.mem_nhds hz₀,
    hcont.preimage_mem_nhds ((isOpen_yOrbUnrComplexPt_landsIn U 𝔫 o φO hφO V).mem_nhds hmem)] with z hz hΩ
  exact ⟨hz, by simpa only [hmob_of z] using hΩ.2⟩

/-- `LandsIn` transport between `yOrbUnrComplexPt` and `orbitBasePt`. -/
lemma landsIn_yOrbUnr_toBase_iff {P : PolarizationData F} {p m_aux : ℕ} [Fact p.Prime]
    [NeZero m_aux] {hpm : ¬ p ∣ m_aux} (U : S7CommonUnramifiedSetup P p m_aux hpm)
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫)
    (φO : U.S.OUnr →+* ℂ) (hφO : φO.comp U.S.toUnr = U.G.ιO)
    (U_Z : (orbitBaseScheme U.G 𝔫 (orbitBaseClass 𝔫 o)).Opens) (τ : HilbertHalfSpace F) :
    LandsIn (yOrbUnrComplexPt U 𝔫 o φO hφO τ)
        (yOrbUnrToGlobal U 𝔫 o ⁻¹ᵁ (yOrbToBaseμ U.G 𝔫 (orbitBaseClass 𝔫 o) ⁻¹ᵁ U_Z)) ↔
      LandsIn (orbitBasePt U.G 𝔫 (orbitBaseClass 𝔫 o) τ) U_Z := by
  rw [← Scheme.Hom.comp_preimage, landsIn_preimage, ← Category.assoc,
    yOrbUnrComplexPt_toGlobal, yOrbComplexPt_toBase]

private lemma eqToHom_map_app_qep {Y : Scheme.{0}} {M₁ M₂ : Y.Modules} (h : M₁ = M₂)
    {U V : Y.Opens} (i : V ⟶ U) (x : Γ(M₁, U)) :
    M₂.presheaf.map i.op ((eqToHom h).app U x) = (eqToHom h).app V (M₁.presheaf.map i.op x) := by
  subst h; rfl

/-- Converts a restricted section relation on `W₁ ≤ E := p_L ⁻¹ᵁ V` (from
`SheetSectionRatio.exists_chart_and_local_section_rel`) into `FactorSectionRel`. -/
lemma factorSectionRel_of_res {U' W S : Scheme.{0}} (ω : InvertibleSheaf U') (L : InvertibleSheaf S)
    (p_ω : W ⟶ U') (p_L : W ⟶ S)
    (e : (InvertibleSheaf.pullback p_ω).obj ω ≅ (InvertibleSheaf.pullback p_L).obj L)
    (k : ℕ) (s : Γ((TauCeti.tensorPow ω k).obj, ⊤))
    (V : S.Opens) (σ : Γ(L.obj, V))
    (W₁ : W.Opens) (hW₁E : W₁ ≤ p_L ⁻¹ᵁ V) (A B : Γ(W, W₁))
    (hE_top : p_L ⁻¹ᵁ V ≤ p_ω ⁻¹ᵁ ⊤)
    (hrel : A • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hW₁E).op
          ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
            (homOfLE hE_top).op
            ((TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
              ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
                ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
                  (p_ω ⁻¹ᵁ ⊤)
                  (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s))))) =
        B • (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hW₁E).op
          (sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
            ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app (p_L ⁻¹ᵁ V)
              (p_L.pullbackSectionsLE L.obj V (p_L ⁻¹ᵁ V) le_rfl σ)))) :
    FactorSectionRel ω L p_ω p_L e k s V σ W₁ (hW₁E.trans hE_top) hW₁E A B := by
  unfold FactorSectionRel
  let x₀ := (TauCeti.tensorPowMapIso e k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
    ((monoidalTensorPowIso (InvertibleSheaf.pullback p_ω) ω k).hom.hom.app (p_ω ⁻¹ᵁ ⊤)
      ((eqToHom (InvertibleSheaf.pullback_obj_obj p_ω (TauCeti.tensorPow ω k)).symm).app
        (p_ω ⁻¹ᵁ ⊤)
        (p_ω.pullbackSectionsLE (TauCeti.tensorPow ω k).obj ⊤ (p_ω ⁻¹ᵁ ⊤) le_rfl s)))
  have hl : (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
        (homOfLE hW₁E).op
        ((TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
          (homOfLE hE_top).op x₀) =
      (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
        (homOfLE (hW₁E.trans hE_top)).op x₀ := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]; rfl
  have hr : (TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj L) k).obj.presheaf.map
        (homOfLE hW₁E).op
        (sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
          ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app (p_L ⁻¹ᵁ V)
            (p_L.pullbackSectionsLE L.obj V (p_L ⁻¹ᵁ V) le_rfl σ))) =
      sectionTensorPow ((InvertibleSheaf.pullback p_L).obj L) k
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L L).symm).app W₁
          (p_L.pullbackSectionsLE L.obj V W₁ hW₁E σ)) := by
    rw [map_sectionTensorPow]
    congr 1
    rw [eqToHom_map_app_qep, Scheme.Hom.presheaf_map_pullbackSectionsLE]
  exact (hl ▸ hr ▸ hrel)

/-- Nonvanishing of the pulled-back `k`-th tensor power of `gluedLocalMinor` at `ηSub_unconditional`
whenever `rmSlash1MinorFn (γ_j * g_q) m τ ≠ 0`. -/
lemma pullbackSectionsLE_factorMinor_ne_zero
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F)
    (hθ : LandsIn (((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
      (factorCrossMat P p 𝔫 o j • (g_q • τ)))
      (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0))
    (k : ℕ)
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (hm_ne : rmSlash1MinorFn (mkTrueSetup P p 𝔫).G (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)
      (factorCrossMat P p 𝔫 o j * g_q) m τ ≠ 0)
    (hηE : LandsIn (ηSub_unconditional P p 𝔫 o q g_q φO hφO τ)
      (factorToUnramifiedAbelian (mkTrueSetup P p 𝔫) 𝔫 (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j ⁻¹ᵁ
        rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0)) :
    let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
    let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
    let p_L := factorToUnramifiedAbelian U 𝔫 H_lin o q j
    let E := p_L ⁻¹ᵁ rmThetaOpen X 0
    let η := ηSub_unconditional P p 𝔫 o q g_q φO hφO τ
    let L' := TauCeti.tensorPow ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) k
    haveI : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
      Fintype.finite (U.G.instFin1 c_j)
    η.pullbackSectionsLE L'.obj E ⊤ ((landsIn_iff_preimage_eq_top_gen η E).mp hηE).ge
      (sectionTensorPow ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) k
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L (rmHodgeLine X)).symm).app E
          (p_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) E le_rfl
            (gluedLocalMinor X 0 m)))) ≠ 0 := by
  intro U H_lin c_j X p_L E η L'
  have : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
    Fintype.finite (U.G.instFin1 c_j)
  let γ_j := factorCrossMat P p 𝔫 o j
  let z_L := X.ηU (γ_j • (g_q • τ))
  have hz : η ≫ p_L = z_L := by
    dsimp only [p_L, η, z_L, γ_j, U, H_lin, X, c_j]
    rw [factorToUnramifiedAbelian_trueSetup_eq, ← Category.assoc,
      ηSub_unconditional_comp_subOpenToOrbAbelian, yOrbAbelianComplexPt_comp_orbToAbelian,
      ← factorCrossMat_smul P p 𝔫 o j]
  have hV : (⊤ : (Spec (.of ℂ)).Opens) ≤ z_L ⁻¹ᵁ rmThetaOpen X 0 :=
    ((landsIn_iff_preimage_eq_top_gen _ _).mp hθ).ge
  have hη_le : (⊤ : (Spec (.of ℂ)).Opens) ≤ η ⁻¹ᵁ E :=
    ((landsIn_iff_preimage_eq_top_gen η E).mp hηE).ge
  intro h0
  let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange z_L).toOver.hom :=
    smooth_baseChange _ g _
  let _ : New.AddObj ((rmAbelianScheme X).baseChange z_L).toOver :=
    New.pullbackAddObj (A := X.A_U) z_L
  let t_L0 : (InvertibleSheaf.pullback z_L).obj (rmHodgeLine X) ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ z_L ≪≫
      (hodgeLineComplexIso (X.u (γ_j • (g_q • τ)))
        (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (γ_j • (g_q • τ))) g
        Geometry.Compactification.card_infinitePlace_eq_finrank).symm
  let T₂ : (InvertibleSheaf.pullback η).obj ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) ≅
      𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    (InvertibleSheaf.pullbackComp η p_L).app (rmHodgeLine X) ≪≫
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (rmHodgeLine X)) hz) ≪≫ t_L0
  have hev0 : evalTrivPow η ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) T₂ k E hη_le
      (sectionTensorPow ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)) k
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L (rmHodgeLine X)).symm).app E
          (p_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) E le_rfl
            (gluedLocalMinor X 0 m)))) = 0 := by
    dsimp only [evalTrivPow]
    rw [h0, map_zero, map_zero]
    rfl
  have hev_pow := evalTrivPow_sectionTensorPow η ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X))
    T₂ k E hη_le ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L (rmHodgeLine X)).symm).app E
      (p_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) E le_rfl
        (gluedLocalMinor X 0 m)))
  have hpc := pullbackComp_eqToIso_app_pullbackSectionsLE η p_L z_L hz (rmHodgeLine X)
    (rmThetaOpen X 0) hV E le_rfl hη_le (gluedLocalMinor X 0 m)
  let σ_η : Γ(Spec (.of ℂ), ⊤) := T₂.hom.hom.app ⊤
    ((eqToHom (InvertibleSheaf.pullback_obj_obj η
        ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X))).symm).app ⊤
      (η.pullbackSectionsLE ((InvertibleSheaf.pullback p_L).obj (rmHodgeLine X)).obj E ⊤ hη_le
        ((eqToHom (InvertibleSheaf.pullback_obj_obj p_L (rmHodgeLine X)).symm).app E
          (p_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) E le_rfl
            (gluedLocalMinor X 0 m)))))
  let σ_top : Γ(Spec (.of ℂ), ⊤) := t_L0.hom.hom.app ⊤
    ((eqToHom (InvertibleSheaf.pullback_obj_obj z_L (rmHodgeLine X)).symm).app ⊤
      (z_L.pullbackSectionsLE (rmHodgeLine X).obj (rmThetaOpen X 0) ⊤ hV
        (gluedLocalMinor X 0 m)))
  have hσ : σ_η = σ_top := by
    change t_L0.hom.hom.app ⊤ ((((InvertibleSheaf.pullbackComp η p_L).app (rmHodgeLine X) ≪≫
      eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (rmHodgeLine X)) hz)).hom.hom.app ⊤) _) = _
    rw [hpc]
  have hpow_z : ∀ (z : Γ(Spec (.of ℂ), ⊤)) (n : ℕ),
      fromUnitSpecℂ ((z ^ n : Γ(Spec (.of ℂ), ⊤)) : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
        (fromUnitSpecℂ (z : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) ^ n := by
    intro z n; induction n with
    | zero => rw [pow_zero, pow_zero]; exact fromUnitSpecℂ_one
    | succ n ih => rw [pow_succ, pow_succ, fromUnitSpecℂ_mul, ih]
  have hpow0 : (fromUnitSpecℂ (σ_top : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) ^ k = 0 := by
    have hEq : σ_η ^ k = (0 : Γ(Spec (.of ℂ), ⊤)) := hev_pow.symm.trans hev0
    rw [hσ] at hEq
    have hfrom0 : fromUnitSpecℂ (0 : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) = 0 := by
      have h := fromUnitSpecℂ_toSpecℂ_smul 0 (0 : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))
      rwa [smul_zero, zero_mul] at h
    have h1 := congrArg (fun x : Γ(Spec (.of ℂ), ⊤) ↦
      fromUnitSpecℂ (x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤))) hEq
    exact ((hpow_z σ_top k).symm.trans h1).trans hfrom0
  have hσ_val : fromUnitSpecℂ (σ_top : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤)) =
      (automorphyFactor 1 γ_j (g_q • τ))⁻¹ * rmSlash1MinorFn U.G c_j γ_j m (g_q • τ) := by
    have hmin := fromUnitSpecℂ_gluedLocalMinor_eq_inv_automorphy_mul_rmSlash1MinorFn
      U c_j γ_j m (g_q • τ) hθ hV
    dsimp only at hmin
    refine Eq.trans ?_ hmin
    congr 2
  rw [hσ_val] at hpow0
  have hm_j_ne : rmSlash1MinorFn U.G c_j γ_j m (g_q • τ) ≠ 0 := by
    intro h0'
    have h := automorphyFactor_one_mul_rmSlash1MinorFn U.G c_j
      (factorCrossMat_mem_GL2Plus P p 𝔫 o j) hg_q m τ
    rw [h0', mul_zero] at h
    exact hm_ne h.symm
  exact pow_ne_zero k (mul_ne_zero (inv_ne_zero (automorphyFactor_one_ne_zero γ_j (g_q • τ))) hm_j_ne) hpow0

/-- Convergent `q`-series for `K ^ k * evalViaTriv₁ (η_unr_unconditional ...) (liftTriv₁ ... cuspGlobTriv₁) k t`
via `OrbComplexEvalHodgeCore` and `HodgeOrbitQSeries`. -/
lemma evalViaTriv₁_cuspGlob_exists_convergentQSeries
    (hg : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (q : Quotient (cuspDiaSetoid p 𝔫))
    {g_q : GL (Fin 2) F} (hg_q : g_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (K : ℂ) (k : ℕ)
    (t : Γ((TauCeti.tensorPow (hodgeOfPkg (pkgHT_unconditional P p 𝔫 hg)).ω k).obj, ⊤)) :
    let U := mkTrueSetup P p 𝔫; let pkg := mkPrimeToPCuspPackage p 𝔫
    let o := orbIdx pkg q; let q₀ := compQ pkg q
    ∃ (M_q : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (Qs : FormalQSeries F M_q ℂ),
      IsConvergentQSeries Qs
        (fun τ ↦ K ^ k *
          evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
            (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
              (trueCoverGluedHodgeSheaf P p 𝔫)
              (hη_p_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
              (cuspGlobTriv₁ P p 𝔫 o q₀ g_q τ)) k t) := by
  intro U pkg o q₀
  let pkgHT := pkgHT_unconditional P p 𝔫 hg
  let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
  let C₀ := (evalDataGlob_core hg P p 𝔫).ofCanonicalEmbedding (hg := hg) U 𝔫 pkgHT.Q.toPow.toQuot
    H_lin.ω_glob H_lin.lin_glob pkgHT.m pkgHT.hm φO hφO
  let c_cl := (pkg.rep q).cl
  let γ : GL (Fin 2) F := classCrossMat P p 𝔫 c_cl * g_q
  let A_c : ℂ := ((normFactorScale P (orbitBaseClass 𝔫 o))⁻¹ * discrScale F) ^ Module.finrank ℚ F
  have hγ : γ ∈ GL2Plus F := mul_mem (classCrossMat_mem_GL2Plus P p 𝔫 c_cl) hg_q
  obtain ⟨M_q, Qs, hQs⟩ := exists_isConvergentQSeries_slash_evalHodgeRaw hg C₀ k t c_cl hγ
  refine ⟨M_q, FormalQSeries.constHom ((K * A_c) ^ k) * Qs, ?_⟩
  have hsc := hasSum_formalQSeries_mul (isConvergentQSeries_constHom (M := M_q) ((K * A_c) ^ k)) hQs
  intro τ
  have hev := evalViaTriv₁_cuspGlob_eq_evalHodgeRaw_core hg P p 𝔫 c_cl
    o (orbIdx_eq_orbitIdxOfClass_rep pkg q) q₀ (compQ_eq_orbitQOfClass_rep pkg q)
    hg_q φO hφO k t τ
  dsimp only at hev
  have hval : (K * A_c) ^ k * slash (k : ℤ) γ (evalHodgeRaw C₀ k t c_cl) τ =
      K ^ k * evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
        (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
          (trueCoverGluedHodgeSheaf P p 𝔫)
          (hη_p_unconditional P p 𝔫 o q₀ g_q φO hφO τ)
          (cuspGlobTriv₁ P p 𝔫 o q₀ g_q τ)) k t := by
    rw [hev]
    change (K * A_c) ^ k * (automorphyFactor (k : ℤ) γ τ * evalHodgeRaw C₀ k t c_cl (γ • τ)) = _
    rw [automorphyFactor_natCast_eq_pow k γ τ, mul_pow K A_c k, mul_pow A_c _ k]; ring
  simpa only [hval] using hsc τ

end ComplexNhdAndMinor

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
