module

public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexFactorEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexPointSheet
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitAbelianMatch
import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.ComplexMinorEval
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Complex Factorised Weight-`k` Evaluation (`ComplexFactorEval`)

Concrete specialization of `evalViaTriv₁_factor_rel` (`ComplexFactorEvalAux.lean`) to
`canonicalFactorHodgeIso`, `cuspGlobTriv₁`, `ηSub_unconditional`, and `gluedLocalMinor`:
1. `evalViaTriv₁_cuspGlob_minor_rel`: raw `rmMoebiusMap.det * automorphyFactor⁻¹ * rmSlash1MinorFn` form.
2. `evalViaTriv₁_cuspGlob_minor_rel_detNorm`: simplified `(detNormFactor 1 γ_j)⁻¹` form via
   `rmMoebiusMap_det_mul_automorphyFactor_inv`.
3. `evalViaTriv₁_cuspGlob_minor_rel_mul`: merged `rmSlash1MinorFn U.G c_j (γ_j * γ_q) m τ` form
   for `γ_q ∈ GL2Plus F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory NumberField NumberField.InfinitePlace
  Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification.TateScheme
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.TateChartComparison
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ConcreteComplexFactorEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- **Concrete complex factorised weight-`k` relation** for `canonicalFactorHodgeIso`, `cuspGlobTriv₁`,
`ηSub_unconditional`, and `gluedLocalMinor`. -/
theorem evalViaTriv₁_cuspGlob_minor_rel
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F)
    (hθ : LandsIn (((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
      (factorCrossMat P p 𝔫 o j • (γ_q • τ)))
      (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0))
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback
      (levelCoverTrueOpenProj (mkTrueSetup P p 𝔫) 𝔫)).obj
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob) k).obj, ⊤))
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (W₁ : (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme.Opens)
    (hW₁ : W₁ ≤ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).ι ⁻¹ᵁ ⊤)
    (hW₁V : W₁ ≤ factorToUnramifiedAbelian (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j ⁻¹ᵁ
      rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0)
    (hη : LandsIn (ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ) W₁)
    (A B : Γ((levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme, W₁))
    (hrel : let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
      let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
      haveI : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
        Fintype.finite (U.G.instFin1 c_j)
      FactorSectionRel
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
        (rmHodgeLine X)
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
        (factorToUnramifiedAbelian U 𝔫 H_lin o q j)
        (canonicalFactorHodgeIso P p 𝔫 o q j).symm
        k s (rmThetaOpen X 0) (gluedLocalMinor X 0 m) W₁ hW₁ hW₁V A B) :
    let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let η := ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ
    PointFn.ofSection A (.of ℂ) η *
        evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q γ_q φO hφO τ)
          (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
            (trueCoverGluedHodgeSheaf P p 𝔫)
            (hη_p_unconditional P p 𝔫 o q γ_q φO hφO τ)
            (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)) k s =
      PointFn.ofSection B (.of ℂ) η *
        ((rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * automorphyFactor 1 γ_q τ *
          ((automorphyFactor 1 γ_j (γ_q • τ))⁻¹ * rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ))) ^ k := by
  intro U c_j γ_j η
  let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
  let X := U.G.X c_j
  let g := Module.finrank ℚ F
  let z_L := X.ηU (γ_j • (γ_q • τ))
  have : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
    Fintype.finite (U.G.instFin1 c_j)
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have : SmoothOfRelativeDimension g ((rmAbelianScheme X).baseChange z_L).toOver.hom :=
    smooth_baseChange _ g _
  let _ : New.AddObj ((rmAbelianScheme X).baseChange z_L).toOver :=
    New.pullbackAddObj (A := X.A_U) z_L
  have hηW := ηSub_unconditional_comp_subOpenToOrbAbelian P p 𝔫 o q γ_q φO hφO τ
  have hηp : (η ≫ (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι) ≫ levelCoverTrueOpenProj U 𝔫 =
      cuspGlobPt P p 𝔫 o q γ_q τ := by
    rw [ηSub_unconditional_comp_ι]; exact hη_p_unconditional P p 𝔫 o q γ_q φO hφO τ
  have hz : η ≫ factorToUnramifiedAbelian U 𝔫 H_lin o q j = z_L := by
    dsimp only [z_L, U, H_lin]
    rw [factorToUnramifiedAbelian_trueSetup_eq, ← Category.assoc, hηW,
      yOrbAbelianComplexPt_comp_orbToAbelian, ← factorCrossMat_smul P p 𝔫 o j]
  let c_sc : ℂ := (rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * automorphyFactor 1 γ_q τ
  have hc_sc : c_sc ≠ 0 :=
    mul_ne_zero (det_rmMoebiusMap_one_ne_zero γ_j (γ_q • τ)) (automorphyFactor_one_ne_zero γ_q τ)
  let t_L0 : (InvertibleSheaf.pullback z_L).obj (rmHodgeLine X) ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ z_L ≪≫
      (hodgeLineComplexIso (X.u (γ_j • (γ_q • τ)))
        (rmAbelianScheme_zeroSection_eq_expMap_zero_stage4 X (γ_j • (γ_q • τ))) g
        Geometry.Compactification.card_infinitePlace_eq_finrank).symm
  have hfib := canonicalFactorHodgeIso_comp_liftTriv₁ P p 𝔫 o q j γ_q τ η hηW
  dsimp only at hfib
  have ht : (InvertibleSheaf.pullbackComp η (factorToUnramifiedAbelian U 𝔫 H_lin o q j)).inv.app
        (rmHodgeLine X) ≫
      (InvertibleSheaf.pullback η).map (canonicalFactorHodgeIso P p 𝔫 o q j).hom ≫
      (InvertibleSheaf.pullbackComp η (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι).hom.app
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj (trueCoverGluedHodgeSheaf P p 𝔫)) ≫
      (liftTriv₁ (levelCoverTrueOpenProj U 𝔫) (trueCoverGluedHodgeSheaf P p 𝔫) hηp
        (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj (rmHodgeLine X)) hz) ≫
        t_L0.hom ≫ specCSmulHom c_sc :=
    hfib.trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm)
  have hV : (⊤ : (Spec (.of ℂ)).Opens) ≤ z_L ⁻¹ᵁ rmThetaOpen X 0 :=
    ((landsIn_iff_preimage_eq_top_gen _ _).mp hθ).ge
  have hmain := evalViaTriv₁_factor_rel_lift_smul (levelCoverTrueOpenProj U 𝔫)
    (trueCoverGluedHodgeSheaf P p 𝔫) (rmHodgeLine X) (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
    (factorToUnramifiedAbelian U 𝔫 H_lin o q j) (canonicalFactorHodgeIso P p 𝔫 o q j)
    η (η_unr_unconditional P p 𝔫 o q γ_q φO hφO τ)
    (ηSub_unconditional_comp_ι P p 𝔫 o q γ_q φO hφO τ)
    (cuspGlobPt P p 𝔫 o q γ_q τ) hηp (hη_p_unconditional P p 𝔫 o q γ_q φO hφO τ)
    (cuspGlobTriv₁ P p 𝔫 o q γ_q τ) z_L hz t_L0 c_sc hc_sc ht k s
    (rmThetaOpen X 0) hV (gluedLocalMinor X 0 m) W₁ hW₁ hW₁V hη A B hrel
  have hmin0 := fromUnitSpecℂ_gluedLocalMinor_eq_inv_automorphy_mul_rmSlash1MinorFn
    U c_j γ_j m (γ_q • τ) hθ hV
  dsimp only at hmin0
  exact hmain.trans (congrArg (fun x ↦ PointFn.ofSection B (.of ℂ) η * (c_sc * x) ^ k) hmin0)

/-- Simplified corollary of `evalViaTriv₁_cuspGlob_minor_rel` using
`rmMoebiusMap_det_mul_automorphyFactor_inv`: replaces
`(rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * (automorphyFactor 1 γ_j (γ_q • τ))⁻¹`
with `(detNormFactor 1 γ_j)⁻¹`. -/
theorem evalViaTriv₁_cuspGlob_minor_rel_detNorm
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F)
    (hθ : LandsIn (((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
      (factorCrossMat P p 𝔫 o j • (γ_q • τ)))
      (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0))
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback
      (levelCoverTrueOpenProj (mkTrueSetup P p 𝔫) 𝔫)).obj
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob) k).obj, ⊤))
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (W₁ : (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme.Opens)
    (hW₁ : W₁ ≤ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).ι ⁻¹ᵁ ⊤)
    (hW₁V : W₁ ≤ factorToUnramifiedAbelian (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j ⁻¹ᵁ
      rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0)
    (hη : LandsIn (ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ) W₁)
    (A B : Γ((levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme, W₁))
    (hrel : let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
      let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
      haveI : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
        Fintype.finite (U.G.instFin1 c_j)
      FactorSectionRel
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
        (rmHodgeLine X)
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
        (factorToUnramifiedAbelian U 𝔫 H_lin o q j)
        (canonicalFactorHodgeIso P p 𝔫 o q j).symm
        k s (rmThetaOpen X 0) (gluedLocalMinor X 0 m) W₁ hW₁ hW₁V A B) :
    let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let η := ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ
    PointFn.ofSection A (.of ℂ) η *
        evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q γ_q φO hφO τ)
          (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
            (trueCoverGluedHodgeSheaf P p 𝔫)
            (hη_p_unconditional P p 𝔫 o q γ_q φO hφO τ)
            (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)) k s =
      PointFn.ofSection B (.of ℂ) η *
        ((detNormFactor 1 γ_j)⁻¹ * automorphyFactor 1 γ_q τ *
          rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ)) ^ k := by
  intro U c_j γ_j η
  have h := evalViaTriv₁_cuspGlob_minor_rel P p 𝔫 o q j γ_q φO hφO τ hθ k s m W₁ hW₁ hW₁V hη
    A B hrel
  dsimp only at h
  have hsc : (rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det * automorphyFactor 1 γ_q τ *
      ((automorphyFactor 1 γ_j (γ_q • τ))⁻¹ * rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ)) =
      (detNormFactor 1 γ_j)⁻¹ * automorphyFactor 1 γ_q τ *
        rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ) := by
    calc _ = ((rmMoebiusMap 1 γ_j (γ_q • τ)).toLinearMap.det *
            (automorphyFactor 1 γ_j (γ_q • τ))⁻¹) * automorphyFactor 1 γ_q τ *
            rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ) := by ring
      _ = _ := by rw [rmMoebiusMap_det_mul_automorphyFactor_inv]
  exact h.trans (congrArg (fun x ↦ PointFn.ofSection B (.of ℂ) η * x ^ k) hsc)

/-- Further simplified corollary when `γ_q ∈ GL2Plus F`: merges
`automorphyFactor 1 γ_q τ * rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ)` into
`rmSlash1MinorFn U.G c_j (γ_j * γ_q) m τ`. -/
theorem evalViaTriv₁_cuspGlob_minor_rel_mul
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (j : OrbitG0 (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) × OrbitQ 𝔫)
    {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F)
    (hθ : LandsIn (((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)).ηU
      (factorCrossMat P p 𝔫 o j • (γ_q • τ)))
      (rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0))
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow ((InvertibleSheaf.pullback
      (levelCoverTrueOpenProj (mkTrueSetup P p 𝔫) 𝔫)).obj
      (trueCoverHodgeLinInput_trueSetup P p 𝔫).ω_glob) k).obj, ⊤))
    (m : Fin (Module.finrank ℚ F) →
      RMLevelIndex (P.t (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.e (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2))
        ((mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) *
          (mkTrueSetup P p 𝔫).G.r (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2) * 1))
    (W₁ : (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme.Opens)
    (hW₁ : W₁ ≤ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).ι ⁻¹ᵁ ⊤)
    (hW₁V : W₁ ≤ factorToUnramifiedAbelian (mkTrueSetup P p 𝔫) 𝔫
      (trueCoverHodgeLinInput_trueSetup P p 𝔫) o q j ⁻¹ᵁ
      rmThetaOpen ((mkTrueSetup P p 𝔫).G.X (orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2)) 0)
    (hη : LandsIn (ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ) W₁)
    (A B : Γ((levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q⟩).toScheme, W₁))
    (hrel : let U := mkTrueSetup P p 𝔫; let H_lin := trueCoverHodgeLinInput_trueSetup P p 𝔫
      let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2; let X := U.G.X c_j
      haveI : Finite (RMLevelIndex (P.t c_j) (U.G.e c_j) (U.G.r c_j * U.G.r c_j * 1)) :=
        Fintype.finite (U.G.instFin1 c_j)
      FactorSectionRel
        ((InvertibleSheaf.pullback (levelCoverTrueOpenProj U 𝔫)).obj H_lin.ω_glob)
        (rmHodgeLine X)
        (levelCoverTrueSubOpen U 𝔫 ⟨o, q⟩).ι
        (factorToUnramifiedAbelian U 𝔫 H_lin o q j)
        (canonicalFactorHodgeIso P p 𝔫 o q j).symm
        k s (rmThetaOpen X 0) (gluedLocalMinor X 0 m) W₁ hW₁ hW₁V A B) :
    let U := mkTrueSetup P p 𝔫; let c_j := orbitClass 𝔫 (orbitBaseClass 𝔫 o) j.2
    let γ_j := factorCrossMat P p 𝔫 o j
    let η := ηSub_unconditional P p 𝔫 o q γ_q φO hφO τ
    PointFn.ofSection A (.of ℂ) η *
        evalViaTriv₁ (η_unr_unconditional P p 𝔫 o q γ_q φO hφO τ)
          (liftTriv₁ (levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫))
            (trueCoverGluedHodgeSheaf P p 𝔫)
            (hη_p_unconditional P p 𝔫 o q γ_q φO hφO τ)
            (cuspGlobTriv₁ P p 𝔫 o q γ_q τ)) k s =
      PointFn.ofSection B (.of ℂ) η *
        ((detNormFactor 1 γ_j)⁻¹ * rmSlash1MinorFn U.G c_j (γ_j * γ_q) m τ) ^ k := by
  intro U c_j γ_j η
  have h := evalViaTriv₁_cuspGlob_minor_rel_detNorm P p 𝔫 o q j γ_q φO hφO τ hθ k s m W₁ hW₁ hW₁V
    hη A B hrel
  dsimp only at h
  have hsc : (detNormFactor 1 γ_j)⁻¹ * automorphyFactor 1 γ_q τ *
      rmSlash1MinorFn U.G c_j γ_j m (γ_q • τ) =
      (detNormFactor 1 γ_j)⁻¹ * rmSlash1MinorFn U.G c_j (γ_j * γ_q) m τ := by
    rw [mul_assoc, automorphyFactor_one_mul_rmSlash1MinorFn U.G c_j
      (factorCrossMat_mem_GL2Plus P p 𝔫 o j) hγ_q m τ]
  exact h.trans (congrArg (fun x ↦ PointFn.ofSection B (.of ℂ) η * x ^ k) hsc)

end ConcreteComplexFactorEval

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
