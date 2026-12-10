module

public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.ComplexLiftWire
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorFiber
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.CanonicalFactorHodgeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison.YOrbUnrClearedDenom

/-!
# Complex Point Sheet Compatibility & Section Pullback (`ComplexPointSheet`)

Connects the unconditional global lift `η_unr_unconditional` on
`(levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme` with:
1. Sheet inclusion `yOrbUnrComplexPt ≫ yTrueUnrι` on `(levelCoverTrue U 𝔫).Y'`
   (`η_unr_unconditional_comp_ι`).
2. Component open lift `ηSub_unconditional` into `(levelCoverTrueSubOpen U 𝔫 ⟨o, q₀⟩).toScheme`
   matching `yOrbAbelianComplexPt` under `subOpenToOrbAbelian` (`ηSub_unconditional_comp_ι`,
   `ηSub_unconditional_comp_subOpenToOrbAbelian`).
3. `LandsIn` and `PointFn.ofSection` pullback along `yTrueUnrι` (`landsIn_η_unr_iff`,
   `ofSection_η_unr_eq_yOrbUnr`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  New
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison

section ComplexPointSheet

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- `η_unr_unconditional` followed by `levelCoverTrueAbelianOpen.ι` equals `yOrbUnrComplexPt`
followed by the component inclusion `yTrueUnrι`. -/
theorem η_unr_unconditional_comp_ι
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι =
      yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 o φO hφO (γ_q • τ) ≫
        yTrueUnrι (mkTrueSetup P p 𝔫) 𝔫 o q₀ := by
  let U := mkTrueSetup P p 𝔫
  have hinv : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q₀⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q₀⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q₀ := by
    rw [← yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q₀⟩, Iso.inv_hom_id_assoc]
  apply pullback.hom_ext
  · change (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ levelCoverTrueToGlobal U 𝔫 =
      (yOrbUnrComplexPt U 𝔫 o φO hφO (γ_q • τ) ≫ yTrueUnrι U 𝔫 o q₀) ≫
        levelCoverTrueToGlobal U 𝔫
    rw [Category.assoc, Category.assoc, yTrueUnrι_toGlobal,
      ← Category.assoc (yOrbUnrComplexPt _ _ _ _ _ _), yOrbUnrComplexPt_toGlobal,
      ← Category.assoc _ (levelCoverTrueAbelianOpen U 𝔫).ι,
      Category.assoc (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ),
      ← show levelCoverTrueOpenProj U 𝔫 ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
        (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 from
        Scheme.Hom.resLE_comp_ι _ _,
      ← Category.assoc (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ), hη_p_unconditional]
    dsimp only [cuspGlobPt, sheetIncl]
    rw [Category.assoc, Category.assoc, hinv, ← Category.assoc, yOrbAbelianComplexPt_comp_ι]
  · have hL := hη_over_unconditional P p 𝔫 o q₀ γ_q φO hφO τ
    have hR : (yOrbUnrComplexPt U 𝔫 o φO hφO (γ_q • τ) ≫ yTrueUnrι U 𝔫 o q₀) ≫
        (levelCoverTrue U 𝔫).sY' = Spec.map (CommRingCat.ofHom φO) :=
      (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (yTrueUnrι_base U 𝔫 o q₀)).trans
          (yOrbUnrComplexPt_base U 𝔫 o φO hφO (γ_q • τ)))
    exact (Category.assoc _ _ _).trans (hL.trans hR.symm)

/-- Lift of `η_unr_unconditional` to the disjoint sheet open `(levelCoverTrueSubOpen U 𝔫 ⟨o, q₀⟩).toScheme`. -/
def ηSub_unconditional
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    Spec (.of ℂ) ⟶ (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q₀⟩).toScheme :=
  let U := mkTrueSetup P p 𝔫
  IsOpenImmersion.lift (levelCoverTrueSubOpen U 𝔫 ⟨o, q₀⟩).ι
    (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change levelCoverTrueOpenProj U 𝔫 (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ x) ∈
        yTrueSubOpenμ U.G 𝔫 ⟨o, q₀⟩
      rw [← Scheme.Hom.comp_apply, hη_p_unconditional]
      dsimp only [cuspGlobPt, sheetIncl]
      simp only [Scheme.Hom.comp_apply]
      rw [← SetLike.mem_coe, ← Scheme.Opens.range_ι]
      exact Set.mem_range_self _)

/-- `ηSub_unconditional` composes with `(levelCoverTrueSubOpen U 𝔫 ⟨o, q₀⟩).ι` to give
`η_unr_unconditional`. -/
theorem ηSub_unconditional_comp_ι
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    ηSub_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueSubOpen (mkTrueSetup P p 𝔫) 𝔫 ⟨o, q₀⟩).ι =
      η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ :=
  IsOpenImmersion.lift_fac _ _ _

/-- `ηSub_unconditional` projects along `subOpenToOrbAbelian` to `yOrbAbelianComplexPt`. -/
theorem ηSub_unconditional_comp_subOpenToOrbAbelian
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) :
    ηSub_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫ subOpenToOrbAbelian P p 𝔫 o q₀ =
      yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • τ) := by
  let U := mkTrueSetup P p 𝔫
  have : Mono (sheetIncl P p 𝔫 o q₀) := by dsimp [sheetIncl]; infer_instance
  apply (cancel_mono (sheetIncl P p 𝔫 o q₀)).mp
  rw [Category.assoc, subOpenToOrbAbelian_comp_sheetIncl, ← Category.assoc,
    ηSub_unconditional_comp_ι, hη_p_unconditional]
  rfl

/-- `LandsIn` transfer between `η_unr_unconditional ≫ ι` and `yOrbUnrComplexPt` along `yTrueUnrι`. -/
theorem landsIn_η_unr_iff
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) (V : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.Opens) :
    LandsIn (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι) V ↔
      LandsIn (yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 o φO hφO (γ_q • τ))
        (yTrueUnrι (mkTrueSetup P p 𝔫) 𝔫 o q₀ ⁻¹ᵁ V) := by
  rw [η_unr_unconditional_comp_ι]
  exact landsIn_preimage.symm

/-- Pulling back a section `a` on `V ⊆ (levelCoverTrue U 𝔫).Y'` along `yTrueUnrι` evaluates at
`yOrbUnrComplexPt` to the value of `a` at `η_unr_unconditional ≫ ι`. -/
theorem ofSection_η_unr_eq_yOrbUnr
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (hφO : φO.comp (mkTrueSetup P p 𝔫).S.toUnr = (mkTrueSetup P p 𝔫).G.ιO)
    (τ : HilbertHalfSpace F) {V : (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y'.Opens}
    (a : Γ((levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).Y', V))
    (hL : LandsIn (yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 o φO hφO (γ_q • τ))
      (yTrueUnrι (mkTrueSetup P p 𝔫) 𝔫 o q₀ ⁻¹ᵁ V)) :
    PointFn.ofSection a (.of ℂ) (η_unr_unconditional P p 𝔫 o q₀ γ_q φO hφO τ ≫
        (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι) =
      PointFn.ofSection ((yTrueUnrι (mkTrueSetup P p 𝔫) 𝔫 o q₀).app V a) (.of ℂ)
        (yOrbUnrComplexPt (mkTrueSetup P p 𝔫) 𝔫 o φO hφO (γ_q • τ)) := by
  let U := mkTrueSetup P p 𝔫
  have happ : (yTrueUnrι U 𝔫 o q₀).app V a =
      (yTrueUnrι U 𝔫 o q₀).appLE V (yTrueUnrι U 𝔫 o q₀ ⁻¹ᵁ V) le_rfl a := by
    simp [Scheme.Hom.appLE]
  rw [happ, PointFn.ofSection_appLE _ le_rfl a hL, η_unr_unconditional_comp_ι]

end ComplexPointSheet

end Lib.HilbertModularForms.Silliman.ConstTerm.ThetaMinorComparison
