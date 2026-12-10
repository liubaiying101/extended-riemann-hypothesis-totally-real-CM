module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdQExpDef
public import Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp.StdThetaGeom
import Mathlib.Tactic.HaveI

/-!
# Complex Fiber Comparison for `evalHodgeRaw` at Standard `∞` (`StdHodgeCoh`)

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

section PullbackCoherence

lemma pullbackComp_inv_map_eqToHom {X Y Z : Scheme.{0}} (g : X ⟶ Y) {f₁ f₂ : Y ⟶ Z}
    (hf : f₁ = f₂) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g f₁).inv.app L ≫
        (InvertibleSheaf.pullback g).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).inv.app L := by
  subst hf; simp

lemma pullback_map_eqToHom_pullbackComp_hom {X Y Z : Scheme.{0}} (g : X ⟶ Y)
    {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullback g).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).hom.app L =
      (InvertibleSheaf.pullbackComp g f₁).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) := by
  subst hf; simp

lemma pullbackComp_hom_congr {X Y Z : Scheme.{0}} {g₁ g₂ : X ⟶ Y} (hg : g₁ = g₂)
    (f : Y ⟶ Z) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g₁ f).hom.app L =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ((InvertibleSheaf.pullback f).obj L)) hg) ≫
        (InvertibleSheaf.pullbackComp g₂ f).hom.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (· ≫ f) hg.symm)) := by
  subst hg; simp

lemma pullback_factor_iso_eq {X W Z Y₁ Y₂ : Scheme.{0}}
    (η : X ⟶ W) (f : W ⟶ Z) (j₁ : Z ⟶ Y₁) (j₂ : Z ⟶ Y₂)
    (L₁ : InvertibleSheaf Y₁) (L₂ : InvertibleSheaf Y₂)
    (e_Z : (InvertibleSheaf.pullback j₁).obj L₁ ≅ (InvertibleSheaf.pullback j₂).obj L₂) :
    (InvertibleSheaf.pullbackComp η (f ≫ j₁)).inv.app L₁ ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp f j₁).inv.app L₁) ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullback f).map e_Z.hom) ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp f j₂).hom.app L₂) ≫
        (InvertibleSheaf.pullbackComp η (f ≫ j₂)).hom.app L₂ =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) (Category.assoc η f j₁).symm) ≫
        (InvertibleSheaf.pullbackComp (η ≫ f) j₁).inv.app L₁ ≫
        (InvertibleSheaf.pullback (η ≫ f)).map e_Z.hom ≫
        (InvertibleSheaf.pullbackComp (η ≫ f) j₂).hom.app L₂ ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) (Category.assoc η f j₂)) := by
  have ha1 : (InvertibleSheaf.pullbackComp η (f ≫ j₁)).inv.app L₁ ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp f j₁).inv.app L₁) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) (Category.assoc η f j₁).symm) ≫
        (InvertibleSheaf.pullbackComp (η ≫ f) j₁).inv.app L₁ ≫
        (InvertibleSheaf.pullbackComp η f).inv.app ((InvertibleSheaf.pullback j₁).obj L₁) := by
    have h := congrArg
      (fun u ↦ eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) (Category.assoc η f j₁).symm) ≫
        (InvertibleSheaf.pullbackComp (η ≫ f) j₁).inv.app L₁ ≫ u ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullbackComp f j₁).inv.app L₁))
      (invertiblePullback_assoc η f j₁ L₁)
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      Iso.inv_hom_id_app_assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    have hid : (InvertibleSheaf.pullback η).map
        (𝟙 ((InvertibleSheaf.pullback j₁ ⋙ InvertibleSheaf.pullback f).obj L₁)) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    rw [hid] at h
    exact h.symm.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _)))
  have hnat : (InvertibleSheaf.pullbackComp η f).inv.app ((InvertibleSheaf.pullback j₁).obj L₁) ≫
        (InvertibleSheaf.pullback η).map ((InvertibleSheaf.pullback f).map e_Z.hom) =
      (InvertibleSheaf.pullback (η ≫ f)).map e_Z.hom ≫
        (InvertibleSheaf.pullbackComp η f).inv.app ((InvertibleSheaf.pullback j₂).obj L₂) :=
    ((InvertibleSheaf.pullbackComp η f).inv.naturality e_Z.hom).symm
  rw [reassoc_of% ha1, reassoc_of% hnat, reassoc_of% (invertiblePullback_assoc η f j₂ L₂),
    Iso.inv_hom_id_app, Category.comp_id]

lemma pullback_iso_congr {X Z Y₁ Y₂ : Scheme.{0}} {h₁ h₂ : X ⟶ Z} (hh : h₁ = h₂)
    (j₁ : Z ⟶ Y₁) (j₂ : Z ⟶ Y₂) (L₁ : InvertibleSheaf Y₁) (L₂ : InvertibleSheaf Y₂)
    (e_Z : (InvertibleSheaf.pullback j₁).obj L₁ ≅ (InvertibleSheaf.pullback j₂).obj L₂) :
    (InvertibleSheaf.pullbackComp h₁ j₁).inv.app L₁ ≫
        (InvertibleSheaf.pullback h₁).map e_Z.hom ≫
        (InvertibleSheaf.pullbackComp h₁ j₂).hom.app L₂ =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) (congrArg (· ≫ j₁) hh)) ≫
        (InvertibleSheaf.pullbackComp h₂ j₁).inv.app L₁ ≫
        (InvertibleSheaf.pullback h₂).map e_Z.hom ≫
        (InvertibleSheaf.pullbackComp h₂ j₂).hom.app L₂ ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) (congrArg (· ≫ j₂) hh.symm)) := by
  subst hh; simp

lemma hodgeTriv_eqToHom_pullback {S : Scheme.{0}} (L : InvertibleSheaf S)
    {q₁ q₂ : Spec (.of ℂ) ⟶ S} (hq : q₁ = q₂)
    (t₂ : (InvertibleSheaf.pullback q₂).obj L ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))))
    (V : S.Opens) (hV₁ : ⊤ ≤ q₁ ⁻¹ᵁ V) (hV₂ : ⊤ ≤ q₂ ⁻¹ᵁ V) (σ : Γ(L.obj, V)) :
    (eqToIso (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hq) ≪≫ t₂).hom.hom.app ⊤
        (q₁.pullbackSectionsLE L.obj V ⊤ hV₁ σ) =
      t₂.hom.hom.app ⊤ (q₂.pullbackSectionsLE L.obj V ⊤ hV₂ σ) := by
  subst hq; simp

end PullbackCoherence

section FiberComparison

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma classCrossMat_inv_smul (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (c : NarrowClassGroup F) (τ : HilbertHalfSpace F) :
    (classCrossMat P p 𝔫 c)⁻¹ • τ = stdCuspMat P p 𝔫 c • τ := by
  have h1 : classCrossMat P p 𝔫 c • (stdCuspMat P p 𝔫 c • τ) = τ := by
    rw [classCrossMat_smul P p 𝔫 c, stdCuspMat, ← gl2_mul_smul, mul_inv_cancel, one_smul]
  calc (classCrossMat P p 𝔫 c)⁻¹ • τ
      = (classCrossMat P p 𝔫 c)⁻¹ • (classCrossMat P p 𝔫 c • (stdCuspMat P p 𝔫 c • τ)) := by rw [h1]
    _ = stdCuspMat P p 𝔫 c • τ := by rw [← gl2_mul_smul, inv_mul_cancel, one_smul]

lemma hodgeTriv_transport_eq {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F}
    {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {q₁ : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (τ : HilbertHalfSpace F) (hq : q₁ = X.ηU τ)
    (h0₁ : ((rmAbelianScheme X).baseChange q₁).zeroSection =
      ((transportUniformisation (A := X.A_U) hq.symm (X.u τ)).expMap 0).left)
    (hg₁ : Fintype.card (InfinitePlace F) = Module.finrank ℚ F) :
    let g := Module.finrank ℚ F
    letI : New.AddObj ((rmAbelianScheme X).baseChange q₁).toOver := liftAddObjRM X q₁
    letI : New.AddObj ((rmAbelianScheme X).baseChange (X.ηU τ)).toOver := liftAddObjRM X (X.ηU τ)
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
    haveI := smooth_baseChange (rmAbelianScheme X) g q₁
    haveI := smooth_baseChange (rmAbelianScheme X) g (X.ηU τ)
    (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ q₁).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := X.A_U) hq.symm (X.u τ)) h0₁ g hg₁).inv =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine X)) hq) ≫
        (globalHodgeLinePullbackIso X.U_ab.toScheme (rmAbelianScheme X) g ℂ (X.ηU τ)).hom ≫
        (hodgeLineComplexIso (X.u τ) (rmZeroSectionEq X τ) g (rmCardInfinitePlace F)).inv := by
  subst hq
  dsimp only [transportUniformisation]
  rw [eqToHom_refl, Category.id_comp]
  rfl

lemma hodgeTriv_class_eqToHom (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) {c₁ c₂ : NarrowClassGroup F} (hc : c₁ = c₂)
    {W : Scheme.{0}} (η : Spec (.of ℂ) ⟶ W)
    (u₁ : W ⟶ ((mkTrueSetup P p 𝔫).G.X c₁).U_ab.toScheme)
    (u₂ : W ⟶ ((mkTrueSetup P p 𝔫).G.X c₂).U_ab.toScheme)
    (hu : u₁ ≫ eqToHom (congrArg (fun c' ↦ ((mkTrueSetup P p 𝔫).G.X c').U_ab.toScheme) hc) = u₂)
    (τ : HilbertHalfSpace F)
    (h₁ : η ≫ u₁ = ((mkTrueSetup P p 𝔫).G.X c₁).ηU τ)
    (h₂ : η ≫ u₂ = ((mkTrueSetup P p 𝔫).G.X c₂).ηU τ)
    (h0₂ : ((rmAbelianScheme ((mkTrueSetup P p 𝔫).G.X c₂)).baseChange (η ≫ u₂)).zeroSection =
      ((transportUniformisation (A := ((mkTrueSetup P p 𝔫).G.X c₂).A_U) h₂.symm
        (((mkTrueSetup P p 𝔫).G.X c₂).u τ)).expMap 0).left)
    (hg₂ : Fintype.card (InfinitePlace F) = Module.finrank ℚ F) :
    let U := mkTrueSetup P p 𝔫; let g := Module.finrank ℚ F
    letI := liftAddObjRM (U.G.X c₁) ((U.G.X c₁).ηU τ)
    letI := liftAddObjRM (U.G.X c₂) (η ≫ u₂)
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₁)).toOver.hom := (U.G.X c₁).relDim
    haveI : SmoothOfRelativeDimension g (rmAbelianScheme (U.G.X c₂)).toOver.hom := (U.G.X c₂).relDim
    haveI := smooth_baseChange (rmAbelianScheme (U.G.X c₁)) g ((U.G.X c₁).ηU τ)
    haveI := smooth_baseChange (rmAbelianScheme (U.G.X c₂)) g (η ≫ u₂)
    (InvertibleSheaf.pullback η).map (pullback_globalHodgeLine_eqToHom P p 𝔫 hc u₁).hom ≫
        (InvertibleSheaf.pullback η).map
          (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c₂))) hu)) ≫
        (InvertibleSheaf.pullbackComp η u₂).hom.app (rmHodgeLine (U.G.X c₂)) ≫
        (globalHodgeLinePullbackIso _ _ g ℂ (η ≫ u₂)).hom ≫
        (hodgeLineComplexIso (transportUniformisation (A := (U.G.X c₂).A_U) h₂.symm
          ((U.G.X c₂).u τ)) h0₂ g hg₂).inv =
      (InvertibleSheaf.pullbackComp η u₁).hom.app (rmHodgeLine (U.G.X c₁)) ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c₁))) h₁) ≫
        (globalHodgeLinePullbackIso _ _ g ℂ ((U.G.X c₁).ηU τ)).hom ≫
        (hodgeLineComplexIso ((U.G.X c₁).u τ) (rmZeroSectionEq (U.G.X c₁) τ) g (rmCardInfinitePlace F)).inv := by
  subst hc
  have hu' : u₁ = u₂ := (Category.comp_id u₁).symm.trans hu
  subst hu'
  intro U g
  let _ := U.G.instFin2 c₁
  have htr := hodgeTriv_transport_eq (U.G.X c₁) τ h₂ h0₂ hg₂
  have hid : (pullback_globalHodgeLine_eqToHom P p 𝔫 rfl u₁).hom ≫
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c₁))) hu) =
      𝟙 _ :=
    (eqToHom_trans
      (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c₁)))
        (Category.comp_id u₁).symm)
      (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (rmHodgeLine (U.G.X c₁))) hu)).trans
      (eqToHom_refl _ _)
  rw [← Functor.map_comp_assoc, hid]
  exact ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).trans
    (congrArg (_ ≫ ·) htr)


end FiberComparison

end Lib.HilbertModularForms.Silliman.ConstTerm.StandardQExp
