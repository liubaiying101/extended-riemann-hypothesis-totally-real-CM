module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.GluedLinEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinOne

/-!
# Pointwise Evaluation of `trueCoverGluedHodgeLin` on Orbit Sheets (`GlobalEval/PointSheetEval`)

Pulls `GluedLinEval.trueCoverGluedHodgeLin_sheet_comm` to any complex point
`x : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section PointwiseSheetEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

private lemma eqToHom_pullbackComp_inv_ps {X Y Z : Scheme.{0}} {f₁ f₂ : Y ⟶ Z} (hf : f₁ = f₂)
    (g : X ⟶ Y) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp g f₁).inv.app L ≫
        (InvertibleSheaf.pullback g).map (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) hf)) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (g ≫ ·) hf)) ≫
        (InvertibleSheaf.pullbackComp g f₂).inv.app L := by
  subst hf; simp

/-- Pointwise evaluation of `trueCoverGluedHodgeLin` at any `x : Spec ℂ ⟶ yOrbAbelianOpenμ`
lifted into sheet `(o, q)` via `sheetIncl`. -/
theorem trueCoverGluedHodgeLin_point_eval (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫)
    (x : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)).toScheme) :
    let U := mkTrueSetup P p 𝔫
    let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
    let σ₀ := yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    let q' := trueCoverActQ P p 𝔫 o g⁻¹ q
    let h_orb := (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹
    let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
    (InvertibleSheaf.pullbackComp (x ≫ sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom).inv.app ω_glob ≫
        (InvertibleSheaf.pullback (x ≫ sheetIncl P p 𝔫 o q)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
        (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app ω_glob ≫
        (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
          (by rw [Category.assoc, sheetIncl_act, ← Category.assoc])) ≫
        (InvertibleSheaf.pullbackComp (x ≫ (σ₀ h_orb⁻¹).asIso.hom) (sheetIncl P p 𝔫 o q')).inv.app ω_glob ≫
        (InvertibleSheaf.pullback (x ≫ (σ₀ h_orb⁻¹).asIso.hom)).map (sheetGlueIso P p 𝔫 o q').hom ≫
        (InvertibleSheaf.pullbackComp x (σ₀ h_orb⁻¹).asIso.hom).inv.app (orbitω₀ U o) ≫
        (InvertibleSheaf.pullback x).map (linωInvHom (orbitLin₀ U o) h_orb) := by
  intro U σ_glob σ₀ q' h_orb ω_glob
  have hsh := congrArg (InvertibleSheaf.pullback x).map (trueCoverGluedHodgeLin_sheet_comm P p 𝔫 g o q)
  simp only [Functor.map_comp] at hsh
  have hnat1 : (InvertibleSheaf.pullback (x ≫ sheetIncl P p 𝔫 o q)).map
        (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
      (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app ω_glob =
    (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app
        ((InvertibleSheaf.pullback (σ_glob g⁻¹).asIso.hom).obj ω_glob) ≫
      (InvertibleSheaf.pullback x).map ((InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).map
        (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g)) :=
    ((InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv).naturality _
  have hnat2 : (InvertibleSheaf.pullback (x ≫ (σ₀ h_orb⁻¹).asIso.hom)).map (sheetGlueIso P p 𝔫 o q').hom ≫
      (InvertibleSheaf.pullbackComp x (σ₀ h_orb⁻¹).asIso.hom).inv.app (orbitω₀ U o) =
    (InvertibleSheaf.pullbackComp x (σ₀ h_orb⁻¹).asIso.hom).inv.app
        ((InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q')).obj ω_glob) ≫
      (InvertibleSheaf.pullback x).map ((InvertibleSheaf.pullback (σ₀ h_orb⁻¹).asIso.hom).map
        (sheetGlueIso P p 𝔫 o q').hom) :=
    ((InvertibleSheaf.pullbackComp x (σ₀ h_orb⁻¹).asIso.hom).inv).naturality _
  have ha1 := invertiblePullback_assoc_inv x (sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom ω_glob
  have ha2 := invertiblePullback_assoc_inv x (σ₀ h_orb⁻¹).asIso.hom (sheetIncl P p 𝔫 o q') ω_glob
  calc (InvertibleSheaf.pullbackComp (x ≫ sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom).inv.app ω_glob ≫
        ((InvertibleSheaf.pullback (x ≫ sheetIncl P p 𝔫 o q)).map
            (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
          (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app ω_glob) ≫
        (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom
      = ((InvertibleSheaf.pullbackComp (x ≫ sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom).inv.app ω_glob ≫
          (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q)).inv.app
            ((InvertibleSheaf.pullback (σ_glob g⁻¹).asIso.hom).obj ω_glob)) ≫
        (InvertibleSheaf.pullback x).map ((InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g)) ≫
        (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom := by
          rw [hnat1]; simp only [Category.assoc]
    _ = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob) (Category.assoc ..)) ≫
        (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q ≫ (σ_glob g⁻¹).asIso.hom)).inv.app ω_glob ≫
        ((InvertibleSheaf.pullback x).map
            ((InvertibleSheaf.pullbackComp (sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom).inv.app ω_glob) ≫
          (InvertibleSheaf.pullback x).map ((InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).map
            (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g)) ≫
          (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q).hom) := by
          have ha1' := congrArg (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
            (Category.assoc ..)) ≫ ·) ha1
          simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at ha1'
          rw [← ha1']; simp only [Category.assoc]
    _ = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob) (Category.assoc ..)) ≫
        ((InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q ≫ (σ_glob g⁻¹).asIso.hom)).inv.app ω_glob ≫
          (InvertibleSheaf.pullback x).map (eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
            (sheetIncl_act P p 𝔫 g o q)))) ≫
        (InvertibleSheaf.pullback x).map
          ((InvertibleSheaf.pullbackComp (σ₀ h_orb⁻¹).asIso.hom (sheetIncl P p 𝔫 o q')).inv.app ω_glob) ≫
        (InvertibleSheaf.pullback x).map
          ((InvertibleSheaf.pullback (σ₀ h_orb⁻¹).asIso.hom).map (sheetGlueIso P p 𝔫 o q').hom) ≫
        (InvertibleSheaf.pullback x).map (linωInvHom (orbitLin₀ U o) h_orb) := by
          rw [hsh]; simp only [Category.assoc]; rfl
    _ = eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
          (by rw [Category.assoc, sheetIncl_act, ← Category.assoc])) ≫
        (InvertibleSheaf.pullbackComp (x ≫ (σ₀ h_orb⁻¹).asIso.hom) (sheetIncl P p 𝔫 o q')).inv.app ω_glob ≫
        ((InvertibleSheaf.pullbackComp x (σ₀ h_orb⁻¹).asIso.hom).inv.app
            ((InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q')).obj ω_glob) ≫
          (InvertibleSheaf.pullback x).map
            ((InvertibleSheaf.pullback (σ₀ h_orb⁻¹).asIso.hom).map (sheetGlueIso P p 𝔫 o q').hom)) ≫
        (InvertibleSheaf.pullback x).map (linωInvHom (orbitLin₀ U o) h_orb) := by
          rw [eqToHom_pullbackComp_inv_ps (sheetIncl_act P p 𝔫 g o q) x ω_glob,
            Category.assoc (eqToHom _), reassoc_of% ha2]
          simp only [eqToHom_trans_assoc, Category.assoc]
    _ = _ := by rw [← hnat2]; simp only [Category.assoc]

end PointwiseSheetEval

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
