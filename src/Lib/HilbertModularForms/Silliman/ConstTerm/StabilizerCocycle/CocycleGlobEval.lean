module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.GluedLinEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.Main
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitCoreEquiv
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.PointSheetEval
import Mathlib.Tactic.Group

/-!
# Global Complex Cusp-Stabilizer Fiber Evaluation

1. `specCSmulHom`, `specCSmulIso`: scalar multiplication on `𝟙_ (InvertibleSheaf (Spec ℂ))`.
2. `cuspGlobPt`, `cuspGlobTriv₁`: complex point and weight-1 fiber trivialization on
   `trueCoverGluedHodgeSheaf P p 𝔫` at any cusp `γ_q ∈ GL2Plus F` on sheet `(o, q₀)`.
3. `trueCoverGluedHodgeLin_cusp_stab_eval`: evaluates `linωInvHom g_s` on `cuspGlobTriv₁` to
   `borelSign 1 ℂ b` for `b = γ_q⁻¹ * γ_s * γ_q ∈ BorelPlus F`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section CuspGlobEval

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Scalar multiplication endomorphism on `𝟙_ (InvertibleSheaf (Spec (.of ℂ)))`. -/
def specCSmulHom (z : ℂ) :
    𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z))

private lemma specCSmulHom_mul (z₁ z₂ : ℂ) :
    specCSmulHom z₁ ≫ specCSmulHom z₂ = specCSmulHom (z₁ * z₂) := by
  apply ObjectProperty.hom_ext
  change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
    (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
  rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]

/-- Scalar multiplication automorphism on `𝟙_ (InvertibleSheaf (Spec (.of ℂ)))`. -/
def specCSmulIso (z : ℂ) (hz : z ≠ 0) :
    𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) where
  hom := specCSmulHom z
  inv := specCSmulHom z⁻¹
  hom_inv_id := by
    rw [specCSmulHom_mul, mul_inv_cancel₀ hz]
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ 1) = 𝟙 _
    rw [map_one, Scheme.Modules.globalSectionsSmul_one]
  inv_hom_id := by
    rw [specCSmulHom_mul, inv_mul_cancel₀ hz]
    apply ObjectProperty.hom_ext
    change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ 1) = 𝟙 _
    rw [map_one, Scheme.Modules.globalSectionsSmul_one]

/-- Complex point on `(yTrueAbelianOpenμ U.G 𝔫).toScheme` at cusp `γ_q` on sheet `(o, q₀)`. -/
def cuspGlobPt (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    Spec (.of ℂ) ⟶ (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme :=
  yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • τ) ≫
    sheetIncl P p 𝔫 o q₀

/-- Weight-1 complex fiber trivialization of `trueCoverGluedHodgeSheaf P p 𝔫` at `cuspGlobPt`,
scaled by `automorphyFactor 1 γ_q τ`. -/
def cuspGlobTriv₁ (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) (γ_q : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    (InvertibleSheaf.pullback (cuspGlobPt P p 𝔫 o q₀ γ_q τ)).obj
      (trueCoverGluedHodgeSheaf P p 𝔫) ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
  let x := yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • τ)
  (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q₀)).symm.app
      (trueCoverGluedHodgeSheaf P p 𝔫) ≪≫
    (InvertibleSheaf.pullback x).mapIso (sheetGlueIso P p 𝔫 o q₀) ≪≫
    orbitTriv₀ (mkTrueSetup P p 𝔫) o (γ_q • τ) ≪≫
    specCSmulIso (automorphyFactor 1 γ_q τ) (BoundaryFrame.automorphyFactor_one_ne_zero γ_q τ)

private lemma eqToHom_pb_map {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {L₁ L₂ : InvertibleSheaf Y} (φ : L₁ ⟶ L₂) :
    (InvertibleSheaf.pullback f₁).map φ ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hf) ≫
        (InvertibleSheaf.pullback f₂).map φ := by subst hf; simp

private lemma eqToHom_pbComp_fst {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    (g : Y ⟶ Z) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp f₁ g).inv.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          ((InvertibleSheaf.pullback g).obj L)) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (· ≫ g) hf)) ≫
        (InvertibleSheaf.pullbackComp f₂ g).inv.app L := by subst hf; simp

private lemma eqToHom_sheet_congr (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {q₁ q₂ : OrbitQ 𝔫} (hq : q₁ = q₂)
    (x : Spec (.of ℂ) ⟶ (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)).toScheme) :
    (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q₁)).inv.app
        (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q₁).hom =
    eqToHom (congrArg (fun q' ↦ (InvertibleSheaf.pullback (x ≫ sheetIncl P p 𝔫 o q')).obj
        (trueCoverGluedHodgeSheaf P p 𝔫)) hq) ≫
      (InvertibleSheaf.pullbackComp x (sheetIncl P p 𝔫 o q₂)).inv.app
        (trueCoverGluedHodgeSheaf P p 𝔫) ≫
      (InvertibleSheaf.pullback x).map (sheetGlueIso P p 𝔫 o q₂).hom := by subst hq; simp

private lemma orbitTriv₀_congr_τ (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {τ₁ τ₂ : HilbertHalfSpace F} (hτ : τ₁ = τ₂) :
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₁).hom =
      eqToHom (congrArg (fun t ↦ (InvertibleSheaf.pullback
        (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) t)).obj
          (orbitω₀ (mkTrueSetup P p 𝔫) o)) hτ) ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₂).hom := by subst hτ; simp

/-- **Unconditional complex weight-1 cusp-stabilizer evaluation** for `trueCoverGluedHodgeLin`. -/
theorem trueCoverGluedHodgeLin_cusp_stab_eval
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (g_s : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (hq' : trueCoverActQ P p 𝔫 o g_s⁻¹ q₀ = q₀)
    (γ_s : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hγ_s : QuotientGroup.mk (s := orbitCore (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)) γ_s =
      yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g_s⁻¹ o q₀)
    (hb : γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F)
    (τ : HilbertHalfSpace F) :
    let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
    let σ_glob := restrictAction (yTrueActμ (mkTrueSetup P p 𝔫).G 𝔫)
      (isInvariant_yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫)
    ∃ hη : cuspGlobPt P p 𝔫 o q₀ γ_q τ ≫ (σ_glob g_s⁻¹).asIso.hom =
        cuspGlobPt P p 𝔫 o q₀ γ_q (b • τ),
      (InvertibleSheaf.pullbackComp (cuspGlobPt P p 𝔫 o q₀ γ_q τ) (σ_glob g_s⁻¹).asIso.hom).inv.app
          (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback (cuspGlobPt P p 𝔫 o q₀ γ_q τ)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g_s) ≫
        (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ).hom =
      eqToHom (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj
          (trueCoverGluedHodgeSheaf P p 𝔫)) hη) ≫
        (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (borelSign 1 ℂ b))) := by
  let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o
  let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
  let σ₀ := yOrbAbelianActμ U.G 𝔫 c₀
  let h_orb := (yTrueActElem U.G 𝔫 g_s⁻¹ o q₀)⁻¹
  let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
  let α₀ : diamondOrbitSubgroup P 𝔫 c₀ := orbDiaSub U c₀ h_orb * γ_s⁻¹
  have hα₀ : α₀ ∈ orbitCore U.G 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      orbDiaSub_mk U c₀ h_orb, hγ_s]
    dsimp only [h_orb]; rw [inv_inv, mul_inv_cancel]
  have horb_mat : orbDiaMat U c₀ h_orb = (α₀ : GL (Fin 2) F) * (γ_s : GL (Fin 2) F) := by
    change (orbDiaSub U c₀ h_orb : GL (Fin 2) F) =
      ((orbDiaSub U c₀ h_orb : GL (Fin 2) F) * (γ_s : GL (Fin 2) F)⁻¹) * (γ_s : GL (Fin 2) F)
    rw [inv_mul_cancel_right]
  have hsm_b : (γ_s : GL (Fin 2) F) • (γ_q • τ) = γ_q • (b • τ) := by
    rw [← mul_smul, ← mul_smul]; congr 1; dsimp only [b]; group
  have hpt_τ : orbDiaMat U c₀ h_orb • (γ_q • τ) = (α₀ : GL (Fin 2) F) • (γ_q • (b • τ)) := by
    rw [horb_mat, mul_smul, hsm_b]
  let x₁ := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • τ)
  let x₂ := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • (b • τ))
  have hx_act : x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom = x₂ := by
    dsimp only [x₁, x₂, σ₀]
    rw [yOrbAbelianComplexPt_act_orbDiaMat U c₀ h_orb (γ_q • τ), hpt_τ]
    exact yOrbAbelianComplexPt_orbitCore U.G 𝔫 c₀ hα₀ (γ_q • (b • τ))
  have hη : cuspGlobPt P p 𝔫 o q₀ γ_q τ ≫
      (restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g_s⁻¹).asIso.hom =
      cuspGlobPt P p 𝔫 o q₀ γ_q (b • τ) := by
    dsimp only [cuspGlobPt]
    rw [Category.assoc, sheetIncl_act P p 𝔫 g_s o q₀, ← Category.assoc]
    change (x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom) ≫ sheetIncl P p 𝔫 o (trueCoverActQ P p 𝔫 o g_s⁻¹ q₀) =
      x₂ ≫ sheetIncl P p 𝔫 o q₀
    rw [hx_act, hq']
  refine ⟨hη, ?_⟩
  have hpt_sh := trueCoverGluedHodgeLin_point_eval P p 𝔫 g_s o q₀ x₁
  have hlin0 := orbitLin0_fiber_eval U o h_orb (γ_q • τ)
  have hcore := orbitCore_fiberTriv_change U o hα₀ (γ_q • (b • τ))
  have hsc : (automorphyFactor 1 (α₀ : GL (Fin 2) F) (γ_q • (b • τ)))⁻¹ *
      (automorphyFactor 1 (orbDiaMat U c₀ h_orb) (γ_q • τ) * automorphyFactor 1 γ_q τ) =
      automorphyFactor 1 γ_q (b • τ) * borelSign 1 ℂ b := by
    rw [horb_mat, automorphyFactor_one_mul α₀.2.1 γ_s.2.1 (γ_q • τ), hsm_b, mul_assoc,
      ← mul_assoc (automorphyFactor 1 (α₀ : GL (Fin 2) F) _)⁻¹,
      inv_mul_cancel₀ (BoundaryFrame.automorphyFactor_one_ne_zero _ _), one_mul]
    exact automorphyFactor_one_cusp_conj hγ_q γ_s hb τ
  have htriv (t : HilbertHalfSpace F) : (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q t).hom =
      (InvertibleSheaf.pullbackComp
          (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • t))
          (sheetIncl P p 𝔫 o q₀)).inv.app (trueCoverGluedHodgeSheaf P p 𝔫) ≫
        (InvertibleSheaf.pullback
          (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (γ_q • t))).map
          (sheetGlueIso P p 𝔫 o q₀).hom ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o (γ_q • t)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 γ_q t))) := rfl
  have hsm_mul (z₁ z₂ : ℂ) :
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₁)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
        (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₂)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) =
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (z₁ * z₂))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :=
    specCSmulHom_mul z₁ z₂
  rw [htriv τ, htriv (b • τ)]
  dsimp only [cuspGlobPt]
  simp only [Category.assoc]
  rw [reassoc_of% hpt_sh, reassoc_of% hlin0, orbitTriv₀_congr_τ P p 𝔫 o hpt_τ,
    Category.assoc (eqToHom _), reassoc_of% hcore]
  simp only [eqToHom_trans_assoc]
  have hsh := eqToHom_sheet_congr P p 𝔫 o hq' (x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom)
  have hmp := eqToHom_pb_map hx_act (sheetGlueIso P p 𝔫 o q₀).hom
  have hpb := eqToHom_pbComp_fst hx_act (sheetIncl P p 𝔫 o q₀) ω_glob
  dsimp only [σ₀, h_orb, c₀, U, ω_glob] at hsh hmp hpb
  rw [reassoc_of% hsh, reassoc_of% hmp, reassoc_of% hpb]
  simp only [eqToHom_trans_assoc]
  rw [hsm_mul, hsm_mul, hsm_mul, hsc]

end CuspGlobEval

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
