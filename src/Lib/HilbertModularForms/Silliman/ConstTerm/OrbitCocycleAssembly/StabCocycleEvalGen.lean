module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.RMStabHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly.StabFiberTriv
public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleComplexEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel.TranscendentalPoint
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.CrossAutomorphy
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEval
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.PointSheetEval
import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.BorelAutomorphy
import Mathlib.Tactic.Group

/-!
# Generalized Cusp-Stabilizer Complex Evaluation

Generalizes `trueCoverGluedHodgeLin_cusp_stab_eval` and `evalViaTriv₁_cusp_stab_act` from exact
orbit lifts to normalized `Γ_stab * BorelPlus` factorizations
`orbDiaSub U c₀ (yTrueActElem g_s⁻¹ o q₀)⁻¹ = βs * γ_s` at transcendental half-space points `τ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField
  TauCeti TauCeti.AlgebraicGeometry TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.MultiCusp
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.CuspBridge
  Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
  Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
  Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly

section EvalGen

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma eqToHom_pb_map' {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    {L₁ L₂ : InvertibleSheaf Y} (φ : L₁ ⟶ L₂) :
    (InvertibleSheaf.pullback f₁).map φ ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₂) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L₁) hf) ≫
        (InvertibleSheaf.pullback f₂).map φ := by subst hf; simp

private lemma eqToHom_pbComp_fst' {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂)
    (g : Y ⟶ Z) (L : InvertibleSheaf Z) :
    (InvertibleSheaf.pullbackComp f₁ g).inv.app L ≫
        eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj
          ((InvertibleSheaf.pullback g).obj L)) hf) =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj L) (congrArg (· ≫ g) hf)) ≫
        (InvertibleSheaf.pullbackComp f₂ g).inv.app L := by subst hf; simp

private lemma eqToHom_sheet_congr' (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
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

private lemma orbitTriv₀_congr_τ' (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (o : OrbitIndex 𝔫) {τ₁ τ₂ : HilbertHalfSpace F} (hτ : τ₁ = τ₂) :
    (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₁).hom =
      eqToHom (congrArg (fun t ↦ (InvertibleSheaf.pullback
        (yOrbAbelianComplexPt (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) t)).obj
          (orbitω₀ (mkTrueSetup P p 𝔫) o)) hτ) ≫
        (orbitTriv₀ (mkTrueSetup P p 𝔫) o τ₂).hom := by subst hτ; simp

private lemma specCSmulHom_mul' (z₁ z₂ : ℂ) :
    specCSmulHom z₁ ≫ specCSmulHom z₂ = specCSmulHom (z₁ * z₂) := by
  apply ObjectProperty.hom_ext
  change (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ ≫
      (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _ =
    (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul _
  rw [← Scheme.Modules.globalSectionsSmul_mul, ← map_mul, mul_comm]

/-- If `yOrbActμ M 𝔫 c₀ (mk βs) = 1`, then `βs` fixes `yOrbAbelianComplexPt M 𝔫 c₀ z` for all `z`. -/
lemma yOrbAbelianComplexPt_eq_of_yOrbActμ_eq_one {P : PolarizationData F} {p m_aux : ℕ}
    [Fact p.Prime] [NeZero m_aux] {hpm : ¬ p ∣ m_aux}
    (M : S7CommonGlobalModels P p m_aux hpm) (𝔫 : (Ideal (𝓞 F))⁰) (c₀ : NarrowClassGroup F)
    (βs : diamondOrbitSubgroup P 𝔫 c₀) (hact : yOrbActμ M 𝔫 c₀ (QuotientGroup.mk βs) = 1)
    (z : HilbertHalfSpace F) :
    yOrbAbelianComplexPt M 𝔫 c₀ ((βs : GL (Fin 2) F) • z) = yOrbAbelianComplexPt M 𝔫 c₀ z := by
  let h : OrbitG0 M 𝔫 c₀ := QuotientGroup.mk βs
  let α₀ : diamondOrbitSubgroup P 𝔫 c₀ := βs * (orbitG0Rep M 𝔫 c₀ h)⁻¹
  have hα₀ : α₀ ∈ orbitCore M 𝔫 c₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      mk_orbitG0Rep M 𝔫 c₀ h, mul_inv_cancel]
  have hsm : (βs : GL (Fin 2) F) • z =
      (α₀ : GL (Fin 2) F) • ((orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F) • z) := by
    rw [← mul_smul]; congr 1
    change (βs : GL (Fin 2) F) =
      ((βs : GL (Fin 2) F) * (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F)⁻¹) * (orbitG0Rep M 𝔫 c₀ h : GL (Fin 2) F)
    rw [inv_mul_cancel_right]
  have hab_id : (yOrbAbelianActμ M 𝔫 c₀ h).asIso.hom = 𝟙 _ := by
    rw [← cancel_mono (yOrbAbelianOpenμ M 𝔫 c₀).ι, yOrbAbelianActμ, restrictAction_hom_ι, hact]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  rw [hsm, yOrbAbelianComplexPt_orbitCore M 𝔫 c₀ hα₀, ← yOrbAbelianComplexPt_act M 𝔫 c₀ h z,
    hab_id, Category.comp_id]

/-- Generalized complex weight-1 cusp-stabilizer evaluation for `trueCoverGluedHodgeLin` given a
normalized factorization `orbDiaSub U c₀ (yTrueActElem g_s⁻¹ o q₀)⁻¹ = βs * γ_s` at transcendental `τ`. -/
theorem trueCoverGluedHodgeLin_cusp_stab_eval_gen
    (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)
    (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫) {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (g_s : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (hq' : trueCoverActQ P p 𝔫 o g_s⁻¹ q₀ = q₀)
    (βs γ_s : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hfac : orbDiaSub (mkTrueSetup P p 𝔫) (orbitBaseClass 𝔫 o)
      (yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g_s⁻¹ o q₀)⁻¹ = βs * γ_s)
    (hβ_det : ((βs : GL (Fin 2) F).det : F) = 1)
    (hβ_gp : let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o
      (βs : GL (Fin 2) F) ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀)
    (hβ_act : yOrbActμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk βs) = 1)
    (hb : γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F)
    (w₀ : InfinitePlace F) {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ)) :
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
  have horb_mat : orbDiaMat U c₀ h_orb = (βs : GL (Fin 2) F) * (γ_s : GL (Fin 2) F) :=
    congrArg Subtype.val hfac
  have hsm_b : (γ_s : GL (Fin 2) F) • (γ_q • τ) = γ_q • (b • τ) := by
    rw [← mul_smul, ← mul_smul]; congr 1; dsimp only [b]; group
  have hpt_τ : orbDiaMat U c₀ h_orb • (γ_q • τ) = (βs : GL (Fin 2) F) • (γ_q • (b • τ)) := by
    rw [horb_mat, mul_smul, hsm_b]
  have hpt_β : yOrbAbelianComplexPt U.G 𝔫 c₀ ((βs : GL (Fin 2) F) • (γ_q • (b • τ))) =
      yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • (b • τ)) :=
    yOrbAbelianComplexPt_eq_of_yOrbActμ_eq_one U.G 𝔫 c₀ βs hβ_act (γ_q • (b • τ))
  have hτ_tr : ¬ IsAlgebraic ℚ ((γ_q • (b • τ)) w₀ : ℂ) := by
    rw [← gl2_mul_smul]; exact not_isAlgebraic_smul w₀ (mul_mem hγ_q hb.1) hτ
  let x₁ := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • τ)
  let x₂ := yOrbAbelianComplexPt U.G 𝔫 c₀ (γ_q • (b • τ))
  have hx_act : x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom = x₂ := by
    dsimp only [x₁, x₂, σ₀]
    rw [yOrbAbelianComplexPt_act_orbDiaMat U c₀ h_orb (γ_q • τ), hpt_τ]; exact hpt_β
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
  have hcore := stab_fiberTriv_change U o w₀ hβ_det hβ_gp hτ_tr hpt_β
  have hsc : (automorphyFactor 1 (βs : GL (Fin 2) F) (γ_q • (b • τ)))⁻¹ *
      (automorphyFactor 1 (orbDiaMat U c₀ h_orb) (γ_q • τ) * automorphyFactor 1 γ_q τ) =
      automorphyFactor 1 γ_q (b • τ) * borelSign 1 ℂ b := by
    rw [horb_mat, automorphyFactor_one_mul βs.2.1 γ_s.2.1 (γ_q • τ), hsm_b, mul_assoc,
      ← mul_assoc (automorphyFactor 1 (βs : GL (Fin 2) F) _)⁻¹,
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
        specCSmulHom (automorphyFactor 1 γ_q t) := rfl
  have hsm_mul (z₁ z₂ : ℂ) :
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₁)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) ≫
        (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z₂)) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) =
      (ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
        (toSpecℂ ⊤ (z₁ * z₂))) :
          𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ)))) :=
    specCSmulHom_mul' z₁ z₂
  rw [htriv τ, htriv (b • τ)]
  dsimp only [cuspGlobPt, specCSmulHom]
  simp only [Category.assoc]
  rw [reassoc_of% hpt_sh, reassoc_of% hlin0, orbitTriv₀_congr_τ' P p 𝔫 o hpt_τ,
    Category.assoc (eqToHom _), reassoc_of% hcore]
  simp only [eqToHom_trans_assoc]
  have hsh := eqToHom_sheet_congr' P p 𝔫 o hq' (x₁ ≫ (σ₀ h_orb⁻¹).asIso.hom)
  have hmp := eqToHom_pb_map' hx_act (sheetGlueIso P p 𝔫 o q₀).hom
  have hpb := eqToHom_pbComp_fst' hx_act (sheetIncl P p 𝔫 o q₀) ω_glob
  dsimp only [σ₀, h_orb, c₀, U, ω_glob] at hsh hmp hpb
  rw [reassoc_of% hsh, reassoc_of% hmp, reassoc_of% hpb]
  simp only [eqToHom_trans_assoc]
  rw [hsm_mul, hsm_mul, hsm_mul, hsc]

/-- Generalized weight-`k` complex evaluation transformation law for `linSectionsAct` at any
transcendental `τ`, given a normalized factorization `orbDiaSub ... = βs * γ_s`. -/
theorem evalViaTriv₁_cusp_stab_act_gen
    {hg : 2 ≤ Module.finrank ℚ F} (P : PolarizationData F) (p : ℕ) [Fact p.Prime]
    (𝔫 : (Ideal (𝓞 F))⁰) (Q : S7QuotientProjModel (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫))
    (m : ℕ) (hm : 0 < m) (o : OrbitIndex 𝔫) (q₀ : OrbitQ 𝔫)
    {γ_q : GL (Fin 2) F} (hγ_q : γ_q ∈ GL2Plus F)
    (φO : (mkTrueSetup P p 𝔫).S.OUnr →+* ℂ)
    (η_unr : HilbertHalfSpace F →
      (Spec (.of ℂ) ⟶ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).toScheme))
    (hη_p : ∀ τ, η_unr τ ≫ levelCoverOfFieldOpenProj (mkTrueSetup P p 𝔫) 𝔫
        (orbitFieldFamμ (mkTrueSetup P p 𝔫).G 𝔫) = cuspGlobPt P p 𝔫 o q₀ γ_q τ)
    (hη_over : ∀ τ, η_unr τ ≫ (levelCoverTrueAbelianOpen (mkTrueSetup P p 𝔫) 𝔫).ι ≫
        (levelCoverTrue (mkTrueSetup P p 𝔫) 𝔫).sY' = Spec.map (CommRingCat.ofHom φO))
    (g_s : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (hq' : trueCoverActQ P p 𝔫 o g_s⁻¹ q₀ = q₀)
    (βs γ_s : diamondOrbitSubgroup P 𝔫 (orbitBaseClass 𝔫 o))
    (hfac : orbDiaSub (mkTrueSetup P p 𝔫) (orbitBaseClass 𝔫 o)
      (yTrueActElem (mkTrueSetup P p 𝔫).G 𝔫 g_s⁻¹ o q₀)⁻¹ = βs * γ_s)
    (hβ_det : ((βs : GL (Fin 2) F).det : F) = 1)
    (hβ_gp : let U := mkTrueSetup P p 𝔫; let c₀ := orbitBaseClass 𝔫 o
      (βs : GL (Fin 2) F) ∈ GammaPrincipal P (rmLevelIdeal (P.t c₀) (U.G.he c₀).1
        (ne_zero_of_isTotallyPositive (U.G.he c₀).2.1)
        (mul_ne_zero (pow_ne_zero (U.G.i c₀) (U.G.hr c₀).pos.ne')
          (mul_ne_zero (mul_ne_zero (U.G.hr c₀).pos.ne' (U.G.hr c₀).pos.ne') one_ne_zero))) c₀)
    (hβ_act : yOrbActμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o) (QuotientGroup.mk βs) = 1)
    (hb : γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q ∈ BorelPlus F)
    (k : ℕ)
    (s : Γ((TauCeti.tensorPow (mkS7HodgeSheafODataTrue hg (mkTrueSetup P p 𝔫) 𝔫 Q
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) m hm).ω k).obj, ⊤))
    (w₀ : InfinitePlace F) {τ : HilbertHalfSpace F} (hτ : ¬ IsAlgebraic ℚ (τ w₀ : ℂ)) :
    let U := mkTrueSetup P p 𝔫
    let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
    let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
    let H := mkS7HodgeSheafODataTrue hg U 𝔫 Q
      (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) m hm
    evalViaTriv₁ (η_unr τ)
        (liftTriv₁ pOpen _ (hη_p τ) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ)) k
        (linSectionsAct (H.linω.tensorPow k) g_s s) =
      borelSign (k : ℤ) ℂ b *
        evalViaTriv₁ (η_unr (b • τ))
          (liftTriv₁ pOpen _ (hη_p (b • τ)) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ))) k s := by
  let U := mkTrueSetup P p 𝔫
  let pOpen := levelCoverOfFieldOpenProj U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let hpOpen := levelCoverOfFieldOpenProj_act U 𝔫 (orbitFieldFamμ U.G 𝔫)
  let b := γ_q⁻¹ * (γ_s : GL (Fin 2) F) * γ_q
  obtain ⟨hη_g, hfib_g⟩ := trueCoverGluedHodgeLin_cusp_stab_eval_gen P p 𝔫 o q₀ hγ_q g_s hq'
    βs γ_s hfac hβ_det hβ_gp hβ_act hb w₀ hτ
  have hη_u : η_unr τ ≫ (restrictAction (levelCoverTrue U 𝔫).σY'
      (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹).asIso.hom = η_unr (b • τ) := by
    apply (cancel_mono (levelCoverTrueAbelianOpen U 𝔫).ι).mp
    apply pullback.hom_ext
    · have hres : (levelCoverTrueAbelianOpen U 𝔫).ι ≫ levelCoverTrueToGlobal U 𝔫 =
          pOpen ≫ (yTrueAbelianOpenμ U.G 𝔫).ι := (Scheme.Hom.resLE_comp_ι _ _).symm
      have hmid : (η_unr τ ≫ (restrictAction (levelCoverOfField U 𝔫 (orbitFieldFamμ U.G 𝔫)).σY'
            (isInvariant_levelCoverOfFieldAbelianOpen U 𝔫 (orbitFieldFamμ U.G 𝔫))
            g_s⁻¹).asIso.hom) ≫ pOpen = η_unr (b • τ) ≫ pOpen :=
        (Category.assoc _ _ _).trans ((congrArg (η_unr τ ≫ ·) (hpOpen g_s⁻¹)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hη_p τ)).trans
            (hη_g.trans (hη_p (b • τ)).symm))))
      exact (Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) hres).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hmid).trans
          ((Category.assoc _ _ _).trans (congrArg (η_unr (b • τ) ≫ ·) hres.symm))))).trans
        (Category.assoc _ _ _).symm)
    · have hri := restrictAction_hom_ι (levelCoverTrue U 𝔫).σY'
          (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹
      have hlhs : ((η_unr τ ≫ (restrictAction (levelCoverTrue U 𝔫).σY'
          (isInvariant_levelCoverTrueAbelianOpen U 𝔫) g_s⁻¹).asIso.hom) ≫
          (levelCoverTrueAbelianOpen U 𝔫).ι) ≫ (levelCoverTrue U 𝔫).sY' =
          η_unr τ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫
            (((levelCoverTrue U 𝔫).σY' g_s⁻¹).asIso.hom ≫ (levelCoverTrue U 𝔫).sY') := by
        rw [Category.assoc (η_unr τ), hri, Category.assoc, Category.assoc]
      exact hlhs.trans ((congrArg (η_unr τ ≫ (levelCoverTrueAbelianOpen U 𝔫).ι ≫ ·)
        ((levelCoverTrue U 𝔫).hσY'_over g_s⁻¹)).trans
        (((hη_over τ).trans (hη_over (b • τ)).symm).trans (Category.assoc _ _ _).symm))
  have hfib_u := pullback_linω_triv₁_eq pOpen hpOpen
    (trueCoverGluedHodgeSheaf P p 𝔫) (trueCoverGluedHodgeLin P p 𝔫) g_s
    (hη_p τ) (hη_p (b • τ)) hη_u hη_g
    (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ))
    (borelSign 1 ℂ b) hfib_g
  exact (evalViaTriv₁_linSectionsAct (ω := (InvertibleSheaf.pullback pOpen).obj _)
    ((trueCoverGluedHodgeLin P p 𝔫).pullback pOpen hpOpen) g_s hη_u
    (liftTriv₁ pOpen _ (hη_p τ) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q τ))
    (liftTriv₁ pOpen _ (hη_p (b • τ)) (cuspGlobTriv₁ P p 𝔫 o q₀ γ_q (b • τ)))
    (borelSign 1 ℂ b) hfib_u k s).trans (congrArg (· * _) (borelSign_pow_eq k b))

end EvalGen

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCocycleAssembly
