module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GrauertAmple
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHcovAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaHfreeAux
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectGrp
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSectPull
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.RMKeyFormulaSpan
import Mathlib.Tactic.Ext

/-!
# Generalized RM Key Formula Cohomology Equivalence & `hfree` over Arbitrary Base `S' ⟶ X.U_ab`

Generalizes `rm_fiber_cohomology_equiv` and `rm_hfree` from `augMinCompactOpenGenFiber` to an
arbitrary morphism `f : S' ⟶ X.U_ab.toScheme`, enabling direct integral instantiation of
`abstractKeyFormula` on `U_c / O_unr` whenever `2` is a unit on `S'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory NumberField Opposite
open TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
  New New.LineBundle New.PointFn New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section CohomologyAndFreeOver

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Fintype (RMLevelIndex P e (r * r * n))]
  [Fintype (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- Generalized `rm_fiber_cohomology_equiv` over any morphism `f : S' ⟶ X.U_ab.toScheme`. -/
theorem rm_fiber_cohomology_equiv_over
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    (f : S' ⟶ X.U_ab.toScheme) {K : Type} [Field K] (x_pt : Spec (.of K) ⟶ S') :
    let A' := rmAbelianSchemeOver X f
    let M' := rmThetaSheafOver X f
    let _ : (A'.baseChange x_pt).toScheme.Over (Spec (.of K)) :=
      ⟨(A'.baseChange x_pt).toOver.hom⟩
    let p_x : (A'.baseChange x_pt).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom x_pt
    let hLfib := X.embeds.isLinearSystem.pull (X.toFamily (x_pt ≫ f)).left
    ∃ Φ : Scheme.Modules.Cohomology ((Scheme.Modules.pullback p_x).obj M'.obj) 0 ≃ₗ[K]
        (X.fiberBundle (x_pt ≫ f)).H0 K,
      ∀ j : Fin (rmThetaSectionCount P he hn r),
        Φ ((Scheme.Modules.cohomologyZeroEquiv _).symm
            (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j))) =
          coordSection hLfib (rmThetaSectionRep P he hn r j) := by
  intro A' M' _ p_x hLfib
  let p₁ : A'.toScheme ⟶ X.A_U.left := pullback.fst (rmAbelianScheme X).toOver.hom f
  let L₁ : LineBundle A'.toScheme (RMLevelIndex P e (r * r * n)) := X.N_U.pull p₁
  have hL₁ : L₁.IsLinearSystem := X.embeds.isLinearSystem.pull p₁
  let L_K : LineBundle (A'.baseChange x_pt).toScheme (RMLevelIndex P e (r * r * n)) := L₁.pull p_x
  have hL_K : L_K.IsLinearSystem := hL₁.pull p_x
  obtain ⟨e₁, u₁, hu₁⟩ :=
    exists_iso_pullback_lineBundleToModule_coord X.N_U X.embeds.isLinearSystem p₁
  obtain ⟨e₂, u₂, hu₂⟩ := exists_iso_pullback_lineBundleToModule_coord L₁ hL₁ p_x
  let iso₀ : (Scheme.Modules.pullback p₁).obj (lineBundleToModule X.N_U) ≅ M'.obj :=
    eqToIso (InvertibleSheaf.pullback_obj_obj p₁ (rmThetaInvertibleSheaf X)).symm
  let e : (Scheme.Modules.pullback p_x).obj M'.obj ≅ lineBundleToModule L_K :=
    (Scheme.Modules.pullback p_x).mapIso (iso₀.symm ≪≫ e₁) ≪≫ e₂
  let u_tot : Γ((A'.baseChange x_pt).toScheme, ⊤)ˣ := Units.map p_x.appTop.hom u₁ * u₂
  have he_sec (j : Fin (rmThetaSectionCount P he hn r)) :
      e.hom.app ⊤ (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j)) =
        (u_tot : Γ((A'.baseChange x_pt).toScheme, ⊤)) •
          lineBundleCoordSection L_K hL_K (rmThetaSectionRep P he hn r j) := by
    let rep_j := rmThetaSectionRep P he hn r j
    have hnat₁ : ((Scheme.Modules.pullback p_x).map (iso₀.symm ≪≫ e₁).hom).app ⊤
          (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j)) =
        p_x.pullbackSections (lineBundleToModule L₁) ⊤
          ((u₁ : Γ(A'.toScheme, ⊤)) • lineBundleCoordSection L₁ hL₁ rep_j) := by
      have hn := p_x.pullbackSections_naturality M'.obj ⊤ (iso₀.symm ≪≫ e₁).hom
        (rmThetaSections X f j)
      have hsec : (iso₀.symm ≪≫ e₁).hom.app ⊤ (rmThetaSections X f j) =
          (u₁ : Γ(A'.toScheme, ⊤)) • lineBundleCoordSection L₁ hL₁ rep_j := by
        let σ0 := p₁.pullbackSections (lineBundleToModule X.N_U) ⊤
          (lineBundleCoordSection X.N_U X.embeds.isLinearSystem rep_j)
        have h_iso : iso₀.inv.app ⊤ (rmThetaSections X f j) = σ0 := by
          change (iso₀.hom ≫ iso₀.inv).app ⊤ σ0 = σ0
          rw [iso₀.hom_inv_id]; rfl
        have h_comp : (iso₀.symm ≪≫ e₁).hom.app ⊤ (rmThetaSections X f j) =
            e₁.hom.app ⊤ (iso₀.inv.app ⊤ (rmThetaSections X f j)) := rfl
        rw [h_comp, h_iso]
        exact hu₁ rep_j
      exact hn.trans (congrArg (p_x.pullbackSections (lineBundleToModule L₁) ⊤) hsec)
    let m_K : Γ((Scheme.Modules.pullback p_x).obj (lineBundleToModule L₁), ⊤) :=
      p_x.pullbackSections (lineBundleToModule L₁) ⊤ (lineBundleCoordSection L₁ hL₁ rep_j)
    have hsmul_pb : p_x.pullbackSections (lineBundleToModule L₁) ⊤
          ((u₁ : Γ(A'.toScheme, ⊤)) • lineBundleCoordSection L₁ hL₁ rep_j) =
        (p_x.appTop (u₁ : Γ(A'.toScheme, ⊤))) • m_K := by
      have h1 := map_smulₛₗ (p_x.pullbackSectionsLE (lineBundleToModule L₁) ⊤ ⊤ le_rfl)
        (u₁ : Γ(A'.toScheme, ⊤)) (lineBundleCoordSection L₁ hL₁ rep_j)
      have hself (t : Γ(lineBundleToModule L₁, ⊤)) :
          p_x.pullbackSectionsLE (lineBundleToModule L₁) ⊤ ⊤ le_rfl t =
            p_x.pullbackSections (lineBundleToModule L₁) ⊤ t :=
        Scheme.Hom.pullbackSectionsLE_self p_x (lineBundleToModule L₁) ⊤ t
      have happ : p_x.appLE ⊤ ⊤ le_rfl (u₁ : Γ(A'.toScheme, ⊤)) =
          p_x.appTop (u₁ : Γ(A'.toScheme, ⊤)) :=
        congrArg (fun φ : Γ(A'.toScheme, ⊤) ⟶ Γ((A'.baseChange x_pt).toScheme, ⊤) ↦
          φ (u₁ : Γ(A'.toScheme, ⊤))) (Scheme.Hom.appLE_eq_app p_x)
      dsimp only [m_K]
      rw [← hself, ← hself, ← happ]
      exact h1
    have hsmul_e₂ (r : Γ((A'.baseChange x_pt).toScheme, ⊤))
        (s : Γ((Scheme.Modules.pullback p_x).obj (lineBundleToModule L₁), ⊤)) :
        e₂.hom.app ⊤ (r • s) = r • e₂.hom.app ⊤ s :=
      (e₂.hom.val.app (op ⊤)).hom.map_smul r s
    have hstep : e₂.hom.app ⊤ ((p_x.appTop (u₁ : Γ(A'.toScheme, ⊤))) • m_K) =
        (u_tot : Γ((A'.baseChange x_pt).toScheme, ⊤)) •
          lineBundleCoordSection L_K hL_K rep_j := by
      refine (hsmul_e₂ (p_x.appTop (u₁ : Γ(A'.toScheme, ⊤))) m_K).trans ?_
      rw [hu₂ rep_j, smul_smul]; rfl
    exact (congrArg (e₂.hom.app ⊤) (hnat₁.trans hsmul_pb)).trans hstep
  let eMod : Γ((Scheme.Modules.pullback p_x).obj M'.obj, ⊤) ≃ₗ[K] Γ(lineBundleToModule L_K, ⊤) :=
    { toFun := e.hom.app ⊤
      invFun := e.inv.app ⊤
      left_inv := fun s ↦ congrArg (fun α : (Scheme.Modules.pullback p_x).obj M'.obj ⟶
        (Scheme.Modules.pullback p_x).obj M'.obj ↦ α.app ⊤ s) e.hom_inv_id
      right_inv := fun s ↦ congrArg (fun α : lineBundleToModule L_K ⟶
        lineBundleToModule L_K ↦ α.app ⊤ s) e.inv_hom_id
      map_add' := map_add (e.hom.val.app (op ⊤)).hom
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
          Scheme.Modules.base_smul_globalSections]
        exact (e.hom.val.app (op ⊤)).hom.map_smul _ s }
  let eUnit : Γ(lineBundleToModule L_K, ⊤) ≃ₗ[K] Γ(lineBundleToModule L_K, ⊤) :=
    { toFun := fun s ↦ ((u_tot⁻¹ : Γ((A'.baseChange x_pt).toScheme, ⊤)ˣ) :
        Γ((A'.baseChange x_pt).toScheme, ⊤)) • s
      invFun := fun s ↦ (u_tot : Γ((A'.baseChange x_pt).toScheme, ⊤)) • s
      left_inv := fun s ↦ by dsimp only; rw [smul_smul, Units.mul_inv, one_smul]
      right_inv := fun s ↦ by dsimp only; rw [smul_smul, Units.inv_mul, one_smul]
      map_add' := fun s₁ s₂ ↦ smul_add _ s₁ s₂
      map_smul' := fun c s ↦ by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections,
          Scheme.Modules.base_smul_globalSections, smul_comm] }
  let eComp : (A'.baseChange x_pt).toOver ≅ X.fiber (x_pt ≫ f) :=
    abelianSchemeBaseChangeCompOverIso (rmAbelianScheme X) f x_pt
  have hcomp : eComp.inv.left ≫ p_x ≫ p₁ = (X.toFamily (x_pt ≫ f)).left := by
    have hp : p_x ≫ p₁ = eComp.hom.left ≫ (X.toFamily (x_pt ≫ f)).left := by
      have h1 := abelianSchemeBaseChangeCompOverIso_hom_left_fst (rmAbelianScheme X) f x_pt
      have h2 := pullback_fst_rmAbelianScheme_eq_toFamily X (x_pt ≫ f)
      exact h1.symm.trans (congrArg (eComp.hom.left ≫ ·) h2)
    have hid : eComp.inv.left ≫ eComp.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, eComp.inv_hom_id, Over.id_left]
    rw [hp, ← Category.assoc, hid, Category.id_comp]
  have hpull_inv : L_K.pull eComp.inv.left = X.fiberBundle (x_pt ≫ f) := by
    rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp, ← LineBundle.pull_comp]
    exact congrArg X.N_U.pull ((Category.assoc _ _ _).trans hcomp)
  have hpull_hom : (X.fiberBundle (x_pt ≫ f)).pull eComp.hom.left = L_K := by
    rw [← hpull_inv, ← LineBundle.pull_comp]
    have hid : eComp.hom.left ≫ eComp.inv.left = 𝟙 _ := by
      rw [← Over.comp_left, eComp.hom_inv_id, Over.id_left]
    exact (congrArg L_K.pull hid).trans (LineBundle.pull_id L_K)
  let pInv : L_K.H0 K →ₗ[K] (X.fiberBundle (x_pt ≫ f)).H0 K :=
    New.Variety.pullSections (RingHom.id K)
      (eComp.inv.w.trans (by simp [Spec.map_id])) hpull_inv.symm
  let pHom : (X.fiberBundle (x_pt ≫ f)).H0 K →ₗ[K] L_K.H0 K :=
    New.Variety.pullSections (RingHom.id K)
      (eComp.hom.w.trans (by simp [Spec.map_id])) hpull_hom.symm
  let eH0 : L_K.H0 K ≃ₗ[K] (X.fiberBundle (x_pt ≫ f)).H0 K :=
    { toFun := pInv
      invFun := pHom
      map_add' := pInv.map_add
      map_smul' := pInv.map_smul
      left_inv := fun σ ↦ by
        ext k B t
        have hid : eComp.hom.left ≫ eComp.inv.left = 𝟙 _ := by
          rw [← Over.comp_left, eComp.hom_inv_id, Over.id_left]
        dsimp only [pInv, pHom]
        rw [New.Variety.pullSections_apply_coe, New.Variety.pullSections_apply_coe]
        exact congrArg (σ.val k B) ((Category.assoc t eComp.hom.left eComp.inv.left).trans
          (by rw [hid, Category.comp_id]))
      right_inv := fun σ ↦ by
        ext k B t
        have hid : eComp.inv.left ≫ eComp.hom.left = 𝟙 _ := by
          rw [← Over.comp_left, eComp.inv_hom_id, Over.id_left]
        dsimp only [pInv, pHom]
        rw [New.Variety.pullSections_apply_coe, New.Variety.pullSections_apply_coe]
        exact congrArg (σ.val k B) ((Category.assoc t eComp.inv.left eComp.hom.left).trans
          (by rw [hid, Category.comp_id])) }
  let Φ : Scheme.Modules.Cohomology ((Scheme.Modules.pullback p_x).obj M'.obj) 0 ≃ₗ[K]
      (X.fiberBundle (x_pt ≫ f)).H0 K :=
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme _).trans
      eMod).trans (eUnit.trans ((lineBundleH0EquivSections L_K K).symm.trans eH0))
  refine ⟨Φ, fun j ↦ ?_⟩
  have hco : (Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme _)
      ((Scheme.Modules.cohomologyZeroEquiv _).symm
        (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j))) =
      p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j) := by
    rw [Scheme.Modules.cohomologyZeroBaseLinearEquiv_apply]
    exact AddEquiv.apply_symm_apply _ _
  have hu_cancel : eUnit (eMod (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j))) =
      lineBundleCoordSection L_K hL_K (rmThetaSectionRep P he hn r j) := by
    change ((u_tot⁻¹ : Γ((A'.baseChange x_pt).toScheme, ⊤)ˣ) :
        Γ((A'.baseChange x_pt).toScheme, ⊤)) •
      (e.hom.app ⊤ (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j))) = _
    rw [he_sec j, smul_smul, Units.inv_mul, one_smul]
  have hH0_sec : (lineBundleH0EquivSections L_K K).symm
      (lineBundleCoordSection L_K hL_K (rmThetaSectionRep P he hn r j)) =
      coordSection hL_K (rmThetaSectionRep P he hn r j) := by
    apply (lineBundleH0EquivSections L_K K).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (lineBundleH0ToSections_coordSection L_K hL_K K _).symm
  have heH0_sec : eH0 (coordSection hL_K (rmThetaSectionRep P he hn r j)) =
      coordSection hLfib (rmThetaSectionRep P he hn r j) := by
    ext k B t
    change (pInv (coordSection hL_K (rmThetaSectionRep P he hn r j))).val k B t =
      (coordSection hLfib (rmThetaSectionRep P he hn r j)).val k B t
    dsimp only [pInv, New.Variety.pullSections_apply_coe, coordSection, LineBundle.pull_transition,
      PointFn.pull]
    exact congrArg (fun q : Spec B ⟶ X.A_U.left ↦
      X.N_U.transition k (rmThetaSectionRep P he hn r j) B q) (by
      rw [Category.assoc]
      exact congrArg (t ≫ ·) hcomp)
  change eH0 ((lineBundleH0EquivSections L_K K).symm (eUnit (eMod
    ((Scheme.Modules.cohomologyZeroBaseLinearEquiv K (A'.baseChange x_pt).toScheme _)
      ((Scheme.Modules.cohomologyZeroEquiv _).symm
        (p_x.pullbackSections M'.obj ⊤ (rmThetaSections X f j))))))) = _
  rw [hco, hu_cancel, hH0_sec, heH0_sec]

/-- Generalized `rm_hfree` over any locally Noetherian integral scheme `S'` with `f : S' ⟶ X.U_ab`
(arbitrary characteristic; no `IsUnit 2` hypothesis). -/
theorem rm_hfree_over_anyChar [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] (f : S' ⟶ X.U_ab.toScheme)
    [SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom]
    (hpar : @LineBundleClass.ParallelogramLaw _ (rmAbelianSchemeOver X f).toOver
      (rmAbelianSchemeOver X f).grpObj (LineBundleClass.mk (rmThetaSheafOver X f)))
    (hproj : RelProjEmbedding (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)) :
    Nonempty (FiniteLocallyFreeSheaf.free S' (Fin (rmThetaSectionCount P he hn r)) ≅
      pushforwardTensorPow_anyChar (rmAbelianSchemeOver X f) (rmThetaSheafOver X f) hpar hproj
        Nat.one_pos) := by
  let A' := rmAbelianSchemeOver X f
  let M' := rmThetaSheafOver X f
  refine pushforward_iso_free_of_fiber_linearIndependent_anyChar A' M' hpar hproj
    (rmThetaSections X f) (fun x ↦ ?_) (fun x ↦ ?_)
  · let ι_x : Spec (.of (S'.residueField x)) ⟶ S' := S'.fromSpecResidueField x
    obtain ⟨k, _, _, j, hk_span⟩ := rm_exists_algClosed_hasSpanningCoords hT X (ι_x ≫ f)
    let g : Spec (.of k) ⟶ S' := specMap j ≫ ι_x
    have hrk_eq : (pushforwardTensorPow_anyChar A' M' hpar hproj Nat.one_pos).rank
          (ι_x (IsLocalRing.closedPoint (S'.residueField x))) =
        (pushforwardTensorPow_anyChar A' M' hpar hproj Nat.one_pos).rank
          (g (IsLocalRing.closedPoint k)) :=
      (pushforwardTensorPow_anyChar A' M' hpar hproj Nat.one_pos).rank.isLocallyConstant.apply_eq_of_isPreconnected
        isPreconnected_univ (Set.mem_univ _) (Set.mem_univ _)
    rw [rank_pushforwardTensorPow_of_field_anyChar A' M' hpar hproj Nat.one_pos (S'.residueField x) ι_x,
      rank_pushforwardTensorPow_of_field_anyChar A' M' hpar hproj Nat.one_pos k g] at hrk_eq
    let _ : (A'.baseChange ι_x).toScheme.Over (Spec (.of (S'.residueField x))) :=
      ⟨(A'.baseChange ι_x).toOver.hom⟩
    let _ : (A'.baseChange g).toScheme.Over (Spec (.of k)) := ⟨(A'.baseChange g).toOver.hom⟩
    let p_x : (A'.baseChange ι_x).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom ι_x
    let p_g : (A'.baseChange g).toScheme ⟶ A'.toScheme := pullback.fst A'.toOver.hom g
    let eκ := Scheme.Modules.cohomologyBaseLinearEquivOfIso (S'.residueField x)
      ((Scheme.Modules.pullback p_x).mapIso (ρ_ M'.obj)) 0
    let ek := Scheme.Modules.cohomologyBaseLinearEquivOfIso k
      ((Scheme.Modules.pullback p_g).mapIso (ρ_ M'.obj)) 0
    have hdim_k : Module.finrank k (Scheme.Modules.Cohomology
        ((Scheme.Modules.pullback p_g).obj M'.obj) 0) =
        rmThetaSectionCount P he hn r := by
      obtain ⟨Φ, _⟩ := rm_fiber_cohomology_equiv_over X f g
      have hli := rm_fiber_theta_coord_linearIndependent hT X (g ≫ f)
      have hsp := rm_fiber_theta_coord_span_eq_top hT X (g ≫ f) (by
        simpa [g, Category.assoc] using hk_span)
      let b := Module.Basis.mk hli (le_of_eq hsp.symm)
      rw [Φ.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
    exact eκ.symm.finrank_eq.trans (hrk_eq.trans (ek.finrank_eq.trans hdim_k))
  · let _ : (A'.baseChange (S'.fromSpecResidueField x)).toScheme.Over
        (Spec (.of (S'.residueField x))) := ⟨(A'.baseChange (S'.fromSpecResidueField x)).toOver.hom⟩
    obtain ⟨Φ, hΦ⟩ := rm_fiber_cohomology_equiv_over (K := S'.residueField x) X f
      (S'.fromSpecResidueField x)
    have hli := rm_fiber_theta_coord_linearIndependent (K := S'.residueField x)
      hT X (S'.fromSpecResidueField x ≫ f)
    have hli_eq : LinearIndependent (S'.residueField x)
        (fun j ↦ Φ ((Scheme.Modules.cohomologyZeroEquiv _).symm
          ((pullback.fst (rmAbelianSchemeOver X f).toOver.hom (S'.fromSpecResidueField x)).pullbackSections
            (rmThetaSheafOver X f).obj ⊤ (rmThetaSections X f j)))) := by
      rw [linearIndependent_iff'] at hli ⊢
      intro s g hg j hj
      exact hli s g ((Finset.sum_congr rfl fun k _ ↦ congrArg (g k • ·) (hΦ k).symm).trans hg) j hj
    exact LinearIndependent.of_comp Φ.toLinearMap hli_eq

/-- Generalized `rm_hfree` over any locally Noetherian integral scheme `S'` with `f : S' ⟶ X.U_ab`
and `h2 : IsUnit (2 : Γ(S', ⊤))` (backward-compatible wrapper). -/
theorem rm_hfree_over [IsNoetherianRing O]
    (hT : IsUnit (Nat.card (RMLevelIndex P e (r * r * n)) : O))
    (X : RMConcreteFamily P he hn hr hr1 i ιO C) {S' : Scheme.{0}}
    [IsLocallyNoetherian S'] [IsIntegral S'] (f : S' ⟶ X.U_ab.toScheme)
    (h2 : IsUnit (2 : Γ(S', ⊤)))
    [SmoothOfRelativeDimension (Module.finrank ℚ F) (rmAbelianSchemeOver X f).toOver.hom]
    (hpar : @LineBundleClass.ParallelogramLaw _ (rmAbelianSchemeOver X f).toOver
      (rmAbelianSchemeOver X f).grpObj (LineBundleClass.mk (rmThetaSheafOver X f)))
    (hproj : RelProjEmbedding (rmAbelianSchemeOver X f) (rmThetaSheafOver X f)) :
    Nonempty (FiniteLocallyFreeSheaf.free S' (Fin (rmThetaSectionCount P he hn r)) ≅
      pushforwardTensorPow h2 (rmAbelianSchemeOver X f) (rmThetaSheafOver X f) hpar hproj
        Nat.one_pos) :=
  rm_hfree_over_anyChar hT X f hpar hproj

end CohomologyAndFreeOver

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
