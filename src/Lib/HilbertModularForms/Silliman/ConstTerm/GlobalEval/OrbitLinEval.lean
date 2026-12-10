module

public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.OrbitLinEvalAux
import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.FiberRatioBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.TwistedPointBase
import Mathlib.Tactic.HaveI

/-!
# Global Complex Evaluation of `orbitLin₀` on All of `ℍ^F` (`GlobalEval/OrbitLinEval`)

Evaluates `linωInvHom (orbitLin₀ U o) h` at EVERY `τ : ℍ^F` against
`orbitTriv₀ U o (orbDiaMat U c₀ h • τ)` scaled by `automorphyFactor 1 (orbDiaMat U c₀ h) τ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Over TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
  New New.Variety
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section OrbitLinEvalMain

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- **Global `OrbitG0` fiber evaluation on all of `ℍ^F`:** evaluates `linωInvHom (orbitLin₀ U o) h`
at EVERY `τ : HilbertHalfSpace F` against `orbitTriv₀ U o (orbDiaMat U c₀ h • τ)` scaled by
`automorphyFactor 1 (orbDiaMat U c₀ h) τ`. -/
theorem orbitLin0_fiber_eval (U : TrueSetup P p 𝔫) (o : OrbitIndex 𝔫)
    (h : OrbitG0 U.G 𝔫 (orbitBaseClass 𝔫 o)) (τ : HilbertHalfSpace F) :
    let c₀ := orbitBaseClass 𝔫 o
    let x := yOrbAbelianComplexPt U.G 𝔫 c₀ τ
    let f_h := (yOrbAbelianActμ U.G 𝔫 c₀ h⁻¹).asIso.hom
    (InvertibleSheaf.pullbackComp x f_h).inv.app (orbitω₀ U o) ≫
        (InvertibleSheaf.pullback x).map (linωInvHom (orbitLin₀ U o) h) ≫
        (orbitTriv₀ U o τ).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (orbitω₀ U o))
          (yOrbAbelianComplexPt_act_orbDiaMat U c₀ h τ)) ≫
        (orbitTriv₀ U o (orbDiaMat U c₀ h • τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 (orbDiaMat U c₀ h) τ))) := by
  intro c₀ x f_h
  let _ : IsNoetherianRing U.G.OGlob := U.G.isNoetherianRing_OGlob
  let _ := U.G.instFin1 c₀; let _ := U.G.instFin2 c₀; let _ := orbitFuncFieldAlg U c₀
  let W := (yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme
  let eSpec := specFunctionFieldIso W
  let D := mkOrbitHodgeLinInput U o
  let X := U.G.X c₀; let u₀ := orbToAbelian₀ U o; let u₂ := f_h ≫ u₀
  let γ := orbDiaMat U c₀ h; let g := Module.finrank ℚ F
  have : SmoothOfRelativeDimension g (rmAbelianScheme X).toOver.hom := X.relDim
  have := smooth_baseChange (rmAbelianScheme X) g u₀; have := smooth_baseChange (rmAbelianScheme X) g u₂
  have := smooth_baseChange D.A₀ g f_h
  have : SmoothOfRelativeDimension g (D.Q h).quotient.toOver.hom := (D.Q h).smoothDim
  have : Etale (AbelianScheme.toOverHom (D.Q h).π).left := (D.Q h).etale
  let e_uh : D.A_h h ≅ (rmAbelianScheme X).baseChange u₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ f_h
  have : Etale (AbelianScheme.toOverHom e_uh.hom).left := isIso_toOverHom_of_isIso _
  have : Etale (AbelianScheme.toOverHom e_uh.inv).left := isIso_toOverHom_of_isIso _
  let eK' : (D.Q h).quotient.baseChange D.pK ≅ ((rmAbelianScheme X).baseChange u₂).baseChange D.pK :=
    orbitElemK D h ≪≫ (AbelianScheme.baseChangeFunctor D.pK).mapIso e_uh
  let eℂ : (D.Q h).quotient.baseChange (genericComplexPt eSpec) ≅
      ((rmAbelianScheme X).baseChange u₂).baseChange (genericComplexPt eSpec) :=
    (abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap ↥W.functionField ℂ)).symm ≪≫
      (AbelianScheme.baseChangeFunctor (specAlgMap ↥W.functionField ℂ)).mapIso eK' ≪≫
      abelianBaseChangeCompIso ((rmAbelianScheme X).baseChange u₂) D.pK (specAlgMap ↥W.functionField ℂ)
  have heℂ_aut (σ : ℂ ≃ₐ[↥W.functionField] ℂ) :=
    semilinearFiberAut_of_specKIso eSpec (D.Q h).quotient ((rmAbelianScheme X).baseChange u₂) eK' σ
  let e_η_W : (D.Q h).quotient.baseChange (genericComplexPt eSpec) ≅ (D.A_h h).baseChange (genericComplexPt eSpec) :=
    (abelianBaseChangeCompIso (D.Q h).quotient D.pK (specAlgMap ↥W.functionField ℂ)).symm ≪≫
      (AbelianScheme.baseChangeFunctor (specAlgMap ↥W.functionField ℂ)).mapIso (orbitElemK D h) ≪≫
      abelianBaseChangeCompIso (D.A_h h) D.pK (specAlgMap ↥W.functionField ℂ)
  have heℂ_eq : eℂ.hom = e_η_W.hom ≫ BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom := by
    let pK := D.pK; let η₂ := specAlgMap ↥W.functionField ℂ
    have hsq : BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap pK e_uh.hom) ≫
          (abelianBaseChangeCompIso ((rmAbelianScheme X).baseChange u₂) pK η₂).hom =
        (abelianBaseChangeCompIso (D.A_h h) pK η₂).hom ≫ BoundaryFrame.baseChangeMap (η₂ ≫ pK) e_uh.hom := by
      apply AbelianScheme.toOverHom_injective; apply Over.OverMorphism.ext
      refine bc_hom_ext ?_ ?_
      · simp only [AbelianScheme.toOverHom_comp, Over.comp_left, Category.assoc]
        rw [abelianBaseChangeCompIso_hom_left_comp_bcFst, baseChangeMap_left_comp_bcFst,
          ← Category.assoc _ (BoundaryFrame.bcFst (((rmAbelianScheme X).baseChange u₂).baseChange pK) η₂),
          baseChangeMap_left_comp_bcFst, Category.assoc,
          baseChangeMap_left_comp_bcFst,
          ← Category.assoc _ (BoundaryFrame.bcFst (D.A_h h) (η₂ ≫ pK)),
          abelianBaseChangeCompIso_hom_left_comp_bcFst, Category.assoc]
      · exact (Over.w _).trans (Over.w _).symm
    have hmap : BoundaryFrame.baseChangeMap η₂
          ((orbitElemK D h).hom ≫ BoundaryFrame.baseChangeMap pK e_uh.hom) =
        BoundaryFrame.baseChangeMap η₂ (orbitElemK D h).hom ≫
          BoundaryFrame.baseChangeMap η₂ (BoundaryFrame.baseChangeMap pK e_uh.hom) :=
      (AbelianScheme.baseChangeFunctor η₂).map_comp _ _
    change (abelianBaseChangeCompIso (D.Q h).quotient pK η₂).inv ≫
        BoundaryFrame.baseChangeMap η₂
          ((orbitElemK D h).hom ≫ BoundaryFrame.baseChangeMap pK e_uh.hom) ≫
        (abelianBaseChangeCompIso ((rmAbelianScheme X).baseChange u₂) pK η₂).hom =
      ((abelianBaseChangeCompIso (D.Q h).quotient pK η₂).inv ≫
        BoundaryFrame.baseChangeMap η₂ (orbitElemK D h).hom ≫
        (abelianBaseChangeCompIso (D.A_h h) pK η₂).hom) ≫ BoundaryFrame.baseChangeMap (η₂ ≫ pK) e_uh.hom
    rw [hmap, Category.assoc, Category.assoc, hsq]; simp only [Category.assoc]
  let D_unif := yOrbComplexUnifData U o
  have hτ₁ : (D_unif.η D.τ₁ ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o =
      genericComplexPt eSpec := by
    dsimp only [D_unif, yOrbComplexUnifData]; rw [topLift_comp_ι, yOrbComplexPtC_proj]
    exact (yOrbAbelianComplexPt_tau U.G 𝔫 c₀).trans (orbitGenericComplexPt_eq U c₀).symm
  have hη₁ (τ' : HilbertHalfSpace F) :
      (D_unif.η τ' ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o ≫ u₀ = X.ηU τ' := by
    dsimp only [D_unif, yOrbComplexUnifData]
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj]; exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ'
  have hη₂ (τ' : HilbertHalfSpace F) :
      (D_unif.η τ' ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o ≫ u₂ = X.ηU (γ • τ') := by
    dsimp only [D_unif, yOrbComplexUnifData, u₂]
    rw [topLift_comp_ι, ← Category.assoc, yOrbComplexPtC_proj, ← Category.assoc,
      yOrbAbelianComplexPt_act_orbDiaMat]; exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ')
  have hη₂_gen : genericComplexPt eSpec ≫ u₂ = X.ηU (γ • D.τ₁) := by
    rw [← hτ₁, Category.assoc]; exact hη₂ D.τ₁
  have h_exp_τ₁ :
      let eA₁ := abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange (by rw [← hτ₁, Category.assoc]; exact hη₁ D.τ₁))
      let eA₂ := abelianBaseChangeCompIso (rmAbelianScheme X) u₂ (genericComplexPt eSpec) ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hη₂_gen)
      ∀ v : RMComplexSpace F,
        (X.u D.τ₁).expMap v ≫ AbelianScheme.toOverHom (eA₁.inv ≫
            BoundaryFrame.baseChangeMap (genericComplexPt eSpec) (D.Q h).π ≫ eℂ.hom ≫ eA₂.hom) =
          (X.u (γ • D.τ₁)).expMap (rmMoebiusMap 1 γ D.τ₁ v) := by
    intro eA₁ eA₂ v
    have hdbl := abelianBaseChangeCompIso_double_eq (rmAbelianScheme X) u₀ f_h (genericComplexPt eSpec)
      (D.hη_act h) hη₂_gen
    have hmul : BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom ≫ eA₂.hom =
        (abelianBaseChangeCompIso D.A₀ f_h (genericComplexPt eSpec) ≪≫
          abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (genericComplexPt eSpec ≫ f_h) ≪≫
          eqToIso (congrArg (rmAbelianScheme X).baseChange (D.hη_act h))).hom := by
      have hi : BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom ≫
          BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.inv = 𝟙 _ := by
        change (AbelianScheme.baseChangeFunctor (genericComplexPt eSpec)).map e_uh.hom ≫
            (AbelianScheme.baseChangeFunctor (genericComplexPt eSpec)).map e_uh.inv = 𝟙 _
        rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      have hdbl' : BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.inv ≫
          (abelianBaseChangeCompIso D.A₀ f_h (genericComplexPt eSpec) ≪≫
            abelianBaseChangeCompIso (rmAbelianScheme X) u₀ (genericComplexPt eSpec ≫ f_h) ≪≫
            eqToIso (congrArg (rmAbelianScheme X).baseChange
              (show (genericComplexPt eSpec ≫ f_h) ≫ u₀ = X.ηU (γ • D.τ₁) from D.hη_act h))).hom =
          eA₂.hom := hdbl
      rw [← hdbl', ← Category.assoc, hi, Category.id_comp]; rfl
    rw [heℂ_eq, Category.assoc e_η_W.hom, hmul]
    exact (D.exists_orbitElementHodgeExtension h).choose_spec.choose_spec.1 v
  let e_ext := hodgeIso_of_etaleIsog W g e_uh.hom ≪≫ orbitElemHodgeIso D h
  let e_iso := e_ext ≪≫ hodgeIso_of_etaleIsog W g (D.Q h).π
  have hev :
      haveI := smooth_baseChange ((rmAbelianScheme X).baseChange u₂) g (genericComplexPt eSpec)
      haveI := smooth_baseChange (D.Q h).quotient g (genericComplexPt eSpec)
      haveI : Etale (AbelianScheme.toOverHom eℂ.hom).left := isIso_toOverHom_of_isIso _
      (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) ((rmAbelianScheme X).baseChange u₂) g).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g eℂ.hom).hom =
        (InvertibleSheaf.pullback (genericComplexPt eSpec)).map e_ext.hom ≫
          (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) (D.Q h).quotient g).hom := by
    have := smooth_baseChange ((rmAbelianScheme X).baseChange u₂) g (genericComplexPt eSpec)
    have := smooth_baseChange (D.A_h h) g (genericComplexPt eSpec)
    have := smooth_baseChange (D.Q h).quotient g (genericComplexPt eSpec)
    have : Etale (AbelianScheme.toOverHom e_η_W.hom).left := isIso_toOverHom_of_isIso _
    have : Etale (AbelianScheme.toOverHom (BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom)).left :=
      etale_baseChangeMap _ _
    have : Etale (AbelianScheme.toOverHom
        (e_η_W.hom ≫ BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom)).left :=
      etale_toOverHom_comp _ _
    have : Etale (AbelianScheme.toOverHom eℂ.hom).left := isIso_toOverHom_of_isIso _
    have hcomp := congrArg Iso.hom ((hodgeIso_of_etaleIsog_congr (Spec (.of ℂ)) g heℂ_eq).trans
      (hodgeIso_of_etaleIsog_comp (Spec (.of ℂ)) g e_η_W.hom
        (BoundaryFrame.baseChangeMap (genericComplexPt eSpec) e_uh.hom)))
    dsimp only [Iso.trans_hom] at hcomp
    have hnat := globalHodgeLineBaseChangeIso_natural (genericComplexPt eSpec) g e_uh.hom
    have hstep : (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) (D.A_h h) g).hom ≫
          (hodgeIso_of_etaleIsog (Spec (.of ℂ)) g e_η_W.hom).hom =
        (InvertibleSheaf.pullback (genericComplexPt eSpec)).map (orbitElemHodgeIso D h).hom ≫
          (globalHodgeLineBaseChangeIso (genericComplexPt eSpec) (D.Q h).quotient g).hom :=
      (D.exists_orbitElementHodgeExtension h).choose_spec.choose_spec.2
        (specAlgMap ↥W.functionField ℂ)
    dsimp only [e_ext, Iso.trans_hom]
    rw [hcomp, Functor.map_comp, ← Category.assoc, ← hnat, Category.assoc, hstep]; rfl
  have hlat_sub : ∀ v : Fin 2 → F, v ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) →
      v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice ((P.t c₀) : FractionalIdeal (𝓞 F)⁰ F) :=
    fun v hv ↦ Submodule.smul_le_right ((D.hlat h v).mp hv)
  have he_at_τ₁ := eval_at_pt_of_hodgeIso X X u₀ u₂ (D.Q h).quotient (D.Q h).π
    (genericComplexPt eSpec) eℂ e_ext hev D.hη₀ hη₂_gen h_exp_τ₁
  have hall := hodgeIso_fiber_det_all_tau X X eSpec u₀ u₂ (D.hγ_plus h) hlat_sub
    (D.Q h).quotient (D.Q h).π eℂ heℂ_aut (yOrbComplexBase U.G 𝔫 o) (yOrbComplexProj U.G 𝔫 o)
    D_unif D.τ₁ hτ₁ hη₁ hη₂ h_exp_τ₁ e_iso he_at_τ₁ τ
  have hx_eq : (D_unif.η τ ≫ (⊤ : (yOrbComplexScheme U.G 𝔫 o).Opens).ι) ≫ yOrbComplexProj U.G 𝔫 o = x := by
    dsimp only [D_unif, yOrbComplexUnifData, x]; rw [topLift_comp_ι, yOrbComplexPtC_proj]
  have hall_x : (InvertibleSheaf.pullback x).map e_iso.hom ≫
        (rmPullbackTriv X u₀ x τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom =
      (rmPullbackTriv X u₂ x (γ • τ) (by rw [← hx_eq, Category.assoc]; exact hη₂ τ)).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
    have htr : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ W} (hy : y₁ = y₂) (h1 : y₁ ≫ u₀ = X.ηU τ)
        (h2 : y₁ ≫ u₂ = X.ηU (γ • τ)),
        (InvertibleSheaf.pullback y₁).map e_iso.hom ≫ (rmPullbackTriv X u₀ y₁ τ h1).hom =
          (rmPullbackTriv X u₂ y₁ (γ • τ) h2).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) →
        (InvertibleSheaf.pullback y₂).map e_iso.hom ≫ (rmPullbackTriv X u₀ y₂ τ (hy ▸ h1)).hom =
          (rmPullbackTriv X u₂ y₂ (γ • τ) (hy ▸ h2)).hom ≫
            ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
              (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := by
      intro _ _ hy _ _ H; subst hy; exact H
    exact htr hx_eq _ _ hall
  have hcancel_uh : (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫ (hodgeIso_of_etaleIsog W g e_uh.hom).hom = 𝟙 _ := by
    rw [hodgeIso_of_etaleIsog_inv, Iso.inv_hom_id]
  have hlin_eq : linωInvHom (orbitLin₀ U o) h = (orbitBetaIso D h).hom :=
    linωInvHom_mkOrbitHodgeLinearization D h
  let u_ℂ := (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit⁻¹
  have hu_spec : (u_ℂ : Γ(Spec (.of ℂ), ⊤)) = toSpecℂ ⊤ ((Ideal.absNorm (D.𝔞 h) : ℂ)⁻¹) := by
    have hN0 : (Ideal.absNorm (D.𝔞 h) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))
    have hmul : (u_ℂ : Γ(Spec (.of ℂ), ⊤)) * toSpecℂ ⊤ (Ideal.absNorm (D.𝔞 h) : ℂ) = 1 := by
      rw [map_natCast]
      simpa only [u_ℂ, IsUnit.unit_spec] using
        (isUnit_natCast_specComplex (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h))).unit.inv_mul
    have hmul2 : toSpecℂ ⊤ ((Ideal.absNorm (D.𝔞 h) : ℂ)⁻¹) * toSpecℂ ⊤ (Ideal.absNorm (D.𝔞 h) : ℂ) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hN0, map_one]
    exact ((isUnit_iff_ne_zero.mpr hN0).map (toSpecℂ ⊤)).mul_right_cancel (hmul.trans hmul2.symm)
  have hbeta_split : (orbitBetaIso D h).hom =
      ((globalHodgeLineBaseChangeIso f_h D.A₀ g).hom ≫
        (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫ e_iso.hom ≫
        (globalSectionsSmulIso D.ω₀ (D.uUnit h)).hom :
          (InvertibleSheaf.pullback f_h).obj D.ω₀ ⟶ D.ω₀) := by
    dsimp only [orbitBetaIso, e_iso, e_ext, Iso.trans_hom]
    simp only [Category.assoc]; rw [reassoc_of% hcancel_uh]
  have hrm_eq : (rmPullbackTriv X u₀ (x ≫ f_h) (γ • τ) (by
        rw [yOrbAbelianComplexPt_act_orbDiaMat]; exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ))).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine W D.A₀ g))
          (yOrbAbelianComplexPt_act_orbDiaMat U c₀ h τ)) ≫
        (rmPullbackTriv X u₀ (yOrbAbelianComplexPt U.G 𝔫 c₀ (γ • τ)) (γ • τ)
          (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ))).hom := by
    have hgen : ∀ {y₁ y₂ : Spec (.of ℂ) ⟶ W} (hy : y₁ = y₂) (h2 : y₂ ≫ u₀ = X.ηU (γ • τ)),
        (rmPullbackTriv X u₀ y₁ (γ • τ) (hy ▸ h2)).hom =
          eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine W D.A₀ g)) hy) ≫
            (rmPullbackTriv X u₀ y₂ (γ • τ) h2).hom := by
      intro _ _ hy _; subst hy; simp
    exact hgen (yOrbAbelianComplexPt_act_orbDiaMat U c₀ h τ) (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ))
  have hmap_beta : (InvertibleSheaf.pullback x).map (orbitBetaIso D h).hom =
      (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f_h D.A₀ g).hom ≫
        (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫
        (InvertibleSheaf.pullback x).map e_iso.hom ≫
        (InvertibleSheaf.pullback x).map (globalSectionsSmulIso (globalHodgeLine W D.A₀ g) (D.uUnit h)).hom := by
    rw [hbeta_split]; simp only [Functor.map_comp]; rfl
  have hmap_lin : (InvertibleSheaf.pullback x).map (linωInvHom (orbitLin₀ U o) h) =
      (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f_h D.A₀ g).hom ≫
        (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫
        (InvertibleSheaf.pullback x).map e_iso.hom ≫
        (InvertibleSheaf.pullback x).map (globalSectionsSmulIso (globalHodgeLine W D.A₀ g) (D.uUnit h)).hom :=
    (congrArg (InvertibleSheaf.pullback x).map hlin_eq).trans hmap_beta
  have hmain : (InvertibleSheaf.pullbackComp x f_h).inv.app (globalHodgeLine W D.A₀ g) ≫
        ((InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f_h D.A₀ g).hom ≫
          (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫
          (InvertibleSheaf.pullback x).map e_iso.hom ≫
          (InvertibleSheaf.pullback x).map (globalSectionsSmulIso (globalHodgeLine W D.A₀ g) (D.uUnit h)).hom) ≫
        (rmPullbackTriv X u₀ x τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj (globalHodgeLine W D.A₀ g))
          (yOrbAbelianComplexPt_act_orbDiaMat U c₀ h τ)) ≫
        (rmPullbackTriv X u₀ (yOrbAbelianComplexPt U.G 𝔫 c₀ (γ • τ)) (γ • τ)
          (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ))).hom ≫
        ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ (automorphyFactor 1 (orbDiaMat U c₀ h) τ))) := by
    simp only [Category.assoc]
    rw [pullback_globalSectionsSmulIso, units_map_appTop_inv_nat x (D.hN_unit h)
        (Ideal.absNorm_eq_zero_iff.not.mpr (D.h𝔞_ne h)),
      globalSectionsSmulIso_natural (rmPullbackTriv X u₀ x τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom u_ℂ]
    have hall_x' : (InvertibleSheaf.pullback x).map e_iso.hom ≫
          (rmPullbackTriv X u₀ x τ (yOrbAbelianComplexPt_comp_orbToAbelian₀ U o τ)).hom =
        (rmPullbackTriv X u₂ x (γ • τ) (by rw [← hx_eq, Category.assoc]; exact hη₂ τ)).hom ≫
          ObjectProperty.homMk ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
            (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) := hall_x
    have hrmpb : (InvertibleSheaf.pullbackComp x f_h).inv.app (globalHodgeLine W D.A₀ g) ≫
          (InvertibleSheaf.pullback x).map (globalHodgeLineBaseChangeIso f_h D.A₀ g).hom ≫
          (InvertibleSheaf.pullback x).map (hodgeIso_of_etaleIsog W g e_uh.inv).hom ≫
          (rmPullbackTriv X u₂ x (γ • τ) (by rw [← hx_eq, Category.assoc]; exact hη₂ τ)).hom =
        (rmPullbackTriv X u₀ (x ≫ f_h) (γ • τ) (by
          rw [yOrbAbelianComplexPt_act_orbDiaMat]; exact yOrbAbelianComplexPt_comp_orbToAbelian₀ U o (γ • τ))).hom :=
      rmPullbackTriv_comp_pullback X f_h u₀ x (γ • τ) (by rw [← hx_eq, Category.assoc]; exact hη₂ τ)
    rw [reassoc_of% hall_x', reassoc_of% hrmpb, hrm_eq, Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    apply ObjectProperty.hom_ext
    change ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ (rmMoebiusMap 1 γ τ).toLinearMap.det)) ≫
        ((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (u_ℂ : Γ(Spec (.of ℂ), ⊤))) = _
    rw [hu_spec, ← Scheme.Modules.globalSectionsSmul_mul, ← map_mul]
    exact congrArg (fun z ↦ (𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul (toSpecℂ ⊤ z))
      (absNorm_inv_mul_det_rmMoebiusMap_eq_automorphyFactor (D.hγ_plus h) (D.hlat h) τ)
  exact (congrArg (fun φ ↦ (InvertibleSheaf.pullbackComp x f_h).inv.app (orbitω₀ U o) ≫ φ ≫
    (orbitTriv₀ U o τ).hom) hmap_lin).trans hmain

end OrbitLinEvalMain

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
