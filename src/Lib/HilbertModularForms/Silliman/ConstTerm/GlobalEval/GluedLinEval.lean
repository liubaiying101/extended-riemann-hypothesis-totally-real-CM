module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.AutomorphyPowHelpers
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.FiberTrivPow
public import Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval.GluedLinEvalAux
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitHodgeLinAssembly

/-!
# Glued Linearization Sheet Reduction

1. `disjointFiberLinData_sheet_comm`: generic sheet-level reduction of a glued `SheafLinearization`
   under `mkTrueCoverGluedPullbackIsoExplicitBundle`.
2. `sheetIncl`, `sheetGlueIso`, `sheetIncl_act`, `trueCoverGluedHodgeLin_sheet_comm`:
   specialization to `trueCoverGluedHodgeLin P p 𝔫`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Scheme.Modules TauCeti.GlobalNumberFields TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Inst
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Classical Function nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section GenericDisjointGlueSheet

private lemma eqToHom_obj_hom {X : Scheme.{0}} {L₁ L₂ : InvertibleSheaf X} (h : L₁ = L₂) :
    (eqToHom h).hom = eqToHom (congrArg (·.obj) h) := by
  subst h; rfl

private lemma restrictIso_eq_of_fun_eq {X : Scheme.{0}} {J : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W))
    {M₁ M₂ : ∀ j : J, (W j).toScheme.Modules} (hM : M₁ = M₂) (j : J)
    (g : (Scheme.Modules.pullback (W j).ι).obj (disjointGlue W M₁) ⟶ M₁ j)
    (hg : ((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app (disjointGlue W M₁)).inv ≫
      (restrictDisjointGlueIso M₁ hdisj j).hom = g) :
    eqToHom (congrArg (fun M ↦ (Scheme.Modules.pullback (W j).ι).obj (disjointGlue W M)) hM.symm) ≫
      g ≫ eqToHom (congrFun hM j) =
      ((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app (disjointGlue W M₂)).inv ≫
        (restrictDisjointGlueIso M₂ hdisj j).hom := by
  subst hM; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; exact hg.symm

private lemma sheet_comm_of_obj_eq {X U₀ : Scheme.{0}} {f₁ f₂ : U₀ ⟶ X} {g₁ : X ⟶ X} {g₂ : U₀ ⟶ U₀}
    {M₁ M₂ : X.Modules} {N L₀ : U₀.Modules}
    (hG : M₁ = M₂)
    (β₁ : (Scheme.Modules.pullback g₁).obj M₁ ⟶ M₁)
    (β₂ : (Scheme.Modules.pullback g₁).obj M₂ ⟶ M₂)
    (hβ : eqToHom (congrArg (Scheme.Modules.pullback g₁).obj hG.symm) ≫ β₁ ≫ eqToHom hG = β₂)
    (p₁ : L₀ = (Scheme.Modules.pullback (f₁ ≫ g₁)).obj M₁)
    (p₂ : (Scheme.Modules.pullback f₁).obj M₁ = (Scheme.Modules.pullback f₁).obj M₂)
    (p₃ : L₀ = (Scheme.Modules.pullback (g₂ ≫ f₂)).obj M₁)
    (p₄ : (Scheme.Modules.pullback g₂).obj ((Scheme.Modules.pullback f₂).obj M₁) =
      (Scheme.Modules.pullback g₂).obj ((Scheme.Modules.pullback f₂).obj M₂))
    (tailL : (Scheme.Modules.pullback f₁).obj M₂ ⟶ N)
    (tailR : (Scheme.Modules.pullback g₂).obj ((Scheme.Modules.pullback f₂).obj M₂) ⟶ N)
    (hmain : eqToHom (p₁.trans (congrArg (Scheme.Modules.pullback (f₁ ≫ g₁)).obj hG)) ≫
        (Scheme.Modules.pullbackComp f₁ g₁).inv.app M₂ ≫
        (Scheme.Modules.pullback f₁).map β₂ ≫ tailL =
      eqToHom (p₃.trans (congrArg (Scheme.Modules.pullback (g₂ ≫ f₂)).obj hG)) ≫
        (Scheme.Modules.pullbackComp g₂ f₂).inv.app M₂ ≫ tailR) :
    eqToHom p₁ ≫ (Scheme.Modules.pullbackComp f₁ g₁).inv.app M₁ ≫
        (Scheme.Modules.pullback f₁).map β₁ ≫ eqToHom p₂ ≫ tailL =
      eqToHom p₃ ≫ (Scheme.Modules.pullbackComp g₂ f₂).inv.app M₁ ≫ eqToHom p₄ ≫ tailR := by
  subst hG; simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hβ hmain ⊢
  subst hβ; exact hmain

private lemma sheafLin_beta_of_heq {X : Scheme.{0}} {G : Type} [Group G] {σ : G →* Aut X}
    {M₁ M₂ : X.Modules} (hG : M₁ = M₂) (L₁ : SheafLinearization σ M₁)
    (L₂ : SheafLinearization σ M₂) (hL : HEq L₁ L₂) (g : G) :
    eqToHom (congrArg (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj hG.symm) ≫
      L₁.β g ≫ eqToHom hG = L₂.β g := by
  subst hG; cases hL; simp

private lemma gluedPullbackIso_hom_hom {X : Scheme.{0}} {O : Type} {Q : O → Type}
    (W : (Σ o : O, Q o) → X.Opens) (hdisj : Pairwise (Disjoint on W))
    (hcover : ⨆ idx, W idx = ⊤) (U₀ : O → Scheme.{0})
    (subIso : ∀ idx : Σ o : O, Q o, (W idx).toScheme ≅ U₀ idx.1)
    (ω₀ : ∀ o : O, InvertibleSheaf (U₀ o)) (o : O) (q : Q o) :
    let ω_glob := mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀
    let G_sheaf := disjointGlue W (gluedCompMod W Sigma.fst U₀
      (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj))
    have hG_eq : ω_glob.obj = G_sheaf :=
      congrArg (disjointGlue W) (funext fun k ↦ InvertibleSheaf.pullback_obj_obj (subIso k).hom (ω₀ k.fst))
    (mkTrueCoverGluedPullbackIsoExplicitBundle W hdisj hcover U₀ subIso ω₀ o q).hom.hom =
      eqToHom ((InvertibleSheaf.pullback_obj_obj ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι) ω_glob).trans
        (congrArg (Scheme.Modules.pullback ((subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι)).obj hG_eq)) ≫
      (Scheme.Modules.pullbackComp (subIso ⟨o, q⟩).inv (W ⟨o, q⟩).ι).inv.app G_sheaf ≫
      (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map
        (glueProjAdj W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩) ≫
      (Scheme.Modules.pullbackComp (subIso ⟨o, q⟩).inv (subIso ⟨o, q⟩).hom).hom.app (ω₀ o).obj ≫
      (Scheme.Modules.pullbackCongr (subIso ⟨o, q⟩).inv_hom_id).hom.app (ω₀ o).obj ≫
      (Scheme.Modules.pullbackId (U₀ o)).hom.app (ω₀ o).obj := by
  intro ω_glob G_sheaf hG_eq
  have hradj := restrictDisjointGlueIso_eq_glueProjAdj W hdisj Sigma.fst U₀
    (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩
  dsimp only [mkTrueCoverGluedPullbackIsoExplicitBundle, pullbackInvertibleSheafDisjointGlueIso,
    Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.app_hom, Iso.app_inv]
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
    InvertibleSheaf.pullbackComp_hom_app_hom, InvertibleSheaf.pullbackId_hom_app_hom,
    eqToHom_obj_hom, Category.assoc]
  have hM : gluedCompMod W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) =
      (fun k : Σ o : O, Q o ↦ ((InvertibleSheaf.pullback (subIso k).hom).obj (ω₀ k.fst)).obj) :=
    funext fun k ↦ (InvertibleSheaf.pullback_obj_obj (subIso k).hom (ω₀ k.fst)).symm
  have hmap_iso :
      ((InvertibleSheaf.pullback (subIso ⟨o, q⟩).inv).mapIso
        ((SheafOfModules.isInvertible (W ⟨o, q⟩).toScheme).isoMk
          (eqToIso (InvertibleSheaf.pullback_obj_obj (W ⟨o, q⟩).ι ω_glob) ≪≫
            ((Scheme.Modules.restrictFunctorIsoPullback (W ⟨o, q⟩).ι).app ω_glob.obj).symm ≪≫
            restrictDisjointGlueIso (fun k ↦ ((InvertibleSheaf.pullback (subIso k).hom).obj
              (ω₀ k.fst)).obj) hdisj ⟨o, q⟩))).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj (subIso ⟨o, q⟩).inv
          ((InvertibleSheaf.pullback (W ⟨o, q⟩).ι).obj ω_glob)) ≫
        (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj (W ⟨o, q⟩).ι ω_glob)) ≫
        (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map
          ((Scheme.Modules.pullback (W ⟨o, q⟩).ι).map (eqToHom hG_eq)) ≫
        (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map
          (glueProjAdj W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩) ≫
        eqToHom (by
          rw [show gluedCompMod W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom)
              (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩ =
              ((InvertibleSheaf.pullback (subIso ⟨o, q⟩).hom).obj (ω₀ o)).obj from
              (InvertibleSheaf.pullback_obj_obj (subIso ⟨o, q⟩).hom (ω₀ o)).symm]
          exact (InvertibleSheaf.pullback_obj_obj (subIso ⟨o, q⟩).inv _).symm) := by
    erw [InvertibleSheaf.pullback_map]
    refine congrArg (eqToHom _ ≫ ·) ?_
    have hstep := restrictIso_eq_of_fun_eq W hdisj hM ⟨o, q⟩
      (glueProjAdj W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩) hradj
    have h2 : eqToHom (InvertibleSheaf.pullback_obj_obj (W ⟨o, q⟩).ι ω_glob) ≫
          ((Scheme.Modules.restrictFunctorIsoPullback (W ⟨o, q⟩).ι).app ω_glob.obj).inv ≫
          (restrictDisjointGlueIso (fun k ↦ ((InvertibleSheaf.pullback (subIso k).hom).obj
            (ω₀ k.fst)).obj) hdisj ⟨o, q⟩).hom =
        eqToHom (InvertibleSheaf.pullback_obj_obj (W ⟨o, q⟩).ι ω_glob) ≫
          (Scheme.Modules.pullback (W ⟨o, q⟩).ι).map (eqToHom hG_eq) ≫
          glueProjAdj W Sigma.fst U₀ (fun idx ↦ (subIso idx).hom) (fun o' ↦ (ω₀ o').obj) ⟨o, q⟩ ≫
          eqToHom (congrFun hM ⟨o, q⟩) := by
      rw [eqToHom_map]
      exact congrArg (eqToHom (InvertibleSheaf.pullback_obj_obj (W ⟨o, q⟩).ι ω_glob) ≫ ·) hstep.symm
    have h1 := congrArg ((Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map · ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj (subIso ⟨o, q⟩).inv _).symm) h2
    refine h1.trans ?_
    simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans]
  erw [hmap_iso]
  have hnat := (Scheme.Modules.pullbackComp (subIso ⟨o, q⟩).inv (W ⟨o, q⟩).ι).inv.naturality
    (eqToHom hG_eq)
  dsimp only [Functor.comp_map] at hnat
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_map,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.assoc]
  rw [show eqToHom (congrArg (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).obj
        (congrArg (Scheme.Modules.pullback (W ⟨o, q⟩).ι).obj hG_eq)) =
      (Scheme.Modules.pullback (subIso ⟨o, q⟩).inv).map
        ((Scheme.Modules.pullback (W ⟨o, q⟩).ι).map (eqToHom hG_eq)) by simp only [eqToHom_map]]
  rw [reassoc_of% hnat.symm, eqToHom_map, eqToHom_trans_assoc]

/-- Generic sheet-level reduction of `DisjointFiberLinData.toSheafLinearization`. -/
theorem disjointFiberLinData_sheet_comm {X : Scheme.{0}} {G O : Type} [Group G]
    {σ : G →* Aut X} {Q : O → Type} (W : (Σ o : O, Q o) → X.Opens)
    (hdisj : Pairwise (Disjoint on W)) (hcover : ⨆ idx, W idx = ⊤)
    (U₀ : O → Scheme.{0}) (subIso : ∀ idx : Σ o : O, Q o, (W idx).toScheme ≅ U₀ idx.1)
    (ω₀ : ∀ o : O, InvertibleSheaf (U₀ o))
    {B : O → Type} [∀ o, Group (B o)] {σ₀ : ∀ o, B o →* Aut (U₀ o)}
    {L₀ : ∀ o, SheafLinearization (σ₀ o) (ω₀ o).obj}
    (D : DisjointFiberLinData σ W U₀ (fun idx ↦ (subIso idx).hom) (fun o ↦ (ω₀ o).obj) B σ₀ L₀)
    (g : G) (o : O) (q : Q o) :
    let ω_glob := mkTrueCoverGluedHodgeSheaf W hdisj hcover U₀ subIso ω₀
    let q' := D.actQ o g⁻¹ q
    let h_orb := D.γ g ⟨o, q⟩
    let incl := (subIso ⟨o, q⟩).inv ≫ (W ⟨o, q⟩).ι
    let incl' := (subIso ⟨o, q'⟩).inv ≫ (W ⟨o, q'⟩).ι
    have hact : incl ≫ (σ g⁻¹).asIso.hom = (σ₀ o h_orb⁻¹).asIso.hom ≫ incl' := by
      dsimp only [incl, incl', q', h_orb]
      rw [Category.assoc, ← D.hφ g⁻¹ ⟨o, q⟩, ← Category.assoc,
        show (subIso ⟨o, q⟩).inv ≫ D.φ g⁻¹ ⟨o, q⟩ =
            (σ₀ o (D.γ g ⟨o, q⟩)⁻¹).asIso.hom ≫ (subIso ⟨o, D.actQ o g⁻¹ q⟩).inv by
          rw [← cancel_mono (subIso ⟨o, D.actQ o g⁻¹ q⟩).hom, Category.assoc, Category.assoc,
            Iso.inv_hom_id, Category.comp_id, D.hcomm g ⟨o, q⟩, ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp],
        Category.assoc]
    (InvertibleSheaf.pullbackComp incl (σ g⁻¹).asIso.hom).inv.app ω_glob ≫
        (InvertibleSheaf.pullback incl).map (linωInvHom D.toSheafLinearization g) ≫
        (mkTrueCoverGluedPullbackIsoExplicitBundle W hdisj hcover U₀ subIso ω₀ o q).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob) hact) ≫
        (InvertibleSheaf.pullbackComp (σ₀ o h_orb⁻¹).asIso.hom incl').inv.app ω_glob ≫
        (InvertibleSheaf.pullback (σ₀ o h_orb⁻¹).asIso.hom).map
          (mkTrueCoverGluedPullbackIsoExplicitBundle W hdisj hcover U₀ subIso ω₀ o q').hom ≫
        linωInvHom (L₀ o) h_orb := by
  intro ω_glob q' h_orb incl incl' hact
  let f : ∀ idx : Σ o : O, Q o, (W idx).toScheme ⟶ U₀ idx.1 := fun idx ↦ (subIso idx).hom
  let ℳ₀ : ∀ o' : O, (U₀ o').Modules := fun o' ↦ (ω₀ o').obj
  let subInv := (subIso ⟨o, q⟩).inv
  let subInv' := (subIso ⟨o, q'⟩).inv
  let φ_g := D.φ g⁻¹ ⟨o, q⟩
  have hsub_φ : subInv ≫ φ_g = (σ₀ o h_orb⁻¹).asIso.hom ≫ subInv' := by
    rw [← cancel_mono (subIso ⟨o, q'⟩).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, D.hcomm g ⟨o, q⟩, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hβ_w := disjointFiberLinData_beta_proj D g ⟨o, q⟩
  have hnat_pc := (Scheme.Modules.pullbackComp subInv (W ⟨o, q⟩).ι).inv.naturality
    (D.toSheafLinearization.β g)
  dsimp only [Functor.comp_map] at hnat_pc
  have hnat_gproj := ((Scheme.Modules.pullbackComp (σ₀ o h_orb⁻¹).asIso.hom subInv').hom ≫
      (Scheme.Modules.pullbackCongr hsub_φ.symm).hom ≫
      (Scheme.Modules.pullbackComp subInv φ_g).inv).naturality
    (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨o, q'⟩)
  simp only [NatTrans.comp_app, Functor.comp_map, Category.assoc] at hnat_gproj
  let G_sheaf : X.Modules := disjointGlue W (gluedCompMod W Sigma.fst U₀ f ℳ₀)
  have htop := pullback_coherence_top subInv subInv' (W ⟨o, q⟩).ι (W ⟨o, q'⟩).ι
    (σ g⁻¹).asIso.hom (σ₀ o h_orb⁻¹).asIso.hom φ_g (D.hφ g⁻¹ ⟨o, q⟩) hsub_φ hact G_sheaf
  have hbot := pullback_coherence_bot subInv subInv' (f ⟨o, q⟩) (f ⟨o, q'⟩)
    (σ₀ o h_orb⁻¹).asIso.hom φ_g (subIso ⟨o, q⟩).inv_hom_id (subIso ⟨o, q'⟩).inv_hom_id
    (D.hcomm g ⟨o, q⟩) hsub_φ (ℳ₀ o) ((L₀ o).β h_orb)
  have hmain : (Scheme.Modules.pullbackComp (subInv ≫ (W ⟨o, q⟩).ι) (σ g⁻¹).asIso.hom).inv.app G_sheaf ≫
        (Scheme.Modules.pullback (subInv ≫ (W ⟨o, q⟩).ι)).map (D.toSheafLinearization.β g) ≫
        (Scheme.Modules.pullbackComp subInv (W ⟨o, q⟩).ι).inv.app G_sheaf ≫
        (Scheme.Modules.pullback subInv).map (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨o, q⟩) ≫
        (Scheme.Modules.pullbackComp subInv (f ⟨o, q⟩)).hom.app (ℳ₀ o) ≫
        (Scheme.Modules.pullbackCongr (subIso ⟨o, q⟩).inv_hom_id).hom.app (ℳ₀ o) ≫
        (Scheme.Modules.pullbackId (U₀ o)).hom.app (ℳ₀ o) =
      (Scheme.Modules.pullbackCongr hact).hom.app G_sheaf ≫
        (Scheme.Modules.pullbackComp (σ₀ o h_orb⁻¹).asIso.hom (subInv' ≫ (W ⟨o, q'⟩).ι)).inv.app G_sheaf ≫
        (Scheme.Modules.pullback (σ₀ o h_orb⁻¹).asIso.hom).map
          ((Scheme.Modules.pullbackComp subInv' (W ⟨o, q'⟩).ι).inv.app G_sheaf ≫
            (Scheme.Modules.pullback subInv').map (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨o, q'⟩) ≫
            (Scheme.Modules.pullbackComp subInv' (f ⟨o, q'⟩)).hom.app (ℳ₀ o) ≫
            (Scheme.Modules.pullbackCongr (subIso ⟨o, q'⟩).inv_hom_id).hom.app (ℳ₀ o) ≫
            (Scheme.Modules.pullbackId (U₀ o)).hom.app (ℳ₀ o)) ≫
        (L₀ o).β h_orb := by
    rw [reassoc_of% hnat_pc, ← Functor.map_comp_assoc, hβ_w]
    simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% htop]
    rw [reassoc_of% hnat_gproj.symm]
    rw [hbot]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc,
      Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp, Functor.map_comp]
  apply ObjectProperty.hom_ext
  simp only [ObjectProperty.FullSubcategory.comp_hom, linωInvHom, ObjectProperty.homMk_hom,
    InvertibleSheaf.pullbackComp_inv_app_hom, InvertibleSheaf.pullback_map,
    gluedPullbackIso_hom_hom W hdisj hcover U₀ subIso ω₀ o q,
    gluedPullbackIso_hom_hom W hdisj hcover U₀ subIso ω₀ o q',
    eqToHom_obj_hom, Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  have hG_eq : ω_glob.obj = G_sheaf :=
    congrArg (disjointGlue W) (funext fun k ↦ InvertibleSheaf.pullback_obj_obj (subIso k).hom (ω₀ k.fst))
  have hmain' := congrArg
    (eqToHom ((InvertibleSheaf.pullback_obj_obj (incl ≫ (σ g⁻¹).asIso.hom) ω_glob).trans
      (congrArg (Scheme.Modules.pullback (incl ≫ (σ g⁻¹).asIso.hom)).obj hG_eq)) ≫ ·) hmain
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
    Category.assoc, Functor.map_comp, Functor.id_obj] at hmain' ⊢
  have hβ := sheafLin_beta_of_heq hG_eq (D.toSheafLinearization : SheafLinearization σ ω_glob.obj)
    D.toSheafLinearization HEq.rfl g
  exact sheet_comm_of_obj_eq hG_eq
    ((D.toSheafLinearization : SheafLinearization σ ω_glob.obj).β g)
    (D.toSheafLinearization.β g) hβ _ _ _ _ _ _ hmain'

end GenericDisjointGlueSheet

section TrueCoverSheetReduction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  (P : PolarizationData F) (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰)

/-- Sheet inclusion `(yOrbAbelianOpenμ U.G 𝔫 c₀).toScheme ⟶ (yTrueAbelianOpenμ U.G 𝔫).toScheme`. -/
def sheetIncl (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (yOrbAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫 (orbitBaseClass 𝔫 o)).toScheme ⟶
      (yTrueAbelianOpenμ (mkTrueSetup P p 𝔫).G 𝔫).toScheme :=
  (yTrueSubOpenIsoμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).inv ≫
    (yTrueSubOpenμ (mkTrueSetup P p 𝔫).G 𝔫 ⟨o, q⟩).ι

/-- Explicit glued pullback iso on sheet `(o, q)`. -/
def sheetGlueIso (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    (InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).obj (trueCoverGluedHodgeSheaf P p 𝔫) ≅
      orbitω₀ (mkTrueSetup P p 𝔫) o :=
  let U := mkTrueSetup P p 𝔫
  mkTrueCoverGluedPullbackIsoExplicitBundle
    (yTrueSubOpenμ U.G 𝔫) (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
    (fun o' ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
    (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U) o q

theorem sheetIncl_act (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫
    let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
    let σ₀ := yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    let q' := trueCoverActQ P p 𝔫 o g⁻¹ q
    let h_orb := (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹
    sheetIncl P p 𝔫 o q ≫ (σ_glob g⁻¹).asIso.hom =
      (σ₀ h_orb⁻¹).asIso.hom ≫ sheetIncl P p 𝔫 o q' := by
  let U := mkTrueSetup P p 𝔫
  let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
  let σ₀ := yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)
  let q' := trueCoverActQ P p 𝔫 o g⁻¹ q
  let h_orb := (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹
  change ((yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι) ≫
      (σ_glob g⁻¹).asIso.hom =
    (σ₀ h_orb⁻¹).asIso.hom ≫
      (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q'⟩).inv ≫ (yTrueSubOpenμ U.G 𝔫 ⟨o, q'⟩).ι
  apply (cancel_mono (yTrueAbelianOpenμ U.G 𝔫).ι).mp
  have hrU := restrictAction_hom_ι (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫) g⁻¹
  have hr0 := restrictAction_hom_ι (yOrbActμ U.G 𝔫 (orbitBaseClass 𝔫 o))
    (isInvariant_yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)) (yTrueActElem U.G 𝔫 g⁻¹ o q)
  have hact := yTrueιμ_act U.G 𝔫 g⁻¹ o q
  have hc1 := yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q⟩
  have hc2 := yTrueSubOpenIsoμ_hom_comp U.G 𝔫 ⟨o, q'⟩
  have hinv1 : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q := by
    rw [← hc1, Iso.inv_hom_id_assoc]
  have hinv2 : (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q'⟩).inv ≫
      (yTrueSubOpenμ U.G 𝔫 ⟨o, q'⟩).ι ≫ (yTrueAbelianOpenμ U.G 𝔫).ι =
      (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o)).ι ≫ yTrueιμ U.G 𝔫 o q' := by
    rw [← hc2, Iso.inv_hom_id_assoc]
  simp only [Category.assoc]
  rw [hrU, ← Category.assoc (yTrueSubOpenμ U.G 𝔫 ⟨o, q⟩).ι,
    ← Category.assoc (yTrueSubOpenIsoμ U.G 𝔫 ⟨o, q⟩).inv, hinv1, Category.assoc, hact,
    show h_orb⁻¹ = yTrueActElem U.G 𝔫 g⁻¹ o q from inv_inv _, hinv2,
    ← Category.assoc ((σ₀ _).asIso.hom)]
  dsimp only [σ₀, yOrbAbelianActμ]
  rw [hr0, Category.assoc]; rfl

/-- **Sheet-level linearization reduction:** on every orbit sheet `⟨o, q⟩`, `trueCoverGluedHodgeLin`
at `g` pulls back via `sheetGlueIso` to `orbitLin₀` at `h_orb = (yTrueActElem g⁻¹ o q)⁻¹`. -/
theorem trueCoverGluedHodgeLin_sheet_comm (g : TrueCoverGroup (mkTrueSetup P p 𝔫).G 𝔫)
    (o : OrbitIndex 𝔫) (q : OrbitQ 𝔫) :
    let U := mkTrueSetup P p 𝔫
    let σ_glob := restrictAction (yTrueActμ U.G 𝔫) (isInvariant_yTrueAbelianOpenμ U.G 𝔫)
    let σ₀ := yOrbAbelianActμ U.G 𝔫 (orbitBaseClass 𝔫 o)
    let q' := trueCoverActQ P p 𝔫 o g⁻¹ q
    let h_orb := (yTrueActElem U.G 𝔫 g⁻¹ o q)⁻¹
    let ω_glob := trueCoverGluedHodgeSheaf P p 𝔫
    (InvertibleSheaf.pullbackComp (sheetIncl P p 𝔫 o q) (σ_glob g⁻¹).asIso.hom).inv.app ω_glob ≫
        (InvertibleSheaf.pullback (sheetIncl P p 𝔫 o q)).map
          (linωInvHom (trueCoverGluedHodgeLin P p 𝔫) g) ≫
        (sheetGlueIso P p 𝔫 o q).hom =
      eqToHom (congrArg (fun k ↦ (InvertibleSheaf.pullback k).obj ω_glob)
          (sheetIncl_act P p 𝔫 g o q)) ≫
        (InvertibleSheaf.pullbackComp (σ₀ h_orb⁻¹).asIso.hom (sheetIncl P p 𝔫 o q')).inv.app ω_glob ≫
        (InvertibleSheaf.pullback (σ₀ h_orb⁻¹).asIso.hom).map (sheetGlueIso P p 𝔫 o q').hom ≫
        linωInvHom (orbitLin₀ U o) h_orb := by
  let U := mkTrueSetup P p 𝔫
  exact disjointFiberLinData_sheet_comm
    (yTrueSubOpenμ U.G 𝔫) (pairwise_disjoint_yTrueSubOpenμ U.G 𝔫) (iSup_yTrueSubOpenμ U.G 𝔫)
    (fun o' ↦ (yOrbAbelianOpenμ U.G 𝔫 (orbitBaseClass 𝔫 o')).toScheme)
    (yTrueSubOpenIsoμ U.G 𝔫) (orbitω₀ U) _ g o q

end TrueCoverSheetReduction

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
