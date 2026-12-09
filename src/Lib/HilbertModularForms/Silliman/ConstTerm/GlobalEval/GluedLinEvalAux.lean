module

public import Lib.HilbertModularForms.Silliman.ConstTerm.DisjointLinearization
import Mathlib.Tactic.Lemma

/-!
# Pullback Coherence Helpers for Glued Disjoint Linearizations (`GlobalEval/GluedLinEvalAux`)

Provides the pure scheme-module pullback coherence lemmas used in `GluedLinEval.lean`:
1. `restrictDisjointGlueIso_eq_glueProjAdj`: identifies `(restrictFunctorIsoPullback _).inv ≫
   (restrictDisjointGlueIso _ _ _).hom` with `glueProjAdj`.
2. `disjointFiberLinData_beta_proj`: sheet-level projection equation for
   `DisjointFiberLinData.toSheafLinearization`.
3. `pullback_coherence_top` & `pullback_coherence_bot`: generic 4-scheme pullback coherence
   identities.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open Lib.HilbertModularForms.Silliman.ConstTerm
open scoped Classical Function

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section GluedLinCoherenceHelpers

/-- Under `restrictFunctorIsoPullback`, `restrictDisjointGlueIso` equals `glueProjAdj`. -/
theorem restrictDisjointGlueIso_eq_glueProjAdj {X : Scheme.{0}} {J O : Type}
    (W : J → X.Opens) (hdisj : Pairwise (Disjoint on W)) (orb : J → O)
    (U₀ : O → Scheme.{0}) (f : ∀ j : J, (W j).toScheme ⟶ U₀ (orb j))
    (ℳ₀ : ∀ o : O, (U₀ o).Modules) (j : J) :
    let M := gluedCompMod W orb U₀ f ℳ₀
    let G := disjointGlue W M
    ((Scheme.Modules.restrictFunctorIsoPullback (W j).ι).app G).inv ≫
        (restrictDisjointGlueIso M hdisj j).hom =
      glueProjAdj W orb U₀ f ℳ₀ j := by
  intro M G
  rw [restrictDisjointGlueIso_hom]
  let adj₁ := Scheme.Modules.restrictAdjunction (W j).ι
  let adj₂ := Scheme.Modules.pullbackPushforwardAdjunction (W j).ι
  change ((adj₁.leftAdjointUniq adj₂).inv.app G) ≫
      ((Scheme.Modules.restrictFunctor (W j).ι).map (disjointGlue.π W M j) ≫
        adj₁.counit.app (M j)) = _
  rw [Adjunction.leftAdjointUniq_inv_app, ← Category.assoc]
  have hnat := ((adj₂.leftAdjointUniq adj₁).hom).naturality (disjointGlue.π W M j)
  rw [← hnat, Category.assoc, Adjunction.leftAdjointUniq_hom_app_counit]
  exact (Adjunction.homEquiv_counit adj₂ _ _ _).symm

/-- Sheet-level gluing projection equation for `DisjointFiberLinData.toSheafLinearization`. -/
theorem disjointFiberLinData_beta_proj {X : Scheme.{0}} {G O : Type} [Group G]
    {σ : G →* Aut X} {Q : O → Type} {W : (Σ o : O, Q o) → X.Opens}
    {U₀ : O → Scheme.{0}} {f : ∀ p : Σ o : O, Q o, (W p).toScheme ⟶ U₀ p.1}
    {ℳ₀ : ∀ o : O, (U₀ o).Modules}
    {B : O → Type} [∀ o, Group (B o)] {σ₀ : ∀ o, B o →* Aut (U₀ o)}
    {L₀ : ∀ o, SheafLinearization (σ₀ o) (ℳ₀ o)}
    (D : DisjointFiberLinData σ W U₀ f ℳ₀ B σ₀ L₀) (g : G) (p : Σ o : O, Q o) :
    let G_sheaf := disjointGlue W (gluedCompMod W Sigma.fst U₀ f ℳ₀)
    (Scheme.Modules.pullback (W p).ι).map (D.toSheafLinearization.β g) ≫
        glueProjAdj W Sigma.fst U₀ f ℳ₀ p =
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g⁻¹ p).symm)).hom.app G_sheaf ≫
        (Scheme.Modules.pullback (D.φ g⁻¹ p)).map
          (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, D.actQ p.1 g⁻¹ p.2⟩) ≫
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g p))).hom.app (ℳ₀ p.1) ≫
        (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β (D.γ g p)) := by
  let M := gluedCompMod W Sigma.fst U₀ f ℳ₀
  let G_sheaf := disjointGlue W M
  have hdef : D.toSheafLinearization.β g = disjointGlue.lift W M fun p' ↦
      (Scheme.Modules.pullbackPushforwardAdjunction (W p').ι).homEquiv _ _
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g⁻¹ p').symm)).hom.app G_sheaf ≫
          (Scheme.Modules.pullback (D.φ g⁻¹ p')).map
            (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p'.1, D.actQ p'.1 g⁻¹ p'.2⟩) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g p'))).hom.app (ℳ₀ p'.1) ≫
          (Scheme.Modules.pullback (f p')).map ((L₀ p'.1).β (D.γ g p'))) := rfl
  rw [glueProjAdj_comp, hdef, disjointGlue.lift_π, Equiv.symm_apply_apply]

lemma pullback_coherence_top {U₀ W₁ W₂ X : Scheme.{0}}
    (subInv : U₀ ⟶ W₁) (subInv' : U₀ ⟶ W₂) (ι₁ : W₁ ⟶ X) (ι₂ : W₂ ⟶ X)
    (σX : X ⟶ X) (σ₀ : U₀ ⟶ U₀) (φ : W₁ ⟶ W₂)
    (hφ : φ ≫ ι₂ = ι₁ ≫ σX) (hsub_φ : subInv ≫ φ = σ₀ ≫ subInv')
    (hact : (subInv ≫ ι₁) ≫ σX = σ₀ ≫ (subInv' ≫ ι₂)) (M : X.Modules) :
    (Scheme.Modules.pullbackComp (subInv ≫ ι₁) σX).inv.app M ≫
        (Scheme.Modules.pullbackComp subInv ι₁).inv.app ((Scheme.Modules.pullback σX).obj M) ≫
        (Scheme.Modules.pullback subInv).map
          ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hφ.symm)).hom.app M) =
      (Scheme.Modules.pullbackCongr hact).hom.app M ≫
        (Scheme.Modules.pullbackComp σ₀ (subInv' ≫ ι₂)).inv.app M ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackComp subInv' ι₂).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ₀ subInv').hom.app ((Scheme.Modules.pullback ι₂).obj M) ≫
        (Scheme.Modules.pullbackCongr hsub_φ.symm).hom.app ((Scheme.Modules.pullback ι₂).obj M) ≫
        (Scheme.Modules.pullbackComp subInv φ).inv.app ((Scheme.Modules.pullback ι₂).obj M) := by
  rw [← cancel_mono ((Scheme.Modules.pullbackComp subInv φ).hom.app _)]
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  have h1 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    subInv ι₁ σX M
  have h2 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    σ₀ subInv' ι₂ M
  have h1' : (Scheme.Modules.pullbackComp (subInv ≫ ι₁) σX).inv.app M ≫
        (Scheme.Modules.pullbackComp subInv ι₁).inv.app _ =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) (Category.assoc subInv ι₁ σX)) ≫
        (Scheme.Modules.pullbackComp subInv (ι₁ ≫ σX)).inv.app M ≫
        (Scheme.Modules.pullback subInv).map ((Scheme.Modules.pullbackComp ι₁ σX).inv.app M) := by
    rw [h1, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have h3 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    subInv φ ι₂ M
  have h3' : (Scheme.Modules.pullbackComp subInv (φ ≫ ι₂)).inv.app M ≫
        (Scheme.Modules.pullback subInv).map ((Scheme.Modules.pullbackComp φ ι₂).inv.app M) ≫
        (Scheme.Modules.pullbackComp subInv φ).hom.app _ =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) (Category.assoc subInv φ ι₂).symm) ≫
        (Scheme.Modules.pullbackComp (subInv ≫ φ) ι₂).inv.app M := by
    have hc := congrArg (· ≫ (Scheme.Modules.pullbackComp subInv φ).hom.app _) h3
    simp only [Category.assoc, Iso.inv_hom_id_app] at hc
    simpa only [Functor.comp_obj, Category.comp_id] using hc
  have hL : (Scheme.Modules.pullbackComp (subInv ≫ ι₁) σX).inv.app M ≫
        (Scheme.Modules.pullbackComp subInv ι₁).inv.app _ ≫
        (Scheme.Modules.pullback subInv).map
          ((Scheme.Modules.pullbackComp ι₁ σX).hom.app M ≫
            (Scheme.Modules.pullbackCongr hφ.symm).hom.app M ≫
            (Scheme.Modules.pullbackComp φ ι₂).inv.app M) ≫
        (Scheme.Modules.pullbackComp subInv φ).hom.app _ =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M)
          (by rw [Category.assoc, ← hφ, Category.assoc] : (subInv ≫ ι₁) ≫ σX = (subInv ≫ φ) ≫ ι₂)) ≫
        (Scheme.Modules.pullbackComp (subInv ≫ φ) ι₂).inv.app M := by
    rw [← Category.assoc ((Scheme.Modules.pullbackComp (subInv ≫ ι₁) σX).inv.app M), h1']
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, ← Category.assoc ((Scheme.Modules.pullbackComp ι₁ σX).inv.app M),
      Iso.inv_hom_id_app, Category.id_comp, Functor.map_comp_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc, h3']
    simp only [eqToHom_trans_assoc]
  have h2' : (Scheme.Modules.pullbackComp σ₀ (subInv' ≫ ι₂)).inv.app M ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackComp subInv' ι₂).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ₀ subInv').hom.app _ =
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) (Category.assoc σ₀ subInv' ι₂).symm) ≫
        (Scheme.Modules.pullbackComp (σ₀ ≫ subInv') ι₂).inv.app M := by
    have hc := congrArg (· ≫ (Scheme.Modules.pullbackComp σ₀ subInv').hom.app _) h2
    simp only [Category.assoc, Iso.inv_hom_id_app] at hc
    simpa only [Functor.comp_obj, Category.comp_id] using hc
  have hR : (Scheme.Modules.pullbackCongr hact).hom.app M ≫
        (Scheme.Modules.pullbackComp σ₀ (subInv' ≫ ι₂)).inv.app M ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackComp subInv' ι₂).inv.app M) ≫
        (Scheme.Modules.pullbackComp σ₀ subInv').hom.app _ ≫
        (Scheme.Modules.pullbackCongr hsub_φ.symm).hom.app _ =
      (Scheme.Modules.pullbackCongr hact).hom.app M ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) (Category.assoc σ₀ subInv' ι₂).symm) ≫
        (Scheme.Modules.pullbackComp (σ₀ ≫ subInv') ι₂).inv.app M ≫
        (Scheme.Modules.pullbackCongr hsub_φ.symm).hom.app _ := by
    apply congrArg ((Scheme.Modules.pullbackCongr hact).hom.app M ≫ ·)
    simpa only [Category.assoc] using
      congrArg (· ≫ (Scheme.Modules.pullbackCongr hsub_φ.symm).hom.app _) h2'
  have hcongr_comp : ∀ {A₁ A₂ : U₀ ⟶ X} {B₁ B₂ : U₀ ⟶ W₂} (hB : B₁ = B₂)
      (hA : A₁ = B₁ ≫ ι₂) (hA₂ : A₂ = B₂ ≫ ι₂) (h12 : A₁ = A₂),
      eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) hA) ≫
        (Scheme.Modules.pullbackComp B₁ ι₂).inv.app M =
      (Scheme.Modules.pullbackCongr h12).hom.app M ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj M) hA₂) ≫
        (Scheme.Modules.pullbackComp B₂ ι₂).inv.app M ≫
        (Scheme.Modules.pullbackCongr hB.symm).hom.app ((Scheme.Modules.pullback ι₂).obj M) := by
    rintro _ _ _ _ rfl rfl rfl _
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app,
      Functor.comp_obj, Category.id_comp, Category.comp_id]
  exact hL.trans ((hcongr_comp hsub_φ (by rw [Category.assoc, ← hφ, Category.assoc])
    (Category.assoc _ _ _).symm hact).trans hR.symm)

private lemma pullback_right_unitality_of_eq {U₀ : Scheme.{0}} {e : U₀ ⟶ U₀} (he : e = 𝟙 U₀)
    (σ₀ : U₀ ⟶ U₀) (N : U₀.Modules) :
    (Scheme.Modules.pullbackComp e σ₀).inv.app N ≫
        (Scheme.Modules.pullbackCongr he).hom.app ((Scheme.Modules.pullback σ₀).obj N) ≫
        (Scheme.Modules.pullbackId U₀).hom.app ((Scheme.Modules.pullback σ₀).obj N) =
      (Scheme.Modules.pullbackCongr (by rw [he, Category.id_comp] : e ≫ σ₀ = σ₀)).hom.app N := by
  subst he
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl]
  exact Scheme.Modules.pseudofunctor_right_unitality_app σ₀ N

lemma pullback_coherence_bot {U₀ W₁ W₂ : Scheme.{0}}
    (subInv : U₀ ⟶ W₁) (subInv' : U₀ ⟶ W₂) (f₁ : W₁ ⟶ U₀) (f₂ : W₂ ⟶ U₀)
    (σ₀ : U₀ ⟶ U₀) (φ : W₁ ⟶ W₂)
    (hinv1 : subInv ≫ f₁ = 𝟙 U₀) (hinv2 : subInv' ≫ f₂ = 𝟙 U₀)
    (hcomm : φ ≫ f₂ = f₁ ≫ σ₀) (hsub_φ : subInv ≫ φ = σ₀ ≫ subInv')
    (N : U₀.Modules) (β : (Scheme.Modules.pullback σ₀).obj N ⟶ N) :
    (Scheme.Modules.pullbackComp subInv φ).inv.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullback subInv).map
          ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).hom.app N) ≫
        (Scheme.Modules.pullback subInv).map ((Scheme.Modules.pullback f₁).map β) ≫
        (Scheme.Modules.pullbackComp subInv f₁).hom.app N ≫
        (Scheme.Modules.pullbackCongr hinv1).hom.app N ≫
        (Scheme.Modules.pullbackId U₀).hom.app N =
      (Scheme.Modules.pullbackCongr hsub_φ).hom.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullbackComp σ₀ subInv').inv.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullback σ₀).map
          ((Scheme.Modules.pullbackComp subInv' f₂).hom.app N ≫
            (Scheme.Modules.pullbackCongr hinv2).hom.app N ≫
            (Scheme.Modules.pullbackId U₀).hom.app N) ≫
        β := by
  have hnat_β0 := ((Scheme.Modules.pullbackComp subInv f₁).hom ≫
      (Scheme.Modules.pullbackCongr hinv1).hom ≫ (Scheme.Modules.pullbackId U₀).hom).naturality β
  simp only [NatTrans.comp_app, Functor.comp_map, Functor.id_map, Category.assoc] at hnat_β0
  rw [hnat_β0]
  simp only [← Category.assoc]
  congr 1
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc,
    Iso.inv_hom_id_app_assoc]
  have hstep := pullback_right_unitality_of_eq hinv1 σ₀ N
  have hstep2 :
      (Scheme.Modules.pullbackComp σ₀ subInv').inv.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackComp subInv' f₂).hom.app N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackCongr hinv2).hom.app N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackId U₀).hom.app N) =
      (Scheme.Modules.pullbackComp (σ₀ ≫ subInv') f₂).hom.app N ≫
        (Scheme.Modules.pullbackCongr (by rw [Category.assoc, hinv2, Category.comp_id] :
          (σ₀ ≫ subInv') ≫ f₂ = σ₀)).hom.app N := by
    have hlu := Scheme.Modules.pullbackComp_id_hom σ₀ N
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
    have h1 : (Scheme.Modules.pullbackComp σ₀ (𝟙 U₀)).inv.app N ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackId U₀).hom.app N) =
        (Scheme.Modules.pullbackCongr (Category.comp_id σ₀)).hom.app N := by
      rw [← hlu, Iso.inv_hom_id_app_assoc]
    rw [h1]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hL : (Scheme.Modules.pullbackComp (subInv ≫ φ) f₂).hom.app N ≫
        eqToHom (congrArg (fun k ↦ (Scheme.Modules.pullback k).obj N)
          (by rw [Category.assoc, hcomm, ← Category.assoc] : (subInv ≫ φ) ≫ f₂ = (subInv ≫ f₁) ≫ σ₀)) ≫
        (Scheme.Modules.pullbackComp (subInv ≫ f₁) σ₀).inv.app N ≫
        (Scheme.Modules.pullbackCongr hinv1).hom.app ((Scheme.Modules.pullback σ₀).obj N) ≫
        (Scheme.Modules.pullbackId U₀).hom.app ((Scheme.Modules.pullback σ₀).obj N) =
      (Scheme.Modules.pullbackComp (subInv ≫ φ) f₂).hom.app N ≫
        (Scheme.Modules.pullbackCongr (by rw [Category.assoc, hcomm, ← Category.assoc, hinv1, Category.id_comp] :
          (subInv ≫ φ) ≫ f₂ = σ₀)).hom.app N := by
    apply congrArg ((Scheme.Modules.pullbackComp (subInv ≫ φ) f₂).hom.app N ≫ ·)
    rw [congrArg (eqToHom _ ≫ ·) hstep]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hR : (Scheme.Modules.pullbackCongr hsub_φ).hom.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullbackComp σ₀ subInv').inv.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackComp subInv' f₂).hom.app N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackCongr hinv2).hom.app N) ≫
        (Scheme.Modules.pullback σ₀).map ((Scheme.Modules.pullbackId U₀).hom.app N) =
      (Scheme.Modules.pullbackCongr hsub_φ).hom.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullbackComp (σ₀ ≫ subInv') f₂).hom.app N ≫
        (Scheme.Modules.pullbackCongr (by rw [Category.assoc, hinv2, Category.comp_id] :
          (σ₀ ≫ subInv') ≫ f₂ = σ₀)).hom.app N :=
    congrArg ((Scheme.Modules.pullbackCongr hsub_φ).hom.app _ ≫ ·) hstep2
  have hfinal : ∀ {B₁ B₂ : U₀ ⟶ W₂} (hB : B₁ = B₂) (h1 : B₁ ≫ f₂ = σ₀) (h2 : B₂ ≫ f₂ = σ₀),
      (Scheme.Modules.pullbackComp B₁ f₂).hom.app N ≫
        (Scheme.Modules.pullbackCongr h1).hom.app N =
      (Scheme.Modules.pullbackCongr hB).hom.app ((Scheme.Modules.pullback f₂).obj N) ≫
        (Scheme.Modules.pullbackComp B₂ f₂).hom.app N ≫
        (Scheme.Modules.pullbackCongr h2).hom.app N := by
    rintro _ _ rfl _ _
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_refl,
      NatTrans.id_app, Category.id_comp]
  simp only [eqToHom_trans_assoc]
  exact hL.trans ((hfinal hsub_φ
    (by rw [Category.assoc, hcomm, ← Category.assoc, hinv1, Category.id_comp])
    (by rw [Category.assoc, hinv2, Category.comp_id])).trans hR.symm)

end GluedLinCoherenceHelpers

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
