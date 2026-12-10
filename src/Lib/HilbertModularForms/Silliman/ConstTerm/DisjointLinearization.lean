module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.LinearizationBaseChange
public import TauCeti.AlgebraicGeometry.Modules.DisjointGlue
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# Equivariant `SheafLinearization` Gluing on Orbit-Fibered Disjoint Opens

Given a `G`-action `σ : G →* Aut X` permuting a family of opens `W : (Σ o : O, Q o) → X.Opens`
fiberwise over `O` via `actQ : ∀ o, G →* Equiv.Perm (Q o)`, together with chart maps
`f p : (W p).toScheme ⟶ U₀ p.1` and a group cocycle `γ g p : B p.1` satisfying:
- `γ 1 p = 1` and `γ (g₁ * g₂) p = γ g₁ p * γ g₂ ⟨p.1, actQ p.1 g₁⁻¹ p.2⟩`,
- `φ g p ≫ (W ⟨p.1, actQ p.1 g p.2⟩).ι = (W p).ι ≫ (σ g).asIso.hom`,
- `φ g⁻¹ p ≫ f ⟨p.1, actQ p.1 g⁻¹ p.2⟩ = f p ≫ (σ₀ p.1 (γ g p)⁻¹).asIso.hom`,
- `L₀ o : SheafLinearization (σ₀ o) (ℳ₀ o)`,

glues `(pullback (f p)).obj (ℳ₀ p.1)` into a `SheafLinearization σ (disjointGlue W M)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits
  TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section DisjointOrbitGlueLinearization

variable {X : Scheme.{0}} {J O : Type} (W : J → X.Opens) (orb : J → O)
  (U₀ : O → Scheme.{0}) (f : ∀ j : J, (W j).toScheme ⟶ U₀ (orb j))
  (ℳ₀ : ∀ o : O, (U₀ o).Modules)

/-- Pulled-back component module `(f j)^* (ℳ₀ (orb j))` on `(W j).toScheme`. -/
abbrev gluedCompMod (j : J) : (W j).toScheme.Modules :=
  (Scheme.Modules.pullback (f j)).obj (ℳ₀ (orb j))

/-- Adjunction transpose of the `j`-th projection `disjointGlue W M ⟶ (W j).ι_* (M j)`. -/
def glueProjAdj (j : J) :
    (Scheme.Modules.pullback (W j).ι).obj (disjointGlue W (gluedCompMod W orb U₀ f ℳ₀)) ⟶
      gluedCompMod W orb U₀ f ℳ₀ j :=
  ((Scheme.Modules.pullbackPushforwardAdjunction (W j).ι).homEquiv _ _).symm
    (disjointGlue.π W (gluedCompMod W orb U₀ f ℳ₀) j)

theorem glueProjAdj_comp {N : X.Modules}
    (h : N ⟶ disjointGlue W (gluedCompMod W orb U₀ f ℳ₀)) (j : J) :
    (Scheme.Modules.pullback (W j).ι).map h ≫ glueProjAdj W orb U₀ f ℳ₀ j =
      ((Scheme.Modules.pullbackPushforwardAdjunction (W j).ι).homEquiv _ _).symm
        (h ≫ disjointGlue.π W (gluedCompMod W orb U₀ f ℳ₀) j) := by
  dsimp only [glueProjAdj]
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (W j).ι).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]

theorem disjointGlue_hom_ext_adj {N : X.Modules}
    {h₁ h₂ : N ⟶ disjointGlue W (gluedCompMod W orb U₀ f ℳ₀)}
    (heq : ∀ j, (Scheme.Modules.pullback (W j).ι).map h₁ ≫ glueProjAdj W orb U₀ f ℳ₀ j =
      (Scheme.Modules.pullback (W j).ι).map h₂ ≫ glueProjAdj W orb U₀ f ℳ₀ j) : h₁ = h₂ := by
  apply disjointGlue.hom_ext; intro j
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (W j).ι).homEquiv _ _).symm.injective
  rw [← glueProjAdj_comp, ← glueProjAdj_comp]
  exact heq j

theorem pullback_unit_coherence {V X U : Scheme.{0}}
    (ι : V ⟶ X) (s : X ⟶ X) (hs : s = 𝟙 X) (α : V ⟶ V) (hα : α = 𝟙 V)
    (f : V ⟶ U) (t : U ⟶ U) (ht : t = 𝟙 U)
    (hsq : ι ≫ s = α ≫ ι) (hcomm : α ≫ f = f ≫ t)
    (G : X.Modules) (ℳ : U.Modules)
    (π : (Scheme.Modules.pullback ι).obj G ⟶ (Scheme.Modules.pullback f).obj ℳ) :
    (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq)).hom.app G ≫
      (Scheme.Modules.pullback α).map π ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).hom.app ℳ ≫
      (Scheme.Modules.pullback f).map
        ((Scheme.Modules.pullbackCongr ht).hom.app ℳ ≫ (Scheme.Modules.pullbackId U).hom.app ℳ) =
    (Scheme.Modules.pullback ι).map
      ((Scheme.Modules.pullbackCongr hs).hom.app G ≫ (Scheme.Modules.pullbackId X).hom.app G) ≫ π := by
  subst hs; subst hα; subst ht
  simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
  have hpcU : (Scheme.Modules.pullbackCongr (rfl : 𝟙 U = 𝟙 U)).hom.app ℳ = 𝟙 _ := rfl
  have hpcX : (Scheme.Modules.pullbackCongr (rfl : 𝟙 X = 𝟙 X)).hom.app G = 𝟙 _ := rfl
  rw [hpcU, hpcX, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [Category.id_comp ((Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackId U).hom.app ℳ)),
    Category.id_comp ((Scheme.Modules.pullback ι).map ((Scheme.Modules.pullbackId X).hom.app G) ≫ π)]
  rw [← Scheme.Modules.pullbackComp_id_hom f ℳ, Iso.inv_hom_id_app_assoc]
  have hru_f : (Scheme.Modules.pullbackComp (𝟙 V) f).hom.app ℳ ≫
      (Scheme.Modules.pullbackCongr hcomm).hom.app ℳ ≫
      (Scheme.Modules.pullbackCongr (Category.comp_id f)).hom.app ℳ =
      (Scheme.Modules.pullbackId V).hom.app ((Scheme.Modules.pullback f).obj ℳ) := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 V) f).inv.app ℳ),
      Iso.inv_hom_id_app_assoc, Scheme.Modules.pseudofunctor_right_unitality_app]
    simp [Scheme.Modules.pullbackCongr]
  have hnat_id := ((Scheme.Modules.pullbackId V).hom).naturality π
  dsimp only [Functor.id_map] at hnat_id
  rw [hru_f, hnat_id, ← Category.assoc ((Scheme.Modules.pullbackComp (𝟙 V) ι).inv.app G),
    Scheme.Modules.pseudofunctor_right_unitality_app,
    ← Scheme.Modules.pullbackComp_id_hom ι G]
  rw [← cancel_epi ((Scheme.Modules.pullbackComp ι (𝟙 X)).inv.app G)]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc,
    Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]

theorem pullback_mul_coherence {V₀ V₁ V₂ X U : Scheme.{0}}
    (ι₀ : V₀ ⟶ X) (ι₁ : V₁ ⟶ X) (ι₂ : V₂ ⟶ X)
    (s₁ s₂ s₁₂ : X ⟶ X) (hs : s₁₂ = s₁ ≫ s₂)
    (φ₁ : V₀ ⟶ V₁) (φ₂ : V₁ ⟶ V₂) (φ₁₂ : V₀ ⟶ V₂) (hφ : φ₁₂ = φ₁ ≫ φ₂)
    (f₀ : V₀ ⟶ U) (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U)
    (t₁ t₂ t₁₂ : U ⟶ U) (ht : t₁₂ = t₁ ≫ t₂)
    (hsq₁ : ι₀ ≫ s₁ = φ₁ ≫ ι₁) (hsq₂ : ι₁ ≫ s₂ = φ₂ ≫ ι₂) (hsq₁₂ : ι₀ ≫ s₁₂ = φ₁₂ ≫ ι₂)
    (hc₁ : φ₁ ≫ f₁ = f₀ ≫ t₁) (hc₂ : φ₂ ≫ f₂ = f₁ ≫ t₂) (hc₁₂ : φ₁₂ ≫ f₂ = f₀ ≫ t₁₂)
    (G : X.Modules) (ℳ : U.Modules)
    (π₂ : (Scheme.Modules.pullback ι₂).obj G ⟶ (Scheme.Modules.pullback f₂).obj ℳ) :
    (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₁₂)).hom.app G ≫
      (Scheme.Modules.pullback φ₁₂).map π₂ ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁₂)).hom.app ℳ ≫
      (Scheme.Modules.pullback f₀).map
        ((Scheme.Modules.pullbackCongr ht).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp t₁ t₂).inv.app ℳ) =
    (Scheme.Modules.pullback ι₀).map
        ((Scheme.Modules.pullbackCongr hs).hom.app G ≫
          (Scheme.Modules.pullbackComp s₁ s₂).inv.app G) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₁)).hom.app
        ((Scheme.Modules.pullback s₂).obj G) ≫
      (Scheme.Modules.pullback φ₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₂)).hom.app G) ≫
      (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullback φ₂).map π₂) ≫
      (Scheme.Modules.pullback φ₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₂)).hom.app ℳ) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.app
        ((Scheme.Modules.pullback t₂).obj ℳ) := by
  subst hs; subst hφ; subst ht
  have hcoh_G : (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₁₂)).hom.app G =
      (Scheme.Modules.pullback ι₀).map ((Scheme.Modules.pullbackComp s₁ s₂).inv.app G) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₁)).hom.app _ ≫
      (Scheme.Modules.pullback φ₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₂)).hom.app G) ≫
      (Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _ := by
    simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
    rw [← cancel_epi ((Scheme.Modules.pullbackComp ι₀ (s₁ ≫ s₂)).inv.app G)]
    simp only [Iso.inv_hom_id_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc]
    rw [← cancel_mono ((Scheme.Modules.pullbackComp (φ₁ ≫ φ₂) ι₂).hom.app G)]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    have ha1 := Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app φ₁ φ₂ ι₂ G
    have ha2 : (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackComp φ₂ ι₂).inv.app G) ≫
        (Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _ ≫
        (Scheme.Modules.pullbackComp (φ₁ ≫ φ₂) ι₂).hom.app G =
        (Scheme.Modules.pullbackComp φ₁ (φ₂ ≫ ι₂)).hom.app G ≫
          eqToHom (by rw [Category.assoc]) := by
      rw [← cancel_epi ((Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackComp φ₂ ι₂).hom.app G)),
        ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
        Category.id_comp, ← Category.assoc ((Scheme.Modules.pullback φ₁).map _), ha1]
      simp
    have hcomm_cg : (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackCongr hsq₂).hom.app G) ≫
        (Scheme.Modules.pullbackComp φ₁ (φ₂ ≫ ι₂)).hom.app G =
        (Scheme.Modules.pullbackComp φ₁ (ι₁ ≫ s₂)).hom.app G ≫
          (Scheme.Modules.pullbackCongr (congrArg (φ₁ ≫ ·) hsq₂)).hom.app G := by
      rw [← cancel_epi ((Scheme.Modules.pullbackComp φ₁ (ι₁ ≫ s₂)).inv.app G)]
      simp only [Iso.inv_hom_id_app_assoc,
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
      exact (fun {a b : V₁ ⟶ X} (h : a = b) ↦ by subst h; simp [Scheme.Modules.pullbackCongr]) hsq₂
    conv_rhs =>
      rw [ha2]
      rw [← Category.assoc ((Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackCongr hsq₂).hom.app G)),
        hcomm_cg]
      rw [← Category.assoc ((Scheme.Modules.pullbackComp φ₁ ι₁).inv.app _),
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
      rw [← Category.assoc ((Scheme.Modules.pullbackCongr hsq₁).hom.app _),
        Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app]
      simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans]
  have hnat_π : (Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _ ≫
      (Scheme.Modules.pullback (φ₁ ≫ φ₂)).map π₂ =
      (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullback φ₂).map π₂) ≫
        (Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _ := by
    have h := ((Scheme.Modules.pullbackComp φ₁ φ₂).hom).naturality π₂
    dsimp only [Functor.comp_map] at h
    exact h.symm
  have hcoh_f : (Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _ ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁₂)).hom.app ℳ ≫
      (Scheme.Modules.pullback f₀).map ((Scheme.Modules.pullbackComp t₁ t₂).inv.app ℳ) =
      (Scheme.Modules.pullback φ₁).map
        ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₂)).hom.app ℳ) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁)).hom.app _ := by
    simp only [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Functor.map_comp, Category.assoc]
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app]
    have hr1 := Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
      φ₁ f₁ t₂ hc₁ ℳ
    have hr2 := Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app
      φ₁ φ₂ f₂ ℳ
    have hcomm2 : (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackCongr hc₂).hom.app ℳ) ≫
        (Scheme.Modules.pullbackComp φ₁ (f₁ ≫ t₂)).hom.app ℳ =
        (Scheme.Modules.pullbackComp φ₁ (φ₂ ≫ f₂)).hom.app ℳ ≫
          (Scheme.Modules.pullbackCongr (congrArg (φ₁ ≫ ·) hc₂)).hom.app ℳ := by
      rw [← cancel_epi ((Scheme.Modules.pullbackComp φ₁ (φ₂ ≫ f₂)).inv.app ℳ)]
      simp only [Iso.inv_hom_id_app_assoc,
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc]
      exact (fun {a b : V₁ ⟶ U} (h : a = b) ↦ by subst h; simp [Scheme.Modules.pullbackCongr]) hc₂
    conv_rhs =>
      rw [show (Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackComp f₁ t₂).inv.app ℳ) ≫
            (Scheme.Modules.pullbackComp φ₁ f₁).hom.app _ ≫
            (Scheme.Modules.pullbackCongr hc₁).hom.app _ ≫
            (Scheme.Modules.pullbackComp f₀ t₁).inv.app _ =
            (Scheme.Modules.pullbackComp φ₁ (f₁ ≫ t₂)).hom.app ℳ ≫
            (Scheme.Modules.pullbackCongr (by rw [← hc₁, Category.assoc] :
              φ₁ ≫ f₁ ≫ t₂ = (f₀ ≫ t₁) ≫ t₂)).hom.app ℳ ≫
            (Scheme.Modules.pullbackComp (f₀ ≫ t₁) t₂).inv.app ℳ ≫
            (Scheme.Modules.pullbackComp f₀ t₁).inv.app _ from by
          simpa only [Category.assoc] using
            congrArg (· ≫ (Scheme.Modules.pullbackComp f₀ t₁).inv.app _) hr1.symm]
      rw [← Category.assoc ((Scheme.Modules.pullback φ₁).map ((Scheme.Modules.pullbackCongr hc₂).hom.app ℳ)),
        hcomm2]
    rw [← cancel_epi ((Scheme.Modules.pullbackComp φ₁ φ₂).inv.app _)]
    simp only [Iso.inv_hom_id_app_assoc]
    conv_rhs =>
      rw [← Category.assoc ((Scheme.Modules.pullbackComp φ₁ φ₂).inv.app _), hr2,
        Category.assoc ((Scheme.Modules.pullbackComp (φ₁ ≫ φ₂) f₂).hom.app ℳ),
        Category.assoc (eqToHom _),
        Category.assoc ((Scheme.Modules.pullbackComp φ₁ (φ₂ ≫ f₂)).hom.app ℳ),
        Iso.inv_hom_id_app_assoc]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  have hpcX : (Scheme.Modules.pullbackCongr (rfl : s₁ ≫ s₂ = s₁ ≫ s₂)).hom.app G = 𝟙 _ := rfl
  have hpcU : (Scheme.Modules.pullbackCongr (rfl : t₁ ≫ t₂ = t₁ ≫ t₂)).hom.app ℳ = 𝟙 _ := rfl
  rw [hpcX, hpcU, Category.id_comp, Category.id_comp, hcoh_G]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp φ₁ φ₂).hom.app _), hnat_π]
  simp only [Category.assoc, hcoh_f]

/-- Data for gluing per-orbit `SheafLinearization`s on a family of opens `W : (Σ o : O, Q o) → X.Opens`
permuted fiberwise over `O` by `σ : G →* Aut X` (no `eqToHom` on `U₀` or `B`). -/
structure DisjointFiberLinData {G : Type} [Group G] (σ : G →* Aut X)
    {Q : O → Type} (W : (Σ o : O, Q o) → X.Opens)
    (U₀ : O → Scheme.{0}) (f : ∀ p : Σ o : O, Q o, (W p).toScheme ⟶ U₀ p.1)
    (ℳ₀ : ∀ o : O, (U₀ o).Modules)
    (B : O → Type) [∀ o, Group (B o)] (σ₀ : ∀ o, B o →* Aut (U₀ o))
    (L₀ : ∀ o, SheafLinearization (σ₀ o) (ℳ₀ o)) : Type 1 where
  actQ : ∀ o : O, G →* Equiv.Perm (Q o)
  φ : ∀ (g : G) (p : Σ o : O, Q o), (W p).toScheme ⟶ (W ⟨p.1, actQ p.1 g p.2⟩).toScheme
  hφ : ∀ g p, φ g p ≫ (W ⟨p.1, actQ p.1 g p.2⟩).ι = (W p).ι ≫ (σ g).asIso.hom
  γ : G → (p : Σ o : O, Q o) → B p.1
  hγ_one : ∀ p, γ 1 p = 1
  hγ_mul : ∀ g₁ g₂ p, γ (g₁ * g₂) p = γ g₁ p * γ g₂ ⟨p.1, actQ p.1 g₁⁻¹ p.2⟩
  hcomm : ∀ g p,
    φ g⁻¹ p ≫ f ⟨p.1, actQ p.1 g⁻¹ p.2⟩ = f p ≫ (σ₀ p.1 (γ g p)⁻¹).asIso.hom

theorem beta_one_step {G : Type} [Group G] {σ : G →* Aut X}
    {Q : O → Type} {W : (Σ o : O, Q o) → X.Opens}
    {U₀ : O → Scheme.{0}} {f : ∀ p : Σ o : O, Q o, (W p).toScheme ⟶ U₀ p.1}
    {ℳ₀ : ∀ o : O, (U₀ o).Modules}
    {B : O → Type} [∀ o, Group (B o)] {σ₀ : ∀ o, B o →* Aut (U₀ o)}
    {L₀ : ∀ o, SheafLinearization (σ₀ o) (ℳ₀ o)}
    (p : Σ o : O, Q o) (q' : Q p.1) (hq : q' = p.2) (b : B p.1) (hb : b = 1)
    (α : (W p).toScheme ⟶ (W ⟨p.1, q'⟩).toScheme)
    (hsq : (W p).ι ≫ (σ (1 : G)⁻¹).asIso.hom = α ≫ (W ⟨p.1, q'⟩).ι)
    (hcomm : α ≫ f ⟨p.1, q'⟩ = f p ≫ (σ₀ p.1 b⁻¹).asIso.hom) :
    let G_sheaf := disjointGlue W (gluedCompMod W Sigma.fst U₀ f ℳ₀)
    (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq)).hom.app G_sheaf ≫
      (Scheme.Modules.pullback α).map (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, q'⟩) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hcomm)).hom.app (ℳ₀ p.1) ≫
      (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β b) =
    (Scheme.Modules.pullback (W p).ι).map
        ((Scheme.Modules.pullbackCongr (aut_inv_one_hom σ)).hom.app G_sheaf ≫
          (Scheme.Modules.pullbackId X).hom.app G_sheaf) ≫
      glueProjAdj W Sigma.fst U₀ f ℳ₀ p := by
  subst hq; subst hb
  have hα : α = 𝟙 (W p).toScheme := by
    rw [← cancel_mono (W p).ι, ← hsq, aut_inv_one_hom, Category.comp_id, Category.id_comp]
  rw [(L₀ p.1).hβ_one]
  exact pullback_unit_coherence (W p).ι (σ (1 : G)⁻¹).asIso.hom (aut_inv_one_hom σ)
    α hα (f p) (σ₀ p.1 (1 : B p.1)⁻¹).asIso.hom (aut_inv_one_hom (σ₀ p.1))
    hsq hcomm _ _ (glueProjAdj W Sigma.fst U₀ f ℳ₀ p)

/-- Glued `G`-linearization on `disjointGlue W (fun p ↦ (f p)^* (ℳ₀ p.1))` from
`DisjointFiberLinData`. -/
def DisjointFiberLinData.toSheafLinearization {G : Type} [Group G] {σ : G →* Aut X}
    {Q : O → Type} {W : (Σ o : O, Q o) → X.Opens}
    {U₀ : O → Scheme.{0}} {f : ∀ p : Σ o : O, Q o, (W p).toScheme ⟶ U₀ p.1}
    {ℳ₀ : ∀ o : O, (U₀ o).Modules}
    {B : O → Type} [∀ o, Group (B o)] {σ₀ : ∀ o, B o →* Aut (U₀ o)}
    {L₀ : ∀ o, SheafLinearization (σ₀ o) (ℳ₀ o)}
    (D : DisjointFiberLinData σ W U₀ f ℳ₀ B σ₀ L₀) :
    SheafLinearization σ (disjointGlue W (gluedCompMod W Sigma.fst U₀ f ℳ₀)) := by
  let M := gluedCompMod W Sigma.fst U₀ f ℳ₀
  let G_sheaf := disjointGlue W M
  let β_comp (g : G) (p : Σ o : O, Q o) :
      (Scheme.Modules.pullback (W p).ι).obj ((Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj G_sheaf) ⟶
        M p :=
    (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g⁻¹ p).symm)).hom.app G_sheaf ≫
      (Scheme.Modules.pullback (D.φ g⁻¹ p)).map
        (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, D.actQ p.1 g⁻¹ p.2⟩) ≫
      (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g p))).hom.app (ℳ₀ p.1) ≫
      (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β (D.γ g p))
  let β (g : G) : (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj G_sheaf ⟶ G_sheaf :=
    disjointGlue.lift W M fun p ↦
      (Scheme.Modules.pullbackPushforwardAdjunction (W p).ι).homEquiv _ _ (β_comp g p)
  have hβ_proj (g : G) (p : Σ o : O, Q o) :
      (Scheme.Modules.pullback (W p).ι).map (β g) ≫ glueProjAdj W Sigma.fst U₀ f ℳ₀ p =
        β_comp g p := by
    rw [glueProjAdj_comp, disjointGlue.lift_π, Equiv.symm_apply_apply]
  refine ⟨β, ?_, ?_⟩
  · refine disjointGlue_hom_ext_adj W Sigma.fst U₀ f ℳ₀ fun p ↦ ?_
    rw [hβ_proj 1 p]
    have hq : D.actQ p.1 (1 : G)⁻¹ p.2 = p.2 := by rw [inv_one, map_one]; rfl
    exact beta_one_step p (D.actQ p.1 (1 : G)⁻¹ p.2) hq (D.γ 1 p) (D.hγ_one p)
      (D.φ (1 : G)⁻¹ p) (D.hφ (1 : G)⁻¹ p).symm (D.hcomm 1 p)
  · intro g₁ g₂
    refine disjointGlue_hom_ext_adj W Sigma.fst U₀ f ℳ₀ fun p ↦ ?_
    rw [hβ_proj (g₁ * g₂) p]
    let p₁ : Σ o : O, Q o := ⟨p.1, D.actQ p.1 g₁⁻¹ p.2⟩
    simp only [Functor.map_comp, Category.assoc, hβ_proj g₁ p]
    dsimp only [β_comp]
    have hnat_β2 := ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g₁⁻¹ p).symm)).hom).naturality (β g₂)
    dsimp only [Functor.comp_map] at hnat_β2
    rw [← Category.assoc ((Scheme.Modules.pullback (W p).ι).map ((Scheme.Modules.pullback (σ g₁⁻¹).asIso.hom).map (β g₂))),
      hnat_β2, Category.assoc, ← Category.assoc ((Scheme.Modules.pullback (D.φ g₁⁻¹ p)).map _),
      ← Functor.map_comp, hβ_proj g₂ p₁]
    dsimp only [β_comp]
    simp only [Functor.map_comp, Category.assoc]
    have hnat_L2 := ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g₁ p))).hom).naturality
      ((L₀ p.1).β (D.γ g₂ p₁))
    dsimp only [Functor.comp_map] at hnat_L2
    rw [← Category.assoc ((Scheme.Modules.pullback (D.φ g₁⁻¹ p)).map ((Scheme.Modules.pullback (f p₁)).map _)),
      hnat_L2, Category.assoc]
    have hstep : ∀ (q₂ : Q p.1) (hq₂ : D.actQ p.1 g₂⁻¹ p₁.2 = q₂)
        (b₁₂ : B p.1) (hb : b₁₂ = D.γ g₁ p * D.γ g₂ p₁)
        (φ₁₂ : (W p).toScheme ⟶ (W ⟨p.1, q₂⟩).toScheme)
        (hsq₁₂ : (W p).ι ≫ (σ (g₁ * g₂)⁻¹).asIso.hom = φ₁₂ ≫ (W ⟨p.1, q₂⟩).ι)
        (hc₁₂ : φ₁₂ ≫ f ⟨p.1, q₂⟩ = f p ≫ (σ₀ p.1 b₁₂⁻¹).asIso.hom),
        (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hsq₁₂)).hom.app G_sheaf ≫
          (Scheme.Modules.pullback φ₁₂).map (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, q₂⟩) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk hc₁₂)).hom.app (ℳ₀ p.1) ≫
          (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β b₁₂) =
        (Scheme.Modules.pullback (W p).ι).map
            ((Scheme.Modules.pullbackCongr (aut_inv_mul_hom σ g₁ g₂)).hom.app G_sheaf) ≫
          (Scheme.Modules.pullback (W p).ι).map
            ((Scheme.Modules.pullbackComp (σ g₁⁻¹).asIso.hom (σ g₂⁻¹).asIso.hom).inv.app G_sheaf) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g₁⁻¹ p).symm)).hom.app _ ≫
          (Scheme.Modules.pullback (D.φ g₁⁻¹ p)).map
            ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hφ g₂⁻¹ p₁).symm)).hom.app G_sheaf) ≫
          (Scheme.Modules.pullback (D.φ g₁⁻¹ p)).map
            ((Scheme.Modules.pullback (D.φ g₂⁻¹ p₁)).map
              (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, D.actQ p.1 g₂⁻¹ p₁.2⟩)) ≫
          (Scheme.Modules.pullback (D.φ g₁⁻¹ p)).map
            ((Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g₂ p₁))).hom.app (ℳ₀ p.1)) ≫
          (Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk (D.hcomm g₁ p))).hom.app _ ≫
          (Scheme.Modules.pullback (f p)).map
            ((Scheme.Modules.pullback (σ₀ p.1 (D.γ g₁ p)⁻¹).asIso.hom).map
              ((L₀ p.1).β (D.γ g₂ p₁))) ≫
          (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β (D.γ g₁ p)) := by
      rintro _ rfl _ rfl φ₁₂ hsq₁₂ hc₁₂
      have hφ_eq : φ₁₂ = D.φ g₁⁻¹ p ≫ D.φ g₂⁻¹ p₁ := by
        rw [← cancel_mono (W ⟨p.1, D.actQ p.1 g₂⁻¹ p₁.2⟩).ι, ← hsq₁₂, Category.assoc,
          D.hφ g₂⁻¹ p₁, ← Category.assoc, D.hφ g₁⁻¹ p, Category.assoc, aut_inv_mul_hom]
      rw [(L₀ p.1).hβ_mul (D.γ g₁ p) (D.γ g₂ p₁)]
      have hcoh := pullback_mul_coherence
        (W p).ι (W p₁).ι (W ⟨p.1, D.actQ p.1 g₂⁻¹ p₁.2⟩).ι
        (σ g₁⁻¹).asIso.hom (σ g₂⁻¹).asIso.hom (σ (g₁ * g₂)⁻¹).asIso.hom (aut_inv_mul_hom σ g₁ g₂)
        (D.φ g₁⁻¹ p) (D.φ g₂⁻¹ p₁) φ₁₂ hφ_eq
        (f p) (f p₁) (f ⟨p.1, D.actQ p.1 g₂⁻¹ p₁.2⟩)
        (σ₀ p.1 (D.γ g₁ p)⁻¹).asIso.hom (σ₀ p.1 (D.γ g₂ p₁)⁻¹).asIso.hom
        (σ₀ p.1 (D.γ g₁ p * D.γ g₂ p₁)⁻¹).asIso.hom (aut_inv_mul_hom (σ₀ p.1) (D.γ g₁ p) (D.γ g₂ p₁))
        (D.hφ g₁⁻¹ p).symm (D.hφ g₂⁻¹ p₁).symm hsq₁₂
        (D.hcomm g₁ p) (D.hcomm g₂ p₁) hc₁₂
        G_sheaf (ℳ₀ p.1) (glueProjAdj W Sigma.fst U₀ f ℳ₀ ⟨p.1, D.actQ p.1 g₂⁻¹ p₁.2⟩)
      have htail := congrArg (· ≫ (Scheme.Modules.pullback (f p)).map
          ((Scheme.Modules.pullback (σ₀ p.1 (D.γ g₁ p)⁻¹).asIso.hom).map
            ((L₀ p.1).β (D.γ g₂ p₁))) ≫
          (Scheme.Modules.pullback (f p)).map ((L₀ p.1).β (D.γ g₁ p))) hcoh
      simpa only [Functor.map_comp, Category.assoc] using htail
    exact hstep (D.actQ p.1 (g₁ * g₂)⁻¹ p.2) (by rw [mul_inv_rev, map_mul]; rfl)
      (D.γ (g₁ * g₂) p) (D.hγ_mul g₁ g₂ p) (D.φ (g₁ * g₂)⁻¹ p)
      (D.hφ (g₁ * g₂)⁻¹ p).symm (D.hcomm (g₁ * g₂) p)

end DisjointOrbitGlueLinearization

end Lib.HilbertModularForms.Silliman.ConstTerm
