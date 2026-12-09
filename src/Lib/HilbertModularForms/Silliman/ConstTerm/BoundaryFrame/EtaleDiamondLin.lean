module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeBaseChangeIso
public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.SheafLinTransport
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# General Étale-Isogeny `SheafLinearization` on `globalHodgeLine`

Provides:
- `globalSectionsSmulIso`: invertible sheaf scaling automorphism by `u : Γ(S, ⊤)ˣ`.
- `SheafLinearization.compHom`: subgroup / homomorphism restriction of any `SheafLinearization`.
- `EtaleDiamondHodgeData`: abstract étale isogenies `φ d : A ⟶ A.baseChange (σU d⁻¹)` with
  normalized unit cocycle `u d : Γ(U, ⊤)ˣ`, producing an exact `SheafLinearization` on
  `globalHodgeLine U A g` (with every `β d` an isomorphism).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section EtaleDiamondLinearization

/-- Unit scaling automorphism of an invertible sheaf `L` by `u : Γ(S, ⊤)ˣ`. -/
def globalSectionsSmulIso {S : Scheme.{0}} (L : InvertibleSheaf S) (u : Γ(S, ⊤)ˣ) : L ≅ L where
  hom := ObjectProperty.homMk (L.obj.globalSectionsSmul (u : Γ(S, ⊤)))
  inv := ObjectProperty.homMk (L.obj.globalSectionsSmul ((u⁻¹ : Γ(S, ⊤)ˣ) : Γ(S, ⊤)))
  hom_inv_id := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      ObjectProperty.FullSubcategory.id_hom, ← Scheme.Modules.globalSectionsSmul_mul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one, Scheme.Modules.globalSectionsSmul_one]
  inv_hom_id := by
    apply ObjectProperty.hom_ext
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      ObjectProperty.FullSubcategory.id_hom, ← Scheme.Modules.globalSectionsSmul_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Scheme.Modules.globalSectionsSmul_one]

/-- Restriction of a `G`-linearization along any group homomorphism `ι : H →* G` (e.g., subgroup
inclusions `diamondStab 𝔫 ↪ NarrowRayClassGroup 𝔫`, `Cl⁺(F)[2] ↪ Cl⁺(F)`, `H₁ ↪ G`). -/
def SheafLinearization.compHom {U : Scheme.{0}} {H G : Type} [Group H] [Group G]
    {σU : G →* Aut U} {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (ι : H →* G) :
    SheafLinearization (σU.comp ι) ℳ where
  β h := (Scheme.Modules.pullbackCongr
    (congrArg (fun x : G ↦ (σU x).asIso.hom) (map_inv ι h))).hom.app ℳ ≫ L.β (ι h)
  hβ_one := by
    have h1 : L.β (ι 1) = (Scheme.Modules.pullbackCongr
        (congrArg (fun x : G ↦ (σU x⁻¹).asIso.hom) (map_one ι))).hom.app ℳ ≫ L.β 1 := by
      have : ∀ {x y : G} (hxy : x = y),
          L.β x = (Scheme.Modules.pullbackCongr
            (congrArg (fun z : G ↦ (σU z⁻¹).asIso.hom) hxy)).hom.app ℳ ≫ L.β y := by
        intro x y hxy; subst hxy; simp [Scheme.Modules.pullbackCongr]
      exact this (map_one ι)
    rw [h1, L.hβ_one]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc]
  hβ_mul h₁ h₂ := by
    have hm : L.β (ι (h₁ * h₂)) = (Scheme.Modules.pullbackCongr
        (congrArg (fun z : G ↦ (σU z⁻¹).asIso.hom) (map_mul ι h₁ h₂))).hom.app ℳ ≫
        L.β (ι h₁ * ι h₂) := by
      have : ∀ {x y : G} (hxy : x = y),
          L.β x = (Scheme.Modules.pullbackCongr
            (congrArg (fun z : G ↦ (σU z⁻¹).asIso.hom) hxy)).hom.app ℳ ≫ L.β y := by
        intro x y hxy; subst hxy; simp [Scheme.Modules.pullbackCongr]
      exact this (map_mul ι h₁ h₂)
    rw [hm, L.hβ_mul (ι h₁) (ι h₂)]
    have hcongr : ∀ {a₁ a₂ b₁ b₂ c : U ⟶ U} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (hc : c = a₁ ≫ b₁) (h2 : c = a₂ ≫ b₂)
        (β₁ : (Scheme.Modules.pullback a₂).obj ℳ ⟶ ℳ)
        (β₂ : (Scheme.Modules.pullback b₂).obj ℳ ⟶ ℳ),
        (Scheme.Modules.pullbackCongr h2).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp a₂ b₂).inv.app ℳ ≫
          (Scheme.Modules.pullback a₂).map β₂ ≫ β₁ =
        (Scheme.Modules.pullbackCongr hc).hom.app ℳ ≫
          (Scheme.Modules.pullbackComp a₁ b₁).inv.app ℳ ≫
          (Scheme.Modules.pullback a₁).map
            ((Scheme.Modules.pullbackCongr hb).hom.app ℳ ≫ β₂) ≫
          (Scheme.Modules.pullbackCongr ha).hom.app ℳ ≫ β₁ := by
      intro a₁ a₂ b₁ b₂ c ha hb hc h2 β₁ β₂; subst ha; subst hb; subst hc
      simp [Scheme.Modules.pullbackCongr]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc] at hcongr ⊢
    exact hcongr (congrArg (fun x : G ↦ (σU x).asIso.hom) (map_inv ι h₁))
      (congrArg (fun x : G ↦ (σU x).asIso.hom) (map_inv ι h₂))
      (aut_inv_mul_hom (σU.comp ι) h₁ h₂)
      ((congrArg (fun x : G ↦ (σU x).asIso.hom) (map_inv ι (h₁ * h₂))).trans
        ((congrArg (fun z : G ↦ (σU z⁻¹).asIso.hom) (map_mul ι h₁ h₂)).trans
          (aut_inv_mul_hom σU (ι h₁) (ι h₂))))
      (L.β (ι h₁)) (L.β (ι h₂))

/-- Abstract étale-isogeny + normalized unit-cocycle data for a `G`-action `σU : G →* Aut U`
on an abelian scheme `A → U`, yielding a canonical `SheafLinearization` on `globalHodgeLine U A g`. -/
structure EtaleDiamondHodgeData {U : Scheme.{0}} {G : Type} [Group G] (σU : G →* Aut U)
    (A : AbelianScheme U) (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom] : Type 1 where
  φ : ∀ d : G, A ⟶ A.baseChange (σU d⁻¹).asIso.hom
  etale_φ : ∀ d : G, Etale (AbelianScheme.toOverHom (φ d)).left
  u : G → Γ(U, ⊤)ˣ
  hu_inv : ∀ d₁ d₂ : G, (σU d₁⁻¹).asIso.hom.appTop (u d₂ : Γ(U, ⊤)) = (u d₂ : Γ(U, ⊤))
  h_one :
    let e₁ : A.baseChange (σU (1 : G)⁻¹).asIso.hom ≅ A :=
      eqToIso (congrArg A.baseChange (aut_inv_one_hom σU)) ≪≫ abelianBaseChangeIdIso A
    have : Etale (AbelianScheme.toOverHom (φ 1 ≫ e₁.hom)).left := by
      have := etale_φ 1; have := isIso_toOverHom_of_isIso e₁.hom
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    (hodgeIso_of_etaleIsog U g (φ 1 ≫ e₁.hom)).hom.hom ≫
      (globalHodgeLine U A g).obj.globalSectionsSmul (u 1 : Γ(U, ⊤)) = 𝟙 _
  h_mul : ∀ d₁ d₂ : G,
    have := smooth_baseChange A g (σU (d₁ * d₂)⁻¹).asIso.hom
    let e₁₂ : (A.baseChange (σU d₂⁻¹).asIso.hom).baseChange (σU d₁⁻¹).asIso.hom ≅
        A.baseChange (σU (d₁ * d₂)⁻¹).asIso.hom :=
      abelianBaseChangeCompIso A (σU d₂⁻¹).asIso.hom (σU d₁⁻¹).asIso.hom ≪≫
        eqToIso (congrArg A.baseChange (aut_inv_mul_hom σU d₁ d₂).symm)
    let ψ₁₂ : A ⟶ A.baseChange (σU (d₁ * d₂)⁻¹).asIso.hom :=
      φ d₁ ≫ baseChangeMap (σU d₁⁻¹).asIso.hom (φ d₂) ≫ e₁₂.hom
    have : Etale (AbelianScheme.toOverHom (φ (d₁ * d₂))).left := etale_φ (d₁ * d₂)
    have : Etale (AbelianScheme.toOverHom ψ₁₂).left := by
      have := etale_φ d₁; have := etale_φ d₂
      have := etale_baseChangeMap (σU d₁⁻¹).asIso.hom (φ d₂)
      have := isIso_toOverHom_of_isIso e₁₂.hom
      simp only [ψ₁₂, AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    (hodgeIso_of_etaleIsog U g (φ (d₁ * d₂))).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u (d₁ * d₂) : Γ(U, ⊤)) =
      (hodgeIso_of_etaleIsog U g ψ₁₂).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul ((u d₁ * u d₂ : Γ(U, ⊤)ˣ) : Γ(U, ⊤))

private lemma etaleDiamond_one_coh {U : Scheme.{0}} (A : AbelianScheme U) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {f₁ : U ⟶ U} (hf₁ : f₁ = 𝟙 U)
    (φ₁ : A ⟶ A.baseChange f₁) [Etale (AbelianScheme.toOverHom φ₁).left] (u₁ : Γ(U, ⊤)ˣ)
    (h₁ : let e₁ : A.baseChange f₁ ≅ A :=
        eqToIso (congrArg A.baseChange hf₁) ≪≫ abelianBaseChangeIdIso A
      have : Etale (AbelianScheme.toOverHom (φ₁ ≫ e₁.hom)).left := by
        have := isIso_toOverHom_of_isIso e₁.hom
        rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
      (hodgeIso_of_etaleIsog U g (φ₁ ≫ e₁.hom)).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁ : Γ(U, ⊤)) = 𝟙 _) :
    have := smooth_baseChange A g f₁
    eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (globalHodgeLine U A g)).symm ≫
        (globalHodgeLineBaseChangeIso f₁ A g).hom.hom ≫
        (hodgeIso_of_etaleIsog U g φ₁).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁ : Γ(U, ⊤)) =
      (Scheme.Modules.pullbackCongr hf₁).hom.app (globalHodgeLine U A g).obj ≫
        (Scheme.Modules.pullbackId U).hom.app (globalHodgeLine U A g).obj := by
  subst hf₁
  have := smooth_baseChange A g (𝟙 U)
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).hom).left :=
    isIso_toOverHom_of_isIso (abelianBaseChangeIdIso A).hom
  have : Etale (AbelianScheme.toOverHom (abelianBaseChangeIdIso A).inv).left :=
    isIso_toOverHom_of_isIso (abelianBaseChangeIdIso A).inv
  have hcomp : Etale (AbelianScheme.toOverHom (φ₁ ≫ (abelianBaseChangeIdIso A).hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hinv_hom : (hodgeIso_of_etaleIsog U g (abelianBaseChangeIdIso A).inv).hom ≫
      (hodgeIso_of_etaleIsog U g (abelianBaseChangeIdIso A).hom).hom = 𝟙 _ := by
    have hEt : Etale (AbelianScheme.toOverHom
        ((abelianBaseChangeIdIso A).hom ≫ (abelianBaseChangeIdIso A).inv)).left := by
      rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
    have hEtId : Etale (AbelianScheme.toOverHom (𝟙 (A.baseChange (𝟙 U)))).left := by
      rw [AbelianScheme.toOverHom_id, Over.id_left]; infer_instance
    have h0 := hodgeIso_of_etaleIsog_comp U g (abelianBaseChangeIdIso A).hom
      (abelianBaseChangeIdIso A).inv
    have h1 := hodgeIso_of_etaleIsog_congr U g (abelianBaseChangeIdIso A).hom_inv_id
    rw [hodgeIso_of_etaleIsog_id] at h1
    exact congrArg Iso.hom (h0.symm.trans h1)
  have hbc : (globalHodgeLineBaseChangeIso (𝟙 U) A g).hom =
      (InvertibleSheaf.pullbackId U).hom.app (globalHodgeLine U A g) ≫
        (hodgeIso_of_etaleIsog U g (abelianBaseChangeIdIso A).hom).hom := by
    rw [← globalHodgeLineBaseChangeIso_id A g, Category.assoc, hinv_hom, Category.comp_id]
  have h1' : (hodgeIso_of_etaleIsog U g (abelianBaseChangeIdIso A).hom).hom.hom ≫
      (hodgeIso_of_etaleIsog U g φ₁).hom.hom ≫
      (globalHodgeLine U A g).obj.globalSectionsSmul (u₁ : Γ(U, ⊤)) = 𝟙 _ := by
    have he1 : (eqToIso (congrArg A.baseChange (rfl : 𝟙 U = 𝟙 U)) ≪≫ abelianBaseChangeIdIso A).hom =
        (abelianBaseChangeIdIso A).hom := by simp
    have hcomp_iso := congrArg (fun k ↦ k.hom.hom)
      (hodgeIso_of_etaleIsog_comp U g φ₁ (abelianBaseChangeIdIso A).hom)
    dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at hcomp_iso
    rw [← Category.assoc, ← hcomp_iso]
    simpa [he1] using h₁
  have hbc_hom := congrArg (·.hom) hbc
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackId_hom_app_hom] at hbc_hom
  rw [hbc_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Scheme.Modules.pullbackCongr, eqToIso.hom, NatTrans.id_app]
  rw [h1']
  exact Category.comp_id _

private lemma etaleDiamond_mul_coh {U : Scheme.{0}} (A : AbelianScheme U) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] {f₁ f₂ f₁₂ : U ⟶ U} (hf : f₁₂ = f₁ ≫ f₂)
    (φ₁ : A ⟶ A.baseChange f₁) (φ₂ : A ⟶ A.baseChange f₂) (φ₁₂ : A ⟶ A.baseChange f₁₂)
    [Etale (AbelianScheme.toOverHom φ₁).left] [Etale (AbelianScheme.toOverHom φ₂).left]
    [Etale (AbelianScheme.toOverHom φ₁₂).left] (u₁ u₂ u₁₂ : Γ(U, ⊤)ˣ)
    (hu : f₁.appTop (u₂ : Γ(U, ⊤)) = (u₂ : Γ(U, ⊤)))
    (hmul : have := smooth_baseChange A g f₁₂
      let e₁₂ : (A.baseChange f₂).baseChange f₁ ≅ A.baseChange f₁₂ :=
        abelianBaseChangeCompIso A f₂ f₁ ≪≫ eqToIso (congrArg A.baseChange hf.symm)
      let ψ₁₂ : A ⟶ A.baseChange f₁₂ := φ₁ ≫ baseChangeMap f₁ φ₂ ≫ e₁₂.hom
      have : Etale (AbelianScheme.toOverHom ψ₁₂).left := by
        have := etale_baseChangeMap f₁ φ₂; have := isIso_toOverHom_of_isIso e₁₂.hom
        simp only [ψ₁₂, AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
      (hodgeIso_of_etaleIsog U g φ₁₂).hom.hom ≫
          (globalHodgeLine U A g).obj.globalSectionsSmul (u₁₂ : Γ(U, ⊤)) =
        (hodgeIso_of_etaleIsog U g ψ₁₂).hom.hom ≫
          (globalHodgeLine U A g).obj.globalSectionsSmul ((u₁ * u₂ : Γ(U, ⊤)ˣ) : Γ(U, ⊤))) :
    have := smooth_baseChange A g f₁; have := smooth_baseChange A g f₂
    have := smooth_baseChange A g f₁₂
    eqToHom (InvertibleSheaf.pullback_obj_obj f₁₂ (globalHodgeLine U A g)).symm ≫
        (globalHodgeLineBaseChangeIso f₁₂ A g).hom.hom ≫
        (hodgeIso_of_etaleIsog U g φ₁₂).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁₂ : Γ(U, ⊤)) =
      (Scheme.Modules.pullbackCongr hf).hom.app (globalHodgeLine U A g).obj ≫
        (Scheme.Modules.pullbackComp f₁ f₂).inv.app (globalHodgeLine U A g).obj ≫
        (Scheme.Modules.pullback f₁).map
          (eqToHom (InvertibleSheaf.pullback_obj_obj f₂ (globalHodgeLine U A g)).symm ≫
            (globalHodgeLineBaseChangeIso f₂ A g).hom.hom ≫
            (hodgeIso_of_etaleIsog U g φ₂).hom.hom ≫
            (globalHodgeLine U A g).obj.globalSectionsSmul (u₂ : Γ(U, ⊤))) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (globalHodgeLine U A g)).symm ≫
        (globalHodgeLineBaseChangeIso f₁ A g).hom.hom ≫
        (hodgeIso_of_etaleIsog U g φ₁).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁ : Γ(U, ⊤)) := by
  subst hf
  have := smooth_baseChange A g f₁; have := smooth_baseChange A g f₂
  have := smooth_baseChange (A.baseChange f₂) g f₁; have := smooth_baseChange A g (f₁ ≫ f₂)
  let e₁₂ := abelianBaseChangeCompIso A f₂ f₁
  have : Etale (AbelianScheme.toOverHom e₁₂.hom).left := isIso_toOverHom_of_isIso e₁₂.hom
  have : Etale (AbelianScheme.toOverHom (baseChangeMap f₁ φ₂)).left := etale_baseChangeMap f₁ φ₂
  have hEt2 : Etale (AbelianScheme.toOverHom (baseChangeMap f₁ φ₂ ≫ e₁₂.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hEt3 : Etale (AbelianScheme.toOverHom (φ₁ ≫ baseChangeMap f₁ φ₂ ≫ e₁₂.hom)).left := by
    rw [AbelianScheme.toOverHom_comp, Over.comp_left]; infer_instance
  have hmul' : (hodgeIso_of_etaleIsog U g φ₁₂).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁₂ : Γ(U, ⊤)) =
      (hodgeIso_of_etaleIsog U g e₁₂.hom).hom.hom ≫
        (hodgeIso_of_etaleIsog U g (baseChangeMap f₁ φ₂)).hom.hom ≫
        (hodgeIso_of_etaleIsog U g φ₁).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₂ : Γ(U, ⊤)) ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁ : Γ(U, ⊤)) := by
    have hcomp1 := congrArg (fun k ↦ k.hom.hom)
      (hodgeIso_of_etaleIsog_comp U g φ₁ (baseChangeMap f₁ φ₂ ≫ e₁₂.hom))
    have hcomp2 := congrArg (fun k ↦ k.hom.hom)
      (hodgeIso_of_etaleIsog_comp U g (baseChangeMap f₁ φ₂) e₁₂.hom)
    dsimp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom] at hcomp1 hcomp2
    have hmul0 : (hodgeIso_of_etaleIsog U g φ₁₂).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul (u₁₂ : Γ(U, ⊤)) =
        (hodgeIso_of_etaleIsog U g (φ₁ ≫ baseChangeMap f₁ φ₂ ≫ e₁₂.hom)).hom.hom ≫
        (globalHodgeLine U A g).obj.globalSectionsSmul ((u₁ * u₂ : Γ(U, ⊤)ˣ) : Γ(U, ⊤)) := by
      simpa [e₁₂] using hmul
    rw [hmul0, hcomp1, hcomp2, Units.val_mul, Scheme.Modules.globalSectionsSmul_mul]
    simp only [Category.assoc]
  dsimp only
  rw [hmul']
  have hbc_comp := congrArg (·.hom) (globalHodgeLineBaseChangeIso_comp f₂ f₁ A g)
  have hbc_nat := congrArg (·.hom) (globalHodgeLineBaseChangeIso_natural f₁ g φ₂)
  simp only [ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullback_map,
    InvertibleSheaf.pullbackComp_inv_app_hom] at hbc_comp hbc_nat
  simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_refl, NatTrans.id_app,
    Category.id_comp, Functor.map_comp, Scheme.Modules.pullback_map_globalSectionsSmul, hu,
    Category.assoc]
  rw [← Category.assoc (globalHodgeLineBaseChangeIso (f₁ ≫ f₂) A g).hom.hom, hbc_comp]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, eqToHom_map]
  rw [← Category.assoc (globalHodgeLineBaseChangeIso f₁ (A.baseChange f₂) g).hom.hom, ← hbc_nat]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hsmul : ((Scheme.Modules.pullback f₁).obj (globalHodgeLine U A g).obj).globalSectionsSmul
        (u₂ : Γ(U, ⊤)) ≫
      eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (globalHodgeLine U A g)).symm ≫
      (globalHodgeLineBaseChangeIso f₁ A g).hom.hom ≫
      (hodgeIso_of_etaleIsog U g φ₁).hom.hom =
      eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (globalHodgeLine U A g)).symm ≫
      (globalHodgeLineBaseChangeIso f₁ A g).hom.hom ≫
      (hodgeIso_of_etaleIsog U g φ₁).hom.hom ≫
      (globalHodgeLine U A g).obj.globalSectionsSmul (u₂ : Γ(U, ⊤)) := by
    simpa only [Category.assoc] using
      Scheme.Modules.globalSectionsSmul_naturality
        (eqToHom (InvertibleSheaf.pullback_obj_obj f₁ (globalHodgeLine U A g)).symm ≫
          (globalHodgeLineBaseChangeIso f₁ A g).hom.hom ≫
          (hodgeIso_of_etaleIsog U g φ₁).hom.hom) (u₂ : Γ(U, ⊤))
  rw [reassoc_of% hsmul]

/-- Canonical `G`-linearization on `globalHodgeLine U A g` from `EtaleDiamondHodgeData`. -/
def EtaleDiamondHodgeData.toSheafLinearization {U : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {A : AbelianScheme U} {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (D : EtaleDiamondHodgeData σU A g) :
    SheafLinearization σU (globalHodgeLine U A g).obj where
  β d :=
    haveI := smooth_baseChange A g (σU d⁻¹).asIso.hom
    haveI := D.etale_φ d
    eqToHom (InvertibleSheaf.pullback_obj_obj (σU d⁻¹).asIso.hom (globalHodgeLine U A g)).symm ≫
      (globalHodgeLineBaseChangeIso (σU d⁻¹).asIso.hom A g).hom.hom ≫
      (hodgeIso_of_etaleIsog U g (D.φ d)).hom.hom ≫
      (globalHodgeLine U A g).obj.globalSectionsSmul (D.u d : Γ(U, ⊤))
  hβ_one := by
    have := D.etale_φ 1
    exact etaleDiamond_one_coh A g (aut_inv_one_hom σU) (D.φ 1) (D.u 1) D.h_one
  hβ_mul d₁ d₂ := by
    have := D.etale_φ d₁; have := D.etale_φ d₂; have := D.etale_φ (d₁ * d₂)
    exact etaleDiamond_mul_coh A g (aut_inv_mul_hom σU d₁ d₂)
      (D.φ d₁) (D.φ d₂) (D.φ (d₁ * d₂)) (D.u d₁) (D.u d₂) (D.u (d₁ * d₂))
      (D.hu_inv d₁ d₂) (D.h_mul d₁ d₂)

/-- Every structure morphism `β d` of `D.toSheafLinearization` is an isomorphism (hence `ω` has
`G`-invariant `LineBundleClass`). -/
instance EtaleDiamondHodgeData.isIso_β {U : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {A : AbelianScheme U} {g : ℕ} [SmoothOfRelativeDimension g A.toOver.hom]
    (D : EtaleDiamondHodgeData σU A g) (d : G) :
    IsIso (D.toSheafLinearization.β d) := by
  have := smooth_baseChange A g (σU d⁻¹).asIso.hom
  have := D.etale_φ d
  change IsIso (eqToHom _ ≫ (globalHodgeLineBaseChangeIso (σU d⁻¹).asIso.hom A g).hom.hom ≫
    (hodgeIso_of_etaleIsog U g (D.φ d)).hom.hom ≫
    (globalSectionsSmulIso (globalHodgeLine U A g) (D.u d)).hom.hom)
  infer_instance

end EtaleDiamondLinearization

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
