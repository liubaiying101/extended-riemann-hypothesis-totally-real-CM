module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.PuncturedTransport
import Mathlib.Tactic.Ext

/-!
# Power Law for `formalCuspCocycleEnd`

1. `evalUnitEndTop` algebra (`_id`, `_comp`, `_globalSectionsSmul`, `_pullback_conj`,
   `unitEnd_eq_globalSectionsSmul`).
2. `baseCocycleEnd` and monoidal laws (`_unit`, `_tensor`), yielding
   `evalUnitEndTop_formalCuspCocycleEnd_pow` and `formalCuspCocycleEnd_one_wt`.
3. `evalUnitEndTop_eq_of_consec_weights`: consecutive-weight cancellation (`k` and `k + 1` → `1`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory Opposite
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
  Lib.HilbertModularForms.Silliman.HasseOdd

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section UnitEndAlgebra

lemma evalUnitEndTop_id {Z : Scheme.{0}} :
    evalUnitEndTop (𝟙 (𝟙_ Z.Modules : Z.Modules)) = 1 := rfl

lemma evalUnitEndTop_comp {Z : Scheme.{0}}
    (φ₁ φ₂ : (𝟙_ Z.Modules : Z.Modules) ⟶ (𝟙_ Z.Modules : Z.Modules)) :
    evalUnitEndTop (φ₁ ≫ φ₂) = evalUnitEndTop φ₁ * evalUnitEndTop φ₂ := by
  let a : Γ(Z, ⊤) := φ₁.app ⊤ (1 : Γ(Z, ⊤))
  let u : Γ((𝟙_ Z.Modules : Z.Modules), ⊤) := (1 : Γ(Z, ⊤))
  let b : Γ(Z, ⊤) := φ₂.app ⊤ u
  have h1 : φ₁.app ⊤ u = a • u := (mul_one a).symm
  change φ₂.app ⊤ (φ₁.app ⊤ u) = a * b
  rw [h1]
  exact φ₂.app_smul a u

lemma evalUnitEndTop_globalSectionsSmul {Z : Scheme.{0}} (r : Γ(Z, ⊤)) :
    evalUnitEndTop ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul r) = r :=
  ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul_app_top_apply r (1 : Γ(Z, ⊤))).trans (mul_one r)

lemma unitEnd_eq_globalSectionsSmul {Z : Scheme.{0}}
    (φ : (𝟙_ Z.Modules : Z.Modules) ⟶ (𝟙_ Z.Modules : Z.Modules)) :
    φ = (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (evalUnitEndTop φ) := by
  apply Scheme.Modules.hom_ext; intro W; ext s
  rw [Scheme.Modules.globalSectionsSmul_app, Scheme.Modules.smul_apply]
  let sr : Γ(Z, W) := s
  let i : op (⊤ : Z.Opens) ⟶ op W := (TopologicalSpace.Opens.leTop W).op
  let res : Γ(Z, ⊤) →+* Γ(Z, W) := (Z.presheaf.map i).hom
  have hs : s = sr • (𝟙_ Z.Modules : Z.Modules).presheaf.map i (1 : Γ(Z, ⊤)) := by
    change sr = sr * res 1
    rw [res.map_one, mul_one]
  have hnat : φ.app W ((𝟙_ Z.Modules : Z.Modules).presheaf.map i (1 : Γ(Z, ⊤))) =
      res (evalUnitEndTop φ) :=
    ConcreteCategory.congr_hom (φ.val.naturality i) (1 : Γ(Z, ⊤))
  have hsm := φ.app_smul sr ((𝟙_ Z.Modules : Z.Modules).presheaf.map i (1 : Γ(Z, ⊤)))
  rw [← hs] at hsm
  rw [hsm, hnat]
  exact mul_comm sr (res (evalUnitEndTop φ))

lemma evalUnitEndTop_pullback_conj {Z₁ Z₂ : Scheme.{0}} (τ : Z₁ ⟶ Z₂)
    (φ : (𝟙_ Z₂.Modules : Z₂.Modules) ⟶ (𝟙_ Z₂.Modules : Z₂.Modules)) :
    evalUnitEndTop ((Scheme.Modules.pullbackObjUnitIso τ).inv ≫
      (Scheme.Modules.pullback τ).map φ ≫
      (Scheme.Modules.pullbackObjUnitIso τ).hom) = τ.appTop (evalUnitEndTop φ) := by
  conv_lhs => rw [unitEnd_eq_globalSectionsSmul φ]
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    Scheme.Modules.globalSectionsSmul_naturality (Scheme.Modules.pullbackObjUnitIso τ).hom,
    Iso.inv_hom_id_assoc, evalUnitEndTop_globalSectionsSmul]

private lemma monoidal_unit_end_tensor {C : Type*} [Category C] [MonoidalCategory C]
    (f g : 𝟙_ C ⟶ 𝟙_ C) :
    (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom = f ≫ g := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality g,
    ← Category.assoc (f ▷ 𝟙_ C), MonoidalCategory.unitors_equal, rightUnitor_naturality f,
    ← MonoidalCategory.unitors_equal, Category.assoc, Iso.inv_hom_id_assoc]

end UnitEndAlgebra

section BaseCocyclePow

/-- Weight-independent cocycle endomorphism of `𝟙_ Z₁.Modules` for any `SheafLinearization`. -/
def baseCocycleEnd {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ : U'.Modules} (lin : SheafLinearization σU ℳ) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (t₁ : (Scheme.Modules.pullback ι₁).obj ℳ ≅ (𝟙_ Z₁.Modules : Z₁.Modules))
    (t₂ : (Scheme.Modules.pullback ι₂).obj ℳ ≅ (𝟙_ Z₂.Modules : Z₂.Modules)) :
    (𝟙_ Z₁.Modules : Z₁.Modules) ⟶ (𝟙_ Z₁.Modules : Z₁.Modules) :=
  (Scheme.Modules.pullbackObjUnitIso τ).inv ≫
    (Scheme.Modules.pullback τ).map t₂.inv ≫
    (Scheme.Modules.pullbackComp τ ι₂).hom.app ℳ ≫
    (Scheme.Modules.pullbackCongr hτ).hom.app ℳ ≫
    (Scheme.Modules.pullbackComp ι₁ (σU g⁻¹).asIso.hom).inv.app ℳ ≫
    (Scheme.Modules.pullback ι₁).map (lin.β g) ≫
    t₁.hom

lemma formalCuspCocycleEnd_eq_base {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    formalCuspCocycleEnd lin k g ι₁ ι₂ τ hτ triv₁ triv₂ =
      baseCocycleEnd (lin.tensorPow k) g ι₁ ι₂ τ hτ
        (pullbackPowUnitIso ι₁ triv₁ k) (pullbackPowUnitIso ι₂ triv₂ k) := rfl

lemma baseCocycleEnd_congr {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ : U'.Modules} (lin : SheafLinearization σU ℳ) {g₁ g₂ : G} (hg : g₁ = g₂)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') {τ₁ τ₂ : Z₁ ⟶ Z₂} (hτeq : τ₁ = τ₂)
    (hτ₁ : τ₁ ≫ ι₂ = ι₁ ≫ (σU g₁⁻¹).asIso.hom) (hτ₂ : τ₂ ≫ ι₂ = ι₁ ≫ (σU g₂⁻¹).asIso.hom)
    (t₁ : (Scheme.Modules.pullback ι₁).obj ℳ ≅ 𝟙_ Z₁.Modules)
    (t₂ : (Scheme.Modules.pullback ι₂).obj ℳ ≅ 𝟙_ Z₂.Modules) :
    baseCocycleEnd lin g₁ ι₁ ι₂ τ₁ hτ₁ t₁ t₂ = baseCocycleEnd lin g₂ ι₁ ι₂ τ₂ hτ₂ t₁ t₂ := by
  subst hg hτeq; rfl

lemma baseCocycleEnd_unit {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'} (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom) :
    baseCocycleEnd (SheafLinearization.unit σU) g ι₁ ι₂ τ hτ
      (Scheme.Modules.pullbackObjUnitIso ι₁) (Scheme.Modules.pullbackObjUnitIso ι₂) = 𝟙 _ := by
  dsimp only [baseCocycleEnd, SheafLinearization.unit]
  have hL : (Scheme.Modules.pullbackObjUnitIso τ).inv ≫
      (Scheme.Modules.pullback τ).map (Scheme.Modules.pullbackObjUnitIso ι₂).inv ≫
      (Scheme.Modules.pullbackComp τ ι₂).hom.app (𝟙_ U'.Modules) =
      (Scheme.Modules.pullbackObjUnitIso (τ ≫ ι₂)).inv := by
    apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso (τ ≫ ι₂)).hom).mp
    rw [Iso.inv_hom_id, ← Scheme.Modules.pullbackObjUnitIso_comp τ ι₂, Category.assoc,
      Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  rw [Scheme.Modules.pullbackObjUnitIso_comp ι₁ (σU g⁻¹).asIso.hom,
    Scheme.Modules.pullbackObjUnitIso_congr hτ, reassoc_of% hL, Iso.inv_hom_id]

private lemma pullbackCongr_δ_app {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (M N : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app (M ⊗ N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N =
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) M N ≫
        ((Scheme.Modules.pullbackCongr h).hom.app M ⊗ₘ
          (Scheme.Modules.pullbackCongr h).hom.app N) := by
  subst h; simp [Scheme.Modules.pullbackCongr]

private lemma pullbackComp_hom_δ_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : Z.Modules) :
    (Scheme.Modules.pullbackComp f g).hom.app (M ⊗ N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (f ≫ g)) M N =
      (Scheme.Modules.pullback f).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) _ _ ≫
        ((Scheme.Modules.pullbackComp f g).hom.app M ⊗ₘ
          (Scheme.Modules.pullbackComp f g).hom.app N) := by
  rw [Scheme.Modules.pullback_comp_δ f g M N, Iso.hom_inv_id_app_assoc]

private lemma pullbackComp_inv_δ_app {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M N : Z.Modules) :
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (f ≫ g)) M N ≫
        ((Scheme.Modules.pullbackComp f g).inv.app M ⊗ₘ
          (Scheme.Modules.pullbackComp f g).inv.app N) =
      (Scheme.Modules.pullbackComp f g).inv.app (M ⊗ N) ≫
        (Scheme.Modules.pullback f).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) _ _ := by
  have h := congrArg (· ≫ ((Scheme.Modules.pullbackComp f g).inv.app M ⊗ₘ
      (Scheme.Modules.pullbackComp f g).inv.app N)) (Scheme.Modules.pullback_comp_δ f g M N)
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id_app] at h
  simpa [id_tensorHom_id] using h

private lemma pullback_unit_δ_leftUnitor {Z₁ Z₂ : Scheme.{0}} (τ : Z₁ ⟶ Z₂) :
    (Scheme.Modules.pullbackObjUnitIso τ).inv ≫
        (Scheme.Modules.pullback τ).map (λ_ (𝟙_ Z₂.Modules)).inv ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback τ) (𝟙_ Z₂.Modules) (𝟙_ Z₂.Modules) =
      (λ_ (𝟙_ Z₁.Modules)).inv ≫
        ((Scheme.Modules.pullbackObjUnitIso τ).inv ⊗ₘ (Scheme.Modules.pullbackObjUnitIso τ).inv) := by
  let F := Scheme.Modules.pullback τ
  have hε : Functor.LaxMonoidal.ε F = (Scheme.Modules.pullbackObjUnitIso τ).inv := by
    apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso τ).hom).mp
    rw [Iso.inv_hom_id, ← Scheme.Modules.pullback_η τ]
    exact Functor.Monoidal.ε_η F
  have h1 : F.map (λ_ (𝟙_ Z₂.Modules)).inv ≫ Functor.OplaxMonoidal.δ F _ _ =
      (λ_ (F.obj (𝟙_ Z₂.Modules))).inv ≫ (Functor.LaxMonoidal.ε F ▷ F.obj (𝟙_ Z₂.Modules)) := by
    apply (cancel_mono (Functor.LaxMonoidal.μ F (𝟙_ Z₂.Modules) (𝟙_ Z₂.Modules) ≫
      F.map (λ_ (𝟙_ Z₂.Modules)).hom)).mp
    rw [Category.assoc, reassoc_of% (Functor.Monoidal.δ_μ F (𝟙_ Z₂.Modules) (𝟙_ Z₂.Modules)),
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.assoc,
      ← Functor.LaxMonoidal.left_unitality F (𝟙_ Z₂.Modules), Iso.inv_hom_id]
  rw [h1, hε, ← Category.assoc, leftUnitor_inv_naturality, Category.assoc,
    MonoidalCategory.tensorHom_def']

lemma baseCocycleEnd_tensor {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ₁ ℳ₂ : U'.Modules} (L₁ : SheafLinearization σU ℳ₁) (L₂ : SheafLinearization σU ℳ₂) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (t₁₁ : (Scheme.Modules.pullback ι₁).obj ℳ₁ ≅ 𝟙_ Z₁.Modules)
    (t₁₂ : (Scheme.Modules.pullback ι₁).obj ℳ₂ ≅ 𝟙_ Z₁.Modules)
    (t₂₁ : (Scheme.Modules.pullback ι₂).obj ℳ₁ ≅ 𝟙_ Z₂.Modules)
    (t₂₂ : (Scheme.Modules.pullback ι₂).obj ℳ₂ ≅ 𝟙_ Z₂.Modules) :
    baseCocycleEnd (L₁.tensor L₂) g ι₁ ι₂ τ hτ
      ((Functor.Monoidal.μIso (Scheme.Modules.pullback ι₁) ℳ₁ ℳ₂).symm ≪≫
        tensorIso t₁₁ t₁₂ ≪≫ λ_ (𝟙_ Z₁.Modules))
      ((Functor.Monoidal.μIso (Scheme.Modules.pullback ι₂) ℳ₁ ℳ₂).symm ≪≫
        tensorIso t₂₁ t₂₂ ≪≫ λ_ (𝟙_ Z₂.Modules)) =
    baseCocycleEnd L₁ g ι₁ ι₂ τ hτ t₁₁ t₂₁ ≫ baseCocycleEnd L₂ g ι₁ ι₂ τ hτ t₁₂ t₂₂ := by
  rw [← monoidal_unit_end_tensor]
  dsimp only [baseCocycleEnd, SheafLinearization.tensor, Iso.trans_hom, Iso.trans_inv,
    Iso.symm_hom, Iso.symm_inv, tensorIso_hom, tensorIso_inv, Functor.Monoidal.μIso_inv,
    Functor.Monoidal.μIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback ι₁)
      (L₁.β g) (L₂.β g)).symm,
    ← reassoc_of% (pullbackComp_inv_δ_app ι₁ (σU g⁻¹).asIso.hom ℳ₁ ℳ₂),
    reassoc_of% (pullbackCongr_δ_app hτ ℳ₁ ℳ₂),
    reassoc_of% (pullbackComp_hom_δ_app τ ι₂ ℳ₁ ℳ₂),
    ← Functor.map_comp_assoc (Scheme.Modules.pullback τ)
      (Functor.LaxMonoidal.μ (Scheme.Modules.pullback ι₂) ℳ₁ ℳ₂)
      (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ι₂) ℳ₁ ℳ₂),
    Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.id_comp,
    reassoc_of% (Functor.OplaxMonoidal.δ_natural (Scheme.Modules.pullback τ) t₂₁.inv t₂₂.inv).symm,
    reassoc_of% (pullback_unit_δ_leftUnitor τ)]
  simp only [← tensorHom_comp_tensorHom_assoc]

private lemma pullbackPowUnitIso_zero {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (pZ : Z ⟶ U') (trivZ : (InvertibleSheaf.pullback pZ).obj ω ≅ InvertibleSheaf.trivial Z) :
    pullbackPowUnitIso pZ trivZ 0 = Scheme.Modules.pullbackObjUnitIso pZ := by
  ext1
  dsimp only [pullbackPowUnitIso, pullbackTensorPowObjIso, tensorPowUnitObjIso, Iso.trans_hom,
    Functor.mapIso_hom]
  simp only [eqToIso.hom, eqToHom_refl, Category.comp_id]
  change (Scheme.Modules.pullback pZ).map (𝟙 (𝟙_ U'.Modules)) ≫ _ = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp]

private lemma pullbackPowUnitIso_succ {U' Z : Scheme.{0}} {ω : InvertibleSheaf U'}
    (pZ : Z ⟶ U') (trivZ : (InvertibleSheaf.pullback pZ).obj ω ≅ InvertibleSheaf.trivial Z)
    (k : ℕ) :
    pullbackPowUnitIso pZ trivZ (k + 1) =
      (Functor.Monoidal.μIso (Scheme.Modules.pullback pZ) ω.obj (TauCeti.tensorPow ω k).obj).symm ≪≫
        tensorIso ((SheafOfModules.isInvertible Z).ι.mapIso
          (trivZ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z))
          (pullbackPowUnitIso pZ trivZ k) ≪≫
        λ_ (𝟙_ Z.Modules) := by
  ext1
  let f₁ : (Scheme.Modules.pullback pZ).obj ω.obj ⟶ 𝟙_ Z.Modules :=
    ((SheafOfModules.isInvertible Z).ι.mapIso
      (trivZ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)).hom
  let f₂ := (pullbackTensorPowObjIso pZ ω k).hom
  let f₃ := (tensorPowUnitObjIso ((InvertibleSheaf.pullback pZ).obj ω)
    ((SheafOfModules.isInvertible Z).ι.mapIso
      (trivZ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)) k).hom
  dsimp only [pullbackPowUnitIso, pullbackTensorPowObjIso, tensorPowUnitObjIso, Iso.trans_hom,
    Functor.mapIso_hom]
  simp only [eqToIso.hom, eqToHom_refl, Category.comp_id, Category.assoc]
  change (Scheme.Modules.pullback pZ).map (𝟙 (ω.obj ⊗ (TauCeti.tensorPow ω k).obj)) ≫
      (Functor.Monoidal.μIso (Scheme.Modules.pullback pZ) ω.obj (TauCeti.tensorPow ω k).obj).inv ≫
      (𝟙 ((Scheme.Modules.pullback pZ).obj ω.obj) ⊗ₘ f₂) ≫ (f₁ ⊗ₘ f₃) ≫ (λ_ (𝟙_ Z.Modules)).hom =
    (Functor.Monoidal.μIso (Scheme.Modules.pullback pZ) ω.obj (TauCeti.tensorPow ω k).obj).inv ≫
      (f₁ ⊗ₘ (f₂ ≫ f₃)) ≫ (λ_ (𝟙_ Z.Modules)).hom
  rw [CategoryTheory.Functor.map_id, Category.id_comp, tensorHom_comp_tensorHom_assoc,
    Category.id_comp]

/-- Weight-1 `formalCuspCocycleEnd` equals `baseCocycleEnd` on `lin`. -/
lemma formalCuspCocycleEnd_one_wt
    {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂ =
      baseCocycleEnd lin g ι₁ ι₂ τ hτ
        ((SheafOfModules.isInvertible Z₁).ι.mapIso (triv₁ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₁))
        ((SheafOfModules.isInvertible Z₂).ι.mapIso (triv₂ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₂)) := by
  let t₁ : (Scheme.Modules.pullback ι₁).obj ω.obj ≅ 𝟙_ Z₁.Modules :=
    (SheafOfModules.isInvertible Z₁).ι.mapIso (triv₁ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₁)
  let t₂ : (Scheme.Modules.pullback ι₂).obj ω.obj ≅ 𝟙_ Z₂.Modules :=
    (SheafOfModules.isInvertible Z₂).ι.mapIso (triv₂ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₂)
  rw [formalCuspCocycleEnd_eq_base, pullbackPowUnitIso_succ, pullbackPowUnitIso_succ,
    pullbackPowUnitIso_zero, pullbackPowUnitIso_zero]
  exact (baseCocycleEnd_tensor lin (SheafLinearization.unit σU) g ι₁ ι₂ τ hτ
    t₁ (Scheme.Modules.pullbackObjUnitIso ι₁) t₂ (Scheme.Modules.pullbackObjUnitIso ι₂)).trans
    (by rw [baseCocycleEnd_unit, Category.comp_id])

/-- **Weight-`k` cocycle = `(weight-1 cocycle)^k`.** -/
theorem evalUnitEndTop_formalCuspCocycleEnd_pow
    {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g : G)
    {Z₁ Z₂ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (τ : Z₁ ⟶ Z₂)
    (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂) :
    evalUnitEndTop (formalCuspCocycleEnd lin k g ι₁ ι₂ τ hτ triv₁ triv₂) =
      (evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂)) ^ k := by
  rw [formalCuspCocycleEnd_one_wt]
  induction k with
  | zero =>
    rw [formalCuspCocycleEnd_eq_base, pullbackPowUnitIso_zero, pullbackPowUnitIso_zero, pow_zero]
    exact congrArg evalUnitEndTop (baseCocycleEnd_unit g ι₁ ι₂ τ hτ)
  | succ m ih =>
    let t₁ : (Scheme.Modules.pullback ι₁).obj ω.obj ≅ 𝟙_ Z₁.Modules :=
      (SheafOfModules.isInvertible Z₁).ι.mapIso (triv₁ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₁)
    let t₂ : (Scheme.Modules.pullback ι₂).obj ω.obj ≅ 𝟙_ Z₂.Modules :=
      (SheafOfModules.isInvertible Z₂).ι.mapIso (triv₂ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z₂)
    rw [formalCuspCocycleEnd_eq_base, pullbackPowUnitIso_succ, pullbackPowUnitIso_succ]
    refine (congrArg evalUnitEndTop (baseCocycleEnd_tensor lin (lin.tensorPow m) g ι₁ ι₂ τ hτ
      t₁ (pullbackPowUnitIso ι₁ triv₁ m) t₂ (pullbackPowUnitIso ι₂ triv₂ m))).trans ?_
    rw [evalUnitEndTop_comp, ← formalCuspCocycleEnd_eq_base, ih, pow_succ']

/-- If `c^k = u^k` and `c^(k+1) = u^(k+1)` for a unit `u`, then `c = u`. -/
lemma eq_of_consec_pow_eq {R : Type*} [CommRing R] {c : R} (u : Rˣ) (k : ℕ)
    (hk : c ^ k = (u : R) ^ k) (hk1 : c ^ (k + 1) = (u : R) ^ (k + 1)) :
    c = (u : R) := by
  rw [pow_succ, pow_succ, hk] at hk1
  have hu : IsUnit ((u : R) ^ k) := u.isUnit.pow k
  exact hu.mul_left_cancel hk1

end BaseCocyclePow

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
