module

public import Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle.CocycleAlgebra
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Group
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# 1-Cocycle Law and Orbit-Step Trivialization Transport

1. `baseCocycleEnd_mul` and `evalUnitEndTop_formalCuspCocycleEnd_mul`: 1-cocycle law in `g`.
2. `isIso_lin_β`, `trivialUnitSmulIso`, `transportTriv`, and `evalUnitEndTop_transportTriv`.
3. `evalUnitEndTop_formalCuspCocycleEnd_step_conj`: reduces the weight-1 cocycle of `g` between
   transported trivializations `(ι₁, triv₁)` and `(ι₂, triv₂)` (for `s₁⁻¹ * g = g_s * s₂⁻¹`) to
   the stabilizer cocycle of `g_s` at `(ι₀, triv₀)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory MonoidalCategory
  TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

namespace Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle

section CocycleMul

private lemma pb_congr_right
    (pb : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → Y.Modules ⥤ X.Modules)
    (pbComp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), pb g ⋙ pb f ≅ pb (f ≫ g))
    {X Y Z : Scheme.{0}} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z} (hg : g₁ = g₂) (M : Z.Modules) :
    (pbComp f g₁).inv.app M ≫ (pb f).map (eqToHom (congrArg (fun k ↦ (pb k).obj M) hg)) =
      eqToHom (congrArg (fun k ↦ (pb k).obj M) (congrArg (f ≫ ·) hg)) ≫
        (pbComp f g₂).inv.app M := by subst hg; simp

private lemma pb_congr_left
    (pb : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → Y.Modules ⥤ X.Modules)
    (pbComp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), pb g ⋙ pb f ≅ pb (f ≫ g))
    {X Y Z : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (hf : f₁ = f₂) (g : Y ⟶ Z) (M : Z.Modules) :
    (pbComp f₁ g).inv.app M ≫ eqToHom (congrArg (fun k ↦ (pb k).obj ((pb g).obj M)) hf) =
      eqToHom (congrArg (fun k ↦ (pb k).obj M) (congrArg (· ≫ g) hf)) ≫
        (pbComp f₂ g).inv.app M := by subst hf; simp

private lemma pullbackCongr_hom_app_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (M : Y.Modules) :
    (pullbackCongr h).hom.app M = eqToHom (congrArg (fun k ↦ (pullback k).obj M) h) := by
  subst h; simp [pullbackCongr]

private lemma pullbackCongr_trans_app {X Y : Scheme.{0}} {f g h : X ⟶ Y}
    (h₁ : f = g) (h₂ : g = h) (M : Y.Modules) :
    (pullbackCongr h₁).hom.app M ≫ (pullbackCongr h₂).hom.app M =
      (pullbackCongr (h₁.trans h₂)).hom.app M := by
  subst h₁ h₂; simp [pullbackCongr]

private lemma pb_mul_mid
    (pb : ∀ {X Y : Scheme.{0}}, (X ⟶ Y) → Y.Modules ⥤ X.Modules)
    (pbComp : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z), pb g ⋙ pb f ≅ pb (f ≫ g))
    (ha_hom : ∀ {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules),
      (pbComp f g).inv.app ((pb h).obj M) ≫ (pb f).map ((pbComp g h).hom.app M) =
        (pbComp (f ≫ g) h).hom.app M ≫
          eqToHom (congrArg (fun k ↦ (pb k).obj M) (Category.assoc f g h)) ≫
          (pbComp f (g ≫ h)).inv.app M)
    (ha_inv : ∀ {X Y Z W : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) (M : W.Modules),
      (pbComp f (g ≫ h)).inv.app M ≫ (pb f).map ((pbComp g h).inv.app M) =
        eqToHom (congrArg (fun k ↦ (pb k).obj M) (Category.assoc f g h).symm) ≫
          (pbComp (f ≫ g) h).inv.app M ≫ (pbComp f g).inv.app ((pb h).obj M))
    {U' Z₁ Z₂ Z₃ : Scheme.{0}} (ℳ : U'.Modules)
    (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (ι₃ : Z₃ ⟶ U') (τ₁ : Z₁ ⟶ Z₂) (τ₂ : Z₂ ⟶ Z₃)
    (a₁ a₂ a₁₂ : U' ⟶ U') (ha : a₁₂ = a₁ ≫ a₂)
    (hτ₁ : τ₁ ≫ ι₂ = ι₁ ≫ a₁) (hτ₂ : τ₂ ≫ ι₃ = ι₂ ≫ a₂) (hτ₁₂ : (τ₁ ≫ τ₂) ≫ ι₃ = ι₁ ≫ a₁₂) :
    (pbComp (τ₁ ≫ τ₂) ι₃).hom.app ℳ ≫ eqToHom (congrArg (fun k ↦ (pb k).obj ℳ) hτ₁₂) ≫
      (pbComp ι₁ a₁₂).inv.app ℳ ≫ (pb ι₁).map (eqToHom (congrArg (fun k ↦ (pb k).obj ℳ) ha)) ≫
      (pb ι₁).map ((pbComp a₁ a₂).inv.app ℳ) =
    (pbComp τ₁ τ₂).inv.app ((pb ι₃).obj ℳ) ≫
      (pb τ₁).map ((pbComp τ₂ ι₃).hom.app ℳ) ≫
      (pb τ₁).map (eqToHom (congrArg (fun k ↦ (pb k).obj ℳ) hτ₂)) ≫
      (pb τ₁).map ((pbComp ι₂ a₂).inv.app ℳ) ≫
      (pbComp τ₁ ι₂).hom.app ((pb a₂).obj ℳ) ≫
      eqToHom (congrArg (fun k ↦ (pb k).obj ((pb a₂).obj ℳ)) hτ₁) ≫
      (pbComp ι₁ a₁).inv.app ((pb a₂).obj ℳ) := by
  have hmid_r : (pbComp τ₁ (ι₂ ≫ a₂)).inv.app ℳ ≫
      (pb τ₁).map ((pbComp ι₂ a₂).inv.app ℳ) ≫
      (pbComp τ₁ ι₂).hom.app ((pb a₂).obj ℳ) =
      eqToHom (congrArg (fun k ↦ (pb k).obj ℳ) (Category.assoc τ₁ ι₂ a₂).symm) ≫
        (pbComp (τ₁ ≫ ι₂) a₂).inv.app ℳ := by
    rw [reassoc_of% (ha_inv τ₁ ι₂ a₂ ℳ), Iso.inv_hom_id_app, Category.comp_id]
  rw [reassoc_of% (pb_congr_right pb pbComp ι₁ ha ℳ), ha_inv ι₁ a₁ a₂ ℳ,
    reassoc_of% (ha_hom τ₁ τ₂ ι₃ ℳ), reassoc_of% (pb_congr_right pb pbComp τ₁ hτ₂ ℳ),
    reassoc_of% hmid_r, reassoc_of% (pb_congr_left pb pbComp hτ₁ a₂ ℳ)]
  simp only [eqToHom_trans_assoc]

/-- **1-cocycle multiplication law** for `baseCocycleEnd`. -/
theorem baseCocycleEnd_mul {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ : U'.Modules} (lin : SheafLinearization σU ℳ) (g₁ g₂ : G)
    {Z₁ Z₂ Z₃ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (ι₃ : Z₃ ⟶ U')
    (τ₁ : Z₁ ⟶ Z₂) (τ₂ : Z₂ ⟶ Z₃)
    (hτ₁ : τ₁ ≫ ι₂ = ι₁ ≫ (σU g₁⁻¹).asIso.hom)
    (hτ₂ : τ₂ ≫ ι₃ = ι₂ ≫ (σU g₂⁻¹).asIso.hom)
    (hτ₁₂ : (τ₁ ≫ τ₂) ≫ ι₃ = ι₁ ≫ (σU (g₁ * g₂)⁻¹).asIso.hom)
    (t₁ : (Scheme.Modules.pullback ι₁).obj ℳ ≅ 𝟙_ Z₁.Modules)
    (t₂ : (Scheme.Modules.pullback ι₂).obj ℳ ≅ 𝟙_ Z₂.Modules)
    (t₃ : (Scheme.Modules.pullback ι₃).obj ℳ ≅ 𝟙_ Z₃.Modules) :
    baseCocycleEnd lin (g₁ * g₂) ι₁ ι₃ (τ₁ ≫ τ₂) hτ₁₂ t₁ t₃ =
      ((Scheme.Modules.pullbackObjUnitIso τ₁).inv ≫
        (Scheme.Modules.pullback τ₁).map (baseCocycleEnd lin g₂ ι₂ ι₃ τ₂ hτ₂ t₂ t₃) ≫
        (Scheme.Modules.pullbackObjUnitIso τ₁).hom) ≫
      baseCocycleEnd lin g₁ ι₁ ι₂ τ₁ hτ₁ t₁ t₂ := by
  have hunit : (pullbackObjUnitIso (τ₁ ≫ τ₂)).inv =
      (pullbackObjUnitIso τ₁).inv ≫ (pullback τ₁).map (pullbackObjUnitIso τ₂).inv ≫
        (pullbackComp τ₁ τ₂).hom.app (𝟙_ Z₃.Modules) := by
    apply (cancel_mono (pullbackObjUnitIso (τ₁ ≫ τ₂)).hom).mp
    rw [Iso.inv_hom_id, ← pullbackObjUnitIso_comp τ₁ τ₂, Category.assoc, Category.assoc,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have hmid := pb_mul_mid (@pullback) (@pullbackComp)
    (@pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app)
    (@pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app)
    ℳ ι₁ ι₂ ι₃ τ₁ τ₂ (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom (σU (g₁ * g₂)⁻¹).asIso.hom
    (aut_inv_mul_hom σU g₁ g₂) hτ₁ hτ₂ hτ₁₂
  rw [← pullbackCongr_hom_app_eq hτ₁₂, ← pullbackCongr_hom_app_eq (aut_inv_mul_hom σU g₁ g₂),
    ← pullbackCongr_hom_app_eq hτ₂, ← pullbackCongr_hom_app_eq hτ₁] at hmid
  dsimp only [baseCocycleEnd]
  rw [lin.hβ_mul g₁ g₂, hunit]
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  have hnat_t3 := ((pullbackComp τ₁ τ₂).hom.naturality t₃.inv).symm
  have hnat_b2 := ((pullbackComp τ₁ ι₂).hom.naturality (lin.β g₂)).symm
  have hnat_c := ((pullbackCongr hτ₁).hom.naturality (lin.β g₂)).symm
  have hnat_i := ((pullbackComp ι₁ (σU g₁⁻¹).asIso.hom).inv.naturality (lin.β g₂)).symm
  dsimp only [Functor.comp_map] at hnat_t3 hnat_b2 hnat_i
  rw [reassoc_of% hnat_t3, reassoc_of% hmid, Iso.hom_inv_id_app_assoc,
    reassoc_of% hnat_i, reassoc_of% hnat_c, reassoc_of% hnat_b2,
    ← Functor.map_comp_assoc (pullback τ₁) t₂.hom t₂.inv,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

lemma evalUnitEndTop_baseCocycleEnd_mul
    {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ : U'.Modules} (lin : SheafLinearization σU ℳ) (g₁ g₂ : G)
    {Z₁ Z₂ Z₃ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (ι₃ : Z₃ ⟶ U')
    (τ₁ : Z₁ ⟶ Z₂) (τ₂ : Z₂ ⟶ Z₃)
    (hτ₁ : τ₁ ≫ ι₂ = ι₁ ≫ (σU g₁⁻¹).asIso.hom)
    (hτ₂ : τ₂ ≫ ι₃ = ι₂ ≫ (σU g₂⁻¹).asIso.hom)
    (hτ₁₂ : (τ₁ ≫ τ₂) ≫ ι₃ = ι₁ ≫ (σU (g₁ * g₂)⁻¹).asIso.hom)
    (t₁ : (Scheme.Modules.pullback ι₁).obj ℳ ≅ 𝟙_ Z₁.Modules)
    (t₂ : (Scheme.Modules.pullback ι₂).obj ℳ ≅ 𝟙_ Z₂.Modules)
    (t₃ : (Scheme.Modules.pullback ι₃).obj ℳ ≅ 𝟙_ Z₃.Modules) :
    evalUnitEndTop (baseCocycleEnd lin (g₁ * g₂) ι₁ ι₃ (τ₁ ≫ τ₂) hτ₁₂ t₁ t₃) =
      τ₁.appTop (evalUnitEndTop (baseCocycleEnd lin g₂ ι₂ ι₃ τ₂ hτ₂ t₂ t₃)) *
        evalUnitEndTop (baseCocycleEnd lin g₁ ι₁ ι₂ τ₁ hτ₁ t₁ t₂) := by
  rw [baseCocycleEnd_mul lin g₁ g₂ ι₁ ι₂ ι₃ τ₁ τ₂ hτ₁ hτ₂ hτ₁₂ t₁ t₂ t₃,
    evalUnitEndTop_comp, evalUnitEndTop_pullback_conj]

theorem evalUnitEndTop_formalCuspCocycleEnd_mul
    {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (k : ℕ) (g₁ g₂ : G)
    {Z₁ Z₂ Z₃ : Scheme.{0}} (ι₁ : Z₁ ⟶ U') (ι₂ : Z₂ ⟶ U') (ι₃ : Z₃ ⟶ U')
    (τ₁ : Z₁ ⟶ Z₂) (τ₂ : Z₂ ⟶ Z₃)
    (hτ₁ : τ₁ ≫ ι₂ = ι₁ ≫ (σU g₁⁻¹).asIso.hom)
    (hτ₂ : τ₂ ≫ ι₃ = ι₂ ≫ (σU g₂⁻¹).asIso.hom)
    (hτ₁₂ : (τ₁ ≫ τ₂) ≫ ι₃ = ι₁ ≫ (σU (g₁ * g₂)⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z₁)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z₂)
    (triv₃ : (InvertibleSheaf.pullback ι₃).obj ω ≅ InvertibleSheaf.trivial Z₃) :
    evalUnitEndTop (formalCuspCocycleEnd lin k (g₁ * g₂) ι₁ ι₃ (τ₁ ≫ τ₂) hτ₁₂ triv₁ triv₃) =
      τ₁.appTop (evalUnitEndTop (formalCuspCocycleEnd lin k g₂ ι₂ ι₃ τ₂ hτ₂ triv₂ triv₃)) *
        evalUnitEndTop (formalCuspCocycleEnd lin k g₁ ι₁ ι₂ τ₁ hτ₁ triv₁ triv₂) := by
  rw [formalCuspCocycleEnd_eq_base, formalCuspCocycleEnd_eq_base, formalCuspCocycleEnd_eq_base]
  exact evalUnitEndTop_baseCocycleEnd_mul (lin.tensorPow k) g₁ g₂ ι₁ ι₂ ι₃ τ₁ τ₂ hτ₁ hτ₂ hτ₁₂
    (pullbackPowUnitIso ι₁ triv₁ k) (pullbackPowUnitIso ι₂ triv₂ k) (pullbackPowUnitIso ι₃ triv₃ k)

end CocycleMul

section TransportTriv

/-- Every `lin.β g` in a `SheafLinearization` is an isomorphism. -/
lemma isIso_lin_β {U' : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ℳ : U'.Modules} (lin : SheafLinearization σU ℳ) (g : G) :
    IsIso (lin.β g) := by
  have h1 : IsIso (lin.β 1) := by rw [lin.hβ_one]; infer_instance
  have hmul1 : IsIso (lin.β (g * g⁻¹)) := by rwa [mul_inv_cancel]
  rw [lin.hβ_mul g g⁻¹] at hmul1
  let B₁ := (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g g⁻¹)).hom.app ℳ ≫
    (Scheme.Modules.pullbackComp (σU g⁻¹).asIso.hom (σU g⁻¹⁻¹).asIso.hom).inv.app ℳ ≫
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (lin.β g⁻¹)
  have hB₁ : IsIso (B₁ ≫ lin.β g) := by simpa only [B₁, Category.assoc] using hmul1
  have hse : SplitEpi (lin.β g) := ⟨inv (B₁ ≫ lin.β g) ≫ B₁, by
    rw [Category.assoc, IsIso.inv_hom_id]⟩
  have hmul2 : IsIso (lin.β (g⁻¹ * g)) := by rwa [inv_mul_cancel]
  rw [lin.hβ_mul g⁻¹ g] at hmul2
  let A := (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g⁻¹ g)).hom.app ℳ ≫
    (Scheme.Modules.pullbackComp (σU g⁻¹⁻¹).asIso.hom (σU g⁻¹).asIso.hom).inv.app ℳ
  let M := (Scheme.Modules.pullback (σU g⁻¹⁻¹).asIso.hom).map (lin.β g) ≫ lin.β g⁻¹
  have hAM : IsIso (A ≫ M) := by simpa only [A, M, Category.assoc] using hmul2
  have hM : IsIso M := by
    have : M = inv A ≫ (A ≫ M) := by rw [IsIso.inv_hom_id_assoc]
    rw [this]; infer_instance
  let f_pb := (Scheme.Modules.pullback (σU g⁻¹⁻¹).asIso.hom).map (lin.β g)
  have hsm_pb : f_pb ≫ (lin.β g⁻¹ ≫ inv M) = 𝟙 _ := by
    rw [← Category.assoc]; exact IsIso.hom_inv_id M
  have hse_pb : (Scheme.Modules.pullback _).map hse.section_ ≫ f_pb = 𝟙 _ := by
    rw [← Functor.map_comp, hse.id, CategoryTheory.Functor.map_id]
  have hinv_eq : (Scheme.Modules.pullback _).map hse.section_ = lin.β g⁻¹ ≫ inv M := by
    calc (Scheme.Modules.pullback _).map hse.section_
        = (Scheme.Modules.pullback _).map hse.section_ ≫ (f_pb ≫ (lin.β g⁻¹ ≫ inv M)) := by
            rw [hsm_pb, Category.comp_id]
      _ = ((Scheme.Modules.pullback _).map hse.section_ ≫ f_pb) ≫ (lin.β g⁻¹ ≫ inv M) :=
            (Category.assoc _ _ _).symm
      _ = lin.β g⁻¹ ≫ inv M := by rw [hse_pb, Category.id_comp]
  have : IsIso f_pb := ⟨⟨lin.β g⁻¹ ≫ inv M, hsm_pb, by rwa [← hinv_eq]⟩⟩
  exact isIso_of_reflects_iso (lin.β g) (Scheme.Modules.pullback (σU g⁻¹⁻¹).asIso.hom)

/-- Unit-scaling automorphism of `InvertibleSheaf.trivial Z` by `u : Γ(Z, ⊤)ˣ`. -/
def trivialUnitSmulIso {Z : Scheme.{0}} (u : Γ(Z, ⊤)ˣ) :
    InvertibleSheaf.trivial Z ≅ InvertibleSheaf.trivial Z :=
  let e : 𝟙_ (InvertibleSheaf Z) ≅ 𝟙_ (InvertibleSheaf Z) :=
    { hom := ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (u : Γ(Z, ⊤)))
      inv := ObjectProperty.homMk
        ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)))
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        change (𝟙_ Z.Modules).globalSectionsSmul _ ≫ (𝟙_ Z.Modules).globalSectionsSmul _ = 𝟙 _
        rw [← Scheme.Modules.globalSectionsSmul_mul, Units.inv_mul,
          Scheme.Modules.globalSectionsSmul_one]
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        change (𝟙_ Z.Modules).globalSectionsSmul _ ≫ (𝟙_ Z.Modules).globalSectionsSmul _ = 𝟙 _
        rw [← Scheme.Modules.globalSectionsSmul_mul, Units.mul_inv,
          Scheme.Modules.globalSectionsSmul_one] }
  InvertibleSheaf.trivialIsoTensorUnit Z ≪≫ e ≪≫ (InvertibleSheaf.trivialIsoTensorUnit Z).symm

/-- Transports `triv₁ : ι₁^* ω ≅ trivial Z` to `ι₂^* ω ≅ trivial Z` along `ι₂ = ι₁ ≫ σU s⁻¹`,
twisted by `u : Γ(Z, ⊤)ˣ` so that the weight-1 cocycle at `s` evaluates to `(u : Γ(Z, ⊤))`. -/
def transportTriv {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (s : G)
    (ι₁ ι₂ : Z ⟶ U') (hι : ι₂ = ι₁ ≫ (σU s⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    (u : Γ(Z, ⊤)ˣ) :
    (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z :=
  haveI : IsIso (lin.β s) := isIso_lin_β lin s
  let β_iso : (InvertibleSheaf.pullback (σU s⁻¹).asIso.hom).obj ω ≅ ω :=
    (SheafOfModules.isInvertible U').ι.preimageIso
      (eqToIso (InvertibleSheaf.pullback_obj_obj _ ω) ≪≫ asIso (lin.β s))
  eqToIso (congrArg (fun f ↦ (InvertibleSheaf.pullback f).obj ω) hι) ≪≫
    (InvertibleSheaf.pullbackComp ι₁ (σU s⁻¹).asIso.hom).symm.app ω ≪≫
    (InvertibleSheaf.pullback ι₁).mapIso β_iso ≪≫
    triv₁ ≪≫
    trivialUnitSmulIso u⁻¹

theorem evalUnitEndTop_transportTriv {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj) (s : G)
    (ι₁ ι₂ : Z ⟶ U') (hι : ι₂ = ι₁ ≫ (σU s⁻¹).asIso.hom)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    (u : Γ(Z, ⊤)ˣ) :
    evalUnitEndTop (formalCuspCocycleEnd lin 1 s ι₁ ι₂ (𝟙 Z)
      ((Category.id_comp ι₂).trans hι) triv₁ (transportTriv lin s ι₁ ι₂ hι triv₁ u)) =
    (u : Γ(Z, ⊤)) := by
  rw [formalCuspCocycleEnd_one_wt]
  let t₁ : (Scheme.Modules.pullback ι₁).obj ω.obj ≅ 𝟙_ Z.Modules :=
    (SheafOfModules.isInvertible Z).ι.mapIso (triv₁ ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
  let t₂ : (Scheme.Modules.pullback ι₂).obj ω.obj ≅ 𝟙_ Z.Modules :=
    (SheafOfModules.isInvertible Z).ι.mapIso
      (transportTriv lin s ι₁ ι₂ hι triv₁ u ≪≫ InvertibleSheaf.trivialIsoTensorUnit Z)
  have hcomp_id : (Scheme.Modules.pullbackComp (𝟙 Z) ι₂).hom.app ω.obj =
      (Scheme.Modules.pullbackId Z).hom.app ((Scheme.Modules.pullback ι₂).obj ω.obj) ≫
        (Scheme.Modules.pullbackCongr (Category.id_comp ι₂).symm).hom.app ω.obj := by
    apply (cancel_epi ((Scheme.Modules.pullbackComp (𝟙 Z) ι₂).inv.app ω.obj)).mp
    rw [Iso.inv_hom_id_app,
      reassoc_of% (Scheme.Modules.pseudofunctor_right_unitality_app ι₂ ω.obj)]
    simp only [Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans, eqToHom_refl]
  have h1 : (Scheme.Modules.pullback (𝟙 Z)).map t₂.inv ≫
      (Scheme.Modules.pullbackComp (𝟙 Z) ι₂).hom.app ω.obj =
      (Scheme.Modules.pullbackId Z).hom.app (𝟙_ Z.Modules) ≫ t₂.inv ≫
        (Scheme.Modules.pullbackCongr (Category.id_comp ι₂).symm).hom.app ω.obj := by
    rw [hcomp_id, reassoc_of% ((Scheme.Modules.pullbackId Z).hom.naturality t₂.inv).symm]
  have hid : (Scheme.Modules.pullbackObjUnitIso (𝟙 Z)).inv ≫
      (Scheme.Modules.pullbackId Z).hom.app (𝟙_ Z.Modules) = 𝟙 _ := by
    rw [← Scheme.Modules.pullbackObjUnitIso_id, Iso.inv_hom_id]
  have hinv_eq :
      t₂.inv ≫ (Scheme.Modules.pullbackCongr hι).hom.app ω.obj ≫
        (Scheme.Modules.pullbackComp ι₁ (σU s⁻¹).asIso.hom).inv.app ω.obj ≫
        (Scheme.Modules.pullback ι₁).map (lin.β s) ≫ t₁.hom =
      (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (u : Γ(Z, ⊤)) := by
    subst hι
    have : IsIso (lin.β s) := isIso_lin_β lin s
    have h_inv_eq : ((InvertibleSheaf.pullbackComp ι₁ (σU s⁻¹).asIso.hom).inv.app ω).hom =
        (Scheme.Modules.pullbackComp ι₁ (σU s⁻¹).asIso.hom).inv.app ω.obj := by
      rw [InvertibleSheaf.pullbackComp_inv_app_hom]
      exact (Category.id_comp _).trans (Category.comp_id _)
    have h_map_eq : ∀ {L₁ L₂ : InvertibleSheaf U'} (φ : L₁ ⟶ L₂),
        ((InvertibleSheaf.pullback ι₁).map φ).hom = (Scheme.Modules.pullback ι₁).map φ.hom :=
      fun φ ↦ by
        rw [InvertibleSheaf.pullback_map]
        exact (Category.id_comp _).trans (Category.comp_id _)
    let β_iso : (InvertibleSheaf.pullback (σU s⁻¹).asIso.hom).obj ω ≅ ω :=
      (SheafOfModules.isInvertible U').ι.preimageIso
        (eqToIso (InvertibleSheaf.pullback_obj_obj _ ω) ≪≫ asIso (lin.β s))
    have hβ_hom : β_iso.hom.hom = lin.β s := by
      change ((SheafOfModules.isInvertible U').ι.map β_iso.hom) = lin.β s
      rw [Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, eqToIso.hom, asIso_hom]
      exact Category.id_comp _
    have ht₂_inv : (Scheme.Modules.pullbackComp ι₁ (σU s⁻¹).asIso.hom).inv.app ω.obj ≫
        (Scheme.Modules.pullback ι₁).map (lin.β s) ≫ t₁.hom ≫
        (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) = t₂.hom := by
      have hstep : t₂.hom = ((InvertibleSheaf.pullbackComp ι₁ (σU s⁻¹).asIso.hom).inv.app ω ≫
          (InvertibleSheaf.pullback ι₁).map β_iso.hom ≫
          triv₁.hom ≫ (InvertibleSheaf.trivialIsoTensorUnit Z).hom ≫
          (ObjectProperty.homMk ((𝟙_ Z.Modules : Z.Modules).globalSectionsSmul
            ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤))) :
            𝟙_ (InvertibleSheaf Z) ⟶ 𝟙_ (InvertibleSheaf Z))).hom := by
        dsimp only [t₂, transportTriv, trivialUnitSmulIso, Functor.mapIso_hom, ObjectProperty.ι_map,
          Iso.trans_hom, eqToIso.hom, eqToHom_refl, Iso.app_hom, Iso.symm_hom]
        exact congrArg InducedCategory.Hom.hom
          (by dsimp only [β_iso]; simp only [Category.id_comp, Category.assoc, Iso.inv_hom_id,
            Category.comp_id])
      rw [hstep]
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        h_inv_eq, h_map_eq, hβ_hom]
      exact congrArg (fun x ↦ _ ≫ _ ≫ x) (Category.assoc _ _ _)
    have hsm : (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul ((u⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) ≫
        (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (u : Γ(Z, ⊤)) = 𝟙 _ := by
      rw [← Scheme.Modules.globalSectionsSmul_mul, Units.mul_inv,
        Scheme.Modules.globalSectionsSmul_one]
    have hc : (Scheme.Modules.pullbackCongr (rfl : ι₁ ≫ (σU s⁻¹).asIso.hom = _)).hom.app ω.obj =
        𝟙 _ := by simp [Scheme.Modules.pullbackCongr]
    apply (cancel_epi t₂.hom).mp
    rw [Iso.hom_inv_id_assoc, hc, Category.id_comp, ← ht₂_inv, Category.assoc, Category.assoc,
      Category.assoc, hsm, Category.comp_id]
  have hbase : baseCocycleEnd lin s ι₁ ι₂ (𝟙 Z) ((Category.id_comp ι₂).trans hι) t₁ t₂ =
      (𝟙_ Z.Modules : Z.Modules).globalSectionsSmul (u : Γ(Z, ⊤)) := by
    dsimp only [baseCocycleEnd]
    rw [reassoc_of% h1, reassoc_of% hid, reassoc_of% (pullbackCongr_trans_app _ _ _)]
    exact hinv_eq
  exact (congrArg evalUnitEndTop hbase).trans (evalUnitEndTop_globalSectionsSmul (u : Γ(Z, ⊤)))

/-- **Orbit-step conjugation formula for weight-1 cocycles:** given `ι₁ = ι₀ ≫ σU s₁`,
`ι₂ = ι₀ ≫ σU s₂`, `triv₁ = transportTriv lin s₁⁻¹ ... u₁`, `triv₂ = transportTriv lin s₂⁻¹ ... u₂`,
and `g_s = s₁⁻¹ * g * s₂`, expresses the cocycle of `g` from `ι₁` to `ι₂` in terms of the
stabilizer cocycle of `g_s` at `ι₀`. -/
theorem evalUnitEndTop_formalCuspCocycleEnd_step_conj
    {U' Z : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U'}
    {ω : InvertibleSheaf U'} (lin : SheafLinearization σU ω.obj)
    (s₁ s₂ g : G) (ι₀ ι₁ ι₂ : Z ⟶ U')
    (hι₁ : ι₁ = ι₀ ≫ (σU s₁⁻¹⁻¹).asIso.hom)
    (hι₂ : ι₂ = ι₀ ≫ (σU s₂⁻¹⁻¹).asIso.hom)
    (τ : Z ⟶ Z) (hτ : τ ≫ ι₂ = ι₁ ≫ (σU g⁻¹).asIso.hom)
    (hτ_s : τ ≫ ι₀ = ι₀ ≫ (σU (s₁⁻¹ * g * s₂)⁻¹).asIso.hom)
    (triv₀ : (InvertibleSheaf.pullback ι₀).obj ω ≅ InvertibleSheaf.trivial Z)
    (triv₁ : (InvertibleSheaf.pullback ι₁).obj ω ≅ InvertibleSheaf.trivial Z)
    (triv₂ : (InvertibleSheaf.pullback ι₂).obj ω ≅ InvertibleSheaf.trivial Z)
    (u₁ u₂ : Γ(Z, ⊤)ˣ)
    (hc₁ : evalUnitEndTop (formalCuspCocycleEnd lin 1 s₁⁻¹ ι₀ ι₁ (𝟙 Z)
      ((Category.id_comp ι₁).trans hι₁) triv₀ triv₁) = (u₁ : Γ(Z, ⊤)))
    (hc₂ : evalUnitEndTop (formalCuspCocycleEnd lin 1 s₂⁻¹ ι₀ ι₂ (𝟙 Z)
      ((Category.id_comp ι₂).trans hι₂) triv₀ triv₂) = (u₂ : Γ(Z, ⊤))) :
    evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂) =
      ((u₁⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) *
        evalUnitEndTop (formalCuspCocycleEnd lin 1 (s₁⁻¹ * g * s₂) ι₀ ι₀ τ hτ_s triv₀ triv₀) *
        τ.appTop (u₂ : Γ(Z, ⊤)) := by
  let g_s := s₁⁻¹ * g * s₂
  have hg_eq : s₁⁻¹ * g = g_s * s₂⁻¹ := by dsimp only [g_s]; group
  have hτL : (𝟙 Z ≫ τ) ≫ ι₂ = ι₀ ≫ (σU (s₁⁻¹ * g)⁻¹).asIso.hom := by
    rw [Category.id_comp, hτ, hι₁, Category.assoc, aut_inv_mul_hom]
  have hτR : (τ ≫ 𝟙 Z) ≫ ι₂ = ι₀ ≫ (σU (g_s * s₂⁻¹)⁻¹).asIso.hom := by
    rw [Category.comp_id, hι₂, ← Category.assoc, hτ_s, Category.assoc,
      aut_inv_mul_hom σU g_s s₂⁻¹]
  have hL := evalUnitEndTop_formalCuspCocycleEnd_mul lin 1 s₁⁻¹ g ι₀ ι₁ ι₂ (𝟙 Z) τ
    ((Category.id_comp ι₁).trans hι₁) hτ hτL triv₀ triv₁ triv₂
  have hR := evalUnitEndTop_formalCuspCocycleEnd_mul lin 1 g_s s₂⁻¹ ι₀ ι₀ ι₂ τ (𝟙 Z)
    hτ_s ((Category.id_comp ι₂).trans hι₂) hτR triv₀ triv₀ triv₂
  have hLR : formalCuspCocycleEnd lin 1 (s₁⁻¹ * g) ι₀ ι₂ (𝟙 Z ≫ τ) hτL triv₀ triv₂ =
      formalCuspCocycleEnd lin 1 (g_s * s₂⁻¹) ι₀ ι₂ (τ ≫ 𝟙 Z) hτR triv₀ triv₂ := by
    rw [formalCuspCocycleEnd_eq_base, formalCuspCocycleEnd_eq_base]
    exact baseCocycleEnd_congr (lin.tensorPow 1) hg_eq ι₀ ι₂
      ((Category.id_comp τ).trans (Category.comp_id τ).symm) hτL hτR _ _
  have heq : evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂) *
      (u₁ : Γ(Z, ⊤)) =
      τ.appTop (u₂ : Γ(Z, ⊤)) *
        evalUnitEndTop (formalCuspCocycleEnd lin 1 g_s ι₀ ι₀ τ hτ_s triv₀ triv₀) := by
    have h0 := hL.symm.trans ((congrArg evalUnitEndTop hLR).trans hR)
    simpa only [Scheme.Hom.appTop, Scheme.Hom.id_app, CommRingCat.id_apply, hc₁, hc₂] using h0
  calc evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂)
      = ((u₁⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) *
          (evalUnitEndTop (formalCuspCocycleEnd lin 1 g ι₁ ι₂ τ hτ triv₁ triv₂) *
            (u₁ : Γ(Z, ⊤))) := by
        rw [mul_left_comm, mul_comm ((u₁⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)), Units.mul_inv, mul_one]
    _ = ((u₁⁻¹ : Γ(Z, ⊤)ˣ) : Γ(Z, ⊤)) *
          (τ.appTop (u₂ : Γ(Z, ⊤)) *
            evalUnitEndTop (formalCuspCocycleEnd lin 1 g_s ι₀ ι₀ τ hτ_s triv₀ triv₀)) := by
        rw [heq]
    _ = _ := by ring

end TransportTriv

end Lib.HilbertModularForms.Silliman.ConstTerm.StabilizerCocycle
