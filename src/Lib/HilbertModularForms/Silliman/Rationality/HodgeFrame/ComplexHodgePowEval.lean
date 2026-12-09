module

public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.ComplexHodgeOrbit
public import TauCeti.AlgebraicGeometry.LineBundle.Affine.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import Lib.HilbertModularForms.Geometry.Compactification.FormalRingQ

/-!
# Complex Evaluation of `hodgeLinePow` & Equivariance (`ComplexHodgePowEval`)

Constructs:
1. `isIso_unitHomEquiv_symm_of_ne_zero`: any nonzero global section trivializes an invertible
   sheaf on `Spec (.of ℂ)`.
2. `hodgeLineComplexIso u : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ hodgeLine ℂ A g`.
3. `hodgeLinePowComplexEval u k : Γ((hodgeLinePow ℂ A g k).obj, ⊤) ≃ₗ[ℂ] ℂ`.
4. `hodgeLinePowComplexEval_comp`: under `u₁.expMap z = u₂.expMap (Φ z)`,
   `hodgeLinePowComplexEval u₁ k ξ = Φ.toLinearMap.det ^ k * hodgeLinePowComplexEval u₂ k ξ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Complex Limits
  MonoidalCategory NumberField NumberField.InfinitePlace Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli New
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame

variable {F : Type} [Field F] [NumberField F]

/-- Any nonzero global section of an invertible sheaf `L` on `Spec (.of ℂ)` trivializes `L`. -/
lemma isIso_unitHomEquiv_symm_of_ne_zero (L : InvertibleSheaf (Spec (.of ℂ)))
    (s : Γ(L.obj, ⊤)) (hs : s ≠ 0) :
    IsIso (L.obj.unitHomEquiv.symm (L.obj.sectionsEquivTop.symm s)) := by
  refine TauCeti.SheafOfModules.isIso_unitHomEquiv_symm (M := L.obj)
    ((L.obj.sectionsEquivTop).symm s) fun Y ↦ ?_
  by_cases hY : Nonempty Y.unop
  · have htop : Y.unop = ⊤ := by
      refine top_unique fun p _ ↦ ?_
      obtain ⟨q, _⟩ := hY
      rwa [Subsingleton.elim p q]
    have heq : Y = op ⊤ := by cases Y; congr 1
    subst heq
    let _ : Module ℂ Γ(L.obj, ⊤) := Scheme.Modules.globalSectionsBaseModule ℂ (Spec (.of ℂ)) L.obj
    let fℂ : ℂ →ₗ[ℂ] Γ(L.obj, ⊤) :=
      { toFun c := Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) c • s
        map_add' c₁ c₂ := by rw [map_add, add_smul]
        map_smul' c₁ c₂ := by
          rw [RingHom.id_apply, smul_eq_mul, map_mul, mul_smul,
            ← Scheme.Modules.base_smul_globalSections] }
    have hf_inj : Function.Injective fℂ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hc0
      have h1 : s = (c⁻¹ * c) • s := by rw [inv_mul_cancel₀ hc0, one_smul]
      have hhc : c • s = 0 :=
        (Scheme.Modules.base_smul_globalSections ℂ (Spec (.of ℂ)) L.obj c s).symm.trans hc
      rw [mul_smul, hhc, smul_zero] at h1
      exact hs h1
    let E := (InvertibleSheaf.toFiniteLocallyFree (Spec (.of ℂ))).obj L
    have eqv := Scheme.Modules.globalSectionsModuleSpecΓLinearEquiv L.obj
    have _ : Module.Finite ℂ (moduleSpecΓFunctor.obj L.obj) :=
      (FiniteLocallyFreeSheaf.finite_projective_moduleSpecΓ E).1
    have _ : Module.Free ℂ (moduleSpecΓFunctor.obj L.obj) :=
      FiniteLocallyFreeSheaf.free_moduleSpecΓ E
    have hfin_L : Module.Finite ℂ Γ(L.obj, ⊤) := Module.Finite.equiv eqv.symm
    have hfin_dim : Module.finrank ℂ ℂ = Module.finrank ℂ Γ(L.obj, ⊤) := by
      have hfr := FiniteLocallyFreeSheaf.finrank_moduleSpecΓ E (Classical.arbitrary (Spec (.of ℂ)))
      change Module.finrank ℂ (moduleSpecΓFunctor.obj L.obj) = E.rank _ at hfr
      rw [Module.finrank_self, eqv.finrank_eq, hfr]
      exact (InvertibleSheaf.rank_toFiniteLocallyFree_apply L _).symm
    have hf_bij : Function.Bijective fℂ :=
      ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_dim).mp hf_inj⟩
    have heqv_base : Function.Bijective (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ))) := by
      have hid : ((Spec (.of ℂ)) ↘ Spec (.of ℂ)) = 𝟙 _ := by simp [specOverSpec_over]
      rw [show (Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) : ℂ → Γ(Spec (.of ℂ), ⊤)) =
          (Scheme.ΓSpecIso (.of ℂ)).inv.hom from funext fun c ↦ by
        rw [Scheme.Modules.baseRingToGlobalSections_apply, hid, Scheme.Hom.id_appTop]; rfl]
      exact ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv
    have hfun : (fun r : Γ(Spec (.of ℂ), ⊤) ↦ r • ((L.obj.sectionsEquivTop).symm s).eval (op ⊤)) ∘
        Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ)) = fℂ := by
      ext c
      dsimp only [Function.comp_apply]
      have hsec : ((L.obj.sectionsEquivTop).symm s).eval (op ⊤) = s :=
        (L.obj.sectionsEquivTop_apply _).symm.trans (L.obj.sectionsEquivTop.apply_symm_apply s)
      rw [hsec]
      rfl
    have hcomp_bij : Function.Bijective
        ((fun r : Γ(Spec (.of ℂ), ⊤) ↦ r • ((L.obj.sectionsEquivTop).symm s).eval (op ⊤)) ∘
          Scheme.Modules.baseRingToGlobalSections ℂ (Spec (.of ℂ))) := by
      rw [hfun]; exact hf_bij
    exact (Function.Bijective.of_comp_iff _ heqv_base).mp hcomp_bij
  · have hsub_R : Subsingleton ((Spec (.of ℂ)).ringCatSheaf.obj.obj Y) :=
      toSpecℂ_bot_subsingleton hY
    have _ : Subsingleton Γ(Spec (.of ℂ), Y.unop) := hsub_R
    have _ : Subsingleton (L.obj.val.obj Y) :=
      Module.subsingleton Γ(Spec (.of ℂ), Y.unop) (L.obj.val.obj Y)
    exact ⟨fun _ _ _ ↦ hsub_R.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

/-- Canonical morphism `𝒪_{Spec ℂ} ⟶ hodgeLine ℂ A g` attached to `dzWedge u`. -/
def hodgeLineTrivMor {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    𝟙_ (Spec (.of ℂ)).Modules ⟶ (hodgeLine ℂ A g).obj :=
  ((hodgeLine ℂ A g).obj : SheafOfModules (Spec (.of ℂ)).ringCatSheaf).unitHomEquiv.symm
    ((hodgeLine ℂ A g).obj.sectionsEquivTop.symm (dzWedge u h0 g hg))

/-- Trivialization `𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ hodgeLine ℂ A g` given by `dzWedge u`. -/
def hodgeLineComplexIso {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ≅ hodgeLine ℂ A g :=
  let h_iso : IsIso (hodgeLineTrivMor u h0 g hg) :=
    isIso_unitHomEquiv_symm_of_ne_zero (hodgeLine ℂ A g) (dzWedge u h0 g hg)
      (dzWedge_ne_zero u h0 g hg)
  ObjectProperty.isoMk _ (@asIso _ _ _ _ _ h_iso)

private lemma unit_hom_ext (L : InvertibleSheaf (Spec (.of ℂ)))
    (f g : SheafOfModules.unit (Spec (.of ℂ)).ringCatSheaf ⟶ L.obj)
    (h : f.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
      g.val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤))) :
    f = g :=
  L.obj.unitHomEquivTop.injective <| by
    rw [Scheme.Modules.unitHomEquivTop_apply, Scheme.Modules.unitHomEquivTop_apply]
    exact h

private lemma hodgeLineTrivMor_eval {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) :
    (hodgeLineTrivMor u h0 g hg).val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
      dzWedge u h0 g hg := by
  dsimp only [hodgeLineTrivMor]
  erw [TauCeti.SheafOfModules.unitHomEquiv_symm_val_app]
  have hsec : (((hodgeLine ℂ A g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) =
      dzWedge u h0 g hg :=
    ((hodgeLine ℂ A g).obj.sectionsEquivTop_apply _).symm.trans
      ((hodgeLine ℂ A g).obj.sectionsEquivTop.apply_symm_apply _)
  change (1 : Γ(Spec (.of ℂ), ⊤)) •
      (((hodgeLine ℂ A g).obj.sectionsEquivTop).symm (dzWedge u h0 g hg)).eval (op ⊤) =
    dzWedge u h0 g hg
  rw [hsec]
  erw [one_smul]

lemma hodgeLineComplexIso_comp {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    {u₁ u₂ : Uniformisation A.toOver (RMComplexSpace F)}
    (h0₁ : A.zeroSection = (u₁.expMap 0).left) (h0₂ : A.zeroSection = (u₂.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F) (hΦ : ∀ z, u₁.expMap z = u₂.expMap (Φ z)) :
    (hodgeLineComplexIso u₂ h0₂ g hg).hom =
      ObjectProperty.homMk
        (Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules)
          (toSpecℂ ⊤ Φ.toLinearMap.det)) ≫
        (hodgeLineComplexIso u₁ h0₁ g hg).hom := by
  apply ObjectProperty.hom_ext
  refine unit_hom_ext (hodgeLine ℂ A g) _ _ ?_
  have hL : (hodgeLineComplexIso u₂ h0₂ g hg).hom.hom.val.app (op ⊤)
      (1 : Γ(Spec (.of ℂ), ⊤)) = dzWedge u₂ h0₂ g hg := by
    dsimp only [hodgeLineComplexIso]
    exact hodgeLineTrivMor_eval u₂ h0₂ g hg
  have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
      (toSpecℂ ⊤ Φ.toLinearMap.det) = toSpecℂ ⊤ Φ.toLinearMap.det := by
    rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
      (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
  have hR : (Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules)
          (toSpecℂ ⊤ Φ.toLinearMap.det) ≫
        (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom).val.app (op ⊤) (1 : Γ(Spec (.of ℂ), ⊤)) =
      Φ.toLinearMap.det • dzWedge u₁ h0₁ g hg := by
    let oneU : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) := (1 : Γ(Spec (.of ℂ), ⊤))
    change (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app ⊤
        ((Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules)
          (toSpecℂ ⊤ Φ.toLinearMap.det)).app ⊤ oneU) = _
    rw [Scheme.Modules.globalSectionsSmul_app]
    change (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app ⊤
        ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
          (toSpecℂ ⊤ Φ.toLinearMap.det)) • oneU) = _
    rw [hmap, ← baseRingToGlobalSections_specC,
      (hodgeLineComplexIso u₁ h0₁ g hg).hom.hom.app_smul,
      Scheme.Modules.base_smul_globalSections]
    congr 1
    dsimp only [hodgeLineComplexIso]
    exact hodgeLineTrivMor_eval u₁ h0₁ g hg
  exact hL.trans ((dzWedge_comp h0₁ h0₂ g hg Φ hΦ).trans hR.symm)

/-- `ℂ`-linear evaluation `Γ((hodgeLinePow ℂ A g k).obj, ⊤) ≃ₗ[ℂ] ℂ` with respect to `(dzWedge u)^⊗k`. -/
def hodgeLinePowComplexEval {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    (u : Uniformisation A.toOver (RMComplexSpace F)) (h0 : A.zeroSection = (u.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g) (k : ℕ) :
    Γ((hodgeLinePow ℂ A g k).obj, ⊤) ≃ₗ[ℂ] ℂ :=
  let iso : hodgeLinePow ℂ A g k ≅ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    (TauCeti.tensorPowMapIso (hodgeLineComplexIso u h0 g hg).symm k) ≪≫
      TauCeti.tensorPowUnitIso k
  let eMod : Γ((hodgeLinePow ℂ A g k).obj, ⊤) ≃ₗ[ℂ] Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤) :=
    { toFun ξ := iso.hom.hom.app ⊤ ξ
      invFun x := iso.inv.hom.app ⊤ x
      map_add' x y := map_add (iso.hom.hom.app ⊤).hom x y
      map_smul' c x := by
        rw [RingHom.id_apply, Scheme.Modules.base_smul_globalSections, iso.hom.hom.app_smul,
          ← Scheme.Modules.base_smul_globalSections]
      left_inv x := by
        dsimp only; rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
        have hcomp : iso.hom.hom ≫ iso.inv.hom = 𝟙 _ := by
          change (iso.hom ≫ iso.inv).hom = _; rw [iso.hom_inv_id]; rfl
        rw [hcomp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
      right_inv x := by
        dsimp only; rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
        have hcomp : iso.inv.hom ≫ iso.hom.hom = 𝟙 _ := by
          change (iso.inv ≫ iso.hom).hom = _; rw [iso.inv_hom_id]; rfl
        rw [hcomp, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] }
  eMod.trans
    { toFun := fromUnitSpecℂ
      invFun c := toUnitSpecℂ ⊤ c
      map_add' := fromUnitSpecℂ.map_add
      map_smul' := fromUnitSpecℂ.map_smul
      left_inv x := by
        rw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
        change ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
          ((Scheme.ΓSpecIso (.of ℂ)).inv.hom ((Scheme.ΓSpecIso (.of ℂ)).hom.hom x)) = x
        rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
          (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
        exact (Scheme.ΓSpecIso (.of ℂ)).hom_inv_id_apply x
      right_inv c := by
        rw [fromUnitSpecℂ_apply, Scheme.Modules.structureSheafSectionsBaseLinearEquiv_apply]
        exact fromSpecℂTop_toSpecℂ c }

private def unitEndPow {C : Type*} [Category C] [MonoidalCategory C]
    (φ : 𝟙_ C ⟶ 𝟙_ C) : ℕ → (𝟙_ C ⟶ 𝟙_ C)
  | 0 => 𝟙 (𝟙_ C)
  | k + 1 => φ ≫ unitEndPow φ k

private lemma tensorPowUnitIso_conj_tensorPowMap {C : Type*} [Category C] [MonoidalCategory C]
    (φ : 𝟙_ C ⟶ 𝟙_ C) (k : ℕ) :
    (TauCeti.tensorPowUnitIso k).inv ≫ TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom =
      unitEndPow φ k := by
  induction k with
  | zero => simp [TauCeti.tensorPowUnitIso_zero, TauCeti.tensorPowMap_zero, unitEndPow]
  | succ k ih =>
    rw [TauCeti.tensorPowUnitIso_succ_inv, TauCeti.tensorPowUnitIso_succ_hom,
      TauCeti.tensorPowMap_succ, tensorHom_def, Category.assoc, Category.assoc]
    have hL := leftUnitor_naturality (TauCeti.tensorPowMap φ k)
    have hR : (λ_ (TauCeti.tensorPow (𝟙_ C) k)).hom ≫ (TauCeti.tensorPowUnitIso k).hom =
        𝟙_ C ◁ (TauCeti.tensorPowUnitIso k).hom ≫ (λ_ (𝟙_ C)).hom := by simp
    have hI : (λ_ (TauCeti.tensorPow (𝟙_ C) k)).inv ≫ (𝟙_ C ◁ (TauCeti.tensorPowUnitIso k).hom) =
        (TauCeti.tensorPowUnitIso k).hom ≫ (λ_ (𝟙_ C)).inv := by simp
    have hinv_eq : (λ_ (𝟙_ C)).inv = (ρ_ (𝟙_ C)).inv :=
      Iso.inv_ext (by rw [unitors_equal, Iso.hom_inv_id])
    have hunit : (λ_ (𝟙_ C)).inv ≫ (φ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = φ := by
      rw [hinv_eq, unitors_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
    calc (TauCeti.tensorPowUnitIso k).inv ≫ (λ_ _).inv ≫
          φ ▷ _ ≫ _ ◁ TauCeti.tensorPowMap φ k ≫ (λ_ _).hom ≫ (TauCeti.tensorPowUnitIso k).hom
        = (TauCeti.tensorPowUnitIso k).inv ≫ (λ_ _).inv ≫ (φ ▷ _) ≫ (λ_ _).hom ≫
            TauCeti.tensorPowMap φ k ≫ (TauCeti.tensorPowUnitIso k).hom := by
          simp only [reassoc_of% hL]
      _ = ((TauCeti.tensorPowUnitIso k).inv ≫ (λ_ _).inv ≫ (φ ▷ _) ≫ (λ_ _).hom ≫
            (TauCeti.tensorPowUnitIso k).hom) ≫
            ((TauCeti.tensorPowUnitIso k).inv ≫ TauCeti.tensorPowMap φ k ≫
              (TauCeti.tensorPowUnitIso k).hom) := by simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = ((TauCeti.tensorPowUnitIso k).inv ≫ (λ_ _).inv ≫ ((φ ▷ _) ≫
            (𝟙_ C ◁ (TauCeti.tensorPowUnitIso k).hom)) ≫ (λ_ (𝟙_ C)).hom) ≫ unitEndPow φ k := by
          rw [ih, hR]; simp only [Category.assoc]
      _ = ((TauCeti.tensorPowUnitIso k).inv ≫ ((λ_ _).inv ≫
            (𝟙_ C ◁ (TauCeti.tensorPowUnitIso k).hom)) ≫ (φ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ≫
            unitEndPow φ k := by
          rw [← whisker_exchange]; simp only [Category.assoc]
      _ = ((TauCeti.tensorPowUnitIso k).inv ≫ (TauCeti.tensorPowUnitIso k).hom ≫
            ((λ_ (𝟙_ C)).inv ≫ (φ ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom)) ≫ unitEndPow φ k := by
          simp only [Category.assoc, hI]
      _ = φ ≫ unitEndPow φ k := by
          simp only [Iso.inv_hom_id_assoc, hunit]

theorem hodgeLinePowComplexEval_comp {A : AbelianScheme (Spec (.of ℂ))} [New.AddObj A.toOver]
    {u₁ u₂ : Uniformisation A.toOver (RMComplexSpace F)}
    (h0₁ : A.zeroSection = (u₁.expMap 0).left) (h0₂ : A.zeroSection = (u₂.expMap 0).left)
    (g : ℕ) [SmoothOfRelativeDimension g A.toOver.hom]
    (hg : Fintype.card (InfinitePlace F) = g)
    (Φ : RMComplexSpace F ≃L[ℂ] RMComplexSpace F) (hΦ : ∀ z, u₁.expMap z = u₂.expMap (Φ z))
    (k : ℕ) (ξ : Γ((hodgeLinePow ℂ A g k).obj, ⊤)) :
    hodgeLinePowComplexEval u₁ h0₁ g hg k ξ =
      Φ.toLinearMap.det ^ k * hodgeLinePowComplexEval u₂ h0₂ g hg k ξ := by
  let φ : 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) ⟶ 𝟙_ (InvertibleSheaf (Spec (.of ℂ))) :=
    ObjectProperty.homMk
      (Scheme.Modules.globalSectionsSmul (𝟙_ (Spec (.of ℂ)).Modules) (toSpecℂ ⊤ Φ.toLinearMap.det))
  have h_inv : (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom =
      (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫ φ := by
    have hcomp := hodgeLineComplexIso_comp h0₁ h0₂ g hg Φ hΦ
    change (hodgeLineComplexIso u₂ h0₂ g hg).hom =
        φ ≫ (hodgeLineComplexIso u₁ h0₁ g hg).hom at hcomp
    calc (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom
        = (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫
            (hodgeLineComplexIso u₂ h0₂ g hg).hom ≫
            (hodgeLineComplexIso u₁ h0₁ g hg).symm.hom := by simp
      _ = (hodgeLineComplexIso u₂ h0₂ g hg).symm.hom ≫ φ := by
          rw [hcomp]; simp only [Category.assoc, Iso.symm_hom, Iso.hom_inv_id, Category.comp_id]
  have hpow : (TauCeti.tensorPowMapIso (hodgeLineComplexIso u₁ h0₁ g hg).symm k ≪≫
        TauCeti.tensorPowUnitIso k).hom =
      (TauCeti.tensorPowMapIso (hodgeLineComplexIso u₂ h0₂ g hg).symm k ≪≫
        TauCeti.tensorPowUnitIso k).hom ≫ unitEndPow φ k := by
    simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, h_inv, TauCeti.tensorPowMap_comp,
      Category.assoc]
    congr 1
    rw [← tensorPowUnitIso_conj_tensorPowMap φ k, Iso.hom_inv_id_assoc]
  have hunit_eval (n : ℕ) : ∀ x : Γ(𝟙_ (Spec (.of ℂ)).Modules, ⊤),
      fromUnitSpecℂ ((unitEndPow φ n).hom.app ⊤ x) = Φ.toLinearMap.det ^ n * fromUnitSpecℂ x := by
    induction n with
    | zero => intro x; simp [unitEndPow, Scheme.Modules.Hom.id_app]
    | succ n ih =>
      intro x
      change fromUnitSpecℂ ((φ.hom ≫ (unitEndPow φ n).hom).app ⊤ x) = _
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ih (φ.hom.app ⊤ x),
        pow_succ', mul_assoc, mul_left_comm]
      congr 1
      change fromUnitSpecℂ (((𝟙_ (Spec (.of ℂ)).Modules).globalSectionsSmul
          (toSpecℂ ⊤ Φ.toLinearMap.det)).app ⊤ x) = _
      rw [Scheme.Modules.globalSectionsSmul_app]
      have hmap : ((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
          (toSpecℂ ⊤ Φ.toLinearMap.det) = toSpecℂ ⊤ Φ.toLinearMap.det := by
        rw [Subsingleton.elim (homOfLE (le_refl ⊤)) (𝟙 ⊤), op_id,
          (Spec (.of ℂ)).presheaf.map_id, CommRingCat.id_apply]
      change fromUnitSpecℂ ((((Spec (.of ℂ)).presheaf.map (homOfLE (le_refl ⊤)).op).hom
          (toSpecℂ ⊤ Φ.toLinearMap.det)) • x) = _
      rw [hmap, fromUnitSpecℂ_toSpecℂ_smul]
  change fromUnitSpecℂ (((TauCeti.tensorPowMapIso (hodgeLineComplexIso u₁ h0₁ g hg).symm k ≪≫
        TauCeti.tensorPowUnitIso k).hom.hom.app ⊤) ξ) = _
  rw [hpow]
  change fromUnitSpecℂ ((((TauCeti.tensorPowMapIso (hodgeLineComplexIso u₂ h0₂ g hg).symm k ≪≫
        TauCeti.tensorPowUnitIso k).hom.hom ≫ (unitEndPow φ k).hom).app ⊤) ξ) = _
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hunit_eval k _

end Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
