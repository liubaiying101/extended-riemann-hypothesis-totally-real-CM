module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic

/-!
# Exterior Power Section Identifications on Affine Opens

For a quasi-coherent `𝒪_S`-module `M` and affine open `U ⊆ S`, identifies
`⋀[Γ(S, U)]^n Γ(M, U) ≃ₗ[Γ(S, U)] Γ(⋀^n M, U)` via `extToSections`, and shows compatibility
with restriction on `ιMulti`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits Opposite
open TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Underlying `S.Modules`-typed exterior power of a sheaf of `𝒪_S`-modules. -/
def sheafExt {S : Scheme.{0}} (M : S.Modules) (n : ℕ) : S.Modules :=
  (SheafOfModules.exteriorPower S.sheaf n).obj M

/-- Canonical `Γ(S, U)`-linear map `⋀[Γ(S, U)]^n Γ(M, U) →ₗ[Γ(S, U)] Γ(⋀^n M, U)`. -/
def extToSections {S : Scheme.{0}} (M : S.Modules) (n : ℕ) (U : S.Opens) :
    ⋀[Γ(S, U)]^n Γ(M, U) →ₗ[Γ(S, U)] Γ(sheafExt M n, U) :=
  exteriorPower.alternatingMapLinearEquiv (M.exteriorPowerAlternatingMap (R := S.sheaf) n (.op U))

@[simp]
lemma extToSections_ιMulti {S : Scheme.{0}} (M : S.Modules) (n : ℕ) (U : S.Opens)
    (m : Fin n → Γ(M, U)) :
    extToSections M n U (exteriorPower.ιMulti Γ(S, U) n m) =
      M.exteriorPowerMk (R := S.sheaf) (.op U) m := by
  simp only [extToSections]
  erw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact SheafOfModules.exteriorPowerAlternatingMap_apply M n (.op U) m

lemma extToSections_res_ιMulti {S : Scheme.{0}} (M : S.Modules) (n : ℕ) {U V : S.Opens}
    (hVU : V ≤ U) (m : Fin n → Γ(M, U)) :
    (sheafExt M n).presheaf.map (homOfLE hVU).op
        (extToSections M n U (exteriorPower.ιMulti Γ(S, U) n m)) =
      extToSections M n V (exteriorPower.ιMulti Γ(S, V) n fun i ↦ M.presheaf.map (homOfLE hVU).op (m i)) := by
  rw [extToSections_ιMulti, extToSections_ιMulti]
  exact SheafOfModules.exteriorPower_obj_map_mk M (homOfLE hVU).op m

private lemma pullbackSectionsLE_moduleSpecΓ_smul {S : Scheme.{0}} (P : S.Modules) {U : S.Opens}
    (hU : IsAffineOpen U) (hle : (⊤ : (Spec (.of Γ(S, U))).Opens) ≤ hU.fromSpec ⁻¹ᵁ U)
    (r : Γ(S, U)) (s : Γ(P, U)) :
    ((Scheme.Modules.pullback hU.fromSpec).obj P).moduleSpecΓAddEquiv.symm
        (hU.fromSpec.pullbackSectionsLE P U ⊤ hle (r • s)) =
      r • ((Scheme.Modules.pullback hU.fromSpec).obj P).moduleSpecΓAddEquiv.symm
        (hU.fromSpec.pullbackSectionsLE P U ⊤ hle s) := by
  rw [map_smulₛₗ]
  have ha := congrArg (fun φ : Γ(S, U) ⟶ Γ(Spec (.of Γ(S, U)), ⊤) ↦ φ.hom r)
    (fromSpec_appLE_top hU hle)
  rw [ha]
  exact Scheme.Modules.moduleSpecΓAddEquiv_symm_smul _ r _

theorem extToSections_bijective {S : Scheme.{0}} (M : S.Modules) [M.IsQuasicoherent]
    (n : ℕ) {U : S.Opens} (hU : IsAffineOpen U) :
    Function.Bijective (extToSections M n U) := by
  let R : CommRingCat.{0} := .of Γ(S, U)
  let j : Spec R ⟶ S := hU.fromSpec
  have : IsOpenImmersion j := hU.isOpenImmersion_fromSpec
  let cmp := Scheme.Modules.pullbackExteriorPowerComparison j n
  have hcmp : IsIso (cmp.app M) := Scheme.Modules.isIso_pullbackExteriorPowerComparison_app j n M
  let M' := (Scheme.Modules.pullback j).obj M
  have : M'.IsQuasicoherent := (SheafOfModules.isQuasicoherent _).prop_of_iso
    ((Scheme.Modules.restrictFunctorIsoPullback j).app M) inferInstance
  let P : S.Modules := sheafExt M n
  let P' := (Scheme.Modules.pullback j).obj P
  let cmpM : P' ⟶ sheafExt M' n := cmp.app M
  have hcmpM : IsIso cmpM := hcmp
  let N : ModuleCat.{0} R := (moduleSpecΓFunctor (R := R)).obj M'
  have hle : (⊤ : (Spec R).Opens) ≤ j ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have himg : j ''ᵁ ⊤ = U := by rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]
  have hbijM : Function.Bijective (j.pullbackSectionsLE M U ⊤ hle) :=
    bijective_pullbackSectionsLE_of_isOpenImmersion j M U himg hle
  have hbijP : Function.Bijective (j.pullbackSectionsLE P U ⊤ hle) :=
    bijective_pullbackSectionsLE_of_isOpenImmersion j P U himg hle
  let e₀ : Γ(M, U) ≃ₗ[R] N := LinearEquiv.ofBijective
    { toFun := fun s ↦ M'.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE M U ⊤ hle s)
      map_add' := fun s₁ s₂ ↦ by simp
      map_smul' := fun r s ↦ pullbackSectionsLE_moduleSpecΓ_smul M hU hle r s }
    ((Equiv.bijective M'.moduleSpecΓAddEquiv.symm.toEquiv).comp hbijM)
  let eΓP : Γ(P, U) ≃ₗ[R] (moduleSpecΓFunctor (R := R)).obj P' := LinearEquiv.ofBijective
    { toFun := fun s ↦ P'.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE P U ⊤ hle s)
      map_add' := fun s₁ s₂ ↦ by simp
      map_smul' := fun r s ↦ pullbackSectionsLE_moduleSpecΓ_smul P hU hle r s }
    ((Equiv.bijective P'.moduleSpecΓAddEquiv.symm.toEquiv).comp hbijP)
  have : IsIso M'.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'
  let f₁ : tilde (N.exteriorPower n) ⟶ sheafExt M' n :=
    (tildeExteriorPowerIso n N).hom ≫
      (SheafOfModules.exteriorPower (Spec R).sheaf n).map M'.fromTildeΓ
  let f₂ : sheafExt M' n ⟶ P' := (@asIso _ _ _ _ cmpM hcmpM).inv
  let ψ : tilde (N.exteriorPower n) ⟶ P' := f₁ ≫ f₂
  have hψ1 : IsIso ((tildeExteriorPowerIso n N).hom) := Iso.isIso_hom _
  have hψ2 : IsIso ((SheafOfModules.exteriorPower (Spec R).sheaf n).map M'.fromTildeΓ) :=
    ((SheafOfModules.exteriorPower (Spec R).sheaf n).mapIso
      (@asIso _ _ _ _ M'.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M'))).isIso_hom
  have hψf1 : IsIso f₁ := @IsIso.comp_isIso _ _ _ _ _ _ _ hψ1 hψ2
  have hψf2 : IsIso f₂ := Iso.isIso_inv _
  have hψ : IsIso ψ := @IsIso.comp_isIso _ _ _ _ _ _ _ hψf1 hψf2
  let φ : ⋀[R]^n Γ(M, U) →ₗ[R] Γ(P, U) :=
    eΓP.symm.toLinearMap ∘ₗ
      ((moduleSpecΓFunctor (R := R)).map ψ).hom ∘ₗ
      (tilde.toOpen (N.exteriorPower n) ⊤).hom ∘ₗ
      (e₀.exteriorPower n).toLinearMap
  have hφ_bij : Function.Bijective φ := by
    have h1 := ConcreteCategory.bijective_of_isIso ((moduleSpecΓFunctor (R := R)).map ψ)
    have h2 := ConcreteCategory.bijective_of_isIso (tilde.toOpen (N.exteriorPower n) ⊤)
    exact eΓP.symm.bijective.comp (h1.comp (h2.comp (e₀.exteriorPower n).bijective))
  have heq : extToSections M n U = φ := by
    apply exteriorPower.linearMap_ext; ext m
    simp only [LinearMap.compAlternatingMap_apply, extToSections_ιMulti]
    apply eΓP.injective
    simp only [φ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.apply_symm_apply]
    have hL1 : eΓP (M.exteriorPowerMk (R := S.sheaf) (.op U) m) =
        P'.moduleSpecΓAddEquiv.symm
          (j.pullbackSectionsLE P U ⊤ hle (M.exteriorPowerMk (R := S.sheaf) (.op U) m)) := rfl
    have hpb_mk : cmpM.val.app (.op ⊤)
          (j.pullbackSectionsLE P U ⊤ hle (M.exteriorPowerMk (R := S.sheaf) (.op U) m)) =
        M'.exteriorPowerMk (R := (Spec R).sheaf) (.op ⊤)
          (fun i ↦ j.pullbackSectionsLE M U ⊤ hle (m i)) := by
      have h1 := PresheafOfModules.naturality_apply cmpM.val (homOfLE hle).op
        (j.pullbackSections P U (M.exteriorPowerMk (R := S.sheaf) (.op U) m))
      erw [Scheme.Hom.pullbackSectionsLE_apply]
      erw [h1]
      have hw := SheafOfModules.pullbackExteriorPowerComparison_app_val_app_unit_mk
        (Scheme.Modules.pullbackPushforwardAdjunction j) n M (.op U) m
      rw [← Scheme.Modules.pullbackExteriorPowerComparison_eq] at hw
      have hw' : cmpM.val.app (.op (j ⁻¹ᵁ U))
            (j.pullbackSections P U (M.exteriorPowerMk (R := S.sheaf) (.op U) m)) =
          M'.exteriorPowerMk (R := (Spec R).sheaf) (.op (j ⁻¹ᵁ U))
            (fun i ↦ j.pullbackSections M U (m i)) := by
        refine (congrArg (cmpM.val.app (.op (j ⁻¹ᵁ U)))
          (Scheme.Hom.pullbackSections_apply j P U
            (M.exteriorPowerMk (R := S.sheaf) (.op U) m))).trans ?_
        refine hw.trans ?_
        exact congrArg (M'.exteriorPowerMk (R := (Spec R).sheaf) (.op (j ⁻¹ᵁ U)))
          (funext fun i ↦ (Scheme.Hom.pullbackSections_apply j M U (m i)).symm)
      refine (congrArg ((sheafExt M' n).val.map (homOfLE hle).op) hw').trans ?_
      erw [SheafOfModules.exteriorPower_obj_map_mk]
      exact congrArg (M'.exteriorPowerMk (R := (Spec R).sheaf) (.op ⊤))
        (funext fun i ↦ (Scheme.Hom.pullbackSectionsLE_apply j M U ⊤ hle (m i)).symm)
    have hR1 : ((moduleSpecΓFunctor (R := R)).map ψ).hom
          (tilde.toOpen (N.exteriorPower n) ⊤ ((e₀.exteriorPower n) (exteriorPower.ιMulti R n m))) =
        ((moduleSpecΓFunctor (R := R)).map f₂).hom
          ((sheafExt M' n).moduleSpecΓAddEquiv.symm
            (M'.exteriorPowerMk (R := (Spec R).sheaf) (.op ⊤)
              (fun i ↦ j.pullbackSectionsLE M U ⊤ hle (m i)))) := by
      rw [LinearEquiv.exteriorPower_apply_ιMulti]
      dsimp only [ψ]
      rw [CategoryTheory.Functor.map_comp, ModuleCat.hom_comp]
      erw [LinearMap.comp_apply]
      congr 1
      apply (sheafExt M' n).moduleSpecΓAddEquiv.injective
      erw [AddEquiv.apply_symm_apply, Scheme.Modules.Hom.moduleSpecΓAddEquiv_naturality,
        Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top]
      change (((SheafOfModules.exteriorPower (Spec R).sheaf n).map M'.fromTildeΓ).val.app (.op ⊤))
        (((tildeExteriorPowerIso n N).hom.val.app (.op ⊤))
          (tilde.toOpen (N.exteriorPower n) ⊤ (ModuleCat.exteriorPower.mk (⇑e₀ ∘ m)))) = _
      rw [tildeExteriorPowerIso_hom_toOpen_mk]
      erw [SheafOfModules.exteriorPower_map_val_app_mk]
      congr 1; funext i
      apply M'.moduleSpecΓAddEquiv.symm.injective
      change M'.moduleSpecΓAddEquiv.symm
          (M'.fromTildeΓ.app ⊤ (tilde.toOpen N ⊤ (e₀ (m i)))) =
        e₀ (m i)
      erw [Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality]
      have htop_open : (tilde N).moduleSpecΓAddEquiv.symm (tilde.toOpen N ⊤ (e₀ (m i))) =
          (tilde.adjunction (R := R)).unit.app N (e₀ (m i)) := by
        erw [AddEquiv.symm_apply_eq, Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top]
      erw [htop_open, ← ModuleCat.comp_apply]
      have hrt := (tilde.adjunction (R := R)).right_triangle_components M'
      exact ConcreteCategory.congr_hom hrt (e₀ (m i))
    rw [hL1]
    change _ = ((moduleSpecΓFunctor (R := R)).map ψ).hom
      ((tilde.toOpen (N.exteriorPower n) ⊤).hom ((e₀.exteriorPower n) (exteriorPower.ιMulti R n m)))
    rw [hR1]
    have : IsIso cmpM := hcmpM
    apply (ConcreteCategory.bijective_of_isIso ((moduleSpecΓFunctor (R := R)).map cmpM)).1
    have hcancel : ∀ x : (moduleSpecΓFunctor (R := R)).obj (sheafExt M' n),
        ((moduleSpecΓFunctor (R := R)).map cmpM).hom
          (((moduleSpecΓFunctor (R := R)).map f₂).hom x) = x :=
      fun x ↦ by
      have hid : (moduleSpecΓFunctor (R := R)).map f₂ ≫
          (moduleSpecΓFunctor (R := R)).map cmpM = 𝟙 _ := by
        dsimp only [f₂]
        erw [← CategoryTheory.Functor.map_comp, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
      exact ConcreteCategory.congr_hom hid x
    conv_rhs => rw [hcancel]
    rw [← cmpM.moduleSpecΓAddEquiv_symm_naturality]
    exact congrArg (sheafExt M' n).moduleSpecΓAddEquiv.symm hpb_mk
  rw [heq]; exact hφ_bij

/-- `Γ(S, U)`-linear equivalence `⋀[Γ(S, U)]^n Γ(M, U) ≃ₗ[Γ(S, U)] Γ(⋀^n M, U)` over an
affine open `U`. -/
def extToSectionsEquiv {S : Scheme.{0}} (M : S.Modules) [M.IsQuasicoherent]
    (n : ℕ) {U : S.Opens} (hU : IsAffineOpen U) :
    ⋀[Γ(S, U)]^n Γ(M, U) ≃ₗ[Γ(S, U)] Γ(sheafExt M n, U) :=
  LinearEquiv.ofBijective (extToSections M n U) (extToSections_bijective M n hU)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
