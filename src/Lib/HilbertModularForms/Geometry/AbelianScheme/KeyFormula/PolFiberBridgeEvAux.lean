module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.HodgeLineLocalSections
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# Evaluation Pairing and Tensor Identification on Affine Opens

Constructs `evSec`, proves restriction compatibility `evSec_res`, and constructs the tensor
identification `evSecTensorEquiv : Γ(L, U.1) ⊗ Γ(L∨, U.1) ≃ₗ[Γ(S, U.1)] Γ(S, U.1)` over affine
opens `U ⊆ S`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Scalar equivalence between sections of `𝟙_ S.Modules` and `Γ(S, W)`. -/
def unitSecEquiv {S : Scheme.{0}} (W : S.Opens) :
    Γ(𝟙_ S.Modules, W) ≃ₗ[Γ(S, W)] Γ(S, W) where
  toFun x := (x : Γ(S, W))
  invFun x := (x : Γ(𝟙_ S.Modules, W))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change ((r • (x : Γ(𝟙_ S.Modules, W)) : Γ(𝟙_ S.Modules, W)) : Γ(S, W)) = r • (x : Γ(S, W))
    exact smul_eq_mul r (x : Γ(S, W))

/-- Evaluation pairing `Γ(L∨, W) →ₗ[Γ(S, W)] Hom_{Γ(S, W)}(Γ(L, W), Γ(S, W))` induced by
`InvertibleSheaf.evaluationDualIso L`. -/
def evSec {S : Scheme.{0}} (L : InvertibleSheaf S) (W : S.Opens) :
    Γ(L.dual.obj, W) →ₗ[Γ(S, W)] Module.Dual Γ(S, W) Γ(L.obj, W) where
  toFun φ :=
    { toFun := fun s ↦ unitSecEquiv W ((InvertibleSheaf.evaluationDualIso L).hom.app W
        (Scheme.Modules.tmulRight L.obj φ s))
      map_add' := fun s₁ s₂ ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun r s ↦ by
        simp only [LinearMap.map_smul, RingHom.id_apply]
        rw [Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul] }
  map_add' φ₁ φ₂ := LinearMap.ext fun s ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [Scheme.Modules.tmulRight_add, map_add, map_add]
  map_smul' r φ := LinearMap.ext fun s ↦ by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
    rw [Scheme.Modules.tmulRight_smul, Scheme.Modules.Hom.app_smul, LinearEquiv.map_smul]

lemma evSec_apply {S : Scheme.{0}} (L : InvertibleSheaf S) (W : S.Opens)
    (φ : Γ(L.dual.obj, W)) (s : Γ(L.obj, W)) :
    evSec L W φ s = unitSecEquiv W ((InvertibleSheaf.evaluationDualIso L).hom.app W
      (Scheme.Modules.tmulRight L.obj φ s)) :=
  rfl

lemma evSec_res {S : Scheme.{0}} (L : InvertibleSheaf S) {U V : S.Opens} (hVU : V ≤ U)
    (φ : Γ(L.dual.obj, U)) (s : Γ(L.obj, U)) :
    S.presheaf.map (homOfLE hVU).op (evSec L U φ s) =
      evSec L V (L.dual.obj.presheaf.map (homOfLE hVU).op φ)
        (L.obj.presheaf.map (homOfLE hVU).op s) := by
  dsimp only [evSec_apply]
  have hn := PresheafOfModules.naturality_apply (InvertibleSheaf.evaluationDualIso L).hom.val
    (homOfLE hVU).op (Scheme.Modules.tmulRight L.obj φ s)
  have hres_unit : ∀ z : Γ(𝟙_ S.Modules, U),
      S.presheaf.map (homOfLE hVU).op (unitSecEquiv U z) =
        unitSecEquiv V ((𝟙_ S.Modules).val.map (homOfLE hVU).op z) := fun _ ↦ rfl
  rw [hres_unit]
  change unitSecEquiv V ((𝟙_ S.Modules).val.map (homOfLE hVU).op _) = _
  erw [← hn]
  exact congrArg (fun x ↦ unitSecEquiv V ((InvertibleSheaf.evaluationDualIso L).hom.app V x))
    (Scheme.Modules.map_tmulRight L.obj (homOfLE hVU) φ s)

lemma pullbackSectionsLE_moduleSpecΓ_smul_ev {S : Scheme.{0}} (P : S.Modules) {U : S.Opens}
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

private lemma tildeSelf_hom_app_top_toOpen {R : CommRingCat.{0}} (r : R) :
    ((tildeSelf (R := R)).hom.app ⊤ (tilde.toOpen (ModuleCat.of R R) ⊤ r) : Γ(Spec R, ⊤)) =
      (Scheme.ΓSpecIso R).inv r := by
  have h1 : (tildeSelf (R := R)).hom.app ⊤ (tilde.toOpen (ModuleCat.of R R) ⊤ (1 : R)) =
      (Scheme.ΓSpecIso R).inv (1 : R) := rfl
  have hr : r = r • (1 : R) := ((smul_eq_mul r 1).trans (mul_one r)).symm
  let x1 : Γ(tilde (ModuleCat.of R R), ⊤) := tilde.toOpen (ModuleCat.of R R) ⊤ (1 : R)
  have hx : (tilde.toOpen (ModuleCat.of R R) ⊤ r : Γ(tilde (ModuleCat.of R R), ⊤)) =
      (Scheme.ΓSpecIso R).inv r • x1 := by
    have hsm : tilde.toOpen (ModuleCat.of R R) ⊤ r =
        r • tilde.toOpen (ModuleCat.of R R) ⊤ (1 : R) := by
      conv_lhs => rw [hr]
      exact (tilde.toOpen (ModuleCat.of R R) ⊤).hom.map_smul r (1 : R)
    refine hsm.trans ?_
    erw [Scheme.Modules.smul_Spec_def (M := tilde (ModuleCat.of R R)) r x1]
  change ((tildeSelf (R := R)).hom.app ⊤ (tilde.toOpen (ModuleCat.of R R) ⊤ r) : Γ(Spec R, ⊤)) = _
  rw [show (tilde.toOpen (ModuleCat.of R R) ⊤ r : Γ(tilde (ModuleCat.of R R), ⊤)) =
      (Scheme.ΓSpecIso R).inv r • x1 from hx]
  erw [(tildeSelf (R := R)).hom.app_smul, smul_eq_mul, h1, map_one, mul_one]

/-- Over an affine open `U`, `evSec L U.1` comes from a tensor isomorphism
`Γ(L, U.1) ⊗ Γ(L∨, U.1) ≃ₗ[Γ(S, U.1)] Γ(S, U.1)`. -/
def evSecTensorEquiv {S : Scheme.{0}} (L : InvertibleSheaf S) (U : S.affineOpens) :
    (Γ(L.obj, U.1) ⊗[Γ(S, U.1)] Γ(L.dual.obj, U.1)) ≃ₗ[Γ(S, U.1)] Γ(S, U.1) := by
  let R := Γ(S, U.1)
  let R_cat : CommRingCat.{0} := .of R
  let j : Spec R_cat ⟶ S := U.2.fromSpec
  have : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let L₁ := (Scheme.Modules.pullback j).obj L.obj
  let L₂ := (Scheme.Modules.pullback j).obj L.dual.obj
  have : L₁.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback j L.obj
  have : L₂.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback j L.dual.obj
  let M := (moduleSpecΓFunctor (R := R_cat)).obj L₁
  let N := (moduleSpecΓFunctor (R := R_cat)).obj L₂
  have hle : (⊤ : (Spec R_cat).Opens) ≤ j ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
  have himg : j ''ᵁ ⊤ = U.1 := by
    rw [Scheme.Hom.image_top_eq_opensRange, U.2.opensRange_fromSpec]
  have hbij₁ := bijective_pullbackSectionsLE_of_isOpenImmersion j L.obj U.1 himg hle
  have hbij₂ := bijective_pullbackSectionsLE_of_isOpenImmersion j L.dual.obj U.1 himg hle
  let e₁ : Γ(L.obj, U.1) ≃ₗ[R] M := LinearEquiv.ofBijective
    { toFun := fun s ↦ L₁.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE L.obj U.1 ⊤ hle s)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r s ↦ pullbackSectionsLE_moduleSpecΓ_smul_ev L.obj U.2 hle r s }
    ((Equiv.bijective L₁.moduleSpecΓAddEquiv.symm.toEquiv).comp hbij₁)
  let e₂ : Γ(L.dual.obj, U.1) ≃ₗ[R] N := LinearEquiv.ofBijective
    { toFun := fun s ↦ L₂.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle s)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun r s ↦ pullbackSectionsLE_moduleSpecΓ_smul_ev L.dual.obj U.2 hle r s }
    ((Equiv.bijective L₂.moduleSpecΓAddEquiv.symm.toEquiv).comp hbij₂)
  let ψ : L₁ ⊗ L₂ ≅ 𝟙_ (Spec R_cat).Modules :=
    (Functor.Monoidal.μIso (Scheme.Modules.pullback j) L.obj L.dual.obj) ≪≫
      (Scheme.Modules.pullback j).mapIso (InvertibleSheaf.evaluationDualIso L) ≪≫
      Scheme.Modules.pullbackObjUnitIso j
  have : IsIso L₁.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L₁
  have : IsIso L₂.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L₂
  let Φ : tilde (M ⊗ N) ≅ tilde (ModuleCat.of R R) :=
    (Functor.Monoidal.μIso (tilde.functor R_cat) M N).symm ≪≫
      (tensorIso (@asIso _ _ _ _ L₁.fromTildeΓ ‹_›) (@asIso _ _ _ _ L₂.fromTildeΓ ‹_›)) ≪≫
      ψ ≪≫ (tildeSelf (R := R_cat)).symm
  let b₀ : M ⊗[R] N ≃ₗ[R] R := ((tilde.functor R_cat).preimageIso Φ).toLinearEquiv
  exact (TensorProduct.congr e₁ e₂).trans b₀

lemma evSecTensorEquiv_tmul {S : Scheme.{0}} (L : InvertibleSheaf S) (U : S.affineOpens)
    (s : Γ(L.obj, U.1)) (φ : Γ(L.dual.obj, U.1)) :
    evSecTensorEquiv L U (s ⊗ₜ[Γ(S, U.1)] φ) = evSec L U.1 φ s := by
  let R := Γ(S, U.1)
  let R_cat : CommRingCat.{0} := .of R
  let j : Spec R_cat ⟶ S := U.2.fromSpec
  have : IsOpenImmersion j := U.2.isOpenImmersion_fromSpec
  let L₁ := (Scheme.Modules.pullback j).obj L.obj
  let L₂ := (Scheme.Modules.pullback j).obj L.dual.obj
  let M := (moduleSpecΓFunctor (R := R_cat)).obj L₁
  let N := (moduleSpecΓFunctor (R := R_cat)).obj L₂
  have hle : (⊤ : (Spec R_cat).Opens) ≤ j ⁻¹ᵁ U.1 := U.2.fromSpec_preimage_self.ge
  have : IsIso L₁.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L₁
  have : IsIso L₂.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent L₂
  let ψ : L₁ ⊗ L₂ ≅ 𝟙_ (Spec R_cat).Modules :=
    (Functor.Monoidal.μIso (Scheme.Modules.pullback j) L.obj L.dual.obj) ≪≫
      (Scheme.Modules.pullback j).mapIso (InvertibleSheaf.evaluationDualIso L) ≪≫
      Scheme.Modules.pullbackObjUnitIso j
  let Φ : tilde (M ⊗ N) ≅ tilde (ModuleCat.of R R) :=
    (Functor.Monoidal.μIso (tilde.functor R_cat) M N).symm ≪≫
      (tensorIso (@asIso _ _ _ _ L₁.fromTildeΓ ‹_›) (@asIso _ _ _ _ L₂.fromTildeΓ ‹_›)) ≪≫
      ψ ≪≫ (tildeSelf (R := R_cat)).symm
  let b₀Iso := (tilde.functor R_cat).preimageIso Φ
  have hΦ : (tilde.functor R_cat).map b₀Iso.hom = Φ.hom :=
    (tilde.functor R_cat).map_preimage Φ.hom
  let F : (Spec R_cat).Modules ⥤ PresheafOfModulesOfCommRing.{0} (Spec R_cat).presheaf :=
    SheafOfModules.forget _
  let _ : F.LaxMonoidal := SheafOfModules.forgetLaxMonoidal (Spec R_cat).sheaf
  let ms := L₁.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE L.obj U.1 ⊤ hle s)
  let nφ := L₂.moduleSpecΓAddEquiv.symm (j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle φ)
  have hinv_pre : (Scheme.ΓSpecIso R_cat).inv (evSecTensorEquiv L U (s ⊗ₜ φ)) =
      (Scheme.ΓSpecIso R_cat).inv (evSec L U.1 φ s) := by
    have hL : (Scheme.ΓSpecIso R_cat).inv (evSecTensorEquiv L U (s ⊗ₜ φ)) =
        ((tildeSelf (R := R_cat)).hom.app ⊤)
          (tilde.toOpen (ModuleCat.of R R) ⊤ (b₀Iso.hom (ms ⊗ₜ nφ))) :=
      (tildeSelf_hom_app_top_toOpen _).symm
    have hmap : tilde.toOpen (ModuleCat.of R R) ⊤ (b₀Iso.hom (ms ⊗ₜ nφ)) =
        (Φ.hom.app ⊤) (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ)) := by
      have ht := ConcreteCategory.congr_hom
        (tilde.toOpen_map_app (R := R_cat) b₀Iso.hom ⊤) (ms ⊗ₜ nφ)
      simp only [ModuleCat.comp_apply] at ht
      have hfm : (modulesSpecToSheaf.map (tilde.map b₀Iso.hom)).hom.app (op ⊤) (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ)) =
          (Φ.hom.app ⊤) (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ)) := by
        change (((tilde.functor R_cat).map b₀Iso.hom).app ⊤) _ = _
        rw [hΦ]
        rfl
      exact ht.symm.trans hfm
    have hμ := tilde_μ_app_top_toOpen M N ms nφ
    have hm1 : L₁.fromTildeΓ.app ⊤ (tilde.toOpen M ⊤ ms) =
        j.pullbackSectionsLE L.obj U.1 ⊤ hle s := by
      apply L₁.moduleSpecΓAddEquiv.symm.injective
      erw [Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality]
      have ho : (tilde M).moduleSpecΓAddEquiv.symm (tilde.toOpen M ⊤ ms) =
          (tilde.adjunction (R := R_cat)).unit.app M ms := by
        erw [AddEquiv.symm_apply_eq, Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top]
      erw [ho, ← ModuleCat.comp_apply]
      exact ConcreteCategory.congr_hom ((tilde.adjunction (R := R_cat)).right_triangle_components L₁) ms
    have hm2 : L₂.fromTildeΓ.app ⊤ (tilde.toOpen N ⊤ nφ) =
        j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle φ := by
      apply L₂.moduleSpecΓAddEquiv.symm.injective
      erw [Scheme.Modules.Hom.moduleSpecΓAddEquiv_symm_naturality]
      have ho : (tilde N).moduleSpecΓAddEquiv.symm (tilde.toOpen N ⊤ nφ) =
          (tilde.adjunction (R := R_cat)).unit.app N nφ := by
        erw [AddEquiv.symm_apply_eq, Scheme.Modules.moduleSpecΓAddEquiv_toOpen_top]
      erw [ho, ← ModuleCat.comp_apply]
      exact ConcreteCategory.congr_hom ((tilde.adjunction (R := R_cat)).right_triangle_components L₂) nφ
    have hδ := j.δ_app_pullbackSections_μ (M := L.obj) (U := U.1) L.dual.obj s φ
    have hres_tmul : (L₁ ⊗ L₂).presheaf.map (homOfLE hle).op
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (j ⁻¹ᵁ U.1)) L₁ L₂
            (j.pullbackSections L.obj U.1 s ⊗ₜ j.pullbackSections L.dual.obj U.1 φ)) =
        Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁ L₂
          (j.pullbackSectionsLE L.obj U.1 ⊤ hle s ⊗ₜ
            j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle φ) := by
      have h := Scheme.Modules.map_tmulRight L₁ (homOfLE hle)
        (j.pullbackSections L.dual.obj U.1 φ) (j.pullbackSections L.obj U.1 s)
      rw [Scheme.Modules.tmulRight_apply, Scheme.Modules.tmulRight_apply] at h
      erw [← Scheme.Hom.pullbackSectionsLE_apply, ← Scheme.Hom.pullbackSectionsLE_apply] at h
      exact h
    have hpb_ev := j.pullbackSectionsLE_naturality (M := L.obj ⊗ L.dual.obj) (U := U.1)
      (V := ⊤) (hV := hle) (InvertibleSheaf.evaluationDualIso L).hom
      (Scheme.Modules.tmulRight L.obj φ s)
    have hε := j.pullbackObjUnitIso_hom_app_pullbackSections_ε U.1 (evSec L U.1 φ s)
    have hε_le : unitSecEquiv ⊤ ((Scheme.Modules.pullbackObjUnitIso j).hom.app ⊤
          (j.pullbackSectionsLE (𝟙_ S.Modules) U.1 ⊤ hle
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s)))) =
        (Scheme.ΓSpecIso R_cat).inv (evSec L U.1 φ s) := by
      have hnat := PresheafOfModules.naturality_apply
        (Scheme.Modules.pullbackObjUnitIso j).hom.val (homOfLE hle).op
        (j.pullbackSections (𝟙_ S.Modules) U.1
          (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s)))
      have hsec_eq : unitSecEquiv ⊤ ((𝟙_ (Spec R_cat).Modules).val.map (homOfLE hle).op
            ((Scheme.Modules.pullbackObjUnitIso j).hom.val.app (op (j ⁻¹ᵁ U.1))
              (j.pullbackSections (𝟙_ S.Modules) U.1
                (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s))))) =
          (Spec R_cat).presheaf.map (homOfLE hle).op (unitSecEquiv (j ⁻¹ᵁ U.1)
            ((Scheme.Modules.pullbackObjUnitIso j).hom.app (j ⁻¹ᵁ U.1)
              (j.pullbackSections (𝟙_ S.Modules) U.1
                (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s))))) := rfl
      have hl0 : (Scheme.Modules.pullbackObjUnitIso j).hom.app ⊤
            (j.pullbackSectionsLE (𝟙_ S.Modules) U.1 ⊤ hle
              (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s))) =
          (𝟙_ (Spec R_cat).Modules).val.map (homOfLE hle).op
            ((Scheme.Modules.pullbackObjUnitIso j).hom.val.app (op (j ⁻¹ᵁ U.1))
              (j.pullbackSections (𝟙_ S.Modules) U.1
                (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s)))) := by
        erw [Scheme.Hom.pullbackSectionsLE_apply, ← hnat]
        rfl
      rw [hl0, hsec_eq, hε]
      simp only [Scheme.Modules.sectionsFunctor_ε]
      change (Spec R_cat).presheaf.map (homOfLE hle).op (j.app U.1 (evSec L U.1 φ s)) = _
      exact congrArg (fun f : Γ(S, U.1) ⟶ Γ(Spec R_cat, ⊤) ↦ f.hom (evSec L U.1 φ s))
        (fromSpec_appLE_top U.2 hle)
    have hμ_inv : (Functor.LaxMonoidal.μ (Scheme.Modules.pullback j) L.obj L.dual.obj).app ⊤
          (Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁ L₂
            (j.pullbackSectionsLE L.obj U.1 ⊤ hle s ⊗ₜ
              j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle φ)) =
        j.pullbackSectionsLE (L.obj ⊗ L.dual.obj) U.1 ⊤ hle
          (Scheme.Modules.tmulRight L.obj φ s) := by
      have hnat_δ := PresheafOfModules.naturality_apply
        (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) L.obj L.dual.obj).val (homOfLE hle).op
        (j.pullbackSections (L.obj ⊗ L.dual.obj) U.1 (Scheme.Modules.tmulRight L.obj φ s))
      have hδ0 : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) L.obj L.dual.obj).app (j ⁻¹ᵁ U.1)
            (j.pullbackSections (L.obj ⊗ L.dual.obj) U.1 (Scheme.Modules.tmulRight L.obj φ s)) =
          Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor (j ⁻¹ᵁ U.1)) L₁ L₂
            (j.pullbackSections L.obj U.1 s ⊗ₜ j.pullbackSections L.dual.obj U.1 φ) := by
        rw [Scheme.Modules.tmulRight_apply]
        exact hδ
      have hδ' : (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback j) L.obj L.dual.obj).app ⊤
            (j.pullbackSectionsLE (L.obj ⊗ L.dual.obj) U.1 ⊤ hle
              (Scheme.Modules.tmulRight L.obj φ s)) =
          Functor.LaxMonoidal.μ (Scheme.Modules.sectionsFunctor ⊤) L₁ L₂
            (j.pullbackSectionsLE L.obj U.1 ⊤ hle s ⊗ₜ
              j.pullbackSectionsLE L.dual.obj U.1 ⊤ hle φ) := by
        rw [Scheme.Hom.pullbackSectionsLE_apply]
        exact hnat_δ.trans ((congrArg ((L₁ ⊗ L₂).val.map (homOfLE hle).op) hδ0).trans
          hres_tmul)
      rw [← hδ']
      have hdm := Functor.Monoidal.δ_μ (Scheme.Modules.pullback j) L.obj L.dual.obj
      exact ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app ⊤) hdm) _
    have hΦ_eval : (Φ.hom.app ⊤) (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ)) =
        ((tildeSelf (R := R_cat)).inv.app ⊤)
          ((unitSecEquiv ⊤).symm ((Scheme.ΓSpecIso R_cat).inv (evSec L U.1 φ s))) := by
      have htens := congrArg (fun z ↦ (Functor.LaxMonoidal.μ F L₁ L₂).app' (.op ⊤) z)
        (congrArg₂ (· ⊗ₜ[Γ(Spec R_cat, ⊤)] ·) hm1 hm2)
      have hmn : ∀ (a : Γ(tilde M, ⊤)) (b : Γ(tilde N, ⊤)),
          (F.map (L₁.fromTildeΓ ⊗ₘ L₂.fromTildeΓ)).app' (.op ⊤)
            ((Functor.LaxMonoidal.μ F (tilde M) (tilde N)).app' (.op ⊤) (a ⊗ₜ b)) =
          (Functor.LaxMonoidal.μ F L₁ L₂).app' (.op ⊤)
            (L₁.fromTildeΓ.app ⊤ a ⊗ₜ L₂.fromTildeΓ.app ⊤ b) := fun a b ↦ by
        have hnat := Functor.LaxMonoidal.μ_natural F L₁.fromTildeΓ L₂.fromTildeΓ
        have hnat_app := congrArg (fun α : F.obj (tilde M) ⊗ F.obj (tilde N) ⟶
            F.obj (L₁ ⊗ L₂) ↦ α.app' (.op ⊤)) hnat
        exact (ConcreteCategory.congr_hom hnat_app (a ⊗ₜ b)).symm.trans rfl
      have hmd := Functor.Monoidal.μ_δ (tilde.functor R_cat) M N
      have hμ_tilde : ((Functor.Monoidal.μIso (tilde.functor R_cat) M N).inv.app ⊤)
            ((F.map (Functor.LaxMonoidal.μ (tilde.functor R_cat) M N)).app' (.op ⊤)
              ((Functor.LaxMonoidal.μ F (tilde M) (tilde N)).app' (.op ⊤)
                (tilde.toOpen M ⊤ ms ⊗ₜ tilde.toOpen N ⊤ nφ))) =
          ((Functor.LaxMonoidal.μ F (tilde M) (tilde N)).app' (.op ⊤)
            (tilde.toOpen M ⊤ ms ⊗ₜ tilde.toOpen N ⊤ nφ)) :=
        ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app ⊤) hmd) _
      have hΦ_unfold : (Φ.hom.app ⊤) (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ)) =
          (tildeSelf (R := R_cat)).inv.app ⊤
            ((Scheme.Modules.pullbackObjUnitIso j).hom.app ⊤
              (((Scheme.Modules.pullback j).map (InvertibleSheaf.evaluationDualIso L).hom).app ⊤
                ((Functor.LaxMonoidal.μ (Scheme.Modules.pullback j) L.obj L.dual.obj).app ⊤
                  (((@asIso _ _ _ _ L₁.fromTildeΓ ‹_› ⊗ᵢ @asIso _ _ _ _ L₂.fromTildeΓ ‹_›).hom.app ⊤)
                    (((Functor.Monoidal.μIso (tilde.functor R_cat) M N).inv.app ⊤)
                      (tilde.toOpen (M ⊗ N) ⊤ (ms ⊗ₜ nφ))))))) := rfl
      rw [hΦ_unfold]
      erw [← hμ, hμ_tilde]
      erw [hmn _ _, htens]
      have hpb_ev' : ((Scheme.Modules.pullback j).map (InvertibleSheaf.evaluationDualIso L).hom).app ⊤
            (j.pullbackSectionsLE (L.obj ⊗ L.dual.obj) U.1 ⊤ hle
              (Scheme.Modules.tmulRight L.obj φ s)) =
          j.pullbackSectionsLE (𝟙_ S.Modules) U.1 ⊤ hle
            (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U.1) (evSec L U.1 φ s)) := by
        refine hpb_ev.trans (congrArg _ ?_)
        simp only [Scheme.Modules.sectionsFunctor_ε]
        rfl
      erw [hμ_inv, hpb_ev']
      have hε_le' := congrArg (unitSecEquiv ⊤).symm hε_le
      rw [LinearEquiv.symm_apply_apply] at hε_le'
      exact congrArg ((tildeSelf (R := R_cat)).inv.app ⊤) hε_le'
    rw [hL, hmap, hΦ_eval]
    have hti := (tildeSelf (R := R_cat)).inv_hom_id
    exact congrArg (unitSecEquiv ⊤) (ConcreteCategory.congr_hom (congrArg (fun α ↦ α.app ⊤) hti) _)
  exact ((Scheme.ΓSpecIso R_cat).commRingCatIsoToRingEquiv.symm.injective) hinv_pre

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
