module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeLinPowerIso
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms
import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.SheafLinTransport
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.Topology.Sheaves.Cohomology.Instances

/-!
# `H¹`-Killing `|G|`-Power Equivariant Rescaling for `SheafLinearization`

Proves the `H¹`-killing `|G|`-power theorem turning any (non-equivariant) isomorphism
`e : ℒ₁ ≅ ℒ₂` between `G`-linearized invertible sheaves on an arbitrary scheme `U` (not assumed
connected, reduced, or Noetherian) into a strictly `G`-equivariant isomorphism of `|G|`-th powers:
1. `isIso_sheafLinearization_β`: every `L : SheafLinearization σU ℳ` has `IsIso (L.β g)`.
2. `lineBundleClass_invariant_of_linearization`: automatic `G`-invariance of `LineBundleClass.mk ω`.
3. `linCocycle L₁ L₂ e : G → Γ(U, ⊤)ˣ`: exact 1-cocycle `γ (g₁ * g₂) = γ g₁ * (g₁ • γ g₂)`.
4. `equivTensorPowCard L₁ L₂ e` & `linearizationEquiv_equivTensorPowCard`: rescales
   `TauCeti.tensorPowMapIso e (Fintype.card G)` by `u := ∏ h : G, γ h ∈ Γ(U, ⊤)ˣ`, proving
   `LinearizationEquiv (L₁.tensorPow |G|) (L₂.tensorPow |G|)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  Opposite TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
open scoped Classical TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover

section LinearizationIsIso

/-- Every structure morphism `L.β g` of a `SheafLinearization` is automatically an isomorphism. -/
theorem isIso_sheafLinearization_β {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (g : G) : IsIso (L.β g) := by
  have h1 : IsIso (L.β 1) := by
    rw [L.hβ_one]
    exact IsIso.comp_isIso
  have h1mul (x : G) : IsIso (L.β (x * x⁻¹)) := by
    rw [mul_inv_cancel]
    exact h1
  have hright (x : G) : ∃ r : ℳ ⟶ (Scheme.Modules.pullback (σU x⁻¹).asIso.hom).obj ℳ,
      r ≫ L.β x = 𝟙 ℳ := by
    have : IsIso (L.β (x * x⁻¹)) := h1mul x
    refine ⟨inv (L.β (x * x⁻¹)) ≫
        (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU x x⁻¹)).hom.app ℳ ≫
        (Scheme.Modules.pullbackComp (σU x⁻¹).asIso.hom (σU (x⁻¹)⁻¹).asIso.hom).inv.app ℳ ≫
        (Scheme.Modules.pullback (σU x⁻¹).asIso.hom).map (L.β x⁻¹), ?_⟩
    simp only [Category.assoc]
    rw [← L.hβ_mul x x⁻¹, IsIso.inv_hom_id]
  obtain ⟨r', hr'⟩ := hright g⁻¹
  have hmap_r' : (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map r' ≫
      (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (L.β g⁻¹) = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hr', CategoryTheory.Functor.map_id]
  have hepi_map : Epi ((Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (L.β g⁻¹)) :=
    ⟨fun _ _ hab ↦ by
      have h := congrArg ((Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map r' ≫ ·) hab
      simpa only [← Category.assoc, hmap_r', Category.id_comp] using h⟩
  have : IsIso (L.β (g * g⁻¹)) := h1mul g
  let α : ℳ ⟶ (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).obj ℳ :=
    inv (L.β (g * g⁻¹)) ≫
      (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g g⁻¹)).hom.app ℳ ≫
      (Scheme.Modules.pullbackComp (σU g⁻¹).asIso.hom (σU (g⁻¹)⁻¹).asIso.hom).inv.app ℳ ≫
      (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (L.β g⁻¹)
  have hαβ : α ≫ L.β g = 𝟙 ℳ := by
    dsimp only [α]; simp only [Category.assoc]; rw [← L.hβ_mul g g⁻¹, IsIso.inv_hom_id]
  have hepi_α : Epi α := by
    dsimp only [α]
    infer_instance
  have hβα : L.β g ≫ α = 𝟙 _ := (cancel_epi α).mp (by
    rw [← Category.assoc, hαβ, Category.id_comp, Category.comp_id])
  exact ⟨⟨α, hβα, hαβ⟩⟩

/-- Any invertible sheaf equipped with a `SheafLinearization` automatically has `G`-invariant
`LineBundleClass`. -/
theorem lineBundleClass_invariant_of_linearization {U : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj) (g : G) :
    LineBundleClass.pullback (σU g⁻¹).asIso.hom (LineBundleClass.mk ω) = LineBundleClass.mk ω :=
  BoundaryFrame.SheafLinearization.lineBundleClass_invariant L (isIso_sheafLinearization_β L) g

end LinearizationIsIso

section GlobalSmulTensor

private lemma globalSectionsSmul_tensor_left {X : Scheme.{0}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    𝟙 M ⊗ₘ N.globalSectionsSmul r = (M ⊗ N).globalSectionsSmul r := by
  apply TauCeti.SheafOfModules.tensor_hom_ext
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  let _ : CommRing (X.ringCatSheaf.obj.obj U) := inferInstanceAs (CommRing (X.presheaf.obj U))
  let Ff := _root_.SheafOfModules.forget X.ringCatSheaf
  have hnat := congrArg (fun α : Ff.obj M ⊗ Ff.obj N ⟶ Ff.obj (M ⊗ N) ↦
      (α.app U).hom (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n))
    (Functor.LaxMonoidal.μ_natural Ff (𝟙 M) (N.globalSectionsSmul r))
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp] at hnat
  change (ModuleCat.Hom.hom ((Functor.LaxMonoidal.μ Ff M N).app U ≫
      (Ff.map (𝟙 M ⊗ₘ N.globalSectionsSmul r)).app U)) (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n) = _
  rw [ModuleCat.hom_comp, LinearMap.coe_comp]; dsimp only [Function.comp] at hnat ⊢; rw [← hnat]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      (m ⊗ₜ[Γ(X, U.unop)] (N.globalSectionsSmul r).app U.unop n) =
    (((M ⊗ N).globalSectionsSmul r).app U.unop)
      (((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n))
  rw [globalSectionsSmul_app, globalSectionsSmul_app]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      (m ⊗ₜ[Γ(X, U.unop)] ((X.presheaf.map U.unop.leTop.op r) • n)) =
    (X.presheaf.map U.unop.leTop.op r) •
      ((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n)
  erw [TensorProduct.tmul_smul, LinearMap.map_smul]

private lemma globalSectionsSmul_tensor_right {X : Scheme.{0}} (M N : X.Modules) (r : Γ(X, ⊤)) :
    M.globalSectionsSmul r ⊗ₘ 𝟙 N = (M ⊗ N).globalSectionsSmul r := by
  apply TauCeti.SheafOfModules.tensor_hom_ext
  ext U : 1
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro m n
  let _ : CommRing (X.ringCatSheaf.obj.obj U) := inferInstanceAs (CommRing (X.presheaf.obj U))
  let Ff := _root_.SheafOfModules.forget X.ringCatSheaf
  have hnat := congrArg (fun α : Ff.obj M ⊗ Ff.obj N ⟶ Ff.obj (M ⊗ N) ↦
      (α.app U).hom (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n))
    (Functor.LaxMonoidal.μ_natural Ff (M.globalSectionsSmul r) (𝟙 N))
  simp only [PresheafOfModules.comp_app, ModuleCat.hom_comp, LinearMap.coe_comp] at hnat
  change (ModuleCat.Hom.hom ((Functor.LaxMonoidal.μ Ff M N).app U ≫
      (Ff.map (M.globalSectionsSmul r ⊗ₘ 𝟙 N)).app U)) (m ⊗ₜ[X.ringCatSheaf.obj.obj U] n) = _
  rw [ModuleCat.hom_comp, LinearMap.coe_comp]; dsimp only [Function.comp] at hnat ⊢; rw [← hnat]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      ((M.globalSectionsSmul r).app U.unop m ⊗ₜ[Γ(X, U.unop)] n) =
    (((M ⊗ N).globalSectionsSmul r).app U.unop)
      (((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n))
  rw [globalSectionsSmul_app, globalSectionsSmul_app]
  change ((Functor.LaxMonoidal.μ Ff M N).app U).hom
      (((X.presheaf.map U.unop.leTop.op r) • m) ⊗ₜ[Γ(X, U.unop)] n) =
    (X.presheaf.map U.unop.leTop.op r) •
      ((Functor.LaxMonoidal.μ Ff M N).app U).hom (m ⊗ₜ[Γ(X, U.unop)] n)
  erw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, LinearMap.map_smul]

private lemma globalSectionsSmul_tensor_both {X : Scheme.{0}} (M N : X.Modules) (r₁ r₂ : Γ(X, ⊤)) :
    M.globalSectionsSmul r₁ ⊗ₘ N.globalSectionsSmul r₂ = (M ⊗ N).globalSectionsSmul (r₁ * r₂) := by
  have hsplit : M.globalSectionsSmul r₁ ⊗ₘ N.globalSectionsSmul r₂ =
      (M.globalSectionsSmul r₁ ⊗ₘ 𝟙 N) ≫ (𝟙 M ⊗ₘ N.globalSectionsSmul r₂) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [hsplit, globalSectionsSmul_tensor_right, globalSectionsSmul_tensor_left,
    ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]

end GlobalSmulTensor

section CocycleAndPowerRescaling

variable {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}

/-- Left action of `g : G` on `Γ(U, ⊤)` via `(σU g⁻¹).asIso.hom.appTop`. -/
def globalSectionsAct (σU : G →* Aut U) (g : G) : Γ(U, ⊤) →+* Γ(U, ⊤) :=
  (σU g⁻¹).asIso.hom.appTop.hom

lemma globalSectionsAct_mul (σU : G →* Aut U) (g₁ g₂ : G) (r : Γ(U, ⊤)) :
    globalSectionsAct σU (g₁ * g₂) r = globalSectionsAct σU g₁ (globalSectionsAct σU g₂ r) := by
  have h := congrArg (fun f : U ⟶ U ↦ f.appTop.hom r) (aut_inv_mul_hom σU g₁ g₂)
  simpa only [globalSectionsAct, Scheme.Hom.comp_appTop, CommRingCat.hom_comp,
    RingHom.coe_comp, Function.comp_apply] using h

/-- Equivariance defect automorphism of `ℒ₂.obj` for `e : ℒ₁ ≅ ℒ₂` at `g : G`. -/
def linCocycleAut {ℒ₁ ℒ₂ : InvertibleSheaf U} (L₁ : SheafLinearization σU ℒ₁.obj)
    (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) (g : G) : Aut ℒ₂.obj :=
  letI : IsIso (L₁.β g) := isIso_sheafLinearization_β L₁ g
  letI : IsIso (L₂.β g) := isIso_sheafLinearization_β L₂ g
  let e_mod : ℒ₁.obj ≅ ℒ₂.obj := (SheafOfModules.isInvertible U).ι.mapIso e
  Aut.of (e_mod.symm ≪≫ (asIso (L₁.β g)).symm ≪≫
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).mapIso e_mod ≪≫ asIso (L₂.β g))

/-- Equivariance 1-cocycle `γ : G → Γ(U, ⊤)ˣ` attached to `e : ℒ₁ ≅ ℒ₂`. -/
def linCocycle {ℒ₁ ℒ₂ : InvertibleSheaf U} (L₁ : SheafLinearization σU ℒ₁.obj)
    (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) (g : G) : Γ(U, ⊤)ˣ :=
  letI : ℒ₂.obj.IsInvertible := ℒ₂.property
  (Scheme.Modules.unitsGlobalSectionsMulEquivAut ℒ₂.obj).symm (linCocycleAut L₁ L₂ e g)

/-- Defining twisted equivariance equation for `linCocycle L₁ L₂ e`. -/
theorem linCocycle_spec {ℒ₁ ℒ₂ : InvertibleSheaf U} (L₁ : SheafLinearization σU ℒ₁.obj)
    (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) (g : G) :
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map e.hom.hom ≫ L₂.β g =
      L₁.β g ≫ e.hom.hom ≫ ℒ₂.obj.globalSectionsSmul (linCocycle L₁ L₂ e g : Γ(U, ⊤)) := by
  let : ℒ₂.obj.IsInvertible := ℒ₂.property
  have : IsIso (L₁.β g) := isIso_sheafLinearization_β L₁ g
  have : IsIso (L₂.β g) := isIso_sheafLinearization_β L₂ g
  rw [linCocycle, Scheme.Modules.globalSectionsSmul_unitsGlobalSectionsMulEquivAut_symm]
  dsimp only [linCocycleAut, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    asIso_inv, asIso_hom]
  change _ = L₁.β g ≫ e.hom.hom ≫ e.inv.hom ≫ inv (L₁.β g) ≫
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map e.hom.hom ≫ L₂.β g
  have he : e.hom.hom ≫ e.inv.hom = 𝟙 ℒ₁.obj := congrArg (·.hom) e.hom_inv_id
  rw [← Category.assoc e.hom.hom e.inv.hom, he, Category.id_comp,
    ← Category.assoc (L₁.β g) (inv (L₁.β g)), IsIso.hom_inv_id, Category.id_comp]

/-- 1-cocycle identity `γ (g₁ * g₂) = γ g₁ * (g₁ • γ g₂)` in `Γ(U, ⊤)`. -/
theorem linCocycle_mul_val {ℒ₁ ℒ₂ : InvertibleSheaf U} (L₁ : SheafLinearization σU ℒ₁.obj)
    (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) (g₁ g₂ : G) :
    (linCocycle L₁ L₂ e (g₁ * g₂) : Γ(U, ⊤)) =
      (linCocycle L₁ L₂ e g₁ : Γ(U, ⊤)) *
        globalSectionsAct σU g₁ (linCocycle L₁ L₂ e g₂ : Γ(U, ⊤)) := by
  let : ℒ₂.obj.IsInvertible := ℒ₂.property
  have : IsIso (L₁.β (g₁ * g₂)) := isIso_sheafLinearization_β L₁ (g₁ * g₂)
  have : IsIso e.hom.hom := ((SheafOfModules.isInvertible U).ι.mapIso e).isIso_hom
  have : IsIso (L₁.β (g₁ * g₂) ≫ e.hom.hom) := IsIso.comp_isIso
  apply Scheme.Modules.globalSectionsSmul_injective ℒ₂.obj
  rw [← cancel_epi (L₁.β (g₁ * g₂) ≫ e.hom.hom), Category.assoc, Category.assoc,
    ← linCocycle_spec L₁ L₂ e (g₁ * g₂)]
  rw [L₂.hβ_mul g₁ g₂, L₁.hβ_mul g₁ g₂]
  have h1 := (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom.naturality e.hom.hom
  have h2 := (Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv.naturality
    e.hom.hom
  dsimp only [Functor.comp_obj, Functor.comp_map] at h2
  rw [← Category.assoc ((Scheme.Modules.pullback (σU (g₁ * g₂)⁻¹).asIso.hom).map e.hom.hom), h1,
    Category.assoc, ← Category.assoc ((Scheme.Modules.pullback _).map e.hom.hom), h2]
  simp only [Category.assoc]
  refine congrArg ((Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom.app ℒ₁.obj ≫
    (Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv.app ℒ₁.obj ≫ ·) ?_
  rw [← Category.assoc ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map _),
    ← CategoryTheory.Functor.map_comp, linCocycle_spec L₁ L₂ e g₂,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  refine congrArg ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (L₁.β g₂) ≫ ·) ?_
  rw [Scheme.Modules.pullback_map_globalSectionsSmul,
    Scheme.Modules.globalSectionsSmul_naturality,
    ← Category.assoc ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map e.hom.hom),
    linCocycle_spec L₁ L₂ e g₁, Category.assoc, Category.assoc,
    ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]
  rfl

private lemma tensor_linCocycle {ℳ₁ ℳ₂ 𝒩₁ 𝒩₂ : U.Modules}
    {L₁ : SheafLinearization σU ℳ₁} {L₂ : SheafLinearization σU ℳ₂}
    {K₁ : SheafLinearization σU 𝒩₁} {K₂ : SheafLinearization σU 𝒩₂}
    {φ : ℳ₁ ⟶ ℳ₂} {ψ : 𝒩₁ ⟶ 𝒩₂} {r₁ r₂ : Γ(U, ⊤)} {g : G}
    (hφ : (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map φ ≫ L₂.β g =
      L₁.β g ≫ φ ≫ ℳ₂.globalSectionsSmul r₁)
    (hψ : (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map ψ ≫ K₂.β g =
      K₁.β g ≫ ψ ≫ 𝒩₂.globalSectionsSmul r₂) :
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (φ ⊗ₘ ψ) ≫ (L₂.tensor K₂).β g =
      (L₁.tensor K₁).β g ≫ (φ ⊗ₘ ψ) ≫ (ℳ₂ ⊗ 𝒩₂).globalSectionsSmul (r₁ * r₂) := by
  set F := Scheme.Modules.pullback (σU g⁻¹).asIso.hom
  change F.map (φ ⊗ₘ ψ) ≫ Functor.OplaxMonoidal.δ F ℳ₂ 𝒩₂ ≫ (L₂.β g ⊗ₘ K₂.β g) =
    (Functor.OplaxMonoidal.δ F ℳ₁ 𝒩₁ ≫ (L₁.β g ⊗ₘ K₁.β g)) ≫ (φ ⊗ₘ ψ) ≫
      (ℳ₂ ⊗ 𝒩₂).globalSectionsSmul (r₁ * r₂)
  rw [← Category.assoc (F.map _), ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
    tensorHom_comp_tensorHom, hφ, hψ, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    Category.assoc, globalSectionsSmul_tensor_both]

/-- `TauCeti.tensorPowMapIso e k` satisfies the twisted equivariance equation with `γ(g)^k`. -/
theorem tensorPowMapIso_linCocycle {ℒ₁ ℒ₂ : InvertibleSheaf U} (L₁ : SheafLinearization σU ℒ₁.obj)
    (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) (k : ℕ) (g : G) :
    (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (TauCeti.tensorPowMapIso e k).hom.hom ≫
        (L₂.tensorPow k).β g =
      (L₁.tensorPow k).β g ≫ (TauCeti.tensorPowMapIso e k).hom.hom ≫
        (TauCeti.tensorPow ℒ₂ k).obj.globalSectionsSmul ((linCocycle L₁ L₂ e g : Γ(U, ⊤)) ^ k) := by
  induction k with
  | zero =>
    rw [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero, pow_zero,
      Scheme.Modules.globalSectionsSmul_one, Category.comp_id]
    exact linearizationEquiv_id (SheafLinearization.unit σU) g
  | succ k ih =>
    rw [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ, pow_succ']
    rw [TauCeti.tensorPowMapIso_hom] at ih
    exact tensor_linCocycle (linCocycle_spec L₁ L₂ e g) ih

/-- Rescaling global unit `u := ∏ h : G, γ h ∈ Γ(U, ⊤)ˣ` killing `[γ] ^ |G|` in `H¹(G, Γ(U, ⊤)ˣ)`. -/
def linCocycleNormUnit [Fintype G] {ℒ₁ ℒ₂ : InvertibleSheaf U}
    (L₁ : SheafLinearization σU ℒ₁.obj) (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) :
    Γ(U, ⊤)ˣ :=
  ∏ h : G, linCocycle L₁ L₂ e h

theorem linCocycle_pow_card_mul_act [Fintype G] {ℒ₁ ℒ₂ : InvertibleSheaf U}
    (L₁ : SheafLinearization σU ℒ₁.obj) (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂)
    (g : G) :
    (linCocycle L₁ L₂ e g : Γ(U, ⊤)) ^ Fintype.card G *
        globalSectionsAct σU g (linCocycleNormUnit L₁ L₂ e : Γ(U, ⊤)) =
      (linCocycleNormUnit L₁ L₂ e : Γ(U, ⊤)) := by
  dsimp only [linCocycleNormUnit]
  have hval : ((∏ h : G, linCocycle L₁ L₂ e h : Γ(U, ⊤)ˣ) : Γ(U, ⊤)) =
      ∏ h : G, (linCocycle L₁ L₂ e h : Γ(U, ⊤)) :=
    map_prod (Units.coeHom Γ(U, ⊤)) _ _
  rw [hval, map_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp_rw [← linCocycle_mul_val L₁ L₂ e g]
  exact Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun _ ↦ rfl

/-- **General `H¹`-Killing `|G|`-Power Isomorphism:** rescales `e^{⊗ |G|}` by
`linCocycleNormUnit L₁ L₂ e ∈ Γ(U, ⊤)ˣ` to obtain a strictly `G`-equivariant isomorphism
`ℒ₁^{⊗ |G|} ≅ ℒ₂^{⊗ |G|}` for ANY scheme `U`, finite group `G`, and `e : ℒ₁ ≅ ℒ₂`. -/
def equivTensorPowCard [Fintype G] {ℒ₁ ℒ₂ : InvertibleSheaf U}
    (L₁ : SheafLinearization σU ℒ₁.obj) (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) :
    TauCeti.tensorPow ℒ₁ (Fintype.card G) ≅ TauCeti.tensorPow ℒ₂ (Fintype.card G) :=
  let u := linCocycleNormUnit L₁ L₂ e
  letI : IsIso ((TauCeti.tensorPow ℒ₂ (Fintype.card G)).obj.globalSectionsSmul (u : Γ(U, ⊤))) :=
    Scheme.Modules.isIso_globalSectionsSmul_units _ u
  TauCeti.tensorPowMapIso e (Fintype.card G) ≪≫
    ObjectProperty.isoMk _ (asIso ((TauCeti.tensorPow ℒ₂ (Fintype.card G)).obj.globalSectionsSmul
      (u : Γ(U, ⊤))))

/-- **`H¹`-Killing Equivariance Theorem:** `equivTensorPowCard L₁ L₂ e` is strictly
`G`-equivariant (`LinearizationEquiv (L₁.tensorPow |G|) (L₂.tensorPow |G|)`). -/
theorem linearizationEquiv_equivTensorPowCard [Fintype G] {ℒ₁ ℒ₂ : InvertibleSheaf U}
    (L₁ : SheafLinearization σU ℒ₁.obj) (L₂ : SheafLinearization σU ℒ₂.obj) (e : ℒ₁ ≅ ℒ₂) :
    LinearizationEquiv (L₁.tensorPow (Fintype.card G)) (L₂.tensorPow (Fintype.card G))
      (equivTensorPowCard L₁ L₂ e).hom.hom := by
  intro g
  set u := linCocycleNormUnit L₁ L₂ e
  change (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map
        ((TauCeti.tensorPowMapIso e (Fintype.card G)).hom.hom ≫
          (TauCeti.tensorPow ℒ₂ (Fintype.card G)).obj.globalSectionsSmul (u : Γ(U, ⊤))) ≫
        (L₂.tensorPow (Fintype.card G)).β g =
      (L₁.tensorPow (Fintype.card G)).β g ≫
        (TauCeti.tensorPowMapIso e (Fintype.card G)).hom.hom ≫
        (TauCeti.tensorPow ℒ₂ (Fintype.card G)).obj.globalSectionsSmul (u : Γ(U, ⊤))
  rw [CategoryTheory.Functor.map_comp, Category.assoc,
    Scheme.Modules.pullback_map_globalSectionsSmul,
    Scheme.Modules.globalSectionsSmul_naturality,
    ← Category.assoc ((Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map _),
    tensorPowMapIso_linCocycle L₁ L₂ e (Fintype.card G) g,
    Category.assoc, Category.assoc, ← Scheme.Modules.globalSectionsSmul_mul, mul_comm]
  exact congrArg (fun r ↦ (L₁.tensorPow (Fintype.card G)).β g ≫
    (TauCeti.tensorPowMapIso e (Fintype.card G)).hom.hom ≫
    (TauCeti.tensorPow ℒ₂ (Fintype.card G)).obj.globalSectionsSmul r)
    (linCocycle_pow_card_mul_act L₁ L₂ e g)

end CocycleAndPowerRescaling

end Lib.HilbertModularForms.Silliman.ConstTerm.OrbitCover
