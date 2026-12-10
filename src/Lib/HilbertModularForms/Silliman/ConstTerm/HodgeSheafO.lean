module

public import Lib.HilbertModularForms.Geometry.Engine.InvariantOpenQuotient
public import Lib.HilbertModularForms.Silliman.ConstTerm.CodimTwoReflexiveCoherence
public import Lib.HilbertModularForms.Silliman.ConstTerm.CommonFrontier
public import Lib.HilbertModularForms.Silliman.ConstTerm.LevelCoverUnr
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormalCodimTwo
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity
import Lib.HilbertModularForms.Silliman.ConstTerm.MuNOrbitCoverGlobal
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-!
# `G`-Linearized Hodge Sheaf `ω_{U'}` and Coherent `H₁`-Invariant Sheaves `ℰ_O`, `ℰ(R')`

Builds the coherent odd-weight modular sheaf tower on `Y_base = quotient L.σY'` and its flat base
change to `Y_{R'}` without assuming global trivializations of `ω` or inverting `|G|`:
1. `SheafLinearization σU ℳ`: pullback `G`-linearization `β g : (σU g⁻¹)^* ℳ ⟶ ℳ` with identity
   and cocycle laws.
2. `SheafLinearization.unit`, `.tensor`, and `.tensorPow`: monoidal tensor-power closure yielding a
   canonical `G`-linearization on `(TauCeti.tensorPow ω k).obj` for every `k : ℕ`.
3. `SheafLinearization.pushforwardAction`: pushes any `G`-linearized sheaf along a `G`-invariant
   morphism `f : U ⟶ Y_base` to a `G →* CategoryTheory.End ((pushforward f).obj ℳ)`.
4. `S7HodgeSheafOData L Q`: from a `G`-linearized invertible sheaf `ω` on a `G`-invariant dense
   codim-`≥ 2` open `U' ⊆ L.Y'`, constructs coherent `ℰ_O r := (π_* (U'.ι_* ω^{⊗ (2r+1)}))^{H₁}`
   with residual `NarrowRayClassGroup 𝔫`-action `ρℰ_O r`, and flat base change `ℰ_R'` with
   automatic `IsQuasicoherent`, `IsFiniteType`, and `ρℰ_R'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_O'_extRing MvPolynomial.gradedAlgebra

section Linearization

lemma aut_inv_one_hom {U : Scheme.{0}} {G : Type} [Group G] (σU : G →* Aut U) :
    (σU (1 : G)⁻¹).asIso.hom = 𝟙 U := by
  rw [inv_one, map_one, Aut.one_asIso]; rfl

lemma aut_inv_mul_hom {U : Scheme.{0}} {G : Type} [Group G] (σU : G →* Aut U) (g₁ g₂ : G) :
    (σU (g₁ * g₂)⁻¹).asIso.hom = (σU g₁⁻¹).asIso.hom ≫ (σU g₂⁻¹).asIso.hom := by
  rw [mul_inv_rev, map_mul, Aut.mul_asIso]; rfl

/-- `G`-linearization on a sheaf of modules `ℳ` over a scheme `U` with `G`-action `σU : G →* Aut U`,
given by pullback morphisms `β g : (σU g⁻¹)^* ℳ ⟶ ℳ` satisfying identity and 1-cocycle laws. -/
structure SheafLinearization {U : Scheme.{0}} {G : Type} [Group G] (σU : G →* Aut U)
    (ℳ : U.Modules) : Type 1 where
  β : ∀ g : G, (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).obj ℳ ⟶ ℳ
  hβ_one : β 1 = (Scheme.Modules.pullbackCongr (aut_inv_one_hom σU)).hom.app ℳ ≫
    (Scheme.Modules.pullbackId U).hom.app ℳ
  hβ_mul : ∀ g₁ g₂ : G,
    β (g₁ * g₂) =
      (Scheme.Modules.pullbackCongr (aut_inv_mul_hom σU g₁ g₂)).hom.app ℳ ≫
      (Scheme.Modules.pullbackComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).inv.app ℳ ≫
      (Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (β g₂) ≫ β g₁

private lemma pullbackCongr_δ {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g) (M N : Y.Modules) :
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) M N ≫
        ((Scheme.Modules.pullbackCongr h).hom.app M ⊗ₘ (Scheme.Modules.pullbackCongr h).hom.app N) =
      (Scheme.Modules.pullbackCongr h).hom.app (M ⊗ N) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback g) M N := by
  subst h
  simp [Scheme.Modules.pullbackCongr]

/-- Canonical `G`-linearization on the structure sheaf `𝟙_ U.Modules`. -/
def SheafLinearization.unit {U : Scheme.{0}} {G : Type} [Group G] (σU : G →* Aut U) :
    SheafLinearization σU (𝟙_ U.Modules) where
  β g := (Scheme.Modules.pullbackObjUnitIso (σU g⁻¹).asIso.hom).hom
  hβ_one := by
    rw [← Scheme.Modules.pullbackObjUnitIso_congr (aut_inv_one_hom σU),
      Scheme.Modules.pullbackObjUnitIso_id]
  hβ_mul g₁ g₂ := by
    rw [← Scheme.Modules.pullbackObjUnitIso_congr (aut_inv_mul_hom σU g₁ g₂),
      ← Scheme.Modules.pullbackObjUnitIso_comp]

private lemma pullbackCongr_hom_eq_inv {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (ℳ : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app ℳ = (Scheme.Modules.pullbackCongr h.symm).inv.app ℳ := by
  subst h; rfl

/-- Tensor product of two `G`-linearizations. -/
def SheafLinearization.tensor {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ : U.Modules} (L₁ : SheafLinearization σU ℳ₁) (L₂ : SheafLinearization σU ℳ₂) :
    SheafLinearization σU (ℳ₁ ⊗ ℳ₂) where
  β g := Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (σU g⁻¹).asIso.hom) ℳ₁ ℳ₂ ≫
    (L₁.β g ⊗ₘ L₂.β g)
  hβ_one := by
    rw [L₁.hβ_one, L₂.hβ_one, ← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc,
      pullbackCongr_δ (aut_inv_one_hom σU) ℳ₁ ℳ₂, Category.assoc, Scheme.Modules.pullback_id_δ]
  hβ_mul g₁ g₂ := by
    rw [L₁.hβ_mul g₁ g₂, L₂.hβ_mul g₁ g₂]
    simp only [← MonoidalCategory.tensorHom_comp_tensorHom, ← Category.assoc]
    rw [pullbackCongr_δ (aut_inv_mul_hom σU g₁ g₂) ℳ₁ ℳ₂]
    simp only [Category.assoc]
    congr 1
    rw [Scheme.Modules.pullback_comp_δ]
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc ((Scheme.Modules.pullbackComp _ _).hom.app ℳ₁ ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, Iso.hom_inv_id_app, Iso.hom_inv_id_app]
    dsimp only [CategoryTheory.Functor.comp_obj]
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp,
      ← Category.assoc (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom) _ _),
      Functor.OplaxMonoidal.δ_natural]
    simp only [Category.assoc, CategoryTheory.Functor.map_comp]

/-- Induced `G`-linearization on every tensor power `(TauCeti.tensorPow ω k).obj`. -/
def SheafLinearization.tensorPow {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj) :
    ∀ k : ℕ, SheafLinearization σU (TauCeti.tensorPow ω k).obj
  | 0 => SheafLinearization.unit σU
  | k + 1 => SheafLinearization.tensor L (L.tensorPow k)

private lemma homEquiv_pullbackCongr_id {U : Scheme.{0}} {f : U ⟶ U} (hf : f = 𝟙 U)
    (ℳ : U.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv ℳ ℳ
        ((Scheme.Modules.pullbackCongr hf).hom.app ℳ ≫ (Scheme.Modules.pullbackId U).hom.app ℳ) =
      (Scheme.Modules.pushforwardId U).inv.app ℳ ≫
        (Scheme.Modules.pushforwardCongr hf.symm).hom.app ℳ := by
  subst hf
  have hpc : (Scheme.Modules.pullbackCongr (rfl : 𝟙 U = 𝟙 U)).hom.app ℳ = 𝟙 _ := rfl
  have hfc : (Scheme.Modules.pushforwardCongr (rfl : 𝟙 U = 𝟙 U)).hom.app ℳ = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro W
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
    exact ℳ.presheaf.map_id _
  rw [hpc, hfc, Category.id_comp, Category.comp_id, Adjunction.homEquiv_unit,
    ← CategoryTheory.unit_conjugateEquiv Adjunction.id,
    Scheme.Modules.conjugateEquiv_pullbackId_hom]
  rfl

private lemma pushforward_act_one {U Y : Scheme.{0}} {t : U ⟶ U} (ht : t = 𝟙 U)
    (f : U ⟶ Y) (hf : t ≫ f = f) (ℳ : U.Modules) :
    (Scheme.Modules.pushforward f).map
        ((Scheme.Modules.pushforwardId U).inv.app ℳ ≫
          (Scheme.Modules.pushforwardCongr ht.symm).hom.app ℳ) ≫
      (Scheme.Modules.pushforwardComp t f).hom.app ℳ ≫
      (Scheme.Modules.pushforwardCongr hf).hom.app ℳ = 𝟙 ((Scheme.Modules.pushforward f).obj ℳ) := by
  subst ht
  have hfc : (Scheme.Modules.pushforwardCongr (rfl : 𝟙 U = 𝟙 U)).hom.app ℳ = 𝟙 _ := by
    apply Scheme.Modules.hom_ext; intro V
    simp only [Scheme.Modules.pushforwardCongr_hom_app_app, Scheme.Modules.Hom.id_app]
    exact ℳ.presheaf.map_id _
  rw [hfc, Category.comp_id]
  apply Scheme.Modules.hom_ext; intro W
  apply ConcreteCategory.hom_ext; intro s
  rw [pushforward_composite_app, Scheme.Modules.pushforwardId_inv_app_app]
  simp only [eqToHom_op, eqToHom_map]
  rfl

/-- Pushforward `G`-action on `(pushforward f).obj ℳ` along a `G`-invariant morphism `f : U ⟶ Y`. -/
def SheafLinearization.pushforwardAction {U Y : Scheme.{0}} {G : Type} [Group G]
    {σU : G →* Aut U} {ℳ : U.Modules} (L : SheafLinearization σU ℳ)
    (f : U ⟶ Y) (hf : ∀ g : G, (σU g).asIso.hom ≫ f = f) :
    G →* CategoryTheory.End ((Scheme.Modules.pushforward f).obj ℳ) :=
  let α : ∀ g : G, ℳ ⟶ (Scheme.Modules.pushforward (σU g⁻¹).asIso.hom).obj ℳ := fun g ↦
    (Scheme.Modules.pullbackPushforwardAdjunction (σU g⁻¹).asIso.hom).homEquiv ℳ ℳ (L.β g)
  let act : ∀ g : G, (Scheme.Modules.pushforward f).obj ℳ ⟶ (Scheme.Modules.pushforward f).obj ℳ :=
    fun g ↦ (Scheme.Modules.pushforward f).map (α g) ≫
      (Scheme.Modules.pushforwardComp (σU g⁻¹).asIso.hom f).hom.app ℳ ≫
      (Scheme.Modules.pushforwardCongr (hf g⁻¹)).hom.app ℳ
  { toFun := fun g ↦ End.of (act g)
    map_one' := End.ext <| by
      change act 1 = 𝟙 _
      dsimp only [act]
      have hα1 : α 1 = (Scheme.Modules.pushforwardId U).inv.app ℳ ≫
          (Scheme.Modules.pushforwardCongr (aut_inv_one_hom σU).symm).hom.app ℳ := by
        dsimp only [α]; rw [L.hβ_one]; exact homEquiv_pullbackCongr_id (aut_inv_one_hom σU) ℳ
      rw [hα1]
      exact pushforward_act_one (aut_inv_one_hom σU) f (hf 1⁻¹) ℳ
    map_mul' := fun g₁ g₂ ↦ End.ext <| by
      change act (g₁ * g₂) = act g₂ ≫ act g₁
      have hα_mul : α (g₁ * g₂) =
          α g₂ ≫ (Scheme.Modules.pushforward (σU g₂⁻¹).asIso.hom).map (α g₁) ≫
          (Scheme.Modules.pushforwardComp (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom).hom.app ℳ ≫
          (Scheme.Modules.pushforwardCongr (aut_inv_mul_hom σU g₁ g₂).symm).hom.app ℳ := by
        dsimp only [α]
        rw [L.hβ_mul g₁ g₂, pullbackCongr_hom_eq_inv (aut_inv_mul_hom σU g₁ g₂) ℳ,
          homEquiv_pullbackComp_congr (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom
            (σU (g₁ * g₂)⁻¹).asIso.hom (aut_inv_mul_hom σU g₁ g₂).symm ℳ ℳ]
        have hcomp_eq :
            (((Scheme.Modules.pullbackPushforwardAdjunction (σU g₂⁻¹).asIso.hom).comp
              (Scheme.Modules.pullbackPushforwardAdjunction (σU g₁⁻¹).asIso.hom)).homEquiv ℳ ℳ)
              ((Scheme.Modules.pullback (σU g₁⁻¹).asIso.hom).map (L.β g₂) ≫ L.β g₁) =
            α g₂ ≫ (Scheme.Modules.pushforward (σU g₂⁻¹).asIso.hom).map (α g₁) := by
          rw [Adjunction.comp_homEquiv, Equiv.trans_apply,
            Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
        rw [hcomp_eq, Category.assoc]
      symm
      exact pushforward_compatible (σU (g₁ * g₂)⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom f
        (σU g₁⁻¹).asIso.hom f f (aut_inv_mul_hom σU g₁ g₂).symm (hf (g₁ * g₂)⁻¹) (hf g₂⁻¹)
        ℳ ℳ ℳ (α (g₁ * g₂)) (α g₂) (α g₁) fun W s ↦ by
          have h1 := pushforward_composite_app (σU g₁⁻¹).asIso.hom (σU g₂⁻¹).asIso.hom
            (σU (g₁ * g₂)⁻¹).asIso.hom (aut_inv_mul_hom σU g₁ g₂).symm ℳ ℳ (α g₁) W
            ((α g₂).app W s)
          exact h1.symm.trans (congrArg (fun φ : ℳ ⟶ _ ↦ φ.app W s) hα_mul.symm) }

/-- Transport a group action across an isomorphism of sheaves of modules. -/
def transportSheafAction {Y : Scheme.{0}} {G : Type*} [Monoid G] {ℳ 𝒩 : Y.Modules}
    (e : ℳ ≅ 𝒩) (ρ : G →* CategoryTheory.End ℳ) : G →* CategoryTheory.End 𝒩 where
  toFun g := End.of (e.inv ≫ (ρ g).asHom ≫ e.hom)
  map_one' := End.ext <| by
    change e.inv ≫ (ρ 1).asHom ≫ e.hom = 𝟙 𝒩
    rw [map_one, End.one_asHom, Category.id_comp, Iso.inv_hom_id]
  map_mul' g₁ g₂ := End.ext <| by
    change e.inv ≫ (ρ (g₁ * g₂)).asHom ≫ e.hom =
      (e.inv ≫ (ρ g₂).asHom ≫ e.hom) ≫ (e.inv ≫ (ρ g₁).asHom ≫ e.hom)
    rw [map_mul, End.mul_asHom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end Linearization

section HodgeSheafO

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Input data for constructing the coherent odd-weight modular sheaf tower `ℰ_O(r)` on
`Y_base = quotient L.σY'` and its flat base change `ℰ(R')` from a `G`-linearized invertible sheaf
`ω` on a `G`-invariant dense codimension-`≥ 2` open `U' ⊆ L.Y'`. -/
structure S7HodgeSheafOData {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (L : S7LevelCoverInput p F 𝔫) (Q : S7QuotientProjModel L) : Type 2 where
  hNormalY' : IsNormalScheme L.Y'
  U' : L.Y'.Opens
  hU'_inv : U'.IsInvariant L.σY'
  hU'_dense : Dense (U' : Set L.Y')
  hU'_codim : ∀ x ∉ U', 2 ≤ Order.coheight x
  ω : InvertibleSheaf U'.toScheme
  linω : SheafLinearization (restrictAction L.σY' hU'_inv) ω.obj
  m : ℕ
  hm : 0 < m

namespace S7HodgeSheafOData

variable {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
  {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}

/-- Unfolded pushforward sheaf `ℳ_O(k) := π_* (U'.ι_* ω^{⊗ k})` on `Y_base = quotient L.σY'`. -/
def ℳ_O (H : S7HodgeSheafOData L Q) (k : ℕ) : (quotient L.σY').Modules :=
  (Scheme.Modules.pushforward (projection L.σY' Q.hσ)).obj
    ((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω k).obj)

/-- `L.G`-action on `ℳ_O(k)` induced by `H.linω.tensorPow k`. -/
def ρℳ_O (H : S7HodgeSheafOData L Q) (k : ℕ) : L.G →* CategoryTheory.End (H.ℳ_O k) :=
  let jπ : H.U'.toScheme ⟶ quotient L.σY' := H.U'.ι ≫ projection L.σY' Q.hσ
  have hjπ (g : L.G) : (restrictAction L.σY' H.hU'_inv g).asIso.hom ≫ jπ = jπ := by
    dsimp only [jπ]
    rw [restrictAction_hom_ι_assoc L.σY' H.hU'_inv g, asIso_hom_projection Q.hσ g]
  transportSheafAction
    ((Scheme.Modules.pushforwardComp H.U'.ι (projection L.σY' Q.hσ)).symm.app
      (TauCeti.tensorPow H.ω k).obj)
    ((H.linω.tensorPow k).pushforwardAction jπ hjπ)

private theorem isLocallyNoetherian_Y' (L : S7LevelCoverInput p F 𝔫) :
    IsLocallyNoetherian L.Y' := by
  have hprop_proj : IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule L.σ L.E.O')) :=
    isProper_proj_toSpecCoeff L.E.O' L.σ
  have hprop_sY' : IsProper L.sY' := by
    rw [← L.hf_over]
    exact MorphismProperty.comp_mem @IsProper _ _ inferInstance hprop_proj
  exact LocallyOfFiniteType.isLocallyNoetherian L.sY'

private theorem isLocallyNoetherian_quotient (L : S7LevelCoverInput p F 𝔫)
    (Q : S7QuotientProjModel L) : IsLocallyNoetherian (quotient L.σY') := by
  have : IsProper Q.sBase := Q.instProperBase
  exact LocallyOfFiniteType.isLocallyNoetherian Q.sBase

theorem isQuasicoherent_and_isFiniteType_ℳ_O (H : S7HodgeSheafOData L Q) (k : ℕ) :
    (H.ℳ_O k).IsQuasicoherent ∧ (H.ℳ_O k).IsFiniteType := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' L
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient L Q
  have : IsNormalScheme L.Y' := H.hNormalY'
  have : IsFinite (projection L.σY' Q.hσ) := Q.instFiniteProj
  have h1 := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω k)
  have := h1.1
  have := h1.2
  exact isQuasicoherent_and_isFiniteType_pushforward_of_isFinite (projection L.σY' Q.hσ) _

/-- Coherent `H₁`-invariant odd-weight modular sheaf `ℰ_O(r) := (ℳ_O(2*r+1))^{H₁}` on `Y_base`. -/
def ℰ_O (H : S7HodgeSheafOData L Q) (r : Fin H.m) : (quotient L.σY').Modules :=
  isotypicSheaf L.H₁ (1 : L.H₁ →* Γ(quotient L.σY', ⊤)ˣ) (H.ℳ_O (2 * r.1 + 1))
    ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype)

instance instIsQuasicoherent_ℰ_O (H : S7HodgeSheafOData L Q) (r : Fin H.m) :
    (H.ℰ_O r).IsQuasicoherent := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' L
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient L Q
  have : IsNormalScheme L.Y' := H.hNormalY'
  have : IsFinite (projection L.σY' Q.hσ) := Q.instFiniteProj
  have h1 := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω (2 * r.1 + 1))
  have := h1.1; have := h1.2
  exact (isQuasicoherent_and_isFiniteType_quotientInvariants (projection L.σY' Q.hσ) _ _).1

instance instIsFiniteType_ℰ_O (H : S7HodgeSheafOData L Q) (r : Fin H.m) :
    (H.ℰ_O r).IsFiniteType := by
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' L
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient L Q
  have : IsNormalScheme L.Y' := H.hNormalY'
  have : IsFinite (projection L.σY' Q.hσ) := Q.instFiniteProj
  have h1 := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω (2 * r.1 + 1))
  have := h1.1; have := h1.2
  exact (isQuasicoherent_and_isFiniteType_quotientInvariants (projection L.σY' Q.hσ) _ _).2

/-- Canonical inclusion `ℰ_O(r) ↪ ℳ_O(2*r+1)`. -/
def ℰ_O_incl (H : S7HodgeSheafOData L Q) (r : Fin H.m) : H.ℰ_O r ⟶ H.ℳ_O (2 * r.1 + 1) :=
  isotypicSheafIncl L.H₁ (1 : L.H₁ →* Γ(quotient L.σY', ⊤)ˣ) (H.ℳ_O (2 * r.1 + 1))
    ((H.ρℳ_O (2 * r.1 + 1)).comp L.H₁.subtype)

/-- Residual `NarrowRayClassGroup 𝔫`-action on `ℰ_O(r)` via `residualQuotientSheafAction` and
`L.eDia.symm` (NO `|H₁| ∈ O_unrˣ` needed). -/
def ρℰ_O (H : S7HodgeSheafOData L Q) (r : Fin H.m) :
    NarrowRayClassGroup 𝔫 →* CategoryTheory.End (H.ℰ_O r) :=
  letI : (H.ℳ_O (2 * r.1 + 1)).IsQuasicoherent :=
    (H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)).1
  (residualQuotientSheafAction L.H₁ (H.ℳ_O (2 * r.1 + 1)) (H.ρℳ_O (2 * r.1 + 1))).comp
    L.eDia.symm.toMonoidHom

/-- Flat base-changed odd-weight modular sheaf `ℰ(R', r) := p_O^* (ℰ_O r)` on `Y_{R'}`. -/
def ℰ_R' (H : S7HodgeSheafOData L Q) (R' : Type) [CommRing R'] [Algebra L.E.O' R'] (r : Fin H.m) :
    (pullback Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R')))).Modules :=
  (Scheme.Modules.pullback
    (pullback.fst Q.sBase (Spec.map (CommRingCat.ofHom (algebraMap L.E.O' R'))))).obj (H.ℰ_O r)

instance instIsQuasicoherent_ℰ_R' (H : S7HodgeSheafOData L Q)
    (R' : Type) [CommRing R'] [Algebra L.E.O' R'] (r : Fin H.m) :
    (H.ℰ_R' R' r).IsQuasicoherent :=
  Scheme.Modules.isQuasicoherent_pullback _ (H.ℰ_O r)

instance instIsFiniteType_ℰ_R' (H : S7HodgeSheafOData L Q)
    (R' : Type) [CommRing R'] [Algebra L.E.O' R'] (r : Fin H.m) :
    (H.ℰ_R' R' r).IsFiniteType :=
  Scheme.Modules.isFiniteType_pullback _ (H.ℰ_O r)

/-- Residual `NarrowRayClassGroup 𝔫`-action on `ℰ(R', r)` via `pullbackAction`. -/
def ρℰ_R' (H : S7HodgeSheafOData L Q) (R' : Type) [CommRing R'] [Algebra L.E.O' R'] (r : Fin H.m) :
    NarrowRayClassGroup 𝔫 →* CategoryTheory.End (H.ℰ_R' R' r) :=
  pullbackAction _ (H.ρℰ_O r)

end S7HodgeSheafOData

end HodgeSheafO

end Lib.HilbertModularForms.Silliman.ConstTerm
