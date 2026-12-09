module

public import Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame.HodgeThetaIsoO
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.DeckAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.QuotientProjPower
public import Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame.TensorMulEval
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Direct `Q.ℒ_even ≅ ω^{⊗ 2m}` and Equivariant Tensor-Power Combinators

1. `pullback_quotient_ℒ_even_hodge_iso_direct`: upgrades `pullback_quotient_ℒ_even_hodge_iso`
   whenever `b ∣ M_key` (`M_key = b * t`), producing the direct weight-`2m` isomorphism
   `(jπ^* Q.ℒ_even) ≅ ω^{⊗ (2 * m)}`.
2. `LinearizationEquiv`: `G`-equivariance predicate for morphisms between `SheafLinearization`s,
   with combinators `linearizationEquiv_id`, `linearizationEquiv_comp`, `linearizationEquiv_inv`,
   `linearizationEquiv_tensor`, `linearizationEquiv_tensorPow`, `linearizationEquiv_eqToIso_tensorPow`,
   `linearizationEquiv_tensorPowAddIso`, `linearizationEquiv_tensorPowMulIso`, and
   `linearizationEquiv_pureDeck_tensorPow`.
3. `linSectionsAct`: explicit global-section `G`-action `Γ(ℳ, ⊤) → Γ(ℳ, ⊤)` from
   `L : SheafLinearization σU ℳ`, compatible with `LinearizationEquiv`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.GlobalNumberFields
  TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.Rationality.HodgeFrame
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame

section DirectHodgeThetaIso

attribute [local instance] funLeftMulAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {p : ℕ} [Fact p.Prime]

/-- **Direct Weight-`2m` Comparison (`jπ^* Q.ℒ_even ≅ ω^{⊗ (2m)}`, ZERO outer power `b`):**
whenever `b ∣ M_key` (`hb : M_key = b * t`) and `[ω]^a = [(U'.ι ≫ L.f_theta)^* 𝒪(1)]^b` with
`G`-invariant `[ω]`, the pullback of `Q.toQuot.ℒ_even` along `U'.ι ≫ projection L.σY' Q.toQuot.hσ`
is directly isomorphic to `ω^{⊗ (2 * (|G| * t * vg.D * a))}`. -/
theorem pullback_quotient_ℒ_even_hodge_iso_direct {𝔫 : (Ideal (𝓞 F))⁰}
    {L : S7LevelCoverInput p F 𝔫} {M_key b t : ℕ} (hb : M_key = b * t)
    (Q : S7QuotientProjPowModel L M_key) (U' : L.Y'.Opens)
    (hU'_inv : U'.IsInvariant L.σY') (ω : InvertibleSheaf U'.toScheme)
    (hω_inv : ∀ g : L.G,
      LineBundleClass.pullback (restrictAction L.σY' hU'_inv g⁻¹).asIso.hom
        (LineBundleClass.mk ω) = LineBundleClass.mk ω)
    {a : ℕ}
    (hkey : LineBundleClass.mk ω ^ a =
      LineBundleClass.pullback (U'.ι ≫ L.f_theta)
        (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ)) ^ b) :
    Nonempty ((InvertibleSheaf.pullback (U'.ι ≫ projection L.σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even ≅
      TauCeti.tensorPow ω (2 * (Fintype.card L.G * t * Q.toQuot.vg.D * a))) := by
  have hcls : LineBundleClass.mk
        ((InvertibleSheaf.pullback (U'.ι ≫ projection L.σY' Q.toQuot.hσ)).obj Q.toQuot.ℒ_even) =
      LineBundleClass.mk
        (TauCeti.tensorPow ω (2 * (Fintype.card L.G * t * Q.toQuot.vg.D * a))) := by
    rw [LineBundleClass.mk_tensorPow, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_comp,
      Q.hπ_ℒ, LineBundleClass.pullback_pow, ← LineBundleClass.pullbackHom_apply U'.ι, map_prod]
    simp only [LineBundleClass.pullbackHom_apply]
    have hterm : ∀ g : L.G,
        LineBundleClass.pullback U'.ι
          (LineBundleClass.pullback ((L.σY' g⁻¹).asIso.hom ≫ L.f_theta)
            (LineBundleClass.mk (mvProjTwistingOne L.E.O' L.σ))) ^ b =
        LineBundleClass.mk ω ^ a := fun g ↦ by
      rw [LineBundleClass.pullback_comp, ← Category.assoc,
        ← restrictAction_hom_ι L.σY' hU'_inv g⁻¹, Category.assoc,
        ← LineBundleClass.pullback_comp, ← LineBundleClass.pullback_pow, ← hkey,
        LineBundleClass.pullback_pow, hω_inv g]
    let D_vg := Q.toQuot.vg.D
    have hexp : 2 * M_key * D_vg = b * (2 * t * D_vg) := by rw [hb]; ring
    rw [show 2 * M_key * Q.toQuot.vg.D = b * (2 * t * Q.toQuot.vg.D) from hexp,
      pow_mul, ← Finset.prod_pow]
    simp only [hterm, Finset.prod_const, Finset.card_univ, ← pow_mul]
    congr 1; ring
  obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hcls
  exact ⟨ObjectProperty.isoMk _ e⟩

end DirectHodgeThetaIso

section LinearizationEquivariance

/-- `G`-equivariance predicate for a sheaf morphism `φ : ℳ₁ ⟶ ℳ₂` between `SheafLinearization`s. -/
def LinearizationEquiv {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ : U.Modules} (L₁ : SheafLinearization σU ℳ₁) (L₂ : SheafLinearization σU ℳ₂)
    (φ : ℳ₁ ⟶ ℳ₂) : Prop :=
  ∀ g : G, (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map φ ≫ L₂.β g = L₁.β g ≫ φ

lemma linearizationEquiv_id {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) :
    LinearizationEquiv L L (𝟙 ℳ) := fun g ↦ by
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

lemma linearizationEquiv_comp {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ ℳ₃ : U.Modules} {L₁ : SheafLinearization σU ℳ₁} {L₂ : SheafLinearization σU ℳ₂}
    {L₃ : SheafLinearization σU ℳ₃} {φ : ℳ₁ ⟶ ℳ₂} {ψ : ℳ₂ ⟶ ℳ₃}
    (hφ : LinearizationEquiv L₁ L₂ φ) (hψ : LinearizationEquiv L₂ L₃ ψ) :
    LinearizationEquiv L₁ L₃ (φ ≫ ψ) := fun g ↦ by
  rw [CategoryTheory.Functor.map_comp, Category.assoc, hψ g, ← Category.assoc, hφ g, Category.assoc]

lemma linearizationEquiv_inv {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ : U.Modules} {L₁ : SheafLinearization σU ℳ₁} {L₂ : SheafLinearization σU ℳ₂}
    (e : ℳ₁ ≅ ℳ₂) (he : LinearizationEquiv L₁ L₂ e.hom) :
    LinearizationEquiv L₂ L₁ e.inv := fun g ↦ by
  rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    ← he g, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

lemma linearizationEquiv_tensor {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ 𝒩₁ 𝒩₂ : U.Modules} {L₁ : SheafLinearization σU ℳ₁} {L₂ : SheafLinearization σU ℳ₂}
    {K₁ : SheafLinearization σU 𝒩₁} {K₂ : SheafLinearization σU 𝒩₂}
    {φ : ℳ₁ ⟶ ℳ₂} {ψ : 𝒩₁ ⟶ 𝒩₂}
    (hφ : LinearizationEquiv L₁ L₂ φ) (hψ : LinearizationEquiv K₁ K₂ ψ) :
    LinearizationEquiv (L₁.tensor K₁) (L₂.tensor K₂) (φ ⊗ₘ ψ) := fun g ↦ by
  change (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).map (φ ⊗ₘ ψ) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (σU g⁻¹).asIso.hom) ℳ₂ 𝒩₂ ≫
      (L₂.β g ⊗ₘ K₂.β g) =
    (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (σU g⁻¹).asIso.hom) ℳ₁ 𝒩₁ ≫
      (L₁.β g ⊗ₘ K₁.β g)) ≫ (φ ⊗ₘ ψ)
  rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
    tensorHom_comp_tensorHom, hφ g, hψ g, ← tensorHom_comp_tensorHom, Category.assoc]

lemma linearizationEquiv_tensorPow {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ω₁ ω₂ : InvertibleSheaf U} {L₁ : SheafLinearization σU ω₁.obj}
    {L₂ : SheafLinearization σU ω₂.obj} (e : ω₁ ≅ ω₂) (he : LinearizationEquiv L₁ L₂ e.hom.hom)
    (k : ℕ) :
    LinearizationEquiv (L₁.tensorPow k) (L₂.tensorPow k) (TauCeti.tensorPowMapIso e k).hom.hom := by
  induction k with
  | zero =>
    rw [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_zero]
    exact linearizationEquiv_id (SheafLinearization.unit σU)
  | succ k ih =>
    rw [TauCeti.tensorPowMapIso_hom, TauCeti.tensorPowMap_succ]
    rw [TauCeti.tensorPowMapIso_hom] at ih
    exact linearizationEquiv_tensor he ih

lemma linearizationEquiv_leftUnitor_hom {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) :
    LinearizationEquiv ((SheafLinearization.unit σU).tensor L) L (λ_ ℳ).hom := fun g ↦ by
  set F := Scheme.Modules.pullback (σU g⁻¹).asIso.hom
  change F.map (λ_ ℳ).hom ≫ L.β g =
    (Functor.OplaxMonoidal.δ F (𝟙_ U.Modules) ℳ ≫
      ((Scheme.Modules.pullbackObjUnitIso (σU g⁻¹).asIso.hom).hom ⊗ₘ L.β g)) ≫ (λ_ ℳ).hom
  have h1 : ((Scheme.Modules.pullbackObjUnitIso (σU g⁻¹).asIso.hom).hom ⊗ₘ L.β g) ≫ (λ_ ℳ).hom =
      (Functor.OplaxMonoidal.η F ▷ F.obj ℳ) ≫ (λ_ (F.obj ℳ)).hom ≫ L.β g := by
    have hη : (Scheme.Modules.pullbackObjUnitIso (σU g⁻¹).asIso.hom).hom =
        Functor.OplaxMonoidal.η F := (Scheme.Modules.pullback_η (σU g⁻¹).asIso.hom).symm
    rw [hη, ← Category.comp_id (Functor.OplaxMonoidal.η F), ← Category.id_comp (L.β g),
      ← tensorHom_comp_tensorHom, Category.assoc, tensorHom_id, id_tensorHom,
      leftUnitor_naturality, Category.id_comp, Category.comp_id]
  calc F.map (λ_ ℳ).hom ≫ L.β g
      = (Functor.OplaxMonoidal.δ F (𝟙_ U.Modules) ℳ ≫ Functor.OplaxMonoidal.η F ▷ F.obj ℳ ≫
          (λ_ (F.obj ℳ)).hom) ≫ L.β g := by
        rw [← Functor.OplaxMonoidal.left_unitality_hom F ℳ]
    _ = (Functor.OplaxMonoidal.δ F (𝟙_ U.Modules) ℳ ≫
          ((Scheme.Modules.pullbackObjUnitIso (σU g⁻¹).asIso.hom).hom ⊗ₘ L.β g)) ≫ (λ_ ℳ).hom := by
        simp only [Category.assoc, h1]

lemma linearizationEquiv_associator_inv {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ ℳ₃ : U.Modules} (L₁ : SheafLinearization σU ℳ₁) (L₂ : SheafLinearization σU ℳ₂)
    (L₃ : SheafLinearization σU ℳ₃) :
    LinearizationEquiv (L₁.tensor (L₂.tensor L₃)) ((L₁.tensor L₂).tensor L₃) (α_ ℳ₁ ℳ₂ ℳ₃).inv := by
  intro g
  set F := Scheme.Modules.pullback (σU g⁻¹).asIso.hom
  change F.map (α_ ℳ₁ ℳ₂ ℳ₃).inv ≫
      Functor.OplaxMonoidal.δ F (ℳ₁ ⊗ ℳ₂) ℳ₃ ≫
      ((Functor.OplaxMonoidal.δ F ℳ₁ ℳ₂ ≫ (L₁.β g ⊗ₘ L₂.β g)) ⊗ₘ L₃.β g) =
    (Functor.OplaxMonoidal.δ F ℳ₁ (ℳ₂ ⊗ ℳ₃) ≫
      (L₁.β g ⊗ₘ (Functor.OplaxMonoidal.δ F ℳ₂ ℳ₃ ≫ (L₂.β g ⊗ₘ L₃.β g)))) ≫ (α_ ℳ₁ ℳ₂ ℳ₃).inv
  have hL : ((Functor.OplaxMonoidal.δ F ℳ₁ ℳ₂ ≫ (L₁.β g ⊗ₘ L₂.β g)) ⊗ₘ L₃.β g) =
      (Functor.OplaxMonoidal.δ F ℳ₁ ℳ₂ ▷ F.obj ℳ₃) ≫ ((L₁.β g ⊗ₘ L₂.β g) ⊗ₘ L₃.β g) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have hR : (L₁.β g ⊗ₘ (Functor.OplaxMonoidal.δ F ℳ₂ ℳ₃ ≫ (L₂.β g ⊗ₘ L₃.β g))) =
      (F.obj ℳ₁ ◁ Functor.OplaxMonoidal.δ F ℳ₂ ℳ₃) ≫ (L₁.β g ⊗ₘ (L₂.β g ⊗ₘ L₃.β g)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  have hass : F.map (α_ ℳ₁ ℳ₂ ℳ₃).inv ≫ Functor.OplaxMonoidal.δ F (ℳ₁ ⊗ ℳ₂) ℳ₃ ≫
        (Functor.OplaxMonoidal.δ F ℳ₁ ℳ₂ ▷ F.obj ℳ₃) =
      Functor.OplaxMonoidal.δ F ℳ₁ (ℳ₂ ⊗ ℳ₃) ≫ (F.obj ℳ₁ ◁ Functor.OplaxMonoidal.δ F ℳ₂ ℳ₃) ≫
        (α_ (F.obj ℳ₁) (F.obj ℳ₂) (F.obj ℳ₃)).inv := by
    have h := Functor.OplaxMonoidal.associativity F ℳ₁ ℳ₂ ℳ₃
    have h' := congrArg (fun x ↦ F.map (α_ ℳ₁ ℳ₂ ℳ₃).inv ≫ x ≫
      (α_ (F.obj ℳ₁) (F.obj ℳ₂) (F.obj ℳ₃)).inv) h
    simp only [← CategoryTheory.Functor.map_comp_assoc, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h'
    rwa [Category.id_comp] at h'
  rw [hL, hR, Category.assoc (Functor.OplaxMonoidal.δ F _ _),
    ← Category.assoc (Functor.OplaxMonoidal.δ F (ℳ₁ ⊗ ℳ₂) _),
    ← Category.assoc (F.map _), hass]
  simp only [Category.assoc, associator_inv_naturality]

lemma linearizationEquiv_eqToIso_tensorPow {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj) {a b : ℕ} (h : a = b) :
    LinearizationEquiv (L.tensorPow a) (L.tensorPow b)
      (eqToIso (congrArg (fun k ↦ TauCeti.tensorPow ω k) h)).hom.hom := by
  subst h; exact linearizationEquiv_id (L.tensorPow a)

/-- `Rationality.HodgeFrame.tensorPowAddIso ω a b` is `G`-equivariant for `L.tensorPow`. -/
lemma linearizationEquiv_tensorPowAddIso {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj) (a b : ℕ) :
    LinearizationEquiv (L.tensorPow (a + b)) ((L.tensorPow a).tensor (L.tensorPow b))
      (Rationality.HodgeFrame.tensorPowAddIso ω a b).hom.hom := by
  induction a with
  | zero =>
    have h1 := linearizationEquiv_eqToIso_tensorPow L (Nat.zero_add b)
    have h2 := linearizationEquiv_inv (λ_ (TauCeti.tensorPow ω b).obj)
      (linearizationEquiv_leftUnitor_hom (L.tensorPow b))
    exact linearizationEquiv_comp h1 h2
  | succ a ih =>
    have h1 := linearizationEquiv_eqToIso_tensorPow L (Nat.succ_add a b)
    have h2 := linearizationEquiv_tensor (linearizationEquiv_id L) ih
    have h3 := linearizationEquiv_associator_inv L (L.tensorPow a) (L.tensorPow b)
    exact linearizationEquiv_comp h1 (linearizationEquiv_comp h2 h3)

/-- `Rationality.HodgeFrame.tensorPowMulIso ω m q` is `G`-equivariant for `L.tensorPow`. -/
lemma linearizationEquiv_tensorPowMulIso {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ω : InvertibleSheaf U} (L : SheafLinearization σU ω.obj) (m q : ℕ) :
    LinearizationEquiv (L.tensorPow (m * q)) ((L.tensorPow m).tensorPow q)
      (Rationality.HodgeFrame.tensorPowMulIso ω m q).hom.hom := by
  induction q with
  | zero => exact linearizationEquiv_id (SheafLinearization.unit σU)
  | succ q ih =>
    have h1 := linearizationEquiv_eqToIso_tensorPow L ((Nat.mul_succ m q).trans (Nat.add_comm _ _))
    have h2 := linearizationEquiv_tensorPowAddIso L m (m * q)
    have h3 := linearizationEquiv_tensor (linearizationEquiv_id (L.tensorPow m)) ih
    exact linearizationEquiv_comp h1 (linearizationEquiv_comp h2 h3)

private lemma pullbackCongr_δ_eq {X B : Scheme.{0}} {f₁ f₂ : X ⟶ B} (h : f₁ = f₂)
    (ℳ₁ ℳ₂ : B.Modules) :
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f₁) ℳ₁ ℳ₂ ≫
        ((Scheme.Modules.pullbackCongr h).hom.app ℳ₁ ⊗ₘ (Scheme.Modules.pullbackCongr h).hom.app ℳ₂) =
      (Scheme.Modules.pullbackCongr h).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f₂) ℳ₁ ℳ₂ := by
  subst h; simp [Scheme.Modules.pullbackCongr]

private lemma pullback_δ_pureDeck {X B : Scheme.{0}} {t : X ⟶ X} (f : X ⟶ B) (hf : t ≫ f = f)
    (ℳ₁ ℳ₂ : B.Modules) :
    (Scheme.Modules.pullback t).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t)
          ((Scheme.Modules.pullback f).obj ℳ₁) ((Scheme.Modules.pullback f).obj ℳ₂) ≫
        (((Scheme.Modules.pullbackComp t f).hom.app ℳ₁ ≫
            (Scheme.Modules.pullbackCongr hf).hom.app ℳ₁) ⊗ₘ
          ((Scheme.Modules.pullbackComp t f).hom.app ℳ₂ ≫
            (Scheme.Modules.pullbackCongr hf).hom.app ℳ₂)) =
      (Scheme.Modules.pullbackComp t f).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        (Scheme.Modules.pullbackCongr hf).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂ := by
  rw [← tensorHom_comp_tensorHom]
  have hcomp : (Scheme.Modules.pullback t).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℳ₁ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t) _ _ ≫
        ((Scheme.Modules.pullbackComp t f).hom.app ℳ₁ ⊗ₘ (Scheme.Modules.pullbackComp t f).hom.app ℳ₂) =
      (Scheme.Modules.pullbackComp t f).hom.app (ℳ₁ ⊗ ℳ₂) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (t ≫ f)) ℳ₁ ℳ₂ := by
    rw [← cancel_epi ((Scheme.Modules.pullbackComp t f).inv.app (ℳ₁ ⊗ ℳ₂)),
      Iso.inv_hom_id_app_assoc]
    exact (Scheme.Modules.pullback_comp_δ t f ℳ₁ ℳ₂).symm
  rw [← Category.assoc _ ((Scheme.Modules.pullbackComp t f).hom.app ℳ₁ ⊗ₘ _),
    ← Category.assoc ((Scheme.Modules.pullback t).map _), hcomp, Category.assoc]
  congr 1
  exact pullbackCongr_δ_eq hf ℳ₁ ℳ₂

/-- Exposed module-level monoidal pullback tensor-power isomorphism
`f^* (ℒ^{⊗ q}) ≅ (f^* ℒ)^{⊗ q}` built directly from `pullbackObjUnitIso` and `OplaxMonoidal.δ`. -/
def pullbackTensorPowModIso {X B : Scheme.{0}} (f : X ⟶ B) (ℒ : InvertibleSheaf B) :
    ∀ q : ℕ, (Scheme.Modules.pullback f).obj (TauCeti.tensorPow ℒ q).obj ≅
      (TauCeti.tensorPow ((InvertibleSheaf.pullback f).obj ℒ) q).obj
  | 0 => Scheme.Modules.pullbackObjUnitIso f
  | q + 1 =>
    asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℒ.obj
        (TauCeti.tensorPow ℒ q).obj) ≪≫
      tensorIso (Iso.refl _) (pullbackTensorPowModIso f ℒ q)

/-- `pullbackTensorPowModIso f ℒ q` intertwines `pureDeckLinearization` on `f^* (ℒ^{⊗ q})`
with `(pureDeckLinearization on f^* ℒ).tensorPow q`. -/
lemma linearizationEquiv_pureDeck_tensorPow {X B : Scheme.{0}} {G : Type} [Group G]
    (σX : G →* Aut X) (f : X ⟶ B) (hf : ∀ g : G, (σX g).asIso.hom ≫ f = f)
    (ℒ : InvertibleSheaf B) (q : ℕ) :
    LinearizationEquiv
      (pureDeckLinearization σX f hf (TauCeti.tensorPow ℒ q).obj)
      ((pureDeckLinearization σX f hf ℒ.obj).tensorPow q)
      (pullbackTensorPowModIso f ℒ q).hom := by
  induction q with
  | zero =>
    intro g
    change (Scheme.Modules.pullback (σX g⁻¹).asIso.hom).map (Scheme.Modules.pullbackObjUnitIso f).hom ≫
        (Scheme.Modules.pullbackObjUnitIso (σX g⁻¹).asIso.hom).hom =
      ((Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).hom.app (𝟙_ B.Modules) ≫
        (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app (𝟙_ B.Modules)) ≫
        (Scheme.Modules.pullbackObjUnitIso f).hom
    rw [← cancel_epi ((Scheme.Modules.pullbackComp (σX g⁻¹).asIso.hom f).inv.app (𝟙_ B.Modules)),
      Category.assoc, Iso.inv_hom_id_app_assoc,
      Scheme.Modules.pullbackObjUnitIso_congr (hf g⁻¹),
      ← Scheme.Modules.pullbackObjUnitIso_comp]
  | succ q ih =>
    intro g
    let t := (σX g⁻¹).asIso.hom
    have hδ := pullback_δ_pureDeck f (hf g⁻¹) ℒ.obj (TauCeti.tensorPow ℒ q).obj
    have hstep : (Scheme.Modules.pullback t).map
          (𝟙 ((Scheme.Modules.pullback f).obj ℒ.obj) ⊗ₘ (pullbackTensorPowModIso f ℒ q).hom) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t) _ _ ≫
        (((Scheme.Modules.pullbackComp t f).hom.app ℒ.obj ≫
            (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app ℒ.obj) ⊗ₘ
          ((pureDeckLinearization σX f hf ℒ.obj).tensorPow q).β g) =
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t) _ _ ≫
        (((Scheme.Modules.pullbackComp t f).hom.app ℒ.obj ≫
            (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app ℒ.obj) ⊗ₘ
          ((Scheme.Modules.pullbackComp t f).hom.app (TauCeti.tensorPow ℒ q).obj ≫
            (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app (TauCeti.tensorPow ℒ q).obj)) ≫
        (𝟙 ((Scheme.Modules.pullback f).obj ℒ.obj) ⊗ₘ (pullbackTensorPowModIso f ℒ q).hom) := by
      rw [← Category.assoc ((Scheme.Modules.pullback t).map _),
        ← Functor.OplaxMonoidal.δ_natural, Category.assoc, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, CategoryTheory.Functor.map_id, Category.id_comp,
        Category.comp_id, ih g]
      rfl
    change (Scheme.Modules.pullback t).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℒ.obj (TauCeti.tensorPow ℒ q).obj ≫
            (𝟙 ((Scheme.Modules.pullback f).obj ℒ.obj) ⊗ₘ (pullbackTensorPowModIso f ℒ q).hom)) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback t) _ _ ≫
        (((Scheme.Modules.pullbackComp t f).hom.app ℒ.obj ≫
            (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app ℒ.obj) ⊗ₘ
          ((pureDeckLinearization σX f hf ℒ.obj).tensorPow q).β g) =
      ((Scheme.Modules.pullbackComp t f).hom.app (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj) ≫
        (Scheme.Modules.pullbackCongr (hf g⁻¹)).hom.app (ℒ.obj ⊗ (TauCeti.tensorPow ℒ q).obj)) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) ℒ.obj (TauCeti.tensorPow ℒ q).obj ≫
        (𝟙 ((Scheme.Modules.pullback f).obj ℒ.obj) ⊗ₘ (pullbackTensorPowModIso f ℒ q).hom)
    rw [CategoryTheory.Functor.map_comp, Category.assoc, hstep]
    simpa only [Category.assoc] using
      congrArg (· ≫ (𝟙 ((Scheme.Modules.pullback f).obj ℒ.obj) ⊗ₘ (pullbackTensorPowModIso f ℒ q).hom)) hδ

end LinearizationEquivariance

section GlobalSectionsAction

/-- Global-section `G`-action `Γ(ℳ, ⊤) → Γ(ℳ, ⊤)` induced by `L : SheafLinearization σU ℳ`. -/
def linSectionsAct {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (g : G) (s : Γ(ℳ, ⊤)) : Γ(ℳ, ⊤) :=
  (L.β g).app ⊤ ((σU g⁻¹).asIso.hom.pullbackSections ℳ ⊤ s)

lemma linSectionsAct_add {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ : U.Modules} (L : SheafLinearization σU ℳ) (g : G) (s₁ s₂ : Γ(ℳ, ⊤)) :
    linSectionsAct L g (s₁ + s₂) = linSectionsAct L g s₁ + linSectionsAct L g s₂ :=
  (congrArg ((L.β g).app ⊤) (map_add _ s₁ s₂)).trans (map_add _ _ _)

lemma linearizationEquiv_sectionsAct {U : Scheme.{0}} {G : Type} [Group G] {σU : G →* Aut U}
    {ℳ₁ ℳ₂ : U.Modules} {L₁ : SheafLinearization σU ℳ₁} {L₂ : SheafLinearization σU ℳ₂}
    {φ : ℳ₁ ⟶ ℳ₂} (hφ : LinearizationEquiv L₁ L₂ φ) (g : G) (s : Γ(ℳ₁, ⊤)) :
    linSectionsAct L₂ g (φ.app ⊤ s) = φ.app ⊤ (linSectionsAct L₁ g s) := by
  dsimp only [linSectionsAct]
  rw [← Scheme.Hom.pullbackSections_naturality]
  exact congrArg (fun f : (Scheme.Modules.pullback (σU g⁻¹).asIso.hom).obj ℳ₁ ⟶ ℳ₂ ↦
    f.app ⊤ _) (hφ g)

end GlobalSectionsAction

end Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
