module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.CompositumField
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme.DeckAction
public import Lib.HilbertModularForms.Silliman.ConstTerm.TwistedWreathExtension
import Mathlib.Tactic.HaveI

/-!
# Group Theory and Schreier Coproduct Actions for Multi-Component Normalized Covers

Sets up the finite ray-class group action `G_full 𝔫 = NarrowRayClassGroup 𝔫` (with `H1_full 𝔫 = ⊥`
and `eDia_full 𝔫 : G_full 𝔫 ⧸ H1_full 𝔫 ≃* NarrowRayClassGroup 𝔫`) on the multi-component
normalized cover over `O_unr`:
1. `D_prin_n 𝔫`, `D_prin_p p 𝔫`, `Q_cl 𝔫 := NarrowRayClassGroup 𝔫 ⧸ D_prin_n 𝔫`, and the canonical
   isomorphism `qClEquivNarrowClass 𝔫 : Q_cl 𝔫 ≃* NarrowClassGroup F`.
2. `q_p_prin p 𝔫 : D_prin_n 𝔫 →* D_prin_p p 𝔫`, lifting `L1_dPrinAct U c` to
   `dPrinAct_L1 U c` and pure-deck scheme automorphisms `dPrinDeckAut U c` on `Y_norm U c (L1 U c)`.
3. Generic Schreier-induced coproduct action `schreierCoprodAction` and diagonal coproduct action
   `diagCoprodAction` matching `HodgeSheafO.lean` variance.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits NumberField TauCeti TauCeti.AlgebraicGeometry
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
  Lib.HilbertModularForms.Silliman.ConstTerm.NormScheme
  Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.FullCover

section RayClassSubgroups

variable {F : Type} [Field F] [NumberField F]

/-- Principal-class subgroup `D_prin(𝔫) := ker(NarrowRayClassGroup 𝔫 → NarrowClassGroup F)`. -/
abbrev D_prin_n (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (NarrowRayClassGroup 𝔫) :=
  (narrowRayToNarrowClass 𝔫).ker

/-- `p`-part principal-class subgroup `D_prin(𝔓) := ker(NarrowRayClassGroup 𝔓 → NarrowClassGroup F)`. -/
abbrev D_prin_p (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) :
    Subgroup (NarrowRayClassGroup (pPartIdeal p 𝔫)) :=
  (narrowRayToNarrowClass (pPartIdeal p 𝔫)).ker

/-- Coset space `Q_cl 𝔫 := NarrowRayClassGroup 𝔫 ⧸ D_prin(𝔫)` (canonically `≃* NarrowClassGroup F`). -/
abbrev Q_cl (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  NarrowRayClassGroup 𝔫 ⧸ D_prin_n 𝔫

/-- Full cover group `G_full 𝔫 := NarrowRayClassGroup 𝔫`. -/
abbrev G_full (𝔫 : (Ideal (𝓞 F))⁰) : Type :=
  NarrowRayClassGroup 𝔫

/-- Normal deck subgroup `H1_full 𝔫 := ⊥ ≤ G_full 𝔫` (since `L1 U c` is already `H1_deck`-fixed). -/
abbrev H1_full (𝔫 : (Ideal (𝓞 F))⁰) : Subgroup (G_full 𝔫) := ⊥

/-- Canonical quotient identification `G_full 𝔫 ⧸ H1_full 𝔫 ≃* NarrowRayClassGroup 𝔫`. -/
def eDia_full (𝔫 : (Ideal (𝓞 F))⁰) : (G_full 𝔫 ⧸ H1_full 𝔫) ≃* NarrowRayClassGroup 𝔫 :=
  QuotientGroup.quotientBot

instance instFinite_Q_cl (𝔫 : (Ideal (𝓞 F))⁰) : Finite (Q_cl 𝔫) :=
  Quotient.finite _

instance instFintype_Q_cl (𝔫 : (Ideal (𝓞 F))⁰) : Fintype (Q_cl 𝔫) :=
  Fintype.ofFinite _

instance instFintype_G_full (𝔫 : (Ideal (𝓞 F))⁰) : Fintype (G_full 𝔫) :=
  Fintype.ofFinite _

instance instFintype_H1_full (𝔫 : (Ideal (𝓞 F))⁰) : Fintype (H1_full 𝔫) :=
  Fintype.ofFinite _

private lemma narrowModulus_dvd_narrowRayModulus (𝔫 : (Ideal (𝓞 F))⁰) :
    narrowModulus F ∣ narrowRayModulus 𝔫 :=
  (Modulus.dvd_iff (K := F) (𝔪 := narrowModulus F) (𝔫 := narrowRayModulus 𝔫)).mpr
    ⟨by rw [narrowModulus_finitePart, narrowRayModulus_finitePart]; exact Ideal.dvd_iff_le.mpr le_top,
      Finset.Subset.refl _⟩

theorem narrowRayToNarrowClass_surjective (𝔫 : (Ideal (𝓞 F))⁰) :
    Function.Surjective (narrowRayToNarrowClass 𝔫) :=
  narrowEquivNarrowClassGroup.surjective.comp
    (classMap_surjective (narrowModulus_dvd_narrowRayModulus 𝔫))

/-- Canonical isomorphism `Q_cl 𝔫 = NarrowRayClassGroup 𝔫 ⧸ D_prin(𝔫) ≃* NarrowClassGroup F`. -/
def qClEquivNarrowClass (𝔫 : (Ideal (𝓞 F))⁰) : Q_cl 𝔫 ≃* NarrowClassGroup F :=
  QuotientGroup.quotientKerEquivOfSurjective (narrowRayToNarrowClass 𝔫)
    (narrowRayToNarrowClass_surjective 𝔫)

/-- Canonical restriction `D_prin(𝔫) →* D_prin(𝔓)` induced by `classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)`. -/
def q_p_prin (p : ℕ) [Fact p.Prime] (𝔫 : (Ideal (𝓞 F))⁰) : D_prin_n 𝔫 →* D_prin_p p 𝔫 :=
  MonoidHom.codRestrict
    ((classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫)).comp (D_prin_n 𝔫).subtype)
    (D_prin_p p 𝔫) fun d ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype]
      obtain ⟨I, hI⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) d.1
      have hcomp :
          narrowRayToNarrowClass (pPartIdeal p 𝔫)
              (classMap (narrowRayModulus_pPartIdeal_dvd p 𝔫) d.1) =
            narrowRayToNarrowClass 𝔫 d.1 := by
        rw [← hI, classMap_rayClassMk, narrowRayToNarrowClass_rayClassMk,
          narrowRayToNarrowClass_rayClassMk]
        exact congrArg NarrowClassGroup.mk
          (TauCeti.NumberFieldArithmetic.coe_idealsAwayInclusion _ _)
      exact hcomp.trans (MonoidHom.mem_ker.mp d.2)

end RayClassSubgroups

section FiberDeckAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Carrier field `L1 U c` packaged as a clean definition so typeclass instances
(`Field`, `Algebra (K_tame_unr U c)`, `FiniteDimensional`) resolve without `letI` boilerplate. -/
def L1_field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) : Type :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  ↥(L1 U c)

instance instField_L1_field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Field (L1_field U c) :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  inferInstanceAs (Field ↥(L1 U c))

instance instAlgebra_L1_field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    Algebra (K_tame_unr U c) (L1_field U c) :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  inferInstanceAs (Algebra (K_tame_unr U c) ↥(L1 U c))

instance instFiniteDimensional_L1_field (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    FiniteDimensional (K_tame_unr U c) (L1_field U c) :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  finiteDimensional_L1 U c

/-- `D_prin(𝔫)`-action on `L1_field U c` over `K_tame_unr U c` factored through `q_p_prin p 𝔫`. -/
def dPrinAct_L1 (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    D_prin_n 𝔫 →* (L1_field U c ≃ₐ[K_tame_unr U c] L1_field U c) :=
  letI : IsDomain (FormalQSeries F (M_lev U c) (KUnr U)) := isDomain_formalQSeries
  letI : Algebra (K_tame_unr U c) (FractionRing (FormalQSeries F (M_lev U c) (KUnr U))) :=
    tameUnrAlgFQUnr U c
  (L1_dPrinAct U c).comp (q_p_prin p 𝔫)

/-- Pure-deck `D_prin(𝔫)`-action on `Y_norm U c (L1_field U c)` over `Y_tame_unr U c` and
`Spec U.S.OUnr`. -/
def dPrinDeckAut (U : Design2Setup P p 𝔫) (c : NarrowClassGroup F) :
    D_prin_n 𝔫 →* Aut (Y_norm U c (L1_field U c)) :=
  deckAut_Y_norm U c (L1_field U c) (dPrinAct_L1 U c)

end FiberDeckAction

section SchreierCoprodAction

/-- Underlying scheme endomorphism of `∐ fun _ : D ⧸ D₀ ↦ Y₀` induced by `d : D` via the exact
Schreier cocycle `schreierCocycle D₀ d q ∈ D₀`. -/
def schreierCoprodHom {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (σ₀ : D₀ →* Aut Y₀) (d : D) :
    (∐ fun _ : D ⧸ D₀ ↦ Y₀) ⟶ (∐ fun _ : D ⧸ D₀ ↦ Y₀) :=
  Sigma.desc fun q ↦ (σ₀ (schreierCocycle D₀ d q)).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) (d • q)

lemma schreierCoprodHom_one {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (σ₀ : D₀ →* Aut Y₀) :
    schreierCoprodHom D₀ σ₀ 1 = 𝟙 _ := by
  apply Sigma.hom_ext; intro q
  dsimp only [schreierCoprodHom]
  rw [colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id, schreierCocycle_one, map_one, one_smul]
  exact Category.id_comp _

lemma schreierCoprodHom_mul {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (σ₀ : D₀ →* Aut Y₀) (d₁ d₂ : D) :
    schreierCoprodHom D₀ σ₀ (d₁ * d₂) =
      schreierCoprodHom D₀ σ₀ d₂ ≫ schreierCoprodHom D₀ σ₀ d₁ := by
  apply Sigma.hom_ext; intro q
  dsimp only [schreierCoprodHom]
  rw [colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc,
    colimit.ι_desc, Cofan.mk_ι_app, schreierCocycle_mul, map_mul, mul_smul]
  change ((σ₀ (schreierCocycle D₀ d₂ q)).asIso.hom ≫
      (σ₀ (schreierCocycle D₀ d₁ (d₂ • q))).asIso.hom) ≫ _ = _
  rw [Category.assoc]

/-- Schreier-induced left action `D →* Aut (∐ fun _ : D ⧸ D₀ ↦ Y₀)` from `σ₀ : D₀ →* Aut Y₀`
(matching `S7HodgeSheafO.lean` variance). -/
def schreierCoprodAction {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (σ₀ : D₀ →* Aut Y₀) :
    D →* Aut (∐ fun _ : D ⧸ D₀ ↦ Y₀) where
  toFun d :=
    ⟨{ hom := schreierCoprodHom D₀ σ₀ d
       inv := schreierCoprodHom D₀ σ₀ d⁻¹
       hom_inv_id := by rw [← schreierCoprodHom_mul, inv_mul_cancel, schreierCoprodHom_one]
       inv_hom_id := by rw [← schreierCoprodHom_mul, mul_inv_cancel, schreierCoprodHom_one] }⟩
  map_one' := Aut.ext <| Iso.ext <| schreierCoprodHom_one D₀ σ₀
  map_mul' d₁ d₂ := Aut.ext <| Iso.ext <| schreierCoprodHom_mul D₀ σ₀ d₁ d₂

theorem schreierCoprodAction_ι {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (σ₀ : D₀ →* Aut Y₀) (d : D) (q : D ⧸ D₀) :
    Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) q ≫ (schreierCoprodAction D₀ σ₀ d).asIso.hom =
      (σ₀ (schreierCocycle D₀ d q)).asIso.hom ≫ Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) (d • q) := by
  change Sigma.ι (fun _ : D ⧸ D₀ ↦ Y₀) q ≫ schreierCoprodHom D₀ σ₀ d = _
  dsimp only [schreierCoprodHom]
  rw [colimit.ι_desc, Cofan.mk_ι_app]

theorem schreierCoprodAction_over {D : Type} [Group D] (D₀ : Subgroup D) {Y₀ S : Scheme.{0}}
    [HasCoproduct (fun _ : D ⧸ D₀ ↦ Y₀)] (s₀ : Y₀ ⟶ S) (σ₀ : D₀ →* Aut Y₀)
    (hσ₀ : ∀ h : D₀, (σ₀ h).asIso.hom ≫ s₀ = s₀) (d : D) :
    (schreierCoprodAction D₀ σ₀ d).asIso.hom ≫ Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀) =
      Sigma.desc (fun _ : D ⧸ D₀ ↦ s₀) := by
  apply Sigma.hom_ext; intro q
  rw [← Category.assoc, schreierCoprodAction_ι, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
    colimit.ι_desc, Cofan.mk_ι_app, hσ₀]

/-- Diagonal `G`-action on a coproduct `∐ Y` from component actions `σ i : G →* Aut (Y i)`. -/
def diagCoprodAction {ι G : Type} [Group G] {Y : ι → Scheme.{0}} [HasCoproduct Y]
    (σ : ∀ i, G →* Aut (Y i)) : G →* Aut (∐ Y) where
  toFun g :=
    ⟨{ hom := Sigma.desc fun i ↦ (σ i g).asIso.hom ≫ Sigma.ι Y i
       inv := Sigma.desc fun i ↦ (σ i g).asIso.inv ≫ Sigma.ι Y i
       hom_inv_id := by
         apply Sigma.hom_ext; intro i
         rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
           Iso.hom_inv_id_assoc, Category.comp_id]
       inv_hom_id := by
         apply Sigma.hom_ext; intro i
         rw [colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app,
           Iso.inv_hom_id_assoc, Category.comp_id] }⟩
  map_one' := by
    apply Aut.ext; apply Iso.ext; apply Sigma.hom_ext; intro i
    change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j 1).asIso.hom ≫ Sigma.ι Y j) = Sigma.ι Y i ≫ 𝟙 _
    rw [colimit.ι_desc, Cofan.mk_ι_app, Category.comp_id, map_one]; exact Category.id_comp _
  map_mul' g₁ g₂ := by
    apply Aut.ext; apply Iso.ext; apply Sigma.hom_ext; intro i
    change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j (g₁ * g₂)).asIso.hom ≫ Sigma.ι Y j) =
      Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j g₂).asIso.hom ≫ Sigma.ι Y j) ≫
        Sigma.desc (fun j ↦ (σ j g₁).asIso.hom ≫ Sigma.ι Y j)
    rw [colimit.ι_desc, Cofan.mk_ι_app, colimit.ι_desc_assoc, Cofan.mk_ι_app, Category.assoc,
      colimit.ι_desc, Cofan.mk_ι_app, map_mul]
    change ((σ i g₂).asIso.hom ≫ (σ i g₁).asIso.hom) ≫ Sigma.ι Y i = _
    rw [Category.assoc]

theorem diagCoprodAction_ι {ι G : Type} [Group G] {Y : ι → Scheme.{0}} [HasCoproduct Y]
    (σ : ∀ i, G →* Aut (Y i)) (g : G) (i : ι) :
    Sigma.ι Y i ≫ (diagCoprodAction σ g).asIso.hom = (σ i g).asIso.hom ≫ Sigma.ι Y i := by
  change Sigma.ι Y i ≫ Sigma.desc (fun j ↦ (σ j g).asIso.hom ≫ Sigma.ι Y j) = _
  rw [colimit.ι_desc, Cofan.mk_ι_app]

theorem diagCoprodAction_over {ι G : Type} [Group G] {Y : ι → Scheme.{0}} {S : Scheme.{0}}
    [HasCoproduct Y] (s : ∀ i, Y i ⟶ S) (σ : ∀ i, G →* Aut (Y i))
    (hσ : ∀ i g, (σ i g).asIso.hom ≫ s i = s i) (g : G) :
    (diagCoprodAction σ g).asIso.hom ≫ Sigma.desc s = Sigma.desc s := by
  apply Sigma.hom_ext; intro i
  rw [← Category.assoc, diagCoprodAction_ι, Category.assoc, colimit.ι_desc, Cofan.mk_ι_app]
  exact hσ i g

end SchreierCoprodAction

end Lib.HilbertModularForms.Silliman.ConstTerm.FullCover
