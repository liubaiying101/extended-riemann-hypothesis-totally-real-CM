module

public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionCover
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionFiberInvariance

/-!
# Algebraic `(𝓞 F / 𝔓)ˣ`-Action on `U_1(c)` (`MuTorsionAction`)

Constructs the group homomorphism
`act_U1 : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →* CategoryTheory.Aut (Over.mk (u1ToUab M 𝔫 c))`
for all primes `p` (including `p = 2` with inert `2`), together with:
* `act_U1_comp_u1ToTorsion`: `(act_U1 M c a).hom.left ≫ u1ToTorsion M 𝔫 c t = u1ToTorsion M 𝔫 c (muTorsAct (crtRep p 𝔫 a) t)`
* `act_U1_comp_point`: `(muTorsClosure M 𝔫 c).point τ ≫ act_U1Scheme M c a = (muTorsClosure M 𝔫 c).point ((gamma0MuTorsAct M c a).1⁻¹ • τ)`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits NumberField Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine New.Variety
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.NormModel

section MuTorsionAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

lemma muTorsActEnd_exists {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    ∃ g : (muTorsClosure M 𝔫 c).scheme ⟶ (muTorsClosure M 𝔫 c).scheme,
      g ≫ (muTorsClosure M 𝔫 c).proj (Sum.inl ()) = (muTorsClosure M 𝔫 c).proj (Sum.inl ()) ∧
      (∀ t : MuTorsIdx P 𝔫 c,
        g ≫ (muTorsClosure M 𝔫 c).proj (Sum.inr t) =
          (muTorsClosure M 𝔫 c).proj (Sum.inr (muTorsAct (crtRep p 𝔫 a) t))) ∧
      (∀ τ : HilbertHalfSpace F,
        (muTorsClosure M 𝔫 c).point τ ≫ g =
          (muTorsClosure M 𝔫 c).point ((gamma0MuTorsAct M c a).1⁻¹ • τ)) := by
  let C := muTorsClosure M 𝔫 c
  let γ₀ := (gamma0MuTorsAct M c a).1
  let f : (k : MuTorsTargetIdx P 𝔫 c) → (C.scheme ⟶ muTorsTarget M 𝔫 c k)
    | Sum.inl () => C.proj (Sum.inl ())
    | Sum.inr t => C.proj (Sum.inr (muTorsAct (crtRep p 𝔫 a) t))
  have hpt : ∀ (τ : HilbertHalfSpace F) (k : MuTorsTargetIdx P 𝔫 c),
      C.point τ ≫ f k = muTorsPts M 𝔫 c k (γ₀⁻¹ • τ) := by
    intro τ k
    obtain ⟨hη, h_tors⟩ := rm_fiber_invariance_of_muTorsGamma M c a (γ₀⁻¹ • τ)
    rw [smul_inv_smul] at hη h_tors
    cases k with
    | inl u =>
      cases u
      change C.point τ ≫ C.proj (Sum.inl ()) = _
      rw [ReducedClosure.point_comp_proj]
      apply OverMorphism.ext
      change (M.X c).ηU τ = (M.X c).ηU (γ₀⁻¹ • τ)
      exact hη
    | inr t =>
      change C.point τ ≫ C.proj (Sum.inr (muTorsAct (crtRep p 𝔫 a) t)) = _
      rw [ReducedClosure.point_comp_proj]
      exact (h_tors t).symm
  obtain ⟨g, hg_proj, hg_pt⟩ :=
    ReducedClosure.exists_lift C (fun τ ↦ γ₀⁻¹ • τ) f hpt
  exact ⟨g, hg_proj (Sum.inl ()), fun t ↦ hg_proj (Sum.inr t), hg_pt⟩

/-- Underlying endomorphism of `muTorsClosure M 𝔫 c` over `Spec M.OGlob` for
`a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ`. -/
def muTorsActScheme {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    (muTorsClosure M 𝔫 c).scheme ⟶ (muTorsClosure M 𝔫 c).scheme :=
  (muTorsActEnd_exists M c a).choose

@[simp]
lemma muTorsActScheme_comp_inl {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    muTorsActScheme M c a ≫ (muTorsClosure M 𝔫 c).proj (Sum.inl ()) =
      (muTorsClosure M 𝔫 c).proj (Sum.inl ()) :=
  (muTorsActEnd_exists M c a).choose_spec.1

@[simp]
lemma muTorsActScheme_comp_inr {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (t : MuTorsIdx P 𝔫 c) :
    muTorsActScheme M c a ≫ (muTorsClosure M 𝔫 c).proj (Sum.inr t) =
      (muTorsClosure M 𝔫 c).proj (Sum.inr (muTorsAct (crtRep p 𝔫 a) t)) :=
  (muTorsActEnd_exists M c a).choose_spec.2.1 t

lemma muTorsActScheme_comp_point {P : PolarizationData F} {p : ℕ} [Fact p.Prime]
    {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (τ : HilbertHalfSpace F) :
    (muTorsClosure M 𝔫 c).point τ ≫ muTorsActScheme M c a =
      (muTorsClosure M 𝔫 c).point ((gamma0MuTorsAct M c a).1⁻¹ • τ) :=
  (muTorsActEnd_exists M c a).choose_spec.2.2 τ

lemma muTorsActScheme_one {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    muTorsActScheme M c 1 = 𝟙 (muTorsClosure M 𝔫 c).scheme := by
  refine ReducedClosure.hom_ext (muTorsClosure M 𝔫 c) fun j ↦ ?_
  cases j with
  | inl u => cases u; simp [muTorsActScheme_comp_inl]
  | inr t =>
    rw [muTorsActScheme_comp_inr, Category.id_comp]
    congr 2
    rw [muTorsAct_eq_of_sub_mem (r₁ := crtRep p 𝔫 1) (r₂ := 1) (crtRep_one_sub_mem p 𝔫) t,
      muTorsAct_one]

lemma muTorsActScheme_comp {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a b : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    muTorsActScheme M c a ≫ muTorsActScheme M c b = muTorsActScheme M c (a * b) := by
  refine ReducedClosure.hom_ext (muTorsClosure M 𝔫 c) fun j ↦ ?_
  cases j with
  | inl u => cases u; simp [Category.assoc, muTorsActScheme_comp_inl]
  | inr t =>
    rw [Category.assoc, muTorsActScheme_comp_inr, muTorsActScheme_comp_inr,
      muTorsActScheme_comp_inr]
    congr 2
    rw [← muTorsAct_mul]
    exact muTorsAct_eq_of_sub_mem (crtRep_mul_sub_mem p 𝔫 a b) t

/-- Algebraic `(𝓞 F / 𝔓)ˣ`-action on `U_1(c)` as a group homomorphism into automorphisms over
`(M.X c).U_ab`. -/
def act_U1 {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) :
    (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ →* CategoryTheory.Aut (Over.mk (u1ToUab M 𝔫 c)) where
  toFun a :=
    let toHom (x : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
        Over.mk (u1ToUab M 𝔫 c) ⟶ Over.mk (u1ToUab M 𝔫 c) :=
      Over.homMk (muTorsActScheme M c x).left <| by
        change (muTorsActScheme M c x).left ≫ ((muTorsClosure M 𝔫 c).proj (Sum.inl ())).left =
          ((muTorsClosure M 𝔫 c).proj (Sum.inl ())).left
        rw [← Over.comp_left, muTorsActScheme_comp_inl]
    { asIso :=
      { hom := toHom a
        inv := toHom a⁻¹
        hom_inv_id := OverMorphism.ext <| by
          change (muTorsActScheme M c a ≫ muTorsActScheme M c a⁻¹).left = 𝟙 (U_1 M 𝔫 c)
          rw [muTorsActScheme_comp, mul_inv_cancel, muTorsActScheme_one]; rfl
        inv_hom_id := OverMorphism.ext <| by
          change (muTorsActScheme M c a⁻¹ ≫ muTorsActScheme M c a).left = 𝟙 (U_1 M 𝔫 c)
          rw [muTorsActScheme_comp, inv_mul_cancel, muTorsActScheme_one]; rfl } }
  map_one' := by
    ext1; ext1
    exact OverMorphism.ext <| by
      change (muTorsActScheme M c 1).left = 𝟙 (U_1 M 𝔫 c)
      rw [muTorsActScheme_one]; rfl
  map_mul' a b := by
    ext1; ext1
    exact OverMorphism.ext <| by
      change (muTorsActScheme M c (a * b)).left =
        (muTorsActScheme M c b ≫ muTorsActScheme M c a).left
      rw [muTorsActScheme_comp, mul_comm a b]

lemma act_U1_hom_left {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    (act_U1 M c a).asIso.hom.left = (muTorsActScheme M c a).left := rfl

lemma act_U1_comp_u1ToUab {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) :
    (act_U1 M c a).asIso.hom.left ≫ u1ToUab M 𝔫 c = u1ToUab M 𝔫 c :=
  Over.w (act_U1 M c a).asIso.hom

lemma act_U1_comp_u1ToTorsion {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}
    (M : S7CommonGlobalModels P p (primeToPNorm p 𝔫) (not_dvd_primeToPNorm p 𝔫))
    (c : NarrowClassGroup F) (a : (𝓞 F ⧸ (pPartIdeal p 𝔫).1)ˣ) (t : MuTorsIdx P 𝔫 c) :
    (act_U1 M c a).asIso.hom.left ≫ u1ToTorsion M 𝔫 c t =
      u1ToTorsion M 𝔫 c (muTorsAct (crtRep p 𝔫 a) t) := by
  change (muTorsActScheme M c a).left ≫ ((muTorsClosure M 𝔫 c).proj (Sum.inr t)).left = _
  rw [← Over.comp_left, muTorsActScheme_comp_inr]

end MuTorsionAction

end Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
