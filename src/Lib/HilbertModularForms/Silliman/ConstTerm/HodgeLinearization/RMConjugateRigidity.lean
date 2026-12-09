module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaStructure
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMPolarizedRigidity
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.UniformisationLift
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Polarized Rigidity for `σ`-Conjugated RM Fibers and Galois-Descent Uniqueness

Extends `RMPolarizedRigidity` to `σ`-conjugates `specMap σ.toRingHom ≫ X.ηU τ` (`σ : ℂ ≃+* ℂ`,
including any `σ : ℂ ≃ₐ[K] ℂ` via `σ.toRingEquiv`) and fixed-point Galois-conjugate descent:
1. `rm_aut_eq_id_of_picPow_and_dualLevel_conj` & `rm_aut_eq_id_of_picPow_and_level_conj`:
   rigidity on `X.fiber (specMap σ.toRingHom ≫ X.ηU τ)`.
2. `rm_iso_unique_of_picPow_and_level_conj_of_comp_add` & `rm_iso_unique_of_picPow_and_level_conj`:
   uniqueness of isomorphisms `f₁, f₂ : B ≅ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)`.
3. `rm_iso_eq_sigma_conj_of_picPow_and_level`: at a `σ`-fixed analytic point
   `specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ`, a `σ`-conjugate `f₂` of `f₁ : B ≅ X.fiber (X.ηU τ)`
   (compatible with a base-change morphism `pB` preserving `K • f₁^* [N]` and the level points)
   satisfies `f₂ = f₁`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

section SigmaConjugateHelpers

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

lemma specMap_ringEquiv_symm_comp (σ : ℂ ≃+* ℂ) :
    specMap σ.symm.toRingHom ≫ specMap σ.toRingHom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of ℂ)
  apply CommRingCat.hom_ext
  ext x
  exact σ.symm_apply_apply x

lemma specMap_ringEquiv_comp_symm (σ : ℂ ≃+* ℂ) :
    specMap σ.toRingHom ≫ specMap σ.symm.toRingHom = 𝟙 (Spec (CommRingCat.of ℂ)) := by
  rw [specMap, specMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  convert Spec.map_id (CommRingCat.of ℂ)
  apply CommRingCat.hom_ext
  ext x
  exact σ.apply_symm_apply x

private lemma fiberMap_left_comp_toFamily (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' S : Scheme.{0}} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme} {t : S ⟶ X.U_ab.toScheme}
    (h : b ≫ t = t') :
    (X.fiberMap h).left ≫ (X.toFamily t).left = (X.toFamily t').left :=
  (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).isPullback.lift_fst _ _ _

private lemma fiberBundle_pull_fiberMap (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' S : Scheme.{0}} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme} {t : S ⟶ X.U_ab.toScheme}
    (h : b ≫ t = t') :
    (X.fiberBundle t).pull (X.fiberMap h).left = X.fiberBundle t' := by
  rw [RMConcreteFamily.fiberBundle, ← LineBundle.pull_comp, fiberMap_left_comp_toFamily X h]

private lemma fiberMap_comp_left_eq_id (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S₁ S₂ : Scheme.{0}} {b₁ : S₁ ⟶ S₂} {b₂ : S₂ ⟶ S₁} (hb : b₁ ≫ b₂ = 𝟙 S₁)
    {t₁ : S₁ ⟶ X.U_ab.toScheme} {t₂ : S₂ ⟶ X.U_ab.toScheme}
    (h₁ : b₁ ≫ t₂ = t₁) (h₂ : b₂ ≫ t₁ = t₂) :
    (X.fiberMap h₁).left ≫ (X.fiberMap h₂).left = 𝟙 (X.fiber t₁).left := by
  have hpb := (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t₁).isPullback
  refine hpb.hom_ext ?_ ?_
  · rw [Category.assoc, fiberMap_left_comp_toFamily X h₂, fiberMap_left_comp_toFamily X h₁]
    exact (Category.id_comp _).symm
  · rw [Category.assoc, (X.fiberMap h₂).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc, (X.fiberMap h₁).w]
    dsimp only [Over.map_obj_hom]
    rw [Category.assoc, hb, Category.comp_id]
    exact (Category.id_comp _).symm

private lemma fiberMap_conj_inv_comp_left (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ) :
    let y := specMap σ.toRingHom ≫ X.ηU τ
    have h_inv : specMap σ.symm.toRingHom ≫ y = X.ηU τ := by
      rw [← Category.assoc, specMap_ringEquiv_symm_comp, Category.id_comp]
    (X.fiberMap h_inv).left ≫
        (X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)).left =
      𝟙 (X.fiber (X.ηU τ)).left := by
  intro y h_inv
  exact fiberMap_comp_left_eq_id X (specMap_ringEquiv_symm_comp σ) h_inv rfl

private lemma fiberMap_conj_comp_inv_left (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ) :
    let y := specMap σ.toRingHom ≫ X.ηU τ
    have h_inv : specMap σ.symm.toRingHom ≫ y = X.ηU τ := by
      rw [← Category.assoc, specMap_ringEquiv_symm_comp, Category.id_comp]
    (X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)).left ≫
        (X.fiberMap h_inv).left =
      𝟙 (X.fiber y).left := by
  intro y h_inv
  exact fiberMap_comp_left_eq_id X (specMap_ringEquiv_comp_symm σ) rfl h_inv

private lemma pullSection_comp_fiberMap_left (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    {S' S : Scheme.{0}} {b : S' ⟶ S} {t' : S' ⟶ X.U_ab.toScheme} {t : S ⟶ X.U_ab.toScheme}
    (h : b ≫ t = t') (sec : 𝟙_ (Over X.U_ab.toScheme) ⟶ X.A_U) :
    ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t').pullSection sec).left ≫
        (X.fiberMap h).left =
      b ≫ ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).pullSection sec).left := by
  have hpb := (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).isPullback
  refine hpb.hom_ext ?_ ?_
  · rw [Category.assoc, fiberMap_left_comp_toFamily X h,
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t').pullSection_comp,
      Category.assoc, (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).pullSection_comp,
      ← Category.assoc, h]
  · rw [Category.assoc, (X.fiberMap h).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc,
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t').pullSection sec).w,
      Category.assoc,
      ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) t).pullSection sec).w]
    simp

/-- Conjugate an endomorphism `j` of `X.fiber (specMap σ ≫ X.ηU τ)` back to `X.fiber (X.ηU τ)`
along `σ.symm`. -/
def rmConjEndo (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (j : X.fiber (specMap σ.toRingHom ≫ X.ηU τ) ⟶ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)) :
    X.fiber (X.ηU τ) ⟶ X.fiber (X.ηU τ) :=
  let y := specMap σ.toRingHom ≫ X.ηU τ
  have h_inv : specMap σ.symm.toRingHom ≫ y = X.ηU τ := by
    rw [← Category.assoc, specMap_ringEquiv_symm_comp, Category.id_comp]
  Over.homMk
    ((X.fiberMap h_inv).left ≫ j.left ≫
      (X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)).left) <| by
    rw [Category.assoc, Category.assoc,
      (X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)).w]
    dsimp only [Over.map_obj_hom]
    rw [← Category.assoc j.left, j.w, ← Category.assoc, (X.fiberMap h_inv).w]
    dsimp only [Over.map_obj_hom]
    rw [Category.assoc, specMap_ringEquiv_symm_comp, Category.comp_id]

private lemma isAdditive_rmConjEndo (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (j : X.fiber (specMap σ.toRingHom ≫ X.ηU τ) ⟶ X.fiber (specMap σ.toRingHom ≫ X.ηU τ))
    [IsAdditive j] :
    IsAdditive (rmConjEndo X τ σ j) := by
  let y := specMap σ.toRingHom ≫ X.ηU τ
  have h_inv : specMap σ.symm.toRingHom ≫ y = X.ηU τ := by
    rw [← Category.assoc, specMap_ringEquiv_symm_comp, Category.id_comp]
  let q := X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)
  let q' := X.fiberMap h_inv
  have hq := rmConcreteFamily_fiberMap_isGroupBaseChange X
    (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)
  have hq' := rmConcreteFamily_fiberMap_isGroupBaseChange X h_inv
  let A₀ := X.fiber (X.ηU τ)
  refine isAdditive_of_universal <| hq'.pointEquiv.injective <| ?_
  have h_comm (u : A₀ ⊗ A₀ ⟶ A₀) :
      hq'.pointEquiv (u ≫ rmConjEndo X τ σ j) = hq'.pointEquiv u ≫ j := by
    apply OverMorphism.ext
    change (u.left ≫ (q'.left ≫ j.left ≫ q.left)) ≫ q'.left = (u.left ≫ q'.left) ≫ j.left
    rw [Category.assoc, Category.assoc, Category.assoc, fiberMap_conj_comp_inv_left X τ σ,
      Category.comp_id, Category.assoc]
  rw [h_comm, hq'.pointEquiv.map_add, hq'.pointEquiv.map_add, h_comm, h_comm, add_comp]

end SigmaConjugateHelpers

section RMConjugateRigidity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}

/-- **Polarized Rigidity at a `σ`-Conjugated Analytic Point (base level `r * r * n`)**:
for any `σ : ℂ ≃+* ℂ`, an additive endomorphism `j` of `X.fiber (specMap σ ≫ X.ηU τ)` preserving
`K • fiberBundle.picClass` (`0 < K`) and fixing the pulled-back `X.dualLevelSections` equals `𝟙`. -/
theorem rm_aut_eq_id_of_picPow_and_dualLevel_conj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    {j : X.fiber (specMap σ.toRingHom ≫ X.ηU τ) ⟶ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)}
    [IsAdditive j] {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass)
    (h_sec : ∀ ω : RMLevelIndex P e (r * r * n),
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (specMap σ.toRingHom ≫ X.ηU τ)).pullSection
          (X.dualLevelSections ω) ≫ j =
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (specMap σ.toRingHom ≫ X.ηU τ)).pullSection
          (X.dualLevelSections ω)) :
    j = 𝟙 (X.fiber (specMap σ.toRingHom ≫ X.ηU τ)) := by
  let y := specMap σ.toRingHom ≫ X.ηU τ
  have h_inv : specMap σ.symm.toRingHom ≫ y = X.ηU τ := by
    rw [← Category.assoc, specMap_ringEquiv_symm_comp, Category.id_comp]
  let q := X.fiberMap (rfl : specMap σ.toRingHom ≫ X.ηU τ = y)
  let q' := X.fiberMap h_inv
  let j₀ := rmConjEndo X τ σ j
  have : IsAdditive j₀ := isAdditive_rmConjEndo X τ σ j
  have hN_q : (X.fiberBundle (X.ηU τ)).picClass.pull q.left = (X.fiberBundle y).picClass :=
    (Pic.pull_picClass ..).symm.trans (congrArg LineBundle.picClass (fiberBundle_pull_fiberMap X rfl))
  have hN_q' : (X.fiberBundle y).picClass.pull q'.left = (X.fiberBundle (X.ηU τ)).picClass :=
    (Pic.pull_picClass ..).symm.trans (congrArg LineBundle.picClass (fiberBundle_pull_fiberMap X h_inv))
  have hj₀_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull j₀.left =
      K • (X.fiberBundle (X.ηU τ)).picClass := by
    have h1 : j₀.left = q'.left ≫ j.left ≫ q.left := rfl
    rw [h1, Pic.pull_comp, Pic.pull_comp, hN_q, ← map_nsmul (Pic.pull q'.left), h_pic,
      map_nsmul, hN_q']
  have hj₀_sec : ∀ ω : RMLevelIndex P e (r * r * n),
      (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) ≫ j₀ =
        (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω) := fun ω ↦ by
    rw [← rm_dualLevelSection_eq_expMap_rmLevelLift X τ ω]
    apply OverMorphism.ext
    change ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection
        (X.dualLevelSections ω)).left ≫ (q'.left ≫ j.left ≫ q.left) = _
    rw [← Category.assoc, pullSection_comp_fiberMap_left X h_inv (X.dualLevelSections ω),
      Category.assoc, ← Category.assoc _ j.left, ← Over.comp_left, h_sec ω,
      ← Category.assoc, ← pullSection_comp_fiberMap_left X h_inv (X.dualLevelSections ω),
      Category.assoc, fiberMap_conj_inv_comp_left X τ σ, Category.comp_id]
  have hj₀_id : j₀ = 𝟙 (X.fiber (X.ηU τ)) :=
    rm_aut_eq_id_of_picPow_and_baseLevel X τ hK hj₀_pic hj₀_sec
  apply OverMorphism.ext
  have hleft : q'.left ≫ j.left ≫ q.left = 𝟙 (X.fiber (X.ηU τ)).left :=
    congrArg CommaMorphism.left hj₀_id
  calc j.left = (q.left ≫ q'.left) ≫ j.left ≫ (q.left ≫ q'.left) := by
        rw [fiberMap_conj_comp_inv_left X τ σ]; simp [y]
    _ = q.left ≫ (q'.left ≫ j.left ≫ q.left) ≫ q'.left := by simp only [Category.assoc]
    _ = q.left ≫ q'.left := by rw [hleft, Category.id_comp]
    _ = 𝟙 (X.fiber y).left := fiberMap_conj_comp_inv_left X τ σ

/-- **Polarized Rigidity at a `σ`-Conjugated Analytic Point (full level sections)**:
for any `σ : ℂ ≃+* ℂ`, an additive endomorphism `j` of `X.fiber (specMap σ ≫ X.ηU τ)` preserving
`K • fiberBundle.picClass` (`0 < K`) and fixing all `X.fiberSections (specMap σ ≫ X.ηU τ) ω`
equals `𝟙`. -/
theorem rm_aut_eq_id_of_picPow_and_level_conj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    {j : X.fiber (specMap σ.toRingHom ≫ X.ηU τ) ⟶ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)}
    [IsAdditive j] {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull j.left =
      K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass)
    (h_sec : ∀ ω : RMLevelIndex P e (r ^ i * (r * r * n)),
      X.fiberSections (specMap σ.toRingHom ≫ X.ηU τ) ω ≫ j =
        X.fiberSections (specMap σ.toRingHom ≫ X.ηU τ) ω) :
    j = 𝟙 (X.fiber (specMap σ.toRingHom ≫ X.ηU τ)) := by
  refine rm_aut_eq_id_of_picPow_and_dualLevel_conj X τ σ hK h_pic fun ω ↦ ?_
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hM0 : r ^ i * (r * r * n) ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  let ι_lvl := (exists_addMonoidHom_rmLevelIndexMap P e (dvd_mul_left _ _) hM0).choose
  exact h_sec (ι_lvl ω)

/-- `σ`-conjugate isomorphism uniqueness assuming `[IsAdditive (f₁.inv ≫ f₂.hom)]`. -/
theorem rm_iso_unique_of_picPow_and_level_conj_of_comp_add
    (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    {B : Over (Spec (CommRingCat.of ℂ))}
    (f₁ f₂ : B ≅ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)) [IsAdditive (f₁.inv ≫ f₂.hom)]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull f₂.hom.left)
    {ι_pt : Type*} (pts : ι_pt → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (h_agree : ∀ a : ι_pt, pts a ≫ f₁.hom = pts a ≫ f₂.hom)
    (h_cover : ∀ ω : RMLevelIndex P e (r * r * n),
      ∃ a : ι_pt, pts a ≫ f₁.hom =
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (specMap σ.toRingHom ≫ X.ηU τ)).pullSection
          (X.dualLevelSections ω)) :
    f₁ = f₂ := by
  let y := specMap σ.toRingHom ≫ X.ηU τ
  let j : X.fiber y ⟶ X.fiber y := f₁.inv ≫ f₂.hom
  have hj_pic : K • (X.fiberBundle y).picClass.pull j.left =
      K • (X.fiberBundle y).picClass := by
    have hpull := congrArg (Pic.pull f₁.inv.left) h_pic
    simp only [map_nsmul, ← Pic.pull_comp] at hpull
    have h1 : f₁.inv.left ≫ f₁.hom.left = 𝟙 (X.fiber y).left := by
      rw [← Over.comp_left, f₁.inv_hom_id]; rfl
    rw [h1, Pic.pull_id] at hpull
    exact hpull.symm
  have hj_sec : ∀ ω : RMLevelIndex P e (r * r * n),
      (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) y).pullSection
          (X.dualLevelSections ω) ≫ j =
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) y).pullSection
          (X.dualLevelSections ω) := fun ω ↦ by
    obtain ⟨a, ha⟩ := h_cover ω
    rw [← ha, Category.assoc, ← Category.assoc f₁.hom f₁.inv, f₁.hom_inv_id, Category.id_comp,
      h_agree a]
  have hj_id : f₁.inv ≫ f₂.hom = 𝟙 (X.fiber y) :=
    rm_aut_eq_id_of_picPow_and_dualLevel_conj X τ σ hK hj_pic hj_sec
  apply Iso.ext
  calc f₁.hom = f₁.hom ≫ 𝟙 (X.fiber y) := (Category.comp_id _).symm
    _ = f₁.hom ≫ (f₁.inv ≫ f₂.hom) := by rw [hj_id]
    _ = (f₁.hom ≫ f₁.inv) ≫ f₂.hom := (Category.assoc _ _ _).symm
    _ = f₂.hom := by rw [f₁.hom_inv_id, Category.id_comp]

/-- **`σ`-Conjugate Isomorphism Uniqueness**: given two additive `Spec ℂ`-isomorphisms
`f₁, f₂ : B ≅ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)` agreeing on points covering the
`r * r * n`-level sections and satisfying `K • f₁^* [N] = K • f₂^* [N]` (`0 < K`), we have
`f₁ = f₂`. -/
theorem rm_iso_unique_of_picPow_and_level_conj (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    {B : Over (Spec (CommRingCat.of ℂ))} [AddObj B]
    (f₁ f₂ : B ≅ X.fiber (specMap σ.toRingHom ≫ X.ηU τ)) [IsAdditive f₁.hom] [IsAdditive f₂.hom]
    {K : ℕ} (hK : 0 < K)
    (h_pic : K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (specMap σ.toRingHom ≫ X.ηU τ)).picClass.pull f₂.hom.left)
    {ι_pt : Type*} (pts : ι_pt → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (h_agree : ∀ a : ι_pt, pts a ≫ f₁.hom = pts a ≫ f₂.hom)
    (h_cover : ∀ ω : RMLevelIndex P e (r * r * n),
      ∃ a : ι_pt, pts a ≫ f₁.hom =
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (specMap σ.toRingHom ≫ X.ηU τ)).pullSection
          (X.dualLevelSections ω)) :
    f₁ = f₂ := by
  have : IsAdditive f₁.inv := isAdditive_iso_inv f₁
  have : IsAdditive (f₁.inv ≫ f₂.hom) := isAdditive_comp f₁.inv f₂.hom
  exact rm_iso_unique_of_picPow_and_level_conj_of_comp_add X τ σ f₁ f₂ hK h_pic pts h_agree h_cover

/-- **Galois-Descent Fixed-Point Rigidity (`f₂ = σ^* f₁ ⇒ f₂ = f₁`)**:
if `σ : ℂ ≃+* ℂ` fixes `X.ηU τ` (`hσ : specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ`), `pB` is a
semilinear self-map `(Over.map (specMap σ.toRingHom)).obj B ⟶ B`, and `f₂` is the `σ`-conjugate
of `f₁ : B ≅ X.fiber (X.ηU τ)` (meaning `f₂.hom.left ≫ (X.fiberMap hσ).left = pB.left ≫ f₁.hom.left`),
then whenever `pB` preserves `K • f₁^* [N]` (`0 < K`) and fixes a family of points mapped by `f₁`
onto the base `r * r * n`-level sections, we have **`f₂ = f₁`**. -/
theorem rm_iso_eq_sigma_conj_of_picPow_and_level (X : RMConcreteFamily P he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) (σ : ℂ ≃+* ℂ)
    (hσ : specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ)
    {B : Over (Spec (CommRingCat.of ℂ))} [AddObj B]
    (pB : (Over.map (specMap σ.toRingHom)).obj B ⟶ B)
    (f₁ f₂ : B ≅ X.fiber (X.ηU τ)) [IsAdditive f₁.hom] [IsAdditive f₂.hom]
    (hconj : f₂.hom.left ≫ (X.fiberMap hσ).left = pB.left ≫ f₁.hom.left)
    {K : ℕ} (hK : 0 < K)
    (h_pic_inv : (K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left).pull pB.left =
      K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left)
    {ι_pt : Type*} (pts : ι_pt → (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ B))
    (h_pts_inv : ∀ a : ι_pt, (pts a).left ≫ pB.left = specMap σ.toRingHom ≫ (pts a).left)
    (h_cover : ∀ ω : RMLevelIndex P e (r * r * n),
      ∃ a : ι_pt, pts a ≫ f₁.hom = (X.u τ).expMap (rmLevelLift P e (r * r * n) τ ω)) :
    f₂ = f₁ := by
  let q := X.fiberMap hσ
  have hσ_inv : specMap σ.symm.toRingHom ≫ X.ηU τ = X.ηU τ := by
    calc specMap σ.symm.toRingHom ≫ X.ηU τ
        = specMap σ.symm.toRingHom ≫ (specMap σ.toRingHom ≫ X.ηU τ) := by rw [hσ]
      _ = (specMap σ.symm.toRingHom ≫ specMap σ.toRingHom) ≫ X.ηU τ := (Category.assoc ..).symm
      _ = X.ηU τ := by rw [specMap_ringEquiv_symm_comp, Category.id_comp]
  let q_inv := X.fiberMap hσ_inv
  have hq_inv_right : q.left ≫ q_inv.left = 𝟙 (X.fiber (X.ηU τ)).left :=
    fiberMap_comp_left_eq_id X (specMap_ringEquiv_comp_symm σ) hσ hσ_inv
  have hq_mono : Mono q.left := ⟨fun {Z} g₁ g₂ hg ↦ by
    have := congrArg (· ≫ q_inv.left) hg
    simpa only [Over.map_obj_left, Category.assoc, hq_inv_right, Category.comp_id] using this⟩
  have hN_q : (X.fiberBundle (X.ηU τ)).picClass.pull q.left =
      (X.fiberBundle (X.ηU τ)).picClass :=
    (Pic.pull_picClass ..).symm.trans (congrArg LineBundle.picClass (fiberBundle_pull_fiberMap X hσ))
  have h_pic : K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left =
      K • (X.fiberBundle (X.ηU τ)).picClass.pull f₂.hom.left := by
    calc K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left
        = (K • (X.fiberBundle (X.ηU τ)).picClass.pull f₁.hom.left).pull pB.left := h_pic_inv.symm
      _ = K • (X.fiberBundle (X.ηU τ)).picClass.pull (pB.left ≫ f₁.hom.left) := by
          rw [map_nsmul, ← Pic.pull_comp]
      _ = K • (X.fiberBundle (X.ηU τ)).picClass.pull (f₂.hom.left ≫ q.left) := by rw [← hconj]
      _ = K • ((X.fiberBundle (X.ηU τ)).picClass.pull q.left).pull f₂.hom.left := by
          rw [Pic.pull_comp]
      _ = K • (X.fiberBundle (X.ηU τ)).picClass.pull f₂.hom.left := by rw [hN_q]
  -- Pick one point `a_of ω` for each base-level index `ω` and apply `rm_iso_unique_of_picPow_and_level`.
  choose a_of ha_of using h_cover
  have h_agree : ∀ ω : RMLevelIndex P e (r * r * n),
      pts (a_of ω) ≫ f₁.hom = pts (a_of ω) ≫ f₂.hom := fun ω ↦ by
    apply OverMorphism.ext
    refine (cancel_mono q.left).1 ?_
    have hsec : pts (a_of ω) ≫ f₁.hom =
        (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection
          (X.dualLevelSections ω) :=
      (ha_of ω).trans (rm_dualLevelSection_eq_expMap_rmLevelLift X τ ω).symm
    calc (pts (a_of ω) ≫ f₁.hom).left ≫ q.left
        = ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection
            (X.dualLevelSections ω)).left ≫ q.left := by rw [hsec]
      _ = specMap σ.toRingHom ≫
            ((isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection
              (X.dualLevelSections ω)).left :=
          pullSection_comp_fiberMap_left X hσ (X.dualLevelSections ω)
      _ = specMap σ.toRingHom ≫ (pts (a_of ω) ≫ f₁.hom).left := by rw [← hsec]
      _ = (specMap σ.toRingHom ≫ (pts (a_of ω)).left) ≫ f₁.hom.left := (Category.assoc ..).symm
      _ = ((pts (a_of ω)).left ≫ pB.left) ≫ f₁.hom.left := by rw [← h_pts_inv (a_of ω)]
      _ = (pts (a_of ω)).left ≫ (pB.left ≫ f₁.hom.left) := Category.assoc ..
      _ = (pts (a_of ω)).left ≫ (f₂.hom.left ≫ q.left) := by rw [← hconj]
      _ = (pts (a_of ω) ≫ f₂.hom).left ≫ q.left := (Category.assoc ..).symm
  exact (rm_iso_unique_of_picPow_and_level X τ f₁ f₂ hK h_pic (fun ω ↦ pts (a_of ω)) h_agree
    fun ω ↦ ⟨ω, ha_of ω⟩).symm

end RMConjugateRigidity

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
