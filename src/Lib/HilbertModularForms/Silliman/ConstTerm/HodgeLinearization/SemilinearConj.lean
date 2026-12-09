module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.CoprimeRep
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GenericField
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.QuotientComplexBase
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.RMConjugateRigidity
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Lift

/-!
# Semilinear Conjugation, `K`-Rational Level Sections, and Field-Quotient Correspondence

1. `isUnit_natCast_specField`: every `m ≠ 0` is a unit on `Spec (.of K)` for `[CharZero K]`.
2. `semilinearFiberAut_comp_symm`, `semilinearFiberAut_symm_comp`, `fiberMap_left_eq_semilinearFiberAut`.
3. `baseChangeSection` & `semilinearFiberAut_section`: base-changed sections are fixed by
   `semilinearFiberAut`.
4. `semilinearConjIso`: for `σ : ℂ ≃+* ℂ` fixing `η₁, η₂`, conjugating an isomorphism
   `e : C₁.baseChange η₁ ≅ C₂.baseChange η₂` produces an `AbelianScheme (Spec (.of ℂ))` isomorphism.
5. `abelianBaseChangeCompIso_rmAct` and `rmConcreteFamilyFieldLevelSection` (`K`-rational level
   sections and `RMAction` compatibility along `abelianBaseChangeCompIso`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
  New
open scoped nonZeroDivisors NumberField

attribute [local instance] CategoryTheory.Hom.monoid

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly

section SemilinearBasics

/-- Any nonzero natural number is a unit in `Γ(Spec (.of K), ⊤)` for a char-0 field `K`. -/
lemma isUnit_natCast_specField (K : Type) [Field K] [CharZero K] {m : ℕ} (hm : m ≠ 0) :
    IsUnit (m : Γ(Spec (.of K), ⊤)) := by
  have hK : IsUnit (m : K) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm)
  simpa [map_natCast] using hK.map (Scheme.ΓSpecIso (.of K)).inv.hom

lemma specMap_symm_comp_of_fixed {S : Scheme.{0}} {η : Spec (.of ℂ) ⟶ S} {σ : ℂ ≃+* ℂ}
    (hσ : New.specMap σ.toRingHom ≫ η = η) :
    New.specMap σ.symm.toRingHom ≫ η = η := by
  calc New.specMap σ.symm.toRingHom ≫ η
      = New.specMap σ.symm.toRingHom ≫ (New.specMap σ.toRingHom ≫ η) := by rw [hσ]
    _ = (New.specMap σ.symm.toRingHom ≫ New.specMap σ.toRingHom) ≫ η := (Category.assoc ..).symm
    _ = η := by rw [specMap_ringEquiv_symm_comp, Category.id_comp]

lemma semilinearFiberAut_comp_symm {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    semilinearFiberAut C hσ ≫ semilinearFiberAut C (specMap_symm_comp_of_fixed hσ) =
      𝟙 (C.baseChange η).toScheme := by
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, semilinearFiberAut_fst, semilinearFiberAut_fst, Category.id_comp]
  · rw [Category.assoc, semilinearFiberAut_snd, semilinearFiberAut_snd_assoc,
      specMap_ringEquiv_comp_symm, Category.comp_id, Category.id_comp]

lemma semilinearFiberAut_symm_comp {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) :
    semilinearFiberAut C (specMap_symm_comp_of_fixed hσ) ≫ semilinearFiberAut C hσ =
      𝟙 (C.baseChange η).toScheme := by
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, semilinearFiberAut_fst, semilinearFiberAut_fst, Category.id_comp]
  · rw [Category.assoc, semilinearFiberAut_snd, semilinearFiberAut_snd_assoc,
      specMap_ringEquiv_symm_comp, Category.comp_id, Category.id_comp]

/-- `X.fiberMap hσ` coincides on underlying schemes with `semilinearFiberAut (rmAbelianScheme X)`. -/
lemma fiberMap_left_eq_semilinearFiberAut
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    (τ : HilbertHalfSpace F) {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ X.ηU τ = X.ηU τ) :
    ((X.fiberMap hσ).left : ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme ⟶
        ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme) =
      semilinearFiberAut (rmAbelianScheme X) hσ := by
  let q : ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme ⟶
      ((rmAbelianScheme X).baseChange (X.ηU τ)).toScheme := (X.fiberMap hσ).left
  change q = semilinearFiberAut (rmAbelianScheme X) hσ
  refine bc_hom_ext ?_ ?_
  · rw [semilinearFiberAut_fst]
    exact (New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).isPullback.lift_fst ..
  · rw [semilinearFiberAut_snd]
    exact (X.fiberMap hσ).w

/-- Base change of a section `s : S ⟶ C.toScheme` to a `Spec ℂ`-section of `C.baseChange η`. -/
def baseChangeSection {S : Scheme.{0}} (C : AbelianScheme S) (η : Spec (.of ℂ) ⟶ S)
    (s : S ⟶ C.toScheme) (hs : s ≫ C.toOver.hom = 𝟙 S) :
    𝟙_ (Over (Spec (.of ℂ))) ⟶ (C.baseChange η).toOver :=
  Over.homMk
    (show Spec (.of ℂ) ⟶ pullback C.toOver.hom η from
      pullback.lift (η ≫ s) (𝟙 (Spec (.of ℂ)))
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
    (by change pullback.lift _ _ _ ≫ pullback.snd _ _ = 𝟙 _; exact pullback.lift_snd ..)

lemma baseChangeSection_fst {S : Scheme.{0}} (C : AbelianScheme S) (η : Spec (.of ℂ) ⟶ S)
    (s : S ⟶ C.toScheme) (hs : s ≫ C.toOver.hom = 𝟙 S) :
    (baseChangeSection C η s hs).left ≫ BoundaryFrame.bcFst C η = η ≫ s :=
  pullback.lift_fst ..

lemma baseChangeSection_snd {S : Scheme.{0}} (C : AbelianScheme S) (η : Spec (.of ℂ) ⟶ S)
    (s : S ⟶ C.toScheme) (hs : s ≫ C.toOver.hom = 𝟙 S) :
    (baseChangeSection C η s hs).left ≫ BoundaryFrame.bcSnd C η = 𝟙 (Spec (.of ℂ)) :=
  pullback.lift_snd ..

/-- Any base-changed section is fixed by `semilinearFiberAut`. -/
lemma semilinearFiberAut_section {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η)
    (s : S ⟶ C.toScheme) (hs : s ≫ C.toOver.hom = 𝟙 S) :
    (baseChangeSection C η s hs).left ≫ semilinearFiberAut C hσ =
      New.specMap σ.toRingHom ≫ (baseChangeSection C η s hs).left := by
  refine bc_hom_ext ?_ ?_
  · rw [Category.assoc, semilinearFiberAut_fst, baseChangeSection_fst, Category.assoc,
      baseChangeSection_fst, ← Category.assoc, hσ]
  · rw [Category.assoc, semilinearFiberAut_snd, ← Category.assoc, baseChangeSection_snd,
      Category.assoc, baseChangeSection_snd, Category.comp_id]
    exact Category.id_comp _

/-- Semilinear pushforward of `Z`-points of `C.baseChange η` along `semilinearFiberAut C hσ`. -/
def semilinearPush {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) (Z : Over (Spec (.of ℂ)))
    (u : Z ⟶ (C.baseChange η).toOver) :
    Over.mk (Z.hom ≫ New.specMap σ.toRingHom) ⟶ (C.baseChange η).toOver :=
  Over.homMk (u.left ≫ semilinearFiberAut C hσ) <| by
    have hu : u.left ≫ BoundaryFrame.bcSnd C η = Z.hom := Over.w u
    change u.left ≫ semilinearFiberAut C hσ ≫ BoundaryFrame.bcSnd C η = Z.hom ≫ New.specMap σ.toRingHom
    rw [semilinearFiberAut_snd, ← Category.assoc, hu]

lemma semilinearPush_mul_one {S : Scheme.{0}} (C : AbelianScheme S) {η : Spec (.of ℂ) ⟶ S}
    {σ : ℂ ≃+* ℂ} (hσ : New.specMap σ.toRingHom ≫ η = η) (Z : Over (Spec (.of ℂ))) :
    (∀ u v, semilinearPush C hσ Z (u * v) = semilinearPush C hσ Z u * semilinearPush C hσ Z v) ∧
    semilinearPush C hσ Z 1 = 1 := by
  let Zσ : Over (Spec (.of ℂ)) := Over.mk (Z.hom ≫ New.specMap σ.toRingHom)
  let eZ : (Over.map η).obj Zσ ≅ (Over.map η).obj Z :=
    Over.isoMk (Iso.refl Z.left) (by change 𝟙 Z.left ≫ Z.hom ≫ η = (Z.hom ≫ New.specMap σ.toRingHom) ≫ η
                                     rw [Category.id_comp, Category.assoc, hσ])
  have hpush (u : Z ⟶ (C.baseChange η).toOver) :
      abelianBaseChangePointEquiv η C Zσ (semilinearPush C hσ Z u) =
        eZ.hom ≫ abelianBaseChangePointEquiv η C Z u := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, abelianBaseChangePointEquiv_apply, abelianBaseChangePointEquiv_apply]
    change (u.left ≫ semilinearFiberAut C hσ) ≫ BoundaryFrame.bcFst C η =
      𝟙 Z.left ≫ u.left ≫ BoundaryFrame.bcFst C η
    rw [Category.id_comp, Category.assoc, semilinearFiberAut_fst]
  refine ⟨fun u v ↦ (abelianBaseChangePointEquiv η C Zσ).injective ?_,
    (abelianBaseChangePointEquiv η C Zσ).injective ?_⟩
  · rw [map_mul, hpush (u * v), map_mul, hpush u, hpush v, MonObj.comp_mul]
  · rw [map_one, hpush 1, map_one, MonObj.comp_one]

/-- Conjugating an isomorphism `e : C₁.baseChange η₁ ≅ C₂.baseChange η₂` by `semilinearFiberAut`
produces an `AbelianScheme (Spec (.of ℂ))` isomorphism (automatically `IsMonHom`). -/
def semilinearConjIso {S₁ S₂ : Scheme.{0}} (C₁ : AbelianScheme S₁) (C₂ : AbelianScheme S₂)
    {η₁ : Spec (.of ℂ) ⟶ S₁} {η₂ : Spec (.of ℂ) ⟶ S₂} {σ : ℂ ≃+* ℂ}
    (hσ₁ : New.specMap σ.toRingHom ≫ η₁ = η₁) (hσ₂ : New.specMap σ.toRingHom ≫ η₂ = η₂)
    (e : C₁.baseChange η₁ ≅ C₂.baseChange η₂) :
    C₁.baseChange η₁ ≅ C₂.baseChange η₂ := by
  let A := C₁.baseChange η₁; let B := C₂.baseChange η₂
  let p₁ := semilinearFiberAut C₁ hσ₁
  let p₁' := semilinearFiberAut C₁ (specMap_symm_comp_of_fixed hσ₁)
  let p₂ := semilinearFiberAut C₂ hσ₂
  let p₂' := semilinearFiberAut C₂ (specMap_symm_comp_of_fixed hσ₂)
  have hew : (AbelianScheme.toOverHom e.hom).left ≫ BoundaryFrame.bcSnd C₂ η₂ =
      BoundaryFrame.bcSnd C₁ η₁ := Over.w (AbelianScheme.toOverHom e.hom)
  have heiw : (AbelianScheme.toOverHom e.inv).left ≫ BoundaryFrame.bcSnd C₁ η₁ =
      BoundaryFrame.bcSnd C₂ η₂ := Over.w (AbelianScheme.toOverHom e.inv)
  let g_hom : A.toOver ⟶ B.toOver :=
    Over.homMk (p₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫ p₂') <| by
      change p₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫ p₂' ≫ BoundaryFrame.bcSnd C₂ η₂ =
        BoundaryFrame.bcSnd C₁ η₁
      rw [semilinearFiberAut_snd, ← Category.assoc ((AbelianScheme.toOverHom e.hom).left), hew,
        semilinearFiberAut_snd_assoc, specMap_ringEquiv_comp_symm, Category.comp_id]
  let g_inv : B.toOver ⟶ A.toOver :=
    Over.homMk (p₂ ≫ (AbelianScheme.toOverHom e.inv).left ≫ p₁') <| by
      change p₂ ≫ (AbelianScheme.toOverHom e.inv).left ≫ p₁' ≫ BoundaryFrame.bcSnd C₁ η₁ =
        BoundaryFrame.bcSnd C₂ η₂
      rw [semilinearFiberAut_snd, ← Category.assoc ((AbelianScheme.toOverHom e.inv).left), heiw,
        semilinearFiberAut_snd_assoc, specMap_ringEquiv_comp_symm, Category.comp_id]
  let g_iso : A.toOver ≅ B.toOver :=
    { hom := g_hom, inv := g_inv
      hom_inv_id := by
        apply Over.OverMorphism.ext
        have he : (AbelianScheme.toOverHom e.hom).left ≫ (AbelianScheme.toOverHom e.inv).left = 𝟙 _ := by
          rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, e.hom_inv_id]; rfl
        change (p₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫ p₂') ≫
            (p₂ ≫ (AbelianScheme.toOverHom e.inv).left ≫ p₁') = 𝟙 _
        simp only [Category.assoc]
        rw [← Category.assoc p₂' p₂, semilinearFiberAut_symm_comp C₂ hσ₂, Category.id_comp,
          ← Category.assoc _ (AbelianScheme.toOverHom e.inv).left, he, Category.id_comp,
          semilinearFiberAut_comp_symm C₁ hσ₁]
      inv_hom_id := by
        apply Over.OverMorphism.ext
        have he : (AbelianScheme.toOverHom e.inv).left ≫ (AbelianScheme.toOverHom e.hom).left = 𝟙 _ := by
          rw [← Over.comp_left, ← AbelianScheme.toOverHom_comp, e.inv_hom_id]; rfl
        change (p₂ ≫ (AbelianScheme.toOverHom e.inv).left ≫ p₁') ≫
            (p₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫ p₂') = 𝟙 _
        simp only [Category.assoc]
        rw [← Category.assoc p₁' p₁, semilinearFiberAut_symm_comp C₁ hσ₁, Category.id_comp,
          ← Category.assoc _ (AbelianScheme.toOverHom e.hom).left, he, Category.id_comp,
          semilinearFiberAut_comp_symm C₂ hσ₂] }
  have hpoint (Z : Over (Spec (.of ℂ))) :
      (∀ u v : Z ⟶ A.toOver, (u * v) ≫ g_hom = (u ≫ g_hom) * (v ≫ g_hom)) ∧
      (1 : Z ⟶ A.toOver) ≫ g_hom = 1 := by
    let Zσ : Over (Spec (.of ℂ)) := Over.mk (Z.hom ≫ New.specMap σ.toRingHom)
    let Zss : Over (Spec (.of ℂ)) := Over.mk (Zσ.hom ≫ New.specMap σ.symm.toRingHom)
    let eZ : Z ≅ Zss := Over.isoMk (Iso.refl Z.left) <| by
      change 𝟙 Z.left ≫ (Z.hom ≫ New.specMap σ.toRingHom) ≫ New.specMap σ.symm.toRingHom = Z.hom
      rw [Category.id_comp, Category.assoc, specMap_ringEquiv_comp_symm, Category.comp_id]
    have h1 := semilinearPush_mul_one C₁ hσ₁ Z
    have h2 := semilinearPush_mul_one C₂ (specMap_symm_comp_of_fixed hσ₂) Zσ
    have hfac (u : Z ⟶ A.toOver) :
        u ≫ g_hom = eZ.hom ≫ semilinearPush C₂ (specMap_symm_comp_of_fixed hσ₂) Zσ
          (semilinearPush C₁ hσ₁ Z u ≫ AbelianScheme.toOverHom e.hom) := by
      apply Over.OverMorphism.ext
      change u.left ≫ p₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫ p₂' =
        𝟙 Z.left ≫ ((u.left ≫ p₁) ≫ (AbelianScheme.toOverHom e.hom).left) ≫ p₂'
      rw [Category.id_comp]; simp only [Category.assoc]
    refine ⟨fun u v ↦ ?_, ?_⟩
    · rw [hfac (u * v), h1.1 u v, MonObj.mul_comp, h2.1, MonObj.comp_mul, ← hfac u, ← hfac v]
    · rw [hfac 1, h1.2, MonObj.one_comp, h2.2, MonObj.comp_one]
  have hmon : IsMonHom g_hom := by
    refine ⟨?_, ?_⟩
    · have h1 := (hpoint (𝟙_ (Over (Spec (.of ℂ))))).2
      rwa [Hom.one_def, Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp,
        Category.id_comp] at h1
    · have hm := (hpoint (A.toOver ⊗ A.toOver)).1
        (CartesianMonoidalCategory.fst A.toOver A.toOver)
        (CartesianMonoidalCategory.snd A.toOver A.toOver)
      rw [Hom.mul_def, Hom.mul_def, lift_fst_snd, Category.id_comp,
        show lift (CartesianMonoidalCategory.fst A.toOver A.toOver ≫ g_hom)
            (CartesianMonoidalCategory.snd A.toOver A.toOver ≫ g_hom) = g_hom ⊗ₘ g_hom by
          apply CartesianMonoidalCategory.hom_ext <;> simp] at hm
      exact hm
  exact AbelianScheme.isoMk g_iso

lemma semilinearConjIso_hom_left {S₁ S₂ : Scheme.{0}} (C₁ : AbelianScheme S₁) (C₂ : AbelianScheme S₂)
    {η₁ : Spec (.of ℂ) ⟶ S₁} {η₂ : Spec (.of ℂ) ⟶ S₂} {σ : ℂ ≃+* ℂ}
    (hσ₁ : New.specMap σ.toRingHom ≫ η₁ = η₁) (hσ₂ : New.specMap σ.toRingHom ≫ η₂ = η₂)
    (e : C₁.baseChange η₁ ≅ C₂.baseChange η₂) :
    (AbelianScheme.toOverHom (semilinearConjIso C₁ C₂ hσ₁ hσ₂ e).hom).left =
      semilinearFiberAut C₁ hσ₁ ≫ (AbelianScheme.toOverHom e.hom).left ≫
        semilinearFiberAut C₂ (specMap_symm_comp_of_fixed hσ₂) := by
  dsimp only [semilinearConjIso]; rw [AbelianScheme.toOverHom_isoMk_hom]; rfl

end SemilinearBasics

section RMFieldBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P₀ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P₀ p0 e}
  {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P₀ e (r ^ i * (r * r * n)))]
  {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P₀ he hn hr hr1 i ιO}

omit [NumberField.IsTotallyReal F] in
/-- Naturality of `abelianBaseChangeCompIso` with respect to `rmActionBaseChange`. -/
lemma abelianBaseChangeCompIso_rmAct {S₀ S₁ S₂ : Scheme.{0}} (A : AbelianScheme S₀)
    (rm : RMAction F A) (f₁ : S₁ ⟶ S₀) (f₂ : S₂ ⟶ S₁) (d : 𝓞 F) :
    (rmActionBaseChange (rmActionBaseChange rm f₁) f₂).act d ≫
        (abelianBaseChangeCompIso A f₁ f₂).hom =
      (abelianBaseChangeCompIso A f₁ f₂).hom ≫ (rmActionBaseChange rm (f₂ ≫ f₁)).act d := by
  apply AbelianScheme.toOverHom_injective
  rw [AbelianScheme.toOverHom_comp, AbelianScheme.toOverHom_comp]
  have heq : AbelianScheme.toOverHom (abelianBaseChangeCompIso A f₁ f₂).hom =
      (Over.pullbackComp f₂ f₁).inv.app A.toOver := by
    dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
    erw [AbelianScheme.toOverHom_isoMk_inv]; rfl
  rw [heq]
  exact (Over.pullbackComp f₂ f₁).inv.naturality (AbelianScheme.toOverHom (rm.act d))

/-- Pulling a level section `X.σ ω` back along `p : S ⟶ X.U_ab`. -/
def rmConcreteFamilyFieldLevelSection (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p : S ⟶ X.U_ab.toScheme)
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    S ⟶ ((rmAbelianScheme X).baseChange p).toScheme :=
  show S ⟶ pullback X.A_U.hom p from
    pullback.lift (p ≫ (X.σ ω).left) (𝟙 S)
      (by rw [Category.assoc, Over.w (X.σ ω)]; change p ≫ 𝟙 _ = 𝟙 _ ≫ p; simp)

lemma rmConcreteFamilyFieldLevelSection_comp (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p : S ⟶ X.U_ab.toScheme)
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    rmConcreteFamilyFieldLevelSection X p ω ≫ ((rmAbelianScheme X).baseChange p).toOver.hom =
      𝟙 S :=
  pullback.lift_snd ..

/-- Base-changing `rmConcreteFamilyFieldLevelSection X p ω` along `η` (`η ≫ p = X.ηU τ`) and
transporting via `abelianBaseChangeCompIso` recovers `X.fiberSections (X.ηU τ) ω`. -/
lemma baseChangeSection_rmConcreteFamilyFieldLevelSection
    (X : RMConcreteFamily P₀ he hn hr hr1 i ιO C)
    {S : Scheme.{0}} (p : S ⟶ X.U_ab.toScheme) (η : Spec (.of ℂ) ⟶ S)
    {τ : HilbertHalfSpace F} (hηp : η ≫ p = X.ηU τ)
    (ω : RMLevelIndex P₀ e (r ^ i * (r * r * n))) :
    let eA : ((rmAbelianScheme X).baseChange p).baseChange η ≅
        (rmAbelianScheme X).baseChange (X.ηU τ) :=
      abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
        eqToIso (congrArg (rmAbelianScheme X).baseChange hηp)
    baseChangeSection ((rmAbelianScheme X).baseChange p) η
        (rmConcreteFamilyFieldLevelSection X p ω)
        (rmConcreteFamilyFieldLevelSection_comp X p ω) ≫
      AbelianScheme.toOverHom eA.hom = X.fiberSections (X.ηU τ) ω := by
  intro eA; apply Over.OverMorphism.ext
  have he_fst : (AbelianScheme.toOverHom eA.hom).left ≫
      BoundaryFrame.bcFst (rmAbelianScheme X) (X.ηU τ) =
      BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p) η ≫
        BoundaryFrame.bcFst (rmAbelianScheme X) p := by
    have hcomp : ∀ {q : Spec (.of ℂ) ⟶ X.U_ab.toScheme} (hq : η ≫ p = q),
        (AbelianScheme.toOverHom (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
            eqToIso (congrArg (rmAbelianScheme X).baseChange hq)).hom).left ≫
          BoundaryFrame.bcFst (rmAbelianScheme X) q =
        BoundaryFrame.bcFst ((rmAbelianScheme X).baseChange p) η ≫
          BoundaryFrame.bcFst (rmAbelianScheme X) p := by
      intro q hq; subst hq
      have h1 : (abelianBaseChangeCompIso (rmAbelianScheme X) p η ≪≫
          eqToIso (congrArg (rmAbelianScheme X).baseChange rfl)).hom =
          (abelianBaseChangeCompIso (rmAbelianScheme X) p η).hom := Category.comp_id _
      rw [h1]; dsimp only [abelianBaseChangeCompIso, Iso.symm_hom]
      erw [AbelianScheme.toOverHom_isoMk_inv]
      exact overPullbackComp_inv_left_comp_bcFst p η (rmAbelianScheme X)
    exact hcomp hηp
  refine bc_hom_ext ?_ ?_
  · rw [Over.comp_left, Category.assoc, he_fst, ← Category.assoc, baseChangeSection_fst,
      Category.assoc, show rmConcreteFamilyFieldLevelSection X p ω ≫
        BoundaryFrame.bcFst (rmAbelianScheme X) p = p ≫ (X.σ ω).left from pullback.lift_fst ..]
    change (η ≫ p) ≫ (X.σ ω).left =
      (X.fiberSections (X.ηU τ) ω).left ≫ (X.toFamily (X.ηU τ)).left
    rw [hηp]
    exact ((New.Variety.isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (X.ηU τ)).pullSection_comp
      (X.σ ω)).symm
  · have h1 : (baseChangeSection ((rmAbelianScheme X).baseChange p) η
        (rmConcreteFamilyFieldLevelSection X p ω)
        (rmConcreteFamilyFieldLevelSection_comp X p ω) ≫ AbelianScheme.toOverHom eA.hom).left ≫
        BoundaryFrame.bcSnd (rmAbelianScheme X) (X.ηU τ) = 𝟙 (Spec (.of ℂ)) :=
      Over.w (baseChangeSection ((rmAbelianScheme X).baseChange p) η
        (rmConcreteFamilyFieldLevelSection X p ω)
        (rmConcreteFamilyFieldLevelSection_comp X p ω) ≫ AbelianScheme.toOverHom eA.hom)
    have h2 : (X.fiberSections (X.ηU τ) ω).left ≫ BoundaryFrame.bcSnd (rmAbelianScheme X) (X.ηU τ) =
        𝟙 (Spec (.of ℂ)) := Over.w (X.fiberSections (X.ηU τ) ω)
    exact h1.trans h2.symm

end RMFieldBridge

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
