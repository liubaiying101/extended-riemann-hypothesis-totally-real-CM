module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.BaseChangeSetup
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.HodgeIsoMain
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.SchemeDescent
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AffineDescent
import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Galois Descent and Hodge-Line Extension

Connects `Aut(ℂ/K)`-descent (`SchemeDescent.lean`) to `exists_hodgeIso_extension`
(`HodgeIsoMain.lean`):
1. `specFunctionFieldIso`: canonical isomorphism `Spec W.functionField ≅ Spec (.of ↥W.functionField)`.
2. `descend_genericOverIso_of_autInvariant`: given an integral scheme `W`, a field `K ↪ ℂ` with
   `eSpec : Spec W.functionField ≅ Spec (.of K)`, two abelian schemes `A, B` over `W`, and an
   `Aut(ℂ/K)`-equivariant `Spec ℂ`-isomorphism `eℂ : B_{K, ℂ} ≅ A_{K, ℂ}` intertwining base-changed
   generic zero sections, produces mutually inverse `IsOverMap`s `Φ, Ψ` over `Spec K(W)` with `Φ`
   preserving zero sections (`genericZero B ≫ Φ = genericPt W ≫ A.zeroSection`).
3. `exists_hodgeIso_extension_of_autInvariant`: feeds `descend_genericOverIso_of_autInvariant`
   into `exists_hodgeIso_extension` to obtain the global Hodge-line isomorphism
   `globalHodgeLine W A g ≅ globalHodgeLine W B g` over all of `W`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace TauCeti.AlgebraicGeometry
open Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization

namespace Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent

section Stage3Bridge

variable {W : Scheme.{0}} [IsIntegral W]

/-- Canonical isomorphism `Spec W.functionField ≅ Spec (.of ↥W.functionField)` isolating
`W.functionField.str` from `Field.toCommRing` to keep elaboration fast. -/
def specFunctionFieldIso (W : Scheme.{0}) [IsIntegral W] :
    Spec W.functionField ≅ Spec (@CommRingCat.of ↥W.functionField Field.toCommRing) :=
  let e : @CommRingCat.of ↥W.functionField Field.toCommRing ≅ W.functionField :=
    { hom := ConcreteCategory.ofHom (C := CommRingCat)
        { toFun := id
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      inv := ConcreteCategory.ofHom (C := CommRingCat)
        { toFun := id
          map_one' := rfl
          map_mul' := fun _ _ ↦ rfl
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      hom_inv_id := rfl
      inv_hom_id := rfl }
  Scheme.Spec.mapIso e.op

variable {K : Type} [Field K] [Algebra K ℂ] (eSpec : Spec W.functionField ≅ Spec (.of K))

/-- Structure morphism of `B ×_W Spec K(W)` over `Spec (.of K)` via `eSpec`. -/
abbrev genericFiberOver (B : AbelianScheme W) :
    pullback B.toOver.hom (genericPt W) ⟶ Spec (.of K) :=
  pullback.snd B.toOver.hom (genericPt W) ≫ eSpec.hom

/-- Generic zero section as a `Spec (.of K)`-section of `B ×_W Spec K(W)`. -/
abbrev genericZeroOver (B : AbelianScheme W) :
    Spec (.of K) ⟶ pullback B.toOver.hom (genericPt W) :=
  eSpec.inv ≫ genericZero B

omit [Algebra K ℂ] in
lemma genericZeroOver_comp (B : AbelianScheme W) :
    genericZeroOver eSpec B ≫ genericFiberOver eSpec B = 𝟙 (Spec (.of K)) := by
  dsimp only [genericZeroOver, genericFiberOver]
  rw [Category.assoc, show genericZero B ≫ pullback.snd B.toOver.hom (genericPt W) ≫ eSpec.hom =
    (genericZero B ≫ pullback.snd B.toOver.hom (genericPt W)) ≫ eSpec.hom from (Category.assoc ..).symm,
    show genericZero B ≫ pullback.snd B.toOver.hom (genericPt W) = 𝟙 _ from pullback.lift_snd ..,
    Category.id_comp, Iso.inv_hom_id]

/-- **Generic `Over`-isomorphism descent for Stage 3:** descends an `Aut(ℂ/K)`-equivariant
`ℂ`-isomorphism `eℂ : B_{K, ℂ} ≅ A_{K, ℂ}` preserving the base-changed generic zero section
to mutually inverse `W`-maps `Φ, Ψ` over `Spec K(W)` preserving `genericZero`. -/
theorem descend_genericOverIso_of_autInvariant (A B : AbelianScheme W)
    (eℂ : pullback (genericFiberOver eSpec B) (specAlgMap K ℂ) ≅
      pullback (genericFiberOver eSpec A) (specAlgMap K ℂ))
    (heℂ_snd : eℂ.hom ≫ pullback.snd (genericFiberOver eSpec A) (specAlgMap K ℂ) =
      pullback.snd (genericFiberOver eSpec B) (specAlgMap K ℂ))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ,
      (autAction (genericFiberOver eSpec B) σ).hom ≫ eℂ.hom =
        eℂ.hom ≫ (autAction (genericFiberOver eSpec A) σ).hom)
    (heℂ_zero :
      baseChangeMap (K := K) (L := ℂ)
        (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec B)
        (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B) ≫ eℂ.hom =
      baseChangeMap (K := K) (L := ℂ)
        (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec A)
        (genericZeroOver eSpec A) (genericZeroOver_comp eSpec A)) :
    ∃ (Φ : pullback B.toOver.hom (genericPt W) ⟶ A.toOver.left)
      (hΦ : IsOverMap B.toOver A.toOver (genericPt W) Φ)
      (Ψ : pullback A.toOver.hom (genericPt W) ⟶ B.toOver.left)
      (hΨ : IsOverMap A.toOver B.toOver (genericPt W) Ψ),
      ovComp (genericPt W) Φ hΦ Ψ = pullback.fst _ _ ∧
      ovComp (genericPt W) Ψ hΨ Φ = pullback.fst _ _ ∧
      genericZero B ≫ Φ = genericPt W ≫ A.zeroSection := by
  obtain ⟨eK, heK, heK_bc, -⟩ := complex_descend_schemeIso_of_autInvariant
    (K := K) (genericFiberOver eSpec B) (genericFiberOver eSpec A) eℂ heℂ_snd heℂ_aut
  have heK_snd : eK.hom ≫ pullback.snd A.toOver.hom (genericPt W) =
      pullback.snd B.toOver.hom (genericPt W) :=
    (cancel_mono eSpec.hom).mp (by simpa [genericFiberOver, Category.assoc] using heK)
  have heK_inv_snd : eK.inv ≫ pullback.snd B.toOver.hom (genericPt W) =
      pullback.snd A.toOver.hom (genericPt W) := by
    rw [Iso.inv_comp_eq, heK_snd]
  let Φ : pullback B.toOver.hom (genericPt W) ⟶ A.toOver.left :=
    eK.hom ≫ pullback.fst A.toOver.hom (genericPt W)
  let Ψ : pullback A.toOver.hom (genericPt W) ⟶ B.toOver.left :=
    eK.inv ≫ pullback.fst B.toOver.hom (genericPt W)
  have hΦ : IsOverMap B.toOver A.toOver (genericPt W) Φ := by
    unfold IsOverMap
    rw [Category.assoc, pullback.condition, ← Category.assoc, heK_snd]
  have hΨ : IsOverMap A.toOver B.toOver (genericPt W) Ψ := by
    unfold IsOverMap
    rw [Category.assoc, pullback.condition, ← Category.assoc, heK_inv_snd]
  have heK_lift : pullback.lift Φ (pullback.snd B.toOver.hom (genericPt W)) hΦ = eK.hom := by
    apply pullback.hom_ext
    · simp [Φ]
    · simp [heK_snd]
  have heK_inv_lift : pullback.lift Ψ (pullback.snd A.toOver.hom (genericPt W)) hΨ = eK.inv := by
    apply pullback.hom_ext
    · simp [Ψ]
    · simp [heK_inv_snd]
  have hΦΨ : ovComp (genericPt W) Φ hΦ Ψ = pullback.fst _ _ := by
    unfold ovComp
    rw [heK_lift, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  have hΨΦ : ovComp (genericPt W) Ψ hΨ Φ = pullback.fst _ _ := by
    unfold ovComp
    rw [heK_inv_lift, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hz_eK_over : genericZeroOver eSpec B ≫ eK.hom = genericZeroOver eSpec A :=
    descend_section_compat (K := K) (L := ℂ)
      (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B)
      (genericZeroOver eSpec A) (genericZeroOver_comp eSpec A)
      eK.hom heK (by rw [heK_bc]; exact heℂ_zero)
  have hz_eK : genericZero B ≫ eK.hom = genericZero A :=
    (cancel_epi eSpec.inv).mp (by simpa [genericZeroOver, Category.assoc] using hz_eK_over)
  have hz : genericZero B ≫ Φ = genericPt W ≫ A.zeroSection := by
    dsimp only [Φ]
    rw [← Category.assoc, hz_eK]
    exact pullback.lift_fst ..
  exact ⟨Φ, hΦ, Ψ, hΨ, hΦΨ, hΨΦ, hz⟩

/-- **End-to-end Stage 2b + Stage 3 theorem:** an `Aut(ℂ/K)`-equivariant `ℂ`-isomorphism
`eℂ : B_{K, ℂ} ≅ A_{K, ℂ}` preserving the base-changed generic zero section induces a global
Hodge-line isomorphism `globalHodgeLine W A g ≅ globalHodgeLine W B g` on all of `W`, extending
the generic isomorphism outside a closed subset of codimension `≥ 2`. -/
theorem exists_hodgeIso_extension_of_autInvariant [IsLocallyNoetherian W] [IsNormalScheme W]
    (A B : AbelianScheme W) (g : ℕ)
    [SmoothOfRelativeDimension g A.toOver.hom] [SmoothOfRelativeDimension g B.toOver.hom]
    (eℂ : pullback (genericFiberOver eSpec B) (specAlgMap K ℂ) ≅
      pullback (genericFiberOver eSpec A) (specAlgMap K ℂ))
    (heℂ_snd : eℂ.hom ≫ pullback.snd (genericFiberOver eSpec A) (specAlgMap K ℂ) =
      pullback.snd (genericFiberOver eSpec B) (specAlgMap K ℂ))
    (heℂ_aut : ∀ σ : ℂ ≃ₐ[K] ℂ,
      (autAction (genericFiberOver eSpec B) σ).hom ≫ eℂ.hom =
        eℂ.hom ≫ (autAction (genericFiberOver eSpec A) σ).hom)
    (heℂ_zero :
      baseChangeMap (K := K) (L := ℂ)
        (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec B)
        (genericZeroOver eSpec B) (genericZeroOver_comp eSpec B) ≫ eℂ.hom =
      baseChangeMap (K := K) (L := ℂ)
        (fX := 𝟙 (Spec (.of K))) (fY := genericFiberOver eSpec A)
        (genericZeroOver eSpec A) (genericZeroOver_comp eSpec A)) :
    ∃ (U : W.Opens) (_ : ∀ y ∉ U, 2 ≤ Order.coheight y)
      (φU : (B.baseChange U.ι).toScheme ⟶ A.toScheme)
      (H : IsPullback φU (B.baseChange U.ι).toOver.hom A.toOver.hom U.ι)
      (hzU : (B.baseChange U.ι).zeroSection ≫ φU = U.ι ≫ A.zeroSection)
      (e : globalHodgeLine W A g ≅ globalHodgeLine W B g),
      haveI := smooth_baseChange B g U.ι
      (InvertibleSheaf.pullback U.ι).map e.hom ≫ (globalHodgeLineBaseChangeIso U.ι B g).hom =
        (globalHodgeLineMapIso g U.ι φU H hzU).hom := by
  obtain ⟨Φ, hΦ, Ψ, hΨ, hΦΨ, hΨΦ, hz⟩ :=
    descend_genericOverIso_of_autInvariant eSpec A B eℂ heℂ_snd heℂ_aut heℂ_zero
  obtain ⟨U, hU, φU, H, hzU, -, e, he⟩ :=
    exists_hodgeIso_extension A B g Φ hΦ Ψ hΨ hΦΨ hΨΦ hz
  exact ⟨U, hU, φU, H, hzU, e, he⟩

end Stage3Bridge

end Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.Descent
