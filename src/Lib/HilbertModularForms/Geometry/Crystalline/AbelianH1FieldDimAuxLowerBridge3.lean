module

public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1DualNumPicAux1
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge1
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
public import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge2
import Mathlib.Tactic.Lemma

/-!
# Quotient Picard and Dual-Number Scheme Helpers for `B / H`
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open Opposite DualNumber TrivSqZeroExt TauCeti TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open AlgebraicGeometry.Scheme.Modules Lib.HilbertModularForms.Geometry.Engine
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

section QuotientPicard
structure QuotCtx (L : Type u) [Field L] (B : AbelianVariety L) where
  H : Over (Spec (.of L))
  grp : GrpObj H
  incl : H ⟶ B.toOver
  mon : IsMonHom incl
  Q : Over (Spec (.of L))
  π : B.toOver ⟶ Q
  flat : Flat π.left
  surj : Surjective π.left
  fin : IsFinite π.left
  hkp : let _ : ModObj H B.toOver := subgroupActionModObj incl; IsKernelPair π.left (snd H B.toOver).left (ModObj.smul (M := H) (X := B.toOver)).left
  ℒ : InvertibleSheaf B.toScheme
  hker : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver), (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 ↔ ∃ a' : T ⟶ H, a' ≫ incl = a
  hinv : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver) (h : T ⟶ H), (mumfordPicardMap ℒ).app (op T) ⟨a * (h ≫ incl)⟩ = (mumfordPicardMap ℒ).app (op T) ⟨a⟩
attribute [instance] QuotCtx.grp QuotCtx.mon QuotCtx.flat QuotCtx.surj QuotCtx.fin

private lemma equivRel_pair_lift {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) {T : Over (Spec (.of L))} (a₁ a₂ : T ⟶ B.toOver) (ha : a₁ ≫ C.π = a₂ ≫ C.π) :
    ∃ h : T ⟶ C.H, a₁ * (h ≫ C.incl) = a₂ := by
  let _ : ModObj C.H B.toOver := subgroupActionModObj C.incl; let ℓ := C.hkp.lift a₁.left a₂.left (congrArg CommaMorphism.left ha)
  have hℓ₁ : ℓ ≫ (snd C.H B.toOver).left = a₁.left := C.hkp.lift_fst _ _ _; have hℓ₂ : ℓ ≫ (ModObj.smul (M := C.H) (X := B.toOver)).left = a₂.left := C.hkp.lift_snd _ _ _
  let ℓ₀ : T ⟶ C.H ⊗ B.toOver := Over.homMk ℓ (by rw [← Over.w (snd C.H B.toOver), ← Category.assoc, hℓ₁, Over.w a₁])
  refine ⟨ℓ₀ ≫ fst C.H B.toOver, ?_⟩
  have hcomm : ℓ₀ ≫ ModObj.smul (M := C.H) (X := B.toOver) = (ℓ₀ ≫ fst C.H B.toOver ≫ C.incl) * a₁ := by
    change ℓ₀ ≫ ((fst C.H B.toOver ≫ C.incl) * snd C.H B.toOver) = _; rw [MonObj.comp_mul]; congr 1; exact Over.OverMorphism.ext hℓ₁
  calc a₁ * (ℓ₀ ≫ fst C.H B.toOver) ≫ C.incl = a₁ * (ℓ₀ ≫ fst C.H B.toOver ≫ C.incl) := by rw [Category.assoc]
    _ = (ℓ₀ ≫ fst C.H B.toOver ≫ C.incl) * a₁ := _root_.mul_comm _ _
    _ = ℓ₀ ≫ ModObj.smul (M := C.H) (X := B.toOver) := hcomm.symm
    _ = a₂ := Over.OverMorphism.ext hℓ₂

lemma descendLBClass_h12 {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) {T : Over (Spec (.of L))} (u : T ⟶ C.Q) :
    let T' := Over.mk (pullback.fst u.left C.π.left ≫ T.hom); let p : T' ⟶ T := Over.homMk (pullback.fst u.left C.π.left) rfl
    let a : T' ⟶ B.toOver := Over.homMk (pullback.snd u.left C.π.left) (by rw [← Over.w C.π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w u]; rfl)
    let T₂ := Over.mk (pullback.fst p.left p.left ≫ T'.hom); let q₁ : T₂ ⟶ T' := Over.homMk (pullback.fst p.left p.left) rfl
    let q₂ : T₂ ⟶ T' := Over.homMk (pullback.snd p.left p.left) (by rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w p]; rfl)
    let L' := Classical.choose (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩))
    RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B q₁) (RigidifiedLineBundleClass.mk L') =
      RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B q₂) (RigidifiedLineBundleClass.mk L') := by
  intro T' p a T₂ q₁ q₂ L'
  apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id
    (baseChangeSection_fst B.toOver.hom (MonObj.one (X := B.toOver)).left ((MonObj.one (X := B.toOver)).w.trans Over.tensorUnit_hom) T₂)
  have hL' : RigidifiedLineBundleClass.toLineBundleClass (RigidifiedLineBundleClass.mk L') =
      RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩) :=
    congrArg RigidifiedLineBundleClass.toLineBundleClass
      (Classical.choose_spec (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩)))
  have hpull (q : T₂ ⟶ T') :
      RigidifiedLineBundleClass.toLineBundleClass (RigidifiedLineBundleClass.pullback (unitSec_comp_whiskerRight B q) (RigidifiedLineBundleClass.mk L')) =
        RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap C.ℒ).app (op T₂) ⟨q ≫ a⟩) := by
    rw [RigidifiedLineBundleClass.toLineBundleClass_pullback, hL',
      TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app_eq_pullback,
      TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app_eq_pullback,
      LineBundleClass.pullback_comp, ← Over.comp_left, ← MonoidalCategory.comp_whiskerRight]
  rw [hpull q₁, hpull q₂]
  have hcond : a.left ≫ C.π.left = p.left ≫ u.left := pullback.condition.symm
  obtain ⟨h, hh⟩ := equivRel_pair_lift C (q₁ ≫ a) (q₂ ≫ a) (by
    apply Over.OverMorphism.ext
    simp only [Over.comp_left, Category.assoc]
    rw [hcond, ← Category.assoc, show q₁.left ≫ p.left = q₂.left ≫ p.left from pullback.condition, Category.assoc, ← hcond])
  rw [← hh, C.hinv]

def descendLBClass {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) (T : Over (Spec (.of L))) (u : T ⟶ C.Q) : LineBundleClass (T ⊗ B.toOver).left :=
  let T' := Over.mk (pullback.fst u.left C.π.left ≫ T.hom); let p : T' ⟶ T := Over.homMk (pullback.fst u.left C.π.left) rfl
  let a : T' ⟶ B.toOver := Over.homMk (pullback.snd u.left C.π.left) (by rw [← Over.w C.π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w u]; rfl)
  have : Flat p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : IsFinite p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  LineBundleClass.mk (Classical.choose (exists_descendLineBundle B p (Classical.choose (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩))) (descendLBClass_h12 C u)))

private lemma descendLBClass_pullback_any {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) {T T₁ : Over (Spec (.of L))} (u : T ⟶ C.Q) (p' : T₁ ⟶ T) (a' : T₁ ⟶ B.toOver) (hpa : p' ≫ u = a' ≫ C.π) :
    LineBundleClass.pullback (p' ▷ B.toOver).left (descendLBClass C T u) = RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap C.ℒ).app (op T₁) ⟨a'⟩) := by
  let T' := Over.mk (pullback.fst u.left C.π.left ≫ T.hom); let p : T' ⟶ T := Over.homMk (pullback.fst u.left C.π.left) rfl
  let a : T' ⟶ B.toOver := Over.homMk (pullback.snd u.left C.π.left) (by rw [← Over.w C.π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w u]; rfl)
  let s : T₁ ⟶ T' := Over.homMk (pullback.lift p'.left a'.left (congrArg CommaMorphism.left hpa)) (by simp [T'])
  have hsp : s ≫ p = p' := Over.OverMorphism.ext (by simp [s, p]); have hsa : s ≫ a = a' := Over.OverMorphism.ext (by simp [s, a])
  have : Flat p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : IsFinite p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have hspec := Classical.choose_spec (exists_descendLineBundle B p (Classical.choose (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩))) (descendLBClass_h12 C u))
  have hL' : LineBundleClass.mk (Classical.choose (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩))).lineBundle = RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩) := by
    rw [← RigidifiedLineBundleClass.toLineBundleClass_mk, Classical.choose_spec (RigidifiedLineBundleClass.mk_surjective ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩))]
  have hspec' : LineBundleClass.pullback (p ▷ B.toOver).left (descendLBClass C T u) =
      RigidifiedLineBundleClass.toLineBundleClass ((mumfordPicardMap C.ℒ).app (op T') ⟨a⟩) := hspec.trans hL'
  rw [← hsp, MonoidalCategory.comp_whiskerRight, Over.comp_left, ← LineBundleClass.pullback_comp, hspec',
    TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app_eq_pullback, LineBundleClass.pullback_comp,
    ← Over.comp_left, ← MonoidalCategory.comp_whiskerRight, hsa,
    ← TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app_eq_pullback]

lemma descendLBClass_comp {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) {T₁ T₀ : Over (Spec (.of L))} [Subsingleton (LineBundleClass T₁.left)] (f : T₁ ⟶ T₀) (u₀ : T₀ ⟶ C.Q) :
    LineBundleClass.pullback (f ▷ B.toOver).left (descendLBClass C T₀ u₀) = descendLBClass C T₁ (f ≫ u₀) := by
  let T' := Over.mk (pullback.fst (f ≫ u₀).left C.π.left ≫ T₁.hom); let p : T' ⟶ T₁ := Over.homMk (pullback.fst (f ≫ u₀).left C.π.left) rfl
  let a : T' ⟶ B.toOver := Over.homMk (pullback.snd (f ≫ u₀).left C.π.left) (by rw [← Over.w C.π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w (f ≫ u₀)]; rfl)
  have : Flat p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ u₀).left C.π.left).flip inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ u₀).left C.π.left).flip inferInstance
  have : IsFinite p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback (f ≫ u₀).left C.π.left).flip inferInstance
  obtain ⟨K, hK⟩ := LineBundleClass.mk_surjective (LineBundleClass.pullback (f ▷ B.toOver).left (descendLBClass C T₀ u₀) * (descendLBClass C T₁ (f ≫ u₀))⁻¹)
  suffices h1 : LineBundleClass.mk K = 1 by rw [hK, mul_inv_eq_one] at h1; exact h1
  refine lineBundle_eq_one_of_pullback_eq_one B p K (Subsingleton.elim _ 1) ?_
  rw [hK, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, LineBundleClass.pullback_comp, ← Over.comp_left, ← MonoidalCategory.comp_whiskerRight,
    descendLBClass_pullback_any C u₀ (p ≫ f) a (by rw [Category.assoc]; exact Over.OverMorphism.ext pullback.condition),
    descendLBClass_pullback_any C (f ≫ u₀) p a (Over.OverMorphism.ext pullback.condition), mul_inv_cancel]

lemma descendLBClass_zero {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) (T : Over (Spec (.of L))) [Subsingleton (LineBundleClass T.left)] :
    descendLBClass C T (Over.homMk (T.hom ≫ B.zeroSection ≫ C.π.left) (by rw [Category.assoc, Category.assoc, Over.w C.π, B.zeroSection_comp_toOver_hom, Category.comp_id])) = 1 := by
  let u₀ : T ⟶ C.Q := Over.homMk (T.hom ≫ B.zeroSection ≫ C.π.left) (by rw [Category.assoc, Category.assoc, Over.w C.π, B.zeroSection_comp_toOver_hom, Category.comp_id])
  let a₀ : T ⟶ B.toOver := Over.homMk (T.hom ≫ B.zeroSection) (by rw [Category.assoc, B.zeroSection_comp_toOver_hom, Category.comp_id])
  have ha₀ : a₀ = 1 := by rw [Hom.one_def]; apply Over.OverMorphism.ext; simpa only [a₀, Over.homMk_left, Over.comp_left] using congrArg (· ≫ B.zeroSection) (congrArg CommaMorphism.left (Subsingleton.elim (Over.homMk T.hom (Category.comp_id _)) (toUnit T)))
  have hp := descendLBClass_pullback_any C u₀ (𝟙 T) a₀ (Over.OverMorphism.ext (by simp [u₀, a₀, Category.assoc]))
  rwa [MonoidalCategory.id_whiskerRight, Over.id_left, LineBundleClass.pullback_id, ha₀, mumfordPicardMap_app_one, RigidifiedLineBundleClass.toLineBundleClass_one] at hp

lemma eq_zero_of_descendLBClass_eq_one {L : Type u} [Field L] {B : AbelianVariety L} (C : QuotCtx L B) {T : Over (Spec (.of L))} (u : T ⟶ C.Q) (hu : descendLBClass C T u = 1) :
    u.left = T.hom ≫ B.zeroSection ≫ C.π.left := by
  let T' := Over.mk (pullback.fst u.left C.π.left ≫ T.hom); let p : T' ⟶ T := Over.homMk (pullback.fst u.left C.π.left) rfl
  let a : T' ⟶ B.toOver := Over.homMk (pullback.snd u.left C.π.left) (by rw [← Over.w C.π, ← Category.assoc, ← pullback.condition, Category.assoc, Over.w u]; rfl)
  have : Flat p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : Surjective p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have : IsFinite p.left := MorphismProperty.of_isPullback (IsPullback.of_hasPullback u.left C.π.left).flip inferInstance
  have h1 : (mumfordPicardMap C.ℒ).app (op T') ⟨a⟩ = 1 := by
    apply RigidifiedLineBundleClass.toLineBundleClass_injective_of_comp_eq_id (baseChangeSection_fst B.toOver.hom (MonObj.one (X := B.toOver)).left ((MonObj.one (X := B.toOver)).w.trans Over.tensorUnit_hom) T')
    rw [← descendLBClass_pullback_any C u p a (Over.OverMorphism.ext pullback.condition), hu, LineBundleClass.pullback_one]
    exact RigidifiedLineBundleClass.toLineBundleClass_one.symm
  obtain ⟨a', ha'⟩ := (C.hker T' a).mp h1; let _ : ModObj C.H B.toOver := subgroupActionModObj C.incl
  let s : C.H ⟶ C.H ⊗ B.toOver := lift (𝟙 C.H) (toUnit C.H ≫ MonObj.one)
  have hs_smul : s ≫ ModObj.smul (M := C.H) (X := B.toOver) = C.incl := by change s ≫ ((fst C.H B.toOver ≫ C.incl) * snd C.H B.toOver) = C.incl; rw [MonObj.comp_mul, lift_fst_assoc, Category.id_comp, lift_snd, ← Hom.one_def, _root_.mul_one]
  have hιπ : C.incl.left ≫ C.π.left = (toUnit C.H).left ≫ B.zeroSection ≫ C.π.left := by rw [← hs_smul, Over.comp_left, Category.assoc, ← C.hkp.w, ← Category.assoc, ← Over.comp_left, lift_snd, Over.comp_left, Category.assoc]
  exact (cancel_epi p.left).mp <| calc p.left ≫ u.left = a.left ≫ C.π.left := pullback.condition
    _ = a'.left ≫ C.incl.left ≫ C.π.left := by rw [← ha', Over.comp_left, Category.assoc]
    _ = T'.hom ≫ B.zeroSection ≫ C.π.left := by rw [hιπ, ← Category.assoc, ← Over.comp_left]; exact congrArg (· ≫ B.zeroSection ≫ C.π.left) (congrArg CommaMorphism.left (Subsingleton.elim (a' ≫ toUnit C.H) (Over.homMk T'.hom (Category.comp_id _))))
    _ = p.left ≫ T.hom ≫ B.zeroSection ≫ C.π.left := by rw [← Over.w p, Category.assoc]
end QuotientPicard

section DualHelpers

def dualToDerivation {L A : Type u} [Field L] [CommRing A] [Algebra L A] (aug : A →ₐ[L] L) :
    letI : Algebra A L := aug.toRingHom.toAlgebra
    letI : IsScalarTower L A L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ by simp [RingHom.algebraMap_toAlgebra])
    Module.Dual L (RingHom.ker aug.toRingHom).Cotangent →ₗ[L] Derivation L A L :=
  letI : Algebra A L := aug.toRingHom.toAlgebra
  haveI : IsScalarTower L A L := IsScalarTower.of_algebraMap_eq' (RingHom.ext fun r ↦ by simp [RingHom.algebraMap_toAlgebra])
  let mkKer (a : A) : RingHom.ker aug.toRingHom := ⟨a - algebraMap L A (aug a), by simp⟩
  { toFun := fun φ ↦
      { toFun := fun a ↦ φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer a))
        map_add' := fun a b ↦ by
          have hadd : mkKer (a + b) = mkKer a + mkKer b := Subtype.ext (by
            change (a + b) - algebraMap L A (aug (a + b)) = (a - algebraMap L A (aug a)) + (b - algebraMap L A (aug b))
            simp [map_add]; ring)
          change φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer (a + b))) =
            φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer a)) + φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer b))
          rw [hadd, map_add, map_add]
        map_smul' := fun r a ↦ by
          have hsm : mkKer (r • a) = algebraMap L A r • mkKer a := Subtype.ext (by
            change r • a - algebraMap L A (aug (r • a)) = algebraMap L A r * (a - algebraMap L A (aug a))
            simp [Algebra.smul_def]; ring)
          change φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer (r • a))) = r • φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer a))
          rw [hsm, (RingHom.ker aug.toRingHom).toCotangent.map_smul, algebraMap_smul, _root_.map_smul]
        map_one_eq_zero' := by
          have h1 : mkKer 1 = 0 := Subtype.ext (by change 1 - algebraMap L A (aug 1) = 0; simp)
          change φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer 1)) = 0; rw [h1, map_zero, map_zero]
        leibniz' := fun a b ↦ by
          have hab : mkKer (a * b) = algebraMap L A (aug a) • mkKer b + algebraMap L A (aug b) • mkKer a + mkKer a * mkKer b :=
            Subtype.ext (by
              change a * b - algebraMap L A (aug (a * b)) =
                algebraMap L A (aug a) * (b - algebraMap L A (aug b)) + algebraMap L A (aug b) * (a - algebraMap L A (aug a)) +
                  (a - algebraMap L A (aug a)) * (b - algebraMap L A (aug b))
              simp; ring)
          have h0 : (RingHom.ker aug.toRingHom).toCotangent (mkKer a * mkKer b) = 0 :=
            (Ideal.toCotangent_eq_zero _ _).mpr (pow_two (RingHom.ker aug.toRingHom) ▸ Ideal.mul_mem_mul (mkKer a).2 (mkKer b).2)
          change φ ((RingHom.ker aug.toRingHom).toCotangent (mkKer (a * b))) = _
          rw [hab, map_add, h0, add_zero, map_add, (RingHom.ker aug.toRingHom).toCotangent.map_smul,
            (RingHom.ker aug.toRingHom).toCotangent.map_smul, algebraMap_smul, algebraMap_smul, map_add, _root_.map_smul, _root_.map_smul]
          rfl }
    map_add' := fun _ _ ↦ by ext; rfl
    map_smul' := fun _ _ ↦ by ext; rfl }

lemma dualToDerivation_injective {L A : Type u} [Field L] [CommRing A] [Algebra L A] (aug : A →ₐ[L] L) :
    Function.Injective (dualToDerivation aug) := fun φ ψ h ↦ LinearMap.ext fun m ↦ by
  obtain ⟨⟨x, hx⟩, rfl⟩ := (RingHom.ker aug.toRingHom).toCotangent_surjective m
  have hdx := congrArg (fun d ↦ d x) h
  change φ ((RingHom.ker aug.toRingHom).toCotangent ⟨x - algebraMap L A (aug x), _⟩) =
    ψ ((RingHom.ker aug.toRingHom).toCotangent ⟨x - algebraMap L A (aug x), _⟩) at hdx
  have hx0 : aug x = 0 := hx
  simp only [hx0, map_zero, sub_zero] at hdx
  exact hdx

def evalSqZero {L : Type u} [Field L] (f : L × L →ₗ[L] L) : TrivSqZeroExt L (L × L) →ₐ[L] L[ε] where
  toFun x := inl x.fst + inr (f x.snd)
  map_one' := by simp
  map_mul' x y := by
    ext
    · simp
    · simp [f.map_add, _root_.map_smul, smul_eq_mul]; ring
  map_zero' := by simp
  map_add' x y := by ext <;> simp
  commutes' r := by simp [algebraMap_eq_inl]

abbrev dualBase (L : Type u) [Field L] : Over (Spec (.of L)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L L[ε])))
abbrev dualBase2 (L : Type u) [Field L] : Over (Spec (.of L)) := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap L (TrivSqZeroExt L (L × L)))))

def dualSecε (L : Type u) [Field L] : 𝟙_ (Over (Spec (.of L))) ⟶ dualBase L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L L : L[ε] →+* L))) (by
    dsimp only [dualBase, Over.mk_hom]
    rw [Over.tensorUnit_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.fstHom L L L : L[ε] →+* L).comp (algebraMap L L[ε]) = RingHom.id L from by ext; simp,
      CommRingCat.ofHom_id, Spec.map_id])

def dualSec2 (L : Type u) [Field L] : 𝟙_ (Over (Spec (.of L))) ⟶ dualBase2 L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom L L (L × L) : TrivSqZeroExt L (L × L) →+* L))) (by
    dsimp only [dualBase2, Over.mk_hom]
    rw [Over.tensorUnit_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show (TrivSqZeroExt.fstHom L L (L × L) : TrivSqZeroExt L (L × L) →+* L).comp (algebraMap L _) = RingHom.id L from by ext; simp,
      CommRingCat.ofHom_id, Spec.map_id])

abbrev dualProj2 (L : Type u) [Field L] (B : AbelianVariety L) := (snd (dualBase2 L) B.toOver).left
abbrev dualIncl2 (L : Type u) [Field L] (B : AbelianVariety L) : B.toScheme ⟶ (dualBase2 L ⊗ B.toOver).left :=
  (λ_ B.toOver).inv.left ≫ (dualSec2 L ▷ B.toOver).left
abbrev dualIso (L : Type u) [Field L] (B : AbelianVariety L) : dualNumberDeformationScheme L B.toScheme ≅ (dualBase L ⊗ B.toOver).left :=
  pullbackSymmetry B.toOver.hom (dualBase L).hom

def evalSqZeroOver {L : Type u} [Field L] (f : L × L →ₗ[L] L) : dualBase L ⟶ dualBase2 L :=
  Over.homMk (Spec.map (CommRingCat.ofHom (evalSqZero f).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun r ↦ (evalSqZero f).commutes r)

abbrev evalSqZeroMap {L : Type u} [Field L] (B : AbelianVariety L) (f : L × L →ₗ[L] L) :
    dualNumberDeformationScheme L B.toScheme ⟶ (dualBase2 L ⊗ B.toOver).left :=
  (dualIso L B).hom ≫ (evalSqZeroOver f ▷ B.toOver).left

lemma dualIncl_comp_dualIso {L : Type u} [Field L] (B : AbelianVariety L) :
    dualNumberIncl L B.toScheme ≫ (dualIso L B).hom = (λ_ B.toOver).inv.left ≫ (dualSecε L ▷ B.toOver).left := by
  have hfst : (dualIso L B).hom ≫ (fst (dualBase L) B.toOver).left =
      dualNumberDeformationOver L B.toScheme := pullbackSymmetry_hom_comp_fst _ _
  have hsnd : (dualIso L B).hom ≫ (snd (dualBase L) B.toOver).left =
      dualNumberDeformationProj L B.toScheme := pullbackSymmetry_hom_comp_snd _ _
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc]
    change dualNumberIncl L B.toScheme ≫ (dualIso L B).hom ≫ (fst (dualBase L) B.toOver).left =
      (λ_ B.toOver).inv.left ≫ ((dualSecε L ▷ B.toOver) ≫ fst (dualBase L) B.toOver).left
    rw [hfst, whiskerRight_fst, Over.comp_left]
    erw [dualNumberDeformationι_snd]
    have hw : ((λ_ B.toOver).inv ≫ fst (𝟙_ (Over (Spec (.of L)))) B.toOver).left = B.toOver.hom := by
      simp
    rw [← Category.assoc, ← Over.comp_left, hw]; rfl
  · rw [Category.assoc]
    change dualNumberIncl L B.toScheme ≫ (dualIso L B).hom ≫ (snd (dualBase L) B.toOver).left =
      (λ_ B.toOver).inv.left ≫ ((dualSecε L ▷ B.toOver) ≫ snd (dualBase L) B.toOver).left
    rw [hsnd, whiskerRight_snd, ← leftUnitor_hom B.toOver, ← Over.comp_left, Iso.inv_hom_id, Over.id_left]
    exact dualNumberIncl_comp_proj L B.toScheme

lemma dualIncl_comp_evalSqZeroMap {L : Type u} [Field L] (B : AbelianVariety L) (f : L × L →ₗ[L] L) :
    dualNumberIncl L B.toScheme ≫ evalSqZeroMap B f = dualIncl2 L B := by
  have hs : dualSecε L ≫ evalSqZeroOver f = dualSec2 L := Over.OverMorphism.ext <| by
    simp only [Over.comp_left, dualSecε, evalSqZeroOver, dualSec2, Over.homMk_left]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; ext; simp [evalSqZero]
  rw [← Category.assoc, dualIncl_comp_dualIso, Category.assoc, ← Over.comp_left, ← MonoidalCategory.comp_whiskerRight, hs]

lemma evalSqZeroMap_comp_proj {L : Type u} [Field L] (B : AbelianVariety L) (f : L × L →ₗ[L] L) :
    evalSqZeroMap B f ≫ dualProj2 L B = dualNumberDeformationProj L B.toScheme := by
  rw [Category.assoc, ← Over.comp_left, whiskerRight_snd]; exact pullbackSymmetry_hom_comp_snd B.toOver.hom (dualBase L).hom

lemma dualScale_comp_dualIso {L : Type u} [Field L] (B : AbelianVariety L) (c : L) :
    let sc : dualBase L ⟶ dualBase L := Over.homMk (Spec.map (CommRingCat.ofHom (dualNumberScale L c).toRingHom)) (by
      change Spec.map _ ≫ Spec.map _ = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2; exact RingHom.ext fun r ↦ (dualNumberScale L c).commutes r)
    dualNumberDeformationScale L B.toScheme c ≫ (dualIso L B).hom = (dualIso L B).hom ≫ (sc ▷ B.toOver).left := by
  intro sc
  have hfst : (dualIso L B).hom ≫ (fst (dualBase L) B.toOver).left =
      dualNumberDeformationOver L B.toScheme := pullbackSymmetry_hom_comp_fst _ _
  have hsnd : (dualIso L B).hom ≫ (snd (dualBase L) B.toOver).left =
      dualNumberDeformationProj L B.toScheme := pullbackSymmetry_hom_comp_snd _ _
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc]
    change dualNumberDeformationScale L B.toScheme c ≫ (dualIso L B).hom ≫ (fst (dualBase L) B.toOver).left =
      (dualIso L B).hom ≫ ((sc ▷ B.toOver) ≫ fst (dualBase L) B.toOver).left
    rw [hfst, whiskerRight_fst, Over.comp_left, ← Category.assoc, hfst, dualNumberDeformationScale_over]
    rfl
  · rw [Category.assoc]
    change dualNumberDeformationScale L B.toScheme c ≫ (dualIso L B).hom ≫ (snd (dualBase L) B.toOver).left =
      (dualIso L B).hom ≫ ((sc ▷ B.toOver) ≫ snd (dualBase L) B.toOver).left
    rw [hsnd, whiskerRight_snd, hsnd, dualNumberDeformationScale_proj]

end DualHelpers
end Lib.HilbertModularForms.Geometry.Crystalline
