module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw3
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.AlgebraicGeometry.LineBundle.FinitePullback
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.CategoryTheory.Monoidal.Grp.Translation

/-!
# Finiteness of the kernel of the Mumford map

A closed subscheme `H` of an abelian variety `B` over an algebraically closed field representing the
kernel of the Mumford map `φ_ℒ` of a line bundle `ℒ` is finite, as soon as `ℒ` has a global section
whose non-vanishing locus is affine and contains `0`. For `b` in the kernel, `b^*ℒ ⊗ (-b)^*ℒ` is
trivial; translating `H` so that a given closed point goes to `0`, the pulled-back section of
`ℒ ⊗ [-1]^*ℒ` exhibits an affine non-vanishing neighbourhood for the trivial class, so `𝒪_H` is ample
and the proper `L`-scheme `H` is finite.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- If `b` lies in the kernel of the Mumford map of `ℒ` on a commutative group scheme over a field, then
`b^*ℒ ⊗ (b⁻¹)^*ℒ` is trivial. -/
lemma pullback_mul_pullback_inv_eq_one_of_mumfordPicardMap_eq_one {L : Type u} [Field L]
    {G : Over (Spec (.of L))} [GrpObj G] (ℒ : InvertibleSheaf G.left) {T : Over (Spec (.of L))} (b : T ⟶ G)
    (hb : (TauCeti.GroupScheme.mumfordPicardMap ℒ).app (op T) ⟨b⟩ = 1) :
    LineBundleClass.pullback b.left (LineBundleClass.mk ℒ) *
      LineBundleClass.pullback (b⁻¹ : T ⟶ G).left (LineBundleClass.mk ℒ) = 1 := by
  let x := LineBundleClass.mk ℒ
  have hb' : LineBundleClass.pullback ((fst T G ≫ b) * snd T G).left x *
      LineBundleClass.pullback (toUnit (T ⊗ G) ≫ η[G]).left x =
      LineBundleClass.pullback (fst T G ≫ b).left x * LineBundleClass.pullback (snd T G).left x := by
    have h := congrArg (RigidifiedLineBundleClass.toLineBundleClass (s :=
      baseChangeSection G.hom η[G].left (η[G].w.trans Over.tensorUnit_hom) T)) hb
    change RigidifiedLineBundleClass.toLineBundleClass ((TauCeti.GroupScheme.mumfordPicardMap ℒ).app (op T) ⟨b⟩) =
      RigidifiedLineBundleClass.toLineBundleClass (1 : RigidifiedLineBundleClass _) at h
    rwa [TauCeti.GroupScheme.toLineBundleClass_mumfordPicardMap_app,
      RigidifiedLineBundleClass.toLineBundleClass_one, div_mul_eq_mul_div, div_eq_one] at h
  let σ : T ⟶ T ⊗ G := lift (𝟙 T) b⁻¹
  have h1 : σ ≫ ((fst T G ≫ b) * snd T G) = toUnit T ≫ η[G] := by
    rw [MonObj.comp_mul, ← Category.assoc, lift_fst, Category.id_comp, lift_snd, mul_inv_cancel, Hom.one_def]
  have h2 : (σ ≫ toUnit (T ⊗ G)) ≫ η[G] = toUnit T ≫ η[G] := by
    rw [toUnit_unique (σ ≫ toUnit (T ⊗ G)) (toUnit T)]
  have h3 : (σ ≫ fst T G) ≫ b = b := by rw [lift_fst, Category.id_comp]
  have h4 : σ ≫ snd T G = b⁻¹ := lift_snd _ _
  have he : LineBundleClass.pullback (toUnit T ≫ η[G]).left x = 1 := by
    have hη : LineBundleClass.pullback (Y := G.left) (X := Spec (.of L)) η[G].left x = 1 := Subsingleton.elim _ _
    rw [Over.comp_left, ← LineBundleClass.pullback_comp]
    exact (congrArg (LineBundleClass.pullback (toUnit T).left) hη).trans (LineBundleClass.pullback_one _)
  have h := congrArg (LineBundleClass.pullback σ.left) hb'
  simp only [LineBundleClass.pullback_mul, LineBundleClass.pullback_comp, ← Over.comp_left,
    ← Category.assoc, h1, h2, h3, h4] at h
  rw [he, _root_.mul_one] at h
  exact h.symm

open TauCeti.GroupScheme in
/-- A closed subscheme of an abelian variety over an algebraically closed field that represents the kernel of
the Mumford map of a line bundle having a section with affine non-vanishing locus through `0` is finite. -/
theorem isFinite_of_mumfordKernel {L : Type u} [Field L] [IsAlgClosed L] (B : AbelianVariety L)
    (ℒ : InvertibleSheaf B.toScheme) (s : Γ(ℒ.obj, ⊤)) (hs : IsAffineOpen (ℒ.obj.nonvanishingLocus s))
    (h0 : B.zeroPoint ∈ ℒ.obj.nonvanishingLocus s)
    (H : Over (Spec (.of L))) («ι» : H ⟶ B.toOver) [IsClosedImmersion «ι».left]
    (hker : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver),
      (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 ↔ ∃ a' : T ⟶ H, a' ≫ «ι» = a) :
    IsFinite H.hom := by
  have hprop : IsProper H.hom := by rw [← Over.w «ι»]; infer_instance
  have : CompactSpace H.left := QuasiCompact.compactSpace_of_compactSpace H.hom
  have hι : (mumfordPicardMap ℒ).app (op H) ⟨«ι»⟩ = 1 := (hker H «ι»).mpr ⟨𝟙 H, Category.id_comp «ι»⟩
  refine Scheme.Hom.isFinite_of_isAmple_pullback H.hom (L := 1) ?_
  rw [LineBundleClass.pullback_one, LineBundleClass.isAmple_iff_forall_isClosed_singleton]
  intro y hy
  let yH : 𝟙_ (Over (Spec (.of L))) ⟶ H := Over.homMk (pointOfClosedPoint H.hom y hy)
    (by simpa only [Over.tensorUnit_hom] using pointOfClosedPoint_comp H.hom y hy)
  have hyH : yH.left (IsLocalRing.closedPoint L) = y := pointOfClosedPoint_apply H.hom y hy _
  let c : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver := yH ≫ «ι»
  have hc : (mumfordPicardMap ℒ).app (op (𝟙_ (Over (Spec (.of L))))) ⟨c⟩ = 1 := (hker _ c).mpr ⟨yH, rfl⟩
  obtain ⟨d, hd⟩ := (hker _ (c⁻¹ : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver)).mp (mumfordPicardMap_inv_eq_one ℒ hc)
  let b : H ⟶ B.toOver := «ι» * (toUnit H ≫ c⁻¹)
  have hb : (mumfordPicardMap ℒ).app (op H) ⟨b⟩ = 1 :=
    (mumfordPicardMap_mul_eq_of_eq_one ℒ «ι» (toUnit H ≫ c⁻¹)
      ((hker _ _).mpr ⟨toUnit H ≫ d, by rw [Category.assoc, hd]⟩)).trans hι
  have hF2 := pullback_mul_pullback_inv_eq_one_of_mumfordPicardMap_eq_one ℒ b hb
  have hbeq : b = «ι» ≫ (leftTranslation (c⁻¹ : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver)).hom := by
    rw [comp_leftTranslation_hom, mul_comm]
  have : IsIso (leftTranslation (c⁻¹ : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver)).hom.left :=
    ((Over.forget (Spec (.of L))).mapIso (leftTranslation (c⁻¹ : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver))).isIso_hom
  have hbaff : IsAffineHom b.left := by rw [hbeq, Over.comp_left]; infer_instance
  have hη1 : (1 : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver) = η[B.toOver] := by
    rw [Hom.one_def, toUnit_unique (toUnit (𝟙_ (Over (Spec (.of L))))) (𝟙 _), Category.id_comp]
  have hyb : yH ≫ b = η[B.toOver] := by
    dsimp only [b]
    rw [MonObj.comp_mul, ← Category.assoc, toUnit_unique (yH ≫ toUnit H) (𝟙 _), Category.id_comp, mul_inv_cancel, hη1]
  have hyb' : yH ≫ (b⁻¹ : H ⟶ B.toOver) = η[B.toOver] := by
    rw [GrpObj.comp_inv, hyb, ← hη1, inv_one]
  have hb0 : b.left y = B.zeroPoint := by
    rw [← hyH, B.zeroPoint_def]
    change (yH.left ≫ b.left) (IsLocalRing.closedPoint L) = _
    rw [← Over.comp_left, hyb]
  have hb0' : (b⁻¹ : H ⟶ B.toOver).left y = B.zeroPoint := by
    rw [← hyH, B.zeroPoint_def]
    change (yH.left ≫ (b⁻¹ : H ⟶ B.toOver).left) (IsLocalRing.closedPoint L) = _
    rw [← Over.comp_left, hyb']
  let M₁ : InvertibleSheaf H.left := (InvertibleSheaf.pullback b.left).obj ℒ
  let M₂ : InvertibleSheaf H.left := (InvertibleSheaf.pullback (b⁻¹ : H ⟶ B.toOver).left).obj ℒ
  let s₁ : Γ(M₁.obj, ⊤) := b.left.pullbackSections ℒ.obj ⊤ s
  let s₂ : Γ(M₂.obj, ⊤) := (b⁻¹ : H ⟶ B.toOver).left.pullbackSections ℒ.obj ⊤ s
  have hs₁ : M₁.obj.nonvanishingLocus s₁ = b.left ⁻¹ᵁ ℒ.obj.nonvanishingLocus s :=
    b.left.nonvanishingLocus_pullbackSections s
  have hs₂ : M₂.obj.nonvanishingLocus s₂ = (b⁻¹ : H ⟶ B.toOver).left ⁻¹ᵁ ℒ.obj.nonvanishingLocus s :=
    (b⁻¹ : H ⟶ B.toOver).left.nonvanishingLocus_pullbackSections s
  let t := Scheme.Modules.tmulRight M₁.obj s₂ s₁
  have ht : (M₁ ⊗ M₂).obj.nonvanishingLocus t = M₁.obj.nonvanishingLocus s₁ ⊓ M₂.obj.nonvanishingLocus s₂ :=
    Scheme.Modules.nonvanishingLocus_tmulRight s₁ s₂
  refine ⟨1, Nat.one_pos, M₁ ⊗ M₂, ?_, t, ?_, ?_⟩
  · rw [LineBundleClass.mk_tensorObj, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, hF2, one_pow]
  · rw [ht, hs₁, hs₂]
    exact ⟨by change b.left y ∈ ℒ.obj.nonvanishingLocus s; rw [hb0]; exact h0,
      by change (b⁻¹ : H ⟶ B.toOver).left y ∈ ℒ.obj.nonvanishingLocus s; rw [hb0']; exact h0⟩
  · rw [ht, hs₁]
    exact (hs.preimage b.left).inf_nonvanishingLocus le_top s₂

end Lib.HilbertModularForms.Geometry.Crystalline
