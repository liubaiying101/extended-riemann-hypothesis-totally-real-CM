module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.PicardFunctor.Mumford
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxCartier
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel3
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxKernel7
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxLowerBridge1
import Lib.HilbertModularForms.Geometry.Crystalline.AbelianH1FieldDimAuxSeesaw3

/-!
# Finite Mumford Kernel Group Scheme over an Algebraically Closed Field

Proves `exists_finite_mumfordKernel_of_algClosed`: for any abelian variety `B` over an
algebraically closed field `L`, there exist a nonempty affine open `U₀ ∋ 0`, an invertible
sheaf `ℒ` cutting out `U₀`, and a finite closed subgroup scheme `(H, ι)` over `Spec L`
representing `ker (mumfordPicardMap ℒ)` and acting trivially on it.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- For any abelian variety `B` over an algebraically closed field `L`, there exist a nonempty
affine open `U₀ ∋ 0`, an invertible sheaf `ℒ` cutting out `U₀`, and a finite closed subgroup
scheme `(H, ι)` over `Spec L` representing `ker (mumfordPicardMap ℒ)`. -/
theorem exists_finite_mumfordKernel_of_algClosed (L : Type u) [Field L] [IsAlgClosed L]
    (B : AbelianVariety L) :
    ∃ (U₀ : B.toScheme.Opens) (_ : IsAffineOpen U₀) (_ : B.zeroPoint ∈ U₀)
      (H : Over (Spec (.of L))) (_ : GrpObj H) («ι» : H ⟶ B.toOver) (_ : IsMonHom «ι»)
      (_ : IsClosedImmersion «ι».left) (_ : IsFinite H.hom) (ℒ : InvertibleSheaf B.toScheme),
      (∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver),
        (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 ↔ ∃ a' : T ⟶ H, a' ≫ «ι» = a) ∧
      (∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver) (h : T ⟶ H),
        (mumfordPicardMap ℒ).app (op T) ⟨a * (h ≫ «ι»)⟩ =
          (mumfordPicardMap ℒ).app (op T) ⟨a⟩) := by
  obtain ⟨_, ⟨U₀, hU₀, rfl⟩, hz₀, -⟩ :=
    B.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ B.zeroPoint) isOpen_univ
  obtain ⟨ℒ, s₀, hs₀⟩ := exists_invertibleSheaf_nonvanishingLocus_eq_of_isAffineOpen L B U₀ hU₀
    ⟨⟨B.zeroPoint, hz₀⟩⟩
  obtain ⟨H_raw, ι_raw, hclosed, hrep⟩ := exists_isClosedImmersion_of_affine_ideals
    (mumfordKernelProp B ℒ) (mumfordKernelProp_comp B ℒ) (mumfordKernelProp_local B ℒ)
    (exists_ideal_mumfordKernel_affine L B ℒ)
  let H : Over (Spec (.of L)) := Over.mk (ι_raw ≫ B.toOver.hom)
  let ιH : H ⟶ B.toOver := Over.homMk ι_raw rfl
  have : IsClosedImmersion ιH.left := hclosed
  have : Mono ιH := mono_over_of_mono_left ιH
  have hker : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver),
      (mumfordPicardMap ℒ).app (op T) ⟨a⟩ = 1 ↔ ∃ a' : T ⟶ H, a' ≫ ιH = a := by
    intro T a
    rw [← mumfordKernelProp_over_iff, hrep a.left]
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨Over.homMk f (by dsimp [H]; rw [← Category.assoc, hf, a.w]), ?_⟩
      ext1; exact hf
    · rintro ⟨a', rfl⟩
      exact ⟨a'.left, rfl⟩
  have h_one_mem : (mumfordPicardMap ℒ).app (op (𝟙_ (Over (Spec (.of L)))))
      ⟨(1 : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver)⟩ = 1 :=
    mumfordPicardMap_app_one ℒ _
  obtain ⟨η_H, hη_H_one⟩ := (hker _ (1 : 𝟙_ (Over (Spec (.of L))) ⟶ B.toOver)).mp h_one_mem
  have hη_H : η_H ≫ ιH = η[B.toOver] := hη_H_one.trans (MonObj.one_eq_one (M := B.toOver)).symm
  have h_mul_mem : (mumfordPicardMap ℒ).app (op (H ⊗ H))
      ⟨(ιH ⊗ₘ ιH) ≫ μ[B.toOver]⟩ = 1 := by
    have h1 : (mumfordPicardMap ℒ).app (op (H ⊗ H)) ⟨fst H H ≫ ιH⟩ = 1 :=
      (hker _ _).mpr ⟨fst H H, rfl⟩
    have h2 : (mumfordPicardMap ℒ).app (op (H ⊗ H)) ⟨snd H H ≫ ιH⟩ = 1 :=
      (hker _ _).mpr ⟨snd H H, rfl⟩
    have hmul : (ιH ⊗ₘ ιH) ≫ μ[B.toOver] = (fst H H ≫ ιH) * (snd H H ≫ ιH) := by
      rw [Hom.mul_def]; congr 1
    rw [hmul, mumfordPicardMap_mul_eq_of_eq_one ℒ _ _ h2, h1]
  obtain ⟨μ_H, hμ_H⟩ := (hker _ _).mp h_mul_mem
  have h_inv_mem : (mumfordPicardMap ℒ).app (op H) ⟨ιH ≫ ι[B.toOver]⟩ = 1 := by
    have h1 : (mumfordPicardMap ℒ).app (op H) ⟨ιH⟩ = 1 :=
      (hker _ ιH).mpr ⟨𝟙 H, Category.id_comp ιH⟩
    change (mumfordPicardMap ℒ).app (op H) ⟨(ιH⁻¹ : H ⟶ B.toOver)⟩ = 1
    exact mumfordPicardMap_inv_eq_one ℒ h1
  obtain ⟨ι_H, hι_H⟩ := (hker _ _).mp h_inv_mem
  let grpH : GrpObj H :=
    { one := η_H
      mul := μ_H
      one_mul := (cancel_mono ιH).mp <| by
        have hw : η_H ▷ H ≫ (ιH ⊗ₘ ιH) = 𝟙_ _ ◁ ιH ≫ η[B.toOver] ▷ B.toOver := by
          rw [whiskerRight_comp_tensorHom, hη_H, ← tensorHom_def']
        rw [Category.assoc, hμ_H, reassoc_of% hw, MonObj.one_mul, leftUnitor_naturality]
      mul_one := (cancel_mono ιH).mp <| by
        have hw : H ◁ η_H ≫ (ιH ⊗ₘ ιH) = ιH ▷ 𝟙_ _ ≫ B.toOver ◁ η[B.toOver] := by
          rw [whiskerLeft_comp_tensorHom, hη_H, ← tensorHom_def]
        rw [Category.assoc, hμ_H, reassoc_of% hw, MonObj.mul_one, rightUnitor_naturality]
      mul_assoc := (cancel_mono ιH).mp <| by
        have hl : μ_H ▷ H ≫ (ιH ⊗ₘ ιH) = ((ιH ⊗ₘ ιH) ⊗ₘ ιH) ≫ μ[B.toOver] ▷ B.toOver := by
          rw [whiskerRight_comp_tensorHom, hμ_H, tensorHom_comp_whiskerRight]
        have hr : H ◁ μ_H ≫ (ιH ⊗ₘ ιH) = (ιH ⊗ₘ (ιH ⊗ₘ ιH)) ≫ B.toOver ◁ μ[B.toOver] := by
          rw [whiskerLeft_comp_tensorHom, hμ_H, tensorHom_comp_whiskerLeft]
        rw [Category.assoc, hμ_H, reassoc_of% hl, MonObj.mul_assoc, Category.assoc, Category.assoc,
          hμ_H, reassoc_of% hr, ← associator_naturality_assoc]
      inv := ι_H
      left_inv := (cancel_mono ιH).mp <| by
        rw [Category.assoc, hμ_H, ← Category.assoc, lift_map, hι_H, Category.id_comp,
          show lift (ιH ≫ ι[B.toOver]) ιH = ιH ≫ lift ι[B.toOver] (𝟙 B.toOver) by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, GrpObj.left_inv, ← Category.assoc, toUnit_unique (ιH ≫ toUnit B.toOver)
            (toUnit H), Category.assoc, hη_H]
      right_inv := (cancel_mono ιH).mp <| by
        rw [Category.assoc, hμ_H, ← Category.assoc, lift_map, hι_H, Category.id_comp,
          show lift ιH (ιH ≫ ι[B.toOver]) = ιH ≫ lift (𝟙 B.toOver) ι[B.toOver] by
            apply CartesianMonoidalCategory.hom_ext <;> simp,
          Category.assoc, GrpObj.right_inv, ← Category.assoc, toUnit_unique (ιH ≫ toUnit B.toOver)
            (toUnit H), Category.assoc, hη_H] }
  have : IsMonHom ιH := ⟨hη_H, hμ_H⟩
  have : IsFinite H.hom := isFinite_of_mumfordKernel B ℒ s₀
    (by rw [hs₀]; exact hU₀) (by rw [hs₀]; exact hz₀) H ιH hker
  have hinv : ∀ (T : Over (Spec (.of L))) (a : T ⟶ B.toOver) (h : T ⟶ H),
      (mumfordPicardMap ℒ).app (op T) ⟨a * (h ≫ ιH)⟩ = (mumfordPicardMap ℒ).app (op T) ⟨a⟩ :=
    fun T a h ↦ mumfordPicardMap_mul_eq_of_eq_one ℒ a (h ≫ ιH) ((hker T (h ≫ ιH)).mpr ⟨h, rfl⟩)
  exact ⟨U₀, hU₀, hz₀, H, grpH, ιH, inferInstance, inferInstance, inferInstance, ℒ, hker, hinv⟩

end Lib.HilbertModularForms.Geometry.Crystalline
