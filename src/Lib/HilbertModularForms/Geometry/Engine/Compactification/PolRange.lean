module

public import Lib.AlgebraicGeometry.Degeneration.UniformizationPoints
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeDual
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.PolRangeMatrix
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Pullback
import Lib.HilbertModularForms.Geometry.RMModuli.RMThetaDimension
import Mathlib.Tactic.Lemma

/-!
# Polarization Index Upper Bound `polRange_index_le`

Proves `Nat.card ((Fin [F:ℚ] → ℤ) ⧸ w.a.polRange) ≤ (r * r * n) ^ [F:ℚ] * polDegree P e`
by comparing the mod-`D` alternating kernel (`D ^ 2` points via `PolRangeMatrix` and
`PolRangePair`) with the complex dual torsion `rmDualTorsion` of size `((r * r * n)^g * polDegree P e)^2`
through algebraic translation lifts (`PolRangeOp`) and Weil-pairing base change (`ArcExtension`).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle
  New.ThetaTori New.Variety
open scoped nonZeroDivisors NumberField Pointwise Matrix
  CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

section PolRangeIndexLe

private lemma exists_complex_lift {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left} (arc : RMGenericArc X w₀)
    {E' F₁ F₂ : Type} [Field E'] [Field F₁] [Field F₂] [Algebra arc.E E'] [Algebra E' F₁]
    [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁] [Algebra E' F₂] [Algebra F₁ F₂]
    [IsScalarTower E' F₁ F₂] [Module.Finite F₁ F₂]
    (ι_F₁ : F₁ →+* ℂ) (hι₁ : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι) :
    ∃ ι_F₂ : F₂ →+* ℂ, Spec.map (CommRingCat.ofHom ι_F₂) ≫ arcBaseMapF₁ arc E' F₂ = X.ηU X.τ₀ := by
  have _ : Algebra.IsAlgebraic F₁ F₂ := Algebra.IsAlgebraic.of_finite F₁ F₂
  let _ : Algebra F₁ ℂ := ι_F₁.toAlgebra
  let ι_F₂ : F₂ →+* ℂ := (IsAlgClosed.lift (R := F₁) (S := F₂) (M := ℂ)).toRingHom
  have hι₂_F₁ : ι_F₂.comp (algebraMap F₁ F₂) = ι_F₁ :=
    RingHom.ext fun z ↦ (IsAlgClosed.lift (R := F₁) (S := F₂) (M := ℂ)).commutes z
  have hι₂_E' : ι_F₂.comp (algebraMap E' F₂) = ι_F₁.comp (algebraMap E' F₁) :=
    RingHom.ext fun z ↦ by
      change ι_F₂ (algebraMap E' F₂ z) = ι_F₁ (algebraMap E' F₁ z)
      rw [IsScalarTower.algebraMap_apply E' F₁ F₂ z, ← RingHom.comp_apply, hι₂_F₁]
  refine ⟨ι_F₂, ?_⟩
  dsimp only [arcBaseMapF₁]; rw [← Category.assoc]
  have hm : Spec.map (CommRingCat.ofHom ι_F₂) ≫ Spec.algebraMap E' F₂ =
      Spec.map (CommRingCat.ofHom ι_F₁) ≫ Spec.algebraMap E' F₁ := by
    dsimp only [Spec.algebraMap]
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hι₂_E']
  rw [hm, Category.assoc]; exact specMap_comp_arcBaseMapF₁ arc E' F₁ ι_F₁ hι₁

/-- Polarization index bound `Nat.card ((Fin [F:ℚ] → ℤ) ⧸ w.a.polRange) ≤ (r * r * n) ^ [F:ℚ] * polDegree P e`. -/
theorem polRange_index_le
    {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e}
    {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
    [Fintype (RMLevelIndex P e (r * r * n))]
    [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))]
    {O : Type} [CommRing O] {ιO : O →+* ℂ} {C : RMLevelClosure P he hn hr hr1 i ιO}
    {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}
    (arc : RMGenericArc X w₀)
    {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V']
    [IsAdicComplete (IsLocalRing.maximalIdeal V') V']
    [Field E'] [Algebra V' E'] [IsFractionRing V' E'] [Algebra arc.E E']
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜]
    (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅
      (arc.abelianVariety.baseChange E').toOver)
    [IsMonHom eA.hom]
    {M_tor : ℕ} {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁]
    [CharZero F₁] [NormedAlgebra (DVRFrac V' E') F₁] [Module.Finite (DVRFrac V' E') F₁]
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
    [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj
      ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
    (w : UniformizationPointsWitness (g := Module.finrank ℚ F) V' E' 𝒜
      (X.N_U.pull (genericFibreToFamily arc eA)) M_tor F₁)
    (ι_F₁ : F₁ →+* ℂ) (hι₁ : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (_hM_tor : 0 < M_tor) :
    Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ w.a.polRange) ≤
      (r * r * n) ^ Module.finrank ℚ F * polDegree P e := by
  classical
  let g := Module.finrank ℚ F
  obtain ⟨snf⟩ := exists_polRangeSNFData w
  obtain ⟨rep⟩ := exists_polRangeRep w snf
  obtain ⟨ι_F₂, hspec⟩ := exists_complex_lift (E' := E') (F₂ := snf.F₂) arc ι_F₁ hι₁
  let W := Matrix.fromBlocks 0 (-rep.Aᵀ) rep.A rep.C
  let K_W := {w₁ : Fin g ⊕ Fin g → ZMod snf.D // ∀ j, (W *ᵥ (fun k ↦ (w₁ k).val)) j % (snf.D : ℤ) = 0}
  obtain ⟨emb_dual, hemb_inj⟩ := exists_dualTorsion_inj arc eA snf rep ι_F₂ hspec
  have hK_W_card : Nat.card K_W = snf.D ^ 2 :=
    alternating_block_ker_card w.a.polRange.toIntSubmodule snf.hD_eq rep.A rep.b_N rep.hb_N rep.C rep.hC_skew
  have hn_prod : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hDual_card : Nat.card (rmDualTorsion P e (r * r * n) X.τ₀) =
      ((r * r * n) ^ g * polDegree P e) ^ 2 := card_rmDualTorsion P he hn_prod X.τ₀
  have : Finite (rmDualTorsion P e (r * r * n) X.τ₀) :=
    Nat.finite_of_card_ne_zero (hDual_card ▸ pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hn_prod)
      (odd_polDegree_of_isOddPolChoice he).pos.ne'))
  have : Finite K_W := Finite.of_injective emb_dual hemb_inj
  let _ := Fintype.ofFinite K_W
  let _ := Fintype.ofFinite (rmDualTorsion P e (r * r * n) X.τ₀)
  have hle_sq : snf.D ^ 2 ≤ ((r * r * n) ^ g * polDegree P e) ^ 2 := by
    rw [← hK_W_card, ← hDual_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective emb_dual hemb_inj
  rw [← snf.hD_eq]
  exact (Nat.pow_le_pow_iff_left (by omega : 2 ≠ 0)).mp hle_sq

end PolRangeIndexLe
end Lib.HilbertModularForms.Geometry.Engine
