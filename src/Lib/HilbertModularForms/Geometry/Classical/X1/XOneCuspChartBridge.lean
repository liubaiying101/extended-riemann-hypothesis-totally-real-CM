module

public import Lib.HilbertModularForms.Geometry.Classical.X1.YOneXOneImmersion
import Mathlib.Tactic.Lemma

/-!
# Cusp Chart Maps for `X₁(M')_O`

Defines the polynomial embeddings `polyToFinChart`, `polyInvToInfChart`, compatibility of
`infinityChart` with `yOneBaseRing O M'` via `overlapChart`, and the three affine cusp open
subschemes `Spec (.of cuspChartRingᵢ) ⟶ xOne O h5M hM'` over `Spec (.of O)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section ChartMaps

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))

/-- Polynomial evaluation `O[X] →+* finiteChart O u`. -/
def polyToFinChart : O[X] →+* projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') :=
  letI := finiteChartCommRing O h5M hM'
  Polynomial.eval₂RingHom (finiteAlgHom O h5M hM') ((xOneCoord O h5M hM').integralClosureAdjoinGen O)

/-- Polynomial evaluation `O[X] →+* infinityChart O u`. -/
def polyInvToInfChart :
    O[X] →+* projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM') :=
  letI := infinityChartCommRing O h5M hM'
  Polynomial.eval₂RingHom (infinityAlgHom O h5M hM')
    ((xOneCoord O h5M hM')⁻¹.integralClosureAdjoinGen O)

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyToFinChart_val (p : O[X]) :
    (polyToFinChart O h5M hM' p).val = polyToXOneField O h5M hM' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | monomial n a =>
      change (Polynomial.eval₂ (finiteAlgHom O h5M hM')
        ((xOneCoord O h5M hM').integralClosureAdjoinGen O) (monomial n a)).val =
        polyToXOneField O h5M hM' (monomial n a)
      rw [Polynomial.eval₂_monomial, polyToXOneField, Polynomial.aeval_monomial]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Units.coe_integralClosureAdjoinGen]
      rfl

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyInvToInfChart_val (p : O[X]) :
    (polyInvToInfChart O h5M hM' p).val = polyInvToXOneField O h5M hM' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | monomial n a =>
      change (Polynomial.eval₂ (infinityAlgHom O h5M hM')
        ((xOneCoord O h5M hM')⁻¹.integralClosureAdjoinGen O) (monomial n a)).val =
        polyInvToXOneField O h5M hM' (monomial n a)
      rw [Polynomial.eval₂_monomial, polyInvToXOneField, Polynomial.aeval_monomial]
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Units.coe_integralClosureAdjoinGen]
      rfl

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyToFinChart_comp_C :
    (polyToFinChart O h5M hM').comp Polynomial.C = finiteAlgHom O h5M hM' := by
  ext r
  simp [polyToFinChart, finiteAlgHom]

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma polyInvToInfChart_comp_C :
    (polyInvToInfChart O h5M hM').comp Polynomial.C = infinityAlgHom O h5M hM' := by
  ext r
  simp [polyInvToInfChart, infinityAlgHom]

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma adjoinCoordEquivPoly_symm_val (p : O[X]) :
    ((adjoinCoordEquivPoly O h5M hM').symm p).val = polyToXOneField O h5M hM' p := by
  unfold adjoinCoordEquivPoly polyToXOneField
  rfl

omit [IsDiscreteValuationRing O] in
lemma adjoinCoordInvEquivPoly_symm_val (p : O[X]) :
    ((adjoinCoordInvEquivPoly O h5M hM').symm p).val = polyInvToXOneField O h5M hM' p := by
  unfold adjoinCoordInvEquivPoly polyInvToXOneField
  rfl

lemma polyToFinChart_finite : (polyToFinChart O h5M hM').Finite := by
  let u := xOneCoord O h5M hM'
  let A₀ := Algebra.adjoin O {(u.val : xOneField O M')}
  let toA₀ : O[X] →+* A₀ := (adjoinCoordEquivPoly O h5M hM').symm.toRingHom
  have hfin_toA₀ : toA₀.Finite :=
    RingHom.Finite.of_surjective _ (adjoinCoordEquivPoly O h5M hM').symm.surjective
  have hfin_fin : (algebraMap A₀ (projectiveLineNormalization.finiteChart O u)).Finite :=
    finite_xOneFiniteChart O h5M hM'
  have hcomp : (algebraMap A₀ (projectiveLineNormalization.finiteChart O u)).comp toA₀ =
      polyToFinChart O h5M hM' := RingHom.ext fun p ↦ Subtype.ext <| by
    change ((adjoinCoordEquivPoly O h5M hM').symm p).val = (polyToFinChart O h5M hM' p).val
    rw [polyToFinChart_val, adjoinCoordEquivPoly_symm_val]
  rw [← hcomp]
  exact hfin_fin.comp hfin_toA₀

lemma polyInvToInfChart_finite : (polyInvToInfChart O h5M hM').Finite := by
  let u := xOneCoord O h5M hM'
  let A_inf := Algebra.adjoin O {((u⁻¹).val : xOneField O M')}
  let toA_inf : O[X] →+* A_inf := (adjoinCoordInvEquivPoly O h5M hM').symm.toRingHom
  have hfin_toA : toA_inf.Finite :=
    RingHom.Finite.of_surjective _ (adjoinCoordInvEquivPoly O h5M hM').symm.surjective
  have hfin_inf : (algebraMap A_inf (projectiveLineNormalization.infinityChart O u)).Finite :=
    finite_xOneInfinityChart O h5M hM'
  have hcomp : (algebraMap A_inf (projectiveLineNormalization.infinityChart O u)).comp toA_inf =
      polyInvToInfChart O h5M hM' := RingHom.ext fun p ↦ Subtype.ext <| by
    change ((adjoinCoordInvEquivPoly O h5M hM').symm p).val = (polyInvToInfChart O h5M hM' p).val
    rw [polyInvToInfChart_val, adjoinCoordInvEquivPoly_symm_val]
  rw [← hcomp]
  exact hfin_inf.comp hfin_toA

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
/-- Integral closure characterization of `finiteChart` over `polyToXOneField`. -/
lemma finiteChart_closed (z : xOneField O M')
    (hz : letI := (polyToXOneField O h5M hM').toAlgebra; IsIntegral O[X] z) :
    ∃ c : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'), c.val = z := by
  let u := xOneCoord O h5M hM'
  let A₀ := Algebra.adjoin O {(u.val : xOneField O M')}
  let := (polyToXOneField O h5M hM').toAlgebra
  let : Algebra O[X] A₀ := (adjoinCoordEquivPoly O h5M hM').symm.toRingHom.toAlgebra
  have : IsScalarTower O[X] A₀ (xOneField O M') :=
    IsScalarTower.of_algebraMap_eq (fun p ↦ (adjoinCoordEquivPoly_symm_val O h5M hM' p).symm)
  exact ⟨⟨z, IsIntegral.tower_top hz⟩, rfl⟩

omit [IsDiscreteValuationRing O] in
/-- Integral closure characterization of `infinityChart` over `polyInvToXOneField`. -/
lemma infinityChart_closed (z : xOneField O M')
    (hz : letI := (polyInvToXOneField O h5M hM').toAlgebra; IsIntegral O[X] z) :
    ∃ c : projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM'), c.val = z := by
  let u := xOneCoord O h5M hM'
  let A_inf := Algebra.adjoin O {((u⁻¹).val : xOneField O M')}
  let := (polyInvToXOneField O h5M hM').toAlgebra
  let : Algebra O[X] A_inf := (adjoinCoordInvEquivPoly O h5M hM').symm.toRingHom.toAlgebra
  have : IsScalarTower O[X] A_inf (xOneField O M') :=
    IsScalarTower.of_algebraMap_eq (fun p ↦ (adjoinCoordInvEquivPoly_symm_val O h5M hM' p).symm)
  exact ⟨⟨z, IsIntegral.tower_top hz⟩, rfl⟩

/-- Ring homomorphism `overlapChart →+* yOneBaseRing O M'`. -/
def ovChartToYOneRingHom :
    projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM') →+* yOneBaseRing O M' :=
  letI := finiteChartCommRing O h5M hM'
  letI := (projectiveLineNormalization.finiteChartRestriction O (xOneCoord O h5M hM')).toRingHom.toAlgebra
  haveI := projectiveLineNormalization.isLocalization_away_finiteChartRestriction O (xOneCoord O h5M hM')
  let g := (xOneCoord O h5M hM').integralClosureAdjoinGen O
  have hunit : IsUnit (finiteChartToYOneRingHom O h5M hM' g) := by
    have hdvd : g ∣ finiteChartFiveDisc O h5M hM' := by
      refine ⟨g ^ 4 * (g ^ 2 + 11 * g - 1), ?_⟩
      change g ^ 5 * (g ^ 2 + 11 * g - 1) = g * (g ^ 4 * (g ^ 2 + 11 * g - 1))
      ring
    exact isUnit_of_dvd_unit (map_dvd _ hdvd)
      (@IsLocalization.Away.algebraMap_isUnit _ _ _ _ (finiteChartToYOneRingHom O h5M hM').toAlgebra
        _ (isLocalization_away_finiteChartToYOne O h5M hM'))
  IsLocalization.Away.lift (g := finiteChartToYOneRingHom O h5M hM') g hunit

/-- Ring homomorphism `infinityChart →+* yOneBaseRing O M'`. -/
def infChartToYOneRingHom :
    projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM') →+* yOneBaseRing O M' :=
  (ovChartToYOneRingHom O h5M hM').comp
    (projectiveLineNormalization.infinityChartRestriction O (xOneCoord O h5M hM')).toRingHom

lemma algebraMap_ovChartToYOneRingHom
    (z : projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')) :
    algebraMap (yOneBaseRing O M') (xOneField O M') (ovChartToYOneRingHom O h5M hM' z) = z.val := by
  let g := (xOneCoord O h5M hM').integralClosureAdjoinGen O
  let : Algebra (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
      (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')) :=
    (projectiveLineNormalization.finiteChartRestriction O (xOneCoord O h5M hM')).toRingHom.toAlgebra
  have := projectiveLineNormalization.isLocalization_away_finiteChartRestriction O (xOneCoord O h5M hM')
  obtain ⟨k, c, hc⟩ := IsLocalization.Away.surj g z
  have h1 := congrArg (fun x ↦ algebraMap (yOneBaseRing O M') (xOneField O M')
    (ovChartToYOneRingHom O h5M hM' x)) hc
  have hl_eq : ∀ a, ovChartToYOneRingHom O h5M hM'
      (algebraMap (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
        (projectiveLineNormalization.overlapChart O (xOneCoord O h5M hM')) a) =
      finiteChartToYOneRingHom O h5M hM' a := fun a ↦ by
    dsimp only [ovChartToYOneRingHom]
    exact IsLocalization.Away.lift_eq (g := finiteChartToYOneRingHom O h5M hM') g _ a
  rw [map_mul, map_pow, hl_eq, hl_eq, map_mul, map_pow,
    algebraMap_finiteChartToYOneRingHom, algebraMap_finiteChartToYOneRingHom] at h1
  have h2 := congrArg Subtype.val hc
  change z.val * (projectiveLineNormalization.finiteChartRestriction O (xOneCoord O h5M hM') g).val ^ k =
    (projectiveLineNormalization.finiteChartRestriction O (xOneCoord O h5M hM') c).val at h2
  rw [projectiveLineNormalization.coe_finiteChartRestriction,
    projectiveLineNormalization.coe_finiteChartRestriction] at h2
  have hval_g : (g.val : xOneField O M') ≠ 0 := by simp [g, Units.coe_integralClosureAdjoinGen]
  exact mul_right_cancel₀ (pow_ne_zero k hval_g) (h1.trans h2.symm)

lemma algebraMap_infChartToYOneRingHom
    (c : projectiveLineNormalization.infinityChart O (xOneCoord O h5M hM')) :
    algebraMap (yOneBaseRing O M') (xOneField O M') (infChartToYOneRingHom O h5M hM' c) = c.val := by
  dsimp only [infChartToYOneRingHom]
  rw [RingHom.comp_apply, algebraMap_ovChartToYOneRingHom]
  change (projectiveLineNormalization.infinityChartRestriction O (xOneCoord O h5M hM') c).val = c.val
  rw [projectiveLineNormalization.coe_infinityChartRestriction]

@[reducible] def cuspChartRing₁ : Type :=
  Localization.Away (polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1))

@[reducible] def cuspChartRing₂ : Type :=
  Localization.Away (polyToFinChart O h5M hM' X)

@[reducible] def cuspChartRing₃ : Type :=
  Localization.Away (polyInvToInfChart O h5M hM' (1 + 11 * X - X ^ 2))

def cuspChartι₁ : Spec (.of (cuspChartRing₁ O h5M hM')) ⟶ xOne O h5M hM' :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₁ O h5M hM'))) ≫
    projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')

def cuspChartι₂ : Spec (.of (cuspChartRing₂ O h5M hM')) ⟶ xOne O h5M hM' :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₂ O h5M hM'))) ≫
    projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')

def cuspChartι₃ : Spec (.of (cuspChartRing₃ O h5M hM')) ⟶ xOne O h5M hM' :=
  Spec.map (CommRingCat.ofHom (algebraMap _ (cuspChartRing₃ O h5M hM'))) ≫
    projectiveLineNormalization.ιInfinity O (xOneCoord O h5M hM')

instance isOpenImmersion_cuspChartι₁ : IsOpenImmersion (cuspChartι₁ O h5M hM') := by
  dsimp only [cuspChartι₁]
  have := IsOpenImmersion.of_isLocalization (S := cuspChartRing₁ O h5M hM')
    (polyToFinChart O h5M hM' (X ^ 2 + 11 * X - 1))
  infer_instance

instance isOpenImmersion_cuspChartι₂ : IsOpenImmersion (cuspChartι₂ O h5M hM') := by
  dsimp only [cuspChartι₂]
  have := IsOpenImmersion.of_isLocalization (S := cuspChartRing₂ O h5M hM')
    (polyToFinChart O h5M hM' X)
  infer_instance

instance isOpenImmersion_cuspChartι₃ : IsOpenImmersion (cuspChartι₃ O h5M hM') := by
  dsimp only [cuspChartι₃]
  have := IsOpenImmersion.of_isLocalization (S := cuspChartRing₃ O h5M hM')
    (polyInvToInfChart O h5M hM' (1 + 11 * X - X ^ 2))
  infer_instance

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma cuspChartι₁_over :
    cuspChartι₁ O h5M hM' ≫ (xOne O h5M hM' ↘ Spec (.of O)) =
      Spec.algebraMap O (cuspChartRing₁ O h5M hM') := by
  dsimp only [cuspChartι₁]
  rw [Category.assoc, projectiveLineNormalization.ιFinite_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma cuspChartι₂_over :
    cuspChartι₂ O h5M hM' ≫ (xOne O h5M hM' ↘ Spec (.of O)) =
      Spec.algebraMap O (cuspChartRing₂ O h5M hM') := by
  dsimp only [cuspChartι₂]
  rw [Category.assoc, projectiveLineNormalization.ιFinite_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

omit [IsDiscreteValuationRing O] [IsDomain (yOneBaseRing O M')] in
lemma cuspChartι₃_over :
    cuspChartι₃ O h5M hM' ≫ (xOne O h5M hM' ↘ Spec (.of O)) =
      Spec.algebraMap O (cuspChartRing₃ O h5M hM') := by
  dsimp only [cuspChartι₃]
  rw [Category.assoc, projectiveLineNormalization.ιInfinity_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

end ChartMaps

end Lib.HilbertModularForms.Geometry.Classical.X1
