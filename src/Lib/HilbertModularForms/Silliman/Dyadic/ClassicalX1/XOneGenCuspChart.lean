module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenEtaleMain
public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenScheme
import Mathlib.Tactic.Lemma

/-!
# Cusp Chart at `j⁻¹ = 0` on `xOneGen`

Defines `polyInvToInfChartGen`, `sInfGen`, `infChartGenCuspLoc := infChart[(1 + 1728*s_inf)⁻¹]`,
and constructs the `O`-algebra isomorphism `infChartGenCuspLocAwayEquivYOneBaseJLoc` identifying
`infChartGen[(s_inf * (1 + 1728 * s_inf))⁻¹]` with `yOneBaseJLoc O M'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section InfChartCuspLoc

variable (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

/-- Polynomial evaluation `O[X] →+* projectiveLineNormalization.infinityChart O (xOneGenCoord ...)`. -/
def polyInvToInfChartGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    O[X] →+* projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') :=
  Polynomial.eval₂RingHom (algebraMap O _)
    ((xOneGenCoord O hM'4 hM')⁻¹.integralClosureAdjoinGen O)

/-- The infinity parameter `s_inf = (j - 1728)⁻¹` in `infinityChart O (xOneGenCoord O hM'4 hM')`. -/
def sInfGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') :=
  (xOneGenCoord O hM'4 hM')⁻¹.integralClosureAdjoinGen O

lemma polyInvToInfChartGen_X (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    polyInvToInfChartGen O hM'4 hM' X = sInfGen O hM'4 hM' := by
  simp [polyInvToInfChartGen, sInfGen]

lemma polyInvToInfChartGen_comp_C (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) (r : O) :
    polyInvToInfChartGen O hM'4 hM' (C r) = algebraMap O _ r := by
  simp [polyInvToInfChartGen]

lemma polyInvToInfChartGen_val (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) (p : O[X]) :
    (polyInvToInfChartGen O hM'4 hM' p).val = polyInvToXOneFieldGen O hM'4 hM' p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Subalgebra.coe_add, hp, hq]
  | monomial n a =>
    change (Polynomial.eval₂ (algebraMap O _)
      ((xOneGenCoord O hM'4 hM')⁻¹.integralClosureAdjoinGen O) (monomial n a)).val =
      polyInvToXOneFieldGen O hM'4 hM' (monomial n a)
    rw [Polynomial.eval₂_monomial, polyInvToXOneFieldGen, Polynomial.aeval_monomial]
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Units.coe_integralClosureAdjoinGen]
    rfl

variable [IsDiscreteValuationRing O]

lemma polyInvToInfChartGen_finite (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    (polyInvToInfChartGen O hM'4 hM').Finite := by
  let A_inf := Algebra.adjoin O {((((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M'))}
  let toA : O[X] →+* A_inf := (adjoinCoordInvGenEquivPoly O hM'4 hM').symm.toRingHom
  have hfin_A : toA.Finite :=
    RingHom.Finite.of_surjective _ (adjoinCoordInvGenEquivPoly O hM'4 hM').symm.surjective
  have hfin_inf : (algebraMap A_inf (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))).Finite :=
    RingHom.finite_algebraMap.mpr (finite_xOneGenInfinityChart O hM'4 hM')
  have hcomp : (algebraMap A_inf (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))).comp toA =
      polyInvToInfChartGen O hM'4 hM' := by
    apply Polynomial.ringHom_ext
    · intro r
      apply Subtype.ext
      rw [RingHom.comp_apply, polyInvToInfChartGen_val]
      change ((algebraMap A_inf (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
        ((adjoinCoordInvGenEquivPoly O hM'4 hM').symm (C r)) :
          projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) : xOneField O M') =
        polyInvToXOneFieldGen O hM'4 hM' (C r)
      have hc : (adjoinCoordInvGenEquivPoly O hM'4 hM').symm (C r) = algebraMap O A_inf r :=
        AlgEquiv.commutes _ r
      rw [hc, ← IsScalarTower.algebraMap_apply O A_inf
        (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))]
      simp [polyInvToXOneFieldGen]
    · apply Subtype.ext
      rw [RingHom.comp_apply, polyInvToInfChartGen_val]
      change (((adjoinCoordInvGenEquivPoly O hM'4 hM').symm X : A_inf) : xOneField O M') =
        polyInvToXOneFieldGen O hM'4 hM' X
      rfl
  rw [← hcomp]
  exact hfin_inf.comp hfin_A

/-- Cusp affine open `infChartGen[(1 + 1728 * sInfGen)⁻¹]` around `s_inf = 0` (`j⁻¹ = 0`). -/
abbrev infChartGenCuspLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) : Type :=
  Localization.Away (1 + 1728 * sInfGen O hM'4 hM')

omit [IsDiscreteValuationRing O] in
lemma isUnit_polyInvToCuspLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsUnit (((algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLoc O hM'4 hM')).comp (polyInvToInfChartGen O hM'4 hM'))
        (1 + 1728 * X : O[X])) := by
  let φ : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') →+*
      infChartGenCuspLoc O hM'4 hM' := algebraMap _ _
  have hs_eq : (φ.comp (polyInvToInfChartGen O hM'4 hM')) (1 + 1728 * X : O[X]) =
      φ (1 + 1728 * sInfGen O hM'4 hM') := by
    rw [RingHom.comp_apply, map_add, map_one, map_mul, map_ofNat, polyInvToInfChartGen_X,
      φ.map_add, φ.map_one, φ.map_mul, map_ofNat]
  rw [hs_eq]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- `cuspBaseJ O →ₐ[O] infChartGenCuspLoc O hM'4 hM'` sending `X ↦ sInfGen`. -/
def cuspBaseJToInfChartGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    cuspBaseJ O →ₐ[O] infChartGenCuspLoc O hM'4 hM' :=
  { toRingHom := IsLocalization.Away.lift (1 + 1728 * X : O[X]) (isUnit_polyInvToCuspLoc O hM'4 hM')
    commutes' := fun r ↦ by
      change IsLocalization.Away.lift (1 + 1728 * X : O[X]) (isUnit_polyInvToCuspLoc O hM'4 hM')
        (algebraMap O (cuspBaseJ O) r) = algebraMap O (infChartGenCuspLoc O hM'4 hM') r
      have halg : algebraMap O (cuspBaseJ O) r =
          algebraMap (O[X]) (cuspBaseJ O) (C r) := rfl
      rw [halg, IsLocalization.Away.lift_eq, RingHom.comp_apply, polyInvToInfChartGen_comp_C,
        ← IsScalarTower.algebraMap_apply O _ (infChartGenCuspLoc O hM'4 hM')] }

omit [IsDiscreteValuationRing O] in
lemma cuspBaseJToInfChartGen_param (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    cuspBaseJToInfChartGen O hM'4 hM' (cuspParamJ O) =
      algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
        (infChartGenCuspLoc O hM'4 hM') (sInfGen O hM'4 hM') := by
  dsimp only [cuspBaseJToInfChartGen, cuspParamJ]
  change IsLocalization.Away.lift (1 + 1728 * X : O[X]) (isUnit_polyInvToCuspLoc O hM'4 hM')
    (algebraMap (O[X]) (cuspBaseJ O) X) = _
  rw [IsLocalization.Away.lift_eq, RingHom.comp_apply, polyInvToInfChartGen_X]

/-- Punctured cusp neighborhood `infChartGen[(s_inf * (1 + 1728 * s_inf))⁻¹]`. -/
abbrev infChartGenCuspLocAway (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) : Type :=
  Localization.Away (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))

private lemma finiteChartGenEquivYOneBase_symm_val (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (b : yOneBaseRing O M') :
    (((finiteChartGenEquivYOneBase O hM'4 hM').symm b :
      projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) : xOneField O M') =
      algebraMap (yOneBaseRing O M') (xOneField O M') b := by
  dsimp only [finiteChartGenEquivYOneBase]
  rfl

lemma isUnit_finiteChartToYOneBaseJLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    IsUnit (((IsScalarTower.toAlgHom O (yOneBaseRing O M') (yOneBaseJLoc O M')).comp
        (finiteChartGenEquivYOneBase O hM'4 hM').toAlgHom).toRingHom
      ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have heFin_u : finiteChartGenEquivYOneBase O hM'4 hM'
      ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O) = jUniv O M' - 1728 := by
    apply (finiteChartGenEquivYOneBase O hM'4 hM').symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply Subtype.ext
    rw [Units.coe_integralClosureAdjoinGen, finiteChartGenEquivYOneBase_symm_val]
    rfl
  change IsUnit (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')
    (finiteChartGenEquivYOneBase O hM'4 hM' ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)))
  rw [heFin_u, map_sub, map_ofNat]
  exact (IsUnit.mul_iff.mp (yOneBaseJLoc_isUnit O M')).2

def overlapToYOneBaseJLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    projectiveLineNormalization.overlapChart O (xOneGenCoord O hM'4 hM') →ₐ[O] yOneBaseJLoc O M' :=
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let u := xOneGenCoord O hM'4 hM'
  let toOv := projectiveLineNormalization.finiteChartRestriction O u
  let _ : Algebra (projectiveLineNormalization.finiteChart O u)
      (projectiveLineNormalization.overlapChart O u) := toOv.toRingHom.toAlgebra
  have _ : IsLocalization.Away (u.integralClosureAdjoinGen O)
      (projectiveLineNormalization.overlapChart O u) :=
    projectiveLineNormalization.isLocalization_away_finiteChartRestriction O u
  let g₁ : projectiveLineNormalization.finiteChart O u →ₐ[O] yOneBaseJLoc O M' :=
    (IsScalarTower.toAlgHom O (yOneBaseRing O M') (yOneBaseJLoc O M')).comp
      (finiteChartGenEquivYOneBase O hM'4 hM').toAlgHom
  { toRingHom := IsLocalization.Away.lift (u.integralClosureAdjoinGen O)
      (isUnit_finiteChartToYOneBaseJLoc O hM'4 hM')
    commutes' := fun r ↦ by
      change IsLocalization.Away.lift (u.integralClosureAdjoinGen O)
        (isUnit_finiteChartToYOneBaseJLoc O hM'4 hM') (algebraMap O _ r) =
        algebraMap O (yOneBaseJLoc O M') r
      have halg : algebraMap O (projectiveLineNormalization.overlapChart O u) r =
          algebraMap (projectiveLineNormalization.finiteChart O u)
            (projectiveLineNormalization.overlapChart O u) (algebraMap O _ r) :=
        (toOv.commutes r).symm
      rw [halg, IsLocalization.Away.lift_eq]
      exact g₁.commutes r }

lemma overlapToYOneBaseJLoc_fin (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (x : projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    overlapToYOneBaseJLoc O hM'4 hM'
        (projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM') x) =
      algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (finiteChartGenEquivYOneBase O hM'4 hM' x) := by
  dsimp only [overlapToYOneBaseJLoc]
  let u := xOneGenCoord O hM'4 hM'
  let _ : Algebra (projectiveLineNormalization.finiteChart O u)
      (projectiveLineNormalization.overlapChart O u) :=
    (projectiveLineNormalization.finiteChartRestriction O u).toRingHom.toAlgebra
  have _ : IsLocalization.Away (u.integralClosureAdjoinGen O)
      (projectiveLineNormalization.overlapChart O u) :=
    projectiveLineNormalization.isLocalization_away_finiteChartRestriction O u
  change IsLocalization.Away.lift (u.integralClosureAdjoinGen O)
    (isUnit_finiteChartToYOneBaseJLoc O hM'4 hM')
    (algebraMap (projectiveLineNormalization.finiteChart O u)
      (projectiveLineNormalization.overlapChart O u) x) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

omit [IsDiscreteValuationRing O] in
lemma isUnit_sInfGen_cuspAway (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsUnit ((IsScalarTower.toAlgHom O
      (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLocAway O hM'4 hM')).toRingHom (sInfGen O hM'4 hM')) := by
  have hprod : IsUnit (algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLocAway O hM'4 hM') (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul] at hprod
  exact (IsUnit.mul_iff.mp hprod).1

def overlapToInfChartCuspAway (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.overlapChart O (xOneGenCoord O hM'4 hM') →ₐ[O]
      infChartGenCuspLocAway O hM'4 hM' :=
  let u := xOneGenCoord O hM'4 hM'
  let infC := projectiveLineNormalization.infinityChart O u
  let toOv := projectiveLineNormalization.infinityChartRestriction O u
  let _ : Algebra infC (projectiveLineNormalization.overlapChart O u) := toOv.toRingHom.toAlgebra
  have _ : IsLocalization.Away (sInfGen O hM'4 hM')
      (projectiveLineNormalization.overlapChart O u) :=
    projectiveLineNormalization.isLocalization_away_infinityChartRestriction O u
  let g_inf : infC →ₐ[O] infChartGenCuspLocAway O hM'4 hM' :=
    IsScalarTower.toAlgHom O infC (infChartGenCuspLocAway O hM'4 hM')
  { toRingHom := IsLocalization.Away.lift (sInfGen O hM'4 hM')
      (isUnit_sInfGen_cuspAway O hM'4 hM')
    commutes' := fun r ↦ by
      change IsLocalization.Away.lift (sInfGen O hM'4 hM')
        (isUnit_sInfGen_cuspAway O hM'4 hM') (algebraMap O _ r) = _
      have halg : algebraMap O (projectiveLineNormalization.overlapChart O u) r =
          algebraMap infC (projectiveLineNormalization.overlapChart O u) (algebraMap O infC r) :=
        (toOv.commutes r).symm
      rw [halg, IsLocalization.Away.lift_eq]
      exact g_inf.commutes r }

omit [IsDiscreteValuationRing O] in
lemma overlapToInfChartCuspAway_inf (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (x : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :
    overlapToInfChartCuspAway O hM'4 hM'
        (projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM') x) =
      algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
        (infChartGenCuspLocAway O hM'4 hM') x := by
  dsimp only [overlapToInfChartCuspAway]
  let u := xOneGenCoord O hM'4 hM'
  let _ : Algebra (projectiveLineNormalization.infinityChart O u)
      (projectiveLineNormalization.overlapChart O u) :=
    (projectiveLineNormalization.infinityChartRestriction O u).toRingHom.toAlgebra
  have _ : IsLocalization.Away (sInfGen O hM'4 hM')
      (projectiveLineNormalization.overlapChart O u) :=
    projectiveLineNormalization.isLocalization_away_infinityChartRestriction O u
  change IsLocalization.Away.lift (sInfGen O hM'4 hM')
    (isUnit_sInfGen_cuspAway O hM'4 hM')
    (algebraMap (projectiveLineNormalization.infinityChart O u)
      (projectiveLineNormalization.overlapChart O u) x) = _
  rw [IsLocalization.Away.lift_eq]
  rfl

end InfChartCuspLoc

end Lib.HilbertModularForms.Geometry.Classical.X1
