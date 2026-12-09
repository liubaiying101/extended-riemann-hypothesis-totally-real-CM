module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCuspChart
import Mathlib.Tactic.Lemma

/-!
# Equivalence on Punctured Cusp Neighborhood

Identifies `infChartGenCuspLocAway O hM'4 hM'` with `yOneBaseJLoc O M'` as `O`-algebras.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section InfChartCuspLocEquiv

variable (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')] [IsDiscreteValuationRing O]

private lemma ringHom_one_add_1728 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (s : R) :
    f (1 + 1728 * s) = 1 + 1728 * f s := by
  simp only [map_add, map_one, map_mul, map_ofNat]

def infGenToY (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') →ₐ[O]
      yOneBaseJLoc O M' :=
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  (overlapToYOneBaseJLoc O hM'4 hM').comp
    (projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM'))

lemma infGenToY_s_mul (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    infGenToY O hM'4 hM' (sInfGen O hM'4 hM') *
      algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' - 1728) = 1 := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have heFin_u : finiteChartGenEquivYOneBase O hM'4 hM'
      ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O) = jUniv O M' - 1728 := by
    apply (finiteChartGenEquivYOneBase O hM'4 hM').symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply Subtype.ext; rw [Units.coe_integralClosureAdjoinGen]; rfl
  calc infGenToY O hM'4 hM' (sInfGen O hM'4 hM') *
        algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' - 1728)
      = infGenToY O hM'4 hM' (sInfGen O hM'4 hM') *
          algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')
            (finiteChartGenEquivYOneBase O hM'4 hM'
              ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)) := by rw [heFin_u]
    _ = infGenToY O hM'4 hM' (sInfGen O hM'4 hM') *
          overlapToYOneBaseJLoc O hM'4 hM'
            (projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')
              ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)) := by
          rw [overlapToYOneBaseJLoc_fin O hM'4 hM']
    _ = overlapToYOneBaseJLoc O hM'4 hM'
          (projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM')
            (sInfGen O hM'4 hM') *
          projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')
            ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O)) :=
          (map_mul (overlapToYOneBaseJLoc O hM'4 hM') _ _).symm
    _ = 1 := by
          have hu_inv : projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM')
                (sInfGen O hM'4 hM') *
              projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')
                ((xOneGenCoord O hM'4 hM').integralClosureAdjoinGen O) = 1 := by
            apply Subtype.ext
            rw [Subalgebra.coe_mul, Subalgebra.coe_one,
              projectiveLineNormalization.coe_infinityChartRestriction,
              projectiveLineNormalization.coe_finiteChartRestriction]
            dsimp only [sInfGen]
            rw [Units.coe_integralClosureAdjoinGen, Units.coe_integralClosureAdjoinGen, Units.inv_mul]
          rw [hu_inv, map_one (overlapToYOneBaseJLoc O hM'4 hM')]

lemma infGenToY_1728_unit (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    IsUnit (infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM')) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have heq : infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM') *
      algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' - 1728) =
      algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M') := by
    let ψ : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') →ₐ[O]
        yOneBaseJLoc O M' := infGenToY O hM'4 hM'
    change ψ (1 + 1728 * sInfGen O hM'4 hM') *
        algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' - 1728) = _
    rw [show ψ (1 + 1728 * sInfGen O hM'4 hM') = 1 + 1728 * ψ (sInfGen O hM'4 hM') from
        ringHom_one_add_1728 ψ.toRingHom (sInfGen O hM'4 hM'),
      add_mul, one_mul, mul_assoc, infGenToY_s_mul O hM'4 hM', mul_one,
      map_sub (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')), map_ofNat]
    ring
  have hj_u : IsUnit (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M')) :=
    (IsUnit.mul_iff.mp (yOneBaseJLoc_isUnit O M')).1
  rw [← heq] at hj_u
  exact (IsUnit.mul_iff.mp hj_u).1

lemma infGenToY_prod_unit (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    IsUnit (infGenToY O hM'4 hM' (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  rw [map_mul (infGenToY O hM'4 hM')]
  exact (IsUnit.of_mul_eq_one _ (infGenToY_s_mul O hM'4 hM')).mul (infGenToY_1728_unit O hM'4 hM')

def cuspAwayFwd (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    infChartGenCuspLocAway O hM'4 hM' →ₐ[O] yOneBaseJLoc O M' :=
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  IsLocalization.Away.liftAlgHom (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))
    (infGenToY_prod_unit O hM'4 hM')

lemma cuspAwayFwd_inf (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (x : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    cuspAwayFwd O hM'4 hM' (algebraMap _ _ x) = infGenToY O hM'4 hM' x := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  dsimp only [cuspAwayFwd]
  rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl

def yToInfGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    yOneBaseRing O M' →ₐ[O] infChartGenCuspLocAway O hM'4 hM' :=
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  (overlapToInfChartCuspAway O hM'4 hM').comp
    ((projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')).comp
      (finiteChartGenEquivYOneBase O hM'4 hM').symm.toAlgHom)

omit [IsDiscreteValuationRing O] in
private lemma isUnit_1728_away (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsUnit (1 + 1728 * algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLocAway O hM'4 hM') (sInfGen O hM'4 hM')) := by
  have hprod : IsUnit (algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
      (infChartGenCuspLocAway O hM'4 hM') (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))) :=
    IsLocalization.Away.algebraMap_isUnit _
  rw [map_mul, ringHom_one_add_1728 _ (sInfGen O hM'4 hM')] at hprod
  exact (IsUnit.mul_iff.mp hprod).2

lemma yToInfGen_prod_unit (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    IsUnit (yToInfGen O hM'4 hM' (jUniv O M' * (jUniv O M' - 1728))) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let ovToInf := overlapToInfChartCuspAway O hM'4 hM'
  let yInf : yOneBaseRing O M' →ₐ[O] infChartGenCuspLocAway O hM'4 hM' := yToInfGen O hM'4 hM'
  let s_away := algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
    (infChartGenCuspLocAway O hM'4 hM') (sInfGen O hM'4 hM')
  have hy_sub_mul : yInf (jUniv O M' - 1728) * s_away = 1 := by
    change ovToInf (projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')
        ((finiteChartGenEquivYOneBase O hM'4 hM').symm (jUniv O M' - 1728))) * s_away = 1
    rw [show s_away = ovToInf (projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM')
        (sInfGen O hM'4 hM')) from (overlapToInfChartCuspAway_inf O hM'4 hM' (sInfGen O hM'4 hM')).symm]
    have h1 : projectiveLineNormalization.finiteChartRestriction O (xOneGenCoord O hM'4 hM')
          ((finiteChartGenEquivYOneBase O hM'4 hM').symm (jUniv O M' - 1728)) *
        projectiveLineNormalization.infinityChartRestriction O (xOneGenCoord O hM'4 hM')
          (sInfGen O hM'4 hM') = 1 := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, Subalgebra.coe_one,
        projectiveLineNormalization.coe_finiteChartRestriction,
        projectiveLineNormalization.coe_infinityChartRestriction]
      have hl : (((finiteChartGenEquivYOneBase O hM'4 hM').symm (jUniv O M' - 1728) :
          projectiveLineNormalization.finiteChart O (xOneGenCoord O hM'4 hM')) : xOneField O M') =
          (xOneGenCoord O hM'4 hM' : xOneField O M') := rfl
      dsimp only [sInfGen]
      rw [hl, Units.coe_integralClosureAdjoinGen]; exact Units.mul_inv (xOneGenCoord O hM'4 hM')
    rw [← map_mul ovToInf, h1, map_one ovToInf]
  have hy_sub_u : IsUnit (yInf (jUniv O M' - 1728)) :=
    ⟨⟨_, _, hy_sub_mul, by rw [mul_comm, hy_sub_mul]⟩, rfl⟩
  have hu_1728 : IsUnit (1 + 1728 * s_away) := isUnit_1728_away O hM'4 hM'
  have hj_eq : yInf (jUniv O M') = yInf (jUniv O M' - 1728) * (1 + 1728 * s_away) := by
    have h1728 : yInf (1728 : yOneBaseRing O M') = 1728 := map_ofNat yInf 1728
    have hadd : yInf (jUniv O M' - 1728) + 1728 = yInf (jUniv O M') := by
      rw [← h1728, ← map_add yInf, sub_add_cancel]
    calc yInf (jUniv O M')
        = yInf (jUniv O M' - 1728) + 1728 := hadd.symm
      _ = yInf (jUniv O M' - 1728) + 1728 * (yInf (jUniv O M' - 1728) * s_away) := by
            rw [hy_sub_mul, mul_one]
      _ = yInf (jUniv O M' - 1728) * 1 + yInf (jUniv O M' - 1728) * (1728 * s_away) := by
            rw [mul_one, mul_left_comm]
      _ = yInf (jUniv O M' - 1728) * (1 + 1728 * s_away) := (mul_add _ _ _).symm
  change IsUnit (yInf (jUniv O M' * (jUniv O M' - 1728)))
  rw [map_mul yInf, hj_eq]
  exact (hy_sub_u.mul hu_1728).mul hy_sub_u

/-- `O`-algebra isomorphism between `infChartGenCuspLocAway` and `yOneBaseJLoc O M'`. -/
def infChartGenCuspLocAwayEquivYOneBaseJLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    infChartGenCuspLocAway O hM'4 hM' ≃ₐ[O] yOneBaseJLoc O M' := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let u := xOneGenCoord O hM'4 hM'
  let eFin := finiteChartGenEquivYOneBase O hM'4 hM'
  let fwd := cuspAwayFwd O hM'4 hM'
  let bwd : yOneBaseJLoc O M' →ₐ[O] infChartGenCuspLocAway O hM'4 hM' :=
    IsLocalization.Away.liftAlgHom (jUniv O M' * (jUniv O M' - 1728))
      (yToInfGen_prod_unit O hM'4 hM')
  have hbwd_a : ∀ a : yOneBaseRing O M', bwd (algebraMap _ _ a) = yToInfGen O hM'4 hM' a := fun a ↦ by
    dsimp only [bwd]; rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]; rfl
  have hbwd_ov : bwd.comp (overlapToYOneBaseJLoc O hM'4 hM') = overlapToInfChartCuspAway O hM'4 hM' := by
    let _ : Algebra (projectiveLineNormalization.finiteChart O u)
        (projectiveLineNormalization.overlapChart O u) :=
      (projectiveLineNormalization.finiteChartRestriction O u).toRingHom.toAlgebra
    have _ : IsLocalization.Away (u.integralClosureAdjoinGen O)
        (projectiveLineNormalization.overlapChart O u) :=
      projectiveLineNormalization.isLocalization_away_finiteChartRestriction O u
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (u.integralClosureAdjoinGen O)) ?_
    ext x
    change bwd (overlapToYOneBaseJLoc O hM'4 hM' (projectiveLineNormalization.finiteChartRestriction O u x)) =
      overlapToInfChartCuspAway O hM'4 hM' (projectiveLineNormalization.finiteChartRestriction O u x)
    rw [overlapToYOneBaseJLoc_fin, hbwd_a]
    change overlapToInfChartCuspAway O hM'4 hM'
      (projectiveLineNormalization.finiteChartRestriction O u (eFin.symm (eFin x))) = _
    rw [eFin.symm_apply_apply]
  have hfwd_ov : fwd.comp (overlapToInfChartCuspAway O hM'4 hM') = overlapToYOneBaseJLoc O hM'4 hM' := by
    let _ : Algebra (projectiveLineNormalization.infinityChart O u)
        (projectiveLineNormalization.overlapChart O u) :=
      (projectiveLineNormalization.infinityChartRestriction O u).toRingHom.toAlgebra
    have _ : IsLocalization.Away (sInfGen O hM'4 hM')
        (projectiveLineNormalization.overlapChart O u) :=
      projectiveLineNormalization.isLocalization_away_infinityChartRestriction O u
    apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (sInfGen O hM'4 hM')) ?_
    ext x
    change fwd (overlapToInfChartCuspAway O hM'4 hM'
        (projectiveLineNormalization.infinityChartRestriction O u x)) =
      overlapToYOneBaseJLoc O hM'4 hM' (projectiveLineNormalization.infinityChartRestriction O u x)
    rw [overlapToInfChartCuspAway_inf, cuspAwayFwd_inf]; rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (jUniv O M' * (jUniv O M' - 1728))) ?_
    ext a
    change fwd (bwd (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') a)) =
      algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') a
    rw [hbwd_a]
    change (fwd.comp (overlapToInfChartCuspAway O hM'4 hM'))
      (projectiveLineNormalization.finiteChartRestriction O u (eFin.symm a)) = _
    rw [hfwd_ov, overlapToYOneBaseJLoc_fin]
    change algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (eFin (eFin.symm a)) = _
    rw [eFin.apply_symm_apply]
  · apply AlgHom.toRingHom_injective
    refine IsLocalization.ringHom_ext (Submonoid.powers (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM'))) ?_
    ext x
    change bwd (fwd (algebraMap _ _ x)) = _
    rw [cuspAwayFwd_inf]
    change (bwd.comp (overlapToYOneBaseJLoc O hM'4 hM'))
      (projectiveLineNormalization.infinityChartRestriction O u x) = _
    rw [hbwd_ov, overlapToInfChartCuspAway_inf]; rfl

end InfChartCuspLocEquiv

end Lib.HilbertModularForms.Geometry.Classical.X1
