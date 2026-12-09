module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenCuspChartEquiv
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothAlg
import Mathlib.Tactic.Lemma

/-!
# Fraction Field and Integral Closure for `yOneBaseJLoc` and `infChartGenCuspLoc`

Proves `jUniv_ne_zero`, `isDomain_yOneBaseJLoc`, and `isFractionRing_yOneBaseJLoc`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsLocalRing Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section FracYOneBaseJLoc

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M']

lemma jUniv_ne_zero (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) : jUniv O M' ≠ 0 := by
  have _ : IsDomain (yOneBaseRing O M') := isDomain_yOneBaseRing_unit O hM'4 hM'
  intro h0
  have hinj := polyToXOneFieldGen_injective O hM'4 hM'
  have heq : polyToXOneFieldGen O hM'4 hM' (Polynomial.X + 1728) = 0 := by
    simp only [polyToXOneFieldGen, map_add, Polynomial.aeval_X, map_ofNat, xOneGenCoord_val,
      h0, zero_sub, map_neg, neg_add_cancel]
  have hp : (Polynomial.X + 1728 : O[X]) = 0 := hinj (heq.trans (map_zero _).symm)
  have h1 := congrArg (fun p : O[X] ↦ p.coeff 1) hp
  simp at h1

lemma jUniv_mul_sub_ne_zero (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    jUniv O M' * (jUniv O M' - 1728) ≠ 0 := by
  have _ : IsDomain (yOneBaseRing O M') := isDomain_yOneBaseRing_unit O hM'4 hM'
  exact mul_ne_zero (jUniv_ne_zero O hM'4 hM') (jUniv_sub_1728_ne_zero O hM'4 hM')

lemma isDomain_yOneBaseJLoc (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsDomain (yOneBaseJLoc O M') := by
  have _ : IsDomain (yOneBaseRing O M') := isDomain_yOneBaseRing_unit O hM'4 hM'
  exact IsLocalization.isDomain_localization
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero (jUniv_mul_sub_ne_zero O hM'4 hM')))

lemma isFractionRing_yOneBaseJLoc [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let _ : Algebra (yOneBaseJLoc O M') (xOneField O M') :=
      (IsLocalization.Away.lift (jUniv O M' * (jUniv O M' - 1728)) (IsUnit.mk0
        (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)))
        ((map_ne_zero_iff _ (IsFractionRing.injective (yOneBaseRing O M') (xOneField O M'))).mpr
          (jUniv_mul_sub_ne_zero O hM'4 hM')))).toAlgebra
    IsFractionRing (yOneBaseJLoc O M') (xOneField O M') := by
  have hu : IsUnit (algebraMap (yOneBaseRing O M') (xOneField O M')
      (jUniv O M' * (jUniv O M' - 1728))) :=
    IsUnit.mk0 _ ((map_ne_zero_iff _ (IsFractionRing.injective (yOneBaseRing O M')
      (xOneField O M'))).mpr (jUniv_mul_sub_ne_zero O hM'4 hM'))
  let _ : Algebra (yOneBaseJLoc O M') (xOneField O M') :=
    (IsLocalization.Away.lift (jUniv O M' * (jUniv O M' - 1728)) hu).toAlgebra
  have _ : IsScalarTower (yOneBaseRing O M') (yOneBaseJLoc O M') (xOneField O M') :=
    IsScalarTower.of_algebraMap_eq fun y ↦ (IsLocalization.Away.lift_eq _ hu y).symm
  have _ : IsDomain (yOneBaseJLoc O M') := isDomain_yOneBaseJLoc O hM'4 hM'
  have hcompat : ∀ y : yOneBaseRing O M',
      algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') y) =
      algebraMap (yOneBaseRing O M') (xOneField O M') y := fun y ↦
    IsLocalization.Away.lift_eq _ hu y
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, hx⟩
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ mem_nonZeroDivisors_iff_ne_zero.mp hx ?_
    obtain ⟨k, y, hy⟩ := IsLocalization.Away.surj (jUniv O M' * (jUniv O M' - 1728)) x
    have hy0 : algebraMap (yOneBaseRing O M') (xOneField O M') y = 0 := by
      rw [← hcompat y, ← hy, map_mul, h0, zero_mul]
    have hy' : y = 0 := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
      (hy0.trans (map_zero _).symm)
    rw [hy', map_zero] at hy
    have hpow_ne : (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')
        (jUniv O M' * (jUniv O M' - 1728))) ^ k ≠ 0 :=
      (IsLocalization.Away.algebraMap_isUnit (S := yOneBaseJLoc O M')
        (jUniv O M' * (jUniv O M' - 1728)) |>.pow k).ne_zero
    exact mul_eq_zero.mp hy |>.resolve_right hpow_ne
  · intro z
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := yOneBaseRing O M') z
    have hbK : algebraMap (yOneBaseRing O M') (xOneField O M') b ≠ 0 := fun h0 ↦
      mem_nonZeroDivisors_iff_ne_zero.mp hb (IsFractionRing.injective (yOneBaseRing O M')
        (xOneField O M') (h0.trans (map_zero _).symm))
    refine ⟨⟨algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') a,
      ⟨algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') b,
        mem_nonZeroDivisors_of_ne_zero fun h0 ↦ hbK (by rw [← hcompat b, h0, map_zero])⟩⟩, ?_⟩
    change (algebraMap (yOneBaseRing O M') (xOneField O M') a /
        algebraMap (yOneBaseRing O M') (xOneField O M') b) *
      algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') b) =
      algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') a)
    rw [hcompat a, hcompat b, div_mul_cancel₀ _ hbK]
  · intro x y hxy
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    obtain ⟨k₁, y₁, hy₁⟩ := IsLocalization.Away.surj (jUniv O M' * (jUniv O M' - 1728)) x
    obtain ⟨k₂, y₂, hy₂⟩ := IsLocalization.Away.surj (jUniv O M' * (jUniv O M' - 1728)) y
    have hx1 : algebraMap (yOneBaseJLoc O M') (xOneField O M') x *
        algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)) ^ k₁ =
        algebraMap (yOneBaseRing O M') (xOneField O M') y₁ := by
      rw [← hcompat (jUniv O M' * (jUniv O M' - 1728)), ← map_pow, ← map_mul, hy₁, hcompat]
    have hy1 : algebraMap (yOneBaseJLoc O M') (xOneField O M') y *
        algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)) ^ k₂ =
        algebraMap (yOneBaseRing O M') (xOneField O M') y₂ := by
      rw [← hcompat (jUniv O M' * (jUniv O M' - 1728)), ← map_pow, ← map_mul, hy₂, hcompat]
    have hpow1 : algebraMap (yOneBaseRing O M') (xOneField O M')
          (y₁ * (jUniv O M' * (jUniv O M' - 1728)) ^ k₂) =
        algebraMap (yOneBaseRing O M') (xOneField O M')
          (y₂ * (jUniv O M' * (jUniv O M' - 1728)) ^ k₁) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← hx1, ← hy1, hxy, mul_assoc, mul_comm (_ ^ k₁),
        ← mul_assoc]
    have heq := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') hpow1
    have h_alg := congrArg (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M')) heq
    rw [map_mul, map_mul, map_pow, map_pow, ← hy₁, ← hy₂] at h_alg
    have hu₁ := (IsLocalization.Away.algebraMap_isUnit (S := yOneBaseJLoc O M')
      (jUniv O M' * (jUniv O M' - 1728))).pow k₁
    have hu₂ := (IsLocalization.Away.algebraMap_isUnit (S := yOneBaseJLoc O M')
      (jUniv O M' * (jUniv O M' - 1728))).pow k₂
    refine hu₁.mul_right_cancel (hu₂.mul_right_cancel ?_)
    calc (x * (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₁) *
          (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₂
        = (y * (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₂) *
          (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₁ := h_alg
      _ = (y * (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₁) *
          (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') (jUniv O M' * (jUniv O M' - 1728))) ^ k₂ := by
          rw [mul_assoc, mul_comm (_ ^ k₂), ← mul_assoc]

omit [IsDiscreteValuationRing O] in
/-- Canonical ring homomorphism `infChartGenCuspLoc O hM'4 hM' →+* yOneBaseJLoc O M'`. -/
def infChartGenCuspToY [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    infChartGenCuspLoc O hM'4 hM' →+* yOneBaseJLoc O M' :=
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  IsLocalization.Away.lift (1 + 1728 * sInfGen O hM'4 hM') (infGenToY_1728_unit O hM'4 hM')

lemma infChartGenCuspToY_inf [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (d : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    infChartGenCuspToY O hM'4 hM' (algebraMap _ _ d) = infGenToY O hM'4 hM' d := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  dsimp only [infChartGenCuspToY]
  exact IsLocalization.Away.lift_eq (1 + 1728 * sInfGen O hM'4 hM') (infGenToY_1728_unit O hM'4 hM') d

lemma infChartGenCuspToY_comp_cuspBaseJ_param [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsUnit ((infChartGenCuspToY O hM'4 hM').comp (cuspBaseJToInfChartGen O hM'4 hM').toRingHom
      (cuspParamJ O)) := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  change IsUnit (infChartGenCuspToY O hM'4 hM' ((cuspBaseJToInfChartGen O hM'4 hM') (cuspParamJ O)))
  rw [cuspBaseJToInfChartGen_param O hM'4 hM', infChartGenCuspToY_inf O hM'4 hM']
  exact IsUnit.of_mul_eq_one _ (infGenToY_s_mul O hM'4 hM')

/-- `yOneBaseJLoc O M'` is finite as a module over `Localization.Away (cuspParamJ O)`. -/
lemma module_finite_yOneBaseJLoc [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let toRfY : Localization.Away (cuspParamJ O) →+* yOneBaseJLoc O M' :=
      IsLocalization.Away.lift (cuspParamJ O) (infChartGenCuspToY_comp_cuspBaseJ_param O hM'4 hM')
    let _ : Algebra (Localization.Away (cuspParamJ O)) (yOneBaseJLoc O M') := toRfY.toAlgebra
    Module.Finite (Localization.Away (cuspParamJ O)) (yOneBaseJLoc O M') := by
  classical
  intro toRfY instAlgRfY
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let R := cuspBaseJ O
  let Rf := Localization.Away (cuspParamJ O)
  let B := infChartGenCuspLoc O hM'4 hM'
  let Y := yOneBaseJLoc O M'
  let D := projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')
  let A := infChartGenCuspLocAway O hM'4 hM'
  let _ : Algebra R B := (cuspBaseJToInfChartGen O hM'4 hM').toRingHom.toAlgebra
  have hfin_RB : Module.Finite R B := module_finite_infChartGenCuspLoc O hM'4 hM'
  obtain ⟨s, hs⟩ := hfin_RB.fg_top
  let toBY : B →+* Y := infChartGenCuspToY O hM'4 hM'
  refine ⟨⟨s.image toBY, eq_top_iff.mpr fun y _ ↦ ?_⟩⟩
  let eAY := infChartGenCuspLocAwayEquivYOneBaseJLoc O hM'4 hM'
  let a : A := eAY.symm y
  have ha_eq : eAY a = y := eAY.apply_symm_apply y
  obtain ⟨k, d, hd⟩ := IsLocalization.Away.surj (sInfGen O hM'4 hM' * (1 + 1728 * sInfGen O hM'4 hM')) a
  have hd_mul : y * (infGenToY O hM'4 hM' (sInfGen O hM'4 hM') *
      infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM')) ^ k =
      infGenToY O hM'4 hM' d := by
    have he := congrArg eAY hd
    rw [map_mul, map_pow, map_mul, ha_eq] at he
    change y * (cuspAwayFwd O hM'4 hM' (algebraMap D A (sInfGen O hM'4 hM') *
        algebraMap D A (1 + 1728 * sInfGen O hM'4 hM'))) ^ k =
      cuspAwayFwd O hM'4 hM' (algebraMap D A d) at he
    rw [map_mul (cuspAwayFwd O hM'4 hM'), cuspAwayFwd_inf, cuspAwayFwd_inf,
      cuspAwayFwd_inf] at he
    exact he
  let inv1728B : B := IsLocalization.mk' B 1
    (⟨1 + 1728 * sInfGen O hM'4 hM', Submonoid.mem_powers _⟩ :
      Submonoid.powers (1 + 1728 * sInfGen O hM'4 hM'))
  have hinv1728 : inv1728B * algebraMap D B (1 + 1728 * sInfGen O hM'4 hM') = 1 := by
    dsimp only [inv1728B]
    rw [mul_comm]
    exact (IsLocalization.mk'_spec' B (1 : D) _).trans (map_one _)
  let b : B := algebraMap D B d * inv1728B ^ k
  have htoBY_b : toBY b * (infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM')) ^ k =
      infGenToY O hM'4 hM' d := by
    dsimp only [b]
    rw [toBY.map_mul, infChartGenCuspToY_inf, mul_assoc,
      ← infChartGenCuspToY_inf O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM'),
      ← toBY.map_pow, ← toBY.map_mul, ← mul_pow, hinv1728, one_pow, toBY.map_one, mul_one]
  let invS : Rf := IsLocalization.mk' Rf 1
    (⟨cuspParamJ O, Submonoid.mem_powers _⟩ : Submonoid.powers (cuspParamJ O))
  have hinvS : invS * algebraMap R Rf (cuspParamJ O) = 1 := by
    dsimp only [invS]
    rw [mul_comm]
    exact (IsLocalization.mk'_spec' Rf (1 : R) _).trans (map_one _)
  have htoRf_S : toRfY (algebraMap R Rf (cuspParamJ O)) =
      infGenToY O hM'4 hM' (sInfGen O hM'4 hM') := by
    dsimp only [toRfY]
    rw [IsLocalization.Away.lift_eq]
    change infChartGenCuspToY O hM'4 hM' ((cuspBaseJToInfChartGen O hM'4 hM') (cuspParamJ O)) = _
    rw [cuspBaseJToInfChartGen_param O hM'4 hM', infChartGenCuspToY_inf]
  have hy_eq : y = toRfY (invS ^ k) * toBY b := by
    have hu1 : IsUnit (infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM') ^ k) :=
      (infGenToY_1728_unit O hM'4 hM').pow k
    have hu2 : IsUnit (infGenToY O hM'4 hM' (sInfGen O hM'4 hM') ^ k) :=
      (IsUnit.of_mul_eq_one _ (infGenToY_s_mul O hM'4 hM')).pow k
    refine hu1.mul_right_cancel (hu2.mul_right_cancel ?_)
    have hL : y * infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM') ^ k *
        infGenToY O hM'4 hM' (sInfGen O hM'4 hM') ^ k = infGenToY O hM'4 hM' d := by
      rw [mul_assoc, ← mul_pow, mul_comm (infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM'))]
      exact hd_mul
    have hR : toRfY (invS ^ k) * toBY b * infGenToY O hM'4 hM' (1 + 1728 * sInfGen O hM'4 hM') ^ k *
        infGenToY O hM'4 hM' (sInfGen O hM'4 hM') ^ k = infGenToY O hM'4 hM' d := by
      rw [mul_assoc (toRfY (invS ^ k)), htoBY_b, mul_right_comm, ← htoRf_S, ← toRfY.map_pow,
        ← toRfY.map_mul, ← mul_pow, hinvS, one_pow, toRfY.map_one, one_mul]
    exact hL.trans hR.symm
  have hsmul_mem : ∀ (c : Rf) {w : Y},
      w ∈ Submodule.span Rf ((s.image toBY : Finset Y) : Set Y) →
      toRfY c * w ∈ Submodule.span Rf ((s.image toBY : Finset Y) : Set Y) := by
    intro c w hw
    have hc := Submodule.smul_mem _ c hw
    rwa [@Algebra.smul_def Rf Y _ _ instAlgRfY c w] at hc
  rw [hy_eq]
  refine hsmul_mem (invS ^ k) ?_
  suffices hspan : ∀ b₀ : B, b₀ ∈ Submodule.span R (s : Set B) →
      toBY b₀ ∈ Submodule.span Rf ((s.image toBY : Finset Y) : Set Y) from
    hspan b (hs ▸ Submodule.mem_top)
  intro b₀ hb₀
  induction hb₀ using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
  | zero => rw [toBY.map_zero]; exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [toBY.map_add]; exact Submodule.add_mem _ hx hz
  | smul r x _ hx =>
      change toBY ((cuspBaseJToInfChartGen O hM'4 hM') r * x) ∈ _
      rw [toBY.map_mul, show toBY ((cuspBaseJToInfChartGen O hM'4 hM') r) =
        toRfY (algebraMap R Rf r) from by dsimp only [toRfY]; rw [IsLocalization.Away.lift_eq]; rfl]
      exact hsmul_mem (algebraMap R Rf r) hx

end FracYOneBaseJLoc

end Lib.HilbertModularForms.Geometry.Classical.X1
