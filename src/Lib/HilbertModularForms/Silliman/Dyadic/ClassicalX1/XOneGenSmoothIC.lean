module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothFrac
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.XOneGenSmoothAlg
import Mathlib.Tactic.Lemma

/-!
# Integral Closure of `cuspBaseJ O` in `yOneBaseJLoc O M'`

Proves `isIntegralClosure_infChartGenCuspLoc`: `infChartGenCuspLoc O hM'4 hM'` is the
integral closure of `cuspBaseJ O` in `yOneBaseJLoc O M'`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section SmoothIC

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
  [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M']

private lemma infGenToY_val [IsDomain (yOneBaseRing O M')] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    (d : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')) :
    let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
    let _ : Algebra (yOneBaseJLoc O M') (xOneField O M') :=
      (IsLocalization.Away.lift (jUniv O M' * (jUniv O M' - 1728)) (IsUnit.mk0
        (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)))
        ((map_ne_zero_iff _ (IsFractionRing.injective (yOneBaseRing O M') (xOneField O M'))).mpr
          (jUniv_mul_sub_ne_zero O hM'4 hM')))).toAlgebra
    algebraMap (yOneBaseJLoc O M') (xOneField O M')
      (infChartGenCuspToY O hM'4 hM' (algebraMap _ _ d)) = (d : xOneField O M') := by
  intro _ _
  rw [infChartGenCuspToY_inf O hM'4 hM' d]
  let u := xOneGenCoord O hM'4 hM'
  let _ : Algebra (projectiveLineNormalization.finiteChart O u)
      (projectiveLineNormalization.overlapChart O u) :=
    (projectiveLineNormalization.finiteChartRestriction O u).toRingHom.toAlgebra
  have _ : IsLocalization.Away (u.integralClosureAdjoinGen O)
      (projectiveLineNormalization.overlapChart O u) :=
    projectiveLineNormalization.isLocalization_away_finiteChartRestriction O u
  obtain ⟨k, f, hf⟩ := IsLocalization.Away.surj (u.integralClosureAdjoinGen O)
    (projectiveLineNormalization.infinityChartRestriction O u d)
  have hfin_eq : ∀ g : projectiveLineNormalization.finiteChart O u,
      algebraMap (projectiveLineNormalization.finiteChart O u)
        (projectiveLineNormalization.overlapChart O u) g =
      projectiveLineNormalization.finiteChartRestriction O u g := fun _ ↦ rfl
  rw [hfin_eq, hfin_eq] at hf
  have hY := congrArg (overlapToYOneBaseJLoc O hM'4 hM') hf
  rw [map_mul, map_pow, overlapToYOneBaseJLoc_fin O hM'4 hM',
    overlapToYOneBaseJLoc_fin O hM'4 hM'] at hY
  have heFin_u : finiteChartGenEquivYOneBase O hM'4 hM' (u.integralClosureAdjoinGen O) =
      jUniv O M' - 1728 := by
    apply (finiteChartGenEquivYOneBase O hM'4 hM').symm.injective
    rw [AlgEquiv.symm_apply_apply]
    apply Subtype.ext; rw [Units.coe_integralClosureAdjoinGen]; rfl
  have hK := congrArg (algebraMap (yOneBaseJLoc O M') (xOneField O M')) hY
  have h_lift : ∀ r : yOneBaseRing O M',
      algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (algebraMap (yOneBaseRing O M') (yOneBaseJLoc O M') r) =
      algebraMap (yOneBaseRing O M') (xOneField O M') r := fun r ↦
    IsLocalization.Away.lift_eq _ _ r
  rw [map_mul, map_pow, heFin_u, h_lift, h_lift] at hK
  have hf_val : algebraMap (yOneBaseRing O M') (xOneField O M')
      (finiteChartGenEquivYOneBase O hM'4 hM' f) = (f : xOneField O M') := by
    change (((finiteChartGenEquivYOneBase O hM'4 hM').symm
      (finiteChartGenEquivYOneBase O hM'4 hM' f) :
      projectiveLineNormalization.finiteChart O u) : xOneField O M') = _
    rw [AlgEquiv.symm_apply_apply]
  have hu_val : algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728) =
      (u : xOneField O M') := rfl
  rw [hf_val, hu_val] at hK
  have hOv : ((projectiveLineNormalization.infinityChartRestriction O u d *
      (projectiveLineNormalization.finiteChartRestriction O u (u.integralClosureAdjoinGen O)) ^ k :
        projectiveLineNormalization.overlapChart O u) : xOneField O M') =
      ((projectiveLineNormalization.finiteChartRestriction O u f :
        projectiveLineNormalization.overlapChart O u) : xOneField O M') :=
    congrArg Subtype.val hf
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow,
    projectiveLineNormalization.coe_infinityChartRestriction,
    projectiveLineNormalization.coe_finiteChartRestriction,
    projectiveLineNormalization.coe_finiteChartRestriction,
    Units.coe_integralClosureAdjoinGen] at hOv
  exact mul_right_cancel₀ (pow_ne_zero k u.ne_zero) (hK.trans hOv.symm)

private lemma infChartGenCuspToY_injective [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (infChartGenCuspToY O hM'4 hM') := by
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  let _ : Algebra (yOneBaseJLoc O M') (xOneField O M') :=
    (IsLocalization.Away.lift (jUniv O M' * (jUniv O M' - 1728)) (IsUnit.mk0
      (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)))
      ((map_ne_zero_iff _ (IsFractionRing.injective (yOneBaseRing O M') (xOneField O M'))).mpr
        (jUniv_mul_sub_ne_zero O hM'4 hM')))).toAlgebra
  intro b₁ b₂ hb
  obtain ⟨k₁, d₁, hd₁⟩ := IsLocalization.Away.surj (1 + 1728 * sInfGen O hM'4 hM') b₁
  obtain ⟨k₂, d₂, hd₂⟩ := IsLocalization.Away.surj (1 + 1728 * sInfGen O hM'4 hM') b₂
  have hm : infChartGenCuspToY O hM'4 hM' (b₁ * algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₁ *
        algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₂) =
      infChartGenCuspToY O hM'4 hM' (b₂ * algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₂ *
        algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₁) := by
    simp only [(infChartGenCuspToY O hM'4 hM').map_mul, hb]; ring
  rw [hd₁, hd₂, ← map_pow, ← map_mul, ← map_pow, ← map_mul] at hm
  have hmK := congrArg (algebraMap (yOneBaseJLoc O M') (xOneField O M')) hm
  rw [infGenToY_val O hM'4 hM', infGenToY_val O hM'4 hM'] at hmK
  have hd_eq : d₁ * (1 + 1728 * sInfGen O hM'4 hM') ^ k₂ =
      d₂ * (1 + 1728 * sInfGen O hM'4 hM') ^ k₁ := Subtype.ext hmK
  have hB_eq := congrArg (algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
    (infChartGenCuspLoc O hM'4 hM')) hd_eq
  rw [map_mul, map_mul, map_pow, map_pow, ← hd₁, ← hd₂] at hB_eq
  have hu₁ := (IsLocalization.Away.algebraMap_isUnit
    (S := infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM')).pow k₁
  have hu₂ := (IsLocalization.Away.algebraMap_isUnit
    (S := infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM')).pow k₂
  exact hu₁.mul_right_cancel (hu₂.mul_right_cancel (by
    calc b₁ * algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₁ *
            algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₂
        = b₂ * algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₂ *
            algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₁ := hB_eq
      _ = b₂ * algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₁ *
            algebraMap _ _ (1 + 1728 * sInfGen O hM'4 hM') ^ k₂ := by ring))

/-- `infChartGenCuspLoc O hM'4 hM'` is the integral closure of `cuspBaseJ O` in `yOneBaseJLoc O M'`. -/
lemma isIntegralClosure_infChartGenCuspLoc [IsDomain (yOneBaseRing O M')]
    (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    let toBY : infChartGenCuspLoc O hM'4 hM' →+* yOneBaseJLoc O M' := infChartGenCuspToY O hM'4 hM'
    let toRY : cuspBaseJ O →+* yOneBaseJLoc O M' :=
      toBY.comp (cuspBaseJToInfChartGen O hM'4 hM').toRingHom
    let _ : Algebra (cuspBaseJ O) (infChartGenCuspLoc O hM'4 hM') :=
      (cuspBaseJToInfChartGen O hM'4 hM').toRingHom.toAlgebra
    let _ : Algebra (cuspBaseJ O) (yOneBaseJLoc O M') := toRY.toAlgebra
    let _ : Algebra (infChartGenCuspLoc O hM'4 hM') (yOneBaseJLoc O M') := toBY.toAlgebra
    IsIntegralClosure (infChartGenCuspLoc O hM'4 hM') (cuspBaseJ O) (yOneBaseJLoc O M') := by
  intro toBY toRY instRB instRY instBY
  let _ : Algebra O (yOneBaseRing O M') := (baseToYOneRingHom O M').toAlgebra
  have _ : IsDomain (yOneBaseJLoc O M') := isDomain_yOneBaseJLoc O hM'4 hM'
  let _ : Algebra (yOneBaseJLoc O M') (xOneField O M') :=
    (IsLocalization.Away.lift (jUniv O M' * (jUniv O M' - 1728)) (IsUnit.mk0
      (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' * (jUniv O M' - 1728)))
      ((map_ne_zero_iff _ (IsFractionRing.injective (yOneBaseRing O M') (xOneField O M'))).mpr
        (jUniv_mul_sub_ne_zero O hM'4 hM')))).toAlgebra
  have _ : IsFractionRing (yOneBaseJLoc O M') (xOneField O M') :=
    isFractionRing_yOneBaseJLoc O hM'4 hM'
  have hY_inj : Function.Injective (algebraMap (yOneBaseJLoc O M') (xOneField O M')) :=
    IsFractionRing.injective (yOneBaseJLoc O M') (xOneField O M')
  refine ⟨infChartGenCuspToY_injective O hM'4 hM', @fun y ↦ ⟨fun hy ↦ ?_, ?_⟩⟩
  · let yK := algebraMap (yOneBaseJLoc O M') (xOneField O M') y
    let _ : Algebra (cuspBaseJ O) (xOneField O M') :=
      ((algebraMap (yOneBaseJLoc O M') (xOneField O M')).comp toRY).toAlgebra
    have hyK : IsIntegral (cuspBaseJ O) yK := by
      let φ : yOneBaseJLoc O M' →ₐ[cuspBaseJ O] xOneField O M' :=
        { toRingHom := algebraMap (yOneBaseJLoc O M') (xOneField O M')
          commutes' := fun _ ↦ rfl }
      exact hy.map φ
    obtain ⟨P, hP_monic, hP_eval⟩ := hyK
    have hcoeff : ∃ k : ℕ, ∀ i : ℕ, ∃ c : O[X],
        P.coeff i * algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X) ^ k =
          algebraMap O[X] (cuspBaseJ O) c := by
      have hex : ∀ i : ℕ, ∃ k : ℕ, ∃ c : O[X],
          P.coeff i * algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X) ^ k =
            algebraMap O[X] (cuspBaseJ O) c := fun i ↦
        IsLocalization.Away.surj (1 + 1728 * Polynomial.X) (P.coeff i)
      choose k_fn c_fn hk_fn using hex
      let K := (Finset.range (P.natDegree + 1)).sup k_fn
      refine ⟨K, fun i ↦ ?_⟩
      by_cases hi : i < P.natDegree + 1
      · have hk_le : k_fn i ≤ K := Finset.le_sup (Finset.mem_range.mpr hi)
        refine ⟨c_fn i * (1 + 1728 * Polynomial.X) ^ (K - k_fn i), ?_⟩
        rw [map_mul, map_pow, ← hk_fn i, mul_assoc, ← pow_add, Nat.add_sub_of_le hk_le]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_lt.mp hi), zero_mul, map_zero]
    obtain ⟨k, hc⟩ := hcoeff
    choose c_fn hc_fn using hc
    let gD := (1 + 1728 * sInfGen O hM'4 hM' :
      projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
    have hgK : algebraMap (cuspBaseJ O) (xOneField O M')
        (algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)) = (gD : xOneField O M') := by
      change algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (toBY ((cuspBaseJToInfChartGen O hM'4 hM')
          (algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)))) = _
      rw [cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM']
      have hpoly : polyInvToInfChartGen O hM'4 hM' (1 + 1728 * Polynomial.X) = gD := by
        dsimp only [gD]
        rw [map_add, map_one, map_mul, map_ofNat, polyInvToInfChartGen_X]
      rw [hpoly, infGenToY_val O hM'4 hM']
    let A_inf := Algebra.adjoin O {(((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')}
    let toA : O[X] →+* A_inf := (adjoinCoordInvGenEquivPoly O hM'4 hM').symm.toRingHom
    have hpolyA : ∀ p : O[X],
        algebraMap (cuspBaseJ O) (xOneField O M') (algebraMap O[X] (cuspBaseJ O) p) =
          (toA p : xOneField O M') := by
      intro p
      change algebraMap (yOneBaseJLoc O M') (xOneField O M')
        (toBY ((cuspBaseJToInfChartGen O hM'4 hM') (algebraMap O[X] (cuspBaseJ O) p))) = _
      rw [cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM', infGenToY_val O hM'4 hM',
        polyInvToInfChartGen_val]
      have hC : ∀ r : O, (toA (C r) : xOneField O M') = algebraMap O (xOneField O M') r := by
        intro r
        have hc : (adjoinCoordInvGenEquivPoly O hM'4 hM').symm (C r) = algebraMap O A_inf r :=
          AlgEquiv.commutes _ r
        change (((adjoinCoordInvGenEquivPoly O hM'4 hM').symm (C r) : A_inf) : xOneField O M') = _
        rw [hc]; rfl
      have hX : (toA Polynomial.X : xOneField O M') =
          polyInvToXOneFieldGen O hM'4 hM' Polynomial.X := rfl
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Subalgebra.coe_add, hp₁, hp₂]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul (polyInvToXOneFieldGen O hM'4 hM'), map_pow (polyInvToXOneFieldGen O hM'4 hM'),
          toA.map_mul, toA.map_pow, Subalgebra.coe_mul, Subalgebra.coe_pow, hC, hX]
        congr 1
        simp [polyInvToXOneFieldGen]
    let Q : A_inf[X] := Polynomial.X ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
      Polynomial.monomial i
        (toA (c_fn i) * (toA (1 + 1728 * Polynomial.X)) ^ (k * (P.natDegree - 1 - i)))
    have hQ_monic : Q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i hi
      refine lt_of_le_of_lt (Polynomial.degree_monomial_le _ _) ?_
      exact_mod_cast Finset.mem_range.mp hi
    have hQ_eval : Polynomial.aeval ((gD : xOneField O M') ^ k * yK) Q = 0 := by
      rw [Polynomial.aeval_def]
      have hPe : yK ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
          algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * yK ^ i = 0 := by
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hP_monic.coeff_natDegree,
          map_one, one_mul, add_comm] at hP_eval
        exact hP_eval
      have hmul0 : (yK ^ P.natDegree + ∑ i ∈ Finset.range P.natDegree,
          algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * yK ^ i) *
          (gD : xOneField O M') ^ (k * P.natDegree) = 0 := by
        rw [hPe, zero_mul]
      rw [add_mul, Finset.sum_mul] at hmul0
      have hsum_eval : ∀ (s : Finset ℕ) (g : ℕ → A_inf[X]),
          Polynomial.eval₂ (algebraMap A_inf (xOneField O M')) ((gD : xOneField O M') ^ k * yK)
            (∑ i ∈ s, g i) =
          ∑ i ∈ s, Polynomial.eval₂ (algebraMap A_inf (xOneField O M'))
            ((gD : xOneField O M') ^ k * yK) (g i) := by
        intro s g
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval₂_add, ih]
      dsimp only [Q]
      rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, hsum_eval]
      rw [← hmul0]
      congr 1
      · rw [mul_pow, ← pow_mul]; ring
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hi_lt : i < P.natDegree := Finset.mem_range.mp hi
        rw [Polynomial.eval₂_monomial]
        have h1 : (algebraMap A_inf (xOneField O M'))
            (toA (c_fn i) * toA (1 + 1728 * Polynomial.X) ^ (k * (P.natDegree - 1 - i))) =
            algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) *
              (gD : xOneField O M') ^ k * (gD : xOneField O M') ^ (k * (P.natDegree - 1 - i)) := by
          rw [map_mul, map_pow]
          change (toA (c_fn i) : xOneField O M') * (toA (1 + 1728 * Polynomial.X) : xOneField O M') ^ _ = _
          rw [← hpolyA, ← hpolyA, ← hc_fn i, map_mul, map_pow, hgK]
        rw [h1, mul_pow, ← pow_mul]
        have hpow_sum : k + k * (P.natDegree - 1 - i) + k * i = k * P.natDegree := by
          have : 1 + (P.natDegree - 1 - i) + i = P.natDegree := by omega
          calc k + k * (P.natDegree - 1 - i) + k * i
              = k * (1 + (P.natDegree - 1 - i) + i) := by ring
            _ = k * P.natDegree := by rw [this]
        calc algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * (gD : xOneField O M') ^ k *
              (gD : xOneField O M') ^ (k * (P.natDegree - 1 - i)) *
              ((gD : xOneField O M') ^ (k * i) * yK ^ i)
            = algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * yK ^ i *
                ((gD : xOneField O M') ^ k * (gD : xOneField O M') ^ (k * (P.natDegree - 1 - i)) *
                  (gD : xOneField O M') ^ (k * i)) := by ring
          _ = algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * yK ^ i *
                (gD : xOneField O M') ^ (k + k * (P.natDegree - 1 - i) + k * i) := by
                rw [pow_add, pow_add]
          _ = algebraMap (cuspBaseJ O) (xOneField O M') (P.coeff i) * yK ^ i *
                (gD : xOneField O M') ^ (k * P.natDegree) := by rw [hpow_sum]
    have hInt_A : IsIntegral A_inf ((gD : xOneField O M') ^ k * yK) := ⟨Q, hQ_monic, hQ_eval⟩
    let d : projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM') :=
      ⟨(gD : xOneField O M') ^ k * yK, hInt_A⟩
    let b : infChartGenCuspLoc O hM'4 hM' :=
      IsLocalization.mk' (infChartGenCuspLoc O hM'4 hM') d
        (⟨gD ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers gD)
    refine ⟨b, hY_inj ?_⟩
    have hb_spec : algebraMap (projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM'))
        (infChartGenCuspLoc O hM'4 hM') (gD ^ k) * b = algebraMap _ _ d :=
      IsLocalization.mk'_spec' (infChartGenCuspLoc O hM'4 hM') d
        (⟨gD ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers gD)
    have hmulK := congrArg (algebraMap (yOneBaseJLoc O M') (xOneField O M') ∘ toBY) hb_spec
    simp only [Function.comp_apply, toBY.map_mul, map_mul, map_pow] at hmulK
    have hg_eq := infGenToY_val O hM'4 hM' gD
    have hd_eq := infGenToY_val O hM'4 hM' d
    rw [hg_eq, hd_eq] at hmulK
    have hg_nz : (gD : xOneField O M') ≠ 0 := by
      have hu : IsUnit (toBY (algebraMap _ _ gD)) := by
        rw [infChartGenCuspToY_inf]; exact infGenToY_1728_unit O hM'4 hM'
      have huK := hu.map (algebraMap (yOneBaseJLoc O M') (xOneField O M'))
      rw [infGenToY_val O hM'4 hM'] at huK
      exact huK.ne_zero
    exact mul_left_cancel₀ (pow_ne_zero k hg_nz) (by
      calc (gD : xOneField O M') ^ k * algebraMap (yOneBaseJLoc O M') (xOneField O M') (toBY b)
          = (d : xOneField O M') := hmulK
        _ = (gD : xOneField O M') ^ k * algebraMap (yOneBaseJLoc O M') (xOneField O M') y := rfl)
  · rintro ⟨b, rfl⟩
    obtain ⟨k, d, hd⟩ := IsLocalization.Away.surj (1 + 1728 * sInfGen O hM'4 hM') b
    let D := projectiveLineNormalization.infinityChart O (xOneGenCoord O hM'4 hM')
    let invR : cuspBaseJ O := IsLocalization.mk' (cuspBaseJ O) 1
      (⟨1 + 1728 * Polynomial.X, Submonoid.mem_powers _⟩ :
        Submonoid.powers (1 + 1728 * Polynomial.X : O[X]))
    have hinvR : invR * algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X) = 1 := by
      dsimp only [invR]
      rw [mul_comm]
      exact (IsLocalization.mk'_spec' (cuspBaseJ O) (1 : O[X]) _).trans (map_one _)
    have hinvB : (cuspBaseJToInfChartGen O hM'4 hM') invR *
        algebraMap D (infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM') = 1 := by
      have h1 : (cuspBaseJToInfChartGen O hM'4 hM')
          (algebraMap O[X] (cuspBaseJ O) (1 + 1728 * Polynomial.X)) =
          algebraMap D (infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM') := by
        rw [cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM', map_add, map_one, map_mul,
          map_ofNat, polyInvToInfChartGen_X]
      rw [← h1, ← map_mul, hinvR, map_one]
    have hb_eq : b = algebraMap D (infChartGenCuspLoc O hM'4 hM') d *
        (cuspBaseJToInfChartGen O hM'4 hM') (invR ^ k) := by
      have hpow : algebraMap D (infChartGenCuspLoc O hM'4 hM') (1 + 1728 * sInfGen O hM'4 hM') ^ k *
          (cuspBaseJToInfChartGen O hM'4 hM') (invR ^ k) = 1 := by
        rw [map_pow, ← mul_pow, mul_comm _ ((cuspBaseJToInfChartGen O hM'4 hM') invR),
          hinvB, one_pow]
      calc b = b * (algebraMap D (infChartGenCuspLoc O hM'4 hM')
              (1 + 1728 * sInfGen O hM'4 hM') ^ k *
            (cuspBaseJToInfChartGen O hM'4 hM') (invR ^ k)) := by rw [hpow, mul_one]
        _ = (b * algebraMap D (infChartGenCuspLoc O hM'4 hM')
              (1 + 1728 * sInfGen O hM'4 hM') ^ k) *
            (cuspBaseJToInfChartGen O hM'4 hM') (invR ^ k) := (mul_assoc _ _ _).symm
        _ = algebraMap D (infChartGenCuspLoc O hM'4 hM') d *
            (cuspBaseJToInfChartGen O hM'4 hM') (invR ^ k) := by rw [hd]
    have htoBY_b : toBY b = toBY (algebraMap D (infChartGenCuspLoc O hM'4 hM') d) *
        toRY (invR ^ k) := by
      rw [hb_eq, toBY.map_mul]; rfl
    change IsIntegral (cuspBaseJ O) (toBY b)
    rw [htoBY_b]
    let _ : Algebra O[X] D := (polyInvToInfChartGen O hM'4 hM').toAlgebra
    have _ : Module.Finite O[X] D := polyInvToInfChartGen_finite O hM'4 hM'
    have hd_int : IsIntegral O[X] d := Algebra.IsIntegral.isIntegral d
    let φ : D →+* yOneBaseJLoc O M' := toBY.comp (algebraMap D (infChartGenCuspLoc O hM'4 hM'))
    have hd_intY : IsIntegral (cuspBaseJ O) (φ d) := by
      obtain ⟨P, hP_m, hP_e⟩ := hd_int
      refine ⟨P.map (algebraMap O[X] (cuspBaseJ O)), hP_m.map _, ?_⟩
      have hcomm : φ.comp (algebraMap O[X] D) =
          (algebraMap (cuspBaseJ O) (yOneBaseJLoc O M')).comp (algebraMap O[X] (cuspBaseJ O)) := by
        refine RingHom.ext fun p ↦ ?_
        change toBY (algebraMap D (infChartGenCuspLoc O hM'4 hM')
          (polyInvToInfChartGen O hM'4 hM' p)) = toRY (algebraMap O[X] (cuspBaseJ O) p)
        dsimp only [toRY]
        rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          cuspBaseJToInfChartGen_apply_algebraMap O hM'4 hM']
      rw [Polynomial.eval₂_map, ← hcomm, ← Polynomial.hom_eval₂]
      change φ (Polynomial.eval₂ (algebraMap O[X] D) d P) = 0
      rw [hP_e, φ.map_zero]
    have hinv_intY : IsIntegral (cuspBaseJ O) (toRY (invR ^ k)) := isIntegral_algebraMap
    exact hd_intY.mul hinv_intY

end SmoothIC

end Lib.HilbertModularForms.Geometry.Classical.X1
