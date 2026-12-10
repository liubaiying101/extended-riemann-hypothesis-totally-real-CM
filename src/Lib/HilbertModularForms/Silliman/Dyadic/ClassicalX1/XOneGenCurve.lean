module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ForgetLeftRing
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Coordinate `j - 1728` and Polynomial Subalgebras for `X₁(M')_O`

Defines `xOneGenCoord` (`j - 1728 ∈ K(Y₁(M')_O)ˣ`), `polyToXOneFieldGen`,
`polyInvToXOneFieldGen`, proves both injective, and constructs `adjoinCoordGenEquivPoly`
and `adjoinCoordInvGenEquivPoly`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Polynomial WeierstrassCurve
  TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section CoordAndModel

variable (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[2] O]
variable {M' : ℕ} [NeZero M']

omit [Algebra ℤ_[2] O] in
lemma isDomain_yOneBaseRing_unit (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    IsDomain (yOneBaseRing O M') := by
  have _ : AlgebraicGeometry.IsIntegral (EllObj.yOne (Spec (.of O)) M').base :=
    isIntegral_yOne_domain_charZero O hM'4 hM'
  exact inferInstance

omit [Algebra ℤ_[2] O] in
private lemma injective_yOneFive_base :
    Function.Injective (algebraMap (Polynomial O) (yOneFiveRing O)) :=
  IsLocalization.injective (yOneFiveRing O) <|
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero fun h0 ↦ by
      have hd := congrArg Polynomial.natDegree h0
      have h7 : (yOneFivePoly O).natDegree = 7 := by rw [yOneFivePoly]; compute_degree!
      rw [h7, Polynomial.natDegree_zero] at hd; omega)

lemma jUniv_sub_1728_ne_zero (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    jUniv O M' - 1728 ≠ 0 := by
  let _ : IsDomain (yOneBaseRing O M') := isDomain_yOneBaseRing_unit O hM'4 hM'
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  intro h0
  have h1 : yOneFiveToYOneRingHom O (dvd_mul_right 5 M') h5M'
      ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728) = 0 := by
    rw [map_sub, map_ofNat, yOneFiveToYOneRingHom_j, ← yOneForgetLeftRingHom_jUniv O hM'4 hM',
      ← map_ofNat (yOneForgetLeftRingHom O hM'4 hM') 1728, ← map_sub, h0, map_zero]
  have h2 : (tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728 = 0 :=
    yOneFiveToYOneRingHom_injective O (dvd_mul_right 5 M') h5M' (h1.trans (map_zero _).symm)
  have h3 := tateFive_mul_j_sub_1728 O
  rw [h2, mul_zero] at h3
  have hc6_zero : c6FivePoly O = 0 := by
    apply injective_yOneFive_base O
    rw [map_zero]
    exact eq_zero_of_pow_eq_zero h3.symm
  have hev := congrArg (Polynomial.eval 0) hc6_zero
  simp only [c6FivePoly, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg,
    Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_zero] at hev
  norm_num at hev

lemma baseToYOneRingHom_injective (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (baseToYOneRingHom O M') := by
  let _ : IsDomain (yOneBaseRing O M') := isDomain_yOneBaseRing_unit O hM'4 hM'
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  have hinj5 : Function.Injective (baseToYOneRingHom O (5 * M')) :=
    injective_baseToYOneRingHom O (dvd_mul_right 5 M') h5M'
  have hcomp : (yOneForgetLeftRingHom O hM'4 hM').comp (baseToYOneRingHom O M') =
      baseToYOneRingHom O (5 * M') :=
    RingHom.ext fun r ↦ yOneForgetLeftRingHom_comp_base O hM'4 hM' r
  exact Function.Injective.of_comp (f := yOneForgetLeftRingHom O hM'4 hM')
    (show Function.Injective ((yOneForgetLeftRingHom O hM'4 hM').comp (baseToYOneRingHom O M')) from
      hcomp.symm ▸ hinj5)

section WithDomain

variable [IsDomain (yOneBaseRing O M')]

/-- Unit coordinate `u = j - 1728 ∈ K(Y₁(M')_O)ˣ`. -/
def xOneGenCoord (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) : (xOneField O M')ˣ :=
  Units.mk0 (algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728))
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (jUniv_sub_1728_ne_zero O hM'4 hM'))

lemma xOneGenCoord_val (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    ((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ) : xOneField O M') =
      algebraMap (yOneBaseRing O M') (xOneField O M') (jUniv O M' - 1728) := rfl

/-- `O[X] →ₐ[O] K(Y₁(M')_O)` sending `X ↦ j - 1728`. -/
def polyToXOneFieldGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Polynomial O →ₐ[O] xOneField O M' :=
  Polynomial.aeval ((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ) : xOneField O M')

lemma polyToXOneFieldGen_injective (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (polyToXOneFieldGen O hM'4 hM') := by
  let : NeZero (5 * M') := neZero_five_mul M'
  have h5M' : IsUnit ((5 * M' : ℕ) : O) := by
    push_cast; exact (isUnit_five_padicInt O).mul hM'
  intro p q hpq
  suffices h0 : ∀ r : Polynomial O, polyToXOneFieldGen O hM'4 hM' r = 0 → r = 0 from
    sub_eq_zero.mp (h0 (p - q) (by rw [map_sub, hpq, sub_self]))
  intro r hr
  by_contra hr0
  let φ_base : Polynomial O →+* yOneBaseRing O M' :=
    Polynomial.eval₂RingHom (baseToYOneRingHom O M') (jUniv O M' - 1728)
  have hr_base : φ_base r = 0 := by
    apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
    rw [map_zero, ← hr]
    symm
    change Polynomial.aeval _ r = _
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    dsimp only [φ_base]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, xOneGenCoord_val]
    rfl
  let φ₅ : Polynomial O →+* yOneFiveRing O :=
    Polynomial.eval₂RingHom (algebraMap O (yOneFiveRing O))
      ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728)
  have hr₅ : φ₅ r = 0 := by
    apply yOneFiveToYOneRingHom_injective O (dvd_mul_right 5 M') h5M'
    rw [map_zero]
    have heq : yOneFiveToYOneRingHom O (dvd_mul_right 5 M') h5M' (φ₅ r) =
        yOneForgetLeftRingHom O hM'4 hM' (φ_base r) := by
      have hring : (yOneFiveToYOneRingHom O (dvd_mul_right 5 M') h5M').comp φ₅ =
          (yOneForgetLeftRingHom O hM'4 hM').comp φ_base := by
        apply Polynomial.ringHom_ext
        · intro c
          change yOneFiveToYOneRingHom O _ h5M' (φ₅ (C c)) =
            yOneForgetLeftRingHom O hM'4 hM' (φ_base (C c))
          simp only [φ₅, φ_base, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
          rw [yOneFiveToYOneRingHom_comp_algebraMap, yOneForgetLeftRingHom_comp_base]
        · change yOneFiveToYOneRingHom O _ h5M' (φ₅ X) =
            yOneForgetLeftRingHom O hM'4 hM' (φ_base X)
          simp only [φ₅, φ_base, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
          rw [map_sub, map_sub, map_ofNat, map_ofNat, yOneFiveToYOneRingHom_j,
            yOneForgetLeftRingHom_jUniv]
      exact RingHom.congr_fun hring r
    rw [heq, hr_base, map_zero]
  let d := r.natDegree
  let polySum : Polynomial O := ∑ i ∈ Finset.range (d + 1),
    C (r.coeff i) * (c6FivePoly O ^ 2) ^ i * (-yOneFivePoly O) ^ (d - i)
  have hpolySum : algebraMap (Polynomial O) (yOneFiveRing O) polySum = 0 := by
    have hmul : algebraMap (Polynomial O) (yOneFiveRing O) ((-yOneFivePoly O) ^ d) * φ₅ r = 0 := by
      rw [hr₅, mul_zero]
    rw [← hmul]
    dsimp only [polySum, φ₅]
    rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum_range, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, map_pow]
    have hpow : algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ d =
        algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ i *
          algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ (d - i) := by
      rw [← pow_add, Nat.add_sub_cancel' hid]
    rw [hpow]
    have hsub : algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ i *
        ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728) ^ i =
        (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2) ^ i := by
      rw [← mul_pow, tateFive_mul_j_sub_1728]
    have hc_eq : algebraMap (Polynomial O) (yOneFiveRing O) (C (r.coeff i)) =
        algebraMap O (yOneFiveRing O) (r.coeff i) := rfl
    calc algebraMap (Polynomial O) (yOneFiveRing O) (C (r.coeff i)) *
            (algebraMap (Polynomial O) (yOneFiveRing O) (c6FivePoly O) ^ 2) ^ i *
            algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ (d - i)
        = (algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ i *
            algebraMap (Polynomial O) (yOneFiveRing O) (-yOneFivePoly O) ^ (d - i)) *
            (algebraMap O (yOneFiveRing O) (r.coeff i) *
              ((tateNormalForm (1 + yOneFiveParam O) (yOneFiveParam O)).j - 1728) ^ i) := by
          rw [hc_eq, ← hsub]; ring
      _ = _ := by rfl
  have hpoly0 : polySum = 0 := injective_yOneFive_base O (hpolySum.trans (map_zero _).symm)
  have heval0 := congrArg (Polynomial.eval 0) hpoly0
  rw [Polynomial.eval_zero, ← Polynomial.coe_evalRingHom, map_sum] at heval0
  have hterm : ∀ i ∈ Finset.range (d + 1),
      Polynomial.evalRingHom 0 (C (r.coeff i) * (c6FivePoly O ^ 2) ^ i * (-yOneFivePoly O) ^ (d - i)) =
        if i = d then r.coeff d else 0 := fun i hi ↦ by
    have hc6_0 : (c6FivePoly O).eval 0 = -1 := by simp [c6FivePoly]
    have hy5_0 : (yOneFivePoly O).eval 0 = 0 := by simp [yOneFivePoly]
    change (C (r.coeff i) * (c6FivePoly O ^ 2) ^ i * (-yOneFivePoly O) ^ (d - i)).eval 0 = _
    by_cases hid : i = d
    · subst hid; simp [hc6_0]
    · have hlt : d - i ≠ 0 := by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi); omega
      simp [hid, zero_pow hlt, hy5_0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at heval0
  simp only [Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at heval0
  exact hr0 (Polynomial.leadingCoeff_eq_zero.mp (r.coeff_natDegree.symm.trans heval0))

/-- `O[X] →ₐ[O] K(Y₁(M')_O)` sending `X ↦ (j - 1728)⁻¹`. -/
def polyInvToXOneFieldGen (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Polynomial O →ₐ[O] xOneField O M' :=
  Polynomial.aeval (((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')

lemma polyInvToXOneFieldGen_injective (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (polyInvToXOneFieldGen O hM'4 hM') := by
  intro p q hpq
  suffices h0 : ∀ r : Polynomial O, polyInvToXOneFieldGen O hM'4 hM' r = 0 → r = 0 from
    sub_eq_zero.mp (h0 (p - q) (by rw [map_sub, hpq, sub_self]))
  intro r hr; by_contra hr0
  let u := (xOneGenCoord O hM'4 hM' : xOneField O M')
  have hu0 : u ≠ 0 := (xOneGenCoord O hM'4 hM').ne_zero
  have hrev := congrArg (· * u ^ r.natDegree) hr
  rw [zero_mul, polyInvToXOneFieldGen, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
    Finset.sum_mul] at hrev
  have hsum : (∑ i ∈ Finset.range (r.natDegree + 1),
      (algebraMap O (xOneField O M') (r.coeff i) *
        (((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ^ i) * u ^ r.natDegree) =
      polyToXOneFieldGen O hM'4 hM' r.reverse := by
    have hterm : ∀ i ∈ Finset.range (r.natDegree + 1),
        (algebraMap O (xOneField O M') (r.coeff i) *
          (((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M') ^ i) * u ^ r.natDegree =
          algebraMap O (xOneField O M') (r.coeff i) * u ^ (r.natDegree - i) := fun i hi ↦ by
      rw [mul_assoc]; congr 1
      rw [Units.val_inv_eq_inv_val, inv_pow, mul_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero i hu0),
        ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_range_reflect
      (fun j ↦ algebraMap O _ (r.coeff j) * u ^ (r.natDegree - j)) (r.natDegree + 1)]
    have hrevAt (m : ℕ) : Polynomial.revAt r.natDegree m =
        if m ≤ r.natDegree then r.natDegree - m else m := rfl
    have hcoeff : ∀ j ∈ Finset.range (r.natDegree + 1),
        algebraMap O (xOneField O M') (r.coeff (r.natDegree + 1 - 1 - j)) *
          u ^ (r.natDegree - (r.natDegree + 1 - 1 - j)) =
        algebraMap O (xOneField O M') (r.reverse.coeff j) * u ^ j := fun j hj ↦ by
      have hjle : j ≤ r.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Nat.add_sub_cancel, Polynomial.coeff_reverse, hrevAt]
      simp only [hjle, ↓reduceIte, Nat.sub_sub_self hjle]
    rw [Finset.sum_congr rfl hcoeff, polyToXOneFieldGen, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range]
    have hrev_deg : r.reverse.natDegree ≤ r.natDegree :=
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
        rw [Polynomial.coeff_reverse, hrevAt]
        simp only [not_le_of_gt hk, ↓reduceIte, Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hrev_deg)) fun k hk hkn ↦ ?_).symm
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.le_of_not_lt fun hlt ↦ hkn (Finset.mem_range.mpr hlt)), map_zero, zero_mul]
  rw [hsum] at hrev
  exact hr0 (Polynomial.reverse_eq_zero.mp
    (polyToXOneFieldGen_injective O hM'4 hM' (hrev.trans (map_zero _).symm)))

/-- `O[u_j] ≃ₐ[O] Polynomial O`. -/
def adjoinCoordGenEquivPoly (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Algebra.adjoin O {((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ) : xOneField O M')} ≃ₐ[O]
      Polynomial O :=
  (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval O _)).trans
    (AlgEquiv.ofInjective (polyToXOneFieldGen O hM'4 hM') (polyToXOneFieldGen_injective O hM'4 hM')).symm

/-- `O[u_j⁻¹] ≃ₐ[O] Polynomial O`. -/
def adjoinCoordInvGenEquivPoly (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O)) :
    Algebra.adjoin O {(((xOneGenCoord O hM'4 hM')⁻¹ : (xOneField O M')ˣ) : xOneField O M')} ≃ₐ[O]
      Polynomial O :=
  (Subalgebra.equivOfEq _ _ (Algebra.adjoin_singleton_eq_range_aeval O _)).trans
    (AlgEquiv.ofInjective (polyInvToXOneFieldGen O hM'4 hM')
      (polyInvToXOneFieldGen_injective O hM'4 hM')).symm

end WithDomain

end CoordAndModel

end Lib.HilbertModularForms.Geometry.Classical.X1
