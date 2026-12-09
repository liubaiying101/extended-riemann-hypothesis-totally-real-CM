module

public import Lib.HilbertModularForms.Geometry.Classical.X1.XOneMaps
import Lib.HilbertModularForms.Geometry.Classical.X1.YOneModel
import Mathlib.Tactic.Lemma

/-!
# Open Immersion `Y₁(M')_O ↪ X₁(M')_O`

For `5 ∣ M'` and a DVR `O` of characteristic `0` with `M' ∈ Oˣ`, identifies `yOneBaseRing O M'`
with the away localization of `projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')`
at `t⁵(t² + 11t - 1)`, yielding the open immersion
`yOneToXOne : (EllObj.yOne (Spec (.of O)) M').base ⟶ xOne O h5M hM'` over `Spec (.of O)`
and smoothness of `xOne` on its image.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section Immersion

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
variable {M' : ℕ} [NeZero M'] [IsDomain (yOneBaseRing O M')]

omit [CharZero O] in
lemma isIntegrallyClosed_yOneBaseRing (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsIntegrallyClosed (yOneBaseRing O M') := by
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  have : IsNormalScheme (EllObj.yOne (Spec (.of O)) M').base := isNormalScheme_yOne O hM'4 hM'
  have : IsAffine (EllObj.yOne (Spec (.of O)) M').base :=
    EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  have : IsNormalScheme (Spec (.of (yOneBaseRing O M'))) :=
    IsNormalScheme.of_forall_exists_isOpenImmersion fun x ↦
      ⟨_, (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom, inferInstance, inferInstance,
        (EllObj.yOne (Spec (.of O)) M').base.isoSpec.inv x, by simp⟩
  exact (isNormalScheme_Spec_iff (.of (yOneBaseRing O M'))).mp inferInstance

/-- The element `u⁵(u² + 11u - 1)` in `finiteChart O (xOneCoord O h5M hM')`. -/
def finiteChartFiveDisc (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') :=
  let g := (xOneCoord O h5M hM').integralClosureAdjoinGen O
  g ^ 5 * (g ^ 2 + 11 * g - 1)

omit [IsDiscreteValuationRing O] in
lemma coe_finiteChartFiveDisc (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (finiteChartFiveDisc O h5M hM' : xOneField O M') =
      polyToXOneField O h5M hM' (yOneFivePoly O) := by
  dsimp only [finiteChartFiveDisc]
  push_cast
  rw [polyToXOneField, yOneFivePoly]; simp [Units.coe_integralClosureAdjoinGen]
  exact (map_ofNat (Polynomial.aeval ((xOneCoord O h5M hM' : (xOneField O M')ˣ) :
    xOneField O M')) 11).symm

lemma finiteChart_mem_range_yOneBaseRing (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    (c : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :
    ∃ b : yOneBaseRing O M', algebraMap (yOneBaseRing O M') (xOneField O M') b = c.val := by
  let _ := finiteChartCommRing O h5M hM'
  have : IsIntegrallyClosed (yOneBaseRing O M') := isIntegrallyClosed_yOneBaseRing O h5M hM'
  let _ := (yOneFiveToYOneRingHom O h5M hM').toAlgebra
  have hfin : Module.Finite (yOneFiveRing O) (yOneBaseRing O M') :=
    yOneFiveToYOneRingHom_finite O h5M hM'
  have hint_c_adjoin : IsIntegral (Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) :
      xOneField O M')}) (c.val : xOneField O M') := c.property
  let ψ5 : Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')} →+*
      yOneBaseRing O M' :=
    (yOneFiveToYOneRingHom O h5M hM').comp ((algebraMap O[X] (yOneFiveRing O)).comp
      (adjoinCoordEquivPoly O h5M hM').toRingHom)
  have hψ5_eq (a : Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')}) :
      algebraMap (yOneBaseRing O M') (xOneField O M') (ψ5 a) = a.val := by
    change algebraMap (yOneBaseRing O M') (xOneField O M')
        (yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O)
          (adjoinCoordEquivPoly O h5M hM' a))) = a.val
    rw [← polyToXOneField_eq]
    unfold adjoinCoordEquivPoly polyToXOneField
    rw [AlgEquiv.trans_apply]
    change ((AlgEquiv.ofInjective (Polynomial.aeval _) (polyToXOneField_injective O h5M hM'))
      ((AlgEquiv.ofInjective (Polynomial.aeval _) (polyToXOneField_injective O h5M hM')).symm
        ((Subalgebra.equivOfEq _ _ _) a))).val = a.val
    rw [AlgEquiv.apply_symm_apply]; rfl
  let _ := ψ5.toAlgebra
  have : IsScalarTower
      (Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')})
      (yOneBaseRing O M') (xOneField O M') :=
    .of_algebraMap_eq fun a ↦ (hψ5_eq a).symm
  have hint_y : IsIntegral (yOneBaseRing O M') c.val := IsIntegral.tower_top hint_c_adjoin
  exact IsIntegrallyClosed.isIntegral_iff.mp hint_y

/-- Canonical `O`-algebra ring homomorphism `finiteChart O u →+* yOneBaseRing O M'`. -/
def finiteChartToYOneRingHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') →+* yOneBaseRing O M' where
  toFun c := Classical.choose (finiteChart_mem_range_yOneBaseRing O h5M hM' c)
  map_one' := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') <| by
    rw [Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' 1), map_one]; rfl
  map_zero' := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') <| by
    rw [Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' 0), map_zero]; rfl
  map_add' c₁ c₂ := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') <| by
    rw [map_add, Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' (c₁ + c₂)),
      Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' c₁),
      Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' c₂)]; rfl
  map_mul' c₁ c₂ := IsFractionRing.injective (yOneBaseRing O M') (xOneField O M') <| by
    rw [map_mul, Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' (c₁ * c₂)),
      Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' c₁),
      Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' c₂)]; rfl

@[simp]
lemma algebraMap_finiteChartToYOneRingHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O))
    (c : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) :
    algebraMap (yOneBaseRing O M') (xOneField O M') (finiteChartToYOneRingHom O h5M hM' c) =
      c.val :=
  Classical.choose_spec (finiteChart_mem_range_yOneBaseRing O h5M hM' c)

lemma finiteChartToYOneRingHom_comp_finiteAlgHom (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (finiteChartToYOneRingHom O h5M hM').comp (finiteAlgHom O h5M hM') = baseToYOneRingHom O M' := by
  ext r
  apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
  rw [RingHom.comp_apply, algebraMap_finiteChartToYOneRingHom]
  change algebraMap O (xOneField O M') r =
    algebraMap (yOneBaseRing O M') (xOneField O M') (algebraMap O (yOneBaseRing O M') r)
  rw [IsScalarTower.algebraMap_apply O (yOneBaseRing O M') (xOneField O M')]

lemma finiteChartToYOneRingHom_injective (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Function.Injective (finiteChartToYOneRingHom O h5M hM') := by
  intro c₁ c₂ h
  apply Subtype.ext
  rw [← algebraMap_finiteChartToYOneRingHom O h5M hM' c₁,
    ← algebraMap_finiteChartToYOneRingHom O h5M hM' c₂, h]

lemma finiteChartToYOneRingHom_fiveDisc (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    finiteChartToYOneRingHom O h5M hM' (finiteChartFiveDisc O h5M hM') =
      yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O) (yOneFivePoly O)) := by
  apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
  rw [algebraMap_finiteChartToYOneRingHom, coe_finiteChartFiveDisc, polyToXOneField_eq]

/-- `yOneBaseRing O M'` is the localization of `finiteChart O u` away from `finiteChartFiveDisc`. -/
lemma isLocalization_away_finiteChartToYOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    letI := (finiteChartToYOneRingHom O h5M hM').toAlgebra
    IsLocalization.Away (finiteChartFiveDisc O h5M hM') (yOneBaseRing O M') := by
  let _ := finiteChartCommRing O h5M hM'
  let f := finiteChartToYOneRingHom O h5M hM'
  let _ := f.toAlgebra
  have hunit : IsUnit (f (finiteChartFiveDisc O h5M hM')) := by
    rw [finiteChartToYOneRingHom_fiveDisc]
    exact (IsLocalization.Away.algebraMap_isUnit (S := yOneFiveRing O) (yOneFivePoly O)).map
      (yOneFiveToYOneRingHom O h5M hM')
  refine IsLocalization.Away.mk (finiteChartFiveDisc O h5M hM') hunit
    (fun b ↦ ?_) (fun c₁ c₂ hc ↦ ?_)
  · let _ := (yOneFiveToYOneRingHom O h5M hM').toAlgebra
    have hfin := yOneFiveToYOneRingHom_finite O h5M hM'
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := yOneFiveRing O) b
    have hcoeff_pow : ∀ i : ℕ, ∃ (k : ℕ) (a : O[X]),
        algebraMap O[X] (yOneFiveRing O) (yOneFivePoly O) ^ k * p.coeff i =
          algebraMap O[X] (yOneFiveRing O) a := fun i ↦ by
      obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, hia⟩ :=
        IsLocalization.surj (Submonoid.powers (yOneFivePoly O)) (p.coeff i)
      exact ⟨k, a, by rw [mul_comm, ← map_pow]; exact hia⟩
    choose k_fn a_fn hk_fn using hcoeff_pow
    let K : ℕ := (Finset.range p.natDegree).sup k_fn + 1
    let g_poly := yOneFivePoly O
    let b_int : xOneField O M' :=
      polyToXOneField O h5M hM' (g_poly ^ K) * algebraMap (yOneBaseRing O M') (xOneField O M') b
    let A₀ := Algebra.adjoin O {((xOneCoord O h5M hM' : (xOneField O M')ˣ) : xOneField O M')}
    have ha_mem (i : ℕ) : polyToXOneField O h5M hM'
        (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i)) ∈ A₀ := by
      have hm := ((adjoinCoordEquivPoly O h5M hM').symm
        (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i))).property
      have heq : ((adjoinCoordEquivPoly O h5M hM').symm
          (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i)) : xOneField O M') =
          polyToXOneField O h5M hM' (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i)) := by
        unfold adjoinCoordEquivPoly polyToXOneField
        rw [AlgEquiv.symm_trans_apply, AlgEquiv.symm_symm]; rfl
      exact heq ▸ hm
    let q : Polynomial A₀ := X ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
      C (⟨polyToXOneField O h5M hM' (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i)),
        ha_mem i⟩ : A₀) * X ^ i
    have hq_monic : q.Monic := by
      refine monic_X_pow_add ((degree_sum_le _ _).trans_lt ?_)
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe p.natDegree)).mpr fun i hi ↦ ?_
      exact (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))
    have hq_eval : Polynomial.aeval b_int q = 0 := by
      let g_y : yOneBaseRing O M' :=
        yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O) g_poly)
      have hsum : b ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
          yOneFiveToYOneRingHom O h5M hM' (p.coeff i) * b ^ i = 0 := by
        have hp' : p.eval₂ (yOneFiveToYOneRingHom O h5M hM') b = 0 := hp_eval
        rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, ← Polynomial.leadingCoeff,
          hp_monic.leadingCoeff, map_one, one_mul, add_comm] at hp'
        exact hp'
      have hscale := congrArg (g_y ^ (K * p.natDegree) * ·) hsum
      rw [mul_zero, mul_add, Finset.mul_sum] at hscale
      have hlead : g_y ^ (K * p.natDegree) * b ^ p.natDegree = (g_y ^ K * b) ^ p.natDegree := by
        rw [mul_pow, ← pow_mul, mul_comm K p.natDegree]
      have hterms : ∀ i ∈ Finset.range p.natDegree,
          g_y ^ (K * p.natDegree) * (yOneFiveToYOneRingHom O h5M hM' (p.coeff i) * b ^ i) =
            yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O)
              (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i))) * (g_y ^ K * b) ^ i := by
        intro i hi
        have hi_lt : i < p.natDegree := Finset.mem_range.mp hi
        have hk_le : k_fn i ≤ K * (p.natDegree - i) := by
          have hk1 : k_fn i ≤ K :=
            (Finset.le_sup (f := k_fn) hi).trans (Nat.le_succ _)
          exact hk1.trans (Nat.le_mul_of_pos_right K (Nat.sub_pos_of_lt hi_lt))
        have hexp : K * p.natDegree = K * (p.natDegree - i) + K * i := by
          rw [← mul_add, Nat.sub_add_cancel hi_lt.le]
        have hsplit : g_y ^ (K * (p.natDegree - i)) =
            g_y ^ k_fn i * g_y ^ (K * (p.natDegree - i) - k_fn i) := by
          rw [← pow_add, Nat.add_sub_cancel' hk_le]
        have hci : g_y ^ k_fn i * yOneFiveToYOneRingHom O h5M hM' (p.coeff i) =
            yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O) (a_fn i)) := by
          dsimp only [g_y]
          rw [← map_pow, ← map_mul, hk_fn i]
        calc g_y ^ (K * p.natDegree) * (yOneFiveToYOneRingHom O h5M hM' (p.coeff i) * b ^ i)
            = g_y ^ (K * (p.natDegree - i) - k_fn i) *
                (g_y ^ k_fn i * yOneFiveToYOneRingHom O h5M hM' (p.coeff i)) *
                (g_y ^ (K * i) * b ^ i) := by
              rw [hexp, pow_add, hsplit]; ring
          _ = yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O)
                (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i))) * (g_y ^ K * b) ^ i := by
              rw [hci, map_mul (algebraMap O[X] (yOneFiveRing O)),
                map_pow (algebraMap O[X] (yOneFiveRing O)), map_mul (yOneFiveToYOneRingHom O h5M hM'),
                map_pow (yOneFiveToYOneRingHom O h5M hM')]
              change g_y ^ (K * (p.natDegree - i) - k_fn i) *
                  yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O) (a_fn i)) *
                  (g_y ^ (K * i) * b ^ i) =
                (yOneFiveToYOneRingHom O h5M hM' (algebraMap O[X] (yOneFiveRing O) (a_fn i)) *
                  g_y ^ (K * (p.natDegree - i) - k_fn i)) * (g_y ^ K * b) ^ i
              rw [mul_pow, ← pow_mul]; ring
      rw [hlead, Finset.sum_congr rfl hterms] at hscale
      have hmap := congrArg (algebraMap (yOneBaseRing O M') (xOneField O M')) hscale
      simp only [map_zero, map_add, map_pow, map_mul, map_sum] at hmap
      have hb_int_eq : (algebraMap (yOneBaseRing O M') (xOneField O M') g_y) ^ K *
          algebraMap (yOneBaseRing O M') (xOneField O M') b = b_int := by
        dsimp only [g_y, b_int]
        rw [← polyToXOneField_eq, map_pow]
      rw [hb_int_eq] at hmap
      have hmap' : b_int ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree,
          (algebraMap (↥A₀) (xOneField O M')) ⟨polyToXOneField O h5M hM'
            (a_fn i * g_poly ^ (K * (p.natDegree - i) - k_fn i)), ha_mem i⟩ * b_int ^ i = 0 := by
        have hcoe : ∀ (y : xOneField O M') (hy : y ∈ A₀),
            algebraMap (↥A₀) (xOneField O M') ⟨y, hy⟩ = y := fun _ _ ↦ rfl
        simpa only [hcoe, map_mul, map_pow, ← polyToXOneField_eq] using hmap
      simpa only [q, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_X,
        Polynomial.aeval_C, Algebra.smul_def] using hmap'
    let c_elem : projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM') :=
      ⟨b_int, q, hq_monic, hq_eval⟩
    refine ⟨K, c_elem, ?_⟩
    apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
    change algebraMap (yOneBaseRing O M') (xOneField O M')
        (b * f (finiteChartFiveDisc O h5M hM') ^ K) =
      algebraMap (yOneBaseRing O M') (xOneField O M') (f c_elem)
    rw [map_mul, map_pow, algebraMap_finiteChartToYOneRingHom,
      algebraMap_finiteChartToYOneRingHom, coe_finiteChartFiveDisc]
    dsimp only [c_elem, b_int, g_poly]
    rw [mul_comm, map_pow]
  · exact ⟨0, by simpa using finiteChartToYOneRingHom_injective O h5M hM' hc⟩

/-- Open immersion `Y₁(M')_O ⟶ Spec (finiteChart O u)`. -/
def yOneToFiniteChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (EllObj.yOne (Spec (.of O)) M').base ⟶
      Spec (.of (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))) :=
  have := EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom ≫
    Spec.map (@CommRingCat.ofHom
      (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
      (yOneBaseRing O M') (finiteChartCommRing O h5M hM') _ (finiteChartToYOneRingHom O h5M hM'))

instance isOpenImmersion_yOneToFiniteChart (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsOpenImmersion (yOneToFiniteChart O h5M hM') := by
  have := EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  let _ := finiteChartCommRing O h5M hM'
  let _ := (finiteChartToYOneRingHom O h5M hM').toAlgebra
  have := isLocalization_away_finiteChartToYOne O h5M hM'
  have : IsOpenImmersion (Spec.map (@CommRingCat.ofHom
      (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM'))
      (yOneBaseRing O M') _ _ (finiteChartToYOneRingHom O h5M hM'))) :=
    IsOpenImmersion.of_isLocalization (S := yOneBaseRing O M') (finiteChartFiveDisc O h5M hM')
  dsimp only [yOneToFiniteChart]
  infer_instance

/-- Canonical open immersion `Y₁(M')_O ↪ X₁(M')_O`. -/
def yOneToXOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    (EllObj.yOne (Spec (.of O)) M').base ⟶ xOne O h5M hM' :=
  yOneToFiniteChart O h5M hM' ≫ projectiveLineNormalization.ιFinite O (xOneCoord O h5M hM')

instance isOpenImmersion_yOneToXOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    IsOpenImmersion (yOneToXOne O h5M hM') := by
  dsimp only [yOneToXOne]
  infer_instance

@[reassoc (attr := simp)]
lemma yOneToXOne_over (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    yOneToXOne O h5M hM' ≫ (xOne O h5M hM' ↘ Spec (.of O)) =
      (EllObj.yOne (Spec (.of O)) M').structureMap := by
  have := EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  let _ := finiteChartCommRing O h5M hM'
  dsimp only [yOneToXOne, yOneToFiniteChart]
  rw [Category.assoc, projectiveLineNormalization.ιFinite_over, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show algebraMap O (projectiveLineNormalization.finiteChart O (xOneCoord O h5M hM')) =
      finiteAlgHom O h5M hM' from rfl,
    finiteChartToYOneRingHom_comp_finiteAlgHom]
  change (EllObj.yOne (Spec (.of O)) M').base.toSpecΓ ≫
      Spec.map ((Scheme.ΓSpecIso (.of O)).inv ≫ (EllObj.yOne (Spec (.of O)) M').structureMap.appTop) = _
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
  have hspec_id : (Spec (.of O)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of O)).inv = 𝟙 (Spec (.of O)) := by
    simp
  rw [hspec_id, Category.comp_id]

lemma yOneToXOne_comp_xOneToProjLine (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    yOneToXOne O h5M hM' ≫ xOneToProjLine O h5M hM' =
      yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap O[X] (yOneFiveRing O))) ≫
          projectiveLine.polynomialChartι O 0 := by
  have := EllObj.isAffine_yOne_base (Spec (.of O)) M' (spec_residueField_ne_zero_of_isUnit hM')
  let _ := finiteChartCommRing O h5M hM'
  dsimp only [yOneToXOne, yOneToFiniteChart]
  rw [Category.assoc, ιFinite_comp_xOneToProjLine]
  dsimp only [finiteProjPt]
  rw [projectiveLine.polynomialPoint_def, Category.assoc]
  have hring : ((finiteChartToYOneRingHom O h5M hM').comp
      (Polynomial.eval₂RingHom (finiteAlgHom O h5M hM')
        ((xOneCoord O h5M hM').integralClosureAdjoinGen O))) =
      (yOneFiveToYOneRingHom O h5M hM').comp (algebraMap O[X] (yOneFiveRing O)) := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
        ← Polynomial.algebraMap_eq, RingHom.comp_apply,
        ← IsScalarTower.algebraMap_apply O O[X] (yOneFiveRing O)]
      have hl : finiteChartToYOneRingHom O h5M hM' (finiteAlgHom O h5M hM' r) =
          baseToYOneRingHom O M' r :=
        congrArg (· r) (finiteChartToYOneRingHom_comp_finiteAlgHom O h5M hM')
      exact hl.trans (yOneFiveToYOneRingHom_comp_algebraMap O h5M hM' r).symm
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.comp_apply]
      apply IsFractionRing.injective (yOneBaseRing O M') (xOneField O M')
      rw [algebraMap_finiteChartToYOneRingHom, Units.coe_integralClosureAdjoinGen,
        ← polyToXOneField_eq, polyToXOneField, Polynomial.aeval_X]
  have hspec_eq : (Spec.map (CommRingCat.ofHom (finiteChartToYOneRingHom O h5M hM')) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (finiteAlgHom O h5M hM')
        ((xOneCoord O h5M hM').integralClosureAdjoinGen O)))) ≫ projectiveLine.polynomialChartι O 0 =
      (Spec.map (CommRingCat.ofHom (yOneFiveToYOneRingHom O h5M hM')) ≫
        Spec.map (CommRingCat.ofHom (algebraMap O[X] (yOneFiveRing O)))) ≫
          projectiveLine.polynomialChartι O 0 := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hring]
  simp only [Category.assoc] at hspec_eq
  rw [hspec_eq]
  have hfrom : (EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom ≫
      Spec.map ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫
        (yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom).appTop) =
      yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom := by
    change (EllObj.yOne (Spec (.of O)) M').base.toSpecΓ ≫ _ = _
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc]
    have hspec_id : (Spec (.of (yOneFiveRing O))).toSpecΓ ≫
        Spec.map (Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv = 𝟙 _ := by simp
    rw [hspec_id, Category.comp_id]
  rw [show Spec.map (CommRingCat.ofHom (yOneFiveToYOneRingHom O h5M hM')) =
      Spec.map ((Scheme.ΓSpecIso (.of (yOneFiveRing O))).inv ≫
        (yOneForgetFive (Spec (.of O)) h5M ≫ (yOneFiveIso O (h5_unit O h5M hM')).hom).appTop)
      from rfl, ← Category.assoc ((EllObj.yOne (Spec (.of O)) M').base.isoSpec.hom), hfrom,
    Category.assoc]

/-- `X₁(M')_O ⟶ Spec O` is smooth on the open image of `Y₁(M')_O`. -/
theorem smooth_restrict_yOneToXOne (h5M : 5 ∣ M') (hM' : IsUnit (M' : O)) :
    Smooth ((yOneToXOne O h5M hM').opensRange.ι ≫ (xOne O h5M hM' ↘ Spec (.of O))) := by
  have hM'4 : 4 ≤ M' := by have := Nat.le_of_dvd (NeZero.pos M') h5M; omega
  have : Smooth (EllObj.yOne (Spec (.of O)) M').structureMap :=
    EllObj.smooth_yOne_structureMap (Spec (.of O)) M'
      (spec_residueField_ne_zero_of_isUnit hM') hM'4
  let e := IsOpenImmersion.isoOfRangeEq (yOneToXOne O h5M hM')
    (yOneToXOne O h5M hM').opensRange.ι
    ((Scheme.Hom.coe_opensRange _).symm.trans (Scheme.Opens.range_ι _).symm)
  have he : e.inv ≫ (yOneToXOne O h5M hM') = (yOneToXOne O h5M hM').opensRange.ι := by
    rw [Iso.inv_comp_eq]
    exact (IsOpenImmersion.isoOfRangeEq_hom_fac (yOneToXOne O h5M hM')
      (yOneToXOne O h5M hM').opensRange.ι
      ((Scheme.Hom.coe_opensRange _).symm.trans (Scheme.Opens.range_ι _).symm)).symm
  rw [← he, Category.assoc, yOneToXOne_over]
  infer_instance

end Immersion

end Lib.HilbertModularForms.Geometry.Classical.X1
