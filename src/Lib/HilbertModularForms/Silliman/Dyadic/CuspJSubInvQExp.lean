module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspMaps
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent

/-!
# Cusp `q`-expansions of `1 / (j - 1728)` with explicit exponent

- `exists_A₀_jSubInv`: `1 / (j - 1728)` lies in the image of `A₀Of`.
- `CuspEvalData.q_int_of_jSubInv`: the `q`-expansion of such an element is read off `g_y1`.
- `infCuspEval_qint_jSubInv`, `gamCuspEval_qint_jSubInv`: at the cusps `∞` and `γ_b • ∞` the
  `q`-expansion of `1 / (j - 1728)` is `X ^ 1 * w` and `X ^ M' * w` with `w` a unit.
-/

@[expose] public section

noncomputable section

open IsLocalRing PowerSeries TauCeti TauCeti.AlgebraicGeometry WeierstrassCurve

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section JSubInv

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
  [CharZero O]

/-- The element `1 / (j - 1728)` of `A₀Of`. -/
theorem exists_A₀_jSubInv {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    ∃ t₀ : A₀Of O hM'4 hM', a₀ToLOf O hb hM'4 hM' t₀ =
      ((lOfEquiv O hb hM'4).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728)⁻¹ :=
  ⟨_, a₀ToLOf_jUniv O hb hM'4 hM'⟩

/-- The `q`-expansion of `1 / (j - 1728)` along a cusp evaluation package is the expansion of
`(g_y1 j - 1728)⁻¹`. -/
theorem CuspEvalData.q_int_of_jSubInv {b M' : ℕ} [NeZero M'] {hb : 1 ≤ b} {hM'4 : 4 ≤ M'}
    {hM' : IsUnit (M' : O)} [IsDomain (yOneBaseRing O M')] {ϖ : O}
    (D : CuspEvalData O hb hM'4 hM' ϖ) (t₀ : A₀Of O hM'4 hM') (s : PowerSeries O) :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    let _ : Algebra (A₀Of O hM'4 hM') (LOf O hb hM'4) := (a₀ToLOf O hb hM'4 hM').toAlgebra
    a₀ToLOf O hb hM'4 hM' t₀ =
      ((lOfEquiv O hb hM'4).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728)⁻¹ →
    (D.g_y1 (jUniv (FractionRing O) (2 ^ b * M')) - 1728)⁻¹ =
      algebraMap (PowerSeries O) (FractionRing (PowerSeries O)) s →
    D.q_int (algebraMap _ (integralClosure (A₀Of O hM'4 hM') (LOf O hb hM'4)) t₀) = s := by
  intro _ hN4 _ _ ht₀ hs
  apply IsFractionRing.injective (PowerSeries O) (FractionRing (PowerSeries O))
  rw [D.hq_compat, ← hs]
  change D.q_L (a₀ToLOf O hb hM'4 hM' t₀) = _
  rw [ht₀, map_inv₀, map_sub, map_ofNat, D.hq_y1]

end JSubInv

section Cusps

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O]

/-- At the cusp `∞`, the `q`-expansion of `1 / (j - 1728)` is `X ^ 1` times a unit. -/
theorem infCuspEval_qint_jSubInv {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0 : IsUnit (1 - X ^ 0 * C ζ))
    (t₀ : A₀Of O (by omega : 4 ≤ M') hM') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    let _ : Algebra (A₀Of O (by omega : 4 ≤ M') hM') (LOf O hb (by omega : 4 ≤ M')) :=
      (a₀ToLOf O hb (by omega) hM').toAlgebra
    a₀ToLOf O hb (by omega) hM' t₀ =
      ((lOfEquiv O hb (by omega)).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728)⁻¹ →
    ∃ w : PowerSeries O, IsUnit w ∧
      (infCuspEval O hb hM'5 hM' hϖ hζ h0).q_int
        (algebraMap _ (integralClosure _ _) t₀) = X ^ 1 * w := by
  intro _ hN4 _ _ ht₀
  have hj := j_sub_1728_inv_tateCurvePowO O (by omega : 1 ≠ 0)
  obtain ⟨w, hw, -, hinv⟩ := hj
  refine ⟨w, hw, CuspEvalData.q_int_of_jSubInv O _ t₀ _ ht₀ ?_⟩
  let h_ex := infTateExactOrder O hb hM'5 hζ h0
  have _ := isElliptic_tateCurvePowO_frac O (by omega : 1 ≠ 0)
  have hgj := (yOneHomOfExactOrder (k0ToFracPowO O) hN4 _ (.some _ _ h_ex.choose)
    h_ex.choose_spec).2.2
  exact (congrArg (fun z ↦ (z - 1728)⁻¹) hgj).trans hinv

/-- At the cusp `γ_b • ∞`, the `q`-expansion of `1 / (j - 1728)` is `X ^ M'` times a unit. -/
theorem gamCuspEval_qint_jSubInv {b M' : ℕ} [NeZero M'] (hb : 1 ≤ b) (hM'5 : 5 ≤ M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))]
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0 : IsUnit (1 - X ^ 1 * C ζ))
    (t₀ : A₀Of O (by omega : 4 ≤ M') hM') :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4 : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans (by omega) (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4
    let _ : Algebra (A₀Of O (by omega : 4 ≤ M') hM') (LOf O hb (by omega : 4 ≤ M')) :=
      (a₀ToLOf O hb (by omega) hM').toAlgebra
    a₀ToLOf O hb (by omega) hM' t₀ =
      ((lOfEquiv O hb (by omega)).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _
        (jUniv (FractionRing O) (2 ^ b * M'))) - 1728)⁻¹ →
    ∃ w : PowerSeries O, IsUnit w ∧
      (gamCuspEval O hb hM'5 hM' hϖ hζ h0).q_int
        (algebraMap _ (integralClosure _ _) t₀) = X ^ M' * w := by
  intro _ hN4 _ _ ht₀
  have hj := j_sub_1728_inv_tateCurvePowO O (by omega : M' ≠ 0)
  obtain ⟨w, hw, -, hinv⟩ := hj
  refine ⟨w, hw, CuspEvalData.q_int_of_jSubInv O _ t₀ _ ht₀ ?_⟩
  let h_ex := gamTateExactOrder O hb hM'5 hζ h0
  have _ := isElliptic_tateCurvePowO_frac O (by omega : M' ≠ 0)
  have hgj := (yOneHomOfExactOrder (k0ToFracPowO O) hN4 _ (.some _ _ h_ex.choose)
    h_ex.choose_spec).2.2
  exact (congrArg (fun z ↦ (z - 1728)⁻¹) hgj).trans hinv

end Cusps

end Lib.HilbertModularForms.Geometry.Classical.X1
