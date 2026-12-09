module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ForgetTateCoeffs
import Lib.HilbertModularForms.Silliman.Dyadic.ForgetTateCoeffsGen
import Lib.HilbertModularForms.Silliman.Dyadic.TateGenTwist
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma

/-!
# A Cubic Generator of `L₁ = K(Y₁(2 M'))` over `Frac A₀`

At level `2 M'` (`b = 1`), let `E = E(a, c)` be the universal Tate normal form over
`L₁ = LOf O 1 M'`, `T = M' (0, 0)` its `2`-torsion point and `w = twistXFour E (x T)`. Then
* `w³ + w² - 576 t w - 64 t = 0` with `t = 1/(j - 1728) ∈ A₀` (so `w` is integral over `A₀`), and
* every `z ∈ L₁` satisfies `s z = p(w)` with `0 ≠ s ∈ A₀`, `p ∈ A₀[X]` (`L₁ = Frac(A₀)(w)`),

(`exists_levelTwo_generator`), using the forget-map compatibility `yOneForgetDyadic_tateCoeffs` and
`tateCoeffs_mem_adjoin_twist`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open WeierstrassCurve WeierstrassCurve.Affine IntermediateField TauCeti Polynomial
open Lib.HilbertModularForms.Silliman.Dyadic

section LevelTwo

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
  [CharZero O] {M' : ℕ} [NeZero M']

/-- `lOfBaseHom` on `O` agrees with `a₀ToLOf`. -/
lemma a₀ToLOf_algebraMap_O {b : ℕ} (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] (r : O) :
    a₀ToLOf O hb hM'4 hM' (algebraMap O (A₀Of O hM'4 hM') r) =
      lOfBaseHom O hb hM'4 (algebraMap O (FractionRing O) r) := by
  dsimp only [a₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have h2 : algebraMap (A₀Of O hM'4 hM') (xOneField O M') (algebraMap O (A₀Of O hM'4 hM') r) =
      algebraMap (yOneBaseRing O M') (xOneField O M') (baseToYOneRingHom O M' r) := rfl
  rw [h2, baseChangeFracIso_algebraMap, baseChangeYOneRingHom_comp_base,
    fracForgetDyadicRingHom_algebraMap, yOneForgetDyadicRingHom_comp_base]
  rfl

/-- **Cubic generator of `L₁` over `Frac A₀`.** -/
theorem exists_levelTwo_generator (hM'4 : 4 ≤ M') (hM'5 : 5 ≤ M') (hM'odd : Odd M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] (t₀ : A₀Of O hM'4 hM') :
    let : NeZero (2 ^ 1 * M') := dyadicMul_neZero 1 M'
    have hN4 : 4 ≤ 2 ^ 1 * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) 1))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ 1 * M')) :=
      isIntegral_yOne_fracBase O hN4
    a₀ToLOf O (le_refl 1) hM'4 hM' t₀ =
      ((lOfEquiv O (le_refl 1) hM'4).symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ 1 * M'))
        _ (jUniv (FractionRing O) (2 ^ 1 * M'))) - 1728)⁻¹ →
    ∃ w : LOf O (le_refl 1) hM'4,
      w ^ 3 + w ^ 2 - 576 * a₀ToLOf O (le_refl 1) hM'4 hM' t₀ * w -
        64 * a₀ToLOf O (le_refl 1) hM'4 hM' t₀ = 0 ∧
      ∀ z : LOf O (le_refl 1) hM'4, ∃ s : A₀Of O hM'4 hM',
        a₀ToLOf O (le_refl 1) hM'4 hM' s ≠ 0 ∧ ∃ p : Polynomial (A₀Of O hM'4 hM'),
          a₀ToLOf O (le_refl 1) hM'4 hM' s * z = p.eval₂ (a₀ToLOf O (le_refl 1) hM'4 hM') w := by
  intro _ hN4 _ ht₀
  classical
  let hb : 1 ≤ 1 := le_refl 1
  let K₀ := FractionRing O
  let N := 2 ^ 1 * M'
  have _ : IsDomain (yOneBaseRing K₀ M') := isIntegral_yOne_fracBase O hM'4
  let A₀ := A₀Of O hM'4 hM'
  let L := LOf O hb hM'4
  let K := FractionRing A₀
  let _ : Algebra K L := (fracA₀ToLOf O hb hM'4 hM').toAlgebra
  let _ : Algebra A₀ L := (a₀ToLOf O hb hM'4 hM').toAlgebra
  have hsc : IsScalarTower A₀ K L := isScalarTower_A₀_frac_LOf O hb hM'4 hM'
  have _ : IsFractionRing A₀ (xOneField O M') := isFractionRing_A₀Of O hM'4 hM'
  let gL : yOneBaseRing K₀ N →+* L :=
    (lOfEquiv O hb hM'4).symm.toRingHom.comp (algebraMap _ (xOneField K₀ N))
  have hgL_inj : Function.Injective gL :=
    (lOfEquiv O hb hM'4).symm.injective.comp (IsFractionRing.injective _ _)
  let XA : WeierstrassCurve.UniversalTate.Ring :=
    algebraMap (MvPolynomial (Fin 2) ℤ) _ (MvPolynomial.X 0)
  let XB : WeierstrassCurve.UniversalTate.Ring :=
    algebraMap (MvPolynomial (Fin 2) ℤ) _ (MvPolynomial.X 1)
  set a := gL (yOneTateHom K₀ hN4 XA) with ha
  set c := gL (yOneTateHom K₀ hN4 XB) with hc_def
  obtain ⟨hc, hX⟩ := PointedWeierstrassCurve.mem_tateNormalFormExactOrder_iff.mp
    (yOneTateCoeffs_mem_exactOrder K₀ hN4 gL)
  rw [PointedWeierstrassCurve.tateNormalForm_def] at hX
  obtain ⟨hell, hord⟩ := (PointedWeierstrassCurve.mem_exactOrder_iff _).mp hX
  have hord' : addOrderOf (Point.some 0 0 (nonsingular_tateNormalForm_zero a hc) :
      (WeierstrassCurve.tateNormalForm a c).toAffine.Point) = 2 * M' := by
    rw [← pow_one 2]; exact hord
  set E := WeierstrassCurve.tateNormalForm a c with hE
  have _ : E.IsElliptic := hell
  have hj : gL (jUniv K₀ N) = E.j := yOneTate_jUniv K₀ hN4 gL
  have hΔ : E.Δ ≠ 0 := hell.isUnit.ne_zero
  have hpoly := injective_polyEval_jSub K₀ O (algebraMap O K₀) hN4
  have hjE : E.j = E.c₄ ^ 3 / E.Δ := by
    rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', div_eq_inv_mul]
  have hc6 : E.c₆ ≠ 0 := by
    intro h0
    have hj1728 : E.j = 1728 := by
      rw [hjE, div_eq_iff hΔ, ← sub_eq_zero]; linear_combination -E.c_relation + h0 * E.c₆
    have : (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728)) X = 0 := by
      apply hgL_inj
      rw [coe_eval₂RingHom, eval₂_X, map_sub, hj, hj1728, map_zero, map_ofNat, sub_self]
    exact Polynomial.X_ne_zero (hpoly (this.trans (map_zero _).symm))
  have hc4 : E.c₄ ≠ 0 := by
    intro h0
    have hj0 : E.j = 0 := by rw [hjE, h0]; simp
    have : (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728)) X =
        (Polynomial.eval₂RingHom (baseToYOneRingHom K₀ N) (jUniv K₀ N - 1728)) (C (-1728)) := by
      apply hgL_inj
      simp only [coe_eval₂RingHom, eval₂_X, map_sub, map_neg, map_ofNat, hj, hj0]
      ring
    have := congrArg Polynomial.natDegree (hpoly this)
    simp at this
  -- forget-map compatibility and the `K`-model
  have hK (y : yOneBaseRing K₀ M') : ∃ k : K, algebraMap K L k =
      gL (yOneForgetDyadicRingHom K₀ hb hM'4 y) := by
    let eFrac : K ≃+* xOneField O M' :=
      (FractionRing.algEquiv A₀ (xOneField O M')).toRingEquiv
    refine ⟨eFrac.symm ((baseChangeFracIso O hM'4 hM').symm (algebraMap _ _ y)), ?_⟩
    show fracA₀ToLOf O hb hM'4 hM' _ = _
    simp only [fracA₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    change (lOfEquiv O hb hM'4).symm (fracForgetDyadicRingHom O hb hM'4
      ((baseChangeFracIso O hM'4 hM') (eFrac (eFrac.symm _)))) = _
    rw [eFrac.apply_symm_apply, RingEquiv.apply_symm_apply, fracForgetDyadicRingHom_algebraMap]
    rfl
  obtain ⟨a', ha'⟩ := hK (yOneTateHom K₀ hM'4 XA)
  obtain ⟨c', hc'⟩ := hK (yOneTateHom K₀ hM'4 XB)
  obtain ⟨hc'', hFC⟩ := yOneForgetDyadic_tateCoeffs K₀ hb hM'4 hN4 gL
  have hFC' : PointedWeierstrassCurve.tateNormalFormCoeffs
      ⟨E, 2 • Point.some 0 0 (nonsingular_tateNormalForm_zero a hc)⟩ =
      (algebraMap K L a', algebraMap K L c') := by
    rw [ha', hc']; exact hFC.symm
  have hinjO : Function.Injective ((lOfBaseHom O hb hM'4).comp (algebraMap O K₀)) := by
    rw [RingHom.coe_comp]
    exact (lOfBaseHom O hb hM'4).injective.comp (IsFractionRing.injective O K₀)
  have : CharZero L := (RingHom.charZero_iff hinjO).mp inferInstance
  obtain ⟨x, y, hxy, -, hψ, haS, hcS⟩ :=
    tateCoeffs_mem_adjoin_twist hM'odd hM'5 a' c' hc hord' hc4 hc6 hFC'
  set w := twistXFour E x with hw
  have htw : twistT E = a₀ToLOf O hb hM'4 hM' t₀ := by
    rw [ht₀]
    change E.Δ / E.c₆ ^ 2 = (gL (jUniv K₀ N) - 1728)⁻¹
    rw [hj, hjE]
    have hrel := E.c_relation
    have h1 : E.c₄ ^ 3 / E.Δ - 1728 = E.c₆ ^ 2 / E.Δ := by
      rw [eq_div_iff hΔ, sub_mul, div_mul_cancel₀ _ hΔ]; linear_combination -hrel
    rw [h1, inv_div]
  have hcubic := twistXFour_cubic E hc6 hψ
  rw [htw] at hcubic
  refine ⟨w, hcubic, ?_⟩
  -- generation: `L = K⟮w⟯`
  let S := K⟮w⟯
  have hbase (r : K₀) : gL (baseToYOneRingHom K₀ N r) ∈ S := by
    obtain ⟨o₁, o₂, ho₂, hr⟩ := IsFractionRing.div_surjective (A := O) r
    let φ : K₀ →+* L := gL.comp (baseToYOneRingHom K₀ N)
    have hO (o : O) : φ (algebraMap O K₀ o) ∈ S := by
      change lOfBaseHom O hb hM'4 (algebraMap O K₀ o) ∈ S
      rw [← a₀ToLOf_algebraMap_O O hb hM'4 hM' o]
      change algebraMap A₀ L (algebraMap O A₀ o) ∈ S
      rw [IsScalarTower.algebraMap_apply A₀ K L]
      exact IntermediateField.algebraMap_mem _ _
    change φ r ∈ S
    rw [← hr, map_div₀]
    exact div_mem (hO o₁) (hO o₂)
  have hΔS : IsUnit (WeierstrassCurve.tateNormalForm (⟨a, haS⟩ : S) ⟨c, hcS⟩).Δ := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ hΔ ?_
    have := congrArg (S.val : S →+* L) h0
    rwa [map_zero, ← WeierstrassCurve.map_Δ, map_tateNormalForm] at this
  have htate (t : WeierstrassCurve.UniversalTate.Ring) : gL (yOneTateHom K₀ hN4 t) ∈ S := by
    have hext : (S.val : S →+* L).comp (WeierstrassCurve.UniversalTate.lift hΔS) =
        gL.comp (yOneTateHom K₀ hN4) :=
      WeierstrassCurve.UniversalTate.Ring.ringHom_ext (by simp [XA, ha]) (by simp [XB, hc_def])
    rw [← RingHom.comp_apply, ← hext, RingHom.comp_apply]
    exact (WeierstrassCurve.UniversalTate.lift hΔS t).2
  have hall (z : L) : z ∈ S := by
    have hy (y : yOneBaseRing K₀ N) : gL y ∈ S := by
      refine Subring.closure_induction (fun u hu ↦ ?_) (by simp) (by simp)
        (fun u v _ _ hu hv ↦ by rw [map_add]; exact add_mem hu hv)
        (fun u _ hu ↦ by rw [map_neg]; exact neg_mem hu)
        (fun u v _ _ hu hv ↦ by rw [map_mul]; exact mul_mem hu hv)
        (yOneBaseRing_mem_closure K₀ hN4 y)
      rcases hu with ⟨r, rfl⟩ | ⟨t, rfl⟩
      · exact hbase r
      · exact htate t
    obtain ⟨p, q, _, hpq⟩ := IsFractionRing.div_surjective (A := yOneBaseRing K₀ N)
      (lOfEquiv O hb hM'4 z)
    have hz : z = gL p / gL q := by
      change z = (lOfEquiv O hb hM'4).symm (algebraMap _ _ p) /
        (lOfEquiv O hb hM'4).symm (algebraMap _ _ q)
      rw [← map_div₀, hpq, RingEquiv.symm_apply_apply]
    rw [hz]; exact div_mem (hy p) (hy q)
  -- clearing denominators
  have hint : IsIntegral K w := by
    refine ⟨X ^ 3 + X ^ 2 - C (576 * algebraMap A₀ K t₀) * X - C (64 * algebraMap A₀ K t₀),
      ?_, ?_⟩
    · monicity!
    · simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, map_mul,
        map_ofNat, eval₂_ofNat, ← IsScalarTower.algebraMap_apply]
      exact hcubic
  intro z
  have hz : z ∈ (K⟮w⟯).toSubalgebra := hall z
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at hz
  obtain ⟨p, rfl⟩ := hz
  obtain ⟨s, hs, hmap⟩ := IsLocalization.integerNormalization_spec (M := nonZeroDivisors A₀)
    (S := K) p
  refine ⟨s, ?_, IsLocalization.integerNormalization (nonZeroDivisors A₀) p, ?_⟩
  · change algebraMap A₀ L s ≠ 0
    rw [IsScalarTower.algebraMap_apply A₀ K L]
    exact (_root_.map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective A₀ K)).mpr
      (nonZeroDivisors.ne_zero hs))
  · change algebraMap A₀ L s * Polynomial.aeval w p =
      Polynomial.eval₂ (algebraMap A₀ L) w (IsLocalization.integerNormalization _ p)
    rw [show algebraMap A₀ L = (algebraMap K L).comp (algebraMap A₀ K) from
        IsScalarTower.algebraMap_eq A₀ K L, ← Polynomial.eval₂_map, hmap,
      ← IsScalarTower.algebraMap_smul K s p, Polynomial.eval₂_smul,
      Polynomial.aeval_def, RingHom.comp_apply]

end LevelTwo

end Lib.HilbertModularForms.Geometry.Classical.X1
