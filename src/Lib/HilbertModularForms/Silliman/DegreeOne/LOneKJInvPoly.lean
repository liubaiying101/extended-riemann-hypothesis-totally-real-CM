module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFieldEmb
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKPolyDescent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDVRValBase
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKSymProd
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext

/-!
# Level-1 `j⁻¹` Polynomial Recognition (`g = 1`)

Proves `levelOne_jInv_poly_of_poles_and_order`: a meromorphic function `G` on `X(1)` holomorphic
away from `j = 0`, regular at `∞`, and with `q`-coefficients in `ℚ(ζ_m)` is a polynomial in `j⁻¹`
with coefficients in `ℚ(ζ_m)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section JInvPoly

theorem levelOne_jInv_poly_of_poles_and_order {m : ℕ} [NeZero m]
    (G : MeromorphicFunction psl2zToPSL2R.range.CompactifiedQuotient)
    (hG_hol : ∀ τ : ℍ, ModularForm.j τ ≠ 0 → G (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hG_ord : ∀ k : ℤ, k < 0 → (laurentQExpansion ModularGroup.cuspDatumInfty G).coeff k = 0)
    (hG_km : G ∈ coeffSubfield ModularGroup.cuspDatumInfty (Subfield.closure {z : ℂ | z ^ m = 1})) :
    ∃ q : Polynomial (CyclotomicField m ℚ),
      Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹) (q.map (cyclotomicFieldToComplex m)) = G := by
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  let r := ModularGroup.jRatFuncEquiv.symm G
  have hden_roots : ∀ z : ℂ, r.denom.IsRoot z → z = 0 := by
    intro z hz
    by_contra hz0
    obtain ⟨τ, hτ⟩ := ModularForm.j_surjective z
    have hP : r.num.eval (ModularForm.j τ) ≠ 0 := by
      simpa [hτ ▸ hz.eq_zero] using
        Polynomial.aeval_ne_zero_of_isCoprime r.isCoprime_num_denom (ModularForm.j τ)
    have hj : ModularGroup.jMeromorphicFunction (ofQuotient (Quotient.mk _ τ)) = ModularForm.j τ := by
      simp
    have hmul : G * Polynomial.aeval ModularGroup.jMeromorphicFunction r.denom =
        Polynomial.aeval ModularGroup.jMeromorphicFunction r.num := by
      have h := ModularGroup.jRatFuncEquiv_apply r
      rw [AlgEquiv.apply_symm_apply] at h
      rw [h, div_mul_cancel₀ _ (ModularGroup.aeval_jMeromorphicFunction_ne_zero r.denom_ne_zero)]
    have hval := congrArg (· (ofQuotient (Quotient.mk _ τ))) hmul
    rw [MeromorphicFunction.mul_apply_of_eq_coe
        (MeromorphicFunction.coe_finitePart (hG_hol τ (hτ ▸ hz0))).symm
        (MeromorphicFunction.aeval_apply_of_eq_coe hj _),
      MeromorphicFunction.aeval_apply_of_eq_coe hj, hτ, hz.eq_zero, mul_zero] at hval
    exact hP (OnePoint.coe_injective (by simpa [hτ] using hval.symm))
  let D := r.denom.natDegree
  have hsplits : r.denom.Splits := IsAlgClosed.splits r.denom
  have hcard : r.denom.roots.card = D := Polynomial.splits_iff_card_roots.mp hsplits
  have hroots_eq : r.denom.roots = Multiset.replicate D (0 : ℂ) := by
    rw [← hcard, Multiset.eq_replicate]
    exact ⟨rfl, fun z hz ↦ hden_roots z ((Polynomial.mem_roots r.denom_ne_zero).mp hz)⟩
  have hdenom_eq : r.denom = Polynomial.X ^ D := by
    have h1 := hsplits.eq_prod_roots_of_monic r.monic_denom
    rw [hroots_eq] at h1
    simpa [Polynomial.C_0] using h1
  have hG_mul : G * ModularGroup.jMeromorphicFunction ^ D =
      Polynomial.aeval ModularGroup.jMeromorphicFunction r.num := by
    have h := ModularGroup.jRatFuncEquiv_apply r
    rw [AlgEquiv.apply_symm_apply, hdenom_eq, map_pow, Polynomial.aeval_X] at h
    have hj_ne : ModularGroup.jMeromorphicFunction ≠ 0 := by
      simpa using ModularGroup.aeval_jMeromorphicFunction_ne_zero Polynomial.X_ne_zero
    rw [h, div_mul_cancel₀ _ (pow_ne_zero D hj_ne)]
  have hnum_deg : r.num.natDegree ≤ D := by
    by_contra hlt
    push Not at hlt
    let m₀ := r.num.natDegree
    have hnum0 : r.num ≠ 0 := fun h0 ↦ by simp [h0] at hlt
    have hexp := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (-(m₀ : ℤ)))
      (congrArg (laurentQExpansion ModularGroup.cuspDatumInfty) hG_mul)
    have hlhs : (laurentQExpansion ModularGroup.cuspDatumInfty
        (G * ModularGroup.jMeromorphicFunction ^ D)).coeff (-(m₀ : ℤ)) = 0 := by
      rw [map_mul, map_pow, HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = -(m₀ : ℤ) := (Finset.mem_antidiagonal.mp hx).2.2
      by_cases hx1 : x.1 < 0
      · rw [hG_ord x.1 hx1, zero_mul]
      · have hx2 : x.2 < -(D : ℤ) := by omega
        rw [ModularGroup.laurentQExpansion_jMeromorphicFunction, (j_pow_coeff_info D).2.1 x.2 hx2,
          mul_zero]
    have hrhs : (laurentQExpansion ModularGroup.cuspDatumInfty
        (Polynomial.aeval ModularGroup.jMeromorphicFunction r.num)).coeff (-(m₀ : ℤ)) =
        r.num.coeff m₀ := by
      rw [laurentQExpansion_aeval, Polynomial.eval₂_eq_sum_range]
      let cHom : LaurentSeries ℂ →+ ℂ :=
        { toFun := fun f ↦ f.coeff (-(m₀ : ℤ)), map_zero' := HahnSeries.coeff_zero,
          map_add' := fun _ _ ↦ HahnSeries.coeff_add }
      change cHom (∑ t ∈ Finset.range (m₀ + 1), _) = r.num.coeff m₀
      rw [map_sum]
      have hterm : ∀ t ∈ Finset.range (m₀ + 1),
          cHom (HahnSeries.C (r.num.coeff t) *
            laurentQExpansion ModularGroup.cuspDatumInfty ModularGroup.jMeromorphicFunction ^ t) =
            if t = m₀ then r.num.coeff m₀ else 0 := fun t ht ↦ by
        change (HahnSeries.C (r.num.coeff t) *
          (laurentQExpansion ModularGroup.cuspDatumInfty ModularGroup.jMeromorphicFunction ^ t)).coeff
          (-(m₀ : ℤ)) = _
        rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero,
          ModularGroup.laurentQExpansion_jMeromorphicFunction]
        by_cases htm : t = m₀
        · subst htm; rw [ite_eq_left rfl, (j_pow_coeff_info m₀).1, mul_one]
        · have ht_lt : t < m₀ := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)) htm
          rw [ite_eq_right htm, (j_pow_coeff_info t).2.1 (-(m₀ : ℤ)) (by omega), mul_zero]
      rw [Finset.sum_congr rfl hterm]
      simp
    rw [hlhs, hrhs] at hexp
    exact Polynomial.leadingCoeff_ne_zero.mpr hnum0 hexp.symm
  have hnum_km : Polynomial.aeval ModularGroup.jMeromorphicFunction r.num ∈
      coeffSubfield ModularGroup.cuspDatumInfty Km := by
    rw [← hG_mul]
    exact Subfield.mul_mem _ hG_km
      (Subfield.pow_mem _ (ModularGroup.jMeromorphicFunction_mem_coeffSubfield Km) D)
  obtain ⟨pK, qK, hqK, hrat⟩ := ModularGroup.mem_coeffSubfield_cuspDatumInfty_iff.mp hnum_km
  obtain ⟨rK, hrK⟩ := poly_map_mem_subfield_of_aeval_j_mem Km r.num pK qK hqK hrat
  let qK' : Polynomial Km :=
    ∑ i ∈ Finset.range (D + 1), Polynomial.C (rK.coeff (D - i)) * Polynomial.X ^ i
  let qCyc : Polynomial (CyclotomicField m ℚ) :=
    qK'.map ((cyclotomicFieldComplexEquiv m).symm.toRingHom)
  refine ⟨qCyc, ?_⟩
  have hqCyc : qCyc.map (cyclotomicFieldToComplex m) = qK'.map Km.subtype := by
    rw [Polynomial.map_map]
    congr 1
    ext ⟨z, hz⟩
    exact congrArg Subtype.val ((cyclotomicFieldComplexEquiv m).apply_symm_apply ⟨z, hz⟩)
  rw [hqCyc]
  have hj_ne : ModularGroup.jMeromorphicFunction ≠ 0 := by
    simpa using ModularGroup.aeval_jMeromorphicFunction_ne_zero Polynomial.X_ne_zero
  have hjD_ne : ModularGroup.jMeromorphicFunction ^ D ≠ 0 := pow_ne_zero D hj_ne
  refine mul_right_cancel₀ hjD_ne ?_
  rw [hG_mul]
  change (qK'.map Km.subtype).eval₂ (algebraMap ℂ _) (ModularGroup.jMeromorphicFunction⁻¹) *
      ModularGroup.jMeromorphicFunction ^ D = _
  rw [Polynomial.eval₂_map, Polynomial.eval₂_eq_sum_range]
  simp only [RingHom.comp_apply]
  have hsum : (∑ i ∈ Finset.range (qK'.natDegree + 1),
      algebraMap ℂ _ (Km.subtype (qK'.coeff i)) * (ModularGroup.jMeromorphicFunction⁻¹) ^ i) =
      ∑ i ∈ Finset.range (D + 1),
        algebraMap ℂ _ (r.num.coeff (D - i)) * (ModularGroup.jMeromorphicFunction⁻¹) ^ i := by
    have hdeg_le : qK'.natDegree ≤ D := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg_le)) fun i _ hi ↦ ?_).trans
      (Finset.sum_congr rfl fun i hi ↦ ?_)
    · have hi_gt : qK'.natDegree < i := by
        simp only [Finset.mem_range, not_lt] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, map_zero, map_zero, zero_mul]
    · have hi_lt : i < D + 1 := Finset.mem_range.mp hi
      have hqi : qK'.coeff i = rK.coeff (D - i) := by
        dsimp only [qK']
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp [Polynomial.lcoeff_apply, Finset.sum_ite_eq, hi_lt]
      rw [hqi, ← hrK, Polynomial.coeff_map]
  rw [hsum, Finset.sum_mul]
  have hterm : ∀ i ∈ Finset.range (D + 1),
      (algebraMap ℂ _ (r.num.coeff (D - i)) * (ModularGroup.jMeromorphicFunction⁻¹) ^ i) *
        ModularGroup.jMeromorphicFunction ^ D =
      algebraMap ℂ _ (r.num.coeff (D - i)) * ModularGroup.jMeromorphicFunction ^ (D - i) := by
    intro i hi
    have hi_le : i ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, inv_pow, ← pow_sub_mul_pow ModularGroup.jMeromorphicFunction hi_le,
      mul_comm (ModularGroup.jMeromorphicFunction ^ (D - i)),
      inv_mul_cancel_left₀ (pow_ne_zero i hj_ne)]
  have href := Finset.sum_range_reflect
    (fun k ↦ algebraMap ℂ _ (r.num.coeff k) * ModularGroup.jMeromorphicFunction ^ k) (D + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [Finset.sum_congr rfl hterm, href, Polynomial.aeval_eq_sum_range]
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnum_deg)) fun t _ ht ↦ ?_).symm
  have htc : r.num.coeff t = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by
    simp only [Finset.mem_range, not_lt] at ht; omega)
  rw [htc, map_zero, zero_mul]

end JInvPoly

end Lib.HilbertModularForms.Silliman.DegreeOne
