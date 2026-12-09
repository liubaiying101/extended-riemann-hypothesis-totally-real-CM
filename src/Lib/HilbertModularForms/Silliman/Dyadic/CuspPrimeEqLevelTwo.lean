module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.TateCuspMaps
public import Lib.HilbertModularForms.Silliman.Dyadic.CuspPrimeEqCubic
import Lib.HilbertModularForms.Silliman.Dyadic.CuspJSubInvQExp
import Lib.HilbertModularForms.Silliman.Dyadic.LevelTwoGenerator
import Lib.HilbertModularForms.Silliman.Dyadic.TwoTorsionTwist
import Mathlib.RingTheory.SimpleRing.Principal

/-!
# `𝔓_∞ = 𝔓_{γ₁ · ∞}` at Level `2 M'`

At level `2 M'` (`b = 1`), the cusp primes `qInf⁻¹(C ϖ)` and `qGam⁻¹(C ϖ)` of
`integralClosure A₀ L₁` coincide (`cusp_primes_eq_levelTwo`). The generator `w` of
`L₁ / Frac A₀` (`exists_levelTwo_generator`) satisfies `(w + 1) w² = 64 t (9 w + 1)` with
`t = 1/(j - 1728) ∈ A₀`, its cusp expansions satisfy `64 ∣ q(w) + 1` because `q(t) = X^e · unit`
with `e ∈ {1, M'}` odd (`dvd_add_one_of_twistCubic`), and `comap_eq_of_cubic_generator` applies.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open IsLocalRing PowerSeries Lib.HilbertModularForms.Silliman.Dyadic

section LevelTwoCusps

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[2] O]
  [Module.Finite ℤ_[2] O] [CharZero O] [IsAdicComplete (maximalIdeal O) O]

omit [IsAdicComplete (maximalIdeal O) O] in
/-- Cusp hypotheses for a cusp evaluation with `q(t) = X^e · unit`, `e` odd. -/
theorem cubicCuspHyp_of_cuspEval {M' : ℕ} [NeZero M'] (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    (D : CuspEvalData O (le_refl 1) hM'4 hM' ϖ) (t₀ : A₀Of O hM'4 hM')
    {e : ℕ} (he : Odd e) (w : PowerSeries O) (hw : IsUnit w) :
    letI : Algebra (A₀Of O hM'4 hM') (LOf O (le_refl 1) hM'4) :=
      (a₀ToLOf O (le_refl 1) hM'4 hM').toAlgebra
    ∀ W : integralClosure (A₀Of O hM'4 hM') (LOf O (le_refl 1) hM'4),
      W ^ 3 + W ^ 2 - 576 * algebraMap _ _ t₀ * W - 64 * algebraMap _ _ t₀ = 0 →
      D.q_int (algebraMap _ _ t₀) = X ^ e * w →
      CubicCuspHyp (algebraMap (A₀Of O hM'4 hM')
        (integralClosure (A₀Of O hM'4 hM') (LOf O (le_refl 1) hM'4)))
        (algebraMap O (A₀Of O hM'4 hM') ϖ) ϖ D.q_int W := by
  intro W hW hqt
  refine ⟨D.hq_ϖ, fun r ↦ ?_, ?_⟩
  · have h := congrArg (r ∈ ·) D.h𝔓_comap
    simpa only [Ideal.mem_comap, eq_iff_iff] using h
  · have hq := congrArg D.q_int hW
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, map_zero, hqt] at hq
    obtain ⟨u, hu⟩ := dvd_add_one_of_twistCubic he hw rfl hq
    obtain ⟨c, hc⟩ := uniformizer_dvd_two_of_padic O hϖ
    rw [map_add, map_one, hu, Ideal.mem_span_singleton]
    refine ⟨C (c ^ 6 * ϖ ^ 5) * u, ?_⟩
    rw [← mul_assoc, ← map_mul, show ϖ * (c ^ 6 * ϖ ^ 5) = (ϖ * c) ^ 6 by ring, ← hc, map_pow,
      map_ofNat]
    norm_num

/-- **`𝔓_∞ = 𝔓_{γ₁·∞}` at level `2 M'`.** -/
theorem cusp_primes_eq_levelTwo {M' : ℕ} [NeZero M'] (hM'5 : 5 ≤ M') (hM'odd : Odd M')
    (hM' : IsUnit (M' : O)) [IsDomain (yOneBaseRing O M')] {ϖ : O} (hϖ : Irreducible ϖ)
    [DecidableEq (FractionRing (PowerSeries O))] {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ 1 * M'))
    (h0 : IsUnit (1 - X ^ 0 * C ζ)) (h0_gam : IsUnit (1 - X ^ 1 * C ζ)) :
    let _ : Algebra (A₀Of O (by omega : 4 ≤ M') hM') (LOf O (le_refl 1) (by omega : 4 ≤ M')) :=
      (a₀ToLOf O (le_refl 1) (by omega) hM').toAlgebra
    Ideal.comap (infCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0).q_int (Ideal.span {C ϖ}) =
      Ideal.comap (gamCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0_gam).q_int
        (Ideal.span {C ϖ}) := by
  intro _
  have hM'4 : 4 ≤ M' := by omega
  obtain ⟨t₀, ht₀⟩ := exists_A₀_jSubInv O (le_refl 1) hM'4 hM'
  obtain ⟨w, hcubic, hgen⟩ := exists_levelTwo_generator O hM'4 hM'5 hM'odd hM' t₀ ht₀
  let A₀ := A₀Of O hM'4 hM'
  let L := LOf O (le_refl 1) hM'4
  let ι := algebraMap A₀ (integralClosure A₀ L)
  have hwint : IsIntegral A₀ w := by
    refine ⟨Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C (576 * t₀) * Polynomial.X -
      Polynomial.C (64 * t₀), by monicity!, ?_⟩
    simp only [Polynomial.eval₂_sub, Polynomial.eval₂_add, Polynomial.eval₂_mul,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul, map_ofNat,
      Polynomial.eval₂_ofNat]
    exact hcubic
  let W : integralClosure A₀ L := ⟨w, hwint⟩
  have hWc : W ^ 3 + W ^ 2 - 576 * ι t₀ * W - 64 * ι t₀ = 0 := by
    apply Subtype.val_injective
    change w ^ 3 + w ^ 2 - 576 * a₀ToLOf O (le_refl 1) hM'4 hM' t₀ * w -
      64 * a₀ToLOf O (le_refl 1) hM'4 hM' t₀ = 0
    exact hcubic
  obtain ⟨wi, hwi, hqi⟩ := infCuspEval_qint_jSubInv O (le_refl 1) hM'5 hM' hϖ hζ h0 t₀ ht₀
  obtain ⟨wg, hwg, hqg⟩ := gamCuspEval_qint_jSubInv O (le_refl 1) hM'5 hM' hϖ hζ h0_gam t₀ ht₀
  have h₁ := cubicCuspHyp_of_cuspEval O hM'4 hM' hϖ _ t₀ odd_one wi hwi W hWc hqi
  have h₂ := cubicCuspHyp_of_cuspEval O hM'4 hM' hϖ _ t₀ hM'odd wg hwg W hWc hqg
  obtain ⟨c, hc⟩ := uniformizer_dvd_two_of_padic O hϖ
  let pγ : Polynomial A₀ :=
    Polynomial.C (algebraMap O A₀ (c ^ 6 * ϖ ^ 5) * t₀) * (Polynomial.C 9 * Polynomial.X + 1)
  have hrel : (W + 1) * W ^ 2 = ι (algebraMap O A₀ ϖ) * pγ.eval₂ ι W := by
    have h64 : ι (algebraMap O A₀ ϖ) * ι (algebraMap O A₀ (c ^ 6 * ϖ ^ 5)) = 64 := by
      rw [← map_mul, ← map_mul, show ϖ * (c ^ 6 * ϖ ^ 5) = (ϖ * c) ^ 6 by ring, ← hc, map_pow,
        map_pow, map_ofNat, map_ofNat]
      norm_num
    simp only [pγ, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_add,
      Polynomial.eval₂_X, Polynomial.eval₂_one]
    rw [map_mul ι (algebraMap O A₀ (c ^ 6 * ϖ ^ 5)) t₀, ← mul_assoc, ← mul_assoc, h64, map_ofNat]
    linear_combination hWc
  have hq₁ : Function.Injective (infCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0).q_int := by
    intro z z' h
    apply Subtype.val_injective
    apply (infCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0).q_L.injective
    rw [← (infCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0).hq_compat,
      ← (infCuspEval O (le_refl 1) hM'5 hM' hϖ hζ h0).hq_compat, h]
  have hgen' (x : integralClosure A₀ L) :
      ∃ s : A₀, ι s ≠ 0 ∧ ∃ p : Polynomial A₀, ι s * x = p.eval₂ ι W := by
    obtain ⟨s, hs, p, hsp⟩ := hgen x.1
    refine ⟨s, fun h ↦ hs (congrArg Subtype.val h), p,
      Subtype.val_injective ?_⟩
    have hval := Polynomial.hom_eval₂ p ι (integralClosure A₀ L).val.toRingHom W
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at hval
    rw [Subalgebra.coe_mul, hval]
    exact hsp
  exact comap_eq_of_cubic_generator hϖ h₁ h₂ hq₁ pγ hrel hgen'

end LevelTwoCusps

end Lib.HilbertModularForms.Geometry.Classical.X1
