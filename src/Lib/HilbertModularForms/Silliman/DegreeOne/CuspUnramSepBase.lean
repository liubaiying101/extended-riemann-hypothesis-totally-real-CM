module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFieldEmb
public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramFricke
import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
import Lib.Speed
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NthRewrite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Holomorphic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic

/-!
# Integrality of `f_a / j` (`g = 1`)

Proves `fricke_div_j_isIntegral`: for any `a : Fin 2 → ZMod N`, `frickeModularFunction a / jMod N`
lies integrally over `Algebra.adjoin (CyclotomicField m ℚ) {(jModUnit)⁻¹}` inside
`modularFunctionField N`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
open scoped IntermediateField Matrix MatrixGroups ModularForm Real

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section FrickeIntegrality

private lemma prod_sub_C_laurent_coeff_eq_zero {N : ℕ} [NeZero N]
    (S : Finset (GL (Fin 2) (ZMod N))) (a : Fin 2 → ZMod N) :
    ∀ i : ℕ, ∀ t : ℤ, t < -((S.card - i : ℕ) * (N : ℤ)) →
      (laurentQExpansion (cuspDatumInftyGamma N)
        ((∏ γ ∈ S, (Polynomial.X - Polynomial.C
          (unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a)))).coeff i :
          MeromorphicFunction _)).coeff t = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    intro i t ht
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    simp only [Finset.card_empty, Nat.zero_sub, Nat.cast_zero, zero_mul, neg_zero] at ht
    split_ifs with hi
    · rw [Subfield.coe_one, map_one, HahnSeries.coeff_one]
      split_ifs with h0
      · subst h0; simp at ht
      · rfl
    · rw [Subfield.coe_zero, map_zero, HahnSeries.coeff_zero]
  | @insert γ S hγ ih =>
    intro i t ht
    rw [Finset.prod_insert hγ]
    rw [Finset.card_insert_of_notMem hγ] at ht
    set P := ∏ δ ∈ S, (Polynomial.X - Polynomial.C
      (unop (modularFunctionFieldGLAction N δ) (frickeModularFunction a)))
    set r := unop (modularFunctionFieldGLAction N γ) (frickeModularFunction a)
    have hr_vanish : ∀ s : ℤ, s < -(N : ℤ) →
        (laurentQExpansion (cuspDatumInftyGamma N) (r : MeromorphicFunction _)).coeff s = 0 := by
      have hr_eq : (r : MeromorphicFunction _) =
          frickeMeromorphicFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) := by
        dsimp only [r]
        rw [unop_modularFunctionFieldGLAction_frickeModularFunction, coe_frickeModularFunction]
      rw [hr_eq]
      obtain ⟨Q, hQ, _⟩ := laurentQExpansion_fricke_eq_single_mul
        (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N)))
      rw [hQ]
      intro s hs
      rw [HahnSeries.coeff_single_mul, one_mul]
      let k : ℕ := (-(s - -(N : ℤ)) - 1).toNat
      have hk : s - -(N : ℤ) = Int.negSucc k := by omega
      rw [hk]; exact coeff_ofPowerSeries_neg Q k
    have hsub : (Polynomial.X - Polynomial.C r) * P =
        Polynomial.X * P - Polynomial.C r * P := sub_mul _ _ _
    have ht2 : (laurentQExpansion (cuspDatumInftyGamma N)
        ((r * P.coeff i : modularFunctionField N) : MeromorphicFunction _)).coeff t = 0 := by
      by_cases hS : S.card < i
      · have hP_deg : P.natDegree ≤ S.card := by
          refine (Polynomial.natDegree_prod_le S _).trans ?_
          have hle := Finset.sum_le_card_nsmul S (fun δ ↦ (Polynomial.X - Polynomial.C
            (unop (modularFunctionFieldGLAction N δ) (frickeModularFunction a))).natDegree) 1
            fun _ _ ↦ Polynomial.natDegree_X_sub_C_le _
          simpa only [smul_eq_mul, mul_one] using hle
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hS), mul_zero,
          Subfield.coe_zero, map_zero, HahnSeries.coeff_zero]
      · have hi_le : i ≤ S.card := not_lt.mp hS
        rw [Subfield.coe_mul, map_mul, HahnSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum_t := (Finset.mem_antidiagonal.mp hx).2.2
        by_cases hx1 : x.1 < -(N : ℤ)
        · rw [hr_vanish x.1 hx1, zero_mul]
        · have hx2 : x.2 < -((S.card - i : ℕ) * (N : ℤ)) := by
            have hx1_le : -(N : ℤ) ≤ x.1 := not_lt.mp hx1
            have hmul_eq : ((S.card + 1 - i : ℕ) : ℤ) * (N : ℤ) =
                ((S.card - i : ℕ) : ℤ) * (N : ℤ) + (N : ℤ) := by
              rw [show S.card + 1 - i = (S.card - i) + 1 by omega]
              push_cast
              ring
            linarith
          rw [ih i x.2 hx2, mul_zero]
    rw [hsub, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    cases i with
    | zero =>
      rw [Polynomial.coeff_X_mul_zero, Subfield.coe_sub, Subfield.coe_zero, zero_sub,
        map_neg, HahnSeries.coeff_neg, ht2, neg_zero]
    | succ j =>
      rw [Polynomial.coeff_X_mul, Subfield.coe_sub, map_sub, HahnSeries.coeff_sub,
        ht2, sub_zero]
      have ht1 : t < -((S.card - j : ℕ) * (N : ℤ)) := by
        have : S.card + 1 - (j + 1) = S.card - j := by omega
        rwa [this] at ht
      exact ih j t ht1

/-- Every `frickeModularFunction a / jMod N` is integral over
`Algebra.adjoin (CyclotomicField m ℚ) {(jModUnit)⁻¹}` inside `modularFunctionField N`. -/
theorem fricke_div_j_isIntegral {N m : ℕ} [NeZero N] [NeZero m] (hmN : m ∣ N)
    (a : Fin 2 → ZMod N) :
    let cycToMod : CyclotomicField m ℚ →+* modularFunctionField N :=
      (LOneK N m hmN).subtype.comp (cycFieldToLOneK hmN)
    let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := cycToMod.toAlgebra
    IsIntegral (Algebra.adjoin (CyclotomicField m ℚ)
        {((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1})
      (⟨frickeMeromorphicFunction a, frickeMeromorphicFunction_mem_modularFunctionField a⟩ /
        jMod N) := by
  intro cycToMod
  let _ : Algebra (CyclotomicField m ℚ) (modularFunctionField N) := cycToMod.toAlgebra
  let f : (Fin 2 → ZMod N) → modularFunctionField N := frickeModularFunction
  let P : Polynomial (modularFunctionField N) :=
    ∏ γ : GL (Fin 2) (ZMod N), (Polynomial.X - Polynomial.C (unop (modularFunctionFieldGLAction N γ) (f a)))
  have hP_mon : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = Fintype.card (GL (Fin 2) (ZMod N)) := by
    rw [Polynomial.natDegree_prod _ _ fun _ _ ↦ Polynomial.X_sub_C_ne_zero _]
    simp
  have hP_eval : P.eval (f a) = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : GL (Fin 2) (ZMod N))) (by simp)
  have hP_fix (i : ℕ) (δ : GL (Fin 2) (ZMod N)) :
      unop (modularFunctionFieldGLAction N δ) (P.coeff i) = P.coeff i := by
    have hmap : P.map (unop (modularFunctionFieldGLAction N δ)).toRingHom = P := by
      dsimp only [P]
      rw [Polynomial.map_prod]
      calc ∏ γ : GL (Fin 2) (ZMod N),
            Polynomial.map (unop (modularFunctionFieldGLAction N δ)).toRingHom
              (Polynomial.X - Polynomial.C (unop (modularFunctionFieldGLAction N γ) (f a)))
          = ∏ γ : GL (Fin 2) (ZMod N),
              (Polynomial.X - Polynomial.C (unop (modularFunctionFieldGLAction N (γ * δ)) (f a))) := by
            refine Finset.prod_congr rfl fun γ _ ↦ ?_
            simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_mul, unop_mul, RingAut.mul_apply]
        _ = ∏ γ : GL (Fin 2) (ZMod N),
              (Polynomial.X - Polynomial.C (unop (modularFunctionFieldGLAction N γ) (f a))) :=
            Fintype.prod_bijective (· * δ) (Equiv.mulRight δ).bijective _ _ fun _ ↦ rfl
    have := congrArg (fun Q : Polynomial (modularFunctionField N) ↦ Q.coeff i) hmap
    simpa [Polynomial.coeff_map] using this
  let d := P.natDegree
  have hcoeff_poly (i : ℕ) : ∃ q₀ : Polynomial ℚ, q₀.natDegree ≤ d - i ∧
      Polynomial.eval₂ ((algebraMap (CyclotomicField m ℚ) (modularFunctionField N)).comp
        (algebraMap ℚ (CyclotomicField m ℚ))) (jMod N) q₀ = P.coeff i := by
    obtain ⟨c, hc⟩ := forall_unop_modularFunctionFieldGLAction_apply_eq_iff.mp (hP_fix i)
    have hroot_hol (γ : GL (Fin 2) (ZMod N)) :
        (unop (modularFunctionFieldGLAction N γ) (f a)).1 ∈
          MeromorphicFunction.holomorphicSubalgebra (Set.range ofQuotient) := by
      rw [show (unop (modularFunctionFieldGLAction N γ) (f a)).1 =
          frickeMeromorphicFunction (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) by
            dsimp only [f]
            rw [unop_modularFunctionFieldGLAction_frickeModularFunction,
              coe_frickeModularFunction],
        MeromorphicFunction.mem_holomorphicSubalgebra]
      rintro _ ⟨p, rfl⟩
      induction p using Quotient.inductionOn with
      | h τ => simp
    have hroot_int (γ : GL (Fin 2) (ZMod N)) :
        IsIntegral (jPolynomialSubalgebra N)
          (unop (modularFunctionFieldGLAction N γ) (f a)).1 :=
      isIntegral_jPolynomialSubalgebra_iff_mem_holomorphicSubalgebra.mpr (hroot_hol γ)
    have hP_int : IsIntegral (jPolynomialSubalgebra N) (P.coeff i).1 := by
      let S_fin : Finset (GL (Fin 2) (ZMod N)) := Finset.univ
      have : ∀ S : Finset (GL (Fin 2) (ZMod N)), ∀ j : ℕ,
          IsIntegral (jPolynomialSubalgebra N)
            ((∏ γ ∈ S, (Polynomial.X - Polynomial.C (unop (modularFunctionFieldGLAction N γ) (f a)))).coeff j).1 := by
        intro S
        induction S using Finset.induction with
        | empty =>
          intro j; simp only [Finset.prod_empty, Polynomial.coeff_one]; split_ifs
          · exact isIntegral_one
          · exact isIntegral_zero
        | @insert γ S hγ ih =>
          intro j
          rw [Finset.prod_insert hγ, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
          have h1 : IsIntegral (jPolynomialSubalgebra N)
              (unop (modularFunctionFieldGLAction N γ) (f a) *
                (∏ δ ∈ S, (Polynomial.X - Polynomial.C
                  (unop (modularFunctionFieldGLAction N δ) (f a)))).coeff j).1 :=
            (hroot_int γ).mul (ih j)
          cases j with
          | zero =>
            rw [Polynomial.coeff_X_mul_zero, zero_sub]
            simpa using h1.neg
          | succ k =>
            rw [Polynomial.coeff_X_mul]
            exact (ih k).sub h1
      exact this S_fin i
    have hP_hol : (P.coeff i).1 ∈
        MeromorphicFunction.holomorphicSubalgebra (Set.range ofQuotient) :=
      isIntegral_jPolynomialSubalgebra_iff_mem_holomorphicSubalgebra.mp hP_int
    have hc_hol : (c : MeromorphicFunction _) ∈
        MeromorphicFunction.holomorphicSubalgebra (Set.range
          (ofQuotient (Γ := psl2zToPSL2R.range))) := by
      rw [← Subgroup.compactifiedQuotientComap_mem_holomorphicSubalgebra_iff
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R,
        ← coe_modularFunctionFieldMapOfLevelOne_apply (N := N) c, hc]
      exact hP_hol
    rw [ModularGroup.holomorphicSubalgebra_range_ofQuotient_eq_adjoin] at hc_hol
    obtain ⟨q, hq⟩ := Algebra.adjoin_singleton_eq_range_aeval ℂ ModularGroup.jMeromorphicFunction ▸
      hc_hol
    change Polynomial.aeval ModularGroup.jMeromorphicFunction q = c.1 at hq
    obtain ⟨q₀, hq₀⟩ := aeval_j_mem_coeffSubfield_bot q.natDegree q le_rfl (hq ▸ c.2)
    have hdeg_le : q₀.natDegree ≤ d - i := by
      by_contra hgt
      have hq_deg : q.natDegree = q₀.natDegree := by
        rw [← hq₀, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective]
      have hq_ne : q ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.natDegree_zero] at hq_deg
        omega
      let k := q.natDegree
      let dn : ℕ+ := ⟨N, NeZero.pos N⟩
      have hnz : (laurentQExpansion (cuspDatumInftyGamma N)
          ((P.coeff i : modularFunctionField N) : MeromorphicFunction _)).coeff
          (-(k * N : ℤ)) ≠ 0 := by
        rw [← hc, coe_modularFunctionFieldMapOfLevelOne_apply]
        have hcomp : laurentQExpansion (cuspDatumInftyGamma N)
            (Subgroup.compactifiedQuotientComap
              (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R c.1) =
            LaurentSeries.expand ℂ dn (laurentQExpansion ModularGroup.cuspDatumInfty c.1) :=
          laurentQExpansion_compactifiedQuotientComap (D := cuspDatumInftyGamma N)
            (E := ModularGroup.cuspDatumInfty) (d := dn) _
            (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
            (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl)
            c.1
        rw [hcomp, show -(k * N : ℤ) = (dn : ℤ) * (-(k : ℤ)) from by simp [dn]; ring,
          LaurentSeries.coeff_expand_mul, ← hq, aeval_j_coeff_neg_deg]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
      have hz := prod_sub_C_laurent_coeff_eq_zero Finset.univ a i (-(k * N : ℤ)) (by
        have hN0 : 0 < N := NeZero.pos N
        have : d - i < k := by omega
        rw [Finset.card_univ, ← hP_deg]
        change -(k * N : ℤ) < -((d - i : ℕ) * (N : ℤ))
        nlinarith)
      exact hnz hz
    refine ⟨q₀, hdeg_le, ?_⟩
    rw [← hc]
    apply Subtype.ext
    rw [coe_modularFunctionFieldMapOfLevelOne_apply, ← hq, ← hq₀]
    clear hc hc_hol hP_hol hP_int hroot_int hroot_hol hdeg_le hq hq₀
    induction q₀ using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [Polynomial.eval₂_add, Polynomial.map_add, map_add, Subfield.coe_add]
      rw [← hp₁, ← hp₂]
    | monomial n r =>
      simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
        map_mul, map_pow, Subfield.coe_mul, RingHom.comp_apply]
      have h1 : ((algebraMap (CyclotomicField m ℚ) (modularFunctionField N)
          (algebraMap ℚ (CyclotomicField m ℚ) r) : modularFunctionField N) :
            MeromorphicFunction _) =
          (r : MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) := by
        change ((modularFunctionField N).subtype (cycToMod (r : CyclotomicField m ℚ))) = _
        rw [map_ratCast, map_ratCast]
      have h2 : Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (algebraMap ℂ _ ((algebraMap ℚ ℂ) r)) =
          (r : MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) := by
        change Subgroup.compactifiedQuotientComap _ ((algebraMap ℂ _) (r : ℂ)) = _
        rw [map_ratCast, map_ratCast]
      rw [h1, h2, SubmonoidClass.coe_pow, coe_jMod]
  choose q₀ hq₀_deg hq₀_eval using hcoeff_poly
  let R_adj := Algebra.adjoin (CyclotomicField m ℚ)
    {((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1}
  have hj_inv_mem : ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 ∈ R_adj :=
    Algebra.self_mem_adjoin_singleton _ _
  let jInv : R_adj := ⟨((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1, hj_inv_mem⟩
  let qCoeff (i : ℕ) : R_adj :=
    ⟨∑ k ∈ Finset.range (d - i + 1),
        algebraMap (CyclotomicField m ℚ) (modularFunctionField N)
          (algebraMap ℚ (CyclotomicField m ℚ) ((q₀ i).coeff k)) *
          ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 ^ (d - i - k),
      Subalgebra.sum_mem _ fun k _ ↦ Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
        (Subalgebra.pow_mem _ hj_inv_mem _)⟩
  have hqCoeff_eq (i : ℕ) (hi : i ≤ d) :
      (qCoeff i : modularFunctionField N) * (jMod N) ^ (d - i) = P.coeff i := by
    rw [← hq₀_eval i, Polynomial.as_sum_range_C_mul_X_pow (q₀ i),
      ← Polynomial.coe_eval₂RingHom, map_sum]
    have hsub : Finset.range ((q₀ i).natDegree + 1) ⊆ Finset.range (d - i + 1) :=
      Finset.range_mono (by have := hq₀_deg i; omega)
    rw [Finset.sum_subset hsub fun k _ hk ↦ by
      have h0 : (q₀ i).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt
        (by simp only [Finset.mem_range, not_lt] at hk; exact hk)
      simp [h0]]
    change (∑ k ∈ Finset.range (d - i + 1), _) * (jMod N) ^ (d - i) = _
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ d - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X]
    have hcancel : ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 ^ (d - i - k) *
        (jMod N) ^ (d - i) = (jMod N) ^ k := by
      have hpow : d - i = (d - i - k) + k := (Nat.sub_add_cancel hk_le).symm
      nth_rw 2 [hpow]
      rw [pow_add, ← mul_assoc, ← mul_pow,
        show ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 * jMod N = 1 from
          Units.inv_mul (jModUnit (N := N)),
        one_pow, one_mul]
    rw [mul_assoc, hcancel]
    rfl
  refine ⟨Polynomial.X ^ d + ∑ i ∈ Finset.range d, Polynomial.C (qCoeff i) * Polynomial.X ^ i, ?_, ?_⟩
  · refine Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i hi ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
          (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi))))
  · have hP_sum := congrArg (· * ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 ^ d) hP_eval
    rw [zero_mul, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hP_mon.coeff_natDegree,
      one_mul, add_comm] at hP_sum
    have hP_eval' : (f a / jMod N) ^ d +
        ∑ i ∈ Finset.range d, (qCoeff i : modularFunctionField N) * (f a / jMod N) ^ i = 0 := by
      rw [← hP_sum, add_mul, Finset.sum_mul, ← mul_pow,
        show f a * ((jModUnit (N := N))⁻¹ : _).1 = f a / jMod N from rfl]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := (Finset.mem_range.mp hi).le
      rw [← hqCoeff_eq i hi_le, mul_assoc, mul_assoc]
      congr 1
      have hpow : d = i + (d - i) := (Nat.add_sub_cancel' hi_le).symm
      have hjinv : ((jModUnit (N := N))⁻¹ : (modularFunctionField N)ˣ).1 = (jMod N)⁻¹ := rfl
      symm
      calc (jMod N) ^ (d - i) * ((f a) ^ i * ((jModUnit (N := N))⁻¹ : _).1 ^ d)
          = (jMod N) ^ (d - i) * ((f a) ^ i * ((jMod N) ^ d)⁻¹) := by
            rw [hjinv, inv_pow]
        _ = (f a / jMod N) ^ i := by
            nth_rw 2 [hpow]
            rw [pow_add, div_pow]
            field_simp [jMod_ne_zero N]
    have hev_sum : Polynomial.eval₂ (algebraMap R_adj (modularFunctionField N)) (f a / jMod N)
        (∑ i ∈ Finset.range d, Polynomial.C (qCoeff i) * Polynomial.X ^ i) =
        ∑ i ∈ Finset.range d, (qCoeff i : modularFunctionField N) * (f a / jMod N) ^ i := by
      change (Polynomial.eval₂RingHom (algebraMap R_adj (modularFunctionField N)) (f a / jMod N))
        (∑ i ∈ Finset.range d, Polynomial.C (qCoeff i) * Polynomial.X ^ i) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl
    rw [show (⟨frickeMeromorphicFunction a,
        frickeMeromorphicFunction_mem_modularFunctionField a⟩ : modularFunctionField N) = f a from
        Subtype.ext (coe_frickeModularFunction a).symm,
      Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, hev_sum]
    exact hP_eval'

end FrickeIntegrality

end Lib.HilbertModularForms.Silliman.DegreeOne
