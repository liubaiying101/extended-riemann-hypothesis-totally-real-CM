module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Algebraic Helpers for Global Sections of `Y₀` (`g = 1`)

Provides:
1. `isIntegrallyClosed_fixedPoints`: fixed subring of an integrally closed domain is integrally
   closed.
2. `ratFunc_eq_C_of_algebraMap_and_evInv`: `K[X] ∩ K[X⁻¹] = K` inside `K(X)`.
3. `ratFuncInvAut`: the `X ↦ X⁻¹` automorphism of `RatFunc K`.
4. `isIntegral_of_subalgebra_le_range` and `exists_const_of_monic_aeval_zero_complex`.
-/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

namespace Lib.HilbertModularForms.Silliman.DegreeOne

theorem isIntegrallyClosed_fixedPoints (A G : Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [Group G] [MulSemiringAction G A] :
    IsIntegrallyClosed ↥(FixedPoints.subring A G) := by
  rw [isIntegrallyClosed_iff (FractionRing ↥(FixedPoints.subring A G))]
  intro x hx
  obtain ⟨a, b, hb0, hx_eq⟩ :=
    IsFractionRing.div_surjective (A := ↥(FixedPoints.subring A G)) x
  have hinj_emb : Function.Injective
      ((algebraMap A (FractionRing A)).comp (FixedPoints.subring A G).subtype) :=
    (IsFractionRing.injective A (FractionRing A)).comp Subtype.val_injective
  let φ : FractionRing ↥(FixedPoints.subring A G) →+* FractionRing A :=
    IsFractionRing.lift hinj_emb
  have hxA : IsIntegral A (φ x) := by
    have hxR : IsIntegral ↥(FixedPoints.subring A G) (φ x) := by
      obtain ⟨P, hPm, hPe⟩ := hx
      refine ⟨P, hPm, ?_⟩
      have h0 := congrArg φ hPe
      rw [map_zero, Polynomial.hom_eval₂] at h0
      have h_eq : φ.comp (algebraMap ↥(FixedPoints.subring A G)
          (FractionRing ↥(FixedPoints.subring A G))) =
          algebraMap ↥(FixedPoints.subring A G) (FractionRing A) :=
        RingHom.ext fun r ↦ by
          rw [RingHom.comp_apply, IsFractionRing.lift_algebraMap]
          rfl
      rwa [h_eq] at h0
    exact hxR.tower_top
  obtain ⟨a₀, ha₀⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing A)).mp hxA
  have hb_ne0 : (b : ↥(FixedPoints.subring A G)) ≠ 0 := nonZeroDivisors.ne_zero hb0
  have hb_frac : algebraMap ↥(FixedPoints.subring A G)
      (FractionRing ↥(FixedPoints.subring A G)) b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective ↥(FixedPoints.subring A G)
      (FractionRing ↥(FixedPoints.subring A G)))).mpr hb_ne0
  have ha₀_eq : algebraMap A (FractionRing A) (b.1 * a₀) = algebraMap A (FractionRing A) a.1 := by
    rw [map_mul, ha₀]
    have hb_eq : φ (algebraMap ↥(FixedPoints.subring A G)
        (FractionRing ↥(FixedPoints.subring A G)) b) =
        algebraMap A (FractionRing A) b.1 := by
      rw [IsFractionRing.lift_algebraMap]; rfl
    have ha_eq : φ (algebraMap ↥(FixedPoints.subring A G)
        (FractionRing ↥(FixedPoints.subring A G)) a) =
        algebraMap A (FractionRing A) a.1 := by
      rw [IsFractionRing.lift_algebraMap]; rfl
    rw [← hb_eq, ← ha_eq, ← map_mul, ← hx_eq, mul_div_cancel₀ _ hb_frac]
  have hmulA : b.1 * a₀ = a.1 := IsFractionRing.injective A (FractionRing A) ha₀_eq
  have ha₀_fix : a₀ ∈ FixedPoints.subring A G := fun g ↦ by
    have hb_fix : g • b.1 = b.1 := b.2 g
    have ha_fix : g • a.1 = a.1 := a.2 g
    have hmul_g : b.1 * (g • a₀) = b.1 * a₀ := by
      calc b.1 * (g • a₀) = (g • b.1) * (g • a₀) := by rw [hb_fix]
        _ = g • (b.1 * a₀) := (smul_mul' g b.1 a₀).symm
        _ = g • a.1 := by rw [hmulA]
        _ = a.1 := ha_fix
        _ = b.1 * a₀ := hmulA.symm
    exact mul_left_cancel₀ (fun h0 ↦ hb_ne0 (Subtype.ext h0)) hmul_g
  refine ⟨⟨a₀, ha₀_fix⟩, ?_⟩
  rw [← hx_eq, eq_div_iff hb_frac, ← map_mul]
  exact congrArg (algebraMap ↥(FixedPoints.subring A G)
    (FractionRing ↥(FixedPoints.subring A G))) (Subtype.ext (by rw [mul_comm]; exact hmulA))

lemma ratFunc_eval_inv_mul_X_pow {K : Type} [Field K] (q : Polynomial K) :
    Polynomial.eval₂RingHom RatFunc.C RatFunc.X⁻¹ q *
      algebraMap (Polynomial K) (RatFunc K) (Polynomial.X ^ q.natDegree) =
      algebraMap (Polynomial K) (RatFunc K) q.reverse := by
  let _ : Invertible (RatFunc.X : RatFunc K) := invertibleOfNonzero RatFunc.X_ne_zero
  have h1 := Polynomial.eval₂_reflect_mul_pow (RatFunc.C : K →+* RatFunc K)
    (RatFunc.X : RatFunc K) q.natDegree q.reverse q.reverse_natDegree_le
  have href : q.reverse.reflect q.natDegree = q := Polynomial.reflect_reflect
  have hev_id : ∀ r : Polynomial K, Polynomial.eval₂ RatFunc.C RatFunc.X r =
      algebraMap (Polynomial K) (RatFunc K) r := fun r ↦ by
    induction r using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
    | monomial n a =>
      rw [Polynomial.eval₂_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
        RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  rw [href, invOf_eq_inv, hev_id] at h1
  simpa [Polynomial.coe_eval₂RingHom, RatFunc.algebraMap_X] using h1

lemma ratFunc_eq_C_of_algebraMap_and_evInv {K : Type} [Field K]
    (c : RatFunc K) (p q : Polynomial K)
    (hp : algebraMap (Polynomial K) (RatFunc K) p = c)
    (hq : Polynomial.eval₂RingHom RatFunc.C RatFunc.X⁻¹ q = c) :
    c = RatFunc.C (p.coeff 0) := by
  have hmul : algebraMap (Polynomial K) (RatFunc K) (p * Polynomial.X ^ q.natDegree) =
      algebraMap (Polynomial K) (RatFunc K) q.reverse := by
    rw [map_mul, hp, ← hq, ratFunc_eval_inv_mul_X_pow]
  have hpoly : p * Polynomial.X ^ q.natDegree = q.reverse :=
    IsFractionRing.injective (Polynomial K) (RatFunc K) hmul
  have hdeg0 : p.natDegree = 0 := by
    by_cases hp0 : p = 0
    · simp [hp0]
    · have hX0 : (Polynomial.X ^ q.natDegree : Polynomial K) ≠ 0 :=
        pow_ne_zero _ Polynomial.X_ne_zero
      have hd1 : (p * Polynomial.X ^ q.natDegree).natDegree = p.natDegree + q.natDegree := by
        rw [Polynomial.natDegree_mul hp0 hX0, Polynomial.natDegree_X_pow]
      have hd2 := congrArg Polynomial.natDegree hpoly
      rw [hd1] at hd2
      have hle : q.reverse.natDegree ≤ q.natDegree := q.reverse_natDegree_le
      omega
  conv_lhs => rw [← hp, Polynomial.eq_C_of_natDegree_le_zero hdeg0.le, RatFunc.algebraMap_C]

lemma evInv_injective {K : Type} [Field K] :
    Function.Injective (Polynomial.eval₂RingHom (RatFunc.C : K →+* RatFunc K) RatFunc.X⁻¹) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  have h0 : algebraMap (Polynomial K) (RatFunc K) q.reverse =
      algebraMap (Polynomial K) (RatFunc K) 0 := by
    rw [← ratFunc_eval_inv_mul_X_pow, hq, zero_mul, map_zero]
  exact Polynomial.reverse_eq_zero.mp (IsFractionRing.injective (Polynomial K) (RatFunc K) h0)

/-- Ring automorphism of `RatFunc K` sending `X ↦ X⁻¹` and fixing `K`. -/
def ratFuncInvAut (K : Type) [Field K] : RatFunc K ≃+* RatFunc K :=
  let evInv := Polynomial.eval₂RingHom (RatFunc.C : K →+* RatFunc K) RatFunc.X⁻¹
  let φ : RatFunc K →+* RatFunc K := IsFractionRing.lift (evInv_injective (K := K))
  have hφ_alg (p : Polynomial K) :
      φ (algebraMap (Polynomial K) (RatFunc K) p) = evInv p :=
    IsFractionRing.lift_algebraMap (evInv_injective (K := K)) p
  have hφ_inv (z : RatFunc K) : φ (φ z) = z := by
    have hcomp : ∀ p : Polynomial K,
        (φ.comp φ) (algebraMap (Polynomial K) (RatFunc K) p) =
          RingHom.id (RatFunc K) (algebraMap (Polynomial K) (RatFunc K) p) := by
      intro p
      simp only [RingHom.comp_apply, RingHom.id_apply, hφ_alg]
      induction p using Polynomial.induction_on' with
      | add a b ha hb => simp only [map_add, ha, hb]
      | monomial n a =>
        simp only [evInv, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, map_mul,
          map_pow, map_inv₀]
        have hC : φ (RatFunc.C a) = RatFunc.C a := by
          rw [← RatFunc.algebraMap_C, hφ_alg]; simp [evInv]
        have hX : φ RatFunc.X = RatFunc.X⁻¹ := by
          rw [← RatFunc.algebraMap_X, hφ_alg]; simp [evInv]
        rw [hC, hX, inv_inv, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul]
        congr 1
        simp [Polynomial.C_mul_X_pow_eq_monomial]
    exact RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Polynomial K) hcomp) z
  { toFun := φ
    invFun := φ
    left_inv := hφ_inv
    right_inv := hφ_inv
    map_mul' := φ.map_mul'
    map_add' := φ.map_add' }

@[simp]
theorem ratFuncInvAut_algebraMap {K : Type} [Field K] (p : Polynomial K) :
    ratFuncInvAut K (algebraMap (Polynomial K) (RatFunc K) p) =
      Polynomial.eval₂RingHom RatFunc.C RatFunc.X⁻¹ p :=
  IsFractionRing.lift_algebraMap (evInv_injective (K := K)) p

@[simp]
theorem ratFuncInvAut_idem {K : Type} [Field K] (z : RatFunc K) :
    ratFuncInvAut K (ratFuncInvAut K z) = z :=
  (ratFuncInvAut K).left_inv z

lemma isIntegral_of_subalgebra_le_range {R₀ R L : Type} [CommRing R₀] [CommRing R]
    [CommRing L] [Algebra R₀ L] (S : Subalgebra R₀ L) (g : R →+* L)
    (hsub : ∀ s, s ∈ S → s ∈ g.range) {x : L} (hx : x ∈ integralClosure S L) :
    @IsIntegral R L _ _ g.toAlgebra x := by
  let _ : Algebra R L := g.toAlgebra
  obtain ⟨Q, hQmon, hQeval⟩ := hx
  choose pre hpre using fun i ↦ hsub (Q.coeff i).1 (Q.coeff i).2
  let P : Polynomial R :=
    Polynomial.X ^ Q.natDegree +
      ∑ i ∈ Finset.range Q.natDegree, Polynomial.C (pre i) * Polynomial.X ^ i
  refine ⟨P, Polynomial.monic_X_pow_add ((Polynomial.degree_sum_le _ _).trans_lt
    ((Finset.sup_lt_iff (WithBot.bot_lt_coe Q.natDegree)).mpr fun i hi ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hi)))), ?_⟩
  have hQsum : Q = Polynomial.X ^ Q.natDegree +
      ∑ i ∈ Finset.range Q.natDegree, Polynomial.C (Q.coeff i) * Polynomial.X ^ i := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow]
    rw [Finset.sum_range_succ, hQmon.coeff_natDegree, map_one, one_mul, add_comm]
  have h0 : Polynomial.eval₂ g x P = Polynomial.aeval x Q := by
    conv_rhs => rw [hQsum]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, map_add, map_pow, Polynomial.aeval_X]
    congr 1
    rw [← Polynomial.coe_eval₂RingHom, map_sum, map_sum (Polynomial.aeval x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
      map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, hpre]
    rfl
  exact h0.trans hQeval

lemma exists_const_of_monic_aeval_zero_complex {K L : Type*} [Field K] [IsAlgClosed K]
    [Field L] [Algebra K L]
    (f : L) (P : Polynomial K) (hP : P.Monic) (hf : Polynomial.aeval f P = 0) :
    ∃ α : K, f = algebraMap K L α := by
  suffices h : ∀ (n : ℕ) (P : Polynomial K), P.natDegree ≤ n → P.Monic →
      Polynomial.aeval f P = 0 → ∃ α : K, f = algebraMap K L α from
    h P.natDegree P le_rfl hP hf
  intro n
  induction n with
  | zero =>
    intro P hdeg hPm hfa
    have h0 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm (Nat.le_zero.mp hdeg)
    rw [h0, map_one] at hfa
    exact absurd hfa one_ne_zero
  | succ n ih =>
    intro P hdeg hPm hfa
    rcases Nat.eq_zero_or_pos P.natDegree with hd0 | hdpos
    · have h0 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPm hd0
      rw [h0, map_one] at hfa
      exact absurd hfa one_ne_zero
    · obtain ⟨α, hα⟩ :=
        IsAlgClosed.exists_root P (Polynomial.natDegree_pos_iff_degree_pos.mp hdpos).ne'
      obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hα
      have hPm' : ((Polynomial.X - Polynomial.C α) * Q).Monic := hQ ▸ hPm
      have hQm : Q.Monic := (Polynomial.monic_X_sub_C α).of_mul_monic_right (by rw [mul_comm]; exact hPm')
      have hQdeg : Q.natDegree ≤ n := by
        have h1 := congrArg Polynomial.natDegree hQ
        rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero α) hQm.ne_zero,
          Polynomial.natDegree_X_sub_C] at h1
        omega
      rw [hQ, map_mul, mul_eq_zero] at hfa
      rcases hfa with hlin | hQ0
      · exact ⟨α, sub_eq_zero.mp (by simpa using hlin)⟩
      · exact ih Q hQdeg hQm hQ0

end Lib.HilbertModularForms.Silliman.DegreeOne
