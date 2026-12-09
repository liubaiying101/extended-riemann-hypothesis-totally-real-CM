module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSix
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.QExpansion

/-!
# Action `q`-Expansions and Pole Orders for `modularRatioSix`

Helper module providing:
- `laurentQExpansion_action_modularRatioSix`: `q`-expansion at `∞` of every `SL₂(ℤ)` conjugate.
- `orderTop_laurentQExpansion_JMeromorphic`: order `-N` of `JMeromorphic N` at `∞`.
- `orderTop_laurentQExpansion_aeval_J`: order `-(p.natDegree * N)` of `Polynomial.aeval (JMeromorphic N) p`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
  OnePoint PowerSeries Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section ActionAndOrder

variable (N : ℕ) [NeZero N]

/-- Exact `q`-expansion at `∞` of `unop (modularFunctionAction N γ) (modularRatioSix N f)`. -/
theorem laurentQExpansion_action_modularRatioSix (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) (γ : SL(2, ℤ)) :
    laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionAction N γ) (modularRatioSix N f).1) =
      (qExpansion N (⇑f ∣[(g : ℤ)] mapGL ℝ γ) : LaurentSeries ℂ) ^ 6 /
        (qExpansion N ⇑E₆ : LaurentSeries ℂ) ^ g := by
  have hact : unop (modularFunctionAction N γ) (modularRatioSix N f).1 =
      unop (modularFunctionAction N γ) (modularNumSixMero N f) /
        (JMeromorphic N - algebraMap ℂ _ 1728) ^ g := by
    change unop (modularFunctionAction N γ)
        (modularNumSixMero N f / (JMeromorphic N - algebraMap ℂ _ 1728) ^ g) = _
    rw [map_div₀, map_pow, map_sub, AlgEquiv.commutes,
      unop_modularFunctionAction_compactifiedQuotientComap γ ModularGroup.jMeromorphicFunction]
  rw [hact]
  have hFN := analyticAt_cuspFunction_slash f γ ⟨N, NeZero.pos N⟩ (conj_T_mem_Gamma1 N γ)
  refine laurentQExpansion_cusp_ratioSix_aux N hN
    (unop (modularFunctionAction N γ) (modularNumSixMero N f)) (cuspDatumInftyGamma N)
    (cuspDatumInftyGamma_width N) hFN (fun z ↦ ?_) (fun z ↦ ?_)
  · rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
    have hpt : (unop (modularFunctionAction N γ) (modularNumSixMero N f)) (ofQuotient ⟦z⟧) =
        (modularNumSixMero N f) (ofQuotient ⟦γ • z⟧) :=
      modularFunctionAction_apply_ofQuotient γ (modularNumSixMero N f) z
    have hval := IsWeakForm.meromorphicFunction_ofQuotient_mk
      (isWeakForm_zero_div (modularNumSixWf N f) (modularDenWf N g)
        (fun τ ↦ pow_ne_zero g (discriminant_ne_zero τ))) (γ • z)
    change (unop (modularFunctionAction N γ) (modularNumSixMero N f)).finitePart (ofQuotient ⟦z⟧) = _
    rw [finitePart_of_eq_coe (hpt.trans hval)]
    have heq := modularNumSixMero_finitePart_slash N f γ z
    rwa [← finitePart_of_eq_coe hval]
  · rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
    simpa using JMeromorphic_finitePart_slash N hN 1 z

lemma orderTop_laurentQExpansion_JMeromorphic (hN : 4 ≤ N) :
    (laurentQExpansion (cuspDatumInftyGamma N) (JMeromorphic N)).orderTop = -(N : ℤ) := by
  have hJ := laurentQExpansion_JMeromorphic N hN (cuspDatumInftyGamma N)
    (cuspDatumInftyGamma_width N) (fun z ↦ by
      rw [cuspDatumInftyGamma_scaling, inv_one, one_smul]
      simpa using JMeromorphic_finitePart_slash N hN 1 z)
  let Q : LaurentSeries ℂ := (qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3
  let D : LaurentSeries ℂ :=
    (qExpansion N ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) : LaurentSeries ℂ)
  have hQ0 : Q.coeff 0 = 1 := by
    change ((qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3).coeff 0 = 1
    rw [← PowerSeries.coe_pow, PowerSeries.coeff_coe]
    simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      qExpansion_E4_coeff_zero (NeZero.ne N), one_pow]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by rw [h0, HahnSeries.coeff_zero] at hQ0; exact zero_ne_one hQ0
  have hQ_ord : Q.orderTop = 0 := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hQ0]; exact one_ne_zero)) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    intro k hk
    change ((qExpansion N ⇑E₄ : LaurentSeries ℂ) ^ 3).coeff k = 0
    rw [← PowerSeries.coe_pow, PowerSeries.coeff_coe]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_lt_coe.mp hk) h
  have hΔ_eq : qExpansion (N * (1 : ℝ)) ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
      (PowerSeries.expand N (NeZero.ne N))
        (qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12)) :=
    TauCeti.qExpansion_nat_mul one_ne_zero (NeZero.pos N)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL)
  have hD_N : D.coeff (N : ℤ) = 1 := by
    dsimp only [D]
    rw [PowerSeries.coeff_coe, ite_eq_right_iff.mpr fun h ↦ by omega, Int.natAbs_natCast]
    have h1 : qExpansion 1 ⇑(CuspForm.discriminant : ModularForm 𝒮ℒ 12) =
        TauCeti.tateCurve.Δ.map (Int.castRingHom ℂ) := by
      rw [ModularFormClass.coe_modularForm, CuspForm.coe_discriminant,
        TauCeti.map_tateCurve_Δ_eq_qExpansion_discriminant]
    rw [mul_one] at hΔ_eq
    rw [hΔ_eq]
    conv_lhs => arg 1; rw [← mul_one N]
    rw [PowerSeries.coeff_expand_mul, h1, PowerSeries.coeff_map]
    simp [TauCeti.coeff_one_tateCurve_Δ]
  have hD_lt : ∀ k : ℤ, k < (N : ℤ) → D.coeff k = 0 := by
    intro k hk
    dsimp only [D]
    rw [PowerSeries.coeff_coe]
    split_ifs with hk0
    · rfl
    · have hkN : k.natAbs < N := by omega
      rw [mul_one] at hΔ_eq
      rw [hΔ_eq]
      by_cases hdvd : N ∣ k.natAbs
      · obtain ⟨m, hm⟩ := hdvd
        have hm0 : m = 0 := by
          by_contra hm_ne
          have : N ≤ N * m := Nat.le_mul_of_pos_right N (Nat.pos_of_ne_zero hm_ne)
          omega
        subst hm0; rw [hm, mul_zero, ← mul_zero N, PowerSeries.coeff_expand_mul]
        rw [ModularFormClass.coe_modularForm, CuspForm.coe_discriminant,
          TauCeti.ModularForm.discriminant_qExpansion_coeff_zero]
      · exact PowerSeries.coeff_expand_of_not_dvd N (NeZero.ne N) _ hdvd
  have hD_ord : D.orderTop = (N : ℤ) := by
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero (by rw [hD_N]; exact one_ne_zero)) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    exact fun j hj ↦ hD_lt j (WithTop.coe_lt_coe.mp hj)
  have hD_ne := qExpansion_discriminant_ne_zero N
  have hJD : laurentQExpansion (cuspDatumInftyGamma N) (JMeromorphic N) * D = Q := by
    rw [hJ, div_mul_cancel₀ _ hD_ne]
  have hJ_ne : laurentQExpansion (cuspDatumInftyGamma N) (JMeromorphic N) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hJD; exact hQ_ne hJD.symm
  have hord_mul := congrArg HahnSeries.orderTop hJD
  rw [HahnSeries.orderTop_mul, hQ_ord, hD_ord] at hord_mul
  rcases WithTop.ne_top_iff_exists.mp (HahnSeries.orderTop_ne_top.mpr hJ_ne) with ⟨a, ha⟩
  rw [← ha, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_inj] at hord_mul
  have ha' : a = -(N : ℤ) := by omega
  rw [← ha, ha']
  rfl

private lemma finset_inf_le_orderTop_sum {ι : Type*} (s : Finset ι) (f : ι → LaurentSeries ℂ) :
    s.inf (fun i ↦ (f i).orderTop) ≤ (∑ i ∈ s, f i).orderTop := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Finset.sum_insert ha]
    exact le_trans (min_le_min_left _ ih) HahnSeries.min_orderTop_le_orderTop_add

lemma orderTop_laurentQExpansion_aeval_J (hN : 4 ≤ N) {p : Polynomial ℂ} (hp : p ≠ 0) :
    (laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval (JMeromorphic N) p)).orderTop =
      -((p.natDegree * N : ℕ) : ℤ) := by
  let L := laurentQExpansion (cuspDatumInftyGamma N) (JMeromorphic N)
  have hL : L.orderTop = -(N : ℤ) := orderTop_laurentQExpansion_JMeromorphic N hN
  have hmap : laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval (JMeromorphic N) p) =
      Polynomial.aeval L p := by
    rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Algebra.smul_def, map_mul, map_pow, AlgHom.commutes]
    rfl
  rw [hmap]
  let d := p.natDegree
  have hsplit : Polynomial.aeval L p =
      algebraMap ℂ (LaurentSeries ℂ) (p.coeff d) * L ^ d +
        ∑ i ∈ Finset.range d, algebraMap ℂ (LaurentSeries ℂ) (p.coeff i) * L ^ i := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
    simp only [Algebra.smul_def, d]
  rw [hsplit]
  have hcd : p.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hC_eq : ∀ c : ℂ, algebraMap ℂ (LaurentSeries ℂ) c =
      ((PowerSeries.C c : PowerSeries ℂ) : LaurentSeries ℂ) := fun c ↦ by
    change algebraMap ℂ (LaurentSeries ℂ) c = (algebraMap (PowerSeries ℂ) (LaurentSeries ℂ))
      (algebraMap ℂ (PowerSeries ℂ) c)
    rw [← IsScalarTower.algebraMap_apply]
  have hC_ord : ∀ c : ℂ, c ≠ 0 →
      (algebraMap ℂ (LaurentSeries ℂ) c).orderTop = 0 := fun c hc ↦ by
    rw [hC_eq]
    have hc0 : ((PowerSeries.C c : PowerSeries ℂ) : LaurentSeries ℂ).coeff 0 ≠ 0 := by
      rw [PowerSeries.coeff_coe]; simpa using hc
    refine le_antisymm (HahnSeries.orderTop_le_of_coeff_ne_zero hc0) ?_
    rw [HahnSeries.le_orderTop_iff_forall]
    intro k hk
    rw [PowerSeries.coeff_coe]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_lt_coe.mp hk) h
  have hpow_ord : ∀ m : ℕ, (L ^ m).orderTop = (-((m * N : ℕ) : ℤ) : WithTop ℤ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, HahnSeries.orderTop_mul, ih, hL]
      have hcast : (-((m * N : ℕ) : ℤ) : WithTop ℤ) + -(N : ℤ) =
          (-(((m + 1) * N : ℕ) : ℤ) : WithTop ℤ) := by
        have h1 : -((m * N : ℕ) : ℤ) + -(N : ℤ) = -(((m + 1) * N : ℕ) : ℤ) := by
          push_cast; ring
        exact_mod_cast h1
      exact hcast
  have hlead_ord : (algebraMap ℂ (LaurentSeries ℂ) (p.coeff d) * L ^ d).orderTop =
      (-((d * N : ℕ) : ℤ) : WithTop ℤ) := by
    rw [HahnSeries.orderTop_mul, hC_ord _ hcd, zero_add, hpow_ord d]
  have hrest_ord : (algebraMap ℂ (LaurentSeries ℂ) (p.coeff d) * L ^ d).orderTop <
      (∑ i ∈ Finset.range d, algebraMap ℂ (LaurentSeries ℂ) (p.coeff i) * L ^ i).orderTop := by
    rw [hlead_ord]
    refine lt_of_lt_of_le ?_ (finset_inf_le_orderTop_sum _ _)
    rw [Finset.lt_inf_iff]
    · intro i hi
      have hid : i < d := Finset.mem_range.mp hi
      by_cases hci : p.coeff i = 0
      · simp only [hci, map_zero, zero_mul, HahnSeries.orderTop_zero]
        exact WithTop.coe_lt_top (-((d * N : ℕ) : ℤ))
      · rw [HahnSeries.orderTop_mul, hC_ord _ hci, zero_add, hpow_ord i]
        have hNpos : 0 < N := NeZero.pos N
        have hlt : -((d * N : ℕ) : ℤ) < -((i * N : ℕ) : ℤ) := by
          have hle : i * N < d * N := Nat.mul_lt_mul_of_pos_right hid hNpos
          omega
        exact_mod_cast hlt
    · exact WithTop.coe_lt_top (-((d * N : ℕ) : ℤ))
  rw [HahnSeries.orderTop_add_eq_left hrest_ord, hlead_ord]

end ActionAndOrder

section ProdHelpers

lemma orderTop_nonneg_of_div_powerSeries {S₁ S₂ : PowerSeries ℂ}
    (hS2 : S₂.coeff 0 ≠ 0) :
    (0 : WithTop ℤ) ≤ ((S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ)).orderTop := by
  have hu : IsUnit S₂ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hS2)
  let Q : PowerSeries ℂ := S₁ * (↑hu.unit⁻¹ : PowerSeries ℂ)
  have hQ_eq : (S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ) = (Q : LaurentSeries ℂ) := by
    have hinv : (S₂ : LaurentSeries ℂ) * ((↑hu.unit⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = 1 := by
      rw [← map_mul, show S₂ * (↑hu.unit⁻¹ : PowerSeries ℂ) = 1 from hu.unit.mul_inv, map_one]
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hinv, ← map_mul]
  rw [hQ_eq, HahnSeries.le_orderTop_iff_forall]
  intro k hk
  rw [PowerSeries.coeff_coe]
  exact ite_eq_left_iff.mpr fun h ↦ absurd (WithTop.coe_lt_coe.mp hk) h

lemma coeff_zero_div_powerSeries {S₁ S₂ : PowerSeries ℂ}
    (hS2 : S₂.coeff 0 ≠ 0) :
    ((S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ)).coeff 0 = S₁.coeff 0 / S₂.coeff 0 := by
  have hu : IsUnit S₂ := PowerSeries.isUnit_iff_constantCoeff.mpr (by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hS2)
  let Q : PowerSeries ℂ := S₁ * (↑hu.unit⁻¹ : PowerSeries ℂ)
  have hQ_eq : (S₁ : LaurentSeries ℂ) / (S₂ : LaurentSeries ℂ) = (Q : LaurentSeries ℂ) := by
    have hinv : (S₂ : LaurentSeries ℂ) * ((↑hu.unit⁻¹ : PowerSeries ℂ) : LaurentSeries ℂ) = 1 := by
      rw [← map_mul, show S₂ * (↑hu.unit⁻¹ : PowerSeries ℂ) = 1 from hu.unit.mul_inv, map_one]
    rw [div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hinv, ← map_mul]
  rw [hQ_eq, PowerSeries.coeff_coe]
  simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero]
  have hmul : constantCoeff (S₂ * (↑hu.unit⁻¹ : PowerSeries ℂ)) = 1 := by
    rw [show S₂ * (↑hu.unit⁻¹ : PowerSeries ℂ) = 1 from hu.unit.mul_inv, map_one]
  rw [map_mul] at hmul
  have h0 : S₂.coeff 0 * (↑hu.unit⁻¹ : PowerSeries ℂ).coeff 0 = 1 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hmul
  have hQ0 : Q.coeff 0 = S₁.coeff 0 * (↑hu.unit⁻¹ : PowerSeries ℂ).coeff 0 := by
    simp [Q, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [hQ0, eq_inv_of_mul_eq_one_right h0, div_eq_mul_inv]

lemma coeff_prod_linear_integral {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {ι : Type*} (S : Finset ι) (a : ι → A) (c : R)
    (hc : ∀ s ∈ S, IsIntegral R (algebraMap R A c * a s)) :
    ∀ k : ℕ, IsIntegral R (algebraMap R A (c ^ (S.card - k)) *
      (∏ s ∈ S, (Polynomial.X - Polynomial.C (a s))).coeff k) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.card_empty, Nat.zero_sub, pow_zero, map_one, one_mul, Finset.prod_empty,
      Polynomial.coeff_one]
    split_ifs <;> [exact isIntegral_one; exact isIntegral_zero]
  | @insert s S hs ih =>
    intro k
    have hcS : ∀ t ∈ S, IsIntegral R (algebraMap R A c * a t) := fun t ht ↦
      hc t (Finset.mem_insert_of_mem ht)
    have hcs : IsIntegral R (algebraMap R A c * a s) := hc s (Finset.mem_insert_self s S)
    rw [Finset.card_insert_of_notMem hs, Finset.prod_insert hs, sub_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, mul_sub]
    refine IsIntegral.sub ?_ ?_
    · cases k with
      | zero => simp; exact isIntegral_zero
      | succ k =>
        rw [Polynomial.coeff_X_mul]
        simpa [Nat.succ_sub_succ_eq_sub] using ih hcS k
    · by_cases hk : k ≤ S.card
      · have hexp : S.card + 1 - k = 1 + (S.card - k) := by omega
        rw [hexp, pow_add, pow_one, map_mul]
        have heq : algebraMap R A c * algebraMap R A (c ^ (S.card - k)) *
            (a s * (∏ t ∈ S, (Polynomial.X - Polynomial.C (a t))).coeff k) =
            (algebraMap R A c * a s) *
              (algebraMap R A (c ^ (S.card - k)) *
                (∏ t ∈ S, (Polynomial.X - Polynomial.C (a t))).coeff k) := by ring
        rw [heq]
        exact hcs.mul (ih hcS k)
      · rcases subsingleton_or_nontrivial A with hsub | _
        · have h0 : (∏ t ∈ S, (Polynomial.X - Polynomial.C (a t))).coeff k = 0 :=
            @Subsingleton.elim A hsub _ 0
          rw [h0, mul_zero, mul_zero]
          exact isIntegral_zero
        · have hdeg : (∏ t ∈ S, (Polynomial.X - Polynomial.C (a t))).natDegree ≤ S.card := by
            calc (∏ t ∈ S, (Polynomial.X - Polynomial.C (a t))).natDegree
                ≤ ∑ t ∈ S, (Polynomial.X - Polynomial.C (a t)).natDegree :=
                  Polynomial.natDegree_prod_le _ _
              _ = ∑ _t ∈ S, 1 := Finset.sum_congr rfl fun _ _ ↦ Polynomial.natDegree_X_sub_C _
              _ = S.card := by simp
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, mul_zero]
          exact isIntegral_zero

lemma orderTop_coeff_prod_linear {ι : Type*} (S : Finset ι)
    (a : ι → LaurentSeries ℂ) (ha : ∀ s ∈ S, (0 : WithTop ℤ) ≤ (a s).orderTop) :
    ∀ k : ℕ, (0 : WithTop ℤ) ≤ ((∏ s ∈ S, (Polynomial.X - Polynomial.C (a s))).coeff k).orderTop := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | @insert s S hs ih =>
    intro k
    have haS : ∀ t ∈ S, (0 : WithTop ℤ) ≤ (a t).orderTop := fun t ht ↦
      ha t (Finset.mem_insert_of_mem ht)
    have has := ha s (Finset.mem_insert_self s S)
    rw [Finset.prod_insert hs, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      sub_eq_add_neg]
    refine le_trans ?_ HahnSeries.min_orderTop_le_orderTop_add
    rw [le_min_iff]
    constructor
    · cases k with
      | zero => simp
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih haS k
    · rw [HahnSeries.orderTop_neg, HahnSeries.orderTop_mul]
      exact add_nonneg has (ih haS k)

end ProdHelpers

end Lib.HilbertModularForms.Geometry.Classical.X1
