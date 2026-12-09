module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKJInvPoly
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDVRValuation
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKPolyDescent
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKSymProd
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

/-!
# Infinity-Chart Integrality Criterion for `LOneK` (`g = 1`)

Proves `mem_infinityChart_of_qExpansion_mem_rN`: elements of `LOneK N m hmN` holomorphic on
`Y(N) \ {j = 0}` whose `SL(2, ℤ/Nℤ)`-translates have nonnegatively supported `q_N`-expansions
with coefficients in `C.rNToComplex.range` lie in `projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.RiemannSurface UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section InfPolyDescent

private def nonnegSubringLaurent : Subring (LaurentSeries ℂ) where
  carrier := {L | ∀ k : ℤ, k < 0 → L.coeff k = 0}
  one_mem' k hk := by
    rw [HahnSeries.coeff_one, ite_eq_right hk.ne]
  mul_mem' {a b} ha hb k hk := by
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = k := (Finset.mem_antidiagonal.mp hx).2.2
    by_cases h1 : x.1 < 0
    · rw [ha x.1 h1, zero_mul]
    · rw [hb x.2 (by omega), mul_zero]
  zero_mem' k _ := by simp
  add_mem' {a b} ha hb k hk := by rw [HahnSeries.coeff_add, ha k hk, hb k hk, add_zero]
  neg_mem' {a} ha k hk := by rw [HahnSeries.coeff_neg, ha k hk, neg_zero]

private def finiteAtPointSubalgebra {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    (x : Γ.CompactifiedQuotient) : Subalgebra ℂ (MeromorphicFunction Γ.CompactifiedQuotient) where
  carrier := {f | f x ≠ ∞}
  mul_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, MeromorphicFunction.mul_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart ha).symm (MeromorphicFunction.coe_finitePart hb).symm]
    exact OnePoint.coe_ne_infty _
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, MeromorphicFunction.add_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart ha).symm (MeromorphicFunction.coe_finitePart hb).symm]
    exact OnePoint.coe_ne_infty _
  algebraMap_mem' c := by simp

private lemma polynomial_aeval_eval_in_lOneK_infinity {p : ℕ} [Fact p.Prime] {N m : ℕ}
    [NeZero N] [NeZero m] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} {B : RLocCyclotomicBridge p hm hcop E} (hmN : m ∣ N)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (x : LOneK N m hmN)
    (D : ℕ) (hD_lt : ∀ k : ℕ, D < k →
      (∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).coeff k = 0)
    (hD_lead : (∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).coeff D = 1)
    (h_eval0 : (∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).eval x.1.1 = 0)
    (Q : ℕ → Polynomial B.RLoc)
    (hQ_eq : ∀ k : ℕ, k ≤ D →
      ((Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹)
            ((Q k).map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)))) :
          MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        (∏ g : SL(2, ZMod N),
          (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).coeff k) :
    ∃ x₀ : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN), x₀.1 = x := by
  let u : LOneK N m hmN := (((jUnit hmN)⁻¹ : (LOneK N m hmN)ˣ) : LOneK N m hmN)
  let A_inf := Algebra.adjoin B.RLoc {u}
  let g_coeff (k : ℕ) : A_inf :=
    (Q k).eval₂ (algebraMap B.RLoc A_inf) ⟨u, Algebra.self_mem_adjoin_singleton B.RLoc u⟩
  let P_adjoin : Polynomial A_inf :=
    Polynomial.X ^ D + ∑ k ∈ Finset.range D, Polynomial.C (g_coeff k) * Polynomial.X ^ k
  have hdeg : (∑ k ∈ Finset.range D, Polynomial.C (g_coeff k) * Polynomial.X ^ k).degree <
      (D : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr
      fun _ hk ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt
        (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)))
  refine ⟨⟨x, P_adjoin, Polynomial.monic_X_pow_add hdeg, Subtype.ext <| Subtype.ext ?_⟩, rfl⟩
  let ψ : LOneK N m hmN →+* MeromorphicFunction
      ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient :=
    (modularFunctionField N).subtype.comp (LOneK N m hmN).subtype
  have hval_coeff (k : ℕ) (hk : k ≤ D) : ψ (g_coeff k).1 =
      (∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).coeff k := by
    rw [← hQ_eq k hk]
    have hg_eq : (g_coeff k).1 = (Q k).eval₂ (algebraMap B.RLoc (LOneK N m hmN)) u := by
      dsimp only [g_coeff]
      change A_inf.val.toRingHom ((Q k).eval₂ (algebraMap B.RLoc A_inf)
          ⟨u, Algebra.self_mem_adjoin_singleton B.RLoc u⟩) = _
      rw [Polynomial.hom_eval₂]
      rfl
    have hφ : ∀ r : B.RLoc, ψ (algebraMap B.RLoc (LOneK N m hmN) r) =
        algebraMap ℂ _ ((cyclotomicFieldToComplex m) (B.toCyclotomicField r)) := fun r ↦ by
      rw [halg]
      change ((modularFunctionFieldConst N (cycFieldToCycN hmN (B.toCyclotomicField r))).1 :
          MeromorphicFunction _) = _
      exact coe_modularFunctionFieldConst_apply _
    have hu : ψ u = Subgroup.compactifiedQuotientComap
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (ModularGroup.jMeromorphicFunction⁻¹) := by
      have hmul : (jUnit hmN : LOneK N m hmN) * u = 1 := Units.mul_inv (jUnit hmN)
      have hmul' := congrArg ψ hmul
      have hj : ψ (jUnit hmN : LOneK N m hmN) = Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction := coe_modularFunctionFieldMapOfLevelOne_apply _
      rw [map_mul, map_one, hj] at hmul'
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right hmul'
    rw [hg_eq, Polynomial.hom_eval₂, hu]
    have hmap : ((Q k).map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)).eval₂
        (algebraMap ℂ _) (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (ModularGroup.jMeromorphicFunction⁻¹)) =
        (Q k).eval₂ (ψ.comp (algebraMap B.RLoc (LOneK N m hmN)))
          (Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
            (ModularGroup.jMeromorphicFunction⁻¹)) := by
      rw [Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun r ↦ (hφ r).symm
    rw [← hmap, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply]
  change ψ (Polynomial.eval₂ (algebraMap A_inf (LOneK N m hmN)) x P_adjoin) = 0
  have hsum : Polynomial.eval₂ (algebraMap A_inf (LOneK N m hmN)) x
      (∑ k ∈ Finset.range D, Polynomial.C (g_coeff k) * Polynomial.X ^ k) =
      ∑ k ∈ Finset.range D, (g_coeff k).1 * x ^ k := by
    induction Finset.range D using Finset.induction with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Polynomial.eval₂_add, ih, Finset.sum_insert hk,
        Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_X]
      rfl
  dsimp only [P_adjoin]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, hsum, map_add, map_pow,
    map_sum]
  simp only [map_mul, map_pow]
  change (ψ x) ^ D + ∑ k ∈ Finset.range D, ψ (g_coeff k).1 * (ψ x) ^ k = 0
  rw [← h_eval0, Polynomial.eval_eq_sum_range]
  have hP_deg : (∏ g : SL(2, ZMod N),
      (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).natDegree = D := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hD_lt
    · exact Polynomial.le_natDegree_of_ne_zero (hD_lead ▸ one_ne_zero)
  rw [hP_deg, Finset.sum_range_succ, hD_lead, one_mul, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hval_coeff k (Nat.le_of_lt (Finset.mem_range.mp hk))]
  rfl

theorem mem_infinityChart_of_qExpansion_mem_rN {p : ℕ} [Fact p.Prime] {N m L : ℕ}
    [NeZero N] [NeZero m] [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    (hmN : m ∣ N) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (x : LOneK N m hmN)
    (hx_hol : ∀ τ : ℍ, ModularForm.j τ ≠ 0 →
      (x.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) ≠ ∞)
    (hx_km : (x.1.1 : MeromorphicFunction _) ∈
      coeffSubfield (cuspDatumInftyGamma N) (Subfield.closure {z : ℂ | z ^ m = 1}))
    (hx_ord : ∀ (g : SL(2, ZMod N)) (k : ℤ), k < 0 →
      (laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionActionZMod N g) x.1.1)).coeff k = 0)
    (hx_int : ∀ (g : SL(2, ZMod N)) (k : ℤ),
      (laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionActionZMod N g) x.1.1)).coeff k ∈ Set.range C.rNToComplex) :
    ∃ x₀ : projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN), x₀.1 = x := by
  classical
  let F := MeromorphicFunction
    ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let P : Polynomial F :=
    ∏ g : SL(2, ZMod N),
      (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))
  obtain ⟨hP_mon, hP_eval, hP_coeff⟩ := symmetric_product_poly_mem_levelOne_km hmN x hx_km
  have hP_hol (k : ℕ) (τ : ℍ) (hτ : ModularForm.j τ ≠ 0) :
      P.coeff k (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
    let S := finiteAtPointSubalgebra (Γ := (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R)
      (ofQuotient (Quotient.mk _ τ))
    have hx_g : ∀ g : SL(2, ZMod N),
        unop (modularFunctionActionZMod N g) x.1.1 ∈ S := fun g ↦ by
      obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective g
      change unop (modularFunctionActionZMod N _) x.1.1 (ofQuotient (Quotient.mk _ τ)) ≠ ∞
      rw [modularFunctionActionZMod_map, modularFunctionAction_apply_ofQuotient]
      refine hx_hol (γ • τ) ?_
      have hj_eq : ModularForm.j (γ • τ) = ModularForm.j τ := by simp
      rw [hj_eq]
      exact hτ
    let P_S : Polynomial S :=
      ∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C ⟨unop (modularFunctionActionZMod N g) x.1.1, hx_g g⟩)
    have hmap : P_S.map S.val.toRingHom = P := by
      dsimp only [P_S, P]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have hc := congrArg (fun Q : Polynomial F ↦ Q.coeff k) hmap
    rw [Polynomial.coeff_map] at hc
    rw [← hc]
    exact (P_S.coeff k).2
  have h_coeff_nonneg (k : ℕ) (n : ℤ) (hn : n < 0) :
      (laurentQExpansion (cuspDatumInftyGamma N) (P.coeff k)).coeff n = 0 := by
    let φ := laurentQExpansion (cuspDatumInftyGamma N)
    have hmap : P.map φ.toRingHom =
        ∏ g : SL(2, ZMod N), (Polynomial.X - Polynomial.C (φ (unop (modularFunctionActionZMod N g) x.1.1))) := by
      dsimp only [P]; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have hc := congrArg (fun Q : Polynomial (LaurentSeries ℂ) ↦ Q.coeff k) hmap
    rw [Polynomial.coeff_map] at hc
    change (φ.toRingHom (P.coeff k)).coeff n = 0
    rw [hc]
    exact poly_prod_X_sub_C_coeff_mem nonnegSubringLaurent Finset.univ
      (fun g ↦ φ (unop (modularFunctionActionZMod N g) x.1.1)) (fun g _ ↦ hx_ord g) k n hn
  have h_coeff_rN (k : ℕ) (n : ℤ) :
      (laurentQExpansion (cuspDatumInftyGamma N) (P.coeff k)).coeff n ∈ Set.range C.rNToComplex := by
    let φ := laurentQExpansion (cuspDatumInftyGamma N)
    have hmap : P.map φ.toRingHom =
        ∏ g : SL(2, ZMod N), (Polynomial.X - Polynomial.C (φ (unop (modularFunctionActionZMod N g) x.1.1))) := by
      dsimp only [P]; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have hc := congrArg (fun Q : Polynomial (LaurentSeries ℂ) ↦ Q.coeff k) hmap
    rw [Polynomial.coeff_map] at hc
    change (φ.toRingHom (P.coeff k)).coeff n ∈ Set.range C.rNToComplex
    rw [hc]
    exact poly_prod_X_sub_C_coeff_mem (coeffSubringLaurent C.rNToComplex.range) Finset.univ
      (fun g ↦ φ (unop (modularFunctionActionZMod N g) x.1.1)) (fun g _ ↦ hx_int g) k n
  have hQ_ex : ∀ k : ℕ, ∃ Q : Polynomial B.RLoc,
      ((Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          (Polynomial.aeval (ModularGroup.jMeromorphicFunction⁻¹)
            (Q.map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)))) : F) = P.coeff k := by
    intro k
    obtain ⟨G, hG_eq, hG_km⟩ := hP_coeff k
    have hG_hol : ∀ τ : ℍ, ModularForm.j τ ≠ 0 → G (ofQuotient (Quotient.mk _ τ)) ≠ ∞ := by
      intro τ hτ
      have hcomp : Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R G
          (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ)) := by
        rw [Subgroup.compactifiedQuotientComap_apply, Subgroup.compactifiedQuotientMap_ofQuotient]
        rfl
      rw [← hcomp, hG_eq]
      exact hP_hol k τ hτ
    have hG_ord : ∀ n : ℤ, n < 0 → (laurentQExpansion ModularGroup.cuspDatumInfty G).coeff n = 0 := by
      intro n hn
      let d : ℕ+ := ⟨N, NeZero.pos N⟩
      have hd : ((d : ℕ) : ℤ) = (N : ℤ) := rfl
      have hcomp := Subgroup.CompactifiedQuotient.laurentQExpansion_compactifiedQuotientComap
        (D := cuspDatumInftyGamma N) (E := ModularGroup.cuspDatumInfty) (d := d)
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
        (by simp [cuspDatumInftyGamma_scaling, ModularGroup.cuspDatumInfty_scaling])
        (by rw [cuspDatumInftyGamma_width, ModularGroup.cuspDatumInfty_width, mul_one]; rfl) G
      have hc := congrArg (fun L : LaurentSeries ℂ ↦ L.coeff (N * n)) hcomp
      rw [hG_eq, show (N : ℤ) * n = (d : ℤ) * n from by rw [hd],
        LaurentSeries.coeff_expand_mul] at hc
      rw [← hc]
      exact h_coeff_nonneg k (N * n) (mul_neg_of_pos_of_neg (Int.natCast_pos.mpr (NeZero.pos N)) hn)
    obtain ⟨qCyc, hqCyc⟩ := levelOne_jInv_poly_of_poles_and_order G hG_hol hG_ord hG_km
    have hQ_rLoc : ∀ i : ℕ, ∃ r : B.RLoc, B.toCyclotomicField r = qCyc.coeff i :=
      poly_coeff_mem_rLoc_of_jInv B hmL C qCyc fun n ↦ by
        rw [hqCyc, hG_eq]
        exact h_coeff_rN k n
    let Q : Polynomial B.RLoc :=
      ∑ i ∈ Finset.range (qCyc.natDegree + 1), Polynomial.C (hQ_rLoc i).choose * Polynomial.X ^ i
    refine ⟨Q, ?_⟩
    have hQ_map : Q.map B.toCyclotomicField = qCyc := by
      ext t
      rw [Polynomial.coeff_map]
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
        Finset.mem_range]
      split_ifs with ht
      · exact (hQ_rLoc t).choose_spec
      · rw [map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : qCyc.natDegree < t)).symm
    rw [← Polynomial.map_map, hQ_map, hqCyc, hG_eq]
  choose Q hQ using hQ_ex
  let D := Fintype.card (SL(2, ZMod N))
  have hD_natDeg : P.natDegree = D := by
    dsimp only [P, D]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  exact polynomial_aeval_eval_in_lOneK_infinity hmN halg x D
    (fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hD_natDeg ▸ hk))
    (hD_natDeg ▸ hP_mon.coeff_natDegree) hP_eval Q fun k _ ↦ hQ k

end InfPolyDescent

end Lib.HilbertModularForms.Silliman.DegreeOne
