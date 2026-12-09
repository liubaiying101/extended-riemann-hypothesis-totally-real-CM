module

public import Lib.HilbertModularForms.Silliman.DegreeOne.CuspUnramJUnit
public import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKSymProd
public import TauCeti.AlgebraicGeometry.Normalization.ProjectiveLine
import Lib.HilbertModularForms.Silliman.DegreeOne.LOneKDVRValuation
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Holomorphic

/-!
# Chart Integrality Criterion for `LOneK` (`g = 1`)

Proves:
1. `mem_finiteChart_of_qExpansion_mem_rN`: elements of `LOneK N m hmN` holomorphic on `Y(N)`
   whose `SL(2, ℤ/Nℤ)`-translates have `q_N`-coefficients in `C.rNToComplex.range` lie in
   `projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN)`.
2. `mem_infinityChart_of_qExpansion_mem_rN`: elements holomorphic on `Y(N) \ {j = 0}` whose
   `SL(2, ℤ/Nℤ)`-translates have nonnegatively supported `q_N`-expansions with coefficients in
   `C.rNToComplex.range` lie in `projectiveLineNormalization.infinityChart B.RLoc (jUnit hmN)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Matrix.SpecialLinearGroup MulOpposite NumberField
  OnePoint Subgroup.CompactifiedQuotient TauCeti TauCeti.AlgebraicGeometry
  TauCeti.RiemannSurface UpperHalfPlane Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped IntermediateField Matrix MatrixGroups ModularForm Polynomial

namespace Lib.HilbertModularForms.Silliman.DegreeOne

section PolyDescent

def coeffSubringLaurent (R : Subring ℂ) : Subring (LaurentSeries ℂ) where
  carrier := {L | ∀ k : ℤ, L.coeff k ∈ R}
  one_mem' k := by
    by_cases hk : k = 0
    · subst hk; simp [R.one_mem]
    · rw [HahnSeries.coeff_one, ite_eq_right hk]; exact R.zero_mem
  mul_mem' {a b} ha hb k := by
    rw [HahnSeries.coeff_mul]
    exact R.sum_mem fun x _ ↦ R.mul_mem (ha x.1) (hb x.2)
  zero_mem' k := by simp [R.zero_mem]
  add_mem' {a b} ha hb k := R.add_mem (ha k) (hb k)
  neg_mem' {a} ha k := R.neg_mem (ha k)

theorem poly_prod_X_sub_C_coeff_mem {R : Type*} [CommRing R] (S : Subring R)
    {ι : Type*} (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ S) (k : ℕ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k ∈ S := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> [exact S.one_mem; exact S.zero_mem]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Polynomial.coeff_mul]
    refine S.sum_mem fun x _ ↦ S.mul_mem ?_ (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) x.2)
    have hi_mem : f i ∈ S := hf i (Finset.mem_insert_self i s)
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    refine S.sub_mem ?_ ?_
    · split_ifs <;> [exact S.one_mem; exact S.zero_mem]
    · split_ifs <;> [exact hi_mem; exact S.zero_mem]

private lemma polynomial_aeval_eval_in_lOneK_finite {p : ℕ} [Fact p.Prime] {N m : ℕ}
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
          (Polynomial.aeval ModularGroup.jMeromorphicFunction
            ((Q k).map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)))) :
          MeromorphicFunction
            ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient) =
        (∏ g : SL(2, ZMod N),
          (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))).coeff k) :
    ∃ x₀ : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN), x₀.1 = x := by
  let u : LOneK N m hmN := (jUnit hmN : LOneK N m hmN)
  let A₀ := Algebra.adjoin B.RLoc {u}
  let g_coeff (k : ℕ) : A₀ :=
    (Q k).eval₂ (algebraMap B.RLoc A₀) ⟨u, Algebra.self_mem_adjoin_singleton B.RLoc u⟩
  let P_adjoin : Polynomial A₀ :=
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
      change A₀.val.toRingHom ((Q k).eval₂ (algebraMap B.RLoc A₀)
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
        ModularGroup.jMeromorphicFunction :=
      coe_modularFunctionFieldMapOfLevelOne_apply _
    rw [hg_eq, Polynomial.hom_eval₂, hu]
    have hmap : ((Q k).map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)).eval₂
        (algebraMap ℂ _) (Subgroup.compactifiedQuotientComap
          (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
          ModularGroup.jMeromorphicFunction) =
        (Q k).eval₂ (ψ.comp (algebraMap B.RLoc (LOneK N m hmN)))
          (Subgroup.compactifiedQuotientComap
            (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R
            ModularGroup.jMeromorphicFunction) := by
      rw [Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext fun r ↦ (hφ r).symm
    rw [← hmap, ← Polynomial.aeval_def, ← Polynomial.aeval_algHom_apply]
  change ψ (Polynomial.eval₂ (algebraMap A₀ (LOneK N m hmN)) x P_adjoin) = 0
  have hsum : Polynomial.eval₂ (algebraMap A₀ (LOneK N m hmN)) x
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

theorem mem_finiteChart_of_qExpansion_mem_rN {p : ℕ} [Fact p.Prime] {N m L : ℕ}
    [NeZero N] [NeZero m] [NeZero L] {hm : 0 < m} {hcop : Nat.Coprime m p}
    {E : UnramifiedCyclotomicExt p ℤ_[p] m} (B : RLocCyclotomicBridge p hm hcop E)
    (hmN : m ∣ N) (hmL : m ∣ L) (C : CuspLocalLiftBridge B hmL)
    [Algebra B.RLoc (LOneK N m hmN)]
    (halg : algebraMap B.RLoc (LOneK N m hmN) = rLocToLOneK B hmN)
    (x : LOneK N m hmN)
    (hx_hol : ∀ τ : ℍ, (x.1.1 : MeromorphicFunction _) (ofQuotient (Quotient.mk _ τ)) ≠ (∞ : OnePoint ℂ))
    (hx_km : (x.1.1 : MeromorphicFunction _) ∈
      coeffSubfield (cuspDatumInftyGamma N) (Subfield.closure {z : ℂ | z ^ m = 1}))
    (hx_int : ∀ (g : SL(2, ZMod N)) (k : ℤ),
      (laurentQExpansion (cuspDatumInftyGamma N)
        (unop (modularFunctionActionZMod N g) x.1.1)).coeff k ∈ Set.range C.rNToComplex) :
    ∃ x₀ : projectiveLineNormalization.finiteChart B.RLoc (jUnit hmN), x₀.1 = x := by
  classical
  let Km := Subfield.closure {z : ℂ | z ^ m = 1}
  let F := MeromorphicFunction
    ((_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let P : Polynomial F :=
    ∏ g : SL(2, ZMod N),
      (Polynomial.X - Polynomial.C (unop (modularFunctionActionZMod N g) x.1.1))
  obtain ⟨hP_mon, hP_eval, hP_coeff⟩ := symmetric_product_poly_mem_levelOne_km hmN x hx_km
  have hx_hol_S : x.1.1 ∈ MeromorphicFunction.holomorphicSubalgebra (Set.range (ofQuotient (Γ :=
      (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R))) := by
    rw [MeromorphicFunction.mem_holomorphicSubalgebra, Set.forall_mem_range]
    intro q; induction q using Quotient.inductionOn with | h τ => exact hx_hol τ
  have hP_hol (k : ℕ) : P.coeff k ∈ MeromorphicFunction.holomorphicSubalgebra (Set.range (ofQuotient (Γ :=
      (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R))) := by
    let S := MeromorphicFunction.holomorphicSubalgebra (Set.range (ofQuotient (Γ :=
      (_root_.CongruenceSubgroup.Gamma N).map sl2zToPSL2R)))
    let P_S : Polynomial S :=
      ∏ g : SL(2, ZMod N),
        (Polynomial.X - Polynomial.C ⟨unop (modularFunctionActionZMod N g) x.1.1,
          unop_modularFunctionActionZMod_mem_holomorphicSubalgebra_iff g |>.mpr hx_hol_S⟩)
    have hmap : P_S.map S.val.toRingHom = P := by
      dsimp only [P_S, P]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun g _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]; rfl
    have hc := congrArg (fun Q : Polynomial F ↦ Q.coeff k) hmap
    rw [Polynomial.coeff_map] at hc
    rw [← hc]
    exact (P_S.coeff k).2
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
          (Polynomial.aeval ModularGroup.jMeromorphicFunction
            (Q.map ((cyclotomicFieldToComplex m).comp B.toCyclotomicField)))) : F) = P.coeff k := by
    intro k
    obtain ⟨G, hG_eq, hG_km⟩ := hP_coeff k
    have hG_hol : G ∈ MeromorphicFunction.holomorphicSubalgebra
        (Set.range (ofQuotient (Γ := psl2zToPSL2R.range))) :=
      (Subgroup.compactifiedQuotientComap_mem_holomorphicSubalgebra_iff
        (_root_.CongruenceSubgroup.Gamma N).map_sl2zToPSL2R_le_range_psl2zToPSL2R).mp
        (hG_eq ▸ hP_hol k)
    rw [ModularGroup.holomorphicSubalgebra_range_ofQuotient_eq_adjoin,
      Algebra.adjoin_singleton_eq_range_aeval] at hG_hol
    obtain ⟨pℂ, hpℂ⟩ := hG_hol
    change Polynomial.aeval ModularGroup.jMeromorphicFunction pℂ = G at hpℂ
    obtain ⟨pK, qK, hqK, hG_rat⟩ := ModularGroup.mem_coeffSubfield_cuspDatumInfty_iff.mp hG_km
    obtain ⟨rK, hrK⟩ := poly_map_mem_subfield_of_aeval_j_mem Km pℂ pK qK hqK (hpℂ.trans hG_rat)
    let rCyc : Polynomial (CyclotomicField m ℚ) :=
      rK.map ((cyclotomicFieldComplexEquiv m).symm.toRingHom)
    have hrCyc : rCyc.map (cyclotomicFieldToComplex m) = pℂ := by
      rw [← hrK, Polynomial.map_map]
      congr 1
      ext ⟨z, hz⟩
      exact congrArg Subtype.val ((cyclotomicFieldComplexEquiv m).apply_symm_apply ⟨z, hz⟩)
    have hQ_rLoc : ∀ i : ℕ, ∃ r : B.RLoc, B.toCyclotomicField r = rCyc.coeff i :=
      poly_coeff_mem_rLoc_of_j B hmL C rCyc fun n ↦ by
        rw [hrCyc, hpℂ, hG_eq]
        exact h_coeff_rN k n
    let Q : Polynomial B.RLoc :=
      ∑ i ∈ Finset.range (rCyc.natDegree + 1), Polynomial.C (hQ_rLoc i).choose * Polynomial.X ^ i
    refine ⟨Q, ?_⟩
    have hQ_map : Q.map B.toCyclotomicField = rCyc := by
      ext t
      rw [Polynomial.coeff_map]
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
        Finset.mem_range]
      split_ifs with ht
      · exact (hQ_rLoc t).choose_spec
      · rw [map_zero]
        exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rCyc.natDegree < t)).symm
    rw [← Polynomial.map_map, hQ_map, hrCyc, hpℂ, hG_eq]
  choose Q hQ using hQ_ex
  let D := Fintype.card (SL(2, ZMod N))
  have hD_natDeg : P.natDegree = D := by
    dsimp only [P, D]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
    simp
  exact polynomial_aeval_eval_in_lOneK_finite hmN halg x D
    (fun k hk ↦ Polynomial.coeff_eq_zero_of_natDegree_lt (hD_natDeg ▸ hk))
    (hD_natDeg ▸ hP_mon.coeff_natDegree) hP_eval Q fun k _ ↦ hQ k

end PolyDescent

end Lib.HilbertModularForms.Silliman.DegreeOne
