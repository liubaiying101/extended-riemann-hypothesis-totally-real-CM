module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixQDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixSpan
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `f⁶ / E₆^g` Integrality & `q`-Expansion Bridge (`modularRatioSix_bridge`)

Proves:
1. `exists_clear_denom_integral_of_map`: descends `ℂ[(J - 1728)⁻¹]`-integrality to
   `ϖ^m * h ∈ integralClosure A₀ L` via `exists_span_K₀_of_span_ℂ` and DVR denominator clearing.
2. `modularRatioSix_bridge`: full `modularRatio_bridge` component of `ClassicalX1Datum` using
   `f⁶ / E₆^g` (`modularRatioSix`).
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup Filter HahnSeries IsLocalRing ModularForm PowerSeries
  Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups Topology

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section BridgeHelpers

private lemma dvr_clear_denom {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ) {ι : Type*} [Fintype ι] (c : ι → FractionRing O) :
    ∃ (M : ℕ) (o : ι → O), ∀ i : ι,
      algebraMap O (FractionRing O) ϖ ^ M * c i = algebraMap O (FractionRing O) (o i) := by
  classical
  have hsingle : ∀ x : FractionRing O, ∃ (n : ℕ) (o : O),
      algebraMap O (FractionRing O) ϖ ^ n * x = algebraMap O (FractionRing O) o := by
    intro x
    obtain ⟨a, b, hb0, rfl⟩ := IsFractionRing.div_surjective (A := O) x
    have hb_ne : (b : O) ≠ 0 := nonZeroDivisors.ne_zero hb0
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb_ne hϖ
    refine ⟨n, a * (u⁻¹ : Oˣ), ?_⟩
    have hb_eq : (b : O) = (u : O) * ϖ ^ n := hu
    have hu0 : algebraMap O (FractionRing O) (u : O) ≠ 0 := by
      rw [← map_zero (algebraMap O (FractionRing O))]
      exact (IsFractionRing.injective O (FractionRing O)).ne u.ne_zero
    have hϖ0 : algebraMap O (FractionRing O) ϖ ≠ 0 := by
      rw [← map_zero (algebraMap O (FractionRing O))]
      exact (IsFractionRing.injective O (FractionRing O)).ne hϖ.ne_zero
    rw [hb_eq, map_mul, map_mul, map_pow]
    have hinv : algebraMap O (FractionRing O) (u : O) *
        algebraMap O (FractionRing O) ((u⁻¹ : Oˣ) : O) = 1 := by
      rw [← map_mul]; simp
    calc algebraMap O (FractionRing O) ϖ ^ n *
          (algebraMap O (FractionRing O) a /
            (algebraMap O (FractionRing O) (u : O) * algebraMap O (FractionRing O) ϖ ^ n))
        = algebraMap O (FractionRing O) a / algebraMap O (FractionRing O) (u : O) := by
          field_simp [pow_ne_zero n hϖ0, hu0]
      _ = algebraMap O (FractionRing O) a * algebraMap O (FractionRing O) ((u⁻¹ : Oˣ) : O) := by
          rw [div_eq_iff hu0, mul_assoc, mul_comm (algebraMap O (FractionRing O) ((u⁻¹ : Oˣ) : O)),
            hinv, mul_one]
  choose n_seq o_seq h_seq using hsingle
  let M := Finset.univ.sup fun i : ι ↦ n_seq (c i)
  refine ⟨M, fun i ↦ ϖ ^ (M - n_seq (c i)) * o_seq (c i), fun i ↦ ?_⟩
  have hle : n_seq (c i) ≤ M := Finset.le_sup (f := fun i : ι ↦ n_seq (c i)) (Finset.mem_univ i)
  have hsplit : M = (M - n_seq (c i)) + n_seq (c i) := by omega
  conv_lhs => rw [hsplit, _root_.pow_add, mul_assoc, h_seq (c i)]
  rw [← map_pow, ← map_mul]

theorem exists_clear_denom_integral_of_map
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'5 : 5 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {ζ : O} (hζ : IsPrimitiveRoot ζ (2 ^ b * M')) (h0_inf : IsUnit (1 - ζ))
    (hι_ζ : ιK (algebraMap O (FractionRing O) ζ) =
      Complex.exp (2 * Real.pi * Complex.I / ↑(2 ^ b * M')))
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)]
    (h_alg : LOf O hb (by omega : 4 ≤ M'))
    (hint : IsIntegral
      (Algebra.adjoin ℂ
        ({((JMeromorphic N - algebraMap ℂ _ 1728)⁻¹ :
            MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient)}))
      (yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 h_alg).1) :
    let hM'4 : 4 ≤ M' := by omega
    let A₀ := A₀Of O hM'4 hM'
    let L := LOf O hb hM'4
    let _ : Algebra A₀ L := (a₀ToLOf O hb hM'4 hM').toAlgebra
    ∃ (m : ℕ) (b_alg : integralClosure A₀ L),
      algebraMap A₀ L (algebraMap O A₀ ϖ) ^ m * h_alg =
        algebraMap (integralClosure A₀ L) L b_alg := by
  classical
  have hM'4 : 4 ≤ M' := by omega
  let K₀ := FractionRing O
  let L := LOf O hb hM'4
  let A₀ := A₀Of O hM'4 hM'
  let _ : Algebra K₀ L := (lOfBaseHom O hb hM'4).toAlgebra
  let _ : Algebra A₀ L := (a₀ToLOf O hb hM'4 hM').toAlgebra
  let _ : Algebra O L := ((a₀ToLOf O hb hM'4 hM').comp (algebraMap O A₀)).toAlgebra
  have hO_L : ∀ r : O, algebraMap O L r = algebraMap A₀ L (algebraMap O A₀ r) := fun _ ↦ rfl
  have hL_O : ∀ r : O, lOfBaseHom O hb hM'4 (algebraMap O K₀ r) = algebraMap O L r := fun r ↦ by
    symm
    change a₀ToLOf O hb hM'4 hM' (algebraMap O A₀ r) = _
    dsimp only [a₀ToLOf, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have h2 : algebraMap A₀ (xOneField O M') (algebraMap O A₀ r) =
        algebraMap (yOneBaseRing O M') (xOneField O M') (baseToYOneRingHom O M' r) := rfl
    rw [h2, baseChangeFracIso_algebraMap, baseChangeYOneRingHom_comp_base,
      fracForgetDyadicRingHom_algebraMap, yOneForgetDyadicRingHom_comp_base]
    rfl
  let φ := yOneFieldEmb O ιK hb hM'4 hN_eq hN4
  let M_f := MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let u_M : M_f := (JMeromorphic N - algebraMap ℂ M_f 1728)⁻¹
  let Ainv := Algebra.adjoin ℂ ({u_M} : Set M_f)
  obtain ⟨P, hP_monic, hP_eval⟩ := hint
  have hd_pos : 0 < P.natDegree := by
    by_contra h0
    have hd0 : P.natDegree = 0 := by omega
    have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hd0
    rw [hP1, Polynomial.eval₂_one] at hP_eval
    exact one_ne_zero hP_eval
  let d := P.natDegree
  have hcoeff_poly : ∀ k : Fin d, ∃ q : Polynomial ℂ,
      ((P.coeff (k : ℕ) : Ainv) : M_f) = Polynomial.aeval u_M q := fun k ↦ by
    have hmem := (P.coeff (k : ℕ)).2
    obtain ⟨q, hq⟩ := (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval ℂ u_M) _).mp hmem
    exact ⟨q, hq.symm⟩
  choose q_k hq_k using hcoeff_poly
  let D := Finset.univ.sup fun k : Fin d ↦ (q_k k).natDegree
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4' : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4'
  let j_L : L := (lOfEquiv O hb hM'4).symm
    (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) _ (jUniv K₀ (2 ^ b * M')))
  let uInv_A₀ : A₀ :=
    ⟨((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M'),
      isIntegral_algebraMap (R := Algebra.adjoin O
        {((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M')})
        (x := ⟨_, Algebra.subset_adjoin rfl⟩)⟩
  let u_L : L := a₀ToLOf O hb hM'4 hM' uInv_A₀
  have hu_map : (φ u_L).1 = u_M := by
    have huL_eq : u_L = (j_L - 1728)⁻¹ := a₀ToLOf_jUniv O hb hM'4 hM'
    rw [huL_eq, map_inv₀, map_sub, map_ofNat, jUniv_map_emb_aux]
    rfl
  let eIdx : Fin ((D + 1) * d) ≃ Fin (D + 1) × Fin d := finProdFinEquiv.symm
  let w : Fin ((D + 1) * d) → L := fun i ↦
    u_L ^ ((eIdx i).1 : ℕ) * h_alg ^ ((eIdx i).2 : ℕ)
  have hspan_ℂ : φ (h_alg ^ d) ∈
      Submodule.span ℂ (Set.range fun i : Fin ((D + 1) * d) ↦ φ (w i)) := by
    have hsum_F : φ (h_alg ^ d) =
        ∑ k : Fin d, ∑ a : Fin (D + 1),
          (-(q_k k).coeff (a : ℕ)) • φ (u_L ^ (a : ℕ) * h_alg ^ (k : ℕ)) := by
      apply Subtype.ext
      have hlead : P = Polynomial.X ^ d + ∑ i ∈ Finset.range d,
          Polynomial.C (P.coeff i) * Polynomial.X ^ i := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun n ↦ ?_)
        change P.coeff n = (Polynomial.X ^ d + ∑ i ∈ Finset.range d,
          Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff n
        have hsc : (∑ i ∈ Finset.range d, Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff n =
            ∑ i ∈ Finset.range d, (Polynomial.C (P.coeff i) * Polynomial.X ^ i).coeff n := by
          change Polynomial.lcoeff Ainv n _ = _
          rw [map_sum]; rfl
        rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, hsc]
        simp only [Polynomial.coeff_C_mul_X_pow]
        by_cases hn : n < d
        · have hnd : n ≠ d := by omega
          simp [hnd, hn]
        · have hne_lt : ∀ i ∈ Finset.range d, n ≠ i := fun i hi ↦ by
            rw [Finset.mem_range] at hi; omega
          have hsum0 : (∑ i ∈ Finset.range d, if n = i then P.coeff i else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr fun hni ↦ absurd hni (hne_lt i hi)
          rw [hsum0, add_zero]
          by_cases hnd : n = d
          · subst hnd
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            exact hP_monic.leadingCoeff
          · simp [hnd, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]
      have hev := hP_eval
      rw [hlead, Polynomial.eval₂_add, Polynomial.eval₂_X_pow] at hev
      change (φ h_alg).1 ^ d + (Polynomial.eval₂RingHom (algebraMap Ainv M_f) (φ h_alg).1)
          (∑ i ∈ Finset.range d, Polynomial.C (P.coeff i) * Polynomial.X ^ i) = 0 at hev
      rw [map_sum] at hev
      have h1 : (φ h_alg).1 ^ d =
          -∑ i ∈ Finset.range d, ((P.coeff i : Ainv) : M_f) * (φ h_alg).1 ^ i := by
        have := eq_neg_of_add_eq_zero_left hev
        refine this.trans ?_
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
          Polynomial.eval₂_X_pow]; rfl
      have hcoe_pow : (φ (h_alg ^ d) : M_f) = (φ h_alg : M_f) ^ d := by
        rw [map_pow]; rfl
      rw [hcoe_pow, h1]
      change -(∑ i ∈ Finset.range d, ((P.coeff i : Ainv) : M_f) * (φ h_alg).1 ^ i) =
        ((FunctionFieldX1 N).val (∑ k : Fin d, ∑ a : Fin (D + 1),
          (-(q_k k).coeff (a : ℕ)) • (φ (u_L ^ (a : ℕ) * h_alg ^ (k : ℕ)))))
      rw [map_sum, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, hq_k k]
      have hdeg : (q_k k).natDegree ≤ D :=
        Finset.le_sup (f := fun k : Fin d ↦ (q_k k).natDegree) (Finset.mem_univ k)
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), ← Fin.sum_univ_eq_sum_range,
        Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hsm : ((FunctionFieldX1 N).val ((-(q_k k).coeff (a : ℕ)) •
          φ (u_L ^ (a : ℕ) * h_alg ^ (k : ℕ)))) =
          algebraMap ℂ M_f (-(q_k k).coeff (a : ℕ)) * (u_M ^ (a : ℕ) * (φ h_alg).1 ^ (k : ℕ)) := by
        rw [Algebra.smul_def, map_mul, AlgHom.commutes]
        congr 1; rw [map_mul, map_pow, map_pow]; simp [hu_map]
      rw [hsm, map_neg, neg_mul]
      congr 1
      have hsm_a : ((q_k k).coeff (a : ℕ) • u_M ^ (a : ℕ)) =
          algebraMap ℂ M_f ((q_k k).coeff (a : ℕ)) * u_M ^ (a : ℕ) := Algebra.smul_def _ _
      rw [hsm_a, mul_assoc]
    rw [hsum_F]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.sum_mem _ fun a _ ↦ ?_
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨eIdx.symm (a, k), ?_⟩)
    dsimp only [w]; rw [eIdx.apply_symm_apply]
  have hspan_K₀ := exists_span_K₀_of_span_ℂ O ιK hb hM'5 hM' hϖ hζ h0_inf hι_ζ hN_eq hN4 w
    (h_alg ^ d) hspan_ℂ
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan_K₀
  obtain ⟨c_f, hc_f⟩ := hspan_K₀
  obtain ⟨m, o, ho⟩ := dvr_clear_denom hϖ (fun i : Fin ((D + 1) * d) ↦ c_f i)
  have ho_eq : ∀ i, algebraMap O L ϖ ^ m * lOfBaseHom O hb hM'4 (c_f i) =
      algebraMap O L (o i) := fun i ↦ by
    have h1 := congrArg (lOfBaseHom O hb hM'4) (ho i)
    rw [map_mul, map_pow, hL_O, hL_O] at h1
    exact h1
  let a₀_coeff : Fin (D + 1) × Fin d → A₀ := fun ⟨a, k⟩ ↦
    algebraMap O A₀ (o (eIdx.symm (a, k))) * algebraMap O A₀ (ϖ ^ (m * (d - 1 - (k : ℕ)))) *
      uInv_A₀ ^ (a : ℕ)
  let Q : Polynomial A₀ := Polynomial.X ^ d -
    ∑ k : Fin d, Polynomial.C (∑ a : Fin (D + 1), a₀_coeff (a, k)) * Polynomial.X ^ (k : ℕ)
  have hQ_monic : Q.Monic := by
    have hdeg_sum : (∑ k : Fin d, Polynomial.C (∑ a : Fin (D + 1), a₀_coeff (a, k)) *
        Polynomial.X ^ (k : ℕ)).natDegree < d :=
      lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _)
        ((Finset.sup_lt_iff hd_pos).mpr fun k _ ↦
          lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ _) k.2)
    have hdeg_lt : (∑ k : Fin d, Polynomial.C (∑ a : Fin (D + 1), a₀_coeff (a, k)) *
        Polynomial.X ^ (k : ℕ)).degree < (d : WithBot ℕ) :=
      lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hdeg_sum)
    exact Polynomial.monic_X_pow_sub hdeg_lt
  have hQ_eval : Polynomial.eval₂ (algebraMap A₀ L) (algebraMap O L ϖ ^ m * h_alg) Q = 0 := by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero]
    change _ = (Polynomial.eval₂RingHom (algebraMap A₀ L) (algebraMap O L ϖ ^ m * h_alg))
      (∑ k : Fin d, Polynomial.C (∑ a : Fin (D + 1), a₀_coeff (a, k)) * Polynomial.X ^ (k : ℕ))
    rw [map_sum]
    rw [mul_pow, ← pow_mul, mul_comm m d]
    calc algebraMap O L ϖ ^ (d * m) * h_alg ^ d
        = algebraMap O L ϖ ^ (d * m) *
            ∑ i : Fin ((D + 1) * d), lOfBaseHom O hb hM'4 (c_f i) * w i := by
          congr 1; rw [← hc_f, Finsupp.sum]
          refine (Finset.sum_subset (Finset.subset_univ c_f.support) (fun i _ hi ↦ by
            simp [Finsupp.notMem_support_iff.mp hi])).trans rfl
      _ = ∑ i : Fin ((D + 1) * d),
            algebraMap O L ϖ ^ (d * m) * (lOfBaseHom O hb hM'4 (c_f i) * w i) := by
          rw [Finset.mul_sum]
      _ = ∑ p : Fin (D + 1) × Fin d,
            algebraMap O L ϖ ^ (d * m) * (lOfBaseHom O hb hM'4 (c_f (eIdx.symm p)) *
              (u_L ^ (p.1 : ℕ) * h_alg ^ (p.2 : ℕ))) := by
          refine Fintype.sum_equiv eIdx _ _ fun i ↦ ?_
          simp only [w, Equiv.symm_apply_apply]
      _ = ∑ k : Fin d, ∑ a : Fin (D + 1),
            algebraMap A₀ L (a₀_coeff (a, k)) * (algebraMap O L ϖ ^ m * h_alg) ^ (k : ℕ) := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp only
          have hpow_split : d * m = m + m * (d - 1 - (k : ℕ)) + m * (k : ℕ) := by
            have hk : (k : ℕ) + 1 ≤ d := k.2
            calc d * m = (1 + (d - 1 - (k : ℕ)) + (k : ℕ)) * m := by congr 1; omega
              _ = m + m * (d - 1 - (k : ℕ)) + m * (k : ℕ) := by ring
          have ho' := ho_eq (eIdx.symm (a, k))
          calc algebraMap O L ϖ ^ (d * m) * (lOfBaseHom O hb hM'4 (c_f (eIdx.symm (a, k))) *
                  (u_L ^ (a : ℕ) * h_alg ^ (k : ℕ)))
              = (algebraMap O L ϖ ^ m * lOfBaseHom O hb hM'4 (c_f (eIdx.symm (a, k)))) *
                  (algebraMap O L ϖ ^ (m * (d - 1 - (k : ℕ))) * u_L ^ (a : ℕ)) *
                  (algebraMap O L ϖ ^ (m * (k : ℕ)) * h_alg ^ (k : ℕ)) := by
                rw [hpow_split, _root_.pow_add, _root_.pow_add]; ring
            _ = algebraMap A₀ L (a₀_coeff (a, k)) * (algebraMap O L ϖ ^ m * h_alg) ^ (k : ℕ) := by
                rw [ho']
                dsimp only [a₀_coeff, u_L]
                have huA₀ : (a₀ToLOf O hb hM'4 hM') uInv_A₀ = algebraMap A₀ L uInv_A₀ := rfl
                rw [huA₀]
                simp only [map_mul, map_pow, hO_L, mul_pow, ← pow_mul]
                ring
      _ = ∑ k : Fin d, (Polynomial.eval₂RingHom (algebraMap A₀ L) (algebraMap O L ϖ ^ m * h_alg))
            (Polynomial.C (∑ a : Fin (D + 1), a₀_coeff (a, k)) * Polynomial.X ^ (k : ℕ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_X_pow, map_sum, Finset.sum_mul]
  exact ⟨m, ⟨algebraMap A₀ L (algebraMap O A₀ ϖ) ^ m * h_alg, Q, hQ_monic, by
    simpa only [hO_L, map_pow] using hQ_eval⟩, rfl⟩

lemma qExpansion_E6_O (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [Module.Finite ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {ϖ : O} (hϖ : Irreducible ϖ) :
    ∃ q_E6 : PowerSeries O,
      q_E6 - 1 ∈ Ideal.span {PowerSeries.C ϖ} ∧
      IsUnit q_E6 ∧
      qExpansion 1 (⇑E₆ : ℍ → ℂ) = q_E6.map (ιK.comp (algebraMap O (FractionRing O))) := by
  let ιO : O →+* ℂ := ιK.comp (algebraMap O (FractionRing O))
  let S : PowerSeries ℤ := 1 - 504 * TauCeti.divisorSumSeries (R := ℤ) 5
  let q_E6 : PowerSeries O := S.map (Int.castRingHom O)
  have hmap_comp : q_E6.map ιO = S.map (Int.castRingHom ℂ) := by
    ext n; simp [q_E6, PowerSeries.coeff_map]
  refine ⟨q_E6, ?_, ?_, ?_⟩
  · have h504 : ϖ ∣ (504 : O) := by
      have h2 := uniformizer_dvd_two_of_padic O hϖ
      exact dvd_trans h2 ⟨252, by norm_num⟩
    obtain ⟨c, hc⟩ := h504
    rw [Ideal.mem_span_singleton]
    refine ⟨-(PowerSeries.C c * (TauCeti.divisorSumSeries (R := ℤ) 5).map (Int.castRingHom O)), ?_⟩
    dsimp only [q_E6, S]
    rw [map_sub, map_one, sub_sub_cancel_left, map_mul, map_ofNat,
      (map_ofNat (PowerSeries.C (R := O)) 504).symm, hc, map_mul]
    ring
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    have hconst_ℂ : ιO (PowerSeries.constantCoeff q_E6) = 1 := by
      have hmap : q_E6.map ιO = qExpansion 1 (⇑E₆ : ℍ → ℂ) := by
        rw [hmap_comp, TauCeti.ModularForm.qExpansion_E₆_eq]
      have h0 := congrArg (fun p : PowerSeries ℂ ↦ p.coeff 0) hmap
      rw [PowerSeries.coeff_map] at h0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      have hE60 : (qExpansion 1 (⇑E₆ : ℍ → ℂ)).coeff 0 = 1 := by
        simpa using qExpansion_E6_coeff_zero (m := 1) one_ne_zero
      exact h0.trans hE60
    have hinj : Function.Injective ιO := ιK.injective.comp (IsFractionRing.injective O _)
    have hconst1 : PowerSeries.constantCoeff q_E6 = 1 :=
      hinj (hconst_ℂ.trans (map_one ιO).symm)
    rw [hconst1]; exact isUnit_one
  · rw [hmap_comp, TauCeti.ModularForm.qExpansion_E₆_eq]

end BridgeHelpers

end Lib.HilbertModularForms.Geometry.Classical.X1
