module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixLinear
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixOrder
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixQDescent
import Mathlib.RingTheory.PiTensorProduct
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# `q`-Expansion Descent Theorem from `ℂ(X₁(N))` to `LOf`

Proves `exists_descent_of_laurentQExpansion_range`: any element of `FunctionFieldX1 N` whose
`q`-expansion at `∞` has coefficients in `ιK(FractionRing O)` lies in `Set.range (yOneFieldEmb ...)`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup HahnSeries PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section QResult

theorem exists_descent_of_laurentQExpansion_range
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
    (z : FunctionFieldX1 N) (z_K : LaurentSeries (FractionRing O))
    (hz : laurentQExpansion (cuspDatumInftyGamma N) z.1 = hahnMapRingHom ιK z_K) :
    ∃ h : LOf O hb (by omega : 4 ≤ M'),
      yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4 h = z := by
  classical
  let K₀ := FractionRing O
  let L := LOf O hb (by omega : 4 ≤ M')
  let φ := yOneFieldEmb O ιK hb (by omega : 4 ≤ M') hN_eq hN4
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4' : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans (by omega : 4 ≤ M') (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4'
  let j_L : L := (lOfEquiv O hb (by omega)).symm
    (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) _ (jUniv K₀ (2 ^ b * M')))
  let j_F : FunctionFieldX1 N := ⟨JMeromorphic N, j_mem_fx1 N⟩
  have hj_map : φ j_L = j_F := jUniv_map_emb_aux O ιK hb (by omega) hN_eq hN4
  obtain ⟨f₀₁_L, hf₀₁_map⟩ := exists_fricke_preimage O ιK hb (by omega) hN_eq hN4
  let f₀₁_F : FunctionFieldX1 N :=
    ⟨frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N), fricke_zero_one_mem_fx1 N (by omega)⟩
  let E_ℂ := IntermediateField.adjoin ℂ ({j_F} : Set (FunctionFieldX1 N))
  have hf₀₁_int : IsIntegral E_ℂ f₀₁_F :=
    isIntegral_fricke_over_j O ιK hb (by omega) hM' hN_eq hN4 f₀₁_L hf₀₁_map
  have hadj_eq := adjoin_eq_algebra_adjoin_of_isIntegral f₀₁_F hf₀₁_int
  have hz_mem : z ∈ Algebra.adjoin E_ℂ ({f₀₁_F} : Set (FunctionFieldX1 N)) := by
    have hz_X1 : z.1 ∈ IntermediateField.adjoin ℂ
        ({JMeromorphic N, frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)} :
          Set (MeromorphicFunction _)) := by
      rw [adjoin_j_fricke_zero_one_eq_functionFieldX1 N (by omega)]; exact z.2
    let T : IntermediateField ℂ (FunctionFieldX1 N) :=
      IntermediateField.adjoin E_ℂ ({f₀₁_F} : Set (FunctionFieldX1 N)) |>.restrictScalars ℂ
    have hle : IntermediateField.adjoin ℂ
        ({JMeromorphic N, frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N)} :
          Set (MeromorphicFunction _)) ≤ IntermediateField.map (FunctionFieldX1 N).val T := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | rfl)
      · exact ⟨j_F, IntermediateField.algebraMap_mem _ (⟨j_F,
          IntermediateField.subset_adjoin _ _ rfl⟩ : E_ℂ), rfl⟩
      · exact ⟨f₀₁_F, IntermediateField.subset_adjoin _ _ rfl, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hle hz_X1
    have hw_eq : w = z := Subtype.ext hwz
    rw [← hw_eq, ← hadj_eq, IntermediateField.mem_toSubalgebra]
    exact hw
  obtain ⟨s, Q, P_i, hs_li, hQ_ne, hclear⟩ :=
    exists_span_poly_clear_of_mem j_F f₀₁_F hf₀₁_int hz_mem
  let D := max Q.natDegree (Finset.univ.sup fun i : s ↦ (P_i i).natDegree)
  let h0 : IsUnit (1 - PowerSeries.X ^ 0 * PowerSeries.C ζ) := by
    simpa only [pow_zero, one_mul, map_sub, map_one] using h0_inf.map PowerSeries.C
  let inf := infCuspEval O hb hM'5 hM' hϖ hζ h0
  let qH : L →+* LaurentSeries K₀ :=
    (expandLaurentK₀ N (NeZero.ne N)).comp ((powOToLaurentK₀ O).comp inf.q_L)
  have hq_match : ∀ x : L,
      laurentQExpansion (cuspDatumInftyGamma N) (φ x).1 = hahnMapRingHom ιK (qH x) := fun x ↦ by
    dsimp only [φ, yOneFieldEmb, qH, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom]
    rw [← cuspInf_laurentQExpansion_eq O ιK hb hM'5 hM' hϖ hζ h0_inf hι_ζ hN_eq hN4 x]
    rw [hahnMapRingHom_expandLaurentK₀, hahnMapRingHom_powOToLaurentK₀]
  let j_K : LaurentSeries K₀ := qH j_L
  let f_K : s → LaurentSeries K₀ := fun i ↦ qH (f₀₁_L ^ (i.1 : ℕ))
  let ι := (Fin (D + 1)) ⊕ (s × Fin (D + 1))
  let evalK : (ι → K₀) →ₗ[K₀] LaurentSeries K₀ :=
    { toFun := fun v ↦
        (∑ k : Fin (D + 1), algebraMap K₀ _ (v (Sum.inl k)) * j_K ^ (k : ℕ)) * z_K -
          ∑ i : s, (∑ k : Fin (D + 1), algebraMap K₀ _ (v (Sum.inr (i, k))) * j_K ^ (k : ℕ)) *
            f_K i
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r a ↦ by
        dsimp only [RingHom.id_apply]
        rw [laurent_smul_eq, mul_sub]
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum] }
  let ℓ : ℤ → (ι → K₀) →ₗ[K₀] K₀ := fun n ↦
    { toFun := fun v ↦ (evalK v).coeff n
      map_add' := fun a b ↦ by rw [map_add, HahnSeries.coeff_add]
      map_smul' := fun r a ↦ by
        simp only [RingHom.id_apply, map_smul, HahnSeries.coeff_smul, smul_eq_mul] }
  let c : ι → ℂ := Sum.elim (fun k ↦ Q.coeff (k : ℕ)) (fun ⟨i, k⟩ ↦ (P_i i).coeff (k : ℕ))
  have hc0 : c ≠ 0 := by
    intro h0
    have hQ0 : Q = 0 := by
      ext k
      by_cases hk : k < D + 1
      · have := congrFun h0 (Sum.inl ⟨k, hk⟩); simpa [c] using this
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k)]
    rw [hQ0, map_zero] at hQ_ne
    exact hQ_ne rfl
  have haeval_laur : ∀ p : Polynomial ℂ, p.natDegree ≤ D →
      laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval j_F p).1 =
        ∑ k : Fin (D + 1), algebraMap ℂ (LaurentSeries ℂ) (p.coeff (k : ℕ)) *
          (hahnMapRingHom ιK j_K) ^ (k : ℕ) := by
    intro p hpD
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hpD)]
    have h1 : ((FunctionFieldX1 N).val (∑ i ∈ Finset.range D.succ, p.coeff i • j_F ^ i)) =
        ∑ i ∈ Finset.range D.succ, algebraMap ℂ (MeromorphicFunction _) (p.coeff i) * j_F.1 ^ i := by
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]; rfl
    change laurentQExpansion (cuspDatumInftyGamma N)
        ((FunctionFieldX1 N).val (∑ i ∈ Finset.range D.succ, p.coeff i • j_F ^ i)) = _
    rw [h1, map_sum, ← Nat.succ_eq_add_one, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, AlgHom.commutes, ← hj_map, hq_match j_L]
  have hc_coeff : ∀ n : ℤ, ∑ j : ι, ιK (ℓ n (Pi.single j 1)) * c j = 0 := by
    intro n
    have hclear_laur := congrArg (fun w : FunctionFieldX1 N ↦
      laurentQExpansion (cuspDatumInftyGamma N) w.1) hclear
    have hLHS :
        (∑ k : Fin (D + 1), algebraMap ℂ _ (Q.coeff (k : ℕ)) * (hahnMapRingHom ιK j_K) ^ (k : ℕ)) *
            (hahnMapRingHom ιK z_K) -
          ∑ i : s, (∑ k : Fin (D + 1), algebraMap ℂ _ ((P_i i).coeff (k : ℕ)) *
              (hahnMapRingHom ιK j_K) ^ (k : ℕ)) *
            (hahnMapRingHom ιK (f_K i)) = 0 := by
      rw [← haeval_laur Q (le_max_left _ _), ← hz]
      have h1 : laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval j_F Q * z).1 =
          laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval j_F Q).1 *
            laurentQExpansion (cuspDatumInftyGamma N) z.1 := by rw [← map_mul]; rfl
      have h2 : ∑ i : s, (∑ k : Fin (D + 1), algebraMap ℂ _ ((P_i i).coeff (k : ℕ)) *
              (hahnMapRingHom ιK j_K) ^ (k : ℕ)) * (hahnMapRingHom ιK (f_K i)) =
          laurentQExpansion (cuspDatumInftyGamma N)
            (∑ i : s, Polynomial.aeval j_F (P_i i) * f₀₁_F ^ (i.1 : ℕ)).1 := by
        have hm1 : ((FunctionFieldX1 N).val
            (∑ i : s, Polynomial.aeval j_F (P_i i) * f₀₁_F ^ (i.1 : ℕ))) =
            ∑ i : s, (Polynomial.aeval j_F (P_i i)).1 * f₀₁_F.1 ^ (i.1 : ℕ) := by
          rw [map_sum]; rfl
        change _ = laurentQExpansion (cuspDatumInftyGamma N)
          ((FunctionFieldX1 N).val (∑ i : s, Polynomial.aeval j_F (P_i i) * f₀₁_F ^ (i.1 : ℕ)))
        rw [hm1, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hPiD : (P_i i).natDegree ≤ D :=
          le_trans (Finset.le_sup (f := fun i : s ↦ (P_i i).natDegree) (Finset.mem_univ i))
            (le_max_right _ _)
        rw [← haeval_laur (P_i i) hPiD]
        dsimp only [f_K]
        have hf₀₁_val : (f₀₁_F : MeromorphicFunction _) = (φ f₀₁_L).1 :=
          congrArg Subtype.val hf₀₁_map.symm
        rw [hf₀₁_val, map_mul (laurentQExpansion (cuspDatumInftyGamma N)),
          map_pow (laurentQExpansion (cuspDatumInftyGamma N)), hq_match f₀₁_L,
          ← map_pow (hahnMapRingHom ιK), ← map_pow]
      rw [← h1, h2, hclear_laur, sub_self]
    have hcoeff0 := congrArg (fun t : LaurentSeries ℂ ↦ t.coeff n) hLHS
    rw [HahnSeries.coeff_zero] at hcoeff0
    rw [← hcoeff0]
    simp only [ℓ, ι, LinearMap.coe_mk, AddHom.coe_mk, evalK, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    have h_inl : ∀ k : Fin (D + 1),
        ιK (((∑ k' : Fin (D + 1), algebraMap K₀ _ (((Pi.single (Sum.inl k) (1 : K₀) : ι → K₀)) (Sum.inl k')) *
            j_K ^ (k' : ℕ)) * z_K -
          ∑ i : s, (∑ k' : Fin (D + 1), algebraMap K₀ _ (((Pi.single (Sum.inl k) (1 : K₀) : ι → K₀)) (Sum.inr (i, k'))) *
            j_K ^ (k' : ℕ)) * f_K i).coeff n) * c (Sum.inl k) =
        (algebraMap ℂ _ (Q.coeff (k : ℕ)) * ((hahnMapRingHom ιK j_K) ^ (k : ℕ) *
          hahnMapRingHom ιK z_K)).coeff n := by
      intro k
      have hsingle : (∑ k' : Fin (D + 1), algebraMap K₀ (LaurentSeries K₀)
          (((Pi.single (Sum.inl k) (1 : K₀) : ι → K₀)) (Sum.inl k')) * j_K ^ (k' : ℕ)) = j_K ^ (k : ℕ) := by
        rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
          simp [Pi.single_eq_of_ne (fun h ↦ hk' (Sum.inl.inj h))]) (by simp)]
        simp
      have hzero : ∀ i : s, (∑ k' : Fin (D + 1), algebraMap K₀ (LaurentSeries K₀)
          (((Pi.single (Sum.inl k) (1 : K₀) : ι → K₀)) (Sum.inr (i, k'))) * j_K ^ (k' : ℕ)) = 0 :=
        fun i ↦ Finset.sum_eq_zero fun k' _ ↦ by simp
      simp only [hsingle, hzero, zero_mul, Finset.sum_const_zero, sub_zero, c, Sum.elim_inl]
      rw [← hahnMapRingHom_coeff, mul_comm, map_mul, map_pow, laurent_algebraMap_mul_coeff]
    have h_inr : ∀ i : s, ∀ k : Fin (D + 1),
        ιK (((∑ k' : Fin (D + 1), algebraMap K₀ _ (((Pi.single (Sum.inr (i, k)) (1 : K₀) : ι → K₀)) (Sum.inl k')) *
            j_K ^ (k' : ℕ)) * z_K -
          ∑ i' : s, (∑ k' : Fin (D + 1), algebraMap K₀ _ (((Pi.single (Sum.inr (i, k)) (1 : K₀) : ι → K₀)) (Sum.inr (i', k'))) *
            j_K ^ (k' : ℕ)) * f_K i').coeff n) * c (Sum.inr (i, k)) =
        -((algebraMap ℂ _ ((P_i i).coeff (k : ℕ)) * ((hahnMapRingHom ιK j_K) ^ (k : ℕ) *
          hahnMapRingHom ιK (f_K i))).coeff n) := by
      intro i k
      have hzero_l : (∑ k' : Fin (D + 1), algebraMap K₀ (LaurentSeries K₀)
          (((Pi.single (Sum.inr (i, k)) (1 : K₀) : ι → K₀)) (Sum.inl k')) * j_K ^ (k' : ℕ)) = 0 :=
        Finset.sum_eq_zero fun k' _ ↦ by simp
      have hsingle_r : ∀ i' : s, (∑ k' : Fin (D + 1), algebraMap K₀ (LaurentSeries K₀)
          (((Pi.single (Sum.inr (i, k)) (1 : K₀) : ι → K₀)) (Sum.inr (i', k'))) * j_K ^ (k' : ℕ)) =
          if i' = i then j_K ^ (k : ℕ) else 0 := fun i' ↦ by
        by_cases hii : i' = i
        · subst hii
          simp only [↓reduceIte]
          rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
            rw [Pi.single_eq_of_ne (fun h ↦ by cases h; exact hk' rfl), map_zero, zero_mul])
            (by simp)]
          simp
        · simp only [hii, ↓reduceIte]
          refine Finset.sum_eq_zero fun k' _ ↦ ?_
          rw [Pi.single_eq_of_ne (fun h ↦ by cases h; exact hii rfl), map_zero, zero_mul]
      simp only [hzero_l, zero_mul, hsingle_r, ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        zero_sub, HahnSeries.coeff_neg, map_neg, neg_mul, c, Sum.elim_inr]
      congr 1
      rw [← hahnMapRingHom_coeff, mul_comm, map_mul, map_pow, laurent_algebraMap_mul_coeff]
    simp_rw [h_inl, h_inr]
    simp_rw [Finset.sum_neg_distrib]
    rw [← sub_eq_add_neg, Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [HahnSeries.coeff_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_assoc]
  have hne := baseChange_exists_nonzero_ker ιK ℓ c hc0 hc_coeff
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hev0 : evalK v = 0 := by
    ext n; rw [Submodule.mem_iInf] at hv_mem; exact LinearMap.mem_ker.mp (hv_mem n)
  let Q₀ : Polynomial K₀ := ∑ k : Fin (D + 1), Polynomial.C (v (Sum.inl k)) * Polynomial.X ^ (k : ℕ)
  let P₀ : s → Polynomial K₀ := fun i ↦
    ∑ k : Fin (D + 1), Polynomial.C (v (Sum.inr (i, k))) * Polynomial.X ^ (k : ℕ)
  let _ : Algebra K₀ L := (lOfBaseHom O hb (by omega)).toAlgebra
  have hpoly_laur : ∀ R₀ : Polynomial K₀, (∀ k > D, R₀.coeff k = 0) → ∀ (f : Fin (D + 1) → K₀),
      (∀ k : Fin (D + 1), R₀.coeff (k : ℕ) = f k) →
      laurentQExpansion (cuspDatumInftyGamma N) (Polynomial.aeval j_F (R₀.map ιK)).1 =
        hahnMapRingHom ιK (∑ k : Fin (D + 1), algebraMap K₀ _ (f k) * j_K ^ (k : ℕ)) := by
    intro R₀ hRdeg f hf_eq
    have hdeg_le : (R₀.map ιK).natDegree ≤ D := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [Polynomial.coeff_map, hRdeg k hk, map_zero]
    rw [haeval_laur (R₀.map ιK) hdeg_le, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, map_pow, hahnMapRingHom_algebraMap, Polynomial.coeff_map, hf_eq k]
  have hmap_eq : Polynomial.aeval j_F (Q₀.map ιK) * z =
      ∑ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) * f₀₁_F ^ (i.1 : ℕ) := by
    apply (laurentQExpansion (cuspDatumInftyGamma N)).injective.comp (Subtype.val_injective)
    have hev_ℂ := congrArg (hahnMapRingHom ιK) hev0
    rw [map_zero] at hev_ℂ
    dsimp only [evalK, LinearMap.coe_mk, AddHom.coe_mk] at hev_ℂ
    have hQ₀_deg : ∀ k > D, Q₀.coeff k = 0 := fun k hk ↦ by
      simpa [Q₀] using Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hkj ↦ by
        have hj := j.2; omega
    have hQ₀_coeff : ∀ k : Fin (D + 1), Q₀.coeff (k : ℕ) = v (Sum.inl k) := fun k ↦ by
      simp [Q₀, Fin.val_inj]
    have hP₀_deg : ∀ i : s, ∀ k > D, (P₀ i).coeff k = 0 := fun i k hk ↦ by
      simpa [P₀] using Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hkj ↦ by
        have hj := j.2; omega
    have hP₀_coeff : ∀ i : s, ∀ k : Fin (D + 1), (P₀ i).coeff (k : ℕ) = v (Sum.inr (i, k)) :=
      fun i k ↦ by simp [P₀, Fin.val_inj]
    have hL_Q : laurentQExpansion (cuspDatumInftyGamma N)
        (Polynomial.aeval j_F (Q₀.map ιK) * z).1 =
        hahnMapRingHom ιK ((∑ k : Fin (D + 1), algebraMap K₀ _ (v (Sum.inl k)) * j_K ^ (k : ℕ)) *
          z_K) := by
      have h1 : (Polynomial.aeval j_F (Q₀.map ιK) * z).1 =
          (Polynomial.aeval j_F (Q₀.map ιK)).1 * z.1 := rfl
      rw [h1, map_mul, hz, map_mul, hpoly_laur Q₀ hQ₀_deg (fun k ↦ v (Sum.inl k)) hQ₀_coeff]
    have hL_P : laurentQExpansion (cuspDatumInftyGamma N)
        (∑ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) * f₀₁_F ^ (i.1 : ℕ)).1 =
        hahnMapRingHom ιK (∑ i : s, (∑ k : Fin (D + 1),
          algebraMap K₀ _ (v (Sum.inr (i, k))) * j_K ^ (k : ℕ)) * f_K i) := by
      have h1 : ((FunctionFieldX1 N).val (∑ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) * f₀₁_F ^ (i.1 : ℕ))) =
          ∑ i : s, (Polynomial.aeval j_F ((P₀ i).map ιK)).1 * f₀₁_F.1 ^ (i.1 : ℕ) := by
        rw [map_sum]; rfl
      change laurentQExpansion (cuspDatumInftyGamma N)
          ((FunctionFieldX1 N).val (∑ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) * f₀₁_F ^ (i.1 : ℕ))) = _
      rw [h1, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hf₀₁_val : (f₀₁_F : MeromorphicFunction _) = (φ f₀₁_L).1 :=
        congrArg Subtype.val hf₀₁_map.symm
      rw [map_mul, map_mul, map_pow, hf₀₁_val, hq_match f₀₁_L, ← map_pow]
      congr 1
      · exact hpoly_laur (P₀ i) (hP₀_deg i) (fun k ↦ v (Sum.inr (i, k))) (hP₀_coeff i)
      · dsimp only [f_K]; rw [map_pow, map_pow]
        rw [← map_pow (hahnMapRingHom ιK)]
    change laurentQExpansion (cuspDatumInftyGamma N) _ =
      laurentQExpansion (cuspDatumInftyGamma N) _
    rw [hL_Q, hL_P]; rw [map_sub] at hev_ℂ; exact sub_eq_zero.mp hev_ℂ
  have hQ₀_ne : Q₀ ≠ 0 := by
    intro hQ0
    have hmem_E : ∀ p : Polynomial ℂ, Polynomial.aeval j_F p ∈ E_ℂ := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add a b ha hb => rw [map_add]; exact E_ℂ.add_mem ha hb
      | monomial n c =>
        rw [Polynomial.aeval_monomial]
        exact E_ℂ.mul_mem (E_ℂ.algebraMap_mem c)
          (E_ℂ.toSubalgebra.pow_mem (IntermediateField.subset_adjoin _ _ rfl) n)
    have hP0_sum : ∑ i : s, (⟨Polynomial.aeval j_F ((P₀ i).map ιK),
        hmem_E _⟩ : E_ℂ) • f₀₁_F ^ (i.1 : ℕ) = 0 := by
      have := hmap_eq.symm; rw [hQ0, Polynomial.map_zero, map_zero, zero_mul] at this; exact this
    have hP0_eval : ∀ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) = 0 := fun i ↦
      congrArg Subtype.val ((linearIndependent_iff'.mp hs_li) Finset.univ
        (fun i ↦ ⟨Polynomial.aeval j_F ((P₀ i).map ιK), hmem_E _⟩)
        hP0_sum i (Finset.mem_univ i))
    have hP0_zero : ∀ i : s, P₀ i = 0 := fun i ↦ by
      by_contra hPi0
      have hmap_ne : (P₀ i).map ιK ≠ 0 := fun h0 ↦ hPi0 (by
        ext k; exact ιK.injective (by simpa [Polynomial.coeff_map] using congrArg (fun p ↦ p.coeff k) h0))
      have hord := orderTop_laurentQExpansion_aeval_J N hN4 hmap_ne
      have hev0' : Polynomial.aeval (JMeromorphic N) ((P₀ i).map ιK) = 0 := by
        have h1 := congrArg (FunctionFieldX1 N).val.toRingHom (hP0_eval i)
        rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
        have hcomp : ((FunctionFieldX1 N).val.toRingHom).comp (algebraMap ℂ (FunctionFieldX1 N)) =
            algebraMap ℂ (MeromorphicFunction _) :=
          RingHom.ext fun c ↦ AlgHom.commutes (FunctionFieldX1 N).val c
        rw [Polynomial.aeval_def, ← hcomp]
        exact h1
      rw [hev0', map_zero, HahnSeries.orderTop_zero] at hord
      exact WithTop.top_ne_coe hord
    apply hv0; ext x; cases x with
    | inl k =>
      simpa [Q₀, Fin.val_inj] using congrArg (fun q ↦ q.coeff (k : ℕ)) hQ0
    | inr p =>
      simpa [P₀, Fin.val_inj] using congrArg (fun q ↦ q.coeff (p.2 : ℕ)) (hP0_zero p.1)
  have hQ₀_L_ne : Polynomial.aeval j_L Q₀ ≠ 0 := by
    intro h0
    have h0' := congrArg φ h0
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h0'
    have hj' : Polynomial.eval₂ (φ.comp (algebraMap K₀ L)) (φ j_L) Q₀ =
        Polynomial.aeval j_F (Q₀.map ιK) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, hj_map]
      congr 1; exact RingHom.ext fun r ↦ yOneFieldEmb_lOfBaseHom O ιK hb _ hN_eq hN4 r
    rw [hj'] at h0'
    have hmap_ne : Q₀.map ιK ≠ 0 := fun h0'' ↦ hQ₀_ne (by
      ext k; exact ιK.injective (by simpa [Polynomial.coeff_map] using congrArg (fun p ↦ p.coeff k) h0''))
    have hord := orderTop_laurentQExpansion_aeval_J N hN4 hmap_ne
    have hev0' : Polynomial.aeval (JMeromorphic N) (Q₀.map ιK) = 0 := by
      have h1 := congrArg (FunctionFieldX1 N).val.toRingHom h0'
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at h1
      have hcomp : ((FunctionFieldX1 N).val.toRingHom).comp (algebraMap ℂ (FunctionFieldX1 N)) =
          algebraMap ℂ (MeromorphicFunction _) :=
        RingHom.ext fun c ↦ AlgHom.commutes (FunctionFieldX1 N).val c
      rw [Polynomial.aeval_def, ← hcomp]
      exact h1
    rw [hev0', map_zero, HahnSeries.orderTop_zero] at hord
    exact WithTop.top_ne_coe hord
  refine ⟨(Polynomial.aeval j_L Q₀)⁻¹ *
      ∑ i : s, Polynomial.aeval j_L (P₀ i) * f₀₁_L ^ (i.1 : ℕ), ?_⟩
  have hφQ : φ (Polynomial.aeval j_L Q₀) = Polynomial.aeval j_F (Q₀.map ιK) := by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map,
      hj_map]
    congr 1; exact RingHom.ext fun r ↦ yOneFieldEmb_lOfBaseHom O ιK hb _ hN_eq hN4 r
  have hφQ_ne : Polynomial.aeval j_F (Q₀.map ιK) ≠ 0 := by
    rw [← hφQ]; exact (map_ne_zero_iff φ (yOneFieldEmb_injective O ιK hb _ hN_eq hN4)).mpr hQ₀_L_ne
  rw [map_mul, map_inv₀, hφQ, map_sum]
  have hφP : ∑ i : s, φ (Polynomial.aeval j_L (P₀ i) * f₀₁_L ^ (i.1 : ℕ)) =
      ∑ i : s, Polynomial.aeval j_F ((P₀ i).map ιK) * f₀₁_F ^ (i.1 : ℕ) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, map_pow, hf₀₁_map, Polynomial.aeval_def, Polynomial.hom_eval₂,
      Polynomial.aeval_def, Polynomial.eval₂_map, hj_map]
    congr 2; exact RingHom.ext fun r ↦ yOneFieldEmb_lOfBaseHom O ιK hb _ hN_eq hN4 r
  rw [hφP, ← hmap_eq, inv_mul_cancel_left₀ hφQ_ne]

end QResult

end Lib.HilbertModularForms.Geometry.Classical.X1
