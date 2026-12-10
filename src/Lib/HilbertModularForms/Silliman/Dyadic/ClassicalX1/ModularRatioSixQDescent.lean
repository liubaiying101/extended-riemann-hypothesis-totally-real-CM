module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixDescent
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixSpan
import Lib.Speed
import Mathlib.RingTheory.SimpleRing.Principal
import TauCeti.FieldTheory.IntermediateField.ScalarTower

/-!
# Integrality Over `j` for `q`-Expansion Descent

Proves `jUniv_map_emb_aux`, `mem_adjoin_simple_poly_div'`, `adjoin_eq_algebra_adjoin_of_isIntegral`,
`exists_span_poly_clear_of_mem`, and `isIntegral_fricke_over_j`.
-/

@[expose] public section

noncomputable section

open Complex CongruenceSubgroup HahnSeries PowerSeries Subgroup.CompactifiedQuotient
  TauCeti TauCeti.RiemannSurface TauCeti.RiemannSurface.MeromorphicFunction

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section QDescent

lemma laurent_algebraMap_mul_coeff {R : Type*} [CommRing R]
    (c : R) (f : LaurentSeries R) (n : ℤ) :
    (algebraMap R (LaurentSeries R) c * f).coeff n = c * f.coeff n := by
  change (((PowerSeries.C c : PowerSeries R) : LaurentSeries R) * f).coeff n = c * f.coeff n
  have hc : ((PowerSeries.C c : PowerSeries R) : LaurentSeries R) = HahnSeries.single 0 c := by
    ext m; simp
  rw [hc, ← add_zero n, HahnSeries.coeff_single_mul_add, add_zero]

lemma laurent_smul_eq {R : Type*} [CommRing R] (r : R) (f : LaurentSeries R) :
    r • f = algebraMap R (LaurentSeries R) r * f := by
  ext n; rw [HahnSeries.coeff_smul, smul_eq_mul, laurent_algebraMap_mul_coeff]

lemma jUniv_map_emb_aux
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M')
    (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)] :
    let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
    have hN4' : 4 ≤ 2 ^ b * M' :=
      Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
    have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) :=
      isIntegral_yOne_fracBase O hN4'
    yOneFieldEmb O ιK hb hM'4 hN_eq hN4 ((lOfEquiv O hb hM'4).symm
        (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M')) _ (jUniv (FractionRing O) (2 ^ b * M')))) =
      ⟨JMeromorphic N, j_mem_fx1 N⟩ := by
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4' : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing (FractionRing O) (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4'
  dsimp only [yOneFieldEmb, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.apply_symm_apply]
  have hcast : xOneFieldCast hN_eq.symm (algebraMap (yOneBaseRing (FractionRing O) (2 ^ b * M'))
        (xOneField (FractionRing O) (2 ^ b * M')) (jUniv (FractionRing O) (2 ^ b * M'))) =
      algebraMap (yOneBaseRing (FractionRing O) N) (xOneField (FractionRing O) N)
        (jUniv (FractionRing O) N) := by subst hN_eq; rfl
  rw [hcast, yOneToFunctionFieldX1_algebraMap, yOneRingToFunctionFieldX1_jUniv]

lemma mem_adjoin_simple_poly_div' {F E : Type*} [Field F] [Field E] [Algebra F E]
    (α : E) {x : E} (hx : x ∈ IntermediateField.adjoin F ({α} : Set E)) :
    ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
      x = Polynomial.aeval α p / Polynomial.aeval α q := by
  let S : IntermediateField F E :=
    { carrier := { y : E | ∃ p q : Polynomial F, Polynomial.aeval α q ≠ 0 ∧
        y = Polynomial.aeval α p / Polynomial.aeval α q }
      mul_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_mul, map_mul, div_mul_div_comm]
      add_mem' := by
        rintro _ _ ⟨p₁, q₁, hq₁, rfl⟩ ⟨p₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, by rw [map_mul]; exact mul_ne_zero hq₁ hq₂, ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ hq₁ hq₂]
        ring
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      inv_mem' := by
        rintro _ ⟨p, q, hq, rfl⟩
        by_cases hp : Polynomial.aeval α p = 0
        · refine ⟨0, 1, by simp, by simp [hp]⟩
        · exact ⟨q, p, hp, by rw [inv_div]⟩
      algebraMap_mem' := fun r ↦ ⟨Polynomial.C r, 1, by simp, by simp⟩ }
  have hadj : IntermediateField.adjoin F ({α} : Set E) ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ rfl
    exact ⟨Polynomial.X, 1, by simp, by simp⟩
  exact hadj hx

lemma adjoin_eq_algebra_adjoin_of_isIntegral {F E : Type*} [Field F] [Field E] [Algebra F E]
    (α : E) (hα : IsIntegral F α) :
    (IntermediateField.adjoin F ({α} : Set E)).toSubalgebra = Algebra.adjoin F ({α} : Set E) := by
  refine IntermediateField.adjoin_eq_algebra_adjoin F ({α} : Set E) ?_
  have h_int_adj : ∀ y ∈ Algebra.adjoin F ({α} : Set E), IsIntegral F y := by
    intro y hy
    obtain ⟨p, hp⟩ := (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval F α) y).mp hy
    rw [← hp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    clear hp y hy
    induction p using Polynomial.induction_on' with
    | add q r hq hr => rw [map_add]; exact IsIntegral.add hq hr
    | monomial n c =>
      rw [Polynomial.aeval_monomial]
      exact IsIntegral.mul isIntegral_algebraMap (IsIntegral.pow hα n)
  intro x hx
  by_cases hx0 : x = 0
  · rw [hx0, inv_zero]; exact Subalgebra.zero_mem _
  · have hx_int : IsIntegral F x := h_int_adj x hx
    let P := minpoly F x
    have hP0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hx_int hx0
    let Qp : Polynomial F :=
      ∑ i ∈ Finset.range P.natDegree, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
    have hPQ : P = Polynomial.C (P.coeff 0) + Polynomial.X * Qp := by
      ext k; cases k with
      | zero => simp [Qp]
      | succ k =>
        simp only [Qp, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
          Polynomial.coeff_X_mul]
        by_cases hk : k < P.natDegree
        · simp [hk]
        · simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < k + 1)]
    have hev : Polynomial.aeval x P = 0 := minpoly.aeval F x
    rw [hPQ, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hev
    have hmul : x * ((-(P.coeff 0)⁻¹) • Polynomial.aeval x Qp) = 1 := by
      have h1 : x * Polynomial.aeval x Qp = -(algebraMap F E (P.coeff 0)) :=
        eq_neg_of_add_eq_zero_right hev
      calc x * ((-(P.coeff 0)⁻¹) • Polynomial.aeval x Qp)
          = (-(P.coeff 0)⁻¹) • (x * Polynomial.aeval x Qp) := Algebra.mul_smul_comm _ _ _
        _ = (-(P.coeff 0)⁻¹) • (-(algebraMap F E (P.coeff 0))) := by rw [h1]
        _ = (P.coeff 0)⁻¹ • algebraMap F E (P.coeff 0) := by rw [smul_neg, neg_smul, neg_neg]
        _ = 1 := by rw [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hP0, map_one]
    have hinv : x⁻¹ = (-(P.coeff 0)⁻¹) • Polynomial.aeval x Qp :=
      (eq_inv_of_mul_eq_one_right hmul).symm
    have hQp : Polynomial.aeval x Qp ∈ Algebra.adjoin F ({α} : Set E) := by
      induction Qp using Polynomial.induction_on' with
      | add q r hq hr => rw [map_add]; exact Subalgebra.add_mem _ hq hr
      | monomial n c =>
        rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
        exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx n) c
    rw [hinv]
    exact Subalgebra.smul_mem _ hQp _

lemma exists_span_poly_clear_of_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    (j α : E) (hα : IsIntegral (IntermediateField.adjoin F ({j} : Set E)) α)
    {z : E} (hz : z ∈ Algebra.adjoin (IntermediateField.adjoin F ({j} : Set E)) ({α} : Set E)) :
    ∃ (s : Finset (Fin (minpoly (IntermediateField.adjoin F ({j} : Set E)) α).natDegree))
      (Q : Polynomial F) (P_i : s → Polynomial F),
      LinearIndependent (IntermediateField.adjoin F ({j} : Set E))
        (fun i : s ↦ α ^ (i.1 : ℕ)) ∧
      Polynomial.aeval j Q ≠ 0 ∧
      Polynomial.aeval j Q * z = ∑ i : s, Polynomial.aeval j (P_i i) * α ^ (i.1 : ℕ) := by
  classical
  let E_F := IntermediateField.adjoin F ({j} : Set E)
  let d := (minpoly E_F α).natDegree
  have hz_span : z ∈ Submodule.span E_F (Set.range fun k : Fin d ↦ α ^ (k : ℕ)) := by
    have hz_rng : z ∈ (Polynomial.aeval α).range :=
      (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval E_F α) z).mp hz
    obtain ⟨P, hP⟩ := hz_rng
    rw [← hP, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      ← Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval E_F α)]
    by_cases hR0 : P %ₘ minpoly E_F α = 0
    · rw [hR0, map_zero]; exact Submodule.zero_mem _
    · have hne1 : minpoly E_F α ≠ 1 := fun h1 ↦ by
        have hpos := minpoly.natDegree_pos hα
        rw [h1, Polynomial.natDegree_one] at hpos
        exact Nat.lt_irrefl 0 hpos
      have hRdeg : (P %ₘ minpoly E_F α).natDegree < d :=
        Polynomial.natDegree_modByMonic_lt P (minpoly.monic hα) hne1
      rw [Polynomial.aeval_eq_sum_range]
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, rfl⟩
  obtain ⟨s, hs_li, hs_span⟩ := exists_max_linearIndependent_subset (K := E_F)
    (fun k : Fin d ↦ α ^ (k : ℕ))
  have hz_s : z ∈ Submodule.span E_F (Set.range fun i : s ↦ α ^ (i.1 : ℕ)) := by
    have hsp : Submodule.span E_F (Set.range fun k : Fin d ↦ α ^ (k : ℕ)) ≤
        Submodule.span E_F (Set.range fun i : s ↦ α ^ (i.1 : ℕ)) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hs_span k
    exact hsp hz_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hz_s
  obtain ⟨r_f, hr_f⟩ := hz_s
  have hpoly_rat : ∀ i : s, ∃ p q : Polynomial F,
      Polynomial.aeval j q ≠ 0 ∧ (r_f i : E) =
        Polynomial.aeval j p / Polynomial.aeval j q := fun i ↦
    mem_adjoin_simple_poly_div' j (r_f i).2
  choose p_i q_i hq_ne hpq_eq using hpoly_rat
  let Q : Polynomial F := ∏ i : s, q_i i
  have hQ_ne : Polynomial.aeval j Q ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hq_ne i
  let P_i : s → Polynomial F := fun i ↦ p_i i * ∏ k ∈ Finset.univ.erase i, q_i k
  refine ⟨s, Q, P_i, hs_li, hQ_ne, ?_⟩
  rw [← hr_f, Finsupp.sum, Finset.mul_sum]
  have hsub : ∑ x ∈ r_f.support, Polynomial.aeval j Q * (r_f x • α ^ (x.1 : ℕ)) =
      ∑ i : s, Polynomial.aeval j Q * (r_f i • α ^ (i.1 : ℕ)) :=
    Finset.sum_subset (Finset.subset_univ r_f.support) (fun i _ hi ↦ by
      simp [Finsupp.notMem_support_iff.mp hi])
  rw [hsub]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change Polynomial.aeval j Q * ((r_f i : E) * α ^ (i.1 : ℕ)) = _
  rw [hpq_eq i]
  have hQ_split : Polynomial.aeval j Q =
      Polynomial.aeval j (q_i i) * ∏ k ∈ Finset.univ.erase i, Polynomial.aeval j (q_i k) := by
    dsimp only [Q]; rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  rw [hQ_split]
  have hqi := hq_ne i
  dsimp only [P_i]; rw [map_mul, map_prod]
  field_simp

lemma isIntegral_fricke_over_j
    (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra ℤ_[2] O] [CharZero O] (ιK : FractionRing O →+* ℂ)
    {b M' N : ℕ} [NeZero M'] [NeZero N] (hb : 1 ≤ b) (hM'4 : 4 ≤ M') (hM' : IsUnit (M' : O))
    [IsDomain (yOneBaseRing O M')] (hN_eq : N = 2 ^ b * M') (hN4 : 4 ≤ N)
    [IsDomain (yOneBaseRing (FractionRing O) N)]
    (f₀₁_L : LOf O hb hM'4)
    (hf₀₁ : yOneFieldEmb O ιK hb hM'4 hN_eq hN4 f₀₁_L =
      (⟨frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N),
        fricke_zero_one_mem_fx1 N (by omega)⟩ : FunctionFieldX1 N)) :
    let j_F : FunctionFieldX1 N := ⟨JMeromorphic N, j_mem_fx1 N⟩
    IsIntegral (IntermediateField.adjoin ℂ ({j_F} : Set (FunctionFieldX1 N)))
      (⟨frickeMeromorphicFunction (![0, 1] : Fin 2 → ZMod N),
        fricke_zero_one_mem_fx1 N (by omega)⟩ : FunctionFieldX1 N) := by
  let K₀ := FractionRing O
  let L := LOf O hb hM'4
  let _ : Algebra K₀ L := (lOfBaseHom O hb hM'4).toAlgebra
  let : NeZero (2 ^ b * M') := dyadicMul_neZero b M'
  have hN4' : 4 ≤ 2 ^ b * M' :=
    Nat.le_trans hM'4 (Nat.le_mul_of_pos_left M' (pow_pos (by norm_num) b))
  have _ : IsDomain (yOneBaseRing K₀ (2 ^ b * M')) := isIntegral_yOne_fracBase O hN4'
  let j_L : L := (lOfEquiv O hb hM'4).symm
    (algebraMap (yOneBaseRing K₀ (2 ^ b * M')) _ (jUniv K₀ (2 ^ b * M')))
  let E_K := IntermediateField.adjoin K₀ ({j_L} : Set L)
  let uInv : xOneField O M' := ((xOneGenCoord O hM'4 hM' : (xOneField O M')ˣ)⁻¹ : xOneField O M')
  let A_u := Algebra.adjoin O ({uInv} : Set (xOneField O M'))
  let ψ : xOneField O M' →+* L :=
    (lOfEquiv O hb hM'4).symm.toRingHom.comp
      ((fracForgetDyadicRingHom O hb hM'4).comp (baseChangeFracIso O hM'4 hM').toRingHom)
  have ha₀_int : ∀ a : A₀Of O hM'4 hM', IsIntegral E_K (a₀ToLOf O hb hM'4 hM' a) := by
    intro a
    have hAu_mem : ∀ x : A_u, ψ x.1 ∈ E_K := by
      intro x
      obtain ⟨p, hp⟩ :=
        (SetLike.ext_iff.mp (Algebra.adjoin_singleton_eq_range_aeval O uInv) x.1).mp x.2
      rw [← hp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_def, Polynomial.hom_eval₂]
      clear hp x
      induction p using Polynomial.induction_on' with
      | add q r hq hr =>
        rw [Polynomial.eval₂_add]
        exact E_K.add_mem hq hr
      | monomial n c =>
        rw [Polynomial.eval₂_monomial]
        refine E_K.mul_mem ?_ (E_K.pow_mem ?_ n)
        · have hr : ψ (algebraMap O (xOneField O M') c) = algebraMap K₀ L (algebraMap O K₀ c) := by
            dsimp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
            have h2 : algebraMap O (xOneField O M') c =
                algebraMap (yOneBaseRing O M') (xOneField O M') (baseToYOneRingHom O M' c) := rfl
            rw [h2, baseChangeFracIso_algebraMap, baseChangeYOneRingHom_comp_base,
              fracForgetDyadicRingHom_algebraMap, yOneForgetDyadicRingHom_comp_base]
            rfl
          change ψ (algebraMap O (xOneField O M') c) ∈ E_K
          rw [hr]; exact E_K.algebraMap_mem _
        · have hu_eq : ψ uInv = a₀ToLOf O hb hM'4 hM'
              ⟨uInv, isIntegral_algebraMap (R := A_u)
                (x := ⟨uInv, Algebra.subset_adjoin rfl⟩)⟩ := rfl
          rw [hu_eq, a₀ToLOf_jUniv]
          have h1728 : (1728 : L) = algebraMap K₀ L 1728 := (map_ofNat (algebraMap K₀ L) 1728).symm
          rw [h1728]
          exact E_K.inv_mem (E_K.sub_mem (IntermediateField.subset_adjoin _ _ rfl)
            (E_K.algebraMap_mem 1728))
    let fAu : A_u →+* E_K :=
      { toFun := fun x ↦ ⟨ψ x.1, hAu_mem x⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
        map_zero' := Subtype.ext (map_zero ψ)
        map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
    let a' : integralClosure A_u (xOneField O M') := a
    obtain ⟨p, hp_monic, hp_eval⟩ := a'.2
    refine ⟨p.map fAu, hp_monic.map fAu, ?_⟩
    have hev := congrArg ψ hp_eval
    rw [map_zero, Polynomial.hom_eval₂] at hev
    change Polynomial.eval₂ (algebraMap E_K L) (ψ a'.1) (p.map fAu) = 0
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap E_K L).comp fAu = ψ.comp (algebraMap A_u (xOneField O M')) := rfl
    rw [hcomp]
    exact hev
  let F' := IntermediateField.adjoin E_K (Set.range (a₀ToLOf O hb hM'4 hM'))
  have hF'_alg : Algebra.IsAlgebraic E_K F' := by
    refine IntermediateField.isAlgebraic_adjoin ?_
    rintro _ ⟨a, rfl⟩
    exact ha₀_int a
  let _ : Algebra (A₀Of O hM'4 hM') L := (a₀ToLOf O hb hM'4 hM').toAlgebra
  let _ : Algebra (FractionRing (A₀Of O hM'4 hM')) L := (fracA₀ToLOf O hb hM'4 hM').toAlgebra
  have _ := isScalarTower_A₀_frac_LOf O hb hM'4 hM'
  have hfrac_mem : ∀ x : FractionRing (A₀Of O hM'4 hM'),
      fracA₀ToLOf O hb hM'4 hM' x ∈ F' := by
    intro x
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A₀Of O hM'4 hM') x
    have hmap : ∀ c : A₀Of O hM'4 hM',
        fracA₀ToLOf O hb hM'4 hM' (algebraMap _ _ c) = a₀ToLOf O hb hM'4 hM' c := fun c ↦
      (IsScalarTower.algebraMap_apply (A₀Of O hM'4 hM') (FractionRing (A₀Of O hM'4 hM')) L c).symm
    rw [map_div₀, hmap a, hmap b]
    exact F'.div_mem (IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨b, rfl⟩)
  have hf_F' : IsIntegral F' f₀₁_L := by
    have _ : FiniteDimensional (FractionRing (A₀Of O hM'4 hM')) L :=
      finiteDimensional_LOf O hb hM'4 hM'
    obtain ⟨p, hp_monic, hp_eval⟩ := Algebra.IsIntegral.of_finite
      (FractionRing (A₀Of O hM'4 hM')) L |>.isIntegral f₀₁_L
    let gFrac : FractionRing (A₀Of O hM'4 hM') →+* F' :=
      (fracA₀ToLOf O hb hM'4 hM').codRestrict F'.toSubring hfrac_mem
    refine ⟨p.map gFrac, hp_monic.map gFrac, ?_⟩
    change Polynomial.eval₂ (algebraMap F' L) f₀₁_L (p.map gFrac) = 0
    rw [Polynomial.eval₂_map]
    exact hp_eval
  have hf_EK : IsIntegral E_K f₀₁_L := by
    have _ : Algebra.IsAlgebraic E_K F' := hF'_alg
    exact (hf_F'.isAlgebraic.restrictScalars E_K).isIntegral
  let j_F : FunctionFieldX1 N := ⟨JMeromorphic N, j_mem_fx1 N⟩
  let E_ℂ := IntermediateField.adjoin ℂ ({j_F} : Set (FunctionFieldX1 N))
  have hE_mem : ∀ x ∈ E_K, yOneFieldEmb O ιK hb hM'4 hN_eq hN4 x ∈ E_ℂ := by
    let φ := yOneFieldEmb O ιK hb hM'4 hN_eq hN4
    let S : IntermediateField K₀ L :=
      { carrier := { x : L | φ x ∈ E_ℂ }
        mul_mem' := fun {x y} hx hy ↦ by
          change φ x ∈ E_ℂ at hx; change φ y ∈ E_ℂ at hy; change φ (x * y) ∈ E_ℂ
          rw [map_mul]; exact E_ℂ.mul_mem hx hy
        add_mem' := fun {x y} hx hy ↦ by
          change φ x ∈ E_ℂ at hx; change φ y ∈ E_ℂ at hy; change φ (x + y) ∈ E_ℂ
          rw [map_add]; exact E_ℂ.add_mem hx hy
        zero_mem' := by change φ 0 ∈ E_ℂ; rw [map_zero]; exact E_ℂ.zero_mem
        one_mem' := by change φ 1 ∈ E_ℂ; rw [map_one]; exact E_ℂ.one_mem
        inv_mem' := fun {x} hx ↦ by
          change φ x ∈ E_ℂ at hx; change φ x⁻¹ ∈ E_ℂ
          rw [map_inv₀]; exact E_ℂ.inv_mem hx
        algebraMap_mem' := fun r ↦ by
          change φ (lOfBaseHom O hb hM'4 r) ∈ E_ℂ
          rw [yOneFieldEmb_lOfBaseHom]
          exact E_ℂ.algebraMap_mem (ιK r) }
    have hle : E_K ≤ S := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      change φ j_L ∈ E_ℂ
      rw [jUniv_map_emb_aux]
      exact IntermediateField.subset_adjoin _ _ rfl
    exact fun x hx ↦ hle hx
  let φ_E : E_K →+* E_ℂ :=
    ((yOneFieldEmb O ιK hb hM'4 hN_eq hN4).comp (algebraMap E_K L)).codRestrict E_ℂ.toSubring
      (fun x ↦ hE_mem x.1 x.2)
  obtain ⟨p, hp_monic, hp_eval⟩ := hf_EK
  refine ⟨p.map φ_E, hp_monic.map φ_E, ?_⟩
  have hev := congrArg (yOneFieldEmb O ιK hb hM'4 hN_eq hN4) hp_eval
  rw [map_zero, Polynomial.hom_eval₂, hf₀₁] at hev
  change Polynomial.eval₂ (algebraMap E_ℂ (FunctionFieldX1 N)) _ (p.map φ_E) = 0
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap E_ℂ (FunctionFieldX1 N)).comp φ_E =
      (yOneFieldEmb O ιK hb hM'4 hN_eq hN4).comp (algebraMap E_K L) := rfl
  rw [hcomp]
  exact hev

end QDescent

end Lib.HilbertModularForms.Geometry.Classical.X1
