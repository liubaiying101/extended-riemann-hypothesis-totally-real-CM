module

public import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSix
import Lib.HilbertModularForms.Silliman.Dyadic.ClassicalX1.ModularRatioSixOrder
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree

/-!
# Integrality of `modularRatioSix` over `ℂ[(J - 1728)⁻¹]`

Proves `isIntegral_jSubInv_modularRatioSix`: `modularRatioSix N f` is integral over
`ℂ[(J - 1728)⁻¹]`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex CongruenceSubgroup Filter
  Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup ModularForm MulOpposite
  OnePoint PowerSeries Subgroup.CompactifiedQuotient TauCeti TauCeti.RiemannSurface
  TauCeti.RiemannSurface.MeromorphicFunction UpperHalfPlane
open scoped MatrixGroups ModularForm Pointwise Topology Manifold

namespace Lib.HilbertModularForms.Geometry.Classical.X1

section IntegralityJSubInv

variable (N : ℕ) [NeZero N]

theorem isIntegral_jSubInv_modularRatioSix (hN : 4 ≤ N) {g : ℕ}
    (f : ModularForm (Gamma1 N) (g : ℤ)) :
    IsIntegral (Algebra.adjoin ℂ {(JMeromorphic N - algebraMap ℂ _ 1728)⁻¹})
      (modularRatioSix N f).1 := by
  classical
  let M := MeromorphicFunction ((CongruenceSubgroup.Gamma N).map sl2zToPSL2R).CompactifiedQuotient
  let H := (modularFunctionActionZMod N).range.unop
  let _ : Fintype H := Fintype.ofFinite H
  let a : H → M := fun σ ↦ σ.1 (modularRatioSix N f).1
  let Q : Polynomial M := ∏ σ : H, (Polynomial.X - Polynomial.C (a σ))
  have hQ_monic : Q.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
  have hQ_eval : Polynomial.eval (modularRatioSix N f).1 Q = 0 := by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : H)) (by simp [a])
  have hQ_fixed : ∀ k : ℕ, Q.coeff k ∈ IntermediateField.fixedField H := by
    intro k ⟨τ, hτ⟩
    have hmap : Q.map τ.toRingHom = Q := by
      dsimp only [Q]
      rw [Polynomial.map_prod]
      refine Finset.prod_bij (fun σ _ ↦ (⟨τ, hτ⟩ : H) * σ) (fun _ _ ↦ Finset.mem_univ _)
        (fun σ₁ σ₂ _ _ h ↦ mul_left_cancel h)
        (fun σ _ ↦ ⟨(⟨τ, hτ⟩ : H)⁻¹ * σ, Finset.mem_univ _, by simp⟩)
        fun σ _ ↦ ?_
      simp [a]
    simpa [Polynomial.coeff_map] using congrArg (fun p : Polynomial M ↦ p.coeff k) hmap
  have hj_sub_ne : JMeromorphic N - algebraMap ℂ M 1728 ≠ 0 := by
    intro h0
    have hord := orderTop_laurentQExpansion_aeval_J N hN (p := Polynomial.X - Polynomial.C (1728 : ℂ))
      (Polynomial.X_sub_C_ne_zero (1728 : ℂ))
    have heq0 : Polynomial.aeval (JMeromorphic N) (Polynomial.X - Polynomial.C (1728 : ℂ)) = 0 := by
      simpa using h0
    rw [heq0, map_zero, HahnSeries.orderTop_zero, Polynomial.natDegree_X_sub_C (1728 : ℂ),
      one_mul] at hord
    have hadd := congrArg (· + (N : WithTop ℤ)) hord
    simp only [WithTop.top_add] at hadd
    exact absurd hadd (by simp)
  have hQ_int : ∀ k : ℕ, IsIntegral (jPolynomialSubalgebra N)
      ((JMeromorphic N - algebraMap ℂ M 1728) ^ (g * (Fintype.card H - k)) * Q.coeff k) := by
    let jSub : jPolynomialSubalgebra N :=
      ⟨JMeromorphic N - algebraMap ℂ M 1728,
        sub_mem (Algebra.subset_adjoin rfl) (algebraMap_mem _ _)⟩
    have hj_all : ∀ σ : H, IsIntegral (jPolynomialSubalgebra N)
        (algebraMap (jPolynomialSubalgebra N) M (jSub ^ g) * a σ) := by
      intro σ
      obtain ⟨gZ, hgZ⟩ := Subgroup.mem_unop.mp σ.2
      have hσ : σ.1 = unop (modularFunctionActionZMod N gZ) := by rw [hgZ]; rfl
      have hfixJ : σ.1 (JMeromorphic N) = JMeromorphic N := by
        obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) gZ
        rw [hσ, modularFunctionActionZMod_map]
        exact unop_modularFunctionAction_compactifiedQuotientComap γ ModularGroup.jMeromorphicFunction
      have hmul_eq : algebraMap (jPolynomialSubalgebra N) M (jSub ^ g) * a σ =
          σ.1 (modularNumSixMero N f) := by
        change (JMeromorphic N - algebraMap ℂ M 1728) ^ g *
            σ.1 (modularNumSixMero N f / (JMeromorphic N - algebraMap ℂ M 1728) ^ g) = _
        have hsub : σ.1 (JMeromorphic N - algebraMap ℂ M 1728) =
            JMeromorphic N - algebraMap ℂ M 1728 := by
          rw [map_sub, AlgEquiv.commutes, hfixJ]
        rw [map_div₀, map_pow, hsub, mul_div_cancel₀ _ (pow_ne_zero g hj_sub_ne)]
      rw [hmul_eq, isIntegral_jPolynomialSubalgebra_iff_mem_holomorphicSubalgebra, hσ]
      exact (unop_modularFunctionActionZMod_mem_holomorphicSubalgebra_iff gZ).mpr
        (modularNumSixMero_mem_holomorphicSubalgebra N f)
    intro k
    have hres := coeff_prod_linear_integral (Finset.univ : Finset H) a (jSub ^ g)
      (fun σ _ ↦ hj_all σ) k
    have hexp_eq :
        algebraMap (jPolynomialSubalgebra N) M ((jSub ^ g) ^ ((Finset.univ : Finset H).card - k)) =
        (JMeromorphic N - algebraMap ℂ M 1728) ^ (g * (Fintype.card H - k)) := by
      rw [Finset.card_univ, ← pow_mul, mul_comm g, map_pow]
      rfl
    rw [hexp_eq] at hres
    exact hres
  have htr : Transcendental ℂ (JMeromorphic N) := by
    have htop := transcendental_modularFunctionJ N (⊤ : Subfield ℂ)
    rintro ⟨p, hp0, hp_ev⟩
    apply htop
    refine ⟨p.map Subfield.topEquiv.symm.toRingHom, ?_, Subtype.ext ?_⟩
    · intro h0
      exact hp0 (Polynomial.map_injective _ Subfield.topEquiv.symm.injective (by rw [h0, Polynomial.map_zero]))
    · have hdeg : (p.map Subfield.topEquiv.symm.toRingHom).natDegree = p.natDegree :=
        Polynomial.natDegree_map_eq_of_injective Subfield.topEquiv.symm.injective _
      have hev : (Polynomial.aeval (modularFunctionJ N (⊤ : Subfield ℂ))
          (p.map Subfield.topEquiv.symm.toRingHom)).1 =
          Polynomial.aeval (JMeromorphic N) p := by
        change (coeffIntermediateField (cuspDatumInftyGamma N) (⊤ : Subfield ℂ)).subtype
            (Polynomial.aeval (modularFunctionJ N (⊤ : Subfield ℂ))
              (p.map Subfield.topEquiv.symm.toRingHom)) = _
        rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, hdeg, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_pow]
        change (algebraMap (↥(⊤ : Subfield ℂ)) M ((p.map Subfield.topEquiv.symm.toRingHom).coeff i)) *
            ((modularFunctionJ N (⊤ : Subfield ℂ) : M) ^ i) = _
        rw [coe_modularFunctionJ, Polynomial.coeff_map]
        rfl
      rw [hev, ZeroMemClass.coe_zero]
      exact hp_ev
  have haeval_ne : ∀ {p : Polynomial ℂ}, p ≠ 0 → Polynomial.aeval (JMeromorphic N) p ≠ 0 :=
    fun {p} hp h0 ↦ htr ⟨p, hp, h0⟩
  have haeval_sub : ∀ p : Polynomial ℂ,
      (Polynomial.aeval (⟨JMeromorphic N, Algebra.subset_adjoin rfl⟩ : jPolynomialSubalgebra N) p).1 =
        Polynomial.aeval (JMeromorphic N) p := by
    intro p
    change (jPolynomialSubalgebra N).val _ = _
    simp only [Polynomial.aeval_eq_sum_range, map_sum, Algebra.smul_def, map_mul, map_pow,
      AlgHom.commutes]
    rfl
  let ePoly : Polynomial ℂ ≃ₐ[ℂ] jPolynomialSubalgebra N :=
    AlgEquiv.ofBijective
      (Polynomial.aeval (⟨JMeromorphic N, Algebra.subset_adjoin rfl⟩ : jPolynomialSubalgebra N))
      ⟨fun p₁ p₂ hp ↦ by
        have hsub := congrArg Subtype.val hp
        rw [haeval_sub, haeval_sub] at hsub
        have hp' : Polynomial.aeval (JMeromorphic N) (p₁ - p₂) = 0 := by
          rw [map_sub, sub_eq_zero]; exact hsub
        by_contra hne
        exact haeval_ne (sub_ne_zero.mpr hne) hp',
       fun ⟨y, hy⟩ ↦ by
        induction hy using Algebra.adjoin_induction with
        | mem x hm =>
          obtain rfl := Set.mem_singleton_iff.mp hm
          exact ⟨Polynomial.X, by simp⟩
        | algebraMap c => exact ⟨Polynomial.C c, by simp⟩
        | add x y hx hy ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁; obtain ⟨p₂, hp₂⟩ := ih₂
          refine ⟨p₁ + p₂, Subtype.ext ?_⟩
          rw [map_add, hp₁, hp₂]; rfl
        | mul x y hx hy ih₁ ih₂ =>
          obtain ⟨p₁, hp₁⟩ := ih₁; obtain ⟨p₂, hp₂⟩ := ih₂
          refine ⟨p₁ * p₂, Subtype.ext ?_⟩
          rw [map_mul, hp₁, hp₂]; rfl⟩
  let f₀ : Polynomial ℂ →+* M := (algebraMap (jPolynomialSubalgebra N) M).comp ePoly.toRingHom
  have hf₀_apply : ∀ p : Polynomial ℂ, f₀ p = Polynomial.aeval (JMeromorphic N) p := fun p ↦
    haeval_sub p
  have hf₀_inj : Function.Injective f₀ := fun p₁ p₂ hp ↦ by
    have hp' : Polynomial.aeval (JMeromorphic N) (p₁ - p₂) = 0 := by
      rw [map_sub, sub_eq_zero, ← hf₀_apply, ← hf₀_apply]; exact hp
    by_contra hne
    exact haeval_ne (sub_ne_zero.mpr hne) hp'
  let ι : RatFunc ℂ →+* M := IsFractionRing.lift hf₀_inj
  let fracSub : IntermediateField ℂ M :=
    { carrier := {y : M | ∃ a b : jPolynomialSubalgebra N, b ≠ 0 ∧ y * b.1 = a.1}
      mul_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [Subalgebra.coe_mul]; rw [mul_mul_mul_comm, h₁, h₂]⟩
      one_mem' := ⟨1, 1, one_ne_zero, one_mul _⟩
      add_mem' := fun ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩ ↦
        ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, by
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]; linear_combination b₂.1 * h₁ + b₁.1 * h₂⟩
      zero_mem' := ⟨0, 1, one_ne_zero, zero_mul _⟩
      algebraMap_mem' := fun c ↦ ⟨algebraMap ℂ (jPolynomialSubalgebra N) c, 1, one_ne_zero, by
        simp only [OneMemClass.coe_one, mul_one]; rfl⟩
      inv_mem' := fun {y} ⟨a, b, hb, h⟩ ↦ by
        by_cases ha : a = 0
        · subst ha; simp only [ZeroMemClass.coe_zero, mul_eq_zero, Subalgebra.coe_eq_zero] at h
          rcases h with rfl | hb0
          · exact ⟨0, 1, one_ne_zero, by simp⟩
          · exact absurd hb0 hb
        · have ha1 : a.1 ≠ 0 := fun h0 ↦ ha (Subtype.ext h0)
          have hy0 : y ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at h; exact ha1 h.symm
          exact ⟨b, a, ha, by rw [inv_mul_eq_iff_eq_mul₀ hy0, h]⟩ }
  have hJ_alg : ∀ k : ℕ, ∃ P : Polynomial ℂ,
      (JMeromorphic N - algebraMap ℂ M 1728) ^ (g * (Fintype.card H - k)) * Q.coeff k =
        Polynomial.aeval (JMeromorphic N) P := by
    intro k
    let x := (JMeromorphic N - algebraMap ℂ M 1728) ^ (g * (Fintype.card H - k)) * Q.coeff k
    have hx_fixed : x ∈ IntermediateField.adjoin ℂ {JMeromorphic N} := by
      have hfix_sub : IntermediateField.fixedField H =
          IntermediateField.adjoin ℂ {JMeromorphic N} := by
        dsimp only [JMeromorphic]
        rw [← coe_modularFunctionJ N (⊥ : Subfield ℂ)]
        exact (adjoin_coe_modularFunctionJ_eq_fixedField N (⊥ : Subfield ℂ)).symm
      rw [← hfix_sub]
      refine (IntermediateField.fixedField H).mul_mem ?_ (hQ_fixed k)
      rw [hfix_sub]
      exact pow_mem (sub_mem (IntermediateField.subset_adjoin _ _ rfl) (algebraMap_mem _ _)) _
    have hx_frac : x ∈ fracSub :=
      IntermediateField.adjoin_le_iff.mpr (fun _ hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]
        exact ⟨⟨JMeromorphic N, Algebra.subset_adjoin rfl⟩, 1, one_ne_zero, mul_one _⟩) hx_fixed
    obtain ⟨a₀, b₀, hb₀, hab⟩ := hx_frac
    have hb₀1 : b₀.1 ≠ 0 := fun h0 ↦ hb₀ (Subtype.ext h0)
    let pa := ePoly.symm a₀
    let pb := ePoly.symm b₀
    let z : RatFunc ℂ := algebraMap (Polynomial ℂ) (RatFunc ℂ) pa / algebraMap (Polynomial ℂ) (RatFunc ℂ) pb
    have ha_eq : f₀ pa = a₀.1 := congrArg Subtype.val (ePoly.apply_symm_apply a₀)
    have hb_eq : f₀ pb = b₀.1 := congrArg Subtype.val (ePoly.apply_symm_apply b₀)
    have hιz : ι z = x := by
      rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap,
        ha_eq, hb_eq, div_eq_iff hb₀1, hab]
    obtain ⟨p, hp_m, hp_ev⟩ := hQ_int k
    have hz_int : IsIntegral (Polynomial ℂ) z := by
      refine ⟨p.map ePoly.symm.toRingHom, hp_m.map _, ι.injective ?_⟩
      rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hιz]
      have hcomp : (ι.comp (algebraMap (Polynomial ℂ) (RatFunc ℂ))).comp ePoly.symm.toRingHom =
          algebraMap (jPolynomialSubalgebra N) M := by
        apply RingHom.ext; intro c
        change ι (algebraMap (Polynomial ℂ) (RatFunc ℂ) (ePoly.symm c)) = (algebraMap _ M) c
        rw [IsFractionRing.lift_algebraMap]
        exact congrArg Subtype.val (ePoly.apply_symm_apply c)
      rw [hcomp]
      exact hp_ev
    obtain ⟨P, hP⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz_int
    refine ⟨P, ?_⟩
    have hιP : f₀ P = ι z := by rw [← hP, IsFractionRing.lift_algebraMap]
    rw [hιz, hf₀_apply] at hιP
    exact hιP.symm
  let Ainv := Algebra.adjoin ℂ {(JMeromorphic N - algebraMap ℂ M 1728)⁻¹}
  have hQ_coeff_mem : ∀ k : ℕ, Q.coeff k ∈ Ainv := by
    intro k
    let r := g * (Fintype.card H - k)
    obtain ⟨P, hP⟩ := hJ_alg k
    have hdeg : P.natDegree ≤ r := by
      by_cases hP0 : P = 0
      · simp [hP0]
      · have hord_P := orderTop_laurentQExpansion_aeval_J N hN hP0
        have hq0 : (Polynomial.X - Polynomial.C (1728 : ℂ)) ^ r ≠ 0 :=
          ((Polynomial.monic_X_sub_C (1728 : ℂ)).pow r).ne_zero
        have hord_q := orderTop_laurentQExpansion_aeval_J N hN hq0
        have hdeg_q : ((Polynomial.X - Polynomial.C (1728 : ℂ)) ^ r).natDegree = r := by
          rw [(Polynomial.monic_X_sub_C (1728 : ℂ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
        rw [hdeg_q] at hord_q
        have hQ_ord : (0 : WithTop ℤ) ≤
            (laurentQExpansion (cuspDatumInftyGamma N) (Q.coeff k)).orderTop := by
          have hmap : laurentQExpansion (cuspDatumInftyGamma N) (Q.coeff k) =
              (∏ σ : H, (Polynomial.X - Polynomial.C
                (laurentQExpansion (cuspDatumInftyGamma N) (a σ)))).coeff k := by
            change (laurentQExpansion (cuspDatumInftyGamma N)).toRingHom (Q.coeff k) = _
            rw [← Polynomial.coeff_map]
            refine congrArg (fun p : Polynomial (LaurentSeries ℂ) ↦ p.coeff k) ?_
            dsimp only [Q]
            rw [Polynomial.map_prod]
            exact Finset.prod_congr rfl fun σ _ ↦ by simp
          rw [hmap]
          refine orderTop_coeff_prod_linear Finset.univ _ (fun σ _ ↦ ?_) k
          obtain ⟨gZ, hgZ⟩ := Subgroup.mem_unop.mp σ.2
          have hσ_op : σ.1 = unop (modularFunctionActionZMod N gZ) := by rw [hgZ]; rfl
          obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) gZ
          have hσ_eq : a σ = unop (modularFunctionAction N γ) (modularRatioSix N f).1 := by
            dsimp only [a]; rw [hσ_op, modularFunctionActionZMod_map]
          rw [hσ_eq, laurentQExpansion_action_modularRatioSix N hN f γ, ← PowerSeries.coe_pow,
            ← PowerSeries.coe_pow]
          refine orderTop_nonneg_of_div_powerSeries ?_
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            qExpansion_E6_coeff_zero (NeZero.ne N), one_pow]
          exact one_ne_zero
        have hpow_aeval : (JMeromorphic N - algebraMap ℂ M 1728) ^ r =
            Polynomial.aeval (JMeromorphic N) ((Polynomial.X - Polynomial.C (1728 : ℂ)) ^ r) := by
          simp only [map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
          rfl
        have hmul_ord := congrArg (fun m : M ↦ (laurentQExpansion (cuspDatumInftyGamma N) m).orderTop) hP
        rw [map_mul, hpow_aeval] at hmul_ord
        rw [HahnSeries.orderTop_mul, hord_q, hord_P] at hmul_ord
        have hle : (-((r * N : ℕ) : ℤ) : WithTop ℤ) ≤ -((P.natDegree * N : ℕ) : ℤ) := by
          calc (-((r * N : ℕ) : ℤ) : WithTop ℤ)
              = -((r * N : ℕ) : ℤ) + 0 := (add_zero _).symm
            _ ≤ -((r * N : ℕ) : ℤ) +
                (laurentQExpansion (cuspDatumInftyGamma N) (Q.coeff k)).orderTop :=
              add_le_add_right hQ_ord _
            _ = -((P.natDegree * N : ℕ) : ℤ) := hmul_ord
        have hle' : -((r * N : ℕ) : ℤ) ≤ -((P.natDegree * N : ℕ) : ℤ) := WithTop.coe_le_coe.mp hle
        have hmul_le : P.natDegree * N ≤ r * N := by omega
        exact Nat.le_of_mul_le_mul_right hmul_le (NeZero.pos N)
    let T : Polynomial ℂ := P.comp (Polynomial.X + Polynomial.C 1728)
    have hT_deg : T.natDegree ≤ r := by
      refine le_trans (Polynomial.natDegree_comp_le) ?_
      rw [Polynomial.natDegree_X_add_C, mul_one]; exact hdeg
    have hT_eval : Polynomial.aeval (JMeromorphic N - algebraMap ℂ M 1728) T =
        Polynomial.aeval (JMeromorphic N) P := by
      dsimp only [T]
      rw [Polynomial.aeval_comp, map_add, Polynomial.aeval_X, Polynomial.aeval_C, sub_add_cancel]
    have hP_sum : Polynomial.aeval (JMeromorphic N) P =
        ∑ i ∈ Finset.range (r + 1),
          algebraMap ℂ M (T.coeff i) * (JMeromorphic N - algebraMap ℂ M 1728) ^ i := by
      rw [← hT_eval, Polynomial.aeval_eq_sum_range' (by omega : T.natDegree < r + 1)]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Algebra.smul_def]
    have hQ_eq : Q.coeff k = ∑ i ∈ Finset.range (r + 1),
        algebraMap ℂ M (T.coeff i) * ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ (r - i) := by
      have hmul : ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ r *
          ((JMeromorphic N - algebraMap ℂ M 1728) ^ r * Q.coeff k) =
          ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ r * Polynomial.aeval (JMeromorphic N) P :=
        congrArg (((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ r * ·) hP
      have hcancel : ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ r *
          (JMeromorphic N - algebraMap ℂ M 1728) ^ r = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hj_sub_ne, one_pow]
      rw [← mul_assoc, hcancel, one_mul, hP_sum, Finset.mul_sum] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hexp : r = (r - i) + i := (Nat.sub_add_cancel hir).symm
      calc ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ r *
            (algebraMap ℂ M (T.coeff i) * (JMeromorphic N - algebraMap ℂ M 1728) ^ i)
          = algebraMap ℂ M (T.coeff i) *
              (((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ (r - i) *
                (((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ i *
                  (JMeromorphic N - algebraMap ℂ M 1728) ^ i)) := by
            conv_lhs => arg 1; rw [hexp, pow_add]
            ring
        _ = algebraMap ℂ M (T.coeff i) * ((JMeromorphic N - algebraMap ℂ M 1728)⁻¹) ^ (r - i) := by
            rw [← mul_pow, inv_mul_cancel₀ hj_sub_ne, one_pow, mul_one]
    rw [hQ_eq]
    exact Ainv.sum_mem fun i _ ↦
      Ainv.mul_mem (algebraMap_mem _ _) (pow_mem (Algebra.subset_adjoin rfl) _)
  let Q₀ : Polynomial Ainv :=
    ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (⟨Q.coeff i, hQ_coeff_mem i⟩ : Ainv)
  have hQ₀_coeff : ∀ m : ℕ, Q₀.coeff m =
      if hm : m ≤ Q.natDegree then ⟨Q.coeff m, hQ_coeff_mem m⟩ else 0 := by
    intro m
    change Polynomial.lcoeff Ainv m Q₀ = _
    dsimp only [Q₀]
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
    by_cases hm : m ≤ Q.natDegree
    · rw [Finset.sum_eq_single m]
      · simp [hm]
      · intro i _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · rw [Finset.sum_eq_zero, dite_eq_right_iff.mpr fun h ↦ absurd h hm]
      intro i hi
      have hir : i ≤ Q.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp [show i ≠ m by omega]
  have hQ₀_map : Q₀.map (algebraMap Ainv M) = Q := by
    have hcoeff : ∀ i : ℕ, (Q₀.map (algebraMap Ainv M)).coeff i = Q.coeff i := by
      intro i
      rw [Polynomial.coeff_map, hQ₀_coeff]
      split_ifs with hi
      · rfl
      · simp only [map_zero]
        exact Eq.symm (Polynomial.coeff_eq_zero_of_natDegree_lt (p := Q) (n := i) (by omega))
    exact AddMonoidAlgebra.ext (Finsupp.ext hcoeff)
  refine ⟨Q₀, ?_, ?_⟩
  · have hdeg_le : Q₀.natDegree ≤ Q.natDegree := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [hQ₀_coeff, dite_eq_right_iff.mpr fun h ↦ by omega]
    have hcoeff_lead : Q₀.coeff Q.natDegree = 1 := by
      rw [hQ₀_coeff, dite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact Subtype.ext hQ_monic.leadingCoeff
    have hdeg_eq : Q₀.natDegree = Q.natDegree :=
      le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff_lead]; exact one_ne_zero))
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff_lead]
  · change Polynomial.eval₂ (algebraMap Ainv M) (modularRatioSix N f).1 Q₀ = 0
    rw [← Polynomial.eval_map, hQ₀_map]
    exact hQ_eval

end IntegralityJSubInv

end Lib.HilbertModularForms.Geometry.Classical.X1
