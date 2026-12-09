module

public import Lib.BrumerStark.GroupRingForms.DyadicRingProps
import Lib.BrumerStark.GroupRingForms.PadicComplexEmb
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Lib.HilbertModularForms.Silliman.DVRRoots
import Lib.HilbertModularForms.Silliman.DyadicDegenerate
import Lib.HilbertModularForms.Silliman.PIDRetraction
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.TypeStar

/-!
# Dyadic High-Ring Characters, Embeddings, and Retractions

Shared algebraic engine for `DyadicPowerTwo` (`BS2 Lemma 5.0`) and `DyadicCongruenceProof`
(`BS2 Theorem 5.2`):
1. `ringHom_dvr_complex_injective` and `finite_monoidHom_units_of_domain`.
2. `dyadicHiChars`, `dyadicHiEval`, `dyadicHiJointEvalK`, and `dyadicHiJointEvalK_injective`.
3. `exists_dyadicHiRing_retraction`: descends `O' →ₗ[ℤ_[2]] ℤ_[2]` to `dyadicHiRingOver →+ dyadicHiRing`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Silliman

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields TauCeti.ClassFieldTheory Lib.BrumerStark
open scoped MonoidAlgebra AlgebraMonoidAlgebra nonZeroDivisors NumberField IsMulCommutative

/-! ### 1. Injectivity of complex points on finite `ℤ_[p]`-DVRs and finiteness of characters -/

section BasicDVR

theorem ringHom_dvr_complex_injective {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[p] O] [Module.Finite ℤ_[p] O] (φ : O →+* ℂ) :
    Function.Injective φ := by
  rw [injective_iff_map_eq_zero]; intro x hx; by_contra hx0
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hxu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  have hϖ0 : φ ϖ = 0 := by
    rw [hxu, map_mul, map_pow] at hx
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hx).resolve_left (u.isUnit.map φ).ne_zero)
  have hp0 : (p : O) ≠ 0 := fun h0 ↦
    (Nat.cast_ne_zero (R := ℤ_[p]).mpr (Fact.out : p.Prime).ne_zero)
      (Ribet.algebraMap_padicInt_injective_of_dvr (O := O) (by simpa using h0))
  obtain ⟨e, up, hpu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hp0 hϖ
  have he : 1 ≤ e := by
    by_contra h0
    have : IsAdicComplete (Ideal.span {(p : O)}) O := isAdicComplete_span_prime_of_finite (p := p) O
    have hpmem : (p : O) ∈ IsLocalRing.maximalIdeal O :=
      (IsLocalRing.ringJacobson_eq_maximalIdeal O ▸ IsAdicComplete.le_jacobson (Ideal.span {(p : O)}))
        (Ideal.subset_span rfl)
    rw [show e = 0 by omega, pow_zero, mul_one] at hpu
    exact (IsLocalRing.mem_maximalIdeal (p : O)).mp hpmem (hpu ▸ up.isUnit)
  have hφp : (p : ℂ) = 0 := by
    rw [← map_natCast φ, hpu, map_mul, map_pow, hϖ0, zero_pow (by omega), mul_zero]
  exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero hφp

theorem finite_monoidHom_units_of_domain {G O : Type*} [Group G] [Finite G]
    [CommRing O] [IsDomain O] : Finite (G →* Oˣ) := by
  classical
  let K := FractionRing O
  let n := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have hpoly0 : (Polynomial.X ^ n - 1 : Polynomial K) ≠ 0 := by
    simpa using Polynomial.X_pow_sub_C_ne_zero hn (1 : K)
  let Rset : Finset K := (Polynomial.X ^ n - 1 : Polynomial K).roots.toFinset
  let emb : (G →* Oˣ) → (G → Rset) := fun χ σ ↦
    ⟨algebraMap O K (χ σ : O), by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hpoly0, Polynomial.IsRoot.def,
        Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        ← map_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
      let _ := Fintype.ofFinite G
      have h1 : σ ^ n = 1 := by rw [show n = Fintype.card G from Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rw [h1, map_one, Units.val_one, map_one, sub_self]⟩
  have hemb_inj : Function.Injective emb := fun χ₁ χ₂ h ↦ MonoidHom.ext fun σ ↦ Units.ext <|
    IsFractionRing.injective O K (congrArg Subtype.val (congrFun h σ))
  exact Finite.of_injective emb hemb_inj

end BasicDVR

/-! ### 2. Dyadic high-ring characters, evaluation, and injectivity -/

section DyadicHiChars

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

/-- Odd `O'`-valued Galois characters of `H/F` nontrivial on `D.τ`. -/
def dyadicHiChars (D : DyadicData F H) (O' : Type) [CommRing O'] : Type :=
  { χ : (H ≃ₐ[F] H) →* O'ˣ // χ (cmConjAut F H) = -1 ∧ χ D.τ ≠ 1 }

instance instFinite_dyadicHiChars (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O'] :
    Finite (dyadicHiChars D O') := by
  have : Finite ((H ≃ₐ[F] H) →* O'ˣ) := finite_monoidHom_units_of_domain
  exact Subtype.finite

/-- Evaluation `dyadicHiRingOver F H O' D.τ →ₐ[O'] O'` at `χ : dyadicHiChars D O'`. -/
def dyadicHiEval (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    (χ : dyadicHiChars D O') : dyadicHiRingOver F H O' D.τ →ₐ[O'] O' :=
  let toM : MonoidAlgebra O' (H ≃ₐ[F] H) →ₐ[O'] O' :=
    MonoidAlgebra.lift O' O' (H ≃ₐ[F] H) ((Units.coeHom O').comp χ.1)
  let toMinus : minusGroupRing O' (H ≃ₐ[F] H) (cmConjAut F H) →ₐ[O'] O' :=
    Ideal.Quotient.liftₐ _ toM fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, map_add, show toM (MonoidAlgebra.single (1 : H ≃ₐ[F] H) (1 : O')) +
        toM (MonoidAlgebra.single (cmConjAut F H) (1 : O')) = 0 by simp [toM, χ.2.1], zero_mul]
  Ideal.Quotient.liftₐ _ toMinus fun x hx ↦ by
    have hx' : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1) * x = 0 := hx
    have hmul : toMinus (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) * toMinus x = 0 := by
      rw [← map_mul, hx', map_zero]
    have hτ_ne : toMinus (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) ≠ 0 := by
      have hval : toMinus (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) _
          (MonoidAlgebra.single D.τ (1 : ℤ) - 1)) = (χ.1 D.τ : O') - 1 := by
        rw [IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ (H ≃ₐ[F] H))
          (MonoidAlgebra O' (H ≃ₐ[F] H)) (minusGroupRing O' (H ≃ₐ[F] H) (cmConjAut F H)),
          Ideal.Quotient.algebraMap_eq]
        change toM _ = _
        simp [toM, MonoidAlgebra.algebraMap_def]
      rw [hval]; exact sub_ne_zero.mpr fun h1 ↦ χ.2.2 (Units.ext h1)
    exact (mul_eq_zero.mp hmul).resolve_left hτ_ne

theorem dyadicHiEval_single (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    (χ : dyadicHiChars D O') (σ : H ≃ₐ[F] H) (n : ℤ) :
    dyadicHiEval D O' χ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H))
        (dyadicHiRingOver F H O' D.τ) (MonoidAlgebra.single σ n)) = (n : O') * (χ.1 σ : O') := by
  have hm : algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O' D.τ)
      (MonoidAlgebra.single σ n) =
      Ideal.Quotient.mk _ (Ideal.Quotient.mk _
        (MonoidAlgebra.mapRingHom _ (Int.castRingHom O') (MonoidAlgebra.single σ n))) := rfl
  rw [hm]
  change MonoidAlgebra.lift O' O' (H ≃ₐ[F] H) ((Units.coeHom O').comp χ.1)
    (MonoidAlgebra.mapRingHom _ (Int.castRingHom O') (MonoidAlgebra.single σ n)) = _
  simp [MonoidAlgebra.mapRingHom_single]

theorem dyadicHiEval_algebraMap (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    (χ : dyadicHiChars D O') (z : MonoidAlgebra ℤ (H ≃ₐ[F] H)) :
    dyadicHiEval D O' χ (algebraMap (MonoidAlgebra ℤ (H ≃ₐ[F] H)) (dyadicHiRingOver F H O' D.τ) z) =
      ∑ σ : H ≃ₐ[F] H, (z.coeff σ : O') * (χ.1 σ : O') := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib, ha, hb]
  | single σ n =>
    rw [dyadicHiEval_single, Finset.sum_eq_single σ]
    · simp
    · intro τ _ hne; simp [MonoidAlgebra.coeff_single, hne]
    · intro hmem; exact absurd (Finset.mem_univ σ) hmem

/-- Joint evaluation `dyadicHiRingOver F H O' D.τ →ₐ[O'] (dyadicHiChars D O' → FractionRing O')`. -/
def dyadicHiJointEvalK (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O'] :
    dyadicHiRingOver F H O' D.τ →ₐ[O'] (dyadicHiChars D O' → FractionRing O') :=
  AlgHom.pi fun χ ↦ (Algebra.ofId O' (FractionRing O')).comp (dyadicHiEval D O' χ)

theorem dyadicHiJointEvalK_injective (D : DyadicData F H) (O' : Type) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra ℤ_[2] O'] [Module.Finite ℤ_[2] O']
    {ω : O'} (hω : IsPrimitiveRoot ω (Nat.card (H ≃ₐ[F] H))) :
    Function.Injective (dyadicHiJointEvalK D O') := by
  rw [injective_iff_map_eq_zero]; intro a ha
  refine complex_separates_dyadicHiRingOver D O' a fun φ ↦ ?_
  let φO : O' →+* ℂ := φ.comp (algebraMap O' (dyadicHiRingOver F H O' D.τ))
  have hφO_inj : Function.Injective φO := ringHom_dvr_complex_injective (p := 2) φO
  let G := H ≃ₐ[F] H
  let _ := Fintype.ofFinite G
  let χC : G →* ℂˣ :=
    (Units.map (φ.comp (algebraMap (MonoidAlgebra ℤ G) _)).toMonoidHom).comp
      (MonoidAlgebra.of ℤ G).toHomUnits
  have hχC_odd : χC (cmConjAut F H) = -1 := Units.ext <| by
    have h0m : algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O' G (cmConjAut F H))
        (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
      change Ideal.Quotient.mk _ (MonoidAlgebra.mapRingHom G (Int.castRingHom O') _) = 0
      refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
      simp only [map_add, MonoidAlgebra.mapRingHom_single, map_one]
      exact Ideal.subset_span rfl
    have h0 : algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ)
        (MonoidAlgebra.single (1 : G) (1 : ℤ) + MonoidAlgebra.single (cmConjAut F H) (1 : ℤ)) = 0 := by
      change Ideal.Quotient.mk _ (algebraMap (MonoidAlgebra ℤ G) (minusGroupRing O' G (cmConjAut F H)) _) = 0
      rw [h0m, map_zero]
    have h1 := congrArg φ h0
    rw [map_add, φ.map_add, φ.map_zero] at h1
    have h1one : φ (algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ)
        (MonoidAlgebra.single (1 : G) (1 : ℤ))) = 1 := by
      rw [show MonoidAlgebra.single (1 : G) (1 : ℤ) = (1 : MonoidAlgebra ℤ G) from
        MonoidAlgebra.one_def.symm, map_one, map_one]
    rw [h1one] at h1
    change (φ (algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single (cmConjAut F H) 1)) : ℂ) = -1
    linear_combination h1
  have hχC_τ : χC D.τ ≠ 1 := by
    let t0 : dyadicHiRing F H D.τ :=
      algebraMap (MonoidAlgebra ℤ G) (dyadicHiRing F H D.τ) (MonoidAlgebra.single D.τ (1 : ℤ) - 1)
    have ht0_nzd : t0 ∈ (dyadicHiRing F H D.τ)⁰ := by
      have hcomp : ∀ y, t0 * y = 0 → y = 0 := fun y hy ↦ by
        apply D.dyadicHiRingPiMap_injective; rw [map_zero]; ext ⟨j, hj⟩
        have hj1 : 1 ≤ j := by have := (Finset.mem_Ioc.mp hj).1; omega
        let _ : IsDomain (dyadicCompRing j) := isDomain_dyadicCompRing hj1
        have hmul : D.dyadicHiRingToComp j hj t0 * D.dyadicHiRingToComp j hj y = 0 := by
          rw [← map_mul, hy, map_zero]
        have hne : D.dyadicHiRingToComp j hj t0 ≠ 0 := by
          have hval : D.dyadicHiRingToComp j hj t0 = D.compMonoidHom j hj D.τ - 1 := by
            have hsub : MonoidAlgebra.mapRingHom G (Int.castRingHom ℤ_[2])
                (MonoidAlgebra.single D.τ (1 : ℤ) - 1) =
                MonoidAlgebra.single D.τ (1 : ℤ_[2]) - 1 := by
              rw [map_sub, map_one, MonoidAlgebra.mapRingHom_single, map_one]
            change D.dyadicHiRingToComp j hj (Ideal.Quotient.mk _ (Ideal.Quotient.mk _
              (MonoidAlgebra.mapRingHom G (Int.castRingHom ℤ_[2]) (MonoidAlgebra.single D.τ 1 - 1)))) = _
            rw [hsub]
            change MonoidAlgebra.lift ℤ_[2] _ G _ (MonoidAlgebra.single D.τ 1 - 1) = _
            simp [MonoidAlgebra.lift_single]
          rw [hval]; exact sub_ne_zero.mpr (dyadicData_compMonoidHom_tau_ne_one D hj)
        exact (mul_eq_zero.mp hmul).resolve_left hne
      exact mem_nonZeroDivisors_iff.mpr ⟨hcomp, fun y hy ↦ hcomp y (mul_comm y _ ▸ hy)⟩
    have hbc_t0 : dyadicHiRingBaseChange (F := F) (H := H) O' D.τ t0 =
        algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ) (MonoidAlgebra.single D.τ 1 - 1) :=
      dyadicHiRingBaseChange_algebraMap O' D.τ _
    have hφt : φ (dyadicHiRingBaseChange O' D.τ t0) ≠ 0 := by
      by_cases hu : IsUnit t0
      · exact ((hu.map (dyadicHiRingBaseChange O' D.τ).toRingHom).map φ).ne_zero
      · have hnzd := (dyadicHiRingBaseChange_nzd_and_not_isUnit D O' ht0_nzd hu).1
        have : Module.Finite ℤ_[2] (dyadicHiRingOver F H O' D.τ) :=
          moduleFinite_dyadicHiRingOver_padicInt O' D.τ
        have : Module.IsTorsionFree ℤ_[2] (dyadicHiRingOver F H O' D.τ) :=
          Module.isTorsionFree_iff_smul_eq_zero.mpr fun c x hcx ↦ by
            rcases eq_or_ne c 0 with rfl | hc0
            · exact Or.inl rfl
            · right; exact (isTorsionFree_dyadicHiRingOver_O D O').isSMulRegular
                (IsRegular.of_ne_zero fun h0 ↦ hc0 (Ribet.algebraMap_padicInt_injective_of_dvr
                  (h0.trans (map_zero _).symm)))
                (by simpa [IsScalarTower.algebraMap_smul] using hcx)
        obtain ⟨m, hm⟩ := exists_pow_p_mem_span_nzd (p := 2) hnzd
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp hm
        intro h0; have h2m := congrArg φ hr
        rw [map_pow, map_natCast, map_mul, h0, zero_mul] at h2m
        exact pow_ne_zero m (by norm_num : ((2 : ℕ) : ℂ) ≠ 0) h2m
    intro h1; apply hφt
    have hsub : algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ)
        (MonoidAlgebra.single D.τ (1 : ℤ) - 1) =
        algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single D.τ (1 : ℤ)) - 1 := by
      rw [map_sub, map_one]
    rw [hbc_t0, hsub, φ.map_sub, φ.map_one]
    exact sub_eq_zero.mpr (congrArg Units.val h1)
  have hωC : IsPrimitiveRoot (φO ω) (Nat.card G) := hω.map_of_injective hφO_inj
  have hpowC (σ : G) : (χC σ : ℂ) ^ Nat.card G = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, show σ ^ Nat.card G = 1 by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one, map_one, Units.val_one]
  choose k _ hk using fun σ : G ↦ hωC.eq_pow_of_pow_eq_one (hpowC σ)
  have hω_unit : IsUnit ω :=
    ⟨⟨ω, ω ^ (Nat.card G - 1),
      by rw [← pow_succ', Nat.sub_add_cancel (Nat.card_pos (α := G)), hω.pow_eq_one],
      by rw [← pow_succ, Nat.sub_add_cancel (Nat.card_pos (α := G)), hω.pow_eq_one]⟩, rfl⟩
  let χ : G →* O'ˣ :=
    { toFun := fun σ ↦ hω_unit.unit ^ k σ
      map_one' := Units.ext <| hφO_inj <| by
        change φO (ω ^ k 1) = φO 1; rw [map_pow, hk 1, map_one, Units.val_one, map_one]
      map_mul' := fun σ τ ↦ Units.ext <| hφO_inj <| by
        change φO (ω ^ k (σ * τ)) = φO (ω ^ k σ * ω ^ k τ)
        rw [map_mul, map_pow, map_pow, map_pow, hk (σ * τ), hk σ, hk τ, map_mul, Units.val_mul] }
  have hχ_spec (σ : G) : φO (χ σ : O') = (χC σ : ℂ) := by
    change φO (ω ^ k σ) = _; rw [map_pow, hk σ]
  let χhi : dyadicHiChars D O' :=
    ⟨χ, Units.ext (hφO_inj (by rw [hχ_spec, hχC_odd]; simp)),
     fun h1 ↦ hχC_τ (Units.ext (by rw [← hχ_spec, h1]; simp))⟩
  have hφ_eq : φ = φO.comp (dyadicHiEval D O' χhi).toRingHom := by
    apply RingHom.ext; intro x
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x'
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv =>
      rw [map_add, map_add, φ.map_add, RingHom.map_add, hu, hv]
    | single σ c =>
      have hsingle : Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.single σ c)) =
          algebraMap O' (dyadicHiRingOver F H O' D.τ) c *
            algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ) (MonoidAlgebra.single σ 1) := by
        have h1 : algebraMap O' (dyadicHiRingOver F H O' D.τ) c =
            Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.single (1 : G) c)) := by
          change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (algebraMap O' (MonoidAlgebra O' G) c)) = _
          congr 2
        have h2 : algebraMap (MonoidAlgebra ℤ G) (dyadicHiRingOver F H O' D.τ) (MonoidAlgebra.single σ (1 : ℤ)) =
            Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (MonoidAlgebra.single σ (1 : O'))) := by
          change Ideal.Quotient.mk _ (Ideal.Quotient.mk _
            (MonoidAlgebra.mapRingHom G (Int.castRingHom O') (MonoidAlgebra.single σ (1 : ℤ)))) = _
          rw [MonoidAlgebra.mapRingHom_single, map_one]
        rw [h1, h2, ← map_mul, ← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
      rw [hsingle, φ.map_mul, RingHom.map_mul]; congr 1
      · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]; rfl
      · rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, dyadicHiEval_single,
          Int.cast_one, one_mul]
        exact (hχ_spec σ).symm
  have haχ : dyadicHiEval D O' χhi a = 0 :=
    IsFractionRing.injective O' (FractionRing O') (by simpa [dyadicHiJointEvalK] using congrFun ha χhi)
  rw [hφ_eq, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, haχ, map_zero]

end DyadicHiChars

/-! ### 3. `ℤ_[2]`-linear retraction `dyadicHiRingOver →+ dyadicHiRing` -/

section Retraction

variable {F H : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

theorem exists_dyadicHiRing_retraction (O' : Type) [CommRing O'] [IsDomain O'] [Algebra ℤ_[2] O']
    [Module.Finite ℤ_[2] O'] (hinj : Function.Injective (algebraMap ℤ_[2] O')) (τ : H ≃ₐ[F] H) :
    ∃ π : dyadicHiRingOver F H O' τ →+ dyadicHiRing F H τ,
      (∀ (r : dyadicHiRing F H τ) (x : dyadicHiRingOver F H O' τ),
        π (dyadicHiRingBaseChange O' τ r * x) = r * π x) ∧
      π 1 = 1 := by
  obtain ⟨πO, _, hπO1⟩ := exists_pid_retraction (O := ℤ_[2]) (O' := O') hinj
  let G := H ≃ₐ[F] H
  let ιG : MonoidAlgebra ℤ_[2] G →+* MonoidAlgebra O' G :=
    MonoidAlgebra.mapRingHom G (algebraMap ℤ_[2] O')
  let πM : MonoidAlgebra O' G →+ MonoidAlgebra ℤ_[2] G :=
    { toFun := fun x ↦ MonoidAlgebra.ofCoeff (x.coeff.mapRange πO (map_zero _))
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [Finsupp.mapRange_add] }
  have hπM_single (g : G) (a : O') : πM (MonoidAlgebra.single g a) = MonoidAlgebra.single g (πO a) := by
    ext h; simp [πM, Finsupp.mapRange_single]
  have hπM_mul (r : MonoidAlgebra ℤ_[2] G) (x : MonoidAlgebra O' G) : πM (ιG r * x) = r * πM x := by
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ hr₁ hr₂ => simp only [map_add, add_mul, hr₁, hr₂]
    | single g a =>
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x₁ x₂ hx₁ hx₂ => simp only [mul_add, map_add, hx₁, hx₂]
      | single h c =>
        simp only [ιG, MonoidAlgebra.mapRingHom_single, MonoidAlgebra.single_mul_single, hπM_single]
        congr 1; rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  let c₀ : MonoidAlgebra ℤ_[2] G := MonoidAlgebra.single (1 : G) (1 : ℤ_[2]) + MonoidAlgebra.single (cmConjAut F H) 1
  let cO : MonoidAlgebra O' G := MonoidAlgebra.single (1 : G) (1 : O') + MonoidAlgebra.single (cmConjAut F H) 1
  have hιG_c : ιG c₀ = cO := by simp [c₀, cO, ιG, MonoidAlgebra.mapRingHom_single]
  let πMinus : minusGroupRing O' G (cmConjAut F H) →+ minusGroupRing ℤ_[2] G (cmConjAut F H) :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp πM) fun x hx ↦ by
      change x ∈ Ideal.span {cO} at hx
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
      rw [← hιG_c, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, hπM_mul, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl), zero_mul]
  have hbc_mk (r' : MonoidAlgebra ℤ_[2] G) :
      minusGroupRingBaseChange (F := F) (H := H) O' (Ideal.Quotient.mk _ r') = Ideal.Quotient.mk _ (ιG r') := by
    induction r' using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single g a =>
      dsimp only [minusGroupRingBaseChange]; erw [Ideal.Quotient.lift_mk]
      change MonoidAlgebra.lift ℤ_[2] _ G _ (MonoidAlgebra.single g a) = _
      rw [MonoidAlgebra.lift_single]
      simp only [MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        ιG, MonoidAlgebra.mapRingHom_single]
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply ℤ_[2] O' _,
        IsScalarTower.algebraMap_apply O' (MonoidAlgebra O' G) _, Ideal.Quotient.algebraMap_eq,
        Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
        MonoidAlgebra.of_apply, smul_eq_mul, mul_one, ← map_mul, MonoidAlgebra.single_mul_single,
        one_mul, mul_one]
  have hπMinus_mul (r : minusGroupRing ℤ_[2] G (cmConjAut F H)) (x : minusGroupRing O' G (cmConjAut F H)) :
      πMinus (minusGroupRingBaseChange O' r * x) = r * πMinus x := by
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hbc_mk, ← map_mul]
    change Ideal.Quotient.mk _ (πM (ιG r' * x')) = Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πM x')
    rw [hπM_mul, map_mul]
  let tℤ : minusGroupRing ℤ_[2] G (cmConjAut F H) :=
    algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single τ (1 : ℤ) - 1)
  let tO : minusGroupRing O' G (cmConjAut F H) :=
    algebraMap (MonoidAlgebra ℤ G) _ (MonoidAlgebra.single τ (1 : ℤ) - 1)
  have htO : minusGroupRingBaseChange (F := F) (H := H) O' tℤ = tO := by
    dsimp only [tℤ, tO]
    change minusGroupRingBaseChange O' (Ideal.Quotient.mk _
      (MonoidAlgebra.mapRingHom G (Int.castRingHom ℤ_[2]) (MonoidAlgebra.single τ (1 : ℤ) - 1))) =
      Ideal.Quotient.mk _
        (MonoidAlgebra.mapRingHom G (Int.castRingHom O') (MonoidAlgebra.single τ (1 : ℤ) - 1))
    rw [hbc_mk]; congr 1
    simp [ιG, map_sub, map_one, MonoidAlgebra.mapRingHom_single]
  let πHi : dyadicHiRingOver F H O' τ →+ dyadicHiRing F H τ :=
    QuotientAddGroup.lift _ ((Ideal.Quotient.mk _).toAddMonoidHom.comp πMinus) fun x hx ↦ by
      change tO * x = 0 at hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe,
        AddMonoidHom.coe_ofClass, Ideal.Quotient.eq_zero_iff_mem]
      change tℤ * πMinus x = 0; rw [← hπMinus_mul, htO, hx, map_zero]
  refine ⟨πHi, fun r x ↦ ?_, ?_⟩
  · obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk _ (πMinus (minusGroupRingBaseChange O' r' * x')) =
      Ideal.Quotient.mk _ r' * Ideal.Quotient.mk _ (πMinus x')
    rw [hπMinus_mul, map_mul]
  · have hπM1 : πM 1 = 1 := by
      rw [show (1 : MonoidAlgebra O' G) = MonoidAlgebra.single (1 : G) (1 : O') from
        MonoidAlgebra.one_def, hπM_single, hπO1, ← MonoidAlgebra.one_def]
    change Ideal.Quotient.mk _ (Ideal.Quotient.mk _ (πM 1)) = 1
    rw [hπM1, map_one, map_one]

end Retraction

end Lib.HilbertModularForms.Silliman
