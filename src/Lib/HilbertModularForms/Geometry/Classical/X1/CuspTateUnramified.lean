module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Unramified.Locus
import Lib.HilbertModularForms.Geometry.Classical.X1.CuspTatePurity
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.AdicCompletion.LocalRing
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.RegularLocalRing.Basic

/-!
# Unramifiedness Away from the Ramified Locus and Splitting-Field Embedding

Provides the local unramifiedness lemma away from the root divisor, integrality-domain injectivity,
and the `Frac(V)`-linear embedding of every residue field factor of `Frac(V) ⊗_V D_V` into
`Frac(W)` via the `Y₁(M')` moduli rationality property.
-/

@[expose] public section

namespace Lib.HilbertModularForms.Geometry.Classical.X1

open TauCeti IsLocalRing Polynomial
open scoped TensorProduct AddSubgroup

lemma unramifiedAt_of_surjective_away {A' A'f Sf' L' : Type} [CommRing A'] [IsDomain A']
    [IsIntegrallyClosed A'] [CommRing A'f] [IsDomain A'f] [Algebra A' A'f]
    [CommRing Sf'] [Algebra A'f Sf'] [Algebra A' Sf']
    [IsScalarTower A' A'f Sf'] [Algebra.Etale A'f Sf'] [Module.Finite A'f Sf']
    {M' : ℕ} {f_root : A'} (hf0 : f_root ≠ 0) [IsLocalization.Away (f_root ^ M') A'f]
    [Field L'] [Algebra (FractionRing A'f) L'] [Algebra A'f L'] [Algebra A' L'] [FaithfulSMul A' L']
    [IsScalarTower A' A'f L'] [IsScalarTower A'f (FractionRing A'f) L']
    (χ : (FractionRing A'f ⊗[A'f] Sf') →ₐ[FractionRing A'f] L') (hχ : Function.Surjective χ)
    {q : Ideal ↥(integralClosure A' L')} [q.IsPrime] (hxq : f_root ∉ q.under A') :
    Algebra.IsUnramifiedAt A' q := by
  let T_L := ↥(integralClosure A' L')
  let T_Lf := ↥(integralClosure A'f L')
  let M_sub : Submonoid A' := Submonoid.powers (f_root ^ M')
  have hM_nzd : M_sub ≤ nonZeroDivisors A' := by
    rintro _ ⟨k, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (pow_ne_zero M' hf0))
  have _ : IsIntegrallyClosed A'f :=
    isIntegrallyClosed_of_isLocalization (R := A') (S := A'f) M_sub hM_nzd
  have hEt_f : Algebra.Etale A'f T_Lf := AlgHom.etale_integralClosure_of_surjective χ hχ
  have _ : IsLocalization (⊥ : Submonoid L') L' := IsLocalization.self bot_le
  have hinj_af : Function.Injective (algebraMap A' A'f) := IsLocalization.injective A'f hM_nzd
  have hinj_f : Function.Injective (algebraMap A'f (FractionRing A'f)) :=
    IsFractionRing.injective A'f (FractionRing A'f)
  have hinj_l : Function.Injective (algebraMap (FractionRing A'f) L') := RingHom.injective _
  have hA'L'_inj : Function.Injective (algebraMap A' L') := by
    rw [IsScalarTower.algebraMap_eq A' A'f L', IsScalarTower.algebraMap_eq A'f (FractionRing A'f) L']
    exact fun _ _ h ↦ hinj_af (hinj_f (hinj_l h))
  have _ : FaithfulSMul A' L' := (faithfulSMul_iff_algebraMap_injective A' L').mpr hA'L'_inj
  have hunit_L' : ∀ r ∈ Algebra.algebraMapSubmonoid L' M_sub, IsUnit (algebraMap L' L' r) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact IsUnit.mk0 _ ((map_ne_zero_iff _ hA'L'_inj).mpr (pow_ne_zero k (pow_ne_zero M' hf0)))
  have _ : IsLocalization (Algebra.algebraMapSubmonoid L' M_sub) L' :=
    IsLocalization.of_le (⊥ : Submonoid L') _ bot_le hunit_L'
  have hsub_T : (integralClosure A' L').toSubring ≤ (integralClosure A'f L').toSubring :=
    fun _ (hx : IsIntegral A' _) ↦ (hx.tower_top : IsIntegral A'f _)
  let _ : Algebra T_L T_Lf := (Subring.inclusion hsub_T).toAlgebra
  have _ : IsScalarTower T_L T_Lf L' := .of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower A' T_L T_Lf := .of_algebraMap_eq fun _ ↦ rfl
  have _ := IsLocalization.integralClosure (R := A') (S := L') (Rf := A'f) (Sf := L') M_sub
  let MT := Algebra.algebraMapSubmonoid T_L M_sub
  have hdisj : Disjoint (MT : Set T_L) q := Set.disjoint_left.mpr fun _ ht hqt ↦ by
    obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := ht
    have hp_prime : (q.under A').IsPrime := inferInstance
    exact hxq (hp_prime.mem_of_pow_mem (M' * k)
      (by simpa [pow_mul] using (show algebraMap A' T_L ((f_root ^ M') ^ k) ∈ q from hqt)))
  let P := q.map (algebraMap T_L T_Lf)
  have _ : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint MT T_Lf q inferInstance hdisj
  have hP_under : P.under T_L = q := IsLocalization.under_map_of_isPrime_disjoint MT T_Lf inferInstance hdisj
  have _ : IsLocalization.AtPrime (Localization.AtPrime P) q := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization MT (Localization.AtPrime P) P
    exact hP_under.symm
  have _ : Algebra.FormallyUnramified A' A'f := Algebra.FormallyUnramified.of_isLocalization M_sub
  have _ : Algebra.FormallyUnramified A'f T_Lf := inferInstance
  have _ : Algebra.FormallyUnramified T_Lf (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.of_isLocalization P.primeCompl
  have _ : Algebra.FormallyUnramified A' T_Lf := Algebra.FormallyUnramified.comp A' A'f T_Lf
  have _ : Algebra.FormallyUnramified A' (Localization.AtPrime P) :=
    Algebra.FormallyUnramified.comp A' T_Lf (Localization.AtPrime P)
  let e_alg : Localization.AtPrime P ≃ₐ[A'] Localization.AtPrime q :=
    { (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime P)).symm with
      commutes' := fun a ↦ by
        let eQ := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Localization.AtPrime P)
        exact eQ.symm_apply_eq.mpr (eQ.commutes (algebraMap A' T_L a)).symm }
  exact Algebra.FormallyUnramified.of_equiv e_alg

private lemma inj_of_isIntegral_of_domain {R B S : Type} [CommRing R] [IsDomain R] [CommRing B]
    [IsDomain B] [Algebra R B] [Algebra.IsIntegral R B] [CommRing S] (φ : B →+* S)
    (hφR : Function.Injective (φ.comp (algebraMap R B))) : Function.Injective φ := by
  classical
  rw [injective_iff_map_eq_zero]
  intro b hb; by_contra hb0
  have hex : ∃ n : ℕ, ∃ P : R[X], P.Monic ∧ P.natDegree = n ∧ Polynomial.aeval b P = 0 := by
    obtain ⟨P, hPm, hPb⟩ := Algebra.IsIntegral.isIntegral (R := R) b
    exact ⟨P.natDegree, P, hPm, rfl, hPb⟩
  let n₀ := Nat.find hex
  obtain ⟨P, hPm, hn₀, hPb⟩ := Nat.find_spec hex
  have hc0 : P.coeff 0 ≠ 0 := fun h0 ↦ by
    obtain ⟨Q, hPQ⟩ := Polynomial.X_dvd_iff.mpr h0
    have hQm : Q.Monic := by
      have h1 : (Polynomial.X * Q).Monic := hPQ ▸ hPm
      simpa [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X] using h1
    have hQb : Polynomial.aeval b Q = 0 := by
      rw [hPQ, map_mul, Polynomial.aeval_X] at hPb
      exact (mul_eq_zero.mp hPb).resolve_left hb0
    exact Nat.find_min hex (by rw [← hn₀, hPQ, Polynomial.natDegree_X_mul hQm.ne_zero]; omega)
      ⟨Q, hQm, rfl, hQb⟩
  have hsum : algebraMap R B (P.coeff 0) =
      -(b * ∑ i ∈ Finset.range P.natDegree, algebraMap R B (P.coeff (i + 1)) * b ^ i) := by
    have hPb' := hPb
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ'] at hPb'
    refine eq_neg_of_add_eq_zero_left ?_
    convert hPb' using 1
    rw [add_comm, Finset.mul_sum]; congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
    · simp
  exact hc0 ((injective_iff_map_eq_zero _).mp hφR _
    (by rw [RingHom.comp_apply, hsum, map_neg, map_mul, hb, zero_mul, neg_zero]))

lemma exists_algHom_fractionRing_W {A Af Sf A' A'f L' V₁ B₁ D_V W : Type}
    [CommRing A] [IsDomain A] [CommRing Af] [Algebra A Af]
    [CommRing Sf] [Algebra Af Sf] [Algebra A Sf] [IsScalarTower A Af Sf]
    [CommRing A'] [IsDomain A'] [Algebra A A']
    [CommRing A'f] [Algebra A' A'f] [Algebra Af A'f] [Algebra A A'f]
    [IsScalarTower A A' A'f] [IsScalarTower A Af A'f] [IsFractionRing A' (FractionRing A'f)]
    [CommRing V₁] [IsDomain V₁] [IsDiscreteValuationRing V₁]
    {M' : ℕ} {f_root : A'} {x : V₁} (hx : Irreducible x)
    [Algebra A' V₁] (hV₁_inj : Function.Injective (algebraMap A' V₁))
    [IsLocalization.Away (f_root ^ M') A'f]
    [Field L'] [Algebra (FractionRing A'f) L'] [Algebra A'f L'] [Algebra A' L'] [FaithfulSMul A' L']
    [IsScalarTower A' A'f L'] [IsScalarTower A'f (FractionRing A'f) L'] [IsScalarTower A' (FractionRing A'f) L']
    (χ : (FractionRing A'f ⊗[A'f] (A'f ⊗[Af] Sf)) →ₐ[FractionRing A'f] L') (hχ : Function.Surjective χ)
    [CommRing B₁] [IsDomain B₁] [Algebra V₁ B₁] [Module.Finite V₁ B₁]
    [Algebra B₁ L'] [IsFractionRing B₁ L'] [Algebra A' B₁] [IsScalarTower A' V₁ B₁] [IsScalarTower A' B₁ L']
    (E : WeierstrassCurve A) (hmod : ∀ (K : Type) [Field K] [Algebra A K] (Ω : Type) [Field Ω] [IsAlgClosed Ω]
      [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] (g : Sf →ₐ[A] Ω),
      (letI := Classical.decEq K; letI := Classical.decEq Ω;
        ∀ P : (E.baseChange Ω).toAffine.Point[(M' : ℤ)],
          ∃ Q : (E.baseChange K).toAffine.Point[(M' : ℤ)],
            WeierstrassCurve.Affine.Point.map (Algebra.ofId K Ω) Q.1 = P.1) →
      ∀ s : Sf, g s ∈ Set.range (algebraMap K Ω))
    [CommRing D_V] [IsLocalRing D_V]
    [Algebra (AdicCompletion (maximalIdeal V₁) V₁) D_V]
    [Module.Finite (AdicCompletion (maximalIdeal V₁) V₁) D_V]
    [Algebra V₁ D_V] [IsScalarTower V₁ (AdicCompletion (maximalIdeal V₁) V₁) D_V]
    [Algebra B₁ D_V] [IsScalarTower V₁ B₁ D_V]
    (πV : (AdicCompletion (maximalIdeal V₁) V₁ ⊗[V₁] B₁) →ₐ[AdicCompletion (maximalIdeal V₁) V₁] D_V)
    (hπ_surj : Function.Surjective πV) (hπ_B₁ : ∀ b : B₁, πV (1 ⊗ₜ[V₁] b) = algebraMap B₁ D_V b)
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Algebra (AdicCompletion (maximalIdeal V₁) V₁) W]
    [Algebra (FractionRing (AdicCompletion (maximalIdeal V₁) V₁)) (FractionRing W)]
    [IsScalarTower (AdicCompletion (maximalIdeal V₁) V₁)
      (FractionRing (AdicCompletion (maximalIdeal V₁) V₁)) (FractionRing W)]
    [Algebra A (FractionRing W)]
    (hAW : ∀ a : A, algebraMap A (FractionRing W) a =
      algebraMap (AdicCompletion (maximalIdeal V₁) V₁) (FractionRing W)
        (algebraMap V₁ _ (algebraMap A' V₁ (algebraMap A A' a))))
    (htorW : letI := Classical.decEq (FractionRing W)
      letI := Classical.decEq (AlgebraicClosure (FractionRing W))
      ∀ (P : ((E.baseChange (AlgebraicClosure (FractionRing W)))).toAffine.Point[(M' : ℤ)]),
        ∃ Q : (E.baseChange (FractionRing W)).toAffine.Point[(M' : ℤ)],
          WeierstrassCurve.Affine.Point.map (Algebra.ofId (FractionRing W) (AlgebraicClosure (FractionRing W))) Q.1 = P.1)
    (𝔪L : Ideal (FractionRing (AdicCompletion (maximalIdeal V₁) V₁) ⊗[AdicCompletion (maximalIdeal V₁) V₁] D_V))
    [𝔪L.IsMaximal] :
    Nonempty (((FractionRing (AdicCompletion (maximalIdeal V₁) V₁) ⊗[AdicCompletion (maximalIdeal V₁) V₁] D_V) ⧸ 𝔪L) →ₐ[FractionRing (AdicCompletion (maximalIdeal V₁) V₁)] FractionRing W) := by
  let V := AdicCompletion (maximalIdeal V₁) V₁
  let KV := FractionRing V
  let L_V := (KV ⊗[V] D_V) ⧸ 𝔪L
  let _ : Field L_V := Ideal.Quotient.field 𝔪L
  have hxV : Irreducible (algebraMap V₁ V x) := adicCompletion_irreducible_map V₁ hx
  have hV₁_V_inj : Function.Injective (algebraMap V₁ V) :=
    dvr_inj_of_irreducible_map (algebraMap V₁ V) hx hxV.ne_zero
  have hV₁_LV_inj : Function.Injective
      ((algebraMap KV L_V).comp ((algebraMap V KV).comp (algebraMap V₁ V))) :=
    (RingHom.injective (algebraMap KV L_V)).comp ((IsFractionRing.injective V KV).comp hV₁_V_inj)
  let f_B₁ : B₁ →+* L_V :=
    (((Ideal.Quotient.mkₐ V 𝔪L).comp Algebra.TensorProduct.includeRight).toRingHom).comp
      (algebraMap B₁ D_V)
  have hf_B₁_V₁ (v : V₁) : f_B₁ (algebraMap V₁ B₁ v) =
      algebraMap KV L_V (algebraMap V KV (algebraMap V₁ V v)) := by
    change (Ideal.Quotient.mkₐ V 𝔪L) (1 ⊗ₜ[V] algebraMap B₁ D_V (algebraMap V₁ B₁ v)) = _
    rw [← IsScalarTower.algebraMap_apply V₁ B₁ D_V, IsScalarTower.algebraMap_apply V₁ V D_V,
      ← mul_one (algebraMap V D_V (algebraMap V₁ V v)), ← Algebra.smul_def,
      TensorProduct.tmul_smul, Algebra.smul_def,
      show (1 : KV) ⊗ₜ[V] (1 : D_V) = 1 from rfl, mul_one, AlgHom.commutes]
    rfl
  have hf_B₁_inj : Function.Injective f_B₁ := inj_of_isIntegral_of_domain f_B₁ <| by
    convert hV₁_LV_inj using 1; ext v; exact hf_B₁_V₁ v
  let f_B₁_div : B₁ →+* L_V :=
    { toFun := f_B₁, map_one' := f_B₁.map_one, map_zero' := f_B₁.map_zero,
      map_add' := f_B₁.map_add, map_mul' := f_B₁.map_mul }
  have hf_B₁_div_inj : Function.Injective f_B₁_div := hf_B₁_inj
  let φ0 := IsFractionRing.lift (A := B₁) (K := L') (g := f_B₁_div) hf_B₁_div_inj
  let φ_L' : L' →+* L_V :=
    { toFun := φ0, map_one' := φ0.map_one, map_zero' := φ0.map_zero,
      map_add' := φ0.map_add, map_mul' := φ0.map_mul }
  have hφ_L'_B₁ (b : B₁) : φ_L' (algebraMap B₁ L' b) = f_B₁ b :=
    IsFractionRing.lift_algebraMap (A := B₁) (K := L') (g := f_B₁_div) (hg := hf_B₁_div_inj) b
  have hA'V₁_inj : ∀ r : nonZeroDivisors A', IsUnit (algebraMap V₁ KV (algebraMap A' V₁ r)) := fun r ↦
    IsUnit.mk0 _ ((map_ne_zero_iff _ (fun _ _ h ↦ hV₁_V_inj (IsFractionRing.injective V KV h))).mpr
      ((map_ne_zero_iff _ hV₁_inj).mpr (nonZeroDivisors.ne_zero r.2)))
  let φ_K' : FractionRing A'f →+* KV := IsLocalization.lift (M := nonZeroDivisors A')
    (S := FractionRing A'f) (g := (algebraMap V₁ KV).comp (algebraMap A' V₁)) hA'V₁_inj
  have hφ_L'_A' (a : A') : φ_L' (algebraMap A' L' a) = algebraMap KV L_V (φ_K' (algebraMap A' (FractionRing A'f) a)) := by
    rw [IsScalarTower.algebraMap_apply A' B₁ L', hφ_L'_B₁,
      IsScalarTower.algebraMap_apply A' V₁ B₁, hf_B₁_V₁, IsLocalization.lift_eq (S := FractionRing A'f),
      RingHom.comp_apply, ← IsScalarTower.algebraMap_apply V₁ V KV]
  have hφ_L'_K' (k : FractionRing A'f) : φ_L' (algebraMap (FractionRing A'f) L' k) = algebraMap KV L_V (φ_K' k) := by
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A') k
    have hs0 : φ_L' (algebraMap A' L' s) ≠ 0 := (map_ne_zero_iff _ (RingHom.injective φ_L')).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A' L')).mpr (nonZeroDivisors.ne_zero s.2))
    apply mul_right_cancel₀ hs0
    rw [← map_mul, IsScalarTower.algebraMap_apply A' (FractionRing A'f) L', ← map_mul,
      IsLocalization.mk'_spec (S := FractionRing A'f) a s,
      ← IsScalarTower.algebraMap_apply A' (FractionRing A'f) L' a,
      ← IsScalarTower.algebraMap_apply A' (FractionRing A'f) L' (s : A'),
      hφ_L'_A', hφ_L'_A', ← map_mul, ← map_mul, IsLocalization.mk'_spec (S := FractionRing A'f) a s]
  let KW := FractionRing W
  let Ω := AlgebraicClosure KW
  have _ : Module.Finite KV L_V :=
    Module.Finite.of_surjective ((Ideal.Quotient.mkₐ KV 𝔪L).toLinearMap) Ideal.Quotient.mk_surjective
  have _ : Module.IsTorsionFree KV L_V := ⟨fun k hk a b h ↦ by
    have h2 := congrArg (fun z : L_V ↦ (k⁻¹ : KV) • z) h
    rw [smul_smul, smul_smul, inv_mul_cancel₀ hk.ne_zero, one_smul, one_smul] at h2
    exact h2⟩
  let ι_Ω : L_V →ₐ[KV] Ω := IsAlgClosed.lift
  let g_Sf : Sf →ₐ[A] Ω :=
    { toFun := fun s ↦ ι_Ω (φ_L' (χ (1 ⊗ₜ[A'f] (1 ⊗ₜ[Af] s))))
      map_one' := by change ι_Ω (φ_L' (χ 1)) = 1; rw [map_one, map_one, map_one]
      map_zero' := by rw [TensorProduct.tmul_zero, TensorProduct.tmul_zero, map_zero, map_zero, map_zero]
      map_add' := fun a b ↦ by simp only [TensorProduct.tmul_add, map_add]
      map_mul' := fun a b ↦ by
        have h1 : (1 : A'f) ⊗ₜ[Af] (a * b) = ((1 : A'f) ⊗ₜ[Af] a) * ((1 : A'f) ⊗ₜ[Af] b) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have h2 : (1 : FractionRing A'f) ⊗ₜ[A'f] (((1 : A'f) ⊗ₜ[Af] a) * ((1 : A'f) ⊗ₜ[Af] b)) =
            ((1 : FractionRing A'f) ⊗ₜ[A'f] ((1 : A'f) ⊗ₜ[Af] a)) *
              ((1 : FractionRing A'f) ⊗ₜ[A'f] ((1 : A'f) ⊗ₜ[Af] b)) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        rw [h1, h2, map_mul, map_mul, map_mul]
      commutes' := fun r ↦ by
        have hr0 : (1 : A'f) ⊗ₜ[Af] algebraMap A Sf r =
            algebraMap A'f (A'f ⊗[Af] Sf) (algebraMap A A'f r) := by
          have h1 : algebraMap A Sf r = (algebraMap A Af r) • (1 : Sf) := by
            rw [IsScalarTower.algebraMap_apply A Af Sf, Algebra.smul_def, mul_one]
          rw [h1, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            ← IsScalarTower.algebraMap_apply A Af A'f]
          rfl
        have hr1 : (1 : FractionRing A'f) ⊗ₜ[A'f] ((1 : A'f) ⊗ₜ[Af] algebraMap A Sf r) =
            algebraMap A' (FractionRing A'f) (algebraMap A A' r) ⊗ₜ[A'f] 1 := by
          rw [hr0, show algebraMap A'f (A'f ⊗[Af] Sf) (algebraMap A A'f r) =
              (algebraMap A A'f r) • (1 : A'f ⊗[Af] Sf) by rw [Algebra.smul_def, mul_one],
            ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
            IsScalarTower.algebraMap_apply A A' A'f,
            ← IsScalarTower.algebraMap_apply A' A'f (FractionRing A'f)]
        have hχr : χ (algebraMap A' (FractionRing A'f) (algebraMap A A' r) ⊗ₜ[A'f] 1) =
            algebraMap (FractionRing A'f) L'
              (algebraMap A' (FractionRing A'f) (algebraMap A A' r)) := by
          have h1 : algebraMap A' (FractionRing A'f) (algebraMap A A' r) ⊗ₜ[A'f]
              (1 : A'f ⊗[Af] Sf) = algebraMap A' (FractionRing A'f) (algebraMap A A' r) •
                (1 : FractionRing A'f ⊗[A'f] (A'f ⊗[Af] Sf)) := by
            change _ = (algebraMap A' (FractionRing A'f) (algebraMap A A' r) * 1) ⊗ₜ[A'f]
              (1 : A'f ⊗[Af] Sf)
            rw [mul_one]
          rw [h1, map_smul, map_one, Algebra.smul_def, mul_one]
        rw [hr1, hχr, hφ_L'_K', IsLocalization.lift_eq (S := FractionRing A'f),
          RingHom.comp_apply, ι_Ω.commutes, IsScalarTower.algebraMap_apply A KW Ω, hAW r,
          IsScalarTower.algebraMap_apply V₁ V KV, ← IsScalarTower.algebraMap_apply V KV Ω,
          ← IsScalarTower.algebraMap_apply V KW Ω] }
  have hK'_mem (k : FractionRing A'f) :
      ι_Ω (φ_L' (algebraMap (FractionRing A'f) L' k)) ∈ Set.range (algebraMap KW Ω) := by
    rw [hφ_L'_K', ι_Ω.commutes, IsScalarTower.algebraMap_apply KV KW Ω]
    exact ⟨algebraMap KV KW (φ_K' k), rfl⟩
  have hL'_mem (l : L') : ι_Ω (φ_L' l) ∈ Set.range (algebraMap KW Ω) := by
    obtain ⟨z, rfl⟩ := hχ l
    induction z using TensorProduct.inductionOn with
    | tmul k y =>
      rw [show k ⊗ₜ[A'f] y = k • ((1 : FractionRing A'f) ⊗ₜ[A'f] y) from by
          change k ⊗ₜ[A'f] y = (k * 1) ⊗ₜ[A'f] y; rw [mul_one],
        map_smul, Algebra.smul_def, map_mul, map_mul]
      obtain ⟨c₁, hc₁⟩ := hK'_mem k
      suffices ι_Ω (φ_L' (χ ((1 : FractionRing A'f) ⊗ₜ[A'f] y))) ∈ Set.range (algebraMap KW Ω) by
        obtain ⟨c₂, hc₂⟩ := this; exact ⟨c₁ * c₂, by rw [map_mul, hc₁, hc₂]⟩
      induction y using TensorProduct.inductionOn with
      | tmul a s =>
        rw [show (1 : FractionRing A'f) ⊗ₜ[A'f] (a ⊗ₜ[Af] s) =
            algebraMap A'f (FractionRing A'f) a •
              ((1 : FractionRing A'f) ⊗ₜ[A'f] ((1 : A'f) ⊗ₜ[Af] s)) from by
            rw [show a ⊗ₜ[Af] s = a • ((1 : A'f) ⊗ₜ[Af] s) from by
                change a ⊗ₜ[Af] s = (a * 1) ⊗ₜ[Af] s; rw [mul_one],
              ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
            change _ = (algebraMap A'f (FractionRing A'f) a * 1) ⊗ₜ[A'f] _; rw [mul_one],
          map_smul, Algebra.smul_def, map_mul, map_mul]
        obtain ⟨d₁, hd₁⟩ := hK'_mem (algebraMap A'f (FractionRing A'f) a)
        obtain ⟨d₂, hd₂⟩ := hmod KW Ω g_Sf htorW s
        exact ⟨d₁ * d₂, by rw [map_mul, hd₁, hd₂]; rfl⟩
      | add _ _ hx hy =>
        rw [TensorProduct.tmul_add, map_add, map_add, map_add]
        obtain ⟨c₁, hc₁⟩ := hx; obtain ⟨c₂, hc₂⟩ := hy
        exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
    | add _ _ hx hy =>
      rw [map_add, map_add, map_add]
      obtain ⟨c₁, hc₁⟩ := hx; obtain ⟨c₂, hc₂⟩ := hy
      exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
  have hDV_mem (d : D_V) : ι_Ω (Ideal.Quotient.mkₐ V 𝔪L (1 ⊗ₜ[V] d)) ∈ Set.range (algebraMap KW Ω) := by
    obtain ⟨z, rfl⟩ := hπ_surj d
    induction z using TensorProduct.inductionOn with
    | tmul v b =>
      have hvb : (v ⊗ₜ[V₁] b : V ⊗[V₁] B₁) = v • ((1 : V) ⊗ₜ[V₁] b) := by change _ = (v * 1) ⊗ₜ[V₁] b; rw [mul_one]
      have h1v : (1 : KV) ⊗ₜ[V] (v • algebraMap B₁ D_V b) =
          algebraMap V KV v • ((1 : KV) ⊗ₜ[V] algebraMap B₁ D_V b) := by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]; change _ = (algebraMap V KV v * 1) ⊗ₜ[V] _; rw [mul_one]
      rw [hvb, map_smul, hπ_B₁, h1v]
      change ι_Ω ((Ideal.Quotient.mkₐ KV 𝔪L) (algebraMap V KV v • ((1 : KV) ⊗ₜ[V] algebraMap B₁ D_V b))) ∈ _
      rw [map_smul (Ideal.Quotient.mkₐ KV 𝔪L), map_smul ι_Ω, Algebra.smul_def]
      obtain ⟨c, hc⟩ := hL'_mem (algebraMap B₁ L' b)
      have hfb : (Ideal.Quotient.mkₐ V 𝔪L) (1 ⊗ₜ[V] algebraMap B₁ D_V b) = φ_L' (algebraMap B₁ L' b) := (hφ_L'_B₁ b).symm
      rw [← hfb] at hc
      exact ⟨algebraMap V KW v * c, by rw [map_mul, hc, IsScalarTower.algebraMap_apply V KV KW, IsScalarTower.algebraMap_apply KV KW Ω]; rfl⟩
    | add _ _ hx hy =>
      simp only [map_add, TensorProduct.tmul_add]
      obtain ⟨c₁, hc₁⟩ := hx; obtain ⟨c₂, hc₂⟩ := hy; exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
  have hLV_mem (z : L_V) : ι_Ω z ∈ Set.range (algebraMap KW Ω) := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    induction w using TensorProduct.inductionOn with
    | tmul k d =>
      rw [show k ⊗ₜ[V] d = k • ((1 : KV) ⊗ₜ[V] d) from by change k ⊗ₜ[V] d = (k * 1) ⊗ₜ[V] d; rw [mul_one]]
      change ι_Ω ((Ideal.Quotient.mkₐ KV 𝔪L) (k • ((1 : KV) ⊗ₜ[V] d))) ∈ Set.range (algebraMap KW Ω)
      rw [map_smul (Ideal.Quotient.mkₐ KV 𝔪L), map_smul ι_Ω, Algebra.smul_def]
      obtain ⟨c, hc⟩ := hDV_mem d
      exact ⟨algebraMap KV KW k * c, by rw [map_mul, hc, IsScalarTower.algebraMap_apply KV KW Ω]; rfl⟩
    | add _ _ hx hy =>
      rw [map_add, map_add]; obtain ⟨c₁, hc₁⟩ := hx; obtain ⟨c₂, hc₂⟩ := hy; exact ⟨c₁ + c₂, by rw [map_add, hc₁, hc₂]⟩
  have hLV_ex (z : L_V) : ∃ w : KW, algebraMap KW Ω w = ι_Ω z := hLV_mem z
  have hinj_KW_Ω : Function.Injective (algebraMap KW Ω) := RingHom.injective _
  exact ⟨{
    toFun := fun z ↦ (hLV_ex z).choose
    map_one' := hinj_KW_Ω ((hLV_ex 1).choose_spec.trans (by rw [map_one, map_one]))
    map_zero' := hinj_KW_Ω ((hLV_ex 0).choose_spec.trans (by rw [map_zero, map_zero]))
    map_add' := fun a b ↦ hinj_KW_Ω (by rw [(hLV_ex (a + b)).choose_spec, map_add, map_add, (hLV_ex a).choose_spec, (hLV_ex b).choose_spec])
    map_mul' := fun a b ↦ hinj_KW_Ω (by rw [(hLV_ex (a * b)).choose_spec, map_mul, map_mul, (hLV_ex a).choose_spec, (hLV_ex b).choose_spec])
    commutes' := fun k ↦ hinj_KW_Ω ((hLV_ex (algebraMap KV L_V k)).choose_spec.trans (by rw [ι_Ω.commutes, IsScalarTower.algebraMap_apply KV KW Ω])) }⟩

lemma isSeparable_residueField_of_finite (V₁ B₁ D : Type) [CommRing V₁] [IsLocalRing V₁]
    [CommRing B₁] [Algebra V₁ B₁] [Module.Finite V₁ B₁] (q₁ : Ideal B₁) [q₁.IsMaximal]
    [CommRing D] [IsLocalRing D] [Algebra B₁ D] [IsLocalization.AtPrime D q₁]
    [Algebra V₁ D] [IsScalarTower V₁ B₁ D] [IsLocalHom (algebraMap V₁ D)]
    [CharZero (IsLocalRing.ResidueField V₁)] :
    Algebra.IsSeparable (IsLocalRing.ResidueField V₁) (IsLocalRing.ResidueField D) := by
  let _ : Field (B₁ ⧸ q₁) := Ideal.Quotient.field q₁
  have hsurj : Function.Surjective (IsScalarTower.toAlgHom V₁ B₁ (IsLocalRing.ResidueField D)) := fun z ↦ by
    obtain ⟨d, rfl⟩ := IsLocalRing.residue_surjective z
    obtain ⟨⟨b, s⟩, hd⟩ := IsLocalization.surj q₁.primeCompl d
    obtain ⟨w, hw⟩ := (isUnit_iff_ne_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.not.mpr s.2 : Ideal.Quotient.mk q₁ s.1 ≠ 0)).exists_left_inv
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective w
    have hst : algebraMap B₁ D (t * s.1 - 1) ∈ IsLocalRing.maximalIdeal D := by
      rw [IsLocalization.AtPrime.to_map_mem_maximal_iff D q₁, ← Ideal.Quotient.eq_zero_iff_mem]
      simpa [← ht, map_sub, map_mul, map_one, sub_eq_zero] using hw
    refine ⟨b * t, (IsUnit.map (IsLocalRing.residue D) (IsLocalization.map_units D s)).mul_right_cancel ?_⟩
    change IsLocalRing.residue D (algebraMap B₁ D (b * t)) * IsLocalRing.residue D (algebraMap B₁ D s.1) = _
    rw [← (IsLocalRing.residue D).map_mul, ← (IsLocalRing.residue D).map_mul, hd,
      show algebraMap B₁ D (b * t) * algebraMap B₁ D s.1 = algebraMap B₁ D b + algebraMap B₁ D b * algebraMap B₁ D (t * s.1 - 1) by
        simp only [map_mul, map_sub, map_one]; ring,
      map_add, map_mul, (IsLocalRing.residue_eq_zero_iff _).mpr hst, mul_zero, add_zero]
  have _ : Module.Finite V₁ (IsLocalRing.ResidueField D) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom V₁ B₁ (IsLocalRing.ResidueField D)).toLinearMap hsurj
  have _ : FiniteDimensional (IsLocalRing.ResidueField V₁) (IsLocalRing.ResidueField D) := Module.Finite.of_restrictScalars_finite V₁ _ _
  infer_instance

end Lib.HilbertModularForms.Geometry.Classical.X1