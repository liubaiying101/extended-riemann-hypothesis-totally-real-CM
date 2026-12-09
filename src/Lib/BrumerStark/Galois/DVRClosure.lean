module

public import Lib.BrumerStark.GroupRingForms.OrdinaryAlgebra
public import Lib.HilbertModularForms.Interface.HilbertNewforms
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Lib.BrumerStark.Ribet.NonZeroDivisor
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Finite DVR Closures and Ordinary `U`-Operator Unitness

Shared algebraic lemmas for `OddGaloisAssembly` and `DyadicGaloisAssembly`:
* `charZero_of_finite_padicInt_dvr`, `isLocalRing_of_finite_padicInt_domain`,
  `not_isUnit_ell_of_finite_padicInt`.
* `integralClosure_isDVR_and_finite`: for a finite `ℤ_[ℓ]`-DVR `O` and a finite field extension
  `K' / FractionRing O`, `integralClosure O K'` is a finite `O`-DVR with fraction field `K'`.
* `isUnit_heckeAlgGen_of_bijOn`: if `heckeQProd ... Sord` is bijective on a finite `R`-submodule
  `M`, then every generator `heckeAlgGen ... v` (`v ∈ Sord`) is a unit in `heckeAlgebraOn`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertModularForms
open scoped nonZeroDivisors NumberField

namespace Lib.BrumerStark.Galois

/-! ### Finite DVR integral closure -/

section FiniteDVR

/-- `CharZero O` for any finite `ℤ_[ℓ]`-DVR `O`. -/
lemma charZero_of_finite_padicInt_dvr (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] : CharZero O := by
  have hinj : Function.Injective (algebraMap ℤ_[ℓ] O) :=
    Ribet.algebraMap_padicInt_injective_of_dvr
  exact ⟨fun m n h ↦ CharZero.cast_injective <| hinj <| by simpa using h⟩

/-- Any finite `ℤ_[ℓ]`-domain is a local ring (via `idempotentAtMaximal`). -/
theorem isLocalRing_of_finite_padicInt_domain (ℓ : ℕ) [Fact ℓ.Prime] {R : Type*} [CommRing R]
    [IsDomain R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] : IsLocalRing R := by
  obtain ⟨𝔐, h𝔐⟩ := Ideal.exists_maximal R
  refine IsLocalRing.of_unique_max_ideal ⟨𝔐, h𝔐, fun 𝔐' h𝔐' ↦ ?_⟩
  by_contra hne
  obtain ⟨he_idem, he_not, he_other⟩ := idempotentAtMaximal_spec (p := ℓ) 𝔐 h𝔐
  have he01 : idempotentAtMaximal ℓ 𝔐 h𝔐 = 0 ∨ idempotentAtMaximal ℓ 𝔐 h𝔐 = 1 := by
    have hmul : idempotentAtMaximal ℓ 𝔐 h𝔐 * (idempotentAtMaximal ℓ 𝔐 h𝔐 - 1) = 0 := by
      rw [mul_sub, mul_one, he_idem, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases he01 with h0 | h1
  · exact he_not (h0 ▸ 𝔐.zero_mem)
  · exact h𝔐'.ne_top ((Ideal.eq_top_iff_one 𝔐').mpr (h1 ▸ he_other 𝔐' h𝔐' hne))

/-- `(ℓ : R)` is not a unit in any nontrivial finite `ℤ_[ℓ]`-algebra `R`. -/
lemma not_isUnit_ell_of_finite_padicInt (ℓ : ℕ) [Fact ℓ.Prime] {R : Type*} [CommRing R]
    [Nontrivial R] [Algebra ℤ_[ℓ] R] [Module.Finite ℤ_[ℓ] R] : ¬ IsUnit (ℓ : R) := by
  intro ⟨u, hu⟩
  have hℓ_nu : ¬ IsUnit (ℓ : ℤ_[ℓ]) := fun ⟨v, hv⟩ ↦
    (v.isUnit.map PadicInt.toZMod).ne_zero (by rw [hv, map_natCast, ZMod.natCast_self])
  have hsmul : (⊤ : Submodule ℤ_[ℓ] R) ≤ Ideal.span {(ℓ : ℤ_[ℓ])} • (⊤ : Submodule ℤ_[ℓ] R) :=
    fun x _ ↦ (show (ℓ : ℤ_[ℓ]) • ((u⁻¹ : Rˣ) * x) = x by
      rw [Algebra.smul_def, map_natCast, ← mul_assoc, ← hu, Units.mul_inv, one_mul]) ▸
      Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top
  have hbot := Submodule.eq_bot_of_le_smul_of_le_jacobson (Ideal.span {(ℓ : ℤ_[ℓ])}) ⊤
    Module.Finite.fg_top hsmul (by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_le]
      simpa [IsLocalRing.mem_maximalIdeal] using hℓ_nu)
  exact one_ne_zero ((Submodule.mem_bot ℤ_[ℓ]).mp (hbot ▸ Submodule.mem_top))

/-- For a finite `ℤ_[ℓ]`-DVR `O` and a finite field extension `K'` of `FractionRing O`, the
integral closure `O' = integralClosure O K'` is a finite `O`-DVR with `O ↪ O'` and
`IsFractionRing O' K'`. -/
theorem integralClosure_isDVR_and_finite (ℓ : ℕ) [Fact ℓ.Prime] (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    (K' : Type) [Field K'] [Algebra O K'] [Algebra (FractionRing O) K']
    [IsScalarTower O (FractionRing O) K'] [FiniteDimensional (FractionRing O) K'] :
    let O' := integralClosure O K'
    IsDiscreteValuationRing O' ∧ Module.Finite O O' ∧
      Function.Injective (algebraMap O O') ∧ IsFractionRing O' K' := by
  have : CharZero O := charZero_of_finite_padicInt_dvr ℓ O
  have : CharZero (FractionRing O) :=
    ⟨fun m n h ↦ CharZero.cast_injective <| IsFractionRing.injective O (FractionRing O) <| by
      simpa using h⟩
  have : Algebra.IsSeparable (FractionRing O) K' := inferInstance
  let O' := integralClosure O K'
  have : IsDedekindDomain O' := integralClosure.isDedekindDomain O (FractionRing O) K'
  have hfinO : Module.Finite O O' := IsIntegralClosure.finite O (FractionRing O) K' O'
  let _ : Algebra ℤ_[ℓ] O' := ((algebraMap O O').comp (algebraMap ℤ_[ℓ] O)).toAlgebra
  have : IsScalarTower ℤ_[ℓ] O O' := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite ℤ_[ℓ] O' := Module.Finite.trans O O'
  have : IsNoetherianRing O' := isNoetherianRing_of_finite_padicInt (p := ℓ) O'
  have : IsLocalRing O' := isLocalRing_of_finite_padicInt_domain ℓ
  have hinj_OO' : Function.Injective (algebraMap O O') := fun a b hab ↦
    IsFractionRing.injective O (FractionRing O) <| (algebraMap (FractionRing O) K').injective <| by
      rw [← IsScalarTower.algebraMap_apply O (FractionRing O) K',
        ← IsScalarTower.algebraMap_apply O (FractionRing O) K']
      exact congrArg Subtype.val hab
  have hℓ_ne0 : (ℓ : O') ≠ 0 := by
    intro h0
    have : (ℓ : O) = 0 := hinj_OO' (by simpa using h0)
    exact (Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero) this
  have hnot_field : ¬ IsField O' := fun hf ↦
    not_isUnit_ell_of_finite_padicInt ℓ (R := O') (isUnit_iff_exists_inv.mpr (hf.mul_inv_cancel hℓ_ne0))
  have hDed : IsDedekindDomain O' := integralClosure.isDedekindDomain O (FractionRing O) K'
  have hDVR : IsDiscreteValuationRing O' :=
    ((IsDiscreteValuationRing.TFAE O' hnot_field).out 1 3).mpr hDed
  have hFrac : IsFractionRing O' K' :=
    IsIntegralClosure.isFractionRing_of_finite_extension O (FractionRing O) K' O'
  exact ⟨hDVR, hfinO, hinj_OO', hFrac⟩

end FiniteDVR

/-! ### Unitness of ordinary `U`-operators via Cayley–Hamilton -/

section OrdinaryUnit

variable {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]

/-- If `heckeQProd k 𝔫 ψ Sord` is bijective on a finite `R`-submodule `M`, then every generator
`heckeAlgGen k 𝔫 ψ S M hM v` with `v.1 ∈ Sord` is a unit in `heckeAlgebraOn k 𝔫 ψ S M hM`. -/
theorem isUnit_heckeAlgGen_of_bijOn (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Rˣ) (S : Set (HeightOneSpectrum (𝓞 F)))
    (Sord : Finset (HeightOneSpectrum (𝓞 F))) (hSord : ∀ v ∈ Sord, v ∈ S)
    (M : Submodule R (QExpansion F R)) [Module.Finite R M]
    (hM : ∀ v ∈ S, ∀ c ∈ M, heckeQ k 𝔫 ψ (primeIdeal0 v) c ∈ M)
    (hbij : Set.BijOn (heckeQProd k 𝔫 ψ Sord) (M : Set (QExpansion F R)) (M : Set (QExpansion F R)))
    (v : HeightOneSpectrum (𝓞 F)) (hv : v ∈ Sord) :
    letI : CommRing (heckeAlgebraOn k 𝔫 ψ S M hM) := commRing_heckeAlgebraOn k 𝔫 ψ S M hM
    IsUnit (heckeAlgGen k 𝔫 ψ S M hM ⟨v, hSord v hv⟩) := by
  classical
  let _ : CommRing (heckeAlgebraOn k 𝔫 ψ S M hM) := commRing_heckeAlgebraOn k 𝔫 ψ S M hM
  let T := heckeAlgebraOn k 𝔫 ψ S M hM
  let gen : HeightOneSpectrum (𝓞 F) → T := fun w ↦
    if hw : w ∈ S then heckeAlgGen k 𝔫 ψ S M hM ⟨w, hw⟩ else 1
  let u : T := ∏ w ∈ Sord, gen w
  have hu_apply : ∀ m : M, (u.1 m).1 = heckeQProd k 𝔫 ψ Sord m.1 := by
    intro m
    suffices h : ∀ (A : Finset (HeightOneSpectrum (𝓞 F))), (∀ w ∈ A, w ∈ S) →
        ((∏ w ∈ A, gen w).1 m).1 = heckeQProd k 𝔫 ψ A m.1 by
      exact h Sord hSord
    intro A hA
    induction A using Finset.induction_on generalizing m with
    | empty =>
      rw [Finset.prod_empty, show heckeQProd (F := F) k 𝔫 ψ ∅ = 1 from Finset.noncommProd_empty _ _]
      rfl
    | @insert w A hw ih =>
      have hA' : ∀ w' ∈ A, w' ∈ S := fun w' hw' ↦ hA w' (Finset.mem_insert_of_mem hw')
      have hwS : w ∈ S := hA w (Finset.mem_insert_self w A)
      rw [Finset.prod_insert hw, show heckeQProd (F := F) k 𝔫 ψ (insert w A) =
        heckeQ k 𝔫 ψ (primeIdeal0 w) * heckeQProd k 𝔫 ψ A from
          Finset.noncommProd_insert_of_notMem A w _ _ hw]
      change ((gen w).1 ((∏ x ∈ A, gen x).1 m)).1 = heckeQ k 𝔫 ψ (primeIdeal0 w) (heckeQProd k 𝔫 ψ A m.1)
      rw [← ih m hA']
      simp [gen, hwS, heckeAlgGen]
  have hu_bij : Function.Bijective u.1 := by
    refine ⟨fun x y hxy ↦ Subtype.ext <| hbij.injOn x.2 y.2 ?_, fun y ↦ ?_⟩
    · rw [← hu_apply x, ← hu_apply y, hxy]
    · obtain ⟨x, hxM, hxy⟩ := hbij.surjOn y.2
      exact ⟨⟨x, hxM⟩, Subtype.ext ((hu_apply ⟨x, hxM⟩).trans hxy)⟩
  let uEquiv : M ≃ₗ[R] M := LinearEquiv.ofBijective u.1 hu_bij
  let uInv : Module.End R M := uEquiv.symm.toLinearMap
  have hu_inv : u.1 * uInv = 1 := LinearMap.ext fun m ↦ uEquiv.apply_symm_apply m
  have hinv_u : uInv * u.1 = 1 := LinearMap.ext fun m ↦ uEquiv.symm_apply_apply m
  have hint : IsIntegral R uInv := Algebra.IsIntegral.isIntegral uInv
  obtain ⟨P, hP_monic, hP_eval⟩ := hint
  have huInv_mem : uInv ∈ T := by
    rcases Nat.eq_zero_or_pos P.natDegree with hdeg0 | hdeg_pos
    · have hP1 : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hP_monic hdeg0
      have h10 : (1 : Module.End R M) = 0 := by simpa [hP1] using hP_eval
      have hzero : uInv = 0 := by rw [← mul_one uInv, h10, mul_zero]
      exact hzero ▸ T.zero_mem
    · let n := P.natDegree
      have hsum : uInv ^ n + ∑ i ∈ Finset.range n, (P.coeff i) • uInv ^ i = 0 := by
        have h1 : Polynomial.aeval uInv P = uInv ^ n + ∑ i ∈ Finset.range n, (P.coeff i) • uInv ^ i := by
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self n), Finset.sum_range_succ,
            hP_monic.coeff_natDegree, one_smul, add_comm]
        rw [← h1, Polynomial.aeval_def, hP_eval]
      have hpow_mul : ∀ i ≤ n - 1, uInv ^ i * u.1 ^ (n - 1) = u.1 ^ (n - 1 - i) := fun i hi ↦ by
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ', mul_assoc, ih (by omega)]
          have hsub : n - 1 - i = (n - 1 - (i + 1)) + 1 := by omega
          rw [hsub, pow_succ', ← mul_assoc, hinv_u, one_mul]
      have hmul_eq := congrArg (· * u.1 ^ (n - 1)) hsum
      rw [zero_mul, add_mul, Finset.sum_mul] at hmul_eq
      have hlead : uInv ^ n * u.1 ^ (n - 1) = uInv := by
        have hn : n = (n - 1) + 1 := by omega
        calc uInv ^ n * u.1 ^ (n - 1)
            = uInv ^ ((n - 1) + 1) * u.1 ^ (n - 1) := by rw [← hn]
          _ = uInv * (uInv ^ (n - 1) * u.1 ^ (n - 1)) := by rw [pow_succ', mul_assoc]
          _ = uInv * u.1 ^ (n - 1 - (n - 1)) := by rw [hpow_mul (n - 1) le_rfl]
          _ = uInv := by simp
      have htail : ∑ i ∈ Finset.range n, (P.coeff i • uInv ^ i) * u.1 ^ (n - 1) =
          ∑ i ∈ Finset.range n, P.coeff i • u.1 ^ (n - 1 - i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [smul_mul_assoc, hpow_mul i (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))]
      rw [hlead, htail] at hmul_eq
      have huInv_eq : uInv = -(∑ i ∈ Finset.range n, P.coeff i • u.1 ^ (n - 1 - i)) :=
        eq_neg_of_add_eq_zero_left hmul_eq
      rw [huInv_eq]
      exact T.neg_mem (T.sum_mem fun i _ ↦ T.smul_mem (T.pow_mem u.2 _) _)
  have hu_unit : IsUnit u := ⟨⟨u, ⟨uInv, huInv_mem⟩, Subtype.ext hu_inv, Subtype.ext hinv_u⟩, rfl⟩
  have hgen_v : gen v = heckeAlgGen k 𝔫 ψ S M hM ⟨v, hSord v hv⟩ := by simp [gen, hSord v hv]
  exact hgen_v ▸ isUnit_of_dvd_unit (Finset.dvd_prod_of_mem gen hv) hu_unit

end OrdinaryUnit

end Lib.BrumerStark.Galois
