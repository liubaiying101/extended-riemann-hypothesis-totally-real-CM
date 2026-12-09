module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.LaurentSeries
import Lib.AlgebraicGeometry.AbelianVariety.ChowLemma
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Morphisms.FiniteType.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.DiscreteValuationRing
import TauCeti.RingTheory.AdicCompletion.ResidueField
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.Quotient
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.UniversallyJapanese

/-!
# Equicharacteristic Complete DVRs and Non-Proper Curve Germs

Proves two ingredients for Brion's theorem on non-proper commutative algebraic groups:
1. `ringEquiv_powerSeries_of_complete_dvr`: an equicharacteristic complete discrete valuation ring
   whose residue field agrees with `K` is `K`-algebra isomorphic to `PowerSeries K`.
2. `exists_nonextending_laurentSeries_of_not_isProper`: a non-proper separated finite-type
   integral `K`-scheme over an algebraically closed field admits a `K((t))`-point not extending
   to a `K[[t]]`-point.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing
open scoped PowerSeries

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma pow_mk_eq_zero {R : Type*} [CommRing R] (I : Ideal R) {ϖ : R} (hϖ : ϖ ∈ I) {m n : ℕ} (h : m ≤ n) :
    (Ideal.Quotient.mk (I ^ m) ϖ) ^ n = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.pow_le_pow_right h (Ideal.pow_mem_pow hϖ n)

private lemma hasSubst_C_mk {R : Type*} [CommRing R] (I : Ideal R) {ϖ : R} (hϖ : ϖ ∈ I) (n : ℕ) :
    PowerSeries.HasSubst (PowerSeries.C (Ideal.Quotient.mk (I ^ n) ϖ)) :=
  ⟨n, by rw [show MvPowerSeries.constantCoeff _ = _ from PowerSeries.constantCoeff_C _]; exact pow_mk_eq_zero I hϖ le_rfl⟩

private def truncEvalAlgHom {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal R) {ϖ : R} (hϖ : ϖ ∈ I) (n : ℕ) : PowerSeries K →ₐ[K] R ⧸ I ^ n :=
  ({ toRingHom := PowerSeries.constantCoeff, commutes' _ := PowerSeries.constantCoeff_C _ } :
      PowerSeries (R ⧸ I ^ n) →ₐ[K] R ⧸ I ^ n).comp ((PowerSeries.substAlgHom (hasSubst_C_mk I hϖ n)).restrictScalars K)

private lemma truncEvalAlgHom_apply {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal R) {ϖ : R} (hϖ : ϖ ∈ I) (n : ℕ) (g : PowerSeries K) :
    truncEvalAlgHom I hϖ n g = Polynomial.aeval (Ideal.Quotient.mk (I ^ n) ϖ) (PowerSeries.trunc n g) := by
  change (PowerSeries.constantCoeff (R := R ⧸ I ^ n)) (PowerSeries.substAlgHom (hasSubst_C_mk I hϖ n) g) = _
  rw [PowerSeries.coe_substAlgHom, PowerSeries.subst_C_eq_C_aeval_trunc (pow_mk_eq_zero I hϖ le_rfl) g]; exact PowerSeries.constantCoeff_C _

private lemma truncEvalAlgHom_compat {K R : Type*} [Field K] [CommRing R] [Algebra K R]
    (I : Ideal R) {ϖ : R} (hϖ : ϖ ∈ I) {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := I) hle)).comp (truncEvalAlgHom I hϖ n) = truncEvalAlgHom I hϖ m := by
  ext1 g; rw [AlgHom.comp_apply, truncEvalAlgHom_apply, truncEvalAlgHom_apply]
  change Ideal.Quotient.factor (Ideal.pow_le_pow_right hle) (Polynomial.aeval (Ideal.Quotient.mk (I ^ n) ϖ) (PowerSeries.trunc n g)) = _
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂, show (Ideal.Quotient.factor (Ideal.pow_le_pow_right hle)).comp
    (algebraMap K (R ⧸ I ^ n)) = algebraMap K (R ⧸ I ^ m) from RingHom.ext fun c ↦
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).commutes c, Ideal.Quotient.factor_mk, ← Polynomial.aeval_def]
  have h1 := congrArg (PowerSeries.constantCoeff (R := R ⧸ I ^ m)) (PowerSeries.subst_C_eq_C_aeval_trunc (pow_mk_eq_zero I hϖ hle) g)
  have h2 := congrArg (PowerSeries.constantCoeff (R := R ⧸ I ^ m)) (PowerSeries.subst_C_eq_C_aeval_trunc (pow_mk_eq_zero I hϖ le_rfl) g)
  simp only [PowerSeries.constantCoeff_C] at h1 h2; exact h1.symm.trans h2

/-- An equicharacteristic complete discrete valuation ring `R` over `K` whose residue field
agrees with `K` is `K`-algebra isomorphic to `PowerSeries K`. -/
theorem ringEquiv_powerSeries_of_complete_dvr (K R : Type*) [Field K] [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra K R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hres : Function.Bijective (algebraMap K (IsLocalRing.ResidueField R))) :
    Nonempty (PowerSeries K ≃ₐ[K] R) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hI : maximalIdeal R = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have hϖI : ϖ ∈ maximalIdeal R := hI ▸ Ideal.mem_span_singleton_self ϖ
  let φ : PowerSeries K →ₐ[K] R := IsAdicComplete.liftAlgHom (maximalIdeal R)
    (truncEvalAlgHom (maximalIdeal R) hϖI) (fun hle ↦ truncEvalAlgHom_compat _ hϖI hle)
  have hφX : φ PowerSeries.X = ϖ := IsHausdorff.eq_iff_smodEq (I := maximalIdeal R) |>.mpr fun n ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      IsAdicComplete.mk_liftAlgHom, truncEvalAlgHom_apply]
    rcases n with _ | _ | m
    · simp [Ideal.Quotient.eq_zero_iff_mem]
    · rw [show PowerSeries.trunc 1 (PowerSeries.X : PowerSeries K) = 0 from by
          ext k; rw [PowerSeries.coeff_trunc]; split_ifs <;> simp [PowerSeries.coeff_X]; omega,
        map_zero, zero_sub, pow_one, neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]; exact hϖI
    · rw [show PowerSeries.trunc (m + 2) (PowerSeries.X : PowerSeries K) = Polynomial.X from by
          ext k; rw [PowerSeries.coeff_trunc]; split_ifs
          · simp [PowerSeries.coeff_X, Polynomial.coeff_X, eq_comm]
          · rw [Polynomial.coeff_X]; exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm, Polynomial.aeval_X, sub_self]
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun g hg ↦ by_contra fun hg0 ↦ by
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hg0 PowerSeries.irreducible_X
    have hmul : φ g * φ (u : PowerSeries K) = ϖ ^ n := by rw [← map_mul, hu, map_pow, hφX]
    rw [hg, zero_mul] at hmul; exact pow_ne_zero n hϖ.ne_zero hmul.symm
  have hsurj : Function.Surjective φ := fun r ↦ by
    let e : K ≃+* ResidueField R := RingEquiv.ofBijective _ hres
    have step (y : R) : ∃ c : K, ∃ y' : R, y = algebraMap K R c + ϖ * y' := by
      let c : K := e.symm (residue R y)
      have hsub : y - algebraMap K R c ∈ maximalIdeal R := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub]; change residue R y - residue R (algebraMap K R c) = 0
        rw [show residue R (algebraMap K R c) = algebraMap K (ResidueField R) c from rfl,
          show algebraMap K (ResidueField R) c = residue R y from e.apply_symm_apply _, sub_self]
      obtain ⟨y', hy'⟩ := Ideal.mem_span_singleton.mp (hI ▸ hsub); exact ⟨c, y', by linear_combination hy'⟩
    let next (y : R) : K × R := ((step y).choose, (step y).choose_spec.choose)
    let rem : ℕ → R := Nat.rec r fun _ y ↦ (next y).2; let a (n : ℕ) : K := (next (rem n)).1
    have hrem (n : ℕ) : r - ∑ k ∈ Finset.range n, algebraMap K R (a k) * ϖ ^ k = ϖ ^ n * rem n := by
      induction n with
      | zero => simp [rem]
      | succ n ih =>
        rw [Finset.sum_range_succ, ← sub_sub, ih]; change ϖ ^ n * rem n - algebraMap K R (a n) * ϖ ^ n = ϖ ^ (n + 1) * (next (rem n)).2
        (conv_lhs => lhs; rw [(step (rem n)).choose_spec.choose_spec]); ring
    refine ⟨PowerSeries.mk a, IsHausdorff.eq_iff_smodEq (I := maximalIdeal R) |>.mpr fun n ↦ ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem, map_sub,
      IsAdicComplete.mk_liftAlgHom, truncEvalAlgHom_apply,
      show Polynomial.aeval (Ideal.Quotient.mk (maximalIdeal R ^ n) ϖ) (PowerSeries.trunc n (PowerSeries.mk a)) =
        Ideal.Quotient.mk (maximalIdeal R ^ n) (∑ k ∈ Finset.range n, algebraMap K R (a k) * ϖ ^ k) by
          rw [Polynomial.aeval_def, PowerSeries.eval₂_trunc_eq_sum_range, map_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [a],
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    simpa [neg_sub] using neg_mem (show r - ∑ k ∈ Finset.range n, algebraMap K R (a k) * ϖ ^ k ∈ maximalIdeal R ^ n from
      hrem n ▸ Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hϖI n))
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

private lemma exists_nat_ringKrullDim {S : Type*} [CommRing S] [Nontrivial S] [FiniteRingKrullDim S] :
    ∃ d : ℕ, ringKrullDim S = d := by
  cases h : ringKrullDim S with | bot => exact absurd h ringKrullDim_ne_bot | coe n => cases n with | top => exact absurd h ringKrullDim_ne_top | coe n => exact ⟨n, rfl⟩

private lemma exists_prime_dim_one_notMem {S : Type*} [CommRing S] [IsDomain S] [IsLocalRing S]
    [IsNoetherianRing S] {a : S} (ha0 : a ≠ 0) (ha : a ∈ maximalIdeal S) :
    ∃ q : Ideal S, q.IsPrime ∧ a ∉ q ∧ ringKrullDim (S ⧸ q) = 1 := by
  obtain ⟨d, hd⟩ := exists_nat_ringKrullDim (S := S)
  induction d using Nat.strong_induction_on generalizing S with
  | ind d ih =>
    have hm_ht : (maximalIdeal S).height = d := by exact_mod_cast (maximalIdeal_height_eq_ringKrullDim (R := S)).trans hd
    have hd_pos : 1 ≤ d := by
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne bot_le fun heq ↦ ha0 (Ideal.mem_bot.mp (heq ▸ ha)))
      rw [hm_ht] at h1; exact_mod_cast le_trans le_add_self h1
    rcases eq_or_lt_of_le hd_pos with rfl | hd2
    · exact ⟨⊥, inferInstance, fun h ↦ ha0 h, (ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S)).trans hd⟩
    · have hnot : ¬ ((maximalIdeal S : Set S) ⊆ ⋃ p ∈ (Ideal.span {a}).minimalPrimes, (p : Set S)) := fun hsub ↦ by
        obtain ⟨p, hp, hmp⟩ := ((maximalIdeal S).subset_union_prime_finite
          ((Ideal.span {a}).finite_minimalPrimes_of_isNoetherianRing S) ⊥ ⊥ fun _ h _ _ ↦ h.1.1).mp hsub
        exact absurd (by exact_mod_cast (hm_ht ▸ (Ideal.height_mono hmp).trans
          (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)) : d ≤ 1) (by omega)
      obtain ⟨x, hx, hxMP⟩ := Set.not_subset.mp hnot
      have hx_ne : x ≠ 0 := by
        rintro rfl; obtain ⟨p, hp, _⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr ha)
        exact hxMP (Set.mem_biUnion hp (zero_mem p))
      obtain ⟨q, hq_min, hqm⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr hx)
      have hq_prime : q.IsPrime := hq_min.1.1
      have hq_ne : q ≠ ⊥ := fun h ↦ hx_ne <| by simpa [h] using hq_min.1.2 (Ideal.mem_span_singleton_self x)
      have haq : a ∉ q := fun haq ↦ by
        obtain ⟨p, hp_min, hpq⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem _).mpr haq)
        have : p.IsPrime := hp_min.1.1
        have hp_ne : p ≠ ⊥ := fun h ↦ ha0 <| by simpa [h] using hp_min.1.2 (Ideal.mem_span_singleton_self a)
        have hp_eq : p = q := by_contra fun hne ↦ absurd ((add_le_add_left (le_trans le_add_self
          (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne bot_le hp_ne.symm))) 1).trans
          ((Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne hpq hne)).trans
            (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hq_min))) (by decide)
        exact hxMP (Set.mem_biUnion hp_min (hp_eq ▸ hq_min.1.2 (Ideal.mem_span_singleton_self x)))
      let S' := S ⧸ q; have : Nontrivial S' := Ideal.Quotient.nontrivial_iff.mpr hq_prime.ne_top
      have : IsLocalRing S' := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
      have : IsNoetherianRing S' := isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
      have hmax : ((maximalIdeal S).map (Ideal.Quotient.mk q)).IsMaximal :=
        Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hqm)
      obtain ⟨d', hd'⟩ := exists_nat_ringKrullDim (S := S')
      have hd'_lt : d' < d := by
        have h1 := TauCeti.ringKrullDim_quotient_add_one_le_of_lt (lt_of_le_of_ne bot_le hq_ne.symm)
        rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot S), hd, hd'] at h1; exact_mod_cast h1
      obtain ⟨q', _, haq', hdim'⟩ := ih d' hd'_lt (by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem])
        (eq_maximalIdeal hmax ▸ Ideal.mem_map_of_mem _ ha) hd'
      let q'' : Ideal S := q'.comap (Ideal.Quotient.mk q)
      refine ⟨q'', inferInstance, fun h ↦ haq' h, (ringKrullDim_eq_of_ringEquiv ?_).trans hdim'⟩
      exact ((Ideal.quotEquivOfEq (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q').symm).trans
        (DoubleQuot.quotQuotEquivQuotOfLE fun _ hx ↦ by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx])).symm

private lemma ringHom_isIntegral_comp {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
    (f : A →+* B) (g : B →+* C) (hf : f.IsIntegral) (hg : g.IsIntegral) : (g.comp f).IsIntegral :=
  letI : Algebra A B := f.toAlgebra; letI : Algebra B C := g.toAlgebra; letI : Algebra A C := (g.comp f).toAlgebra
  have : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.IsIntegral A B := ⟨hf⟩; have : Algebra.IsIntegral B C := ⟨hg⟩; (Algebra.IsIntegral.trans B).isIntegral

private lemma exists_powerSeries_algHom_of_finiteType {K A : Type} [Field K] [IsAlgClosed K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A] (𝔪 : Ideal A) [𝔪.IsMaximal]
    (hres : Function.Bijective (algebraMap K (A ⧸ 𝔪))) {a : A} (ha0 : a ≠ 0) (ha : a ∈ 𝔪) :
    ∃ ψ : A →ₐ[K] PowerSeries K, Ideal.comap ψ.toRingHom (maximalIdeal (PowerSeries K)) = 𝔪 ∧ ψ a ≠ 0 := by
  have : TauCeti.Ring.IsNagata A := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType K A
  let S := Localization.AtPrime 𝔪
  obtain ⟨q₀, hq₀_prime, haq₀, hdim₁⟩ := exists_prime_dim_one_notMem
    (fun h ↦ ha0 (IsLocalization.injective S 𝔪.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm)))
    (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 S ▸ Ideal.mem_map_of_mem _ ha)
  let S₁ := S ⧸ q₀; have : IsDomain S₁ := Ideal.Quotient.isDomain q₀; have : Nontrivial S₁ := Ideal.Quotient.nontrivial_iff.mpr hq₀_prime.ne_top
  have : IsLocalRing S₁ := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective; have : IsNoetherianRing S₁ := isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
  have : TauCeti.Ring.IsJapanese S₁ := TauCeti.Ring.IsNagata.isJapanese; let R₀ := integralClosure S₁ (FractionRing S₁)
  have : Module.Finite S₁ R₀ := TauCeti.Ring.IsJapanese.finite_integralClosure (FractionRing S₁) (FractionRing S₁)
  have : IsNoetherianRing R₀ := IsNoetherianRing.of_finite S₁ R₀
  have hS₁R₀_inj : Function.Injective (algebraMap S₁ R₀) := Function.Injective.of_comp (f := algebraMap R₀ (FractionRing S₁)) <| by
    rw [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq S₁ R₀ (FractionRing S₁)]; exact IsFractionRing.injective S₁ (FractionRing S₁)
  have : FaithfulSMul S₁ R₀ := (faithfulSMul_iff_algebraMap_injective _ _).mpr hS₁R₀_inj
  obtain ⟨q₁, hq₁_max⟩ := Ideal.exists_maximal R₀
  have hq₁_under : q₁.under S₁ = maximalIdeal S₁ := eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal q₁)
  have hq₁_ht : q₁.height = 1 := le_antisymm
    (by exact_mod_cast ((TauCeti.ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := S₁) (S := R₀)).trans hdim₁) ▸ Ideal.height_le_ringKrullDim_of_isPrime (I := q₁))
    (le_trans le_add_self (Ideal.height_add_one_le_of_lt_of_isPrime (lt_of_le_of_ne bot_le fun h ↦
      (fun hm ↦ zero_ne_one ((ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr hm)).symm.trans hdim₁))
        (hq₁_under.symm.trans (h ▸ Ideal.comap_bot_of_injective _ hS₁R₀_inj)))))
  let R := Localization.AtPrime q₁
  have : IsIntegrallyClosed R₀ := IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (FractionRing S₁)
  have : IsDiscreteValuationRing R := IsLocalization.AtPrime.isDiscreteValuationRing_of_height_eq_one hq₁_ht R; have : IsNoetherianRing R := IsLocalization.isNoetherianRing q₁.primeCompl R inferInstance
  obtain ⟨ϖ_R, hϖ_R⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm_span : maximalIdeal R = Ideal.span {ϖ_R} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ_R).mp hϖ_R
  have hreg_ϖ : IsRegular ϖ_R := ⟨fun _ _ ↦ mul_left_cancel₀ hϖ_R.ne_zero, fun _ _ ↦ mul_right_cancel₀ hϖ_R.ne_zero⟩
  have : (Ideal.span {ϖ_R}).IsMaximal := hm_span ▸ maximalIdeal.isMaximal R; let Rhat := AdicCompletion (Ideal.span {ϖ_R}) R
  have : IsDomain Rhat := AdicCompletion.isDomain_of_isMaximal_span hreg_ϖ; have : IsDiscreteValuationRing Rhat := AdicCompletion.isDiscreteValuationRing_of_isMaximal_span hreg_ϖ
  have hm_Rhat : maximalIdeal Rhat = (Ideal.span {ϖ_R}).map (algebraMap R Rhat) :=
    (eq_maximalIdeal (AdicCompletion.isMaximal_map_of_le _ _ le_rfl (Submodule.fg_span_singleton ϖ_R))).symm
  have : IsAdicComplete (maximalIdeal Rhat) Rhat := hm_Rhat ▸ AdicCompletion.isAdicComplete_self _ (Submodule.fg_span_singleton ϖ_R)
  let eCongr : Rhat ≃ₐ[R] AdicCompletion (maximalIdeal R) R := AdicCompletion.congrₐ AlgEquiv.refl (Ideal.ext fun z ↦ by
    simp [Ideal.mem_map_iff_of_surjective _ (AlgEquiv.refl : R ≃ₐ[R] R).surjective, hm_span])
  let fAS₁ : A →+* S₁ := (Ideal.Quotient.mk q₀).comp (algebraMap A S)
  let fAR : A →+* R := ((algebraMap R₀ R).comp (algebraMap S₁ R₀)).comp fAS₁
  let fARhat : A →+* Rhat := (algebraMap R Rhat).comp fAR; let : Algebra K Rhat := (fARhat.comp (algebraMap K A)).toAlgebra
  have hq₀_le : q₀ ≤ maximalIdeal S := le_maximalIdeal hq₀_prime.ne_top
  have hmS₁_eq : (maximalIdeal S).map (Ideal.Quotient.mk q₀) = maximalIdeal S₁ := eq_maximalIdeal
    (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by simpa [Ideal.mk_ker] using hq₀_le))
  have hres_Rhat : Function.Bijective (algebraMap K (ResidueField Rhat)) := by
    let e₁ := (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 S).toRingEquiv
    let e₂ := (Ideal.quotEquivOfEq hmS₁_eq.symm).trans (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.mk_ker (I := q₀) ▸ hq₀_le))
    let e₃ := (IsLocalization.AtPrime.equivQuotMaximalIdeal q₁ R).toRingEquiv
    let e₄ := (TauCeti.AdicCompletion.residueFieldEquiv R).toRingEquiv; let e₅ := ResidueField.mapEquiv eCongr.symm.toRingEquiv
    let gK_S₁ : K →+* S₁ ⧸ maximalIdeal S₁ := e₂.symm.toRingHom.comp (e₁.toRingHom.comp (algebraMap K (A ⧸ 𝔪)))
    let gLift : S₁ ⧸ maximalIdeal S₁ →+* R₀ ⧸ q₁ := Ideal.Quotient.lift (maximalIdeal S₁)
      ((Ideal.Quotient.mk q₁).comp (algebraMap S₁ R₀)) fun s hs ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_comap]; exact hq₁_under.ge hs
    have hgLift_int : gLift.IsIntegral := fun y ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y; obtain ⟨p, hp_mon, hp_eval⟩ := Algebra.IsIntegral.isIntegral (R := S₁) r
      refine ⟨p.map (Ideal.Quotient.mk (maximalIdeal S₁)), hp_mon.map _, ?_⟩
      rw [Polynomial.eval₂_map, Ideal.Quotient.lift_comp_mk _ _ _]; simpa [Polynomial.hom_eval₂] using congrArg (Ideal.Quotient.mk q₁) hp_eval
    let eKRhat := e₃.trans (e₄.trans e₅)
    have hcompat : eKRhat.toRingHom.comp (gLift.comp gK_S₁) = algebraMap K (ResidueField Rhat) := by
      ext c
      have hg : gK_S₁ c = Ideal.Quotient.mk (maximalIdeal S₁) (fAS₁ (algebraMap K A c)) := by
        dsimp [gK_S₁]; rw [show algebraMap K (A ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap K A c) from rfl,
          show e₁ (Ideal.Quotient.mk 𝔪 (algebraMap K A c)) = Ideal.Quotient.mk (maximalIdeal S) (algebraMap A S (algebraMap K A c)) from
            IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk 𝔪 S _]
        apply e₂.injective; rw [e₂.apply_symm_apply]; rfl
      change e₅ (e₄ (e₃ (gLift (gK_S₁ c)))) = residue Rhat (fARhat (algebraMap K A c)); rw [hg]
      change e₅ (e₄ (e₃ (Ideal.Quotient.mk q₁ (algebraMap S₁ R₀ (fAS₁ (algebraMap K A c)))))) = _
      rw [show e₃ (Ideal.Quotient.mk q₁ (algebraMap S₁ R₀ (fAS₁ (algebraMap K A c)))) = residue R (fAR (algebraMap K A c)) from
        IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk q₁ R _]
      dsimp [e₄]; rw [TauCeti.AdicCompletion.residueFieldEquiv_apply]
      have hloc : IsLocalHom eCongr.symm.toRingEquiv.toRingHom := IsLocalHom.of_surjective _ eCongr.symm.surjective
      change ResidueField.map eCongr.symm.toRingEquiv.toRingHom (ResidueField.map _ (residue R _)) = _
      rw [ResidueField.map_residue, @ResidueField.map_residue _ _ _ _ _ _ _ hloc]
      congr 1; change eCongr.symm (AdicCompletion.of (maximalIdeal R) R _) = _; rw [AdicCompletion.congrₐ_symm_of]; rfl
    have hint : (algebraMap K (ResidueField Rhat)).IsIntegral := by
      rw [← hcompat]; exact ringHom_isIntegral_comp _ eKRhat.toRingHom (ringHom_isIntegral_comp gK_S₁ gLift
        (RingHom.isIntegral_of_surjective _ (e₂.symm.bijective.comp (e₁.bijective.comp hres)).surjective) hgLift_int)
        (RingHom.isIntegral_of_surjective _ eKRhat.surjective)
    have : Algebra.IsIntegral K (ResidueField Rhat) := ⟨hint⟩; exact IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨e⟩ := ringEquiv_powerSeries_of_complete_dvr K Rhat hres_Rhat
  let ψ : A →ₐ[K] PowerSeries K := ⟨e.symm.toRingHom.comp fARhat, fun c ↦ e.symm.commutes c⟩
  refine ⟨ψ, (‹𝔪.IsMaximal›.eq_of_le (Ideal.IsPrime.ne_top inferInstance) fun x hx ↦ ?_).symm, fun h0 ↦ ?_⟩
  · have hxRhat : fARhat x ∈ maximalIdeal Rhat := hm_Rhat ▸ Ideal.mem_map_of_mem _ (hm_span ▸
      IsLocalization.AtPrime.map_eq_maximalIdeal q₁ R ▸ Ideal.mem_map_of_mem _ (hq₁_under.ge (hmS₁_eq ▸
        Ideal.mem_map_of_mem _ (IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 S ▸ Ideal.mem_map_of_mem _ hx))))
    rw [Ideal.mem_comap]; rw [mem_maximalIdeal, mem_nonunits_iff] at hxRhat ⊢
    exact fun hu ↦ hxRhat ((show e (ψ x) = fARhat x from e.apply_symm_apply _) ▸ hu.map e.toRingEquiv.toMonoidHom)
  · have h1' : AdicCompletion.of (maximalIdeal R) R (fAR a) = 0 := by
      have := congrArg eCongr.toRingEquiv (show fARhat a = 0 by simpa [ψ] using congrArg e h0)
      rw [map_zero] at this; change eCongr (AdicCompletion.of (Ideal.span {ϖ_R}) R (fAR a)) = 0 at this; rwa [AdicCompletion.congrₐ_of] at this
    exact haq₀ ((Ideal.Quotient.eq_zero_iff_mem).mp (hS₁R₀_inj ((IsLocalization.injective R q₁.primeCompl_le_nonZeroDivisors
      ((AdicCompletion.of_injective (maximalIdeal R) R h1').trans (map_zero _).symm)).trans (map_zero _).symm)))

/-- A non-proper separated finite-type integral scheme over an algebraically closed field `K`
admits a `K((t))`-point that does not extend to a `K[[t]]`-point. -/
theorem exists_nonextending_laurentSeries_of_not_isProper {K : Type} [Field K] [IsAlgClosed K]
    (G : Scheme.{0}) [G.Over (Spec (CommRingCat.of K))] [IsIntegral G]
    [IsSeparated (G ↘ Spec (.of K))] [QuasiCompact (G ↘ Spec (.of K))] [LocallyOfFiniteType (G ↘ Spec (.of K))]
    (hnp : ¬ IsProper (G ↘ Spec (.of K))) :
    ∃ f : Spec (CommRingCat.of (LaurentSeries K)) ⟶ G,
      f ≫ (G ↘ Spec (.of K)) = Spec.algebraMap K (LaurentSeries K) ∧
      ¬ ∃ g : Spec (CommRingCat.of (PowerSeries K)) ⟶ G, Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ g = f := by
  obtain ⟨G', _, _, P, _, _, j, _, _, π, _, _, _, _, -, -, -⟩ := Lib.AlgebraicGeometry.AbelianVariety.exists_chow_modification (K := K) G
  have : QuasiCompact (G' ↘ Spec (.of K)) := by rw [← comp_over π (Spec (.of K))]; infer_instance
  have : QuasiCompact (j ≫ (P ↘ Spec (.of K))) := by rw [comp_over j (Spec (.of K))]; infer_instance
  have : QuasiCompact j := QuasiCompact.of_comp j (P ↘ Spec (.of K))
  let P₀ := j.image; let ι₀ : P₀ ⟶ P := j.imageι; let j₀ : G' ⟶ P₀ := j.toImage
  let : P₀.Over (Spec (.of K)) := ⟨ι₀ ≫ (P ↘ Spec (.of K))⟩; have : ι₀.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsIntegral P₀ := Scheme.Hom.isIntegral_image j; have : P₀.IsProjectiveOver K := Scheme.IsProjectiveOver.of_isClosedImmersion K ι₀
  let bd₀ : Set P₀ := (ι₀ ⁻¹' Set.range j)ᶜ; have hbd₀_closed : IsClosed bd₀ := (j.isOpenEmbedding.isOpen_range.preimage ι₀.continuous).isClosed_compl
  have hbd₀_ne : bd₀.Nonempty := by_contra fun h ↦ by
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    have hrange : Set.range j = Set.range ι₀ := subset_antisymm
      (by rw [← j.toImage_imageι, Scheme.Hom.comp_base, TopCat.coe_comp]; exact Set.range_comp_subset_range _ _) (fun _ ⟨y, hy⟩ ↦ hy ▸ h.ge (Set.mem_univ y))
    have : IsClosedImmersion j := IsClosedImmersion.of_isPreimmersion j (hrange ▸ ι₀.isClosedEmbedding.isClosed_range)
    have : IsProper (G' ↘ Spec (.of K)) := by rw [← comp_over j (Spec (.of K))]; infer_instance
    have : UniversallyClosed (π ≫ (G ↘ Spec (.of K))) := by rw [comp_over π (Spec (.of K))]; infer_instance
    have : UniversallyClosed (G ↘ Spec (.of K)) := UniversallyClosed.of_comp_surjective π (G ↘ Spec (.of K)); exact hnp ⟨⟩
  obtain ⟨x₀, hx₀_comp, hx₀_mem⟩ := IsLocallyClosed.exists_rationalPoint_mem hbd₀_closed.isLocallyClosed (P₀ ↘ Spec (.of K)) hbd₀_ne
  let x : P₀ := x₀ (IsLocalRing.closedPoint K)
  obtain ⟨_, ⟨(V : P₀.Opens), (hV : IsAffineOpen V), rfl⟩, hxV, -⟩ := P₀.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let A : Type := Γ(P₀, V)
  have : IsDomain A := have : Nonempty V := ⟨⟨x, hxV⟩⟩; letI : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
    letI : IsAffine V.toScheme := hV; (V.topIso.commRingCatIsoToRingEquiv.symm).toMulEquiv.isDomain Γ(V.toScheme, ⊤)
  let : Algebra K A := ((Scheme.ΓSpecIso (.of K)).inv ≫ (P₀ ↘ Spec (.of K)).appLE ⊤ V le_top).hom.toAlgebra
  have : Algebra.FiniteType K A := (P₀ ↘ Spec (.of K)).finiteType_ΓSpecIso_inv_comp_appLE hV
  have hVf : V.ι ≫ (P₀ ↘ Spec (.of K)) = hV.isoSpec.hom ≫ Spec.algebraMap K A := by
    apply ext_of_isAffine; rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hV.isoSpec_hom_appTop, ← Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]
    change _ = (Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv ≫ (P₀ ↘ Spec (.of K)).appLE ⊤ V le_top ≫ V.topIso.inv
    rw [Iso.hom_inv_id_assoc]; have hVtop : V ≤ (P₀ ↘ Spec (.of K)) ⁻¹ᵁ ⊤ := by simp
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.resLE_comp_ι (P₀ ↘ Spec (.of K)) hVtop, Scheme.Hom.comp_appTop]
    conv_lhs => rhs; rw [Scheme.Hom.appTop, Scheme.Hom.resLE_app_top (P₀ ↘ Spec (.of K)) hVtop]
    have htop1 : (⊤ : (Spec (.of K)).Opens).ι.appTop ≫ (⊤ : (Spec (.of K)).Opens).topIso.hom = 𝟙 _ := by
      rw [Scheme.Opens.topIso_hom, Scheme.Hom.appTop]; change (Spec (.of K)).presheaf.map _ ≫ _ = _; erw [← CategoryTheory.Functor.map_comp]
      exact (show ∀ α : Opposite.op (⊤ : (Spec (.of K)).Opens) ⟶ Opposite.op ⊤, (Spec (.of K)).presheaf.map α = 𝟙 _ from
        fun α ↦ by rw [Subsingleton.elim α (𝟙 _), CategoryTheory.Functor.map_id]) _
    rw [← Category.assoc _ (⊤ : (Spec (.of K)).Opens).topIso.hom, htop1, Category.id_comp]
  let x₀' : Spec (.of K) ⟶ V.toScheme := IsOpenImmersion.lift V.ι x₀ fun _ ⟨z, hz⟩ ↦ hz ▸ Subsingleton.elim z (IsLocalRing.closedPoint K) ▸ ⟨⟨x, hxV⟩, rfl⟩
  have hx₀'V : x₀' ≫ V.ι = x₀ := IsOpenImmersion.lift_fac _ _ _; let φ₀_hom : CommRingCat.of A ⟶ CommRingCat.of K := (Scheme.Spec.preimage (x₀' ≫ hV.isoSpec.hom)).unop
  have hφ₀_spec : Spec.map φ₀_hom = x₀' ≫ hV.isoSpec.hom := Scheme.Spec.map_preimage _
  have hφ₀_comp : CommRingCat.ofHom (algebraMap K A) ≫ φ₀_hom = 𝟙 (CommRingCat.of K) := by
    apply Quiver.Hom.op_inj; apply Scheme.Spec.map_injective; change Spec.map (CommRingCat.ofHom (algebraMap K A) ≫ φ₀_hom) = Spec.map (𝟙 (CommRingCat.of K))
    rw [Spec.map_comp, hφ₀_spec, Category.assoc, ← hVf, ← Category.assoc x₀' V.ι, hx₀'V, hx₀_comp, Spec.map_id]
  let φ₀ : A →ₐ[K] K := ⟨φ₀_hom.hom, fun c ↦ congrArg (fun f : CommRingCat.of K ⟶ CommRingCat.of K ↦ f.hom c) hφ₀_comp⟩
  let 𝔪 : Ideal A := RingHom.ker φ₀.toRingHom; have h𝔪_max : 𝔪.IsMaximal := RingHom.ker_isMaximal_of_surjective φ₀.toRingHom fun c ↦ ⟨algebraMap K A c, φ₀.commutes c⟩
  have hres_A : Function.Bijective (algebraMap K (A ⧸ 𝔪)) := by
    let e : (A ⧸ 𝔪) ≃ₐ[K] K := Ideal.quotientKerAlgEquivOfSurjective (f := φ₀) fun c ↦ ⟨algebraMap K A c, φ₀.commutes c⟩
    exact (e.bijective.of_comp_iff' (algebraMap K (A ⧸ 𝔪))).mp (by rw [show (e ∘ algebraMap K (A ⧸ 𝔪)) = id from funext fun c ↦ e.commutes c]; exact Function.bijective_id)
  have hx_eq : (hV.isoSpec.inv ≫ V.ι) ⟨𝔪, h𝔪_max.isPrime⟩ = x := by
    have hpt : Spec.map φ₀_hom (IsLocalRing.closedPoint K) = ⟨𝔪, h𝔪_max.isPrime⟩ := PrimeSpectrum.ext (by
      change Ideal.comap φ₀_hom.hom (IsLocalRing.maximalIdeal K) = RingHom.ker φ₀.toRingHom; rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot])
    rw [← hpt, hφ₀_spec]; change V.ι (hV.isoSpec.inv (hV.isoSpec.hom (x₀' (IsLocalRing.closedPoint K)))) = x
    rw [← Scheme.Hom.comp_apply hV.isoSpec.hom hV.isoSpec.inv, Iso.hom_inv_id]; exact congrArg (fun f : Spec (.of K) ⟶ P₀ ↦ f (IsLocalRing.closedPoint K)) hx₀'V
  let Z₀ : Set (Spec (.of A)) := (hV.isoSpec.inv ≫ V.ι) ⁻¹' bd₀
  have hZ₀_ne_univ : Z₀ ≠ Set.univ := fun heq ↦ by
    have hU₀_ne : (ι₀ ⁻¹' Set.range j).Nonempty := ⟨j₀ (Nonempty.some inferInstance), ⟨_, rfl⟩⟩
    obtain ⟨y, -, hyV, hyU⟩ := PreirreducibleSpace.isPreirreducible_univ (X := P₀) V (ι₀ ⁻¹' Set.range j)
      V.isOpen (j.isOpenEmbedding.isOpen_range.preimage ι₀.continuous) ⟨x, trivial, hxV⟩ ⟨hU₀_ne.some, trivial, hU₀_ne.some_mem⟩
    let yV : (V : Scheme) := ⟨y, hyV⟩; have hyZ : hV.isoSpec.hom yV ∈ Z₀ := by rw [heq]; trivial
    change V.ι (hV.isoSpec.inv (hV.isoSpec.hom yV)) ∈ bd₀ at hyZ; rw [← Scheme.Hom.comp_apply hV.isoSpec.hom hV.isoSpec.inv, Iso.hom_inv_id] at hyZ
    exact (show V.ι ((𝟙 (V : Scheme)) yV) = y from rfl) ▸ hyZ <| hyU
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp (hbd₀_closed.preimage (hV.isoSpec.inv ≫ V.ι).continuous)
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show I ≠ ⊥ from fun h ↦
    hZ₀_ne_univ (show (hV.isoSpec.inv ≫ V.ι) ⁻¹' bd₀ = Set.univ from by rw [hI, h]; exact PrimeSpectrum.zeroLocus_bot))
  have ha_mem : a ∈ 𝔪 := (PrimeSpectrum.mem_zeroLocus _ _).mp
    (by rw [← hI]; change (hV.isoSpec.inv ≫ V.ι) ⟨𝔪, h𝔪_max.isPrime⟩ ∈ bd₀; rw [hx_eq]; exact hx₀_mem) haI
  obtain ⟨ψ, hψ_comap, hψa⟩ := exists_powerSeries_algHom_of_finiteType 𝔪 hres_A ha0 ha_mem
  let h : Spec (.of (PowerSeries K)) ⟶ P₀ := Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hV.isoSpec.inv ≫ V.ι
  have hh_over : h ≫ (P₀ ↘ Spec (.of K)) = Spec.algebraMap K (PowerSeries K) := by
    rw [Category.assoc, Category.assoc, hVf, Iso.inv_hom_id_assoc, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2; ext1 c; exact ψ.commutes c
  let h₀ : Spec (.of (LaurentSeries K)) ⟶ P₀ := Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ h
  have hh₀_range : Set.range (h₀ ≫ ι₀) ⊆ Set.range j := fun _ ⟨z, hz⟩ ↦ by
    have hz_not : h₀ z ∉ bd₀ := fun hzbd ↦ z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
      ((PrimeSpectrum.mem_zeroLocus _ _).mp (show Spec.map (CommRingCat.ofHom ψ.toRingHom) (Spec.algebraMap (PowerSeries K) (LaurentSeries K) z) ∈
        PrimeSpectrum.zeroLocus (I : Set A) from by rw [← hI]; exact hzbd) haI)
      (Ne.isUnit fun h0 ↦ hψa (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (h0.trans (map_zero _).symm))))
    exact hz ▸ (by simpa [bd₀] using fun hzbd ↦ hz_not hzbd)
  let f' : Spec (.of (LaurentSeries K)) ⟶ G' := IsOpenImmersion.lift j (h₀ ≫ ι₀) hh₀_range
  have hf'j : f' ≫ j = h₀ ≫ ι₀ := IsOpenImmersion.lift_fac j (h₀ ≫ ι₀) hh₀_range
  refine ⟨f' ≫ π, ?_, ?_⟩
  · rw [Category.assoc, comp_over π (Spec (.of K)), ← comp_over j (Spec (.of K)), ← Category.assoc f' j, hf'j, Category.assoc,
      show ι₀ ≫ (P ↘ Spec (.of K)) = P₀ ↘ Spec (.of K) from rfl, Category.assoc (Spec.algebraMap (PowerSeries K) (LaurentSeries K)) h,
      hh_over, Spec.algebraMap, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · rintro ⟨g, hg⟩
    let S_val : ValuativeCommSq π := ⟨PowerSeries K, LaurentSeries K, f', g, ⟨by simpa using hg.symm⟩⟩
    have huc : UniversallyClosed π := inferInstance; rw [UniversallyClosed.eq_valuativeCriterion] at huc
    obtain ⟨g', hg'₁, -⟩ := (huc.1 S_val).exists_lift
    have heq_P : g' ≫ j = h ≫ ι₀ := by
      have : IsSeparated (terminal.from P) := by rw [← terminal.hom_ext (P ↘ Spec (.of K) ≫ terminal.from (Spec (.of K))) (terminal.from P)]; infer_instance
      let S_P : ValuativeCommSq (terminal.from P) := ⟨PowerSeries K, LaurentSeries K, f' ≫ j, terminal.from _, ⟨terminal.hom_ext _ _⟩⟩
      have : Subsingleton S_P.commSq.LiftStruct := IsSeparated.valuativeCriterion _ S_P
      exact congrArg CommSq.LiftStruct.l (Subsingleton.elim (α := S_P.commSq.LiftStruct)
        ⟨g' ≫ j, by rw [← Category.assoc, hg'₁], terminal.hom_ext _ _⟩ ⟨h ≫ ι₀, by rw [Category.assoc]; exact hf'j.symm, terminal.hom_ext _ _⟩)
    let z₀ : Spec (.of (PowerSeries K)) := IsLocalRing.closedPoint (PowerSeries K)
    have hz₀_h : h z₀ = x := by
      have hpt : Spec.map (CommRingCat.ofHom ψ.toRingHom) z₀ = ⟨𝔪, h𝔪_max.isPrime⟩ := PrimeSpectrum.ext hψ_comap
      change (hV.isoSpec.inv ≫ V.ι) (Spec.map (CommRingCat.ofHom ψ.toRingHom) z₀) = x; rw [hpt, hx_eq]
    exact hx₀_mem (show ι₀ x ∈ Set.range j from by rw [← hz₀_h, ← Scheme.Hom.comp_apply h ι₀, ← heq_P, Scheme.Hom.comp_apply]; exact ⟨g' z₀, rfl⟩)

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
