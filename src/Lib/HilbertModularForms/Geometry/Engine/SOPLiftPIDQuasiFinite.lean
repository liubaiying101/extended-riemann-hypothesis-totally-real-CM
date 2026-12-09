module

public import Mathlib.RingTheory.QuasiFinite.Basic
import Lib.HilbertModularForms.Geometry.Engine.SOPAlgIndepField
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Lifting Mod-`π` Systems of Parameters to Quasi-Finite Polynomial Subalgebras over a PID

1. `injective_mvPolynomial_of_mod_prime`: over a PID `R` and a domain `S` with `FaithfulSMul R S`,
   any tuple `y : Fin n → S` whose reduction modulo a prime `π : R` is algebraically independent
   over `R ⧸ (π)` is algebraically independent over `R`.
2. `exists_mvPolynomial_quasiFiniteAt_of_pid`: for a finite-type domain `S` over a PID `R` and a
   maximal ideal `m` of `S` lying over a nonzero prime of `R`, produces an injective polynomial
   subalgebra `R[X_1, …, X_n] ↪ S` over which `S` is `Algebra.QuasiFiniteAt` at `m`.
-/

@[expose] public section

noncomputable section

namespace Lib.HilbertModularForms.Geometry.Engine

universe u

/-- **Mod-`π` algebraic independence lifts to a PID**: if `R` is a PID, `S` is a domain with
`FaithfulSMul R S`, `π : R` is prime, and `y : Fin n → S` reduces modulo `π S` to an algebraically
independent family over `R ⧸ (π)`, then `MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] S`
is injective. -/
theorem injective_mvPolynomial_of_mod_prime {R S : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    {π : R} (hπ : Prime π) {n : ℕ} (y : Fin n → S)
    (hmod : Function.Injective
      (MvPolynomial.eval₂Hom
        (Ideal.Quotient.lift (Ideal.span {π})
          ((Ideal.Quotient.mk (Ideal.span {algebraMap R S π})).comp (algebraMap R S))
          (fun a ha ↦ by
            rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
            obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
            rw [map_mul]
            exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
        (fun i ↦ Ideal.Quotient.mk (Ideal.span {algebraMap R S π}) (y i)) :
        MvPolynomial (Fin n) (R ⧸ Ideal.span {π}) →+* S ⧸ Ideal.span {algebraMap R S π})) :
    Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] S) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  have hclaim : ∀ (k : ℕ) (q : MvPolynomial (Fin n) R), q ≠ 0 →
      MvPolynomial.aeval y q = 0 →
      (∃ s, q.coeff s ≠ 0 ∧ ¬ π ^ (k + 1) ∣ q.coeff s) → False := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro q hq0 hqy ⟨s, hqs0, hqs_ndvd⟩
      by_cases hdvd : ∀ t, π ∣ q.coeff t
      · choose c hc using hdvd
        let q' : MvPolynomial (Fin n) R :=
          ∑ t ∈ q.support, MvPolynomial.monomial t (c t)
        have hq_eq : q = MvPolynomial.C π * q' := by
          ext t
          rw [MvPolynomial.coeff_C_mul]
          simp only [q', MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
            Finset.sum_ite_eq', MvPolynomial.mem_support_iff, ne_eq]
          split_ifs with ht
          · exact hc t
          · rw [MvPolynomial.notMem_support_iff.mp ht, mul_zero]
        have hq'0 : q' ≠ 0 := fun h0 ↦ hq0 (by rw [hq_eq, h0, mul_zero])
        have hπS : algebraMap R S π ≠ 0 := fun h0 ↦
          hπ.ne_zero (FaithfulSMul.algebraMap_injective R S (by simpa using h0))
        have hq'y : MvPolynomial.aeval y q' = 0 := by
          have hmul : algebraMap R S π * MvPolynomial.aeval y q' = 0 := by
            simpa [hq_eq, map_mul, MvPolynomial.aeval_C] using hqy
          exact (mul_eq_zero.mp hmul).resolve_left hπS
        have hq's0 : q'.coeff s ≠ 0 := fun h0 ↦
          hqs0 (by rw [hq_eq, MvPolynomial.coeff_C_mul, h0, mul_zero])
        cases k with
        | zero => exact hqs_ndvd (by simpa using ⟨c s, hc s⟩)
        | succ m =>
          refine ih m (Nat.lt_succ_self m) q' hq'0 hq'y ⟨s, hq's0, fun hdvd_m ↦ hqs_ndvd ?_⟩
          rw [hq_eq, MvPolynomial.coeff_C_mul, pow_succ']
          exact mul_dvd_mul_left π hdvd_m
      · push Not at hdvd
        obtain ⟨t, ht⟩ := hdvd
        let qR := Ideal.Quotient.mk (Ideal.span {π})
        let qS := Ideal.Quotient.mk (Ideal.span {algebraMap R S π})
        let q_bar : MvPolynomial (Fin n) (R ⧸ Ideal.span {π}) := MvPolynomial.map qR q
        have hq_bar0 : q_bar ≠ 0 := by
          intro h0
          have hcoeff : q_bar.coeff t = 0 := by simp [h0]
          rw [MvPolynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem,
            Ideal.mem_span_singleton] at hcoeff
          exact ht hcoeff
        have hlift : ∀ a ∈ Ideal.span {π}, (qS.comp (algebraMap R S)) a = 0 := by
          intro a ha
          rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
          obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
          rw [map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        have heval : MvPolynomial.eval₂Hom
            (Ideal.Quotient.lift (Ideal.span {π}) (qS.comp (algebraMap R S)) hlift)
            (fun i ↦ qS (y i)) q_bar = 0 := by
          change MvPolynomial.eval₂ _ (fun i ↦ qS (y i)) (MvPolynomial.map qR q) = 0
          rw [MvPolynomial.eval₂_map]
          have hcomp :
              (Ideal.Quotient.lift (Ideal.span {π}) (qS.comp (algebraMap R S)) hlift).comp qR =
              qS.comp (algebraMap R S) := by
            ext x; rfl
          rw [hcomp]
          have heq : MvPolynomial.eval₂ (qS.comp (algebraMap R S)) (fun i ↦ qS (y i)) q =
              qS (MvPolynomial.aeval y q) := by
            rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]
          rw [heq, hqy, map_zero]
        exact hq_bar0 (hmod (heval.trans (map_zero _).symm))
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hp0
  have hps0 : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  obtain ⟨k, a, ha, hpa⟩ := WfDvdMonoid.max_power_factor' hps0 hπ.not_isUnit
  refine hclaim k p hp0 hp ⟨s, hps0, fun hdvd ↦ ha ?_⟩
  rw [hpa, pow_succ] at hdvd
  exact (mul_dvd_mul_iff_left (pow_ne_zero k hπ.ne_zero)).mp hdvd

/-- **Quasi-finite polynomial subalgebra at a special-fibre maximal ideal**: for a finite-type
domain `S` over a PID `R` (`FaithfulSMul R S`) and a maximal ideal `m` of `S` with
`m.comap (algebraMap R S) ≠ ⊥`, there exist `n` and `y : Fin n → S` such that
`MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] S` is injective and `S` is
`Algebra.QuasiFiniteAt` `m` over `MvPolynomial (Fin n) R`. -/
theorem exists_mvPolynomial_quasiFiniteAt_of_pid {R S : Type u} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Algebra.FiniteType R S] (m : Ideal S) [m.IsMaximal]
    (hp : m.comap (algebraMap R S) ≠ ⊥) :
    ∃ (n : ℕ) (y : Fin n → S),
      Function.Injective (MvPolynomial.aeval y : MvPolynomial (Fin n) R →ₐ[R] S) ∧
      letI : Algebra (MvPolynomial (Fin n) R) S := (MvPolynomial.aeval y).toRingHom.toAlgebra
      Algebra.QuasiFiniteAt (MvPolynomial (Fin n) R) m := by
  let p : Ideal R := m.comap (algebraMap R S)
  have hp_prime : p.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
  have hp_max : p.IsMaximal := IsPrime.to_maximal_ideal hp
  let π : R := Submodule.IsPrincipal.generator p
  have hπ_span : Ideal.span {π} = p := Ideal.span_singleton_generator p
  have hπ : Prime π := Submodule.IsPrincipal.prime_generator_of_isPrime p hp
  have : (Ideal.span {π}).IsMaximal := hπ_span ▸ hp_max
  let k := R ⧸ Ideal.span {π}
  let T := S ⧸ Ideal.span {algebraMap R S π}
  let : Field k := Ideal.Quotient.field (Ideal.span {π})
  let qR : R →+* k := Ideal.Quotient.mk (Ideal.span {π})
  let qS : S →+* T := Ideal.Quotient.mk (Ideal.span {algebraMap R S π})
  let f₀ : k →+* T := Ideal.Quotient.lift (Ideal.span {π}) (qS.comp (algebraMap R S))
    (fun a ha ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  let : Algebra k T := f₀.toAlgebra
  have : IsScalarTower R k T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R T :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ R (Ideal.span {algebraMap R S π}))
      Ideal.Quotient.mk_surjective
  have : Algebra.FiniteType k T := Algebra.FiniteType.of_restrictScalars_finiteType R k T
  have : IsNoetherianRing T := Algebra.FiniteType.isNoetherianRing k T
  have hker_le : Ideal.span {algebraMap R S π} ≤ m := by
    rw [Ideal.span_singleton_le_iff_mem]
    change π ∈ p
    rw [← hπ_span]
    exact Ideal.subset_span rfl
  let mT : Ideal T := m.map qS
  have hmT_comap : mT.comap qS = m := by
    dsimp only [mT, qS]
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
    exact sup_eq_left.mpr hker_le
  have hmT_max : mT.IsMaximal := by
    refine ⟨⟨fun htop ↦ ‹m.IsMaximal›.ne_top (by rw [← hmT_comap, htop, Ideal.comap_top]),
      fun J hJT ↦ ?_⟩⟩
    have hm_lt : m < J.comap qS := by
      refine lt_of_le_of_ne (hmT_comap ▸ Ideal.comap_mono hJT.le) fun heq ↦ hJT.ne ?_
      rw [← Ideal.map_comap_of_surjective qS Ideal.Quotient.mk_surjective J, ← heq]
    have hJtop : J.comap qS = ⊤ := ‹m.IsMaximal›.out.2 _ hm_lt
    rw [← Ideal.map_comap_of_surjective qS Ideal.Quotient.mk_surjective J, hJtop, Ideal.map_top]
  obtain ⟨n, y_bar, hy_bar, hn, hmin⟩ := exists_sop_lift_mem mT
  choose y hy_eq using fun i ↦ Ideal.Quotient.mk_surjective (y_bar i)
  have hmod : Function.Injective
      (MvPolynomial.eval₂Hom f₀ (fun i ↦ qS (y i)) : MvPolynomial (Fin n) k →+* T) := by
    have hinj := algIndep_of_sop_field (k := k) (T := T) mT y_bar hy_bar hn hmin
    have hfun : (fun i ↦ qS (y i)) = y_bar := funext hy_eq
    rw [hfun]
    exact hinj
  have h_inj := injective_mvPolynomial_of_mod_prime hπ y hmod
  refine ⟨n, y, h_inj, ?_⟩
  let A := MvPolynomial (Fin n) R
  let : Algebra A S := (MvPolynomial.aeval y).toRingHom.toAlgebra
  have : IsScalarTower R A S :=
    IsScalarTower.of_algebraMap_eq' (MvPolynomial.aeval y).comp_algebraMap.symm
  have : Algebra.FiniteType A S := Algebra.FiniteType.of_restrictScalars_finiteType R A S
  refine Algebra.QuasiFiniteAt.of_isOpen_singleton_fiber ⟨m, inferInstance⟩ ?_
  let J : Ideal T := Ideal.span (Set.range y_bar)
  let F : Finset (Ideal T) :=
    (Ideal.finite_minimalPrimes_of_isNoetherianRing T J).toFinset.erase mT
  have hF_nle : ∀ P' ∈ F, ∃ a ∈ P', a ∉ mT := by
    intro P' hP'
    rw [Finset.mem_erase, Set.Finite.mem_toFinset] at hP'
    by_contra! hle
    exact hP'.1 (hmin.2 ⟨hP'.2.isPrime, hP'.2.le⟩ hle |>.antisymm hle).symm
  choose a ha_mem ha_nmem using fun P' : F ↦ hF_nle P'.1 P'.2
  let f : T := ∏ P' : F, a P'
  have hf_nmem : f ∉ mT := by
    refine Submonoid.prod_mem mT.primeCompl fun P' _ ↦ ha_nmem P'
  have hf_mem : ∀ P' ∈ J.minimalPrimes, P' ≠ mT → f ∈ P' := by
    intro P' hP' hne
    have hmem : P' ∈ F := Finset.mem_erase.mpr
      ⟨hne, (Ideal.finite_minimalPrimes_of_isNoetherianRing T J).mem_toFinset.mpr hP'⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun P' : F ↦ a P') (Finset.mem_univ ⟨P', hmem⟩)
    dsimp only [f]
    rw [hc]
    exact P'.mul_mem_right c (ha_mem ⟨P', hmem⟩)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective f
  have hs_nmem : s ∉ m := fun hsm ↦ hf_nmem (hs ▸ Ideal.mem_map_of_mem qS hsm)
  let qA := (⟨m, inferInstance⟩ : PrimeSpectrum S).comap (algebraMap A S)
  have hset : Subtype.val ⁻¹' (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum S)) =
      ({⟨⟨m, inferInstance⟩, rfl⟩} : Set (PrimeSpectrum.comap (algebraMap A S) ⁻¹' {qA})) := by
    ext ⟨Q, hQ⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff, PrimeSpectrum.ext_iff]
    constructor
    · intro hsQ
      have hQ_comapA : Q.asIdeal.comap (algebraMap A S) = m.comap (algebraMap A S) :=
        congrArg PrimeSpectrum.asIdeal hQ
      have hQ_comapR : Q.asIdeal.comap (algebraMap R S) = p := by
        rw [IsScalarTower.algebraMap_eq R A S, ← Ideal.comap_comap, hQ_comapA,
          Ideal.comap_comap, ← IsScalarTower.algebraMap_eq R A S]
      have hker_Q : Ideal.span {algebraMap R S π} ≤ Q.asIdeal := by
        rw [Ideal.span_singleton_le_iff_mem]
        change π ∈ Q.asIdeal.comap (algebraMap R S)
        rw [hQ_comapR, ← hπ_span]
        exact Ideal.subset_span rfl
      let QT : Ideal T := Q.asIdeal.map qS
      have hQT_prime : QT.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hker_Q
      have hQT_comap : QT.comap qS = Q.asIdeal := by
        dsimp only [QT, qS]
        rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
        exact sup_eq_left.mpr hker_Q
      have hJ_le : J ≤ QT := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        have hy_m : y i ∈ m := by
          rw [← hmT_comap, Ideal.mem_comap]
          rw [hy_eq i]
          exact hy_bar i
        have hy_Q : y i ∈ Q.asIdeal := by
          have hXi : MvPolynomial.X i ∈ m.comap (algebraMap A S) := by
            simpa [RingHom.algebraMap_toAlgebra] using hy_m
          rw [← hQ_comapA] at hXi
          simpa [RingHom.algebraMap_toAlgebra] using hXi
        rw [← hy_eq i]
        exact Ideal.mem_map_of_mem qS hy_Q
      have hf_nQT : f ∉ QT := fun hfQ ↦ hsQ (by
        rw [← hQT_comap, Ideal.mem_comap]
        exact hs.symm ▸ hfQ)
      obtain ⟨P', hP'min, hP'le⟩ := Ideal.exists_minimalPrimes_le hJ_le
      have hP'_eq : P' = mT := by
        by_contra hne
        exact hf_nQT (hP'le (hf_mem P' hP'min hne))
      have hmT_le_QT : mT ≤ QT := hP'_eq ▸ hP'le
      have hmT_eq_QT : mT = QT := hmT_max.eq_of_le hQT_prime.ne_top hmT_le_QT
      have hmeq : m = Q.asIdeal := by
        rw [← hmT_comap, ← hQT_comap, hmT_eq_QT]
      exact hmeq.symm
    · rintro hQeq
      have : Q.asIdeal = m := hQeq
      simpa [this] using hs_nmem
  rw [← hset]
  exact (PrimeSpectrum.basicOpen s).isOpen.preimage continuous_subtypeVal

end Lib.HilbertModularForms.Geometry.Engine
