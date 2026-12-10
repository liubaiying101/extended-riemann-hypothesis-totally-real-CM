module

public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Algebra.Module.LocalizedModule.Exact
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.RingTheory.LocalProperties.Invertible
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.ExteriorPower.Invertible
import TauCeti.LinearAlgebra.ExteriorPower.Prod.Basic
import TauCeti.RingTheory.Ideal.Height
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension
import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Auslander–Buchsbaum Theorem: Regular Local Rings are UFDs

Proves `uniqueFactorizationMonoid_of_isRegularLocalRing` by strong induction on Krull dimension:
* Dimension `≤ 2`: `TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid`.
* Dimension `> 2`: pick `x ∈ 𝔪 \ 𝔪²`. Localizations of `S = R[1/x]` at primes are regular local
  of strictly smaller dimension, hence UFDs by induction. Every height-one prime `𝔮` of `S` is
  invertible (`Module.Invertible S 𝔮`) and stably free (localizing a finite free resolution of
  `𝔮 ∩ R` over `R`), hence free of rank one via top exterior powers, hence principal. Thus `S`
  is a UFD by Kaplansky's criterion, and Nagata's criterion descends factoriality to `R`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Ideal IsLocalRing Module
open scoped TensorProduct DirectSum

namespace Lib.HilbertModularForms.Geometry.Crystalline

universe u

/-- Top exterior power of a product of finite projective modules over a domain. -/
private def wedgeTensorEquivOfFinrank {S M N : Type*} [CommRing S] [IsDomain S]
    [AddCommGroup M] [Module S M] [Module.Finite S M] [Module.Projective S M]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module.Projective S N]
    {p q n : ℕ} (hp : Module.finrank S M = p) (hq : Module.finrank S N = q) (h : p + q = n) :
    ⋀[S]^p M ⊗[S] ⋀[S]^q N ≃ₗ[S] ⋀[S]^n (M × N) := by
  have hM : ∀ i, p < i → Subsingleton (⋀[S]^i M) := fun _ hi ↦
    exteriorPower.subsingleton_of_finrank_lt (hp ▸ hi)
  have hN : ∀ j, q < j → Subsingleton (⋀[S]^j N) := fun _ hj ↦
    exteriorPower.subsingleton_of_finrank_lt (hq ▸ hj)
  obtain rfl : q = n - p := by omega
  have hpn : p < n + 1 := by omega
  have key : TauCeti.exteriorPower.wedgeTensor S M N p (n - p) n h =
      (TauCeti.exteriorPower.prodEquivTensor S M N n).symm.toLinearMap ∘ₗ
        DirectSum.lof S (Fin (n + 1)) (fun i ↦ ⋀[S]^(i : ℕ) M ⊗[S] ⋀[S]^(n - i) N) ⟨p, hpn⟩ :=
    LinearMap.ext fun t ↦ (TauCeti.exteriorPower.prodEquivTensor_symm_lof n ⟨p, hpn⟩ t).symm
  refine .ofBijective (TauCeti.exteriorPower.wedgeTensor S M N p (n - p) n h) ?_
  rw [key, LinearMap.coe_comp]
  refine (TauCeti.exteriorPower.prodEquivTensor S M N n).symm.bijective.comp
    ⟨DirectSum.of_injective _, fun y ↦ ⟨y ⟨p, hpn⟩, DirectSum.ext fun j ↦ ?_⟩⟩
  by_cases hj : j = ⟨p, hpn⟩
  · subst hj; exact DirectSum.lof_apply S _ _
  · rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hj]
    have hjp : (j : ℕ) ≠ p := fun h' ↦ hj (Fin.ext h')
    rcases lt_or_gt_of_ne hjp with hlt | hgt
    · have hjlt := j.isLt; have := hN (n - j) (by omega); exact Subsingleton.elim _ _
    · have := hM j hgt; exact Subsingleton.elim _ _

/-- A finite module of finite projective dimension over a Noetherian local ring whose localization
is projective is stably free over that localization. -/
private lemma stablyFree_localizedModule_of_hasProjectiveDimensionLE {R : Type u} [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] (W : Submonoid R) :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) k →
      Module.Projective (Localization W) (LocalizedModule W M) →
      ∃ a b : ℕ, Nonempty ((LocalizedModule W M × (Fin a → Localization W)) ≃ₗ[Localization W]
        (Fin b → Localization W)) := by
  intro k
  induction k with
  | zero =>
    intro M _ _ _ hpd _
    have hproj : Module.Projective R M := (_root_.IsProjective.iff_projective M).mpr
      ((CategoryTheory.projective_iff_hasProjectiveDimensionLT_one).mpr hpd)
    have hfree : Module.Free R M := Module.free_of_flat_of_isLocalRing
    obtain ⟨ι, b⟩ := Module.Free.exists_basis R M
    have : Finite ι := Module.Finite.finite_basis b
    obtain ⟨n, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
    let eR : M ≃ₗ[R] (Fin n → R) := b.equivFun.trans (LinearEquiv.piCongrLeft R (fun _ ↦ R) eι)
    let eS : LocalizedModule W M ≃ₗ[Localization W] (Fin n → Localization W) :=
      (IsLocalizedModule.isBaseChange W (Localization W) (LocalizedModule.mkLinearMap W M)).equiv.symm.trans
        ((eR.baseChange R (Localization W) _ _).trans
          (TensorProduct.piScalarRight R (Localization W) (Localization W) (Fin n)))
    let e0 : (LocalizedModule W M × (Fin 0 → Localization W)) ≃ₗ[Localization W] LocalizedModule W M :=
      LinearEquiv.ofBijective (LinearMap.fst _ _ _)
        ⟨fun x y h ↦ Prod.ext h (Subsingleton.elim _ _), fun x ↦ ⟨(x, 0), rfl⟩⟩
    exact ⟨0, n, ⟨e0.trans eS⟩⟩
  | succ k ih =>
    intro M _ _ _ hpd _
    obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker f
    have hKpd : HasProjectiveDimensionLE (ModuleCat.of R K) k :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff k
        (ModuleCat.projective_of_categoryTheory_projective _)).mp hpd
    let S := Localization W; let fS := LocalizedModule.map W f; let iS := LocalizedModule.map W K.subtype
    have hiS : Function.Injective iS := LocalizedModule.map_injective W K.subtype K.injective_subtype
    have hfS : Function.Surjective fS := LocalizedModule.map_surjective W f hf
    have hex : Function.Exact iS fS :=
      LocalizedModule.map_exact W K.subtype f (LinearMap.exact_subtype_ker_map f)
    obtain ⟨s, hs⟩ := Module.projective_lifting_property fS LinearMap.id hfS
    have hfs : ∀ y, fS (s y) = y := LinearMap.congr_fun hs
    let split : LocalizedModule W K × LocalizedModule W M →ₗ[S] LocalizedModule W (Fin n → R) :=
      iS.coprod s
    have hsplit_bij : Function.Bijective split := by
      refine ⟨fun ⟨a₁, c₁⟩ ⟨a₂, c₂⟩ h ↦ ?_, fun x ↦ ?_⟩
      · have hfc : c₁ = c₂ := by
          have := congrArg fS h
          simpa [split, (hex (iS a₁)).mpr ⟨a₁, rfl⟩, (hex (iS a₂)).mpr ⟨a₂, rfl⟩, hfs] using this
        subst hfc
        obtain rfl := hiS (add_right_cancel (by simpa [split] using h : iS a₁ + s c₁ = iS a₂ + s c₁)); rfl
      · obtain ⟨a, ha⟩ := (hex (x - s (fS x))).mp (by simp [hfs])
        exact ⟨(a, fS x), by simp [split, ha]⟩
    let eSplit : LocalizedModule W (Fin n → R) ≃ₗ[S] LocalizedModule W K × LocalizedModule W M :=
      (LinearEquiv.ofBijective split hsplit_bij).symm
    let eFin : LocalizedModule W (Fin n → R) ≃ₗ[S] (Fin n → S) :=
      (IsLocalizedModule.isBaseChange W S (LocalizedModule.mkLinearMap W (Fin n → R))).equiv.symm.trans
        (TensorProduct.piScalarRight R S S (Fin n))
    have : Module.Projective S (LocalizedModule W K × LocalizedModule W M) :=
      Module.Projective.of_equiv (eSplit.symm.trans eFin).symm
    have hprojK : Module.Projective S (LocalizedModule W K) :=
      Module.Projective.of_split (LinearMap.inl S (LocalizedModule W K) (LocalizedModule W M))
        (LinearMap.fst S (LocalizedModule W K) (LocalizedModule W M)) rfl
    obtain ⟨a, b, ⟨eK⟩⟩ := ih K hKpd hprojK
    let eSwap : (LocalizedModule W M × (LocalizedModule W K × (Fin a → S))) ≃ₗ[S]
        ((LocalizedModule W K × LocalizedModule W M) × (Fin a → S)) :=
      (LinearEquiv.prodAssoc S _ _ _).symm.trans
        (LinearEquiv.prodCongr (LinearEquiv.prodComm S _ _) (LinearEquiv.refl S _))
    let eSum : ((Fin n → S) × (Fin a → S)) ≃ₗ[S] (Fin (n + a) → S) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin a) S S).symm.trans
        (LinearEquiv.piCongrLeft S (fun _ ↦ S) finSumFinEquiv)
    exact ⟨b, n + a, ⟨(LinearEquiv.prodCongr (LinearEquiv.refl S _) (LinearEquiv.symm eK)).trans
      (eSwap.trans ((LinearEquiv.prodCongr (eSplit.symm.trans eFin) (LinearEquiv.refl S _)).trans eSum))⟩⟩

/-- Over a domain, a nonzero stably free finite projective ideal of rank one is principal. -/
private lemma isPrincipal_of_stablyFree {S : Type*} [CommRing S] [IsDomain S]
    (q : Ideal S) (hq0 : q ≠ ⊥) [Module.Finite S q] [Module.Projective S q]
    {a b : ℕ} (e : (q × (Fin a → S)) ≃ₗ[S] (Fin b → S)) : q.IsPrincipal := by
  have hq1 : Module.finrank S q = 1 :=
    le_antisymm ((Submodule.finrank_le q).trans (by simp)) (Submodule.one_le_finrank_iff.mpr hq0)
  have hab : 1 + a = b := by
    let K := Localization.AtPrime (⊥ : Ideal S)
    have : IsLocalRing K := IsLocalization.AtPrime.isLocalRing K (⊥ : Ideal S)
    have : Module.Flat S q := inferInstance
    have : Module.Free K (K ⊗[S] q) := Module.free_of_flat_of_isLocalRing
    have hqK : Module.finrank K (K ⊗[S] q) = 1 := by
      have := q.moduleInvertible_of_ne_bot hq0
      rw [← Module.rankAtStalk_eq_finrank_tensorProduct (M := q) ⟨⊥, Ideal.isPrime_bot⟩,
        Module.Invertible.rankAtStalk_eq_one]
    let eK : ((K ⊗[S] q) × (Fin a → K)) ≃ₗ[K] (Fin b → K) :=
      ((LinearEquiv.prodCongr (LinearEquiv.refl K _)
        (TensorProduct.piScalarRight S K K (Fin a)).symm).trans
        (TensorProduct.prodRight S K K q (Fin a → S)).symm).trans
        ((e.baseChange S K _ _).trans (TensorProduct.piScalarRight S K K (Fin b)))
    have h := LinearEquiv.finrank_eq eK
    rwa [Module.finrank_prod, hqK, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
  subst hab
  let eqS : q ≃ₗ[S] S := (TensorProduct.rid S q).symm.trans
    ((TensorProduct.congr (exteriorPower.oneEquiv S q).symm
      (Pi.basisFun S (Fin a)).exteriorPowerTopEquiv.symm).trans
      ((wedgeTensorEquivOfFinrank hq1 (Module.finrank_fin_fun S) rfl).trans
        ((LinearEquiv.exteriorPower e (1 + a)).trans
          (Pi.basisFun S (Fin (1 + a))).exteriorPowerTopEquiv)))
  refine ⟨(eqS.symm 1 : S), le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (eqS.symm 1).2)⟩
  intro x hx
  have h1 : (⟨x, hx⟩ : q) = eqS ⟨x, hx⟩ • eqS.symm 1 := by apply eqS.injective; simp
  rw [Ideal.mem_span_singleton']
  exact ⟨eqS ⟨x, hx⟩, (congrArg Subtype.val h1).symm⟩

/-- Nagata's criterion for a prime element `x` in a Noetherian local domain: if `R[1/x]` is a
UFD, then `R` is a UFD. -/
private lemma ufd_of_ufd_away_prime {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] {x : R} (hxm : x ∈ maximalIdeal R) (hx : Prime x)
    (hS : UniqueFactorizationMonoid (Localization.Away x)) : UniqueFactorizationMonoid R := by
  let S := Localization.Away x
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx.ne_zero))
  have hinj : Function.Injective (algebraMap R S) :=
    IsLocalization.injective S (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx.ne_zero))
  refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun p hp0 hp ↦ ?_
  by_cases hxp : x ∈ p
  · exact ⟨x, hxp, hx⟩
  have hdisj : Disjoint ((Submonoid.powers x : Submonoid R) : Set R) (p : Set R) := by
    rw [Set.disjoint_left]; rintro _ ⟨k, rfl⟩ hk; exact hxp (hp.mem_of_pow_mem k hk)
  let P := p.map (algebraMap R S)
  have hPprime : P.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers x) S p hp hdisj
  have hP0 : P ≠ ⊥ := by
    obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
    exact fun hbot ↦ ha0 (hinj (by simpa [P, hbot] using Ideal.mem_map_of_mem (algebraMap R S) ha))
  obtain ⟨q, hqP, hq⟩ := UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp hS P hP0 hPprime
  have hqP' : q ∈ p.localized' S (.powers x) (Algebra.linearMap R S) := by
    change q ∈ P at hqP; rwa [Submodule.localized'_eq_span]
  obtain ⟨a, ha, s, hqs⟩ := (Submodule.mem_localized' S (.powers x) _ p q).mp hqP'
  have haS : Prime (algebraMap R S a) := by
    have hunit : IsUnit (algebraMap R S (s : R)) := IsLocalization.map_units S s
    have hmk := IsLocalizedModule.mk'_cancel' (Algebra.linearMap R S) a s
    rw [Submonoid.smul_def, ← algebraMap_smul S, smul_eq_mul, hqs] at hmk
    exact (hmk ▸ (associated_unit_mul_left q _ hunit).symm).prime hq
  have ha0 : a ≠ 0 := fun h ↦ haS.ne_zero (by simp [h])
  have hinf : ∃ m : ℕ, ¬ (x ^ m ∣ a) := by
    by_contra! h
    have hbot : (⨅ m : ℕ, (Ideal.span {x}) ^ m) = ⊥ :=
      Ideal.iInf_pow_eq_bot_of_isLocalRing _ fun htop ↦
        (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ (span_singleton_le_iff_mem _).mpr hxm))
    exact ha0 (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_iInf.mpr fun m ↦ by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact h m))
  classical
  have hm0 : 0 < Nat.find hinf := Nat.pos_of_ne_zero fun h ↦ Nat.find_spec hinf (by simp [h])
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0.ne'
  have hdiv : x ^ k ∣ a := by by_contra h; have := Nat.find_min' hinf h; omega
  obtain ⟨w, rfl⟩ := hdiv
  have hxw : ¬ (x ∣ w) := fun ⟨t, ht⟩ ↦
    Nat.find_spec hinf ⟨t, by rw [hk, pow_succ', mul_assoc, ht]; ring⟩
  have hwp : w ∈ p := (hp.mem_or_mem ha).resolve_left fun hmem ↦ hxp (hp.mem_of_pow_mem k hmem)
  have hwS : Prime (algebraMap R S w) := (associated_unit_mul_left _ _
    (IsLocalization.map_units S (⟨x ^ k, ⟨k, rfl⟩⟩ : Submonoid.powers x))).prime (by simpa using haS)
  have hcancel : ∀ (j : ℕ) (u b : R), x ^ j * u = w * b → w ∣ u := by
    intro j; induction j with
    | zero => intro u b h; exact ⟨b, by simpa using h⟩
    | succ j ih =>
      intro u b h
      obtain ⟨b', rfl⟩ := (hx.dvd_or_dvd ⟨x ^ j * u, by rw [← h, pow_succ']; ring⟩).resolve_left hxw
      exact ih u b' (mul_left_cancel₀ hx.ne_zero (by linear_combination h))
  have hdvd : ∀ t, algebraMap R S w ∣ algebraMap R S t → w ∣ t := by
    rintro t ⟨z, hz⟩
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (.powers x) z
    obtain ⟨j, hj⟩ := s.2
    refine hcancel j t b (hinj ?_)
    have hz' := congrArg (· * algebraMap R S (s : R)) hz
    rw [mul_assoc, IsLocalization.mk'_spec S b s] at hz'
    simpa [hj, map_mul, mul_comm] using hz'
  refine ⟨w, hwp, fun h ↦ ha0 (by simp [h]), fun h ↦ hwS.not_isUnit (h.map _), fun u v huv ↦ ?_⟩
  rcases hwS.dvd_or_dvd (by rw [← map_mul (algebraMap R S)]; exact map_dvd (algebraMap R S) huv) with h | h
  · exact .inl (hdvd u h)
  · exact .inr (hdvd v h)

/-- **Auslander–Buchsbaum Theorem**: Every regular local ring is a unique factorization domain. -/
private theorem ufd_of_spanFinrank_le :
    ∀ (n : ℕ) (R : Type u) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank ≤ n → UniqueFactorizationMonoid R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R _ _ hdim
    by_cases h2 : (maximalIdeal R).spanFinrank ≤ 2
    · exact TauCeti.IsRegularLocalRing.uniqueFactorizationMonoid
        (by rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal]; exact_mod_cast h2)
    have hnotField : ¬ IsField R := fun hF ↦ h2 (by
      have h0 := ringKrullDim_eq_zero_of_isField hF
      rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal] at h0
      exact le_of_eq_of_le (by exact_mod_cast h0) (by decide))
    obtain ⟨x, hxm, hx2⟩ := IsConcreteLE.exists_of_lt ((maximalIdeal_sq_lt_maximalIdeal R).mpr hnotField)
    have hx0 : x ≠ 0 := fun h ↦ hx2 (h ▸ zero_mem _)
    have hxprime : Prime x := (Ideal.span_singleton_prime hx0).mp
      (TauCeti.IsRegularLocalRing.span_singleton_isPrime_of_notMem_sq hxm hx2)
    let S := Localization.Away x
    have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx0))
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing (.powers x) S inferInstance
    have hSloc_ufd : ∀ (m : Ideal S) [m.IsPrime], UniqueFactorizationMonoid (Localization.AtPrime m) := by
      intro m hm
      let p := m.comap (algebraMap R S)
      have hp : p.IsPrime := hm.comap (algebraMap R S)
      have hxp : x ∉ p := fun hxmem ↦ hm.ne_top
        (Ideal.eq_top_of_isUnit_mem m hxmem (IsLocalization.map_units S ⟨x, Submonoid.mem_powers x⟩))
      have hplt : p < maximalIdeal R := lt_of_le_of_ne (le_maximalIdeal hp.ne_top) (fun h ↦ hxp (h ▸ hxm))
      have hlt_height : p.height < (maximalIdeal R).height :=
        (ENat.add_one_le_iff (ne_top_of_le_ne_top Ideal.height_ne_top_of_isPrime
          (Ideal.height_mono hplt.le))).mp (Ideal.height_add_one_le_of_lt_of_isPrime hplt)
      have : IsRegularRing R := TauCeti.isRegularRing_of_isRegularLocalRing
      have : IsRegularLocalRing (Localization.AtPrime p) := IsRegularRing.isRegularLocalRing_localization p
      have hdim_p : (maximalIdeal (Localization.AtPrime p)).spanFinrank < n := by
        have h1 := IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p)
        have h2' := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
        rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal] at h1 h2'
        have hlt_coe : ((maximalIdeal (Localization.AtPrime p)).spanFinrank : ℕ∞) <
            ((maximalIdeal R).spanFinrank : ℕ∞) := by
          have := WithBot.coe_lt_coe.mpr hlt_height; rw [← h1, h2'] at this; exact_mod_cast this
        exact lt_of_lt_of_le (Nat.cast_lt.mp hlt_coe) hdim
      have hUFD_p := ih _ hdim_p (Localization.AtPrime p) le_rfl
      have := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (.powers x)
        (Localization.AtPrime m) m
      exact (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
        (Localization.AtPrime m)).toMulEquiv.uniqueFactorizationMonoid hUFD_p
    have hS_ufd : UniqueFactorizationMonoid S := by
      refine UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mpr fun q₀ hq₀0 _ ↦ ?_
      obtain ⟨q, hqq₀, hq, hq1⟩ := Ideal.exists_le_isPrime_height_eq_one q₀
        (Ideal.height_eq_zero_iff_eq_bot.not.mpr hq₀0)
      have hq_inv : Module.Invertible S q := by
        refine Module.Invertible.of_localized_maximal fun m _ ↦ ?_
        let Sm := Localization.AtPrime m
        have : IsDomain Sm := IsLocalization.isDomain_of_le_nonZeroDivisors Sm m.primeCompl_le_nonZeroDivisors
        have : UniqueFactorizationMonoid Sm := hSloc_ufd m
        let qm := q.localized' Sm m.primeCompl (Algebra.linearMap S Sm)
        have hqm_eq : (qm : Submodule Sm Sm) = q.map (algebraMap S Sm) := by
          dsimp only [qm]; rw [Submodule.localized'_eq_span]; rfl
        have hqm_iso : LocalizedModule.AtPrime m q ≃ₗ[Sm] qm :=
          (IsLocalizedModule.linearEquiv m.primeCompl (LocalizedModule.mkLinearMap _ q)
            (q.toLocalized' Sm m.primeCompl (Algebra.linearMap S Sm))).restrictScalars Sm
        have hqm_S : Nonempty (qm ≃ₗ[Sm] Sm) := by
          by_cases hle : q ≤ m
          · have hdisj : Disjoint (m.primeCompl : Set S) (q : Set S) :=
              Set.disjoint_left.mpr fun z hzm hzq ↦ hzm (hle hzq)
            have : (q.map (algebraMap S Sm)).IsPrime :=
              IsLocalization.isPrime_of_isPrime_disjoint m.primeCompl Sm q hq hdisj
            have hht : (q.map (algebraMap S Sm)).height = 1 :=
              (IsLocalization.height_map_of_disjoint m.primeCompl q hdisj).trans hq1
            obtain ⟨ϖ, hϖp, hϖ⟩ := (UniqueFactorizationMonoid.iff_exists_prime_mem_of_isPrime.mp
              inferInstance) (q.map (algebraMap S Sm)) (Ideal.ne_bot_of_height_eq_one hht) inferInstance
            have htop : (qm : Submodule Sm Sm) = Ideal.span {ϖ} :=
              hqm_eq.trans (Ideal.eq_span_singleton_of_height_eq_one hht hϖp hϖ)
            let g : Sm →ₗ[Sm] qm := LinearMap.codRestrict qm (LinearMap.toSpanSingleton Sm Sm ϖ)
              fun r ↦ htop ▸ Ideal.mem_span_singleton'.mpr ⟨r, rfl⟩
            refine ⟨(LinearEquiv.ofBijective g ⟨fun r₁ r₂ h ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩).symm⟩
            · exact mul_right_cancel₀ hϖ.ne_zero (by simpa [g] using congrArg Subtype.val h)
            · obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (htop ▸ hy)
              exact ⟨r, Subtype.ext (by simp [g, hr])⟩
          · have htop : qm = ⊤ := by
              rw [eq_top_iff]; intro y _
              obtain ⟨z, hzq, hzm⟩ := IsConcreteLE.not_le_iff_exists.mp hle
              have hunit := IsLocalization.map_units Sm (⟨z, hzm⟩ : m.primeCompl)
              have h1 : (1 : Sm) ∈ qm := by
                rw [← Units.inv_mul hunit.unit, ← smul_eq_mul]
                exact qm.smul_mem _ (hqm_eq ▸ Ideal.mem_map_of_mem _ hzq)
              simpa using qm.smul_mem y h1
            exact ⟨LinearEquiv.ofTop qm htop⟩
        obtain ⟨e⟩ := hqm_S
        exact Module.Invertible.congr (hqm_iso.trans e).symm
      let p := q.comap (algebraMap R S)
      have hpd : HasProjectiveDimensionLE (ModuleCat.of R p) (maximalIdeal R).spanFinrank :=
        TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE_of_finite
          (_root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)).ge (ModuleCat.of R p)
      have hp_loc : p.localized' S (.powers x) (Algebra.linearMap R S) = q := by
        rw [Submodule.localized'_eq_span]; exact IsLocalization.map_under (.powers x) S q
      have hq_iso_loc : LocalizedModule (.powers x) p ≃ₗ[S] q :=
        ((IsLocalizedModule.linearEquiv (.powers x) (LocalizedModule.mkLinearMap _ p)
          (p.toLocalized' S (.powers x) (Algebra.linearMap R S))).restrictScalars S).trans
          (LinearEquiv.ofEq _ _ hp_loc)
      have hproj_loc : Module.Projective S (LocalizedModule (.powers x) p) :=
        Module.Projective.of_equiv hq_iso_loc.symm
      obtain ⟨a, b, ⟨eStab⟩⟩ := stablyFree_localizedModule_of_hasProjectiveDimensionLE (.powers x)
        (maximalIdeal R).spanFinrank p hpd hproj_loc
      obtain ⟨f, hf⟩ := isPrincipal_of_stablyFree q (Ideal.ne_bot_of_height_eq_one hq1)
        ((LinearEquiv.prodCongr hq_iso_loc.symm (LinearEquiv.refl S _)).trans eStab)
      have hf' : q = Ideal.span {f} := hf
      have hf0 : f ≠ 0 := fun h ↦ Ideal.ne_bot_of_height_eq_one hq1 (by simp [hf', h])
      exact ⟨f, hqq₀ (hf' ▸ Ideal.mem_span_singleton_self f),
        (Ideal.span_singleton_prime hf0).mp (by rwa [← hf'])⟩
    exact ufd_of_ufd_away_prime hxm hxprime hS_ufd

/-- **Auslander–Buchsbaum Theorem**: Every regular local ring is a unique factorization domain. -/
theorem uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type u) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  ufd_of_spanFinrank_le (maximalIdeal R).spanFinrank R le_rfl

end Lib.HilbertModularForms.Geometry.Crystalline
