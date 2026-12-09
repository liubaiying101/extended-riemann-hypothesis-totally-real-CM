module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.AdicCompletion.MvPowerSeries
import TauCeti.RingTheory.AdicCompletion.Surjective
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic
import TauCeti.RingTheory.MvPowerSeries.Order

/-!
# Formal Completion of a Smooth Local Ring (`NewtonSlopeFormalAux`)

Auxiliary module for `NewtonSlopeFormal`: proves `exists_smoothCompletion_algEquiv`, showing
that for a smooth `K`-algebra `R_U` with a `K`-point `ε_U : R_U →ₐ[K] K`, the maximal-ideal
adic completion of `(R_U)_{ker ε_U}` is `K`-algebra isomorphic to `MvPowerSeries (Fin g) K`,
compatibly with `constantCoeff` and `liftMaximalAlgHom ε_U`.
-/

public section
noncomputable section

open IsLocalRing
open scoped Classical
attribute [local instance] RingHom.ker_isPrime

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section Helpers

private lemma pow_sub_pow_mem_ideal {R : Type*} [CommRing R] {N : Ideal R} {a b : R}
    (ha : a ∈ N) (hb : b ∈ N) (hab : a - b ∈ N ^ 2) : ∀ e : ℕ, a ^ e - b ^ e ∈ N ^ (e + 1)
  | 0 => by simp
  | e + 1 => by
    rw [pow_succ a e, pow_succ b e, show a ^ e * a - b ^ e * b = (a ^ e - b ^ e) * a + b ^ e * (a - b) by ring]
    exact Ideal.add_mem _ (pow_succ N (e + 1) ▸ Ideal.mul_mem_mul (pow_sub_pow_mem_ideal ha hb hab e) ha)
      (by rw [show e + 1 + 1 = e + 2 by omega, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow hb e) hab)

private lemma finset_prod_mem_pow {R κ : Type*} [CommRing R] {N : Ideal R} (f : κ → R)
    (e : κ → ℕ) (s : Finset κ) (hf : ∀ k ∈ s, f k ∈ N) : ∏ k ∈ s, f k ^ e k ∈ N ^ (∑ k ∈ s, e k) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hf k (Finset.mem_insert_self _ _)) _) (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma finset_prod_pow_sub_mem {R κ : Type*} [CommRing R] {N : Ideal R}
    {a b : κ → R} (ha : ∀ j, a j ∈ N) (hb : ∀ j, b j ∈ N) (hab : ∀ j, a j - b j ∈ N ^ 2)
    (s : Finset κ) (e : κ → ℕ) : ∏ j ∈ s, a j ^ e j - ∏ j ∈ s, b j ^ e j ∈ N ^ (∑ j ∈ s, e j + 1) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj,
      show a j ^ e j * ∏ k ∈ s, a k ^ e k - b j ^ e j * ∏ k ∈ s, b k ^ e k =
        (a j ^ e j - b j ^ e j) * ∏ k ∈ s, a k ^ e k + b j ^ e j * (∏ k ∈ s, a k ^ e k - ∏ k ∈ s, b k ^ e k) by ring]
    exact Ideal.add_mem _ (by rw [show e j + ∑ k ∈ s, e k + 1 = (e j + 1) + ∑ k ∈ s, e k by omega, pow_add]; exact Ideal.mul_mem_mul (pow_sub_pow_mem_ideal (ha j) (hb j) (hab j) (e j)) (finset_prod_mem_pow a e s fun k _ ↦ ha k))
      (by rw [show e j + ∑ k ∈ s, e k + 1 = e j + (∑ k ∈ s, e k + 1) by omega, pow_add]; exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb j) _) ih)

private lemma injective_of_surj_of_finrank_le {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K V] (f : V →ₗ[K] W)
    (hsurj : Function.Surjective f) (hle : Module.finrank K V ≤ Module.finrank K W) : Function.Bijective f := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp ?_), hsurj⟩
  have h1 := LinearMap.finrank_range_add_finrank_ker f; rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at h1; omega

private lemma finite_mvPolynomial_quotient {K : Type*} [Field K] (g n : ℕ) :
    Module.Finite K (MvPolynomial (Fin g) K ⧸ MvPolynomial.idealOfVars (Fin g) K ^ n) := by
  let I := MvPolynomial.idealOfVars (Fin g) K
  let D : Finset (Fin g →₀ ℕ) := (Fintype.piFinset fun _ : Fin g ↦ Finset.range n).image Finsupp.equivFunOnFinite.symm
  have hD : ∀ d : Fin g →₀ ℕ, d.degree < n → d ∈ D := fun d hd ↦ Finset.mem_image.mpr
    ⟨d, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (by
      by_cases hi : d i = 0
      · simpa [hi] using Nat.zero_lt_of_lt hd
      · exact lt_of_le_of_lt (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)) hd),
      Finsupp.equivFunOnFinite.symm_apply_apply d⟩
  refine Module.Finite.of_surjective (Fintype.linearCombination K fun d : D ↦ Ideal.Quotient.mk (I ^ n) (MvPolynomial.monomial d.1 1)) fun y ↦ ?_
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y; refine ⟨fun d ↦ p.coeff d.1, ?_⟩
  rw [Fintype.linearCombination_apply, Finset.univ_eq_attach, Finset.sum_attach D fun d ↦ p.coeff d • Ideal.Quotient.mk (I ^ n) (MvPolynomial.monomial d 1)]
  have hsum_eq : (∑ d ∈ D, p.coeff d • Ideal.Quotient.mk (I ^ n) (MvPolynomial.monomial d 1)) =
      Ideal.Quotient.mk (I ^ n) (∑ d ∈ D, MvPolynomial.C (p.coeff d) * MvPolynomial.monomial d 1) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Ideal.Quotient.mkₐ_eq_mk K, ← map_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq]
  rw [hsum_eq]; symm; refine Ideal.Quotient.eq.mpr ?_; rw [MvPolynomial.mem_pow_idealOfVars_iff']; intro d hd
  rw [show (p - ∑ d ∈ D, MvPolynomial.C (p.coeff d) * MvPolynomial.monomial d 1).coeff d =
    p.coeff d - (∑ d ∈ D, MvPolynomial.C (p.coeff d) * MvPolynomial.monomial d 1).coeff d from by simp [sub_eq_add_neg],
    sub_eq_zero, MvPolynomial.coeff_sum, Finset.sum_eq_single d]
  · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  · intro b _ hne; simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial, hne]
  · intro hnot; exact absurd (hD d hd) hnot

end Helpers

section SmoothCompletion

@[expose] def liftMaximalAlgHom {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) :
    Localization.AtPrime (RingHom.ker ε_U.toRingHom) →ₐ[K] K where
  toRingHom := IsLocalization.lift (M := (RingHom.ker ε_U.toRingHom).primeCompl)
    (g := ε_U.toRingHom) (fun s ↦ IsUnit.mk0 (ε_U s.1) fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0))
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply K R_U (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) c]
    exact (IsLocalization.lift_eq _ _).trans (ε_U.commutes c)

private lemma liftMaximalAlgHom_ker {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) :
    RingHom.ker (liftMaximalAlgHom ε_U).toRingHom = maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) :=
  eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨algebraMap K _ c, (liftMaximalAlgHom ε_U).commutes c⟩)

private lemma quotient_factor_lift {K S : Type*} [Field K] [CommRing S] [Algebra K S]
    {A : Type*} [CommRing A] [Algebra K A] [Algebra.FormallySmooth K A]
    (J : Ideal S) {n : ℕ} (hn : 1 ≤ n) (f : A →ₐ[K] S ⧸ J ^ n) :
    ∃ g : A →ₐ[K] S ⧸ J ^ (n + 1), (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (Nat.le_succ n))).comp g = f := by
  let π := Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (Nat.le_succ n))
  have hsurj : Function.Surjective π := Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ n))
  have hnil : IsNilpotent (RingHom.ker π.toRingHom) := ⟨2, by
    rw [Ideal.zero_eq_bot, eq_bot_iff, pow_two, Ideal.mul_le]; intro x hx y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [π, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq_zero_iff_mem] at hx hy
    rw [Ideal.mem_bot, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (by omega : n + 1 ≤ n + n) (pow_add J n n ▸ Ideal.mul_mem_mul hx hy)⟩
  exact ⟨Algebra.FormallySmooth.liftOfSurjective f π hsurj hnil, Algebra.FormallySmooth.comp_liftOfSurjective f π hsurj hnil⟩

private lemma mvPowerSeries_quotient_surj {K : Type*} [Field K] {g : ℕ} {A : Type*} [CommRing A] [Algebra K A]
    (T : A →ₐ[K] MvPowerSeries (Fin g) K) (z : Fin g → A)
    (hz : ∀ i, T (z i) - MvPowerSeries.X i ∈ (Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) K))) ^ 2) (n : ℕ) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.span (Set.range (MvPowerSeries.X : Fin g → MvPowerSeries (Fin g) K)) ^ n)).comp T.toRingHom) := by
  let S := MvPowerSeries (Fin g) K; let J : Ideal S := Ideal.span (Set.range MvPowerSeries.X)
  let mk : S →ₐ[K] S ⧸ J ^ n := Ideal.Quotient.mkₐ K (J ^ n); let R₀ := (mk.comp T).range; let N : Ideal (S ⧸ J ^ n) := J.map mk.toRingHom
  have hN_pow (k : ℕ) (x : S) (hx : x ∈ J ^ k) : mk x ∈ N ^ k := by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hx
  have hcoe (q : MvPolynomial (Fin g) K) : (q : S) = MvPolynomial.aeval (MvPowerSeries.X : Fin g → S) q := by
    trans MvPolynomial.coeToMvPowerSeries.algHom K q
    · simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]
    · exact AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [MvPolynomial.coeToMvPowerSeries.algHom_apply]) q
  have hsub_gen (k : ℕ) (m : S ⧸ J ^ n) (hm : m ∈ N ^ (k + 1)) : ∃ r' ∈ R₀, m - r' ∈ N ^ (k + 2) := by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    change Ideal.Quotient.mk (J ^ n) y ∈ J.map (Ideal.Quotient.mk (J ^ n)) ^ (k + 1) at hm
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hm
    obtain ⟨u, hu, hu_eq⟩ := hm; have hu_ord : ((k + 1 : ℕ) : ℕ∞) ≤ u.order := MvPowerSeries.mem_pow_span_range_X_iff_le_order.mp hu
    let p : MvPolynomial (Fin g) K := MvPowerSeries.truncTotal n u
    have hp_eq : (p : S) - u ∈ J ^ n := by
      rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order, MvPowerSeries.le_order_iff]; intro d hd; simp [p, MvPowerSeries.coeff_truncTotal _ (Nat.cast_lt.mp hd)]
    have hp_deg : p ∈ MvPolynomial.idealOfVars (Fin g) K ^ (k + 1) := by
      rw [MvPolynomial.mem_pow_idealOfVars_iff']; intro d hd
      by_cases hdn : d.degree < n
      · simp only [p, MvPowerSeries.coeff_truncTotal _ hdn]; exact MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.mpr hd).trans_le hu_ord)
      · simp [p, MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hdn)]
    rw [← hu_eq, (Ideal.Quotient.eq.mpr hp_eq).symm]; change ∃ r' ∈ R₀, mk (p : S) - r' ∈ N ^ (k + 2)
    rw [MvPolynomial.mem_pow_idealOfVars_iff'] at hp_deg; rw [hcoe p, p.as_sum, map_sum, map_sum]
    refine ⟨∑ d ∈ p.support, p.coeff d • (d.prod fun j e ↦ (mk (T (z j))) ^ e),
      R₀.sum_mem fun d _ ↦ R₀.smul_mem (R₀.prod_mem fun j _ ↦ R₀.pow_mem ⟨z j, rfl⟩ _) _, ?_⟩
    rw [← Finset.sum_sub_distrib]; refine Ideal.sum_mem _ fun d hd ↦ ?_
    have hdeg : k + 1 ≤ d.degree := not_lt.mp fun hlt ↦ (MvPolynomial.mem_support_iff.mp hd) (hp_deg d hlt)
    change k + 1 ≤ ∑ j ∈ d.support, d j at hdeg
    simp only [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd, map_pow, MvPolynomial.aeval_X,
      ← Algebra.smul_def, map_smul]
    dsimp only [Finsupp.prod]; rw [← smul_sub, Algebra.smul_def]
    refine Ideal.mul_mem_left (N ^ (k + 2)) _ (Ideal.pow_le_pow_right (by omega : k + 2 ≤ ∑ j ∈ d.support, d j + 1) <|
      finset_prod_pow_sub_mem (a := fun j ↦ mk (MvPowerSeries.X j)) (b := fun j ↦ mk (T (z j)))
        (fun j ↦ Ideal.mem_map_of_mem mk.toRingHom (Ideal.subset_span (Set.mem_range_self j)))
        (fun j ↦ by
          have h1 : mk (T (z j) - MvPowerSeries.X j) ∈ N ^ 2 := hN_pow 2 _ (hz j)
          have h2 : mk (T (z j) - MvPowerSeries.X j) ∈ N := Ideal.pow_le_self (by omega) h1
          change mk (T (z j)) ∈ N
          simpa [map_sub] using N.add_mem h2 (Ideal.mem_map_of_mem mk.toRingHom (Ideal.subset_span (Set.mem_range_self j))))
        (fun j ↦ by
          rw [← map_sub, show MvPowerSeries.X j - T (z j) = -(T (z j) - MvPowerSeries.X j) by ring, map_neg]
          exact neg_mem (hN_pow 2 _ (hz j))) d.support d)
  have hX_approx : ∀ k : ℕ, ∀ i : Fin g, ∃ r ∈ R₀, mk (MvPowerSeries.X i) - r ∈ N ^ (k + 1) := fun k ↦ by
    induction k with
    | zero =>
      intro i; refine ⟨mk (T (z i)), ⟨z i, rfl⟩, ?_⟩
      rw [pow_one]; refine Ideal.pow_le_self (by omega : 2 ≠ 0) ?_
      rw [← map_sub, show MvPowerSeries.X i - T (z i) = -(T (z i) - MvPowerSeries.X i) by ring, map_neg]
      exact neg_mem (hN_pow 2 _ (hz i))
    | succ k ih => intro i; obtain ⟨r, hr, hd⟩ := ih i; obtain ⟨r', hr', hd'⟩ := hsub_gen k _ hd; exact ⟨r + r', R₀.add_mem hr hr', by simpa [sub_sub] using hd'⟩
  have hNn : N ^ n = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    change x ∈ Ideal.map (Ideal.Quotient.mk (J ^ n)) J ^ n at hx
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hx
    obtain ⟨u, hu, rfl⟩ := hx; exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hu)
  have hX_mem (i : Fin g) : mk (MvPowerSeries.X i) ∈ R₀ := by
    obtain ⟨r, hr, hd⟩ := hX_approx n i
    have h0 : mk (MvPowerSeries.X i) - r = 0 := Ideal.mem_bot.mp (hNn ▸ Ideal.pow_le_pow_right (Nat.le_succ n) hd)
    exact (sub_eq_zero.mp h0) ▸ hr
  intro y; obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
  let q : MvPolynomial (Fin g) K := MvPowerSeries.truncTotal n f
  have hq : mk (f : S) = mk (q : S) := Ideal.Quotient.eq.mpr <| by
    rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order, MvPowerSeries.le_order_iff]; intro d hd; simp [q, MvPowerSeries.coeff_truncTotal _ (Nat.cast_lt.mp hd)]
  change mk f ∈ R₀; rw [hq, hcoe q, q.as_sum, map_sum, map_sum]
  exact R₀.sum_mem fun d _ ↦ by
    simp only [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, map_finsuppProd, map_pow, MvPolynomial.aeval_X]
    exact R₀.mul_mem (R₀.algebraMap_mem _) (R₀.prod_mem fun j _ ↦ R₀.pow_mem (hX_mem j) _)

/-- Given a smooth `K`-algebra `R_U` with a `K`-point `ε_U : R_U →ₐ[K] K`, the maximal-ideal
adic completion of `(R_U)_{ker ε_U}` is `K`-algebra isomorphic to `MvPowerSeries (Fin g) K`, with
compatibility on `constantCoeff`. -/
theorem exists_smoothCompletion_algEquiv {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U]
    [Algebra.Smooth K R_U] (ε_U : R_U →ₐ[K] K) :
    let A := Localization.AtPrime (RingHom.ker ε_U.toRingHom)
    let 𝔪 := maximalIdeal A
    ∃ (g : ℕ) (e : AdicCompletion 𝔪 A ≃ₐ[K] MvPowerSeries (Fin g) K),
      ∀ a : A, MvPowerSeries.constantCoeff (e (AdicCompletion.of 𝔪 A a)) = liftMaximalAlgHom ε_U a := by
  let A := Localization.AtPrime (RingHom.ker ε_U.toRingHom); let 𝔪 := maximalIdeal A
  let ε_A : A →ₐ[K] K := liftMaximalAlgHom ε_U
  have hker : RingHom.ker ε_A.toRingHom = 𝔪 := liftMaximalAlgHom_ker ε_U
  have : Algebra.FiniteType K R_U := inferInstance
  have : IsNoetherianRing R_U := Algebra.FiniteType.isNoetherianRing K R_U
  have : IsNoetherianRing A := IsLocalization.isNoetherianRing (RingHom.ker ε_U.toRingHom).primeCompl A inferInstance
  have : Module.Finite K 𝔪.Cotangent := by
    obtain ⟨s, hs⟩ := (IsNoetherian.noetherian 𝔪 : 𝔪.FG)
    let g_gen : s → 𝔪 := fun x ↦ ⟨x.1, hs ▸ Submodule.subset_span x.2⟩
    refine Module.Finite.of_surjective (Fintype.linearCombination K fun x : s ↦ 𝔪.toCotangent (g_gen x)) fun v ↦ ?_
    obtain ⟨⟨m, hm⟩, rfl⟩ := 𝔪.toCotangent_surjective v
    have hm_span : m ∈ Submodule.span A (s : Set A) := hs ▸ hm
    rw [Submodule.mem_span_set] at hm_span
    obtain ⟨c, hc, rfl⟩ := hm_span
    refine ⟨fun x ↦ ε_A (c x.1), ?_⟩
    have hsm : (⟨c.sum fun mi r ↦ r • mi, hm⟩ : 𝔪) = ∑ i : s, c i.1 • g_gen i := Subtype.ext (by
      rw [Submodule.coe_sum]; simp_rw [Submodule.coe_smul_of_tower, smul_eq_mul, g_gen]
      rw [Finset.sum_coe_sort s (fun x ↦ c x * x), Finsupp.sum_of_support_subset c hc _ (by simp)])
    rw [Fintype.linearCombination_apply, hsm, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ← sub_eq_zero, ← algebraMap_smul A (ε_A (c i.1)), ← sub_smul]
    have hmem : algebraMap K A (ε_A (c i.1)) - c i.1 ∈ 𝔪 := by
      rw [← hker, RingHom.mem_ker, map_sub]
      change ε_A (algebraMap K A (ε_A (c i.1))) - ε_A (c i.1) = 0
      rw [AlgHom.commutes]; simp
    rw [← map_smul, Ideal.toCotangent_eq_zero, pow_two]
    exact Ideal.mul_mem_mul hmem (g_gen i).2
  let g := Module.finrank K 𝔪.Cotangent; let b := Module.finBasis K 𝔪.Cotangent
  choose z_mem hz_mem using fun i ↦ Ideal.toCotangent_surjective 𝔪 (b i); let z : Fin g → A := fun i ↦ (z_mem i : A)
  have hz_span : Ideal.span (Set.range z) = 𝔪 := by
    refine le_antisymm (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (z_mem i).2)) ?_
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian 𝔪) (ringJacobson_eq_maximalIdeal A).ge fun x hx ↦ ?_
    let c := b.repr (Ideal.toCotangent 𝔪 ⟨x, hx⟩)
    have hx_sub_mem : x - ∑ i : Fin g, c i • z i ∈ 𝔪 :=
      𝔪.sub_mem hx (𝔪.sum_mem fun i _ ↦ Algebra.smul_def (c i) (z i) ▸ Ideal.mul_mem_left _ _ (z_mem i).2)
    have hcot : Ideal.toCotangent 𝔪 ⟨x - ∑ i : Fin g, c i • z i, hx_sub_mem⟩ = 0 := by
      have hs : (⟨x - ∑ i : Fin g, c i • z i, hx_sub_mem⟩ : 𝔪) = ⟨x, hx⟩ - ∑ i : Fin g, c i • z_mem i :=
        Subtype.ext (by simp only [Submodule.coe_sub, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul_of_tower, z])
      rw [hs, map_sub, map_sum, sub_eq_zero]
      simp_rw [← algebraMap_smul A (c _), map_smul, algebraMap_smul, hz_mem]; exact (b.sum_repr _).symm
    rw [Ideal.toCotangent_eq_zero, pow_two, ← smul_eq_mul] at hcot
    exact Submodule.mem_sup.mpr ⟨∑ i, c i • z i, Ideal.sum_mem _ fun i _ ↦ Algebra.smul_def (c i) (z i) ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩),
      x - ∑ i, c i • z i, hcot, add_sub_cancel _ _⟩
  let S := MvPowerSeries (Fin g) K; let J : Ideal S := Ideal.span (Set.range MvPowerSeries.X)
  let δ : A → 𝔪 := fun a ↦ ⟨a - algebraMap K A (ε_A a),
    hker ▸ RingHom.mem_ker.mpr (by rw [map_sub]; exact sub_eq_zero.mpr (ε_A.commutes _).symm)⟩
  let φ₂Fun (a : A) : S ⧸ J ^ 2 := Ideal.Quotient.mk (J ^ 2)
    (MvPowerSeries.C (ε_A a) + ∑ i, MvPowerSeries.C (b.repr (Ideal.toCotangent 𝔪 (δ a)) i) * MvPowerSeries.X i)
  let φ₂ : A →ₐ[K] S ⧸ J ^ 2 :=
    { toFun := φ₂Fun
      map_one' := by
        have h1 : δ 1 = 0 := Subtype.ext (by dsimp [δ]; rw [map_one, map_one, sub_self])
        dsimp [φ₂Fun]; rw [h1, map_zero, map_one]; simp
      map_zero' := by
        have h0 : δ 0 = 0 := Subtype.ext (by dsimp [δ]; rw [map_zero, map_zero, sub_self])
        dsimp [φ₂Fun]; rw [h0, map_zero, map_zero]; simp
      map_add' x y := by
        simp only [φ₂Fun, ← map_add]; congr 1
        have hδ : δ (x + y) = δ x + δ y := Subtype.ext (by simp only [δ, Submodule.coe_add, map_add]; ring)
        rw [hδ, map_add, map_add, map_add]; simp only [Finsupp.coe_add, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]; ring
      map_mul' x y := by
        rw [← map_mul]; refine Ideal.Quotient.eq.mpr ?_
        have hδm : δ (x * y) - (algebraMap K A (ε_A x) • δ y + algebraMap K A (ε_A y) • δ x) ∈ LinearMap.ker 𝔪.toCotangent := by
          rw [Ideal.mem_toCotangent_ker]
          have hval : ((δ (x * y) - (algebraMap K A (ε_A x) • δ y + algebraMap K A (ε_A y) • δ x) : 𝔪) : A) =
              (x - algebraMap K A (ε_A x)) * (y - algebraMap K A (ε_A y)) := by
            simp only [δ, Submodule.coe_sub, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul]; ring
          rw [hval, pow_two]; exact Ideal.mul_mem_mul (δ x).2 (δ y).2
        have hcot : Ideal.toCotangent 𝔪 (δ (x * y)) = ε_A x • Ideal.toCotangent 𝔪 (δ y) + ε_A y • Ideal.toCotangent 𝔪 (δ x) := by
          have h := LinearMap.mem_ker.mp hδm
          rw [map_sub, map_add, map_smul, map_smul, algebraMap_smul, algebraMap_smul, sub_eq_zero] at h
          exact h
        rw [map_mul, hcot, map_add, map_smul, map_smul]
        let LX := ∑ i, MvPowerSeries.C (b.repr (Ideal.toCotangent 𝔪 (δ x)) i) * MvPowerSeries.X i
        let LY := ∑ j, MvPowerSeries.C (b.repr (Ideal.toCotangent 𝔪 (δ y)) j) * MvPowerSeries.X j
        have hsum : ∑ i, MvPowerSeries.C ((ε_A x • b.repr (Ideal.toCotangent 𝔪 (δ y)) +
            ε_A y • b.repr (Ideal.toCotangent 𝔪 (δ x))) i) * MvPowerSeries.X i =
            MvPowerSeries.C (ε_A x) * LY + MvPowerSeries.C (ε_A y) * LX := by
          simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul,
            add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, LX, LY]
        have halg : (MvPowerSeries.C (ε_A x * ε_A y) + ∑ i, MvPowerSeries.C ((ε_A x • b.repr (Ideal.toCotangent 𝔪 (δ y)) +
            ε_A y • b.repr (Ideal.toCotangent 𝔪 (δ x))) i) * MvPowerSeries.X i) -
            (MvPowerSeries.C (ε_A x) + LX) * (MvPowerSeries.C (ε_A y) + LY) = -(LX * LY) := by
          rw [hsum, map_mul]; ring
        have hLX : LX ∈ J := Ideal.sum_mem J fun i _ ↦ Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i, rfl⟩)
        have hLY : LY ∈ J := Ideal.sum_mem J fun j _ ↦ Ideal.mul_mem_left J _ (Ideal.subset_span ⟨j, rfl⟩)
        rw [halg, pow_two]; exact neg_mem (Ideal.mul_mem_mul hLX hLY)
      commutes' c := by
        have hc : δ (algebraMap K A c) = 0 := Subtype.ext (by dsimp [δ]; rw [ε_A.commutes]; simp)
        dsimp only [φ₂Fun]; rw [hc, map_zero, ε_A.commutes]
        simp only [Finsupp.coe_zero, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
        rw [Algebra.algebraMap_self, RingHom.id_apply, IsScalarTower.algebraMap_apply K S (S ⧸ J ^ 2),
          Ideal.Quotient.algebraMap_eq, MvPowerSeries.algebraMap_apply]; rfl }
  have hφ₂_z (i : Fin g) : φ₂ (z i) = Ideal.Quotient.mk (J ^ 2) (MvPowerSeries.X i) := by
    have hεz : ε_A (z_mem i : A) = 0 := RingHom.mem_ker.mp (hker.symm ▸ (z_mem i).2)
    have hδz : δ (z i) = z_mem i := Subtype.ext (by dsimp [δ, z]; rw [hεz, map_zero, sub_zero])
    simp only [φ₂, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, φ₂Fun, z, hεz, map_zero, zero_add,
      hδz, hz_mem, Module.Basis.repr_self, Finsupp.single_apply]
    congr 1; rw [Finset.sum_eq_single i] <;> simp (config := {contextual := true}) [Ne.symm]
  let φ_succ : ∀ k : ℕ, A →ₐ[K] S ⧸ J ^ (k + 2) :=
    Nat.rec φ₂ fun k prev ↦ (quotient_factor_lift J (by omega : 1 ≤ k + 2) prev).choose
  let φ_seq : ∀ n : ℕ, A →ₐ[K] S ⧸ J ^ (n + 1) := fun
    | 0 => (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (by omega : 1 ≤ 2))).comp φ₂
    | k + 1 => φ_succ k
  have hφ_1 : φ_seq 1 = φ₂ := rfl
  have hcompat : ∀ {m n : ℕ} (h : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (Nat.succ_le_succ h))).comp (φ_seq n) = φ_seq m := by
    intro m n h; induction n, h using Nat.le_induction with
    | base => ext a; simp
    | succ k hk ih =>
      have hstep : (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (Nat.le_succ (k + 1)))).comp (φ_seq (k + 1)) = φ_seq k := by
        rcases k with _ | k; · rfl
        · exact (quotient_factor_lift J (by omega : 1 ≤ k + 2) (φ_succ k)).choose_spec
      rw [← ih, ← hstep, ← AlgHom.comp_assoc, Ideal.Quotient.factorₐ_comp]
  let T : A →ₐ[K] S := IsAdicComplete.liftAlgHomSucc J φ_seq hcompat
  have hT_z (i : Fin g) : T (z i) - MvPowerSeries.X i ∈ J ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]
    have h0 : Ideal.Quotient.mk (J ^ 2) (T (z i)) = φ₂ (z i) := IsAdicComplete.mk_liftAlgHomSucc J φ_seq hcompat 1 (z i)
    exact h0.trans (hφ₂_z i)
  have hT_map : 𝔪 ≤ J.comap T := hz_span ▸ Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by
    show T (z i) ∈ J
    simpa using J.add_mem (Ideal.pow_le_self (by omega : 2 ≠ 0) (hT_z i)) (Ideal.subset_span ⟨i, rfl⟩))
  have hbij (n : ℕ) : Function.Bijective (Ideal.quotientMap (J ^ n) T.toRingHom ((Ideal.pow_right_mono hT_map n).trans (Ideal.le_comap_pow _ n))) := by
    let qn := Ideal.quotientMapₐ (J ^ n) T ((Ideal.pow_right_mono hT_map n).trans (Ideal.le_comap_pow _ n))
    have hsurj : Function.Surjective qn := fun y ↦ by
      obtain ⟨a, ha⟩ := mvPowerSeries_quotient_surj T z hT_z n y
      exact ⟨Ideal.Quotient.mk _ a, ha⟩
    let P := MvPolynomial (Fin g) K; let I := MvPolynomial.idealOfVars (Fin g) K
    let ψ : P →ₐ[K] A := MvPolynomial.aeval z
    have hp_map : I.map ψ.toRingHom = 𝔪 := by
      dsimp only [I, ψ]; rw [← hz_span]; exact MvPolynomial.map_aeval_idealOfVars z
    have hp_surj : Function.Surjective ((Ideal.Quotient.mk (𝔪 ^ n)).comp ψ.toRingHom) := by
      rw [← hp_map]; refine Ideal.mk_map_pow_comp_surjective (J := I) (f := ψ.toRingHom) (fun y ↦ ?_) n
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      refine ⟨MvPolynomial.C (ε_A a), Ideal.Quotient.eq.mpr ?_⟩
      rw [hp_map, show ψ.toRingHom (MvPolynomial.C (ε_A a)) = algebraMap K A (ε_A a) from MvPolynomial.aeval_C z (ε_A a)]
      rw [← hker, RingHom.mem_ker, map_sub]
      change ε_A (algebraMap K A (ε_A a)) - ε_A a = 0; rw [ε_A.commutes]; simp
    have hp_le : I ≤ 𝔪.comap ψ := hp_map ▸ Ideal.le_comap_map
    let π_PA : P ⧸ I ^ n →ₐ[K] A ⧸ 𝔪 ^ n := Ideal.quotientMapₐ (𝔪 ^ n) ψ ((Ideal.pow_right_mono hp_le n).trans (Ideal.le_comap_pow _ n))
    have hπ_surj : Function.Surjective π_PA := fun y ↦
      let ⟨p, hp⟩ := hp_surj y; ⟨Ideal.Quotient.mk _ p, hp⟩
    have : Module.Finite K (P ⧸ I ^ n) := finite_mvPolynomial_quotient g n
    have : Module.Finite K (A ⧸ 𝔪 ^ n) := Module.Finite.of_surjective π_PA.toLinearMap hπ_surj
    have hle1 : Module.finrank K (A ⧸ 𝔪 ^ n) ≤ Module.finrank K (P ⧸ I ^ n) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker π_PA.toLinearMap
      rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at h1; omega
    let algPS : P →ₐ[K] S := MvPolynomial.coeToMvPowerSeries.algHom K
    have hX_ps : ∀ i : Fin g, algPS.toRingHom (MvPolynomial.X i) = MvPowerSeries.X i := fun i ↦ by
      change MvPolynomial.coeToMvPowerSeries.algHom K (MvPolynomial.X i) = MvPowerSeries.X i
      rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]; simp
    have hC_ps : algPS.toRingHom.comp MvPolynomial.C = MvPowerSeries.C := RingHom.ext fun r ↦ by
      change MvPolynomial.coeToMvPowerSeries.algHom K (MvPolynomial.C r) = MvPowerSeries.C r
      rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]; simp
    have hle_PS := TauCeti.pow_le_comap_pow_span_range_X (T := algPS.toRingHom) (z := (MvPolynomial.X : Fin g → P)) hX_ps rfl n
    have hPS : Function.Bijective (Ideal.quotientMap (J ^ n) algPS.toRingHom hle_PS) :=
      TauCeti.quotientMap_pow_span_range_X_bijective (T := algPS.toRingHom) (c := MvPolynomial.C)
        (z := (MvPolynomial.X : Fin g → P)) (𝔪 := I) hC_ps hX_ps rfl (fun y ↦ by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y; refine ⟨MvPolynomial.constantCoeff p, Ideal.Quotient.eq.mpr ?_⟩
          dsimp only [I]; rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, map_sub, MvPolynomial.constantCoeff_C, sub_self]) n
    let ePS : (P ⧸ I ^ n) ≃ₗ[K] (S ⧸ J ^ n) := LinearEquiv.ofBijective (Ideal.quotientMapₐ (J ^ n) algPS hle_PS).toLinearMap hPS
    exact injective_of_surj_of_finrank_le qn.toLinearMap hsurj (hle1.trans_eq ePS.finrank_eq)
  let e_S : AdicCompletion J S ≃ₐ[K] S :=
    { (AdicCompletion.ofAlgEquiv J).symm.toRingEquiv with
      commutes' := fun c ↦ by
        change (AdicCompletion.ofAlgEquiv J).symm (algebraMap K (AdicCompletion J S) c) = algebraMap K S c
        rw [IsScalarTower.algebraMap_apply K S (AdicCompletion J S) c, AlgEquiv.commutes]; simp }
  let e_comp : AdicCompletion 𝔪 A ≃ₐ[K] S :=
    (AlgEquiv.ofBijective (AdicCompletion.mapₐ T hT_map) (AdicCompletion.mapₐ_bijective T hT_map hbij)).trans e_S
  refine ⟨g, e_comp, fun a ↦ ?_⟩
  have hm : AdicCompletion.mapₐ T hT_map (AdicCompletion.of 𝔪 A a) = AdicCompletion.of J S (T a) := AdicCompletion.mapₐ_of T hT_map a
  rw [AlgEquiv.trans_apply, AlgEquiv.ofBijective_apply, hm, show e_S (AdicCompletion.of J S (T a)) = T a from AdicCompletion.ofAlgEquiv_symm_of J (T a)]
  have hT_mod : Ideal.Quotient.mk (J ^ 1) (T a) = Ideal.Quotient.mk (J ^ 1) (MvPowerSeries.C (ε_A a)) := by
    have h0 : Ideal.Quotient.mk (J ^ 1) (T a) = (φ_seq 0) a := IsAdicComplete.mk_liftAlgHomSucc J φ_seq hcompat 0 a
    rw [h0]; change (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (I := J) (by omega : 1 ≤ 2))) (φ₂Fun a) = _
    dsimp only [φ₂Fun]; rw [Ideal.Quotient.factorₐ_apply_mk, Ideal.Quotient.eq]
    simpa [pow_one] using Ideal.sum_mem J fun i _ ↦ Ideal.mul_mem_left J _ (Ideal.subset_span ⟨i, rfl⟩)
  have hmem : T a - MvPowerSeries.C (ε_A a) ∈ J ^ 1 := Ideal.Quotient.eq.mp hT_mod
  rwa [MvPowerSeries.mem_pow_span_range_X_iff_le_order, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero,
    map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at hmem

end SmoothCompletion
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
