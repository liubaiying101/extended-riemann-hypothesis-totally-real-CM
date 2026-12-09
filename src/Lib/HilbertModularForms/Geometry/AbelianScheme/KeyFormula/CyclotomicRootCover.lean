module

public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.RingTheory.Etale.AdjoinRoot
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.AdjoinRoot.Basic

/-!
# Cyclotomic Finite Étale Root-of-Unity Covers for Arbitrary Prime Powers `ℓ^s`

1. `primitivePrimePowRoot_props`: if `ℓ` is prime, `IsUnit (ℓ : R)`, `1 ≤ s`, and
   `eval ζ (cyclotomic (ℓ ^ s) R) = 0`, then `ζ ^ (ℓ ^ s) = 1` and `IsUnit (ζ ^ k - 1)` for all
   `1 ≤ k < ℓ ^ s`.
2. `prod_sub_pow_eq_pow_sub_one_cyclotomic`: in any commutative ring `R`, if
   `eval ζ (cyclotomic n R) = 0` (`0 < n`), then `∏ k ∈ range n, (u - ζ ^ k) = u ^ n - 1`.
3. `primeRootOfUnityCover` & `exists_primeRootOfUnity_of_hom`: the surjective finite étale cover
   `Spec (Γ(S, ⊤)[X] / Φ_{ℓ^s}(X)) ×_{Spec Γ(S, ⊤)} S ⟶ S` splitting a primitive `ℓ^s`-th root of
   unity whenever `IsUnit (ℓ : Γ(S, ⊤))`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite Polynomial
open TauCeti

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma eval_cyclotomic_prime_pow_eq_geom_sum {R : Type*} [CommRing R] {ℓ s : ℕ}
    (hℓ : Nat.Prime ℓ) (hs : 1 ≤ s) (ζ : R) :
    eval ζ (cyclotomic (ℓ ^ s) R) = ∑ i ∈ Finset.range ℓ, (ζ ^ (ℓ ^ (s - 1))) ^ i := by
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
  rw [← hs1, cyclotomic_prime_pow_eq_geom_sum hℓ]
  change evalRingHom ζ _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change eval ζ ((X ^ ℓ ^ (s - 1)) ^ i) = _
  simp only [eval_pow, eval_X, Nat.add_sub_cancel]

/-- If `eval ζ (cyclotomic (ℓ ^ s) R) = 0` for a prime `ℓ` invertible in `R` and `1 ≤ s`, then
`ζ ^ (ℓ ^ s) = 1` and `ζ ^ k - 1` is a unit for every `1 ≤ k < ℓ ^ s`. -/
theorem primitivePrimePowRoot_props {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : R)) {s : ℕ} (hs : 1 ≤ s) {ζ : R}
    (hζ : eval ζ (cyclotomic (ℓ ^ s) R) = 0) :
    ζ ^ (ℓ ^ s) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < ℓ ^ s → IsUnit (ζ ^ k - 1) := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
  have hpow : ζ ^ (ℓ ^ s) = 1 := by
    have hmul := congrArg (eval ζ) (cyclotomic_prime_pow_mul_X_pow_sub_one R ℓ (s - 1))
    rw [hs1, eval_mul, hζ, zero_mul, eval_sub, eval_pow, eval_X, eval_one] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hgeom : ∑ i ∈ Finset.range ℓ, (ζ ^ (ℓ ^ (s - 1))) ^ i = 0 := by
    rwa [← eval_cyclotomic_prime_pow_eq_geom_sum hℓ hs]
  refine ⟨hpow, fun k hk1 hks ↦ ?_⟩
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk1
  let a := k.factorization ℓ
  let b := k / ℓ ^ a
  have hdvd : ℓ ^ a ∣ k := Nat.ordProj_dvd k ℓ
  have hkb : ℓ ^ a * b = k := Nat.mul_div_cancel' hdvd
  have ha : a < s := by
    by_contra hge
    have hle : ℓ ^ s ≤ ℓ ^ a := Nat.pow_le_pow_right hℓ.pos (Nat.le_of_not_lt hge)
    have hle2 : ℓ ^ a ≤ k := Nat.le_of_dvd hk1 hdvd
    omega
  have hndvd : ¬ ℓ ∣ b := by
    intro hℓb
    have hℓa1 : ℓ ^ (a + 1) ∣ k := by rw [pow_succ, ← hkb]; exact mul_dvd_mul_left (ℓ ^ a) hℓb
    have hle : a + 1 ≤ a := (Nat.Prime.pow_dvd_iff_le_factorization hℓ hk0).mp hℓa1
    omega
  have hcop : Nat.Coprime b ℓ := (hℓ.coprime_iff_not_dvd.mpr hndvd).symm
  let m := ℓ ^ (s - 1 - a)
  let u : R := ζ ^ (ℓ ^ (s - 1))
  let w : R := (ζ ^ k) ^ m
  have hu_pow : u ^ ℓ = 1 := by
    dsimp [u]; rw [← pow_mul, ← pow_succ, hs1]; exact hpow
  have hkm : k * m = ℓ ^ (s - 1) * b := by
    dsimp [m]; rw [← hkb, mul_right_comm, ← pow_add, show a + (s - 1 - a) = s - 1 by omega]
  have hw_eq : w = u ^ b := by dsimp [w, u]; rw [← pow_mul, hkm, pow_mul]
  have hw_sum : ∑ i ∈ Finset.range ℓ, w ^ i = 0 := by
    have hmod_pow (i : ℕ) : w ^ i = u ^ ((b * i) % ℓ) := by
      rw [hw_eq, ← pow_mul]
      conv_lhs => rw [← Nat.div_add_mod (b * i) ℓ]
      rw [pow_add, pow_mul, hu_pow, one_pow, one_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hmod_pow i]
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    have hbij : ∑ i ∈ Finset.range ℓ, u ^ ((b * i) % ℓ) = ∑ j ∈ Finset.range ℓ, u ^ j := by
      refine Finset.sum_bij (fun i _ ↦ (b * i) % ℓ)
        (fun i _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hℓ.pos))
        (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
        (fun j hj ↦ ?_)
        (fun _ _ ↦ rfl)
      · have h1 : ((b : ZMod ℓ) * (i₁ : ZMod ℓ)) = ((b : ZMod ℓ) * (i₂ : ZMod ℓ)) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff]
          exact h
        have hbu : IsUnit (b : ZMod ℓ) := (ZMod.isUnit_iff_coprime b ℓ).mpr hcop
        have h2 : (i₁ : ZMod ℓ) = (i₂ : ZMod ℓ) := hbu.mul_left_cancel h1
        have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h2
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi₁),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hi₂)] at h3
        exact h3
      · have hbu : IsUnit (b : ZMod ℓ) := (ZMod.isUnit_iff_coprime b ℓ).mpr hcop
        let i0 : ZMod ℓ := (hbu.unit⁻¹ : (ZMod ℓ)ˣ) * (j : ZMod ℓ)
        refine ⟨i0.val, Finset.mem_range.mpr (ZMod.val_lt i0), ?_⟩
        have h1 : ((b * i0.val : ℕ) : ZMod ℓ) = (j : ZMod ℓ) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
          change (b : ZMod ℓ) * ((hbu.unit⁻¹ : (ZMod ℓ)ˣ) * (j : ZMod ℓ)) = (j : ZMod ℓ)
          rw [← mul_assoc, hbu.mul_val_inv, one_mul]
        have h2 := (ZMod.natCast_eq_natCast_iff _ _ _).mp h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] at h2
        exact h2
    exact hbij.trans hgeom
  have hsum_sub : ∑ i ∈ Finset.range ℓ, (1 - w ^ i) = (ℓ : R) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      hw_sum, sub_zero]
  have hdvd_w : (1 - w) ∣ (ℓ : R) := by
    rw [← hsum_sub]
    refine Finset.dvd_sum fun i _ ↦ ?_
    simpa only [one_pow] using sub_dvd_pow_sub_pow (1 : R) w i
  have hdvd_zk : (ζ ^ k - 1) ∣ (1 - w) := by
    have h1 := sub_dvd_pow_sub_pow (ζ ^ k) (1 : R) m
    rw [one_pow] at h1
    exact dvd_neg.mp (by simpa [w, neg_sub] using h1)
  exact isUnit_of_dvd_unit (hdvd_zk.trans hdvd_w) hℓu

/-- Universal polynomial factorization `∏_{k < n} (u - ζ^k) = u^n - 1` in any commutative ring `R`
where `eval ζ (cyclotomic n R) = 0` (`0 < n`). -/
theorem prod_sub_pow_eq_pow_sub_one_cyclotomic {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n)
    {ζ u : R} (hζ : eval ζ (cyclotomic n R) = 0) :
    ∏ k ∈ Finset.range n, (u - ζ ^ k) = u ^ n - 1 := by
  let z₀ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz₀ : IsPrimitiveRoot z₀ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hroot_C : eval₂ (Int.castRingHom ℂ) z₀ (cyclotomic n ℤ) = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic_int]; exact hz₀.isRoot_cyclotomic hn
  let A := AdjoinRoot (cyclotomic n ℤ)
  let φ₀ : A →+* ℂ := AdjoinRoot.lift (Int.castRingHom ℂ) z₀ hroot_C
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨p, hp_deg, rfl⟩ := AdjoinRoot.exists_degree_lt_mk_eq (cyclotomic.monic n ℤ) a
    have hpeval : aeval z₀ (p.map (Int.castRingHom ℚ)) = 0 := by
      rw [aeval_def, eval₂_map]
      have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
        RingHom.ext fun _ ↦ by simp
      rw [hcomp]
      dsimp only [φ₀] at ha
      rwa [AdjoinRoot.lift_mk] at ha
    have hirr : Irreducible (cyclotomic n ℚ) := cyclotomic.irreducible_rat hn
    have hcyc_eval : aeval z₀ (cyclotomic n ℚ) = 0 := by
      rw [aeval_def, eval₂_eq_eval_map, map_cyclotomic]; exact hz₀.isRoot_cyclotomic hn
    have hdvd_Q : cyclotomic n ℚ ∣ p.map (Int.castRingHom ℚ) := by
      have hmin : minpoly ℚ z₀ = cyclotomic n ℚ :=
        (minpoly.eq_of_irreducible_of_monic hirr hcyc_eval (cyclotomic.monic n ℚ)).symm
      rw [← hmin]; exact minpoly.dvd ℚ z₀ hpeval
    have hp0 : p = 0 := by
      by_contra hne
      have hmap_ne : p.map (Int.castRingHom ℚ) ≠ 0 := by
        intro h0
        exact hne (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using h0))
      have hle1 : (cyclotomic n ℚ).degree ≤ (p.map (Int.castRingHom ℚ)).degree :=
        Polynomial.degree_le_of_dvd hdvd_Q hmap_ne
      have hle2 : (p.map (Int.castRingHom ℚ)).degree ≤ p.degree := Polynomial.degree_map_le
      have hdeg_eq : (cyclotomic n ℚ).degree = (cyclotomic n ℤ).degree := by
        rw [degree_cyclotomic, degree_cyclotomic]
      exact not_lt_of_ge (hle1.trans hle2) (hdeg_eq.symm ▸ hp_deg)
    rw [hp0, map_zero]
  have hC_poly : (∏ k ∈ Finset.range n, (X - C (z₀ ^ k)) : ℂ[X]) = X ^ n - 1 := by
    rw [X_pow_sub_one_eq_prod hn hz₀]
    refine Finset.prod_bij (fun k _ ↦ z₀ ^ k)
      (fun k _ ↦ (mem_nthRootsFinset hn 1).mpr (by rw [← pow_mul, mul_comm, pow_mul, hz₀.pow_eq_one, one_pow]))
      (fun k₁ hk₁ k₂ hk₂ h ↦ hz₀.injOn_pow (by simpa using hk₁) (by simpa using hk₂) h)
      (fun w hw ↦ ?_)
      (fun _ _ ↦ rfl)
    have hcard : (Finset.image (fun k ↦ z₀ ^ k) (Finset.range n)).card =
        (nthRootsFinset n (1 : ℂ)).card := by
      rw [Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ h ↦
        hz₀.injOn_pow (by simpa using hk₁) (by simpa using hk₂) h),
        Finset.card_range, hz₀.card_nthRootsFinset]
    have hsub : Finset.image (fun k ↦ z₀ ^ k) (Finset.range n) ⊆ nthRootsFinset n (1 : ℂ) := by
      intro x hx; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact (mem_nthRootsFinset hn 1).mpr (by rw [← pow_mul, mul_comm, pow_mul, hz₀.pow_eq_one, one_pow])
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    rw [← heq] at hw
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨k, hk, rfl⟩
  have hA_poly : (∏ k ∈ Finset.range n, (X - C (AdjoinRoot.root (cyclotomic n ℤ) ^ k)) : A[X]) =
      X ^ n - 1 := by
    apply Polynomial.map_injective φ₀ hφ₀_inj
    rw [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_one]
    have hterm : ∀ k ∈ Finset.range n,
        Polynomial.map φ₀ (X - C (AdjoinRoot.root (cyclotomic n ℤ) ^ k)) = X - C (z₀ ^ k) :=
      fun k _ ↦ by
        rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, map_pow]
        dsimp only [φ₀]
        rw [AdjoinRoot.lift_root]
    rw [Finset.prod_congr rfl hterm]
    exact hC_poly
  have hroot_R : eval₂ (Int.castRingHom R) ζ (cyclotomic n ℤ) = 0 := by
    rw [eval₂_eq_eval_map, map_cyclotomic_int]; exact hζ
  let ψ : A →+* R := AdjoinRoot.lift (Int.castRingHom R) ζ hroot_R
  have hval := congrArg (eval₂RingHom ψ u) hA_poly
  rw [map_prod, map_sub, map_pow, map_one] at hval
  change ∏ k ∈ Finset.range n, eval₂ ψ u (X - C (AdjoinRoot.root (cyclotomic n ℤ) ^ k)) =
    (eval₂ ψ u X) ^ n - 1 at hval
  rw [eval₂_X] at hval
  refine (Finset.prod_congr rfl fun k _ ↦ ?_).symm.trans hval
  rw [eval₂_sub, eval₂_X, eval₂_C, map_pow]
  dsimp only [ψ]
  rw [AdjoinRoot.lift_root]

/-- `cyclotomic (ℓ ^ s) R` is separable over any commutative ring `R` with `IsUnit (ℓ : R)` (`s ≥ 1`). -/
lemma separable_cyclotomic_prime_pow {R : Type*} [CommRing R] {ℓ s : ℕ}
    (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : R)) (hs : 1 ≤ s) :
    (cyclotomic (ℓ ^ s) R).Separable := by
  have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
  have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
  let f : R[X] := cyclotomic (ℓ ^ s) R
  let q : R[X] := X ^ (ℓ ^ (s - 1)) - 1
  have hfac : f * q = X ^ (ℓ ^ s) - 1 := by
    dsimp [f, q]; rw [← hs1]; exact cyclotomic_prime_pow_mul_X_pow_sub_one R ℓ (s - 1)
  rw [separable_iff_isUnit_mk_derivative]
  have hder := congrArg Polynomial.derivative hfac
  rw [derivative_mul] at hder
  conv_rhs at hder => rw [derivative_sub, derivative_X_pow, derivative_one, sub_zero]
  have hmk := congrArg (AdjoinRoot.mk f) hder
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, map_mul,
    AdjoinRoot.mk_C, map_pow, AdjoinRoot.mk_X] at hmk
  have hroot_pow : AdjoinRoot.root f ^ (ℓ ^ s) = 1 := by
    have h0 := congrArg (AdjoinRoot.mk f) hfac
    rw [map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at h0
    exact sub_eq_zero.mp h0.symm
  have hroot_u : IsUnit (AdjoinRoot.root f) :=
    (isUnit_pow_iff (pow_ne_zero s hℓ.ne_zero)).mp (hroot_pow ▸ isUnit_one)
  have hls_u : IsUnit ((ℓ ^ s : ℕ) : R) := by rw [Nat.cast_pow]; exact hℓu.pow s
  have hrhs_u : IsUnit (AdjoinRoot.of f ((ℓ ^ s : ℕ) : R) * AdjoinRoot.root f ^ (ℓ ^ s - 1)) :=
    (hls_u.map (AdjoinRoot.of f)).mul (hroot_u.pow _)
  exact isUnit_of_dvd_unit ⟨AdjoinRoot.mk f q, hmk.symm⟩ hrhs_u

/-- The cyclotomic finite étale algebra `R[X] / Φ_{ℓ^s}(X)` when `IsUnit (ℓ : R)` and `1 ≤ s`. -/
abbrev primeRootOfUnityAlgebra (R : CommRingCat.{0}) {ℓ s : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : R)) (hs : 1 ≤ s) : CommAlgCat.FiniteEtale.{0} R :=
  let f : R[X] := cyclotomic (ℓ ^ s) R
  have hf_monic : f.Monic := cyclotomic.monic (ℓ ^ s) R
  haveI : Algebra.IsStandardEtale R (AdjoinRoot f) :=
    hf_monic.isStandardEtale_adjoinRoot (separable_cyclotomic_prime_pow hℓ hℓu hs)
  haveI : Module.Finite R (AdjoinRoot f) := hf_monic.finite_adjoinRoot
  CommAlgCat.FiniteEtale.of R (AdjoinRoot f)

/-- The affine cyclotomic cover `Spec (R[X] / Φ_{ℓ^s}(X)) ⟶ Spec R`. -/
def primeRootOfUnitySpecCover (R : CommRingCat.{0}) {ℓ s : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : R)) (hs : 1 ≤ s) : FiniteEtaleScheme (Spec R) :=
  (FiniteEtaleScheme.spec R).obj (op (primeRootOfUnityAlgebra R hℓ hℓu hs))

instance surjective_primeRootOfUnitySpecCover (R : CommRingCat.{0}) {ℓ s : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : R)) (hs : 1 ≤ s) :
    Surjective (primeRootOfUnitySpecCover R hℓ hℓu hs).obj.hom := by
  dsimp only [primeRootOfUnitySpecCover]
  rw [FiniteEtaleScheme.spec_obj_obj, algSpec_obj_hom]
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : IsEmpty (Spec R) := inferInstanceAs (IsEmpty (PrimeSpectrum R))
    exact ⟨fun x ↦ isEmptyElim x⟩
  · let f : R[X] := cyclotomic (ℓ ^ s) R
    have hf_monic : f.Monic := cyclotomic.monic (ℓ ^ s) R
    have : Module.Free R (AdjoinRoot f) := hf_monic.free_adjoinRoot
    have hdeg_pos : 0 < f.natDegree := by
      rw [natDegree_cyclotomic]; exact Nat.totient_pos.mpr (pow_pos hℓ.pos s)
    have hfinrk : Module.finrank R (AdjoinRoot f) = f.natDegree := by
      rw [(AdjoinRoot.powerBasis' hf_monic).finrank, AdjoinRoot.powerBasis'_dim]
    have : Nontrivial (AdjoinRoot f) :=
      Module.nontrivial_of_finrank_pos (hfinrk ▸ hdeg_pos)
    exact ((flat_and_surjective_SpecMap_iff _).2
      (RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance)).2

/-- The surjective finite étale cover over `S` adjoining a primitive `ℓ^s`-th root of unity. -/
def primeRootOfUnityCover (S : Scheme.{0}) {ℓ s : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : Γ(S, ⊤))) (hs : 1 ≤ s) : FiniteEtaleScheme S :=
  (FiniteEtaleScheme.pullback S.toSpecΓ).obj (primeRootOfUnitySpecCover Γ(S, ⊤) hℓ hℓu hs)

/-- Any morphism `P ⟶ primeRootOfUnityCover S hℓ hℓu hs` supplies a unit `ζ : Γ(P.obj.left, ⊤)ˣ`
satisfying `eval (ζ : Γ(P.obj.left, ⊤)) (cyclotomic (ℓ ^ s) _) = 0`. -/
lemma exists_primeRootOfUnity_of_hom {S : Scheme.{0}} {ℓ s : ℕ} (hℓ : Nat.Prime ℓ)
    (hℓu : IsUnit (ℓ : Γ(S, ⊤))) (hs : 1 ≤ s) {P : FiniteEtaleScheme S}
    (q : P ⟶ primeRootOfUnityCover S hℓ hℓu hs) :
    ∃ ζ : Γ(P.obj.left, ⊤)ˣ,
      eval (ζ : Γ(P.obj.left, ⊤)) (cyclotomic (ℓ ^ s) Γ(P.obj.left, ⊤)) = 0 := by
  let R : CommRingCat.{0} := Γ(S, ⊤)
  let f : R[X] := cyclotomic (ℓ ^ s) R
  let Z₀ := primeRootOfUnitySpecCover R hℓ hℓu hs
  let A : CommRingCat.{0} := CommRingCat.of (AdjoinRoot f)
  have hZ₀_obj : Z₀.obj.left = Spec A := by
    dsimp only [Z₀, primeRootOfUnitySpecCover]
    rw [FiniteEtaleScheme.spec_obj_obj]; rfl
  let g : P.obj.left ⟶ Spec A :=
    q.hom.left ≫ pullback.fst Z₀.obj.hom S.toSpecΓ ≫ eqToHom hZ₀_obj
  let φ : AdjoinRoot f →+* Γ(P.obj.left, ⊤) := (g.appTop.hom).comp (Scheme.ΓSpecIso A).inv.hom
  let x : AdjoinRoot f := AdjoinRoot.root f
  have hx_eval : eval₂ (AdjoinRoot.of f) x f = 0 := AdjoinRoot.eval₂_root f
  have hx_pow : x ^ (ℓ ^ s) = 1 := by
    have : Fact (Nat.Prime ℓ) := ⟨hℓ⟩
    have hs1 : s - 1 + 1 = s := Nat.sub_add_cancel hs
    have hfac := congrArg (AdjoinRoot.mk f) (cyclotomic_prime_pow_mul_X_pow_sub_one R ℓ (s - 1))
    rw [hs1, map_mul, AdjoinRoot.mk_self, zero_mul, map_sub, map_pow, AdjoinRoot.mk_X, map_one] at hfac
    exact sub_eq_zero.mp hfac.symm
  have hx_u : IsUnit x := (isUnit_pow_iff (pow_ne_zero s hℓ.ne_zero)).mp (hx_pow ▸ isUnit_one)
  let ζ : Γ(P.obj.left, ⊤)ˣ := Units.map φ.toMonoidHom hx_u.unit
  refine ⟨ζ, ?_⟩
  have hval : (ζ : Γ(P.obj.left, ⊤)) = φ x := by simp [ζ]
  rw [hval]
  have h1 := congrArg φ hx_eval
  rw [map_zero, Polynomial.hom_eval₂] at h1
  rw [eval₂_eq_eval_map, map_cyclotomic] at h1
  exact h1

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
