module

public import Lib.Adelic.Adeles.Basic
public import Lib.ClassField.Places.GaloisDefs
import Lib.ClassField.Places.DecompositionCompletion
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma

/-!
# Splitting primes and real quadratic subfields `K_d = ℚ(√d)`

Constructs the real quadratic subfields `K_d = ℚ(√d) ⊆ New.Ω` attached to primes `d > T` satisfying
`d ≡ 1 (mod 8)`, `d ∤ N ℓ`, `(d / ℓ) = +1`, and `(d / p) = +1` for all odd primes `p ≤ T` and
`p ∣ N` (`IsSplittingPrime`). In `K_d`, every prime dividing `N ℓ` (and every prime `≤ T`) splits
completely (`K_{d, 𝔭₁} ≃ ℚ_ℓ`), while `d` is the unique ramified prime (tamely ramified, where `f`
is spherical).

## Main definitions

* `Lib.HilbertGalois.Rational.realQuadSqrt`, `Lib.HilbertGalois.Rational.realQuadField`:
  the subfield `ℚ(√d) ⊆ New.Ω` and its `NumberField` instance.
* `Lib.HilbertGalois.Rational.IsSplittingPrime`: the congruence and quadratic-residue conditions
  defining the splitting prime `d_T`.
* `Lib.HilbertGalois.Rational.quadGalAut`: the nontrivial Galois involution `√d ↦ -√d` of `K_d / ℚ`.

## Main statements

* `Lib.HilbertGalois.Rational.exists_splittingPrime`: existence of `d_T` by Dirichlet's theorem.
* `Lib.HilbertGalois.Rational.finrank_realQuadField_of_prime`,
  `Lib.HilbertGalois.Rational.isTotallyReal_realQuadField`.
* `Lib.HilbertGalois.Rational.exists_split_primes_realQuadField`,
  `Lib.HilbertGalois.Rational.decompGroup_le_fixingSubgroup_of_split`,
  `Lib.HilbertGalois.Rational.inertiaGroup_le_fixingSubgroup_of_ne`,
  `Lib.HilbertGalois.Rational.exists_inertia_notMem_fixingSubgroup_at_d`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Polynomial
open scoped NumberField

namespace Lib.HilbertGalois.Rational

/-! ### The real quadratic subfield `K_d = ℚ(√d) ⊆ New.Ω` -/

/-- A chosen square root of `d : ℕ` inside `New.Ω = AlgebraicClosure ℚ`. -/
def realQuadSqrt (d : ℕ) : New.Ω :=
  (IsAlgClosed.exists_pow_nat_eq (d : New.Ω) two_pos).choose

/-- `realQuadSqrt d` satisfies `(realQuadSqrt d) ^ 2 = d`. -/
theorem realQuadSqrt_sq (d : ℕ) : realQuadSqrt d ^ 2 = (d : New.Ω) :=
  (IsAlgClosed.exists_pow_nat_eq (d : New.Ω) two_pos).choose_spec

/-- The real quadratic subfield `K_d = ℚ(√d)` inside `New.Ω`. -/
def realQuadField (d : ℕ) : IntermediateField ℚ New.Ω :=
  IntermediateField.adjoin ℚ {realQuadSqrt d}

/-- `realQuadSqrt d` viewed as an element of `realQuadField d`. -/
def realQuadSqrtMem (d : ℕ) : realQuadField d :=
  ⟨realQuadSqrt d, IntermediateField.subset_adjoin ℚ {realQuadSqrt d} rfl⟩

/-- `realQuadField d` is finite-dimensional over `ℚ`, hence a `NumberField`. -/
instance instNumberField_realQuadField (d : ℕ) : NumberField (realQuadField d) where
  to_charZero := inferInstance
  to_finiteDimensional := by
    have hint : IsIntegral ℚ (realQuadSqrt d) := by
      refine ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C _ two_ne_zero, ?_⟩
      simp [realQuadSqrt_sq]
    exact IntermediateField.adjoin.finiteDimensional hint

/-- The Galois involution `σ ∈ Gal(K_d / ℚ)` characterized by `σ(√d) = -√d` (when `d` is prime). -/
def quadGalAut (d : ℕ) : realQuadField d ≃ₐ[ℚ] realQuadField d :=
  Classical.epsilon fun σ : realQuadField d ≃ₐ[ℚ] realQuadField d ↦
    σ (realQuadSqrtMem d) = -realQuadSqrtMem d

/-! ### Splitting prime specification -/

/-- A prime `d` is a **splitting prime** for `(N, ℓ, T)` if `d > T`, `d ≡ 1 (mod 8)`, `d ∤ N`,
`d ≠ ℓ`, and `d` is a quadratic residue modulo `ℓ` and modulo every odd prime `p ≤ T` or `p ∣ N`. -/
def IsSplittingPrime (N ℓ T d : ℕ) : Prop :=
  d.Prime ∧ T < d ∧ d % 8 = 1 ∧ ¬ d ∣ N ∧ d ≠ ℓ ∧
    (∃ x : ZMod ℓ, x ^ 2 = (d : ZMod ℓ)) ∧
    (∀ p : ℕ, p.Prime → Odd p → (p ≤ T ∨ p ∣ N) → ∃ x : ZMod p, x ^ 2 = (d : ZMod p))

/-! ### Existence and field-theoretic properties -/

/-- Existence of a splitting prime `d > T` for any `N ≠ 0` and prime `ℓ`, by Dirichlet's theorem on
primes in arithmetic progressions (`d ≡ 1 (mod 8 ℓ N T!)`). -/
theorem exists_splittingPrime {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : ℓ.Prime) (T : ℕ) :
    ∃ d : ℕ, IsSplittingPrime N ℓ T d := by
  let M : ℕ := 8 * ℓ * N * T.factorial
  have : NeZero M := ⟨by positivity [hℓ.pos, Nat.pos_of_ne_zero hN, Nat.factorial_pos T]⟩
  obtain ⟨d, hd_gt, hd_prime, hd_mod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := (1 : ZMod M)) isUnit_one (max (max T N) ℓ)
  have hmod : ∀ {k : ℕ}, k ∣ M → (d : ZMod k) = 1 := fun {k} hk ↦ by
    simpa using (ZMod.natCast_eq_natCast_iff d 1 k).mpr (((ZMod.natCast_eq_natCast_iff d 1 M).mp (by simpa using hd_mod)).of_dvd hk)
  refine ⟨d, hd_prime, lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hd_gt,
    by simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff d 1 8).mp (hmod ⟨ℓ * N * T.factorial, by ring⟩),
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hN) (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hd_gt),
    (lt_of_le_of_lt (le_max_right _ _) hd_gt).ne', ⟨1, by rw [one_pow, eq_comm]; exact hmod ⟨8 * N * T.factorial, by ring⟩⟩,
    fun p hp _ hpTN ↦ ⟨1, by
      rw [one_pow, eq_comm]
      rcases hpTN with hpT | hpN
      · exact hmod ⟨8 * ℓ * N * (T.factorial / p), by rw [show M = 8 * ℓ * N * (p * (T.factorial / p)) by rw [Nat.mul_div_cancel' (Nat.dvd_factorial hp.pos hpT)]]; ring⟩
      · exact hmod ⟨8 * ℓ * (N / p) * T.factorial, by rw [show M = 8 * ℓ * (p * (N / p)) * T.factorial by rw [Nat.mul_div_cancel' hpN]]; ring⟩⟩⟩

private lemma isIntegral_realQuadSqrt (d : ℕ) : IsIntegral ℚ (realQuadSqrt d) := ⟨X ^ 2 - C (d : ℚ), monic_X_pow_sub_C _ two_ne_zero, by simp [realQuadSqrt_sq]⟩
private lemma realQuadSqrtMem_sq (d : ℕ) : (realQuadSqrtMem d) ^ 2 = (d : realQuadField d) := Subtype.ext (realQuadSqrt_sq d)

private lemma rat_sq_ne_prime {d : ℕ} (hd : d.Prime) (r : ℚ) : r ^ 2 ≠ (d : ℚ) := fun hr2 ↦ by
  have hz : (d : ℤ) * (r.den : ℤ) ^ 2 = r.num ^ 2 := by exact_mod_cast (by rw [← hr2, ← mul_pow, Rat.mul_den_eq_num] : (d : ℚ) * (r.den : ℚ) ^ 2 = (r.num : ℚ) ^ 2)
  have hnat : d * r.den ^ 2 = r.num.natAbs ^ 2 := by have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  obtain ⟨k, hk⟩ := hd.dvd_of_dvd_pow ⟨r.den ^ 2, hnat.symm⟩
  have hden2 : d * k ^ 2 = r.den ^ 2 := mul_left_cancel₀ hd.ne_zero (by rw [hnat, hk]; ring)
  exact hd.not_dvd_one (r.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ (hd.dvd_of_dvd_pow ⟨k ^ 2, hden2.symm⟩))

private lemma minpoly_realQuadSqrt {d : ℕ} (hd : d.Prime) : minpoly ℚ (realQuadSqrt d) = X ^ 2 - C (d : ℚ) := by
  refine (minpoly.eq_of_irreducible_of_monic ?_ (by simp [realQuadSqrt_sq]) (monic_X_pow_sub_C _ two_ne_zero)).symm
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; have h2 : (X ^ 2 - C (d : ℚ)).natDegree = 2 := by { compute_degree! }; omega, fun A B hAB ↦ by
    by_contra! hnot
    have hA0 : A ≠ 0 := fun h ↦ (monic_X_pow_sub_C (d : ℚ) two_ne_zero).ne_zero (by simp [h] at hAB; exact hAB)
    have hB0 : B ≠ 0 := fun h ↦ (monic_X_pow_sub_C (d : ℚ) two_ne_zero).ne_zero (by simp [h] at hAB; exact hAB)
    have hdeg : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hA0 hB0, ← hAB]; compute_degree!
    have hAd : A.natDegree ≠ 0 := fun (h : A.natDegree = 0) ↦ hnot.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hA0, h]; rfl))
    have hBd : B.natDegree ≠ 0 := fun (h : B.natDegree = 0) ↦ hnot.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hB0, h]; rfl))
    have hA1 : A.natDegree = 1 := by omega
    have hA_eq : A = C (A.coeff 1) * X + C (A.coeff 0) := by simpa [leadingCoeff, hA1] using eq_X_add_C_of_degree_eq_one (p := A) (by rw [degree_eq_natDegree hA0, hA1]; rfl)
    have hc1 : A.coeff 1 ≠ 0 := by simpa [leadingCoeff, hA1] using leadingCoeff_ne_zero.mpr hA0
    have hAr : A.eval (-A.coeff 0 / A.coeff 1) = 0 := by let r := -A.coeff 0 / A.coeff 1; change A.eval r = 0; rw [hA_eq, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ hc1, neg_add_cancel]
    have hev : (X ^ 2 - C (d : ℚ) : ℚ[X]).eval (-A.coeff 0 / A.coeff 1) = 0 := by rw [hAB, eval_mul, hAr, zero_mul]
    exact rat_sq_ne_prime hd _ (by simpa [sub_eq_zero] using hev)⟩

/-- For every prime `d`, `[ℚ(√d) : ℚ] = 2`. -/
theorem finrank_realQuadField_of_prime {d : ℕ} (hd : d.Prime) : Module.finrank ℚ (realQuadField d) = 2 := by
  rw [realQuadField, IntermediateField.adjoin.finrank (isIntegral_realQuadSqrt d), minpoly_realQuadSqrt hd]; compute_degree!

/-- For every positive `d`, `ℚ(√d)` is totally real. -/
theorem isTotallyReal_realQuadField {d : ℕ} (hd : 0 < d) : NumberField.IsTotallyReal (realQuadField d) := by
  rw [NumberField.isTotallyReal_iff]; intro v; rw [← v.mk_embedding, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  have h2 : (v.embedding (realQuadSqrtMem d)) ^ 2 = ((Real.sqrt d : ℂ)) ^ 2 := by rw [← map_pow, realQuadSqrtMem_sq, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_pos.mpr hd).le]; simp
  have hreal : starRingEnd ℂ (v.embedding (realQuadSqrtMem d)) = v.embedding (realQuadSqrtMem d) := by rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
  exact RingHom.ext fun x ↦ congrArg (fun f : realQuadField d →ₐ[ℚ] ℂ ↦ f x) ((IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)).algHom_ext
    (f := { toRingHom := (starRingEnd ℂ).comp v.embedding, commutes' := fun q ↦ by simp }) (g := v.embedding.toRatAlgHom) hreal)

/-- For prime `d`, the Galois involution `quadGalAut d` sends `√d` to `-√d`. -/
theorem quadGalAut_sqrt {d : ℕ} (hd : d.Prime) : quadGalAut d (realQuadSqrtMem d) = -realQuadSqrtMem d := by
  let pb : PowerBasis ℚ (realQuadField d) := IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)
  have hmin : minpoly ℚ pb.gen = X ^ 2 - C (d : ℚ) := by change minpoly ℚ (realQuadSqrtMem d) = _; rw [← minpoly.algebraMap_eq (realQuadField d).val.injective]; exact minpoly_realQuadSqrt hd
  have hroot : aeval (-realQuadSqrtMem d) (minpoly ℚ pb.gen) = 0 := by rw [hmin]; simp [realQuadSqrtMem_sq]
  let f := pb.lift (-realQuadSqrtMem d) hroot; have hf_gen : f pb.gen = -pb.gen := pb.lift_gen _ hroot
  have hf_sq : f.comp f = AlgHom.id ℚ (realQuadField d) := pb.algHom_ext (by rw [AlgHom.comp_apply, hf_gen, map_neg, hf_gen, neg_neg, AlgHom.id_apply])
  exact Classical.epsilon_spec (p := fun σ : realQuadField d ≃ₐ[ℚ] realQuadField d ↦ σ (realQuadSqrtMem d) = -realQuadSqrtMem d) ⟨AlgEquiv.ofAlgHom f f hf_sq hf_sq, hf_gen⟩

/-- For prime `d`, `quadGalAut d` is an involution. -/
theorem quadGalAut_sq {d : ℕ} (hd : d.Prime) (x : realQuadField d) : quadGalAut d (quadGalAut d x) = x :=
  congrArg (· x) ((IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)).algHom_ext
    (f := (quadGalAut d).toAlgHom.comp (quadGalAut d).toAlgHom) (g := AlgHom.id ℚ _) (by erw [AlgHom.comp_apply, quadGalAut_sqrt hd, map_neg, quadGalAut_sqrt hd, neg_neg]; rfl))

/-- For prime `d`, `quadGalAut d` is nontrivial. -/
theorem quadGalAut_ne_one {d : ℕ} (hd : d.Prime) : quadGalAut d ≠ AlgEquiv.refl := fun h ↦ by
  have h1 : -realQuadSqrtMem d = realQuadSqrtMem d := by rw [← quadGalAut_sqrt hd, h]; rfl
  have h0 : realQuadSqrtMem d = 0 := (mul_eq_zero.mp (by linear_combination -h1 : (2 : realQuadField d) * realQuadSqrtMem d = 0)).resolve_left (by norm_num)
  exact hd.ne_zero (Nat.cast_injective (R := realQuadField d) (by rw [← realQuadSqrtMem_sq d, h0, zero_pow two_ne_zero]; exact Nat.cast_zero.symm))

/-! ### Splitting and ramification in `K_d = ℚ(√d)` -/

private noncomputable def realQuadOmega (d : ℕ) (hd8 : d % 8 = 1) : 𝓞 (realQuadField d) :=
  ⟨(1 + realQuadSqrtMem d) / 2, by
    let m : ℤ := ((d : ℤ) - 1) / 4
    refine ⟨X ^ 2 - X - C m, by rw [sub_sub]; exact (monic_X_pow 2).sub_of_left (by compute_degree!), ?_⟩
    have hm : (4 : realQuadField d) * (m : realQuadField d) = (d : realQuadField d) - 1 := by exact_mod_cast (by omega : 4 * m = d - 1)
    rw [eval₂_sub, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, eq_intCast]; apply mul_left_cancel₀ (show (4 : realQuadField d) ≠ 0 by norm_num); linear_combination realQuadSqrtMem_sq d - hm⟩

private lemma realQuadOmega_sq {d : ℕ} (hd8 : d % 8 = 1) : realQuadOmega d hd8 ^ 2 = realQuadOmega d hd8 + (((d : ℤ) - 1) / 4 : ℤ) := by
  have hm : (4 : 𝓞 (realQuadField d)) * (((d : ℤ) - 1) / 4 : ℤ) = (d : 𝓞 (realQuadField d)) - 1 := by exact_mod_cast (by omega : (4 : ℤ) * (((d : ℤ) - 1) / 4) = d - 1)
  apply mul_left_cancel₀ (show (4 : 𝓞 (realQuadField d)) ≠ 0 by norm_num); rw [mul_add, hm]; apply Subtype.ext
  change (4 : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) ^ 2 = (4 : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) + ((d : realQuadField d) - 1); linear_combination realQuadSqrtMem_sq d

private lemma exists_int_add_int_mul_omega {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (x : 𝓞 (realQuadField d)) :
    ∃ u B : ℤ, x = (u : 𝓞 (realQuadField d)) + (B : 𝓞 (realQuadField d)) * realQuadOmega d hd8 := by
  let K := realQuadField d; let pb : PowerBasis ℚ K := IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)
  obtain ⟨f, hf_deg, hf⟩ := pb.exists_eq_aeval (x : K); have hf_lt : f.natDegree < 2 := by rwa [← pb.finrank, finrank_realQuadField_of_prime hd] at hf_deg
  have hf_eq : f = C (f.coeff 0) + C (f.coeff 1) * X := by ext n; rcases n with _ | _ | n <;> [simp; simp; simp [coeff_eq_zero_of_natDegree_lt (show f.natDegree < n + 2 by omega)]]
  set a := f.coeff 0; set b := f.coeff 1; let σ := quadGalAut d
  have hx_eq : (x : K) = (a : K) + (b : K) * realQuadSqrtMem d := by rw [hf, hf_eq, map_add, map_mul, aeval_C, aeval_C, aeval_X]; rfl
  have hσx : σ (x : K) = (a : K) - (b : K) * realQuadSqrtMem d := by rw [hx_eq, map_add, map_mul, map_ratCast, map_ratCast, quadGalAut_sqrt hd]; ring
  have hσ_int : IsIntegral ℤ (σ (x : K)) := (NumberField.RingOfIntegers.mapRingHom σ.toRingHom x).2
  have h2a_int : IsIntegral ℤ (2 * a) := isIntegral_algebraMap_iff.mp <| (show (x : K) + σ (x : K) = algebraMap ℚ K (2 * a) by rw [hσx, hx_eq, map_mul, map_ofNat]; simp only [eq_ratCast]; ring) ▸ x.2.add hσ_int
  have hc_int : IsIntegral ℤ (a ^ 2 - (d : ℚ) * b ^ 2) := isIntegral_algebraMap_iff.mp <| (show (x : K) * σ (x : K) = algebraMap ℚ K (a ^ 2 - (d : ℚ) * b ^ 2) by
    rw [hσx, hx_eq]; simp only [map_sub, map_pow, map_mul, map_natCast, eq_ratCast]; linear_combination -((b : K) ^ 2) * realQuadSqrtMem_sq d) ▸ x.2.mul hσ_int
  obtain ⟨A, hA⟩ := IsIntegrallyClosed.isIntegral_iff.mp h2a_int; obtain ⟨C, hC⟩ := IsIntegrallyClosed.isIntegral_iff.mp hc_int
  simp only [eq_intCast] at hA hC; let q := 2 * b
  have hq_sq : (d : ℚ) * q ^ 2 = ((A ^ 2 - 4 * C : ℤ) : ℚ) := by push_cast; rw [hA, hC]; ring
  have hq_den : q.den = 1 := by
    have hz : (d : ℤ) * q.num ^ 2 = (A ^ 2 - 4 * C) * (q.den : ℤ) ^ 2 := by exact_mod_cast (by rw [← Rat.mul_den_eq_num, mul_pow, ← mul_assoc, hq_sq] : (d : ℚ) * (q.num : ℚ) ^ 2 = ((A ^ 2 - 4 * C : ℤ) : ℚ) * (q.den : ℚ) ^ 2)
    have hnat : d * q.num.natAbs ^ 2 = (A ^ 2 - 4 * C).natAbs * q.den ^ 2 := by have := congrArg Int.natAbs hz; simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hdvd : q.den ^ 2 ∣ d := (q.reduced.symm.pow 2 2).dvd_of_dvd_mul_right ⟨(A ^ 2 - 4 * C).natAbs, hnat.trans (mul_comm _ _)⟩
    by_contra hne; have hpow : q.den.minFac ^ 2 ∣ d := (pow_dvd_pow_of_dvd (Nat.minFac_dvd q.den) 2).trans hdvd
    have heq : q.den.minFac = d := ((hd.dvd_iff_eq (Nat.minFac_prime hne).ne_one).mp ((dvd_pow_self _ two_ne_zero).trans hpow)).symm
    rw [heq] at hpow; nlinarith [Nat.le_of_dvd hd.pos hpow, hd.two_le]
  let B : ℤ := q.num; have hB : (B : ℚ) = 2 * b := by simpa [B, hq_den] using (Rat.mul_den_eq_num q).symm
  have h4 : 4 ∣ A ^ 2 - B ^ 2 := by
    have hz : A ^ 2 - (d : ℤ) * B ^ 2 = 4 * C := by exact_mod_cast (by push_cast; rw [hA, hB]; linarith [hC] : ((A ^ 2 - (d : ℤ) * B ^ 2 : ℤ) : ℚ) = ((4 * C : ℤ) : ℚ))
    have : (d : ℤ) - 1 = 4 * (((d : ℤ) - 1) / 4) := by { omega }; exact ⟨C + ((d : ℤ) - 1) / 4 * B ^ 2, by nlinarith⟩
  obtain ⟨u, hu⟩ : 2 ∣ A - B := by
    have hev : Even (A ^ 2 - B ^ 2) := even_iff_two_dvd.mpr (dvd_trans (by decide : (2 : ℤ) ∣ 4) h4)
    rwa [Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero, ← Int.even_sub, even_iff_two_dvd] at hev
  refine ⟨u, B, Subtype.ext ?_⟩; change (x : K) = (u : K) + (B : K) * ((1 + realQuadSqrtMem d) / 2)
  have huq : (2 : K) * (u : K) = (A : K) - (B : K) := by exact_mod_cast hu.symm
  have hAq : (A : K) = 2 * (a : K) := by { exact_mod_cast hA }; have hBq : (B : K) = 2 * (b : K) := by exact_mod_cast hB
  rw [hx_eq]; apply mul_left_cancel₀ (show (2 : K) ≠ 0 by norm_num); linear_combination -hAq - hBq * realQuadSqrtMem d - huq

private lemma realQuad_int_unique {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) {u₁ B₁ u₂ B₂ : ℤ}
    (h : (u₁ : 𝓞 (realQuadField d)) + B₁ * realQuadOmega d hd8 = u₂ + B₂ * realQuadOmega d hd8) : u₁ = u₂ ∧ B₁ = B₂ := by
  have hK : (u₁ : realQuadField d) + (B₁ : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) = (u₂ : realQuadField d) + (B₂ : realQuadField d) * ((1 + realQuadSqrtMem d) / 2) := congrArg Subtype.val h
  have hB : B₁ = B₂ := by
    by_contra hne; let r : ℚ := -(2 * (u₁ - u₂ : ℚ) + (B₁ - B₂ : ℚ)) / (B₁ - B₂ : ℚ)
    have hdenq : (B₁ - B₂ : ℚ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    have hr0 : r * ((B₁ : ℚ) - B₂) = -(2 * ((u₁ : ℚ) - u₂) + ((B₁ : ℚ) - B₂)) := div_mul_cancel₀ _ hdenq
    have hs : realQuadSqrtMem d = (r : realQuadField d) := by
      apply mul_left_cancel₀ (by exact_mod_cast hdenq : ((B₁ : realQuadField d) - B₂) ≠ 0)
      have hr := congrArg (algebraMap ℚ (realQuadField d)) hr0; simp only [map_mul, map_sub, map_add, map_neg, map_ofNat, eq_ratCast, Rat.cast_intCast] at hr; linear_combination 2 * hK - hr
    exact rat_sq_ne_prime hd r (by exact_mod_cast (by rw [← hs]; exact realQuadSqrtMem_sq d : (r : realQuadField d) ^ 2 = d))
  subst hB; exact ⟨by exact_mod_cast (by linear_combination hK : (u₁ : realQuadField d) = u₂), rfl⟩

private noncomputable def realQuadModHom {d p : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (r : ZMod p) (hr : r ^ 2 = r + ((((d : ℤ) - 1) / 4 : ℤ) : ZMod p)) : 𝓞 (realQuadField d) →+* ZMod p :=
  let uOf (x : 𝓞 (realQuadField d)) := (exists_int_add_int_mul_omega hd hd8 x).choose
  let BOf (x : 𝓞 (realQuadField d)) := (exists_int_add_int_mul_omega hd hd8 x).choose_spec.choose
  have hspec (x : 𝓞 (realQuadField d)) : x = (uOf x : 𝓞 (realQuadField d)) + BOf x * realQuadOmega d hd8 := (exists_int_add_int_mul_omega hd hd8 x).choose_spec.choose_spec
  { toFun := fun x ↦ (uOf x : ZMod p) + (BOf x : ZMod p) * r
    map_one' := by obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (by rw [← hspec 1]; simp : (uOf 1 : 𝓞 (realQuadField d)) + BOf 1 * _ = (1 : ℤ) + (0 : ℤ) * _); simp [hu, hB]
    map_zero' := by obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (by rw [← hspec 0]; simp : (uOf 0 : 𝓞 (realQuadField d)) + BOf 0 * _ = (0 : ℤ) + (0 : ℤ) * _); simp [hu, hB]
    map_add' := fun x y ↦ by obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (by rw [← hspec (x + y)]; nth_rw 1 [hspec x, hspec y]; push_cast; ring : (uOf (x + y) : 𝓞 (realQuadField d)) + BOf (x + y) * _ = ((uOf x + uOf y : ℤ) : _) + ((BOf x + BOf y : ℤ) : _) * _); simp only [hu, hB, Int.cast_add]; ring
    map_mul' := fun x y ↦ by
      obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (by rw [← hspec (x * y)]; nth_rw 1 [hspec x, hspec y]; push_cast; linear_combination (BOf x : 𝓞 (realQuadField d)) * (BOf y : 𝓞 (realQuadField d)) * realQuadOmega_sq hd8 :
        (uOf (x * y) : 𝓞 (realQuadField d)) + BOf (x * y) * _ = ((uOf x * uOf y + BOf x * BOf y * (((d : ℤ) - 1) / 4) : ℤ) : _) + ((uOf x * BOf y + BOf x * uOf y + BOf x * BOf y : ℤ) : _) * _)
      simp only [hu, hB, Int.cast_add, Int.cast_mul]; linear_combination -(BOf x * BOf y : ZMod p) * hr }

private lemma realQuadModHom_eq {d p : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1) (r : ZMod p) (hr : r ^ 2 = r + ((((d : ℤ) - 1) / 4 : ℤ) : ZMod p)) (u B : ℤ) :
    realQuadModHom hd hd8 r hr ((u : 𝓞 (realQuadField d)) + B * realQuadOmega d hd8) = (u : ZMod p) + (B : ZMod p) * r := by
  let x := (u : 𝓞 (realQuadField d)) + B * realQuadOmega d hd8
  obtain ⟨hu, hB⟩ := realQuad_int_unique hd hd8 (exists_int_add_int_mul_omega hd hd8 x).choose_spec.choose_spec.symm
  dsimp only [realQuadModHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]; rw [hB, hu]

/-- Any prime `p ≠ d` that is either `2` (since `d ≡ 1 (mod 8)`) or satisfies `(d / p) = +1` splits
completely into two distinct conjugate primes `𝔭₁ ≠ 𝔭₂` of norm `p` in `K_d = ℚ(√d)`. -/
theorem exists_split_primes_realQuadField {d p : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hp : p.Prime) (hp_ne : p ≠ d) (hsplit : p = 2 ∨ ∃ x : ZMod p, x ^ 2 = (d : ZMod p)) :
    ∃ 𝔭₁ 𝔭₂ : HeightOneSpectrum (𝓞 (realQuadField d)),
      𝔭₁ ≠ 𝔭₂ ∧ (p : 𝓞 (realQuadField d)) ∈ 𝔭₁.asIdeal ∧ (p : 𝓞 (realQuadField d)) ∈ 𝔭₂.asIdeal ∧
      Ideal.absNorm 𝔭₁.asIdeal = p ∧ Ideal.absNorm 𝔭₂.asIdeal = p ∧
      New.FinPlace.comap (quadGalAut d).toRingHom 𝔭₁ = 𝔭₂ := by
  have : Fact p.Prime := ⟨hp⟩; let m : ℤ := ((d : ℤ) - 1) / 4; have hm : 4 * m = (d : ℤ) - 1 := by omega
  obtain ⟨r₁, r₂, hr_ne, hr_sum, hr₁, hr₂⟩ : ∃ r₁ r₂ : ZMod p, r₁ ≠ r₂ ∧ r₁ + r₂ = 1 ∧ r₁ ^ 2 = r₁ + (m : ZMod p) ∧ r₂ ^ 2 = r₂ + (m : ZMod p) := by
    by_cases hp2 : p = 2
    · subst hp2; obtain ⟨k, hk⟩ : 2 ∣ m := ⟨((d : ℤ) - 1) / 8, by omega⟩
      have hm2 : (m : ZMod 2) = 0 := by rw [hk, Int.cast_mul, show ((2 : ℤ) : ZMod 2) = 0 by rw [Int.cast_ofNat]; exact ZMod.natCast_self 2, zero_mul]
      exact ⟨0, 1, zero_ne_one, zero_add 1, by simp [hm2], by simp [hm2]⟩
    · obtain ⟨x, hx⟩ := hsplit.resolve_left hp2
      have h2u : (2 : ZMod p) ≠ 0 := fun h ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h)).resolve_left hp.ne_one)
      have hm' : (4 : ZMod p) * (m : ZMod p) = (d : ZMod p) - 1 := by simpa using congrArg (Int.cast : ℤ → ZMod p) hm
      refine ⟨(1 + x) / 2, (1 - x) / 2, fun h ↦ ?_, by field_simp [h2u]; ring, by field_simp [h2u]; linear_combination hx - hm', by field_simp [h2u]; linear_combination hx - hm'⟩
      have h2 := congrArg (· * 2) h; rw [div_mul_cancel₀ _ h2u, div_mul_cancel₀ _ h2u] at h2
      have hx0 : x = 0 := (mul_eq_zero.mp (by linear_combination h2 : (2 : ZMod p) * x = 0)).resolve_left h2u
      exact hp_ne ((hd.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff d p).mp (by simpa [hx0] using hx.symm))).symm
  let φ₁ := realQuadModHom hd hd8 r₁ hr₁; let φ₂ := realQuadModHom hd hd8 r₂ hr₂
  have hφ_surj : ∀ (r : ZMod p) (hr : r ^ 2 = r + (m : ZMod p)), Function.Surjective (realQuadModHom hd hd8 r hr) := fun r hr z ↦ ⟨(z.val : ℤ) + (0 : ℤ) * realQuadOmega d hd8, by rw [realQuadModHom_eq]; simp⟩
  have hP_ne_bot : ∀ (r : ZMod p) (hr : r ^ 2 = r + (m : ZMod p)), RingHom.ker (realQuadModHom hd hd8 r hr) ≠ ⊥ := fun r hr h ↦ by
    have hmem : (p : 𝓞 (realQuadField d)) ∈ RingHom.ker (realQuadModHom hd hd8 r hr) := by rw [RingHom.mem_ker, map_natCast, ZMod.natCast_self]
    rw [h, Ideal.mem_bot] at hmem; exact hp.ne_zero (Nat.cast_injective (R := 𝓞 (realQuadField d)) (hmem.trans Nat.cast_zero.symm))
  let 𝔭₁ : HeightOneSpectrum (𝓞 (realQuadField d)) := ⟨RingHom.ker φ₁, RingHom.ker_isPrime φ₁, hP_ne_bot r₁ hr₁⟩
  let 𝔭₂ : HeightOneSpectrum (𝓞 (realQuadField d)) := ⟨RingHom.ker φ₂, RingHom.ker_isPrime φ₂, hP_ne_bot r₂ hr₂⟩
  have hφ_ω : ∀ (r : ZMod p) (hr : r ^ 2 = r + (m : ZMod p)), realQuadModHom hd hd8 r hr (realQuadOmega d hd8) = r := fun r hr ↦ by rw [show realQuadOmega d hd8 = (0 : ℤ) + (1 : ℤ) * realQuadOmega d hd8 by simp, realQuadModHom_eq]; simp
  have hσ_ω : NumberField.RingOfIntegers.mapRingHom (quadGalAut d).toRingHom (realQuadOmega d hd8) = 1 - realQuadOmega d hd8 := by
    apply Subtype.ext; change quadGalAut d ((1 + realQuadSqrtMem d) / 2) = 1 - (1 + realQuadSqrtMem d) / 2; rw [map_div₀, map_add, map_one, map_ofNat, quadGalAut_sqrt hd]; ring
  refine ⟨𝔭₁, 𝔭₂, fun h ↦ hr_ne ?_, by change φ₁ ((p : ℕ) : _) = 0; rw [map_natCast, ZMod.natCast_self], by change φ₂ ((p : ℕ) : _) = 0; rw [map_natCast, ZMod.natCast_self],
    by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj r₁ hr₁)).toEquiv, Nat.card_zmod],
    by rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr (RingHom.quotientKerEquivOfSurjective (hφ_surj r₂ hr₂)).toEquiv, Nat.card_zmod], ?_⟩
  · have hmem₂ : realQuadOmega d hd8 - (r₁.val : 𝓞 (realQuadField d)) ∈ 𝔭₂.asIdeal := by rw [← h]; change φ₁ _ = 0; dsimp only [φ₁]; rw [map_sub, map_natCast, hφ_ω r₁ hr₁, ZMod.natCast_zmod_val, sub_self]
    change φ₂ _ = 0 at hmem₂; dsimp only [φ₂] at hmem₂; rw [map_sub, map_natCast, hφ_ω r₂ hr₂, ZMod.natCast_zmod_val, sub_eq_zero] at hmem₂; exact hmem₂.symm
  · ext x; obtain ⟨u, B, rfl⟩ := exists_int_add_int_mul_omega hd hd8 x
    change φ₁ (NumberField.RingOfIntegers.mapRingHom (quadGalAut d).toRingHom ((u : _) + B * realQuadOmega d hd8)) = 0 ↔ φ₂ _ = 0
    rw [map_add, map_mul, map_intCast, map_intCast, hσ_ω]; dsimp only [φ₁, φ₂]; simp only [map_add, map_mul, map_sub, map_one, map_intCast]; rw [hφ_ω r₁ hr₁, hφ_ω r₂ hr₂, ← eq_sub_of_add_eq' hr_sum]

private lemma realQuadFixingSubgroup_eq_stabilizer (d : ℕ) : (realQuadField d).fixingSubgroup = MulAction.stabilizer Gal(New.Ω/ℚ) (realQuadSqrt d) := by
  ext g; rw [IntermediateField.mem_fixingSubgroup_iff, MulAction.mem_stabilizer_iff]
  refine ⟨fun h ↦ h _ (IntermediateField.subset_adjoin _ _ rfl), fun h x hx ↦ ?_⟩
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy => obtain rfl : y = realQuadSqrt d := hy; exact h
  | algebraMap q => exact g.commutes q
  | add _ _ _ _ a b => exact (map_add g _ _).trans (congrArg₂ (· + ·) a b)
  | mul _ _ _ _ a b => exact (map_mul g _ _).trans (congrArg₂ (· * ·) a b)
  | inv _ _ a => exact (map_inv₀ g _).trans (congrArg Inv.inv a)

private lemma isOpen_realQuadFixingSubgroup (d : ℕ) : Fact (realQuadField d).fixingSubgroup.IsOpen := ⟨realQuadFixingSubgroup_eq_stabilizer d ▸ New.IsProGalois.isOpen_stabilizer (realQuadSqrt d)⟩
private lemma eq_ratPlace_of_mem {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) : v = New.ratPlace hp :=
  v.ext ((New.ratPlace hp).isMaximal.eq_of_le v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).symm

private lemma isGalois_realQuadField (d : ℕ) : IsGalois ℚ (realQuadField d) := by
  have : IsSplittingField ℚ (realQuadField d) (X ^ 2 - C (d : ℚ)) :=
    { splits' := by
        have hf : (X ^ 2 - C (d : ℚ)).map (algebraMap ℚ (realQuadField d)) = (X - C (realQuadSqrtMem d)) * (X - C (-realQuadSqrtMem d)) := by
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, eq_ratCast, Rat.cast_natCast, ← realQuadSqrtMem_sq d, C_pow, C_neg]; ring
        rw [hf]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
      adjoin_rootSet' := by
        rw [eq_top_iff]; rintro x -; obtain ⟨f, _, rfl⟩ := (IntermediateField.adjoin.powerBasis (isIntegral_realQuadSqrt d)).exists_eq_aeval x
        have hmem : realQuadSqrtMem d ∈ (X ^ 2 - C (d : ℚ)).rootSet (realQuadField d) := by rw [mem_rootSet_of_ne (monic_X_pow_sub_C (d : ℚ) two_ne_zero).ne_zero]; simp [realQuadSqrtMem_sq]
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem) (aeval_mem_adjoin_singleton ℚ (realQuadSqrtMem d)) }
  exact { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField (X ^ 2 - C (d : ℚ)) }

/-- If `p` splits completely in `K_d`, then the decomposition group of any place `A` of `New.Ω`
over `p` fixes `K_d` (equivalently `K_{d, 𝔭₁} ≃ ℚ_p`). -/
theorem decompGroup_le_fixingSubgroup_of_split {d p : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hp : p.Prime) (hp_ne : p ≠ d) (hsplit : p = 2 ∨ ∃ x : ZMod p, x ^ 2 = (d : ZMod p))
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    New.decompGroup Gal(New.Ω/ℚ) A ≤ (realQuadField d).fixingSubgroup := by
  let U := (realQuadField d).fixingSubgroup; have := isOpen_realQuadFixingSubgroup d; let L := New.fixedFieldOf U
  let e : realQuadField d ≃ₐ[ℚ] L := IntermediateField.equivOfEq (New.fixedFieldOf_fixingSubgroup _).symm
  have : IsGalois ℚ L := by have := isGalois_realQuadField d; exact IsGalois.of_algEquiv e
  obtain ⟨𝔭₁, 𝔭₂, hne, hp₁, hp₂, -, -, -⟩ := exists_split_primes_realQuadField hd hd8 hp hp_ne hsplit; obtain ⟨w, hw, hw_below⟩ := hA.exists_above (L := L)
  have hmul : {u : New.FinPlace L | u.below ℚ = v}.ncard * (w.asIdeal.ramificationIdx (𝓞 ℚ) * w.asIdeal.inertiaDeg (𝓞 ℚ)) = 2 := by rw [← hw_below, New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg, ← e.toLinearEquiv.finrank_eq, finrank_realQuadField_of_prime hd]
  have hrel := (hA.ramification_in_tower U hw).2.2; have hfin : {u : New.FinPlace L | u.below ℚ = v}.Finite := Set.finite_of_ncard_ne_zero fun h0 ↦ by simp [h0] at hmul
  let u₁ := New.FinPlace.comap e.symm.toRingHom 𝔭₁; let u₂ := New.FinPlace.comap e.symm.toRingHom 𝔭₂
  have hu_below : ∀ P : HeightOneSpectrum (𝓞 (realQuadField d)), (p : 𝓞 (realQuadField d)) ∈ P.asIdeal → (New.FinPlace.comap e.symm.toRingHom P).below ℚ = v := fun P hP ↦ (eq_ratPlace_of_mem hp hP).trans (eq_ratPlace_of_mem hp hv).symm
  have hu_ne : u₁ ≠ u₂ := fun h ↦ hne (HeightOneSpectrum.ext (Ideal.ext fun z ↦ by
    let y : 𝓞 L := NumberField.RingOfIntegers.mapRingHom e.toRingHom z
    have hy : ∀ P : HeightOneSpectrum (𝓞 (realQuadField d)), y ∈ (New.FinPlace.comap e.symm.toRingHom P).asIdeal ↔ z ∈ P.asIdeal := fun P ↦ by
      change NumberField.RingOfIntegers.mapRingHom e.symm.toRingHom y ∈ P.asIdeal ↔ z ∈ P.asIdeal; rw [show NumberField.RingOfIntegers.mapRingHom e.symm.toRingHom y = z from Subtype.ext (e.symm_apply_apply (z : realQuadField d))]
    exact (hy 𝔭₁).symm.trans ((iff_of_eq (congrArg (y ∈ ·.asIdeal) h)).trans (hy 𝔭₂))))
  have hge2 : 2 ≤ {u : New.FinPlace L | u.below ℚ = v}.ncard := by rw [← Set.ncard_pair hu_ne]; exact Set.ncard_le_ncard (Set.insert_subset_iff.mpr ⟨hu_below 𝔭₁ hp₁, Set.singleton_subset_iff.mpr (hu_below 𝔭₂ hp₂)⟩) hfin
  exact Subgroup.relIndex_eq_one.mp (by nlinarith : U.relIndex (New.decompGroup Gal(New.Ω/ℚ) A) = 1)

/-- Every prime `p ≠ d` is unramified in `K_d` when `d ≡ 1 (mod 8)`: its inertia groups fix `K_d`. -/
theorem inertiaGroup_le_fixingSubgroup_of_ne {d p : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    (hp : p.Prime) (hp_ne : p ≠ d)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    New.inertiaGroup Gal(New.Ω/ℚ) A ≤ (realQuadField d).fixingSubgroup := by
  intro s hs; by_contra hsU
  have hneg : s • realQuadSqrt d = -realQuadSqrt d := (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← smul_pow', realQuadSqrt_sq]; exact s.commutes (d : ℚ))).resolve_left fun h ↦ hsU ((realQuadFixingSubgroup_eq_stabilizer d).symm ▸ h)
  let ω : New.Ω := (1 + realQuadSqrt d) / 2; let m : ℕ := (d - 1) / 4
  have hω_val : A.valuation ω ≤ 1 := by
    by_contra! hlt
    have hω2 : ω ^ 2 = ω + (m : New.Ω) := by have hm : (4 : New.Ω) * (m : New.Ω) + 1 = (d : New.Ω) := by { exact_mod_cast (by omega : 4 * m + 1 = d) }; apply mul_left_cancel₀ (show (4 : New.Ω) ≠ 0 by norm_num); linear_combination realQuadSqrt_sq d - hm
    have hlt2 : A.valuation ω < A.valuation (ω ^ 2) := by rw [map_pow]; exact lt_self_pow₀ hlt one_lt_two
    rw [hω2] at hlt2; exact hlt2.not_ge ((A.valuation.map_add _ _).trans (max_le le_rfl (((A.valuation_le_one_iff _).mpr (natCast_mem A m)).trans hlt.le)))
  have hsω : s • ω - ω = -realQuadSqrt d := by have hs1 : s • (1 : New.Ω) = 1 := map_one s; have hs2 : s • (2 : New.Ω) = 2 := map_ofNat s 2; change s • ((1 + realQuadSqrt d) / 2) - (1 + realQuadSqrt d) / 2 = -realQuadSqrt d; rw [smul_div₀', smul_add, hneg, hs1, hs2]; ring
  have hlt_d : A.valuation d < 1 := by have h1 : A.valuation (realQuadSqrt d) < 1 := by { have := hs.2 ω hω_val; rwa [pow_one, hsω, Valuation.map_neg] at this }; rw [← realQuadSqrt_sq d, map_pow]; exact pow_lt_one₀ bot_le h1 two_ne_zero
  have hd_mem : (d : 𝓞 ℚ) ∈ v.asIdeal := hA.valuation_natCast_lt_one_iff.mp hlt_d
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.mpr (hp.coprime_iff_not_dvd.mpr fun h ↦ hp_ne ((hd.dvd_iff_eq hp.ne_one).mp h).symm) : IsCoprime (p : ℤ) (d : ℤ))
  have hab' : (a : 𝓞 ℚ) * (p : 𝓞 ℚ) + (b : 𝓞 ℚ) * (d : 𝓞 ℚ) = 1 := by exact_mod_cast hab
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (hab' ▸ Ideal.add_mem _ (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hd_mem)))

/-- The prime `d` ramifies in `K_d = ℚ(√d)`: the inertia group of any place `A` of `New.Ω` over
`d` is not contained in `Gal(New.Ω / K_d)`. -/
theorem exists_inertia_notMem_fixingSubgroup_at_d {d : ℕ} (hd : d.Prime) (hd8 : d % 8 = 1)
    {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (d : 𝓞 ℚ) ∈ v.asIdeal)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A v) :
    ∃ s ∈ New.inertiaGroup Gal(New.Ω/ℚ) A, s ∉ (realQuadField d).fixingSubgroup := by
  have _ := hd8; let U := (realQuadField d).fixingSubgroup; have := isOpen_realQuadFixingSubgroup d; let L := New.fixedFieldOf U
  let e : realQuadField d ≃ₐ[ℚ] L := IntermediateField.equivOfEq (New.fixedFieldOf_fixingSubgroup _).symm
  obtain ⟨w, hw, hw_below⟩ := hA.exists_above (L := L); have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_below.symm⟩
  have hval := HeightOneSpectrum.valuation_liesOver L v w (d : ℚ); have hv_d : v.valuation ℚ (d : ℚ) = WithZero.exp (-1) := eq_ratPlace_of_mem hd hv ▸ New.valuation_ratPlace hd
  have hsq : algebraMap ℚ L (d : ℚ) = (e (realQuadSqrtMem d)) ^ 2 := by rw [← map_pow, realQuadSqrtMem_sq]; exact (map_natCast e d).symm
  rw [hv_d, hsq, map_pow] at hval
  have he_ne : w.asIdeal.ramificationIdx (𝓞 ℚ) ≠ 1 := by have hlog := congrArg WithZero.log hval; rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul] at hlog; omega
  by_contra! hsub; exact he_ne ((hA.ramification_in_tower U hw).2.1 hsub)

end Lib.HilbertGalois.Rational