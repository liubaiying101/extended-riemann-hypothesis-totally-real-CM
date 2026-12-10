module

public import Lib.HilbertGalois.Rational.SplittingPrimes
import Lib.ClassField.Global.Chebotarev
import Lib.ClassField.Places.DecompositionCyclotomic
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Splitting primes at which every unit is a square

`exists_splittingPrime_sq` strengthens `Rational.exists_splittingPrime` (Dirichlet) by Chebotarev's
theorem `New.chebotarev`: there is a splitting prime `d` for `(N, ℓ, T)` such that every unit of
`𝓞 F` is a square modulo every prime of `F` above `d`.

The prime `d` is chosen so that a Frobenius at `d` fixes the `8 ℓ N T!`-th roots of unity and all
Galois conjugates of chosen square roots of a finite generating set of `(𝓞 F)ˣ`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Lib.HilbertGalois.Rational
  Polynomial New
open scoped NumberField nonZeroDivisors Pointwise

namespace Lib.HilbertGalois

/-- In a field of characteristic `p`, the solutions of `x ^ p = x` are the natural numbers. -/
private lemma exists_natCast_eq_of_pow_eq {k : Type*} [Field k] {p : ℕ} (hp : p.Prime) [CharP k p]
    {x : k} (hx : x ^ p = x) : ∃ n : ℕ, x = n := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hP0 : (X ^ p - X : k[X]) ≠ 0 := X_pow_sub_X_ne_zero hp.one_lt
  have hdeg : (X ^ p - X : k[X]).natDegree = p := natDegree_X_pow_sub_X hp.one_lt
  have hnat : ∀ n : ℕ, (n : k) ^ p = n := fun n ↦ by
    induction n with
    | zero => simp [hp.ne_zero]
    | succ m ih => rw [Nat.cast_succ, add_pow_char, ih, one_pow]
  let I : Finset k := (Finset.range p).image (Nat.cast : ℕ → k)
  have hIcard : I.card = p := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    exact CharP.natCast_injOn_Iio k p (by simpa using ha) (by simpa using hb) hab
  have hIsub : I ⊆ (X ^ p - X : k[X]).roots.toFinset := fun y hy ↦ by
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, hnat,
      sub_self]
  have hle : (X ^ p - X : k[X]).roots.toFinset.card ≤ I.card := by
    rw [hIcard]; exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdeg.le)
  have hx' : x ∈ (X ^ p - X : k[X]).roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, hx, sub_self]
  rw [← Finset.eq_of_subset_of_card_le hIsub hle] at hx'
  obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx'
  exact ⟨n, rfl⟩

/-- If `d` is a prime in the maximal ideal of `A` and `s ^ d ≡ s` modulo it, then `s` is congruent
to a natural number. -/
private lemma exists_natCast_val_sub_lt_one (A : ValuationSubring New.Ω) {d : ℕ} (hd : d.Prime)
    (hdA : A.valuation (d : New.Ω) < 1) {s : New.Ω} (hs : s ∈ A)
    (h : A.valuation (s ^ d - s) < 1) : ∃ n : ℕ, A.valuation (s - n) < 1 := by
  have hdk : ((d : ℕ) : IsLocalRing.ResidueField A) = 0 := by
    have h0 : IsLocalRing.residue A (d : A) = 0 :=
      (IsLocalRing.residue_eq_zero_iff _).mpr ((A.valuation_lt_one_iff _).mpr (by simpa using hdA))
    simpa using h0
  obtain ⟨c, hc⟩ := CharP.exists (IsLocalRing.ResidueField A)
  obtain rfl : c = d := ((Nat.dvd_prime hd).mp
    ((CharP.cast_eq_zero_iff (IsLocalRing.ResidueField A) c d).mp hdk)).resolve_left
      (CharP.char_ne_one (IsLocalRing.ResidueField A) c)
  have hx : (IsLocalRing.residue A ⟨s, hs⟩) ^ c = IsLocalRing.residue A ⟨s, hs⟩ := by
    rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      A.valuation_lt_one_iff]
    exact h
  obtain ⟨n, hn⟩ := exists_natCast_eq_of_pow_eq hd hx
  refine ⟨n, ?_⟩
  have h0 : IsLocalRing.residue A (⟨s, hs⟩ - (n : A)) = 0 := by
    rw [map_sub, map_natCast, hn, sub_self]
  simpa using (A.valuation_lt_one_iff _).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)

/-- Integral elements of `New.Ω` lie in every valuation subring. -/
private lemma mem_of_isIntegral (A : ValuationSubring New.Ω) {x : New.Ω} (hx : IsIntegral ℤ x) :
    x ∈ A :=
  New.Cohomology.algebraMap_ringOfIntegers_mem (K := New.Ω) A ⟨x, hx⟩

private lemma eq_ratPlace_of_natCast_mem {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 ℚ)}
    (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) : v = New.ratPlace hp :=
  v.ext ((New.ratPlace hp).isMaximal.eq_of_le v.isPrime.ne_top
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).symm

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- **Chebotarev splitting prime with square units.** There is a splitting prime `d` for
`(N, ℓ, T)` such that every unit of `𝓞 F` is a square modulo every prime of `F` above `d`. -/
theorem exists_splittingPrime_sq {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : ℓ.Prime) (T : ℕ) :
    ∃ d : ℕ, IsSplittingPrime N ℓ T d ∧
      ∀ (ε : (𝓞 F)ˣ) (v : New.FinPlace F), (d : 𝓞 F) ∈ v.asIdeal →
        ∃ x : 𝓞 F, (ε : 𝓞 F) - x ^ 2 ∈ v.asIdeal := by
  classical
  let M : ℕ := 8 * ℓ * N * T.factorial
  have hM0 : M ≠ 0 := by positivity [hℓ.pos, Nat.pos_of_ne_zero hN, Nat.factorial_pos T]
  have : NeZero M := ⟨hM0⟩
  let B : ℕ := max (max T N) ℓ
  have : NeZero (M * B.factorial) := ⟨Nat.mul_ne_zero hM0 (Nat.factorial_ne_zero B)⟩
  -- Square roots of a finite generating set of the units, and the `M`-th roots of unity.
  obtain ⟨S₀, hS, hS₀fin⟩ := (Submonoid.fg_iff _).mp (Monoid.FG.fg_top (M := (𝓞 F)ˣ))
  let S : Finset (𝓞 F)ˣ := hS₀fin.toFinset
  choose sq hsq using fun ε : (𝓞 F)ˣ ↦
    IsAlgClosed.exists_pow_nat_eq (algebraMap F New.Ω ((ε : 𝓞 F) : F)) two_pos
  let G₀ : Finset New.Ω := S.image sq ∪ nthRootsFinset M (1 : New.Ω)
  have hint (x : New.Ω) : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  -- The Galois-stable finite set of roots of `P` contains `G₀`.
  let P : ℚ[X] := ∏ x ∈ G₀, minpoly ℚ x
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ minpoly.ne_zero (hint x)
  have hG₀ : ∀ x ∈ G₀, x ∈ P.rootSet New.Ω := fun x hx ↦ by
    rw [mem_rootSet_of_ne hP0, map_prod]
    exact Finset.prod_eq_zero hx (minpoly.aeval ℚ x)
  have hstab : ∀ (g : Gal(New.Ω/ℚ)) (x : New.Ω), x ∈ P.rootSet New.Ω →
      g • x ∈ P.rootSet New.Ω := fun g x hx ↦ by
    rw [mem_rootSet_of_ne hP0] at hx ⊢
    rw [AlgEquiv.smul_def, aeval_algHom_apply, hx, map_zero]
  let L : IntermediateField ℚ New.Ω := IntermediateField.adjoin ℚ (P.rootSet New.Ω)
  have : Finite (P.rootSet New.Ω) := (rootSet_finite P New.Ω).to_subtype
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ ↦ hint x
  have hfix : ∀ σ ∈ L.fixingSubgroup, ∀ x ∈ P.rootSet New.Ω, σ x = x := fun σ hσ x hx ↦
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x (IntermediateField.subset_adjoin _ _ hx)
  obtain ⟨v, hvS, hvprime, A, hA, σ, hσW, hfrob, -⟩ :=
    New.chebotarev (K := ℚ) (W := (L.fixingSubgroup : Set Gal(New.Ω/ℚ)))
      (IntermediateField.fixingSubgroup_isOpen L) ⟨1, one_mem _⟩
      (New.finite_natCast_mem (K := ℚ) (M * B.factorial))
  have hvS' : ((M * B.factorial : ℕ) : 𝓞 ℚ) ∉ v.asIdeal := hvS
  have hd_mem : (v.q : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem v.asIdeal
  have hM_notin : (M : 𝓞 ℚ) ∉ v.asIdeal := fun h ↦
    hvS' (by rw [Nat.cast_mul]; exact Ideal.mul_mem_right _ _ h)
  have hB_lt : B < v.q := by
    by_contra hle
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hvprime.pos (not_lt.mp hle)
    have e : ((M * B.factorial : ℕ) : 𝓞 ℚ) = (M : 𝓞 ℚ) * ((v.q : 𝓞 ℚ) * (c : 𝓞 ℚ)) := by
      rw [hc]; push_cast; ring
    exact hvS' (e ▸ Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hd_mem))
  have hmodM : (v.q : ZMod M) = 1 := by
    have h1 : (New.cyclotomicCharMod New.Ω M σ).val = ((1 : ℕ) : ZMod M) :=
      New.cyclotomicCharMod_eq_iff.mpr fun ζ hζ ↦ by
        rw [pow_one, AlgEquiv.smul_def]
        exact hfix σ hσW ζ (hG₀ ζ (Finset.mem_union_right _
          ((mem_nthRootsFinset (Nat.pos_of_ne_zero hM0) _).mpr hζ)))
    rw [hfrob.cyclotomicCharMod_eq (hA.valuation_natCast_eq_one_iff.mpr hM_notin)] at h1
    simpa using h1
  have hmod : ∀ {k : ℕ}, k ∣ M → (v.q : ZMod k) = 1 := fun {k} hk ↦ by
    simpa using (ZMod.natCast_eq_natCast_iff v.q 1 k).mpr
      (((ZMod.natCast_eq_natCast_iff v.q 1 M).mp (by simpa using hmodM)).of_dvd hk)
  have h8 : v.q % 8 = 1 := by
    simpa [Nat.ModEq] using (ZMod.natCast_eq_natCast_iff v.q 1 8).mp
      (by simpa using hmod (k := 8) ⟨ℓ * N * T.factorial, by ring⟩)
  have hodd : ∀ p : ℕ, p.Prime → Odd p → (p ≤ T ∨ p ∣ N) →
      ∃ x : ZMod p, x ^ 2 = (v.q : ZMod p) := fun p hp _ hpTN ↦ ⟨1, by
    rw [one_pow, eq_comm]
    rcases hpTN with hpT | hpN
    · exact hmod ⟨8 * ℓ * N * (T.factorial / p), by
        rw [show M = 8 * ℓ * N * (p * (T.factorial / p)) by
          rw [Nat.mul_div_cancel' (Nat.dvd_factorial hp.pos hpT)]]; ring⟩
    · exact hmod ⟨8 * ℓ * (N / p) * T.factorial, by
        rw [show M = 8 * ℓ * (p * (N / p)) * T.factorial by
          rw [Nat.mul_div_cancel' hpN]]; ring⟩⟩
  have hsplit : IsSplittingPrime N ℓ T v.q :=
    ⟨hvprime, lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hB_lt, h8,
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hN)
        (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hB_lt),
      (lt_of_le_of_lt (le_max_right _ _) hB_lt).ne',
      ⟨1, by rw [one_pow, eq_comm]; exact hmod ⟨8 * N * T.factorial, by ring⟩⟩, hodd⟩
  refine ⟨v.q, hsplit, fun ε v' hv' ↦ ?_⟩
  -- A place of `New.Ω` over `v'` is a Galois translate of `A`.
  have hA' : New.IsPlaceOver (New.placeOver v') v' := v'.isPlaceOver_placeOver
  have hbelow : v'.below ℚ = v := by
    rw [eq_ratPlace_of_natCast_mem hvprime hd_mem]
    exact eq_ratPlace_of_natCast_mem hvprime (by
      change algebraMap (𝓞 ℚ) (𝓞 F) (v.q : 𝓞 ℚ) ∈ v'.asIdeal; rwa [map_natCast])
  obtain ⟨g, hg⟩ := hA.exists_smul Gal(New.Ω/ℚ) (hbelow ▸ hA'.isPlaceOver_below)
  have hd' : (New.placeOver v').valuation ((v.q : ℕ) : New.Ω) < 1 :=
    hA'.valuation_natCast_lt_one_iff.mpr hv'
  have key : ∀ η ∈ S, ∃ x : 𝓞 F, (η : 𝓞 F) - x ^ 2 ∈ v'.asIdeal := fun η hη ↦ by
    have hs_int : IsIntegral ℤ (sq η) :=
      IsIntegral.of_pow two_pos (by rw [hsq]; exact map_isIntegral_int _ (η : 𝓞 F).2)
    have hx₀_int : IsIntegral ℤ (g⁻¹ • sq η) := map_isIntegral_int g⁻¹ hs_int
    have hσx₀ : σ (g⁻¹ • sq η) = g⁻¹ • sq η := hfix σ hσW _
      (hstab g⁻¹ _ (hG₀ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem sq hη))))
    have hA_lt : A.valuation ((g⁻¹ • sq η) ^ v.q - g⁻¹ • sq η) < 1 := by
      have h := hfrob.2 _ ((A.valuation_le_one_iff _).mpr (mem_of_isIntegral A hx₀_int))
      rwa [AlgEquiv.smul_def, hσx₀, Valuation.map_sub_swap] at h
    have hA'_lt : (New.placeOver v').valuation (sq η ^ v.q - sq η) < 1 := by
      have e : sq η ^ v.q - sq η = g • ((g⁻¹ • sq η) ^ v.q - g⁻¹ • sq η) := by
        rw [smul_sub, smul_pow', smul_inv_smul]
      rw [← hg, e]; exact (New.smul_apply_smul_lt_one_iff g).mpr hA_lt
    obtain ⟨n, hn⟩ := exists_natCast_val_sub_lt_one _ hvprime hd' (mem_of_isIntegral _ hs_int)
      hA'_lt
    refine ⟨(n : 𝓞 F), (hA' _).mp ?_⟩
    have hval : (New.placeOver v').valuation (sq η + n) ≤ 1 :=
      ((New.placeOver v').valuation_le_one_iff _).mpr
        (add_mem (mem_of_isIntegral _ hs_int) (natCast_mem _ n))
    have hfac : algebraMap F New.Ω (((η : 𝓞 F) - (n : 𝓞 F) ^ 2 : 𝓞 F) : F) =
        (sq η - n) * (sq η + n) := by
      push_cast; linear_combination -(hsq η)
    rw [hfac, map_mul]
    exact (mul_le_mul_of_nonneg_left hval zero_le).trans_lt (by rwa [mul_one])
  have hε : ε ∈ Submonoid.closure S₀ := hS ▸ Submonoid.mem_top ε
  induction hε using Submonoid.closure_induction with
  | mem η hη => exact key η (hS₀fin.mem_toFinset.mpr hη)
  | one => exact ⟨1, by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
    refine ⟨x * y, ?_⟩
    have e : ((a * b : (𝓞 F)ˣ) : 𝓞 F) - (x * y) ^ 2 =
        (a : 𝓞 F) * ((b : 𝓞 F) - y ^ 2) + y ^ 2 * ((a : 𝓞 F) - x ^ 2) := by push_cast; ring
    rw [e]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ hx)

end Lib.HilbertGalois
