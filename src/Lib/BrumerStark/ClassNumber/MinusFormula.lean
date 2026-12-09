module

public import Lib.BrumerStark.ClassNumber.SmoothedZetaLeading
import Lib.Adelic.Adeles.Basic
import Lib.Speed
import Mathlib.Algebra.Order.Star.Rat
import Mathlib.RingTheory.DedekindDomain.Instances
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Analytic Minus Class Number Formula (Dasgupta–Kakde Lemma 2.1)

Formalizes Dasgupta–Kakde (2023), Lemma 2.1:
* Exact real and rational identities for `∏_{χ odd} L_{∅,T}(χ, 0)` in terms of
  `2^{[H⁺ : ℚ] - 1} · #Cl^T(H) / #Cl^T(H⁺)`, valid for all primes (including the dyadic `2`-part
  `padicValRat_two_of_prod_odd_smoothedLValueT_empty`);
* Odd-prime splitting `#Cl^T(H)_p = #Cl^T(H⁺)_p · #Cl^T(H)_p⁻`;
* Exact `p`-adic cardinality formula `#(Cl^T(H)_p⁻) = |∏_{χ odd} L_{∅,T}(χ, 0)|_p⁻¹` for every odd
  prime `p`, together with its `DKSData` and `S`-smoothed variants.
-/

@[expose] public section

noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  TauCeti.GlobalNumberFields
open scoped NumberField

namespace Lib.BrumerStark.ClassNumber

section RayClassParts

variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H]

/-- The `p`-primary subgroup `Cl^T(H)_p` of `RayClassGroup (smoothingModulusT F H T)`. -/
def rayClassPPrimary (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) :
    Subgroup (RayClassGroup (smoothingModulusT F H T)) where
  carrier := {x | ∃ n : ℕ, x ^ (p ^ n) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, mul_comm (p ^ m), pow_mul, hn, one_pow]
  inv_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

/-- The `p`-primary plus subgroup `Cl^T(H)_p⁺` fixed by complex conjugation. -/
def rayClassPlusP (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) :
    Subgroup (RayClassGroup (smoothingModulusT F H T)) where
  carrier := {x | (∃ n : ℕ, x ^ (p ^ n) = 1) ∧ rayClassAutT T (cmConjAut F H) x = x}
  one_mem' := ⟨⟨0, by simp⟩, map_one _⟩
  mul_mem' := by
    rintro x y ⟨hx, hxc⟩ ⟨hy, hyc⟩
    exact ⟨(rayClassPPrimary F H T p).mul_mem hx hy, by rw [map_mul, hxc, hyc]⟩
  inv_mem' := by
    rintro x ⟨hx, hxc⟩
    exact ⟨(rayClassPPrimary F H T p).inv_mem hx, by rw [map_inv, hxc]⟩

/-- The `p`-primary minus subgroup `Cl^T(H)_p⁻` inverted by complex conjugation. -/
def rayClassMinusP (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) :
    Subgroup (RayClassGroup (smoothingModulusT F H T)) where
  carrier := {x | (∃ n : ℕ, x ^ (p ^ n) = 1) ∧ rayClassAutT T (cmConjAut F H) x = x⁻¹}
  one_mem' := ⟨⟨0, by simp⟩, by rw [map_one, inv_one]⟩
  mul_mem' := by
    rintro x y ⟨hx, hxc⟩ ⟨hy, hyc⟩
    exact ⟨(rayClassPPrimary F H T p).mul_mem hx hy, by
      rw [map_mul, hxc, hyc, mul_inv_rev, mul_comm]⟩
  inv_mem' := by
    rintro x ⟨hx, hxc⟩
    exact ⟨(rayClassPPrimary F H T p).inv_mem hx, by rw [map_inv, hxc]⟩

/-- The `p`-primary subgroup of a totally real field's `T`-smoothed ray class group. -/
def rayClassPPrimaryReal (K : Type) [Field K] [NumberField K] [Algebra F K]
    (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) :
    Subgroup (RayClassGroup (smoothingModulusT F K T)) where
  carrier := {x | ∃ n : ℕ, x ^ (p ^ n) = 1}
  one_mem' := ⟨0, by simp⟩
  mul_mem' := by
    rintro x y ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [mul_pow, pow_add, pow_mul, hm, one_pow, one_mul, mul_comm (p ^ m), pow_mul, hn, one_pow]
  inv_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [inv_pow, hn, inv_one]⟩

end RayClassParts

private theorem absNorm_gt_one {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : 1 < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact w.isPrime.ne_top
  omega

private theorem exists_pow_sq_eq {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : G} {n : ℕ} (hx : x ^ (p ^ n) = 1) : ∃ m : ℕ, (x ^ m) ^ 2 = x ∧ (x ^ m) ^ (p ^ n) = 1 := by
  obtain ⟨k, hk⟩ := (Nat.Prime.odd_of_ne_two Fact.out hp).pow (n := n); refine ⟨k + 1, ?_, by rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]⟩
  calc (x ^ (k + 1)) ^ 2 = x ^ (2 * k + 1 + 1) := by rw [← pow_mul, show 2 * k + 1 + 1 = (k + 1) * 2 by omega]
    _ = x ^ (p ^ n) * x := by rw [← hk, pow_succ]
    _ = x := by rw [hx, one_mul]

private theorem eq_one_of_sq_eq_one {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : G} (hx2 : x ^ 2 = 1) {n : ℕ} (hxn : x ^ (p ^ n) = 1) : x = 1 := by
  obtain ⟨m, hm, _⟩ := exists_pow_sq_eq hp hxn; rw [← hm, ← pow_mul, mul_comm, pow_mul, hx2, one_pow]

private theorem card_sylow_eq_pPrimary {G : Type*} [CommGroup G] [Finite G] (p : ℕ) [Fact p.Prime] (P : Subgroup G) (hP : P.carrier = {x : G | ∃ n : ℕ, x ^ (p ^ n) = 1}) : Nat.card P = p ^ padicValNat p (Nat.card G) := by
  obtain ⟨S⟩ := Sylow.nonempty (G := G) (p := p); have : Unique (Sylow p G) := S.unique_of_normal inferInstance
  have hSP : (S : Subgroup G) = P := by
    ext x; change x ∈ (S : Subgroup G) ↔ x ∈ P.carrier; rw [hP, Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ let ⟨k, hk⟩ := S.isPGroup ⟨x, hx⟩; ⟨k, congr_arg Subtype.val hk⟩, fun ⟨n, hn⟩ ↦ ?_⟩
    have hz : IsPGroup p (Subgroup.zpowers x) := fun ⟨y, hy⟩ ↦ by obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy; exact ⟨n, Subtype.ext <| by change (x ^ k) ^ (p ^ n) = 1; rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hn, one_zpow]⟩
    obtain ⟨S', hS'⟩ := hz.exists_le_sylow; exact (Subsingleton.elim S' S ▸ hS') (Subgroup.mem_zpowers x)
  rw [← hSP, S.card_eq_multiplicity, Nat.factorization_def _ Fact.out, Nat.padicValNat_def]

section MinusFormula
variable (F H : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Field H] [NumberField H] [NumberField.IsCMField H] [Algebra F H] [IsAbelianGalois F H]

private theorem exists_rat_prod_odd_smoothedLValueT_empty_aux (T : Finset (HeightOneSpectrum (𝓞 F))) (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    ∃ q : ℚ, (q : ℂ) = (∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) ∧ |q| = (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) * (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) / (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) := by
  refine ⟨(NumberField.classNumber H : ℚ) / (NumberField.classNumber (cmMaximalReal F H) : ℚ) * (2 : ℚ) ^ Module.finrank ℚ (cmMaximalReal F H) / ((hasseUnitIndex H : ℚ) * (NumberField.Units.torsionOrder H : ℚ)) * ((∏ w ∈ primesAboveFinset F H T, ((1 : ℚ) - (Ideal.absNorm w.asIdeal : ℚ))) / (∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T, ((1 : ℚ) - (Ideal.absNorm w.asIdeal : ℚ)))), ?_, ?_⟩
  · rw [prod_odd_smoothedLValueT_empty_eq F H T, meromorphicTrailingCoeffAt_dedekindZetaC_div_cmMaximalReal_zero F H, prod_odd_heckeLContinued_zero_eq_classNumber_ratio F H]; push_cast; rfl
  · have hUnramPlus : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 (cmMaximalReal F H)) v.asIdeal := fun v hv Q hQp _ ↦ by
      obtain ⟨⟨P, hPp, _⟩⟩ := (inferInstance : Nonempty (Q.primesOver (𝓞 H))); have : Algebra.IsUnramifiedAt (𝓞 F) P := hT_unram v hv P hPp (Ideal.LiesOver.trans P Q v.asIdeal); exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 F) Q P
    have h_abs : ∀ {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)), |(1 : ℚ) - (Ideal.absNorm w.asIdeal : ℚ)| = ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ) := fun w ↦ by
      have hw := absNorm_gt_one w; rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hw.le)), neg_sub]; exact_mod_cast (Int.ofNat_sub hw.le).symm
    have hH : (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) * ((smoothUnitsT F H T).index : ℚ) = (NumberField.classNumber H : ℚ) * ∏ w ∈ primesAboveFinset F H T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ) := by exact_mod_cast card_rayClassGroup_smoothingModulusT_mul_index F H T hT_unram
    have hP : (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) * ((smoothUnitsT F (cmMaximalReal F H) T).index : ℚ) = (NumberField.classNumber (cmMaximalReal F H) : ℚ) * ∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ) := by exact_mod_cast card_rayClassGroup_smoothingModulusT_mul_index F (cmMaximalReal F H) T hUnramPlus
    have hU : (2 : ℚ) * ((smoothUnitsT F H T).index : ℚ) = (hasseUnitIndex H : ℚ) * (NumberField.Units.torsionOrder H : ℚ) * ((smoothUnitsT F (cmMaximalReal F H) T).index : ℚ) := by exact_mod_cast two_mul_index_smoothUnitsT_eq F H T hT_cond1
    have hprodP_ne : (∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun w _ ↦ Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_iff_lt.mpr (absNorm_gt_one w))
    have hclP_ne : (NumberField.classNumber (cmMaximalReal F H) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.classNumber_ne_zero _)
    have hQ_ne : (hasseUnitIndex H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hasseUnitIndex_pos H).ne'
    have hw_ne : (NumberField.Units.torsionOrder H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NumberField.Units.torsionOrder_ne_zero H)
    have hcardP_ne : (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hindP_ne : ((smoothUnitsT F (cmMaximalReal F H) T).index : ℚ) ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hP; exact mul_ne_zero hclP_ne hprodP_ne hP.symm
    have h2g : (2 : ℚ) ^ Module.finrank ℚ (cmMaximalReal F H) = 2 * (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) := by rw [← pow_succ', Nat.sub_add_cancel Module.finrank_pos]
    simp only [abs_mul, abs_div, abs_pow, abs_two, Finset.abs_prod, Nat.abs_cast, h_abs]
    rw [h2g, show (NumberField.classNumber H : ℚ) / (NumberField.classNumber (cmMaximalReal F H) : ℚ) * (2 * (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1)) / ((hasseUnitIndex H : ℚ) * (NumberField.Units.torsionOrder H : ℚ)) * ((∏ w ∈ primesAboveFinset F H T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ)) / (∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ))) = ((NumberField.classNumber H : ℚ) * ∏ w ∈ primesAboveFinset F H T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ)) * (2 * (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1)) / ((NumberField.classNumber (cmMaximalReal F H) : ℚ) * (∏ w ∈ primesAboveFinset F (cmMaximalReal F H) T, ((Ideal.absNorm w.asIdeal - 1 : ℕ) : ℚ)) * ((hasseUnitIndex H : ℚ) * (NumberField.Units.torsionOrder H : ℚ))) by ring, ← hH, ← hP, show (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) * ((smoothUnitsT F H T).index : ℚ) * (2 * (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1)) = (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) * (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) * (2 * ((smoothUnitsT F H T).index : ℚ)) by ring, hU]
    field_simp

/-- Exact archimedean magnitude of `∏_{χ odd} L_{∅,T}(χ, 0)` (holds unconditionally for all primes,
providing a route-invariant base for both odd `p` and the dyadic `2`-part):
`|∏_{χ odd} L_{∅,T}(χ, 0)| = 2^{[H⁺ : ℚ] - 1} · #Cl^T(H) / #Cl^T(H⁺)`. -/
theorem norm_prod_odd_smoothedLValueT_empty (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    ‖∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ‖ = (2 : ℝ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) * (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℝ) / (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℝ) := by
  obtain ⟨q, hq, habs⟩ := exists_rat_prod_odd_smoothedLValueT_empty_aux F H T hT_unram hT_cond1; rw [← hq, Complex.norm_ratCast, ← Rat.cast_abs, habs]; push_cast; rfl

/-- Rationality and exact rational absolute value of `∏_{χ odd} L_{∅,T}(χ, 0)` (DK Lemma 2.1). -/
theorem exists_rat_prod_odd_smoothedLValueT_empty (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T) :
    ∃ q : ℚ, (q : ℂ) = (∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) ∧ |q| = (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) * (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) / (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) :=
  exists_rat_prod_odd_smoothedLValueT_empty_aux F H T hT_unram hT_cond1

/-- Clean base for the dyadic `2`-part: exact `2`-adic valuation of the rational odd `L`-product
`∏_{χ odd} L_{∅,T}(χ, 0)`. -/
theorem padicValRat_two_of_prod_odd_smoothedLValueT_empty (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T) {q : ℚ} (hq : (q : ℂ) = ∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) :
    padicValRat 2 q = ((Module.finrank ℚ (cmMaximalReal F H) - 1 : ℕ) : ℤ) + (padicValNat 2 (Nat.card (RayClassGroup (smoothingModulusT F H T))) : ℤ) - (padicValNat 2 (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T))) : ℤ) := by
  obtain ⟨q', hq', habs⟩ := exists_rat_prod_odd_smoothedLValueT_empty F H T hT_unram hT_cond1; obtain rfl : q = q' := Rat.cast_injective (hq.trans hq'.symm)
  have hq_abs : padicValRat 2 q = padicValRat 2 |q| := by rcases abs_choice q with h | h <;> simp [h]
  have hcH_ne : (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcP_ne : (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2pow_ne : (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) ≠ 0 := by positivity
  rw [hq_abs, habs, padicValRat.div (mul_ne_zero h2pow_ne hcH_ne) hcP_ne, padicValRat.mul h2pow_ne hcH_ne, show (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) = ((2 ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) : ℕ) : ℚ) by push_cast; rfl, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat, Nat.multiplicity_pow, Nat.multiplicity_self (by norm_num), mul_one, ← Nat.padicValNat_def, ← Nat.padicValNat_def]

/-- For every odd prime `p`, `#Cl^T(H)_p = #Cl^T(H)_p⁺ · #Cl^T(H)_p⁻`. -/
theorem card_rayClassPPrimary_eq_mul_plus_minus (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (rayClassPPrimary F H T p) = Nat.card (rayClassPlusP F H T p) * Nat.card (rayClassMinusP F H T p) := by
  let _ := ‹IsAbelianGalois F H›
  let c := rayClassAutT T (cmConjAut F H)
  have hcc : ∀ x, c (c x) = x := fun x ↦ by dsimp only [c]; rw [← MonoidHom.comp_apply, ← rayClassAutT_mul, cmConjAut_mul_self, rayClassAutT_one]; rfl
  let φ : rayClassPlusP F H T p × rayClassMinusP F H T p → rayClassPPrimary F H T p := fun ⟨a, b⟩ ↦ ⟨a.1 * b.1, (rayClassPPrimary F H T p).mul_mem a.2.1 b.2.1⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_, fun ⟨x, n, hx⟩ ↦ ?_⟩
    · have h' : (a₁ : RayClassGroup (smoothingModulusT F H T)) * (b₁ : RayClassGroup _) = (a₂ : RayClassGroup _) * (b₂ : RayClassGroup _) := congr_arg Subtype.val h
      let a := (a₁ : RayClassGroup (smoothingModulusT F H T)) * (a₂ : RayClassGroup _)⁻¹; let b := (b₁ : RayClassGroup (smoothingModulusT F H T)) * (b₂ : RayClassGroup _)⁻¹
      have hab : a * b = 1 := by calc a * b = ((a₁ : RayClassGroup _) * (b₁ : RayClassGroup _)) * ((a₂ : RayClassGroup _) * (b₂ : RayClassGroup _))⁻¹ := by dsimp only [a, b]; rw [mul_inv_rev]; ac_rfl
        _ = 1 := by rw [h', mul_inv_cancel]
      have ha_eq_b : a = b := by
        have h1 : c a = c b⁻¹ := congr_arg c (eq_inv_of_mul_eq_one_left hab); have ha : c a = a := by dsimp only [a, c]; rw [map_mul, map_inv, a₁.2.2, a₂.2.2]
        have hb : c b = b⁻¹ := by dsimp only [b, c]; rw [map_mul, map_inv, b₁.2.2, b₂.2.2, inv_inv, mul_inv_rev, inv_inv, mul_comm]
        rwa [ha, map_inv, hb, inv_inv] at h1
      obtain ⟨n, hn⟩ := (rayClassPPrimary F H T p).mul_mem a₁.2.1 ((rayClassPPrimary F H T p).inv_mem a₂.2.1)
      have ha1 := eq_one_of_sq_eq_one hp (show a ^ 2 = 1 by rw [pow_two]; nth_rw 2 [ha_eq_b]; exact hab) hn
      ext <;> [exact eq_of_mul_inv_eq_one ha1; exact eq_of_mul_inv_eq_one (ha_eq_b.symm.trans ha1)]
    · obtain ⟨m, hm, hmn⟩ := exists_pow_sq_eq hp hx; let y := x ^ m; have hcy : (c y) ^ (p ^ n) = 1 := by rw [← map_pow, hmn, map_one]
      refine ⟨⟨⟨y * c y, ⟨n, by rw [mul_pow, hmn, hcy, one_mul]⟩, by dsimp only [c]; rw [map_mul, hcc, mul_comm]⟩, ⟨y * (c y)⁻¹, ⟨n, by rw [mul_pow, inv_pow, hmn, hcy, inv_one, one_mul]⟩, by dsimp only [c]; rw [map_mul, map_inv, hcc, mul_inv_rev, inv_inv, mul_comm]⟩⟩, Subtype.ext ?_⟩
      change y * c y * (y * (c y)⁻¹) = x; calc y * c y * (y * (c y)⁻¹) = y ^ 2 * (c y * (c y)⁻¹) := by rw [pow_two]; ac_rfl
        _ = x := by rw [hm, mul_inv_cancel, mul_one]
  rw [← Nat.card_prod]; exact (Nat.card_eq_of_bijective φ hbij).symm

omit [IsAbelianGalois F H] in
private theorem finrank_cmMaximalReal_top : Module.finrank (cmMaximalReal F H) H = 2 := by
  have hne : cmConjAut F H ≠ 1 := fun h ↦ NumberField.IsCMField.complexConj_ne_one H (AlgEquiv.ext fun x ↦ AlgEquiv.congr_fun h x)
  rw [cmMaximalReal, IntermediateField.finrank_fixedField_eq_card, Nat.card_zpowers, orderOf_eq_prime_iff.mpr ⟨by rw [pow_two, cmConjAut_mul_self], hne⟩]

private theorem algebraMap_intNorm_cmMaximalReal (x : 𝓞 H) : algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H) (Algebra.intNorm (𝓞 (cmMaximalReal F H)) (𝓞 H) x) = x * RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv x := by
  classical
  have : Algebra.IsQuadraticExtension (cmMaximalReal F H) H := ⟨finrank_cmMaximalReal_top F H⟩
  let cPlus : H ≃ₐ[cmMaximalReal F H] H := { (cmConjAut F H).toRingEquiv with commutes' := fun y ↦ y.2 ⟨cmConjAut F H, Subgroup.mem_zpowers _⟩ }
  have hc_ne : cPlus ≠ 1 := fun h ↦ NumberField.IsCMField.complexConj_ne_one H (AlgEquiv.ext fun z ↦ AlgEquiv.congr_fun h z)
  have huniv : (Finset.univ : Finset (H ≃ₐ[cmMaximalReal F H] H)) = {1, cPlus} := (Finset.eq_univ_of_card _ (by rw [Finset.card_pair hc_ne.symm, ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]; exact (finrank_cmMaximalReal_top F H).symm)).symm
  apply NumberField.RingOfIntegers.coe_injective; change algebraMap (cmMaximalReal F H) H (algebraMap (𝓞 (cmMaximalReal F H)) (cmMaximalReal F H) (Algebra.intNorm (𝓞 (cmMaximalReal F H)) (𝓞 H) x)) = (x : H) * cmConjAut F H (x : H)
  rw [Algebra.algebraMap_intNorm (L := H), Algebra.norm_eq_prod_automorphisms, huniv, Finset.prod_pair hc_ne.symm]; rfl

private theorem map_relNorm_cmMaximalReal (I : Ideal (𝓞 H)) : (Ideal.relNorm (𝓞 (cmMaximalReal F H)) I).map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)) = I * I.map (RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv).toRingHom := by
  let R := 𝓞 (cmMaximalReal F H); let S := 𝓞 H; let cO := (RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv).toRingHom
  refine Ideal.eq_of_localization_maximal fun Q hQ ↦ ?_
  have hQ0 : Q ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField H); let P := Q.under R; have hP : P.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal Q
  have : NeZero P := ⟨fun h ↦ by have : Q.LiesOver (⊥ : Ideal R) := ⟨h.symm⟩; exact hQ0 (Ideal.eq_bot_of_liesOver_bot R Q)⟩
  let Rₚ := Localization.AtPrime P; let P' := Algebra.algebraMapSubmonoid S P.primeCompl; let Sₚ := Localization P'
  have hP'le : P' ≤ Q.primeCompl.comap (RingHom.id S) := by rintro _ ⟨r, hr, rfl⟩ hm; exact hr (Ideal.mem_comap.mp hm)
  have hfQ : (IsLocalization.map (Localization.AtPrime Q) (RingHom.id S) hP'le).comp (algebraMap S Sₚ) = algebraMap S (Localization.AtPrime Q) := IsLocalization.map_comp _
  suffices hloc : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) = (I * I.map cO).map (algebraMap S Sₚ) by rw [← hfQ, ← Ideal.map_map, ← Ideal.map_map, hloc]
  obtain ⟨⟨x, s⟩, hgen⟩ := IsLocalization.mk'_surjective P' (Submodule.IsPrincipal.generator (I.map (algebraMap S Sₚ))); dsimp only at hgen; let J : Ideal S := Ideal.span {x}
  have hu : IsUnit (IsLocalization.mk' Sₚ (1 : S) s) := ⟨⟨IsLocalization.mk' Sₚ 1 s, algebraMap S Sₚ s.1, by rw [IsLocalization.mk'_spec, map_one], by rw [mul_comm, IsLocalization.mk'_spec, map_one]⟩, rfl⟩
  have hIJ : J.map (algebraMap S Sₚ) = I.map (algebraMap S Sₚ) := by rw [← (I.map (algebraMap S Sₚ)).span_singleton_generator, ← hgen, IsLocalization.mk'_eq_mul_mk'_one, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_mul_right_unit hu]
  have hc_sub : P' ≤ P'.comap cO := by rintro _ ⟨r, hr, rfl⟩; exact ⟨r, hr, Subtype.ext ((r : cmMaximalReal F H).2 ⟨cmConjAut F H, Subgroup.mem_zpowers _⟩).symm⟩
  have hcSₚ : (IsLocalization.map Sₚ cO hc_sub).comp (algebraMap S Sₚ) = (algebraMap S Sₚ).comp cO := IsLocalization.map_comp hc_sub
  have hN_IJ : (Ideal.relNorm R I).map (algebraMap R Rₚ) = (Ideal.relNorm R J).map (algebraMap R Rₚ) := by simp_rw [← Ideal.spanNorm_eq]; rw [← Ideal.spanIntNorm_localization R I P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ, ← Ideal.spanIntNorm_localization R J P.primeCompl P.primeCompl_le_nonZeroDivisors Sₚ, hIJ]
  have hN_map : ((Ideal.relNorm R I).map (algebraMap R S)).map (algebraMap S Sₚ) = ((Ideal.relNorm R J).map (algebraMap R S)).map (algebraMap S Sₚ) := by rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq R S Sₚ, IsScalarTower.algebraMap_eq R Rₚ Sₚ, ← Ideal.map_map, hN_IJ, Ideal.map_map, ← IsScalarTower.algebraMap_eq R Rₚ Sₚ, IsScalarTower.algebraMap_eq R S Sₚ, ← Ideal.map_map]
  have hNJ : (Ideal.relNorm R J).map (algebraMap R S) = J * J.map cO := by rw [Ideal.relNorm_singleton, Ideal.map_span, Set.image_singleton, algebraMap_intNorm_cmMaximalReal F H x, ← Ideal.span_singleton_mul_span_singleton, Ideal.map_span, Set.image_singleton]; rfl
  rw [hN_map, hNJ, Ideal.map_mul, Ideal.map_mul, hIJ, Ideal.map_map, ← hcSₚ, ← Ideal.map_map, hIJ, Ideal.map_map, hcSₚ, ← Ideal.map_map]

omit [IsAbelianGalois F H] in
private theorem map_rayIdealT_cmMaximalReal (T : Finset (HeightOneSpectrum (𝓞 F))) : (smoothingModulusT F (cmMaximalReal F H) T).finitePart.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)) = (smoothingModulusT F H T).finitePart := by
  classical
  change Ideal.map _ (∏ v ∈ T, rayIdeal F (cmMaximalReal F H) v) = ∏ v ∈ T, rayIdeal F H v
  induction T using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top, Ideal.map_top]
  | insert v s hv ih => rw [Finset.prod_insert hv, Ideal.map_mul, ih, Finset.prod_insert hv]; congr 1; rw [rayIdeal, rayIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]

private def rayClassExt (T : Finset (HeightOneSpectrum (𝓞 F))) : RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T) →* RayClassGroup (smoothingModulusT F H T) :=
  let 𝔪P := smoothingModulusT F (cmMaximalReal F H) T; let 𝔪 := smoothingModulusT F H T
  let f : integralIdealsPrimeTo 𝔪P →* integralIdealsPrimeTo 𝔪 :=
    { toFun := fun I ↦ ⟨I.1.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)), by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; obtain ⟨hIne, hIsup⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
        refine ⟨mt (Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective (𝓞 (cmMaximalReal F H)) (𝓞 H))).mp hIne, ?_⟩
        rw [← map_rayIdealT_cmMaximalReal F H T, ← Ideal.map_sup, hIsup, Ideal.map_top]⟩
      map_one' := Subtype.ext (by simp [Ideal.one_eq_top, Ideal.map_top])
      map_mul' := fun _ _ ↦ Subtype.ext (Ideal.map_mul _ _ _) }
  idealClassLift ((idealClass 𝔪).comp f) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ; rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨algebraMap _ _ α, ?_, fun w hw ↦ by simp [𝔪, smoothingModulusT] at hw, ?_⟩
    · rw [← map_one (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)), ← map_sub, ← map_rayIdealT_cmMaximalReal F H T]; exact Ideal.mem_map_of_mem _ hα1
    · change Ideal.map _ (J : Ideal (𝓞 (cmMaximalReal F H))) = Ideal.span {algebraMap _ _ α}; rw [hspan, Ideal.map_span, Set.image_singleton]

private def rayClassNorm (T : Finset (HeightOneSpectrum (𝓞 F))) : RayClassGroup (smoothingModulusT F H T) →* RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T) :=
  let 𝔪P := smoothingModulusT F (cmMaximalReal F H) T; let 𝔪 := smoothingModulusT F H T
  let f : integralIdealsPrimeTo 𝔪 →* integralIdealsPrimeTo 𝔪P :=
    { toFun := fun I ↦ ⟨Ideal.relNorm (𝓞 (cmMaximalReal F H)) I.1, by
        rw [Modulus.mem_integralIdealsPrimeTo, Modulus.isCoprimeTo_iff_sup_eq_top]; obtain ⟨hIne, hIsup⟩ := Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp I.2)
        refine ⟨mt Ideal.relNorm_eq_bot_iff.mp hIne, ?_⟩; by_contra hne; obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal _ hne; obtain ⟨⟨P, hPp, hPlo⟩⟩ := (inferInstance : Nonempty (p.primesOver (𝓞 H)))
        have hN_le : (Ideal.relNorm (𝓞 (cmMaximalReal F H)) I.1).map (algebraMap _ _) ≤ P := Ideal.map_le_iff_le_comap.mpr (le_trans (le_trans le_sup_left hle) (hPlo.over.symm ▸ le_rfl))
        have hm_le : 𝔪.finitePart ≤ P := by rw [← map_rayIdealT_cmMaximalReal F H T]; exact Ideal.map_le_iff_le_comap.mpr (le_trans (le_trans le_sup_right hle) (hPlo.over.symm ▸ le_rfl))
        rw [map_relNorm_cmMaximalReal F H I.1] at hN_le; have hIc := (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp (mapIntegralIdealsPrimeToT T (cmConjAut F H) I).2)).2
        exact hPp.ne_top (top_le_iff.mp (Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr hIsup).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hIc)) ▸ sup_le hN_le hm_le))⟩
      map_one' := Subtype.ext (by simp [Ideal.one_eq_top])
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  idealClassLift ((idealClass 𝔪P).comp f) fun J hJ ↦ by
    obtain ⟨α, hα1, -, hspan⟩ := (idealClass_eq_one_iff_exists_generator J).mp hJ; rw [MonoidHom.comp_apply, idealClass_eq_one_iff_exists_generator]
    refine ⟨Algebra.intNorm (𝓞 (cmMaximalReal F H)) (𝓞 H) α, ?_, fun w hw ↦ by simp [𝔪P, smoothingModulusT] at hw, ?_⟩
    · let cO := RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv
      have hα_c : cO α - 1 ∈ 𝔪.finitePart := by rw [← map_one cO, ← map_sub, ← map_ringOfIntegers_smoothingModulusT T (cmConjAut F H)]; exact Ideal.mem_map_of_mem cO.toRingHom hα1
      have hprod : α * cO α - 1 ∈ 𝔪.finitePart := by rw [show α * cO α - 1 = (α - 1) * cO α + (cO α - 1) by ring]; exact 𝔪.finitePart.add_mem (𝔪.finitePart.mul_mem_right _ hα1) hα_c
      rw [← algebraMap_intNorm_cmMaximalReal F H α, show (1 : 𝓞 H) = algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H) 1 from (map_one _).symm, ← (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H)).map_sub] at hprod
      rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 H) 𝔪P.finitePart, Ideal.mem_comap, map_rayIdealT_cmMaximalReal F H T]; exact hprod
    · change Ideal.relNorm _ (J : Ideal (𝓞 H)) = Ideal.span {Algebra.intNorm _ _ α}; rw [hspan, Ideal.relNorm_singleton]

/-- For every odd prime `p`, `#Cl^T(H)_p⁺ = #Cl^T(H⁺)_p`. -/
theorem card_rayClassPlusP_eq_cmMaximalReal (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (rayClassPlusP F H T p) = Nat.card (rayClassPPrimaryReal F (cmMaximalReal F H) T p) := by
  let _ := ‹IsAbelianGalois F H›
  let j := rayClassExt F H T; let N := rayClassNorm F H T
  have hNj : ∀ x, N (j x) = x ^ 2 := fun x ↦ by
    obtain ⟨I, rfl⟩ := idealClass_surjective _ x; simp only [N, j, rayClassNorm, rayClassExt, idealClassLift_idealClass, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, ← map_pow]
    congr 1; apply Subtype.ext; change Ideal.relNorm (𝓞 (cmMaximalReal F H)) (I.1.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H))) = I.1 ^ 2
    rw [Ideal.relNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 (cmMaximalReal F H)) (cmMaximalReal F H) (𝓞 H) H, finrank_cmMaximalReal_top F H]
  have hjN : ∀ y, j (N y) = y * rayClassAutT T (cmConjAut F H) y := fun y ↦ by
    obtain ⟨I, rfl⟩ := idealClass_surjective _ y; simp only [N, j, rayClassNorm, rayClassExt, idealClassLift_idealClass, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, rayClassAutT_idealClass, ← idealClass_mul]
    congr 1; apply Subtype.ext; exact map_relNorm_cmMaximalReal F H I.1
  have hcj : ∀ x, rayClassAutT T (cmConjAut F H) (j x) = j x := fun x ↦ by
    obtain ⟨I, rfl⟩ := idealClass_surjective _ x; simp only [j, rayClassExt, idealClassLift_idealClass, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, rayClassAutT_idealClass]
    congr 1; apply Subtype.ext; change (I.1.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H))).map (RingOfIntegers.mapRingEquiv (cmConjAut F H).toRingEquiv).toRingHom = I.1.map (algebraMap (𝓞 (cmMaximalReal F H)) (𝓞 H))
    rw [Ideal.map_map]; congr 1; exact RingHom.ext fun z ↦ Subtype.ext (z.1.2 ⟨cmConjAut F H, Subgroup.mem_zpowers _⟩)
  let φ : rayClassPPrimaryReal F (cmMaximalReal F H) T p → rayClassPlusP F H T p := fun x ↦ ⟨j x.1, ⟨by obtain ⟨n, hn⟩ := x.2; exact ⟨n, by rw [← map_pow, hn, map_one]⟩, hcj x.1⟩⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun x₁ x₂ h ↦ ?_, fun ⟨y, ⟨n, hy⟩, hyc⟩ ↦ ?_⟩
    · have h' : j x₁.1 = j x₂.1 := congr_arg Subtype.val h
      obtain ⟨n, hn⟩ := (rayClassPPrimaryReal F (cmMaximalReal F H) T p).mul_mem x₁.2 ((rayClassPPrimaryReal F (cmMaximalReal F H) T p).inv_mem x₂.2)
      exact Subtype.ext (eq_of_mul_inv_eq_one (eq_one_of_sq_eq_one hp (by rw [← hNj, map_mul, map_inv, h', mul_inv_cancel, map_one]) hn))
    · obtain ⟨m, hm, hmn⟩ := exists_pow_sq_eq hp hy; let z := y ^ m; refine ⟨⟨N z, n, by rw [← map_pow, hmn, map_one]⟩, Subtype.ext ?_⟩
      change j (N z) = y; rw [hjN, show rayClassAutT T (cmConjAut F H) z = z by dsimp only [z]; rw [map_pow, hyc], ← pow_two, hm]
  exact (Nat.card_eq_of_bijective φ hbij).symm

/-- For every odd prime `p`, `#Cl^T(H)_p = p^{v_p(#Cl^T(H))}` and similarly for `H⁺`, hence
`#Cl^T(H)_p⁻ * p^{v_p(#Cl^T(H⁺))} = p^{v_p(#Cl^T(H))}`. -/
theorem card_rayClassMinusP_mul_pow_padicValNat_cmMaximalReal (T : Finset (HeightOneSpectrum (𝓞 F))) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Nat.card (rayClassMinusP F H T p) * p ^ padicValNat p (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T))) = p ^ padicValNat p (Nat.card (RayClassGroup (smoothingModulusT F H T))) := by
  let _ := ‹IsAbelianGalois F H›
  rw [← card_sylow_eq_pPrimary p (rayClassPPrimary F H T p) rfl, ← card_sylow_eq_pPrimary p (rayClassPPrimaryReal F (cmMaximalReal F H) T p) rfl,
    card_rayClassPPrimary_eq_mul_plus_minus F H T p hp, card_rayClassPlusP_eq_cmMaximalReal F H T p hp, mul_comm]

/-- **Dasgupta–Kakde Lemma 2.1 (`p`-adic valuation form):** for every odd prime `p` and unramified
`T` satisfying Condition (1), `v_p(#Cl^T(H)_p⁻) = v_p(∏_{χ odd} L_{∅,T}(χ, 0))`. -/
theorem padicValNat_card_rayClassMinusP_eq_padicValRat (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {q : ℚ} (hq : (q : ℂ) = ∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) :
    (padicValNat p (Nat.card (rayClassMinusP F H T p)) : ℤ) = padicValRat p q := by
  obtain ⟨q', hq', habs⟩ := exists_rat_prod_odd_smoothedLValueT_empty F H T hT_unram hT_cond1; obtain rfl : q = q' := Rat.cast_injective (hq.trans hq'.symm)
  have hp_prime : p.Prime := Fact.out; have hq_abs : padicValRat p q = padicValRat p |q| := by rcases abs_choice q with h | h <;> simp [h]
  have hcH_ne : (Nat.card (RayClassGroup (smoothingModulusT F H T)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hcP_ne : (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2pow_ne : (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) ≠ 0 := by positivity
  have hv_2pow : padicValRat p ((2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1)) = 0 := by
    have hp_ndvd2 : ¬p ∣ 2 := fun h ↦ hp ((Nat.Prime.dvd_iff_eq Nat.prime_two hp_prime.ne_one).mp h).symm
    rw [show (2 : ℚ) ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) = ((2 ^ (Module.finrank ℚ (cmMaximalReal F H) - 1) : ℕ) : ℚ) by push_cast; rfl,
      padicValRat.of_nat, Nat.multiplicity_pow, multiplicity_eq_zero_of_not_dvd hp_ndvd2, mul_zero, Nat.cast_zero]
  have hq_val : padicValRat p q = (padicValNat p (Nat.card (RayClassGroup (smoothingModulusT F H T))) : ℤ) - (padicValNat p (Nat.card (RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T))) : ℤ) := by
    rw [hq_abs, habs, padicValRat.div (mul_ne_zero h2pow_ne hcH_ne) hcP_ne, padicValRat.mul h2pow_ne hcH_ne, hv_2pow, zero_add, padicValRat.of_nat, padicValRat.of_nat, ← Nat.padicValNat_def, ← Nat.padicValNat_def]
  have hv_card := congr_arg (padicValNat p) (card_rayClassMinusP_mul_pow_padicValNat_cmMaximalReal F H T p hp)
  rw [Nat.padicValNat_def, Nat.multiplicity_mul Nat.card_pos.ne' (pow_ne_zero _ hp_prime.ne_zero), Nat.multiplicity_prime_pow, ← Nat.padicValNat_def] at hv_card
  conv_rhs at hv_card => rw [Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  omega

/-- **Dasgupta–Kakde Lemma 2.1 (`p`-adic norm form):** for every odd prime `p` and unramified `T`
satisfying Condition (1), `#(Cl^T(H)_p⁻) = |∏_{χ odd} L_{∅,T}(χ, 0)|_p⁻¹`. -/
theorem card_rayClassMinusP_eq_inv_padicNorm_prod_odd_smoothedLValueT (T : Finset (HeightOneSpectrum (𝓞 F)))
    (hT_unram : ∀ v ∈ T, Algebra.IsUnramifiedIn (𝓞 H) v.asIdeal) (hT_cond1 : NoRootsOfUnityCongOne F H T)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {q : ℚ} (hq : (q : ℂ) = ∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ T χ) :
    (Nat.card (rayClassMinusP F H T p) : ℝ) = ‖(q : ℚ_[p])‖⁻¹ := by
  obtain ⟨q', hq', habs⟩ := exists_rat_prod_odd_smoothedLValueT_empty F H T hT_unram hT_cond1; obtain rfl : q = q' := Rat.cast_injective (hq.trans hq'.symm)
  have hq_ne : q ≠ 0 := by have := Nat.card_pos (α := RayClassGroup (smoothingModulusT F H T)); have := Nat.card_pos (α := RayClassGroup (smoothingModulusT F (cmMaximalReal F H) T)); rw [← abs_pos, habs]; positivity
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp ⟨_, (card_rayClassMinusP_mul_pow_padicValNat_cmMaximalReal F H T p hp).symm⟩
  have hval := padicValNat_card_rayClassMinusP_eq_padicValRat F H T hT_unram hT_cond1 p hp hq; rw [hk, Nat.padicValNat_def, Nat.multiplicity_prime_pow] at hval
  rw [Padic.norm_eq_zpow_neg_valuation (Rat.cast_ne_zero.mpr hq_ne), Padic.valuation_ratCast, ← hval, ← zpow_neg, neg_neg, zpow_natCast, hk]; push_cast; rfl

/-- Specialization of Dasgupta–Kakde Lemma 2.1 to a `DKSData ℓ F H` bundle (`ℓ` odd, `T` disjoint
from `ℓ` and hence unramified in `H / F`, satisfying Condition (1)). -/
theorem card_rayClassMinusP_dksData {ℓ : ℕ} [Fact ℓ.Prime] (d : DKSData ℓ F H) {q : ℚ} (hq : (q : ℂ) = ∏ χ ∈ oddGalChars F H, smoothedLValueT F H ∅ d.T χ) :
    (Nat.card (rayClassMinusP F H d.T ℓ) : ℝ) = ‖(q : ℚ_[ℓ])‖⁻¹ :=
  card_rayClassMinusP_eq_inv_padicNorm_prod_odd_smoothedLValueT F H d.T (fun v hv ↦ d.hram v (d.hT_ℓ v hv)) d.hT_cond1 ℓ d.hℓ_odd hq

/-- `S`-smoothed variant for `DKSData ℓ F H`: when the `S`-depletion Euler product `e_S` over odd
characters is nonzero rational,
`|∏_{χ odd} L_{S,T}(χ, 0)|_ℓ⁻¹ = #(Cl^T(H)_ℓ⁻) * |e_S|_ℓ⁻¹`. -/
theorem inv_padicNorm_prod_odd_smoothedLValueT_dksData {ℓ : ℕ} [Fact ℓ.Prime] (d : DKSData ℓ F H)
    (S : Finset (HeightOneSpectrum (𝓞 F))) {q_S e_S : ℚ} (hq_S : (q_S : ℂ) = ∏ χ ∈ oddGalChars F H, smoothedLValueT F H S d.T χ)
    (he_S : open Classical in (e_S : ℂ) = ∏ χ ∈ oddGalChars F H, ∏ v ∈ S,
      ((1 : ℂ) - if (galCharToHecke F H χ).IsUnramifiedAt v then (galCharToHecke F H χ).localValue v else 0)) (he_ne : e_S ≠ 0) :
    ‖(q_S : ℚ_[ℓ])‖⁻¹ = (Nat.card (rayClassMinusP F H d.T ℓ) : ℝ) * ‖(e_S : ℚ_[ℓ])‖⁻¹ := by
  have _ := he_ne; obtain ⟨q₀, hq₀, -⟩ := exists_rat_prod_odd_smoothedLValueT_empty F H d.T (fun v hv ↦ d.hram v (d.hT_ℓ v hv)) d.hT_cond1
  obtain rfl : q_S = q₀ * e_S := Rat.cast_injective (by rw [hq_S, prod_odd_smoothedLValueT_eq_mul_depletion F H S d.T, ← hq₀, ← he_S]; push_cast; rfl)
  rw [Rat.cast_mul, norm_mul, mul_inv, card_rayClassMinusP_dksData F H d hq₀]

end MinusFormula
end Lib.BrumerStark.ClassNumber