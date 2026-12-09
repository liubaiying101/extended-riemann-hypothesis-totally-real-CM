module

public import Lib.ClassField.Places.GaloisDefs
public import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.ClassField.Places.TameInertia
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Auxiliary imaginary quadratic fields `ℚ(√-d)` and CM composita `E_d = F(√-d)`

Constructs the auxiliary imaginary quadratic fields `K_d = ℚ(√-d)` (for primes `d ≡ 7 [MOD 8]`)
and CM composita `E_d = F(√-d) ⊆ New.Ω` over a totally real number field `F`, with prescribed
splitting of `ℓ` and all small primes, and ramification at `d` (giving the inertia witness for
`New.GaloisRep.exists_attached_of_open_subgroups`). Completely avoids `HasPrimitiveRoot5040` and
`WeilData`.
-/

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Ideal IntermediateField
open scoped NumberField

namespace Lib.HilbertGalois.Carayol

/-- A chosen square root of `-d` inside `New.Ω = AlgebraicClosure ℚ`. -/
def sqrtNegDOmega (d : ℕ) : New.Ω :=
  (IsAlgClosed.exists_pow_nat_eq (-(d : New.Ω)) two_pos).choose

/-- The defining quadratic equation `(sqrtNegDOmega d) ^ 2 = -d` in `New.Ω`. -/
lemma sqrtNegDOmega_sq (d : ℕ) : sqrtNegDOmega d ^ 2 = -(d : New.Ω) :=
  (IsAlgClosed.exists_pow_nat_eq (-(d : New.Ω)) two_pos).choose_spec

/-- The CM compositum `E_d = F(√-d)` inside `New.Ω`. -/
def cmCompositum (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) : IntermediateField F New.Ω :=
  IntermediateField.adjoin F {sqrtNegDOmega d}

/-- The generator `√-d` viewed as an element of `cmCompositum F d`. -/
def sqrtNegDGen (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) : cmCompositum F d :=
  ⟨sqrtNegDOmega d, IntermediateField.subset_adjoin F {sqrtNegDOmega d} rfl⟩

@[simp]
lemma coe_sqrtNegDGen (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) :
    (sqrtNegDGen F d : New.Ω) = sqrtNegDOmega d := rfl

lemma sqrtNegDGen_sq (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) :
    sqrtNegDGen F d ^ 2 = -(d : cmCompositum F d) := by
  ext
  simpa using sqrtNegDOmega_sq d

/-- Canonical `ℚ`-algebra embedding `ℚ(√-d) →ₐ[ℚ] E_d = F(√-d)` sending `√-d ↦ sqrtNegDGen F d`. -/
def quadFieldToCompositum (F : Type) [Field F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)] :
    New.QuadField d →ₐ[ℚ] cmCompositum F d :=
  New.QuadField.embOfSqrt d (sqrtNegDGen_sq F d)

/-- `cmCompositum F d` is a number field whenever `F` is a number field. -/
instance cmCompositum_numberField (F : Type) [Field F] [NumberField F] [Algebra F New.Ω] (d : ℕ) :
    NumberField (cmCompositum F d) := by
  have hint : IsIntegral F (sqrtNegDOmega d) :=
    .of_pow two_pos (by rw [sqrtNegDOmega_sq]; exact IsIntegral.neg (isIntegral_natCast d))
  have : Module.Finite F (cmCompositum F d) :=
    IntermediateField.adjoin.finiteDimensional hint
  exact NumberField.of_module_finite F (cmCompositum F d)

/-- `cmCompositum F d` is totally complex for `d ≡ 3 [MOD 4]`. -/
instance cmCompositum_isTotallyComplex (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
    (d : ℕ) [Fact (d % 4 = 3)] : NumberField.IsTotallyComplex (cmCompositum F d) := by
  let _ : Algebra (New.QuadField d) (cmCompositum F d) := (quadFieldToCompositum F d).toAlgebra
  exact NumberField.isTotallyComplex_of_algebra (New.QuadField d) (cmCompositum F d)

/-- For any bound `B` and finite set `S` of naturals, Dirichlet's theorem yields a prime `d > B`
with `d ≡ 7 [MOD 8]` and `p ∣ d + 1` for every odd prime `p ∈ S`. -/
theorem exists_primeSevenModEight_congr_neg_one (B : ℕ) (S : Finset ℕ) :
    ∃ d : ℕ, d.Prime ∧ d % 8 = 7 ∧ B < d ∧ ∀ p ∈ S, p.Prime → p ≠ 2 → p ∣ d + 1 := by
  let M : ℕ := 8 * ∏ p ∈ S.filter (fun p ↦ p.Prime ∧ p ≠ 2), p
  have hM_ne : M ≠ 0 := by
    refine mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun p hp ↦ ?_)
    exact (Finset.mem_filter.mp hp).2.1.ne_zero
  have : NeZero M := ⟨hM_ne⟩
  obtain ⟨d, hd_gt, hd_prime, hd_mod⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod (q := M) (a := -1) isUnit_one.neg B
  have hM_dvd : M ∣ d + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, hd_mod, neg_add_cancel]
  refine ⟨d, hd_prime, ?_, hd_gt, fun p hp hp_prime hp_ne2 ↦ ?_⟩
  · have h8 : 8 ∣ d + 1 := dvd_trans (dvd_mul_right 8 _) hM_dvd
    omega
  · have hp_dvd_prod : p ∣ ∏ q ∈ S.filter (fun p ↦ p.Prime ∧ p ≠ 2), q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hp, hp_prime, hp_ne2⟩)
    exact dvd_trans (dvd_trans hp_dvd_prod (dvd_mul_left _ 8)) hM_dvd

/-- For `d` prime `≡ 7 [MOD 8]`, if `p = 2` or `p ∣ d + 1` then the quadratic character
`New.chiK d p = (p / d)` equals `1`. -/
theorem chiK_eq_one_of_two_or_dvd_add_one {d p : ℕ} [New.PrimeSevenModEight d] [Fact p.Prime]
    (hp : p = 2 ∨ p ∣ d + 1) : New.chiK d p = 1 := by
  rcases hp with rfl | h_dvd
  · exact New.QuadField.chiK_two
  · by_cases hp2 : p = 2
    · subst hp2; exact New.QuadField.chiK_two
    · have hd_mod : d % 8 = 7 := New.PrimeSevenModEight.mod_eight
      have hd2 : d ≠ 2 := by omega
      have hp_mod2 : p % 2 = 1 := (Fact.out : p.Prime).mod_two_eq_one_iff_ne_two.mpr hp2
      have h_dp : ((d : ℤ) : ZMod p) = ((-1 : ℤ) : ZMod p) := by
        have h0 : ((d + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (d + 1) p).mpr h_dvd
        push_cast at h0 ⊢
        exact eq_neg_of_add_eq_zero_left h0
      have h_leg : legendreSym p d = (-1) ^ (p / 2) := by
        rw [legendreSym, h_dp, ← legendreSym, legendreSym.at_neg_one hp2,
          ZMod.χ₄_eq_neg_one_pow hp_mod2]
      have hd_half : d / 2 = 2 * (d / 4) + 1 := by omega
      rw [New.chiK_eq_legendreSym, legendreSym.quadratic_reciprocity' hp2 hd2, h_leg, ← pow_add,
        hd_half, show p / 2 * (2 * (d / 4) + 1) + p / 2 = 2 * (p / 2 * (d / 4 + 1)) by ring,
        pow_mul, neg_one_sq, one_pow]

/-- When `New.chiK d p = 1` for a prime `d ≡ 7 [MOD 8]`, the rational prime `p` splits in
`New.QuadField d` into two distinct conjugate places of norm `p`. -/
theorem quadField_splits_of_chiK_eq_one {d p : ℕ} [New.PrimeSevenModEight d] [Fact p.Prime]
    (h : New.chiK d p = 1) :
    ∃ u₁ u₂ : New.FinPlace (New.QuadField d),
      u₁ ≠ u₂ ∧ star u₁ = u₂ ∧ (p : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal ∧
      u₁.q = p ∧ u₂.q = p := by
  obtain ⟨u₁, hu₁⟩ := New.FinPlace.exists_natCast_mem (New.QuadField d) p
  have hq₁ : u₁.q = p :=
    (New.QuadField.q_eq_iff_chiK_ne_neg_one u₁ hu₁).mpr (by rw [h]; decide)
  have hne : u₁ ≠ star u₁ := by
    intro h_eq
    have : CharP (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) p := u₁.charP_quotient hu₁
    have : Ideal.IsMaximal u₁.asIdeal := u₁.isMaximal
    let f : ZMod p →+* 𝓞 (New.QuadField d) ⧸ u₁.asIdeal := ZMod.castHom (dvd_refl p) _
    have hfin : Finite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) :=
      Nat.finite_of_card_ne_zero (by
        rw [← Ideal.absNorm_eq_natCard]
        change u₁.q ≠ 0
        simp [hq₁, (Fact.out : p.Prime).ne_zero])
    let := Fintype.ofFinite (𝓞 (New.QuadField d) ⧸ u₁.asIdeal)
    have hcard : Fintype.card (𝓞 (New.QuadField d) ⧸ u₁.asIdeal) = Fintype.card (ZMod p) := by
      rw [Fintype.card_eq_nat_card, ← Ideal.absNorm_eq_natCard, ZMod.card]
      exact hq₁
    have hsurj : Function.Surjective f :=
      ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcard.symm⟩).2
    obtain ⟨k, hk⟩ := hsurj (Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d))
    have hk_eq : (k.val : 𝓞 (New.QuadField d) ⧸ u₁.asIdeal) =
        Ideal.Quotient.mk u₁.asIdeal (New.QuadField.betaK d) := by
      simpa [f, map_natCast] using hk
    have hmem1 : New.QuadField.betaK d - (k.val : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_natCast, hk_eq, sub_self]
    have hmem2 : star (New.QuadField.betaK d - (k.val : 𝓞 (New.QuadField d))) ∈ u₁.asIdeal :=
      New.mem_star_place.mp (h_eq ▸ hmem1)
    have hmem_sq : (New.QuadField.sqrtNegDInt d) ^ 2 ∈ u₁.asIdeal := by
      have hsub : New.QuadField.sqrtNegDInt d ∈ u₁.asIdeal := by
        have h_id : New.QuadField.sqrtNegDInt d =
            (New.QuadField.betaK d - k.val) - star (New.QuadField.betaK d - k.val) := by
          simp only [star_sub, New.QuadField.star_betaK, star_natCast]; ring
        rw [h_id]
        exact u₁.asIdeal.sub_mem hmem1 hmem2
      rw [pow_two]
      exact u₁.asIdeal.mul_mem_left _ hsub
    have hd_mem : (d : 𝓞 (New.QuadField d)) ∈ u₁.asIdeal := by
      rw [New.QuadField.sqrtNegDInt_sq, Ideal.neg_mem_iff] at hmem_sq
      exact hmem_sq
    have hpd : p ∣ d := (u₁.natCast_mem_iff_dvd hu₁).mp hd_mem
    have h_eq_pd : p = d :=
      ((Fact.out : d.Prime).eq_one_or_self_of_dvd p hpd).resolve_left (Fact.out : p.Prime).ne_one
    rcases New.chiK_cases d p with ⟨-, h0⟩ | ⟨hne_pd, -⟩
    · rw [h] at h0; exact one_ne_zero h0
    · exact hne_pd h_eq_pd
  exact ⟨u₁, star u₁, hne, rfl, hu₁, hq₁, (New.q_star u₁).trans hq₁⟩

/-- For a totally real field `F` and nonzero `d`, `[F(√-d) : F] = 2`. -/
theorem cmCompositum_finrank_eq_two (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] {d : ℕ} (hd : d ≠ 0) :
    Module.finrank F (cmCompositum F d) = 2 := by
  have hint : IsIntegral F (sqrtNegDOmega d) :=
    .of_pow two_pos (by rw [sqrtNegDOmega_sq]; exact IsIntegral.neg (isIntegral_natCast d))
  have h_irred : Irreducible (Polynomial.X ^ 2 - Polynomial.C (-(d : F))) := by
    refine irreducible_X_pow_sub_C_of_prime Nat.prime_two fun b hb ↦ ?_
    let φ : F →+* ℂ := Classical.choice inferInstance
    let σ : F →+* ℝ := InfinitePlace.embedding_of_isReal (IsTotallyReal.isReal (InfinitePlace.mk φ))
    have hσ := congrArg σ hb
    rw [map_pow, map_neg, map_natCast] at hσ
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    linarith [sq_nonneg (σ b)]
  have h_eval : Polynomial.aeval (sqrtNegDOmega d) (Polynomial.X ^ 2 - Polynomial.C (-(d : F))) = 0 := by
    simp [sqrtNegDOmega_sq]
  have h_minpoly : minpoly F (sqrtNegDOmega d) = Polynomial.X ^ 2 - Polynomial.C (-(d : F)) :=
    (minpoly.eq_of_irreducible_of_monic h_irred h_eval (by monicity!)).symm
  rw [cmCompositum, IntermediateField.adjoin.finrank hint, h_minpoly,
    Polynomial.natDegree_X_pow_sub_C]

/-- For a totally real field `F` and `d ≡ 3 [MOD 4]`, `[F(√-d) : ℚ] = 2 * [F : ℚ]`. -/
theorem cmCompositum_finrank_rat (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)] :
    Module.finrank ℚ (cmCompositum F d) = 2 * Module.finrank ℚ F := by
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have : IsScalarTower ℚ F (cmCompositum F d) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (cmCompositum F d))
        ((algebraMap F (cmCompositum F d)).comp (algebraMap ℚ F))) x
  rw [← Module.finrank_mul_finrank ℚ F (cmCompositum F d), cmCompositum_finrank_eq_two F hd,
    mul_comm]

/-- For a totally real field `F` and `d ≡ 3 [MOD 4]`, `E_d = F(√-d)` is a CM field. -/
theorem cmCompositum_isCMField (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)] :
    NumberField.IsCMField (cmCompositum F d) := by
  have hd : d ≠ 0 := by have := Fact.out (p := d % 4 = 3); omega
  have : Algebra.IsQuadraticExtension F (cmCompositum F d) :=
    ⟨cmCompositum_finrank_eq_two F hd⟩
  exact NumberField.IsCMField.ofCMExtension F (cmCompositum F d)

/-- Under the CM involution on `E_d = F(√-d)`, every element of `F` is fixed. -/
theorem cmCompositum_star_algebraMap (F : Type) [Field F] [NumberField F]
    [NumberField.IsTotallyReal F] [Algebra F New.Ω] (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)] (x : F) :
    star (algebraMap F (cmCompositum F d) x) = algebraMap F (cmCompositum F d) x := by
  let φ : cmCompositum F d →+* ℂ := Classical.choice inferInstance
  apply φ.injective
  rw [New.map_star_complex φ]
  have hreal : x ∈ NumberField.maximalRealSubfield F := by
    rw [NumberField.IsTotallyReal.maximalRealSubfield_eq_top]
    trivial
  exact hreal (φ.comp (algebraMap F (cmCompositum F d)))

/-- If `d` is prime `≡ 7 [MOD 8]` and `P` is a finite place of `F` unramified over `d`
(`(d : 𝓞 F) ∈ P.asIdeal` and `(d : 𝓞 F) ∉ P.asIdeal ^ 2`), then for any place `A` of `New.Ω`
over `P`, inertia at `A` contains an element sending `√-d` to `-√-d` (the exact witness for
`New.GaloisRep.exists_attached_of_open_subgroups`). -/
theorem cmCompositum_inertia_moves_sqrtNegDOmega (F : Type) [Field F] [NumberField F]
    [Algebra F New.Ω] {d : ℕ} [New.PrimeSevenModEight d] {P : New.FinPlace F}
    (hdP : (d : 𝓞 F) ∈ P.asIdeal) (hunram : (d : 𝓞 F) ∉ P.asIdeal ^ 2)
    {A : New.ClosurePlace} (hA : New.IsPlaceOver A P) :
    ∃ s ∈ New.inertiaGroup Gal(New.Ω/F) A, s (sqrtNegDOmega d) = -sqrtNegDOmega d := by
  have hd_int_ne : (d : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
  have hval_int : P.intValuation (d : 𝓞 F) = WithZero.exp (-1) := by
    have hle : P.intValuation (d : 𝓞 F) ≤ WithZero.exp (-1) :=
      (P.intValuation_le_pow_iff_mem (d : 𝓞 F) 1).mpr (by simpa using hdP)
    have hlt : WithZero.exp (-2) < P.intValuation (d : 𝓞 F) :=
      lt_of_not_ge ((P.intValuation_le_pow_iff_mem (d : 𝓞 F) 2).not.mpr hunram)
    rw [P.intValuation_if_neg hd_int_ne] at hle hlt ⊢
    rw [WithZero.exp_le_exp] at hle
    rw [WithZero.exp_lt_exp] at hlt
    congr 1
    omega
  have hd_ne : (d : F) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero
  let π : Fˣ := Units.mk0 (-(d : F)) (neg_ne_zero.mpr hd_ne)
  have hπ : New.IsUniformizer A π.val := by
    rw [hA.isUniformizer_iff]
    change P.valuation F (-(d : F)) = WithZero.exp (-1)
    rw [Valuation.map_neg, ← map_natCast (algebraMap (𝓞 F) F), P.valuation_of_algebraMap, hval_int]
  let Γ := New.decompGroup Gal(New.Ω/F) A
  let k := New.fixedFieldOf Γ
  have : New.IsLocalGalois Γ k A := hA.isLocalGalois_decompGroup Gal(New.Ω/F)
  have hπ' := hA.isUniformizer_map_fixedFieldOf_decompGroup Gal(New.Ω/F) hπ
  have hx : sqrtNegDOmega d ^ 2 = algebraMap k New.Ω (π.map (algebraMap F k).toMonoidHom).val := by
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
      ← IsScalarTower.algebraMap_apply F k New.Ω]
    rw [sqrtNegDOmega_sq]
    simp [π]
  obtain ⟨g, hg_in, hg_eq⟩ :=
    New.IsLocalGalois.exists_inertia_smul_eq_of_pow_eq (Γ := Γ) hπ' two_pos hx
      (neg_sq (sqrtNegDOmega d))
  exact ⟨g, ⟨g.property, hg_in.2⟩, hg_eq⟩

end Lib.HilbertGalois.Carayol
