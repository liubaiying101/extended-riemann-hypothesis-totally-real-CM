module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.Tactic.TypeStar

/-!
# Complex Automorphism Extension for Algebraic Domains (`ComplexAutExtend`)

Discharges `WP-A1`: for any domain `A` whose fraction field is algebraic over `ℚ`, any two
ring homomorphisms `φ₁, φ₂ : A →+* ℂ` with `φ₁` injective (in fact `φ₂` is automatically
injective as well) differ by a field automorphism `τ : ℂ ≃+* ℂ`: `τ.toRingHom.comp φ₁ = φ₂`.
-/

@[expose] public section

noncomputable section

open Cardinal Polynomial

namespace Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut

private theorem charZero_of_algebra_rat {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℚ (FractionRing A)] : CharZero A :=
  ⟨fun m n hmn ↦ by
    have hK : ((m : ℕ) : FractionRing A) = ((n : ℕ) : FractionRing A) := by
      simpa only [map_natCast] using congrArg (algebraMap A (FractionRing A)) hmn
    have hQ : ((m : ℕ) : ℚ) = ((n : ℕ) : ℚ) :=
      (algebraMap ℚ (FractionRing A)).injective (by simpa only [map_natCast] using hK)
    exact Nat.cast_injective hQ⟩

private theorem sum_C_mul_X_pow_coeff {R : Type*} [Semiring R]
    (n : ℕ) (c : ℕ → R) (i : ℕ) :
    (∑ j ∈ Finset.range n, Polynomial.C (c j) * Polynomial.X ^ j).coeff i =
      if i ∈ Finset.range n then c i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Polynomial.coeff_add, ih, Polynomial.coeff_C_mul_X_pow]
    by_cases hi : i < n
    · have hne : i ≠ n := by omega
      simp [Finset.mem_range, hi, hi.trans (Nat.lt_succ_self n), hne]
    · by_cases heq : i = n
      · subst heq; simp [Finset.mem_range]
      · have hlt : ¬ i < n + 1 := by omega
        simp [Finset.mem_range, hi, hlt, heq]

private theorem injective_of_algebraic_fractionRing {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ (FractionRing A)] [Algebra.IsAlgebraic ℚ (FractionRing A)]
    (φ : A →+* ℂ) : Function.Injective φ := by
  let _ : CharZero A := charZero_of_algebra_rat
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  let ι : A →+* FractionRing A := algebraMap A (FractionRing A)
  have hι_inj : Function.Injective ι := IsFractionRing.injective A (FractionRing A)
  have hιa0 : ι a ≠ 0 := fun h ↦ ha0 (hι_inj (h.trans (map_zero ι).symm))
  let p : ℚ[X] := minpoly ℚ (ι a)
  have hint : IsIntegral ℚ (ι a) := (Algebra.IsAlgebraic.isAlgebraic (ι a)).isIntegral
  have hp_irr : Irreducible p := minpoly.irreducible hint
  have hp_c0 : p.coeff 0 ≠ 0 := by
    intro h0
    have hdvd : Polynomial.X ∣ p := Polynomial.X_dvd_iff.mpr h0
    rcases hp_irr.dvd_iff.mp hdvd with hX | hpX
    · have h1 := isUnit_iff_dvd_one.mp hX
      have hdeg := Polynomial.natDegree_le_of_dvd (R := ℚ) h1 (one_ne_zero : (1 : ℚ[X]) ≠ 0)
      simp at hdeg
    · have haeval : Polynomial.aeval (ι a) p = 0 := minpoly.aeval ℚ (ι a)
      obtain ⟨u, hu⟩ := hpX
      have hX0 : Polynomial.aeval (ι a) (Polynomial.X : ℚ[X]) = 0 := by
        rw [← hu, map_mul, haeval, zero_mul]
      simp only [Polynomial.aeval_X] at hX0
      exact hιa0 hX0
  let d : ℕ := ∏ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).den
  have hd0 : d ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.pos_of_ne_zero (Rat.den_nz (p.coeff i))).ne'
  have hint_coeff : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (d : ℚ) * p.coeff i := fun i ↦ by
    by_cases hi : i ∈ Finset.range (p.natDegree + 1)
    · refine ⟨(p.coeff i).num * ↑(d / (p.coeff i).den), ?_⟩
      have hdvd : (p.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      have hden_nz : (p.coeff i).den ≠ 0 := Rat.den_nz (p.coeff i)
      have hden0 : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hden_nz
      have hdiv : ((d / (p.coeff i).den : ℕ) : ℚ) = (d : ℚ) / ((p.coeff i).den : ℚ) :=
        Nat.cast_div hdvd hden0
      rw [Int.cast_mul, Int.cast_natCast, hdiv]
      conv_rhs => rw [← Rat.num_div_den (p.coeff i)]
      field_simp
    · have hgt : p.natDegree < i := by simp only [Finset.mem_range, not_lt] at hi; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      exact ⟨0, by simp⟩
  choose c hc using hint_coeff
  let q : ℤ[X] := ∑ i ∈ Finset.range (p.natDegree + 1), Polynomial.C (c i) * Polynomial.X ^ i
  have hq_map : q.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * p := by
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [q, sum_C_mul_X_pow_coeff]
    by_cases hi : i ∈ Finset.range (p.natDegree + 1)
    · simp only [hi, ↓reduceIte, eq_intCast]
      exact hc i
    · have hgt : p.natDegree < i := by simp only [Finset.mem_range, not_lt] at hi; omega
      simp only [hi, ↓reduceIte, map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
  have hq_eval_K : q.eval₂ (Int.castRingHom (FractionRing A)) (ι a) = 0 := by
    have hqK : q.eval₂ (Int.castRingHom (FractionRing A)) (ι a) =
        (q.map (Int.castRingHom ℚ)).eval₂ (algebraMap ℚ (FractionRing A)) (ι a) := by
      rw [Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [hqK, hq_map, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have haev : p.eval₂ (algebraMap ℚ (FractionRing A)) (ι a) = 0 := minpoly.aeval ℚ (ι a)
    rw [haev, mul_zero]
  have hq_eval_A : q.eval₂ (Int.castRingHom A) a = 0 := by
    apply hι_inj
    rw [map_zero, ← hq_eval_K, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  have hq_eval_C := congrArg φ hq_eval_A
  rw [map_zero, Polynomial.hom_eval₂, ha] at hq_eval_C
  have h0 : q.eval₂ (φ.comp (Int.castRingHom A)) 0 = ((q.coeff 0 : ℤ) : ℂ) := by
    rw [Polynomial.eval₂_at_zero, RingHom.comp_apply]
    simp
  rw [h0] at hq_eval_C
  have hqc0 : q.coeff 0 = c 0 := by simp [q]
  rw [hqc0] at hq_eval_C
  have hc0_z : c 0 = 0 := Int.cast_injective (α := ℂ) (by simpa using hq_eval_C)
  have hc0_q := hc 0
  rw [hc0_z, Int.cast_zero] at hc0_q
  rcases mul_eq_zero.mp hc0_q.symm with hd_q | hp0
  · exact hd0 (Nat.cast_injective hd_q)
  · exact hp_c0 hp0

private def CWrap {K : Type} [Field K] (_φ : K →+* ℂ) : Type := ℂ

private noncomputable instance instFieldCWrap {K : Type} [Field K] (φ : K →+* ℂ) : Field (CWrap φ) :=
  show Field ℂ from inferInstance

private noncomputable instance instIsAlgClosedCWrap {K : Type} [Field K] (φ : K →+* ℂ) :
    IsAlgClosed (CWrap φ) :=
  show IsAlgClosed ℂ from inferInstance

private abbrev algCWrap' {K : Type} [Field K] (φ : K →+* ℂ) : Algebra K (CWrap φ) :=
  φ.toAlgebra

private theorem exists_aut_of_fieldHoms {K : Type} [Field K] [Algebra ℚ K]
    [Algebra.IsAlgebraic ℚ K] (φ₁ φ₂ : K →+* ℂ) :
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂ := by
  have hK_card : #K ≤ ℵ₀ := by
    have hle := Algebra.IsAlgebraic.cardinalMk_le_max ℚ K
    exact hle.trans (max_le Cardinal.mk_le_aleph0 le_rfl)
  have hC_card : ℵ₀ < #ℂ := by
    rw [Cardinal.mk_complex]
    exact Cardinal.aleph0_lt_continuum
  let _ : Algebra K (CWrap φ₁) := algCWrap' φ₁
  let _ : Algebra K (CWrap φ₂) := algCWrap' φ₂
  have _ : FaithfulSMul K (CWrap φ₁) :=
    (faithfulSMul_iff_algebraMap_injective K (CWrap φ₁)).mpr φ₁.injective
  have _ : FaithfulSMul K (CWrap φ₂) :=
    (faithfulSMul_iff_algebraMap_injective K (CWrap φ₂)).mpr φ₂.injective
  obtain ⟨t₁, ht₁⟩ := exists_isTranscendenceBasis K (CWrap φ₁)
  obtain ⟨t₂, ht₂⟩ := exists_isTranscendenceBasis K (CWrap φ₂)
  have hcard1 : #(CWrap φ₁) = #t₁ :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (R := K) (K' := CWrap φ₁) (Subtype.val : t₁ → CWrap φ₁) ht₁ hK_card hC_card
  have hcard2 : #(CWrap φ₂) = #t₂ :=
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      (R := K) (K' := CWrap φ₂) (Subtype.val : t₂ → CWrap φ₂) ht₂ hK_card hC_card
  obtain ⟨e⟩ := Cardinal.eq.mp (hcard1.symm.trans hcard2)
  let τ : CWrap φ₁ ≃+* CWrap φ₂ :=
    IsAlgClosed.equivOfTranscendenceBasis (Subtype.val : t₁ → CWrap φ₁)
      (Subtype.val : t₂ → CWrap φ₂) e ht₁ ht₂
  refine ⟨τ, RingHom.ext fun x ↦ ?_⟩
  let S₁ := Algebra.adjoin K (Set.range (Subtype.val : t₁ → CWrap φ₁))
  let S₂ := Algebra.adjoin K (Set.range (Subtype.val : t₂ → CWrap φ₂))
  let s₁ : S₁ := ht₁.1.aevalEquiv (MvPolynomial.C x)
  have hs₁_val : (s₁ : CWrap φ₁) = φ₁ x := by
    change MvPolynomial.aeval (Subtype.val : t₁ → CWrap φ₁) (MvPolynomial.C x) = φ₁ x
    rw [MvPolynomial.aeval_C]
    rfl
  have _ := IsAlgClosed.isAlgClosure_of_transcendence_basis (Subtype.val : t₁ → CWrap φ₁) ht₁
  have _ := IsAlgClosed.isAlgClosure_of_transcendence_basis (Subtype.val : t₂ → CWrap φ₂) ht₂
  have hτ_s₁ : τ (s₁ : CWrap φ₁) =
      ((ht₂.1.aevalEquiv (MvPolynomial.rename e (MvPolynomial.C x)) : S₂) : CWrap φ₂) := by
    change IsAlgClosure.equivOfEquiv (CWrap φ₁) (CWrap φ₂) _ (algebraMap S₁ (CWrap φ₁) s₁) = _
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    simp [s₁]
  change τ (φ₁ x) = φ₂ x
  rw [← hs₁_val, hτ_s₁, MvPolynomial.rename_C]
  change MvPolynomial.aeval (Subtype.val : t₂ → CWrap φ₂) (MvPolynomial.C x) = φ₂ x
  rw [MvPolynomial.aeval_C]
  rfl

/-- **`WP-A1`:** For any integral domain `A` with `FractionRing A` algebraic over `ℚ`, any two
ring homomorphisms `φ₁, φ₂ : A →+* ℂ` (with `φ₁` injective, and `φ₂` landing in `ℚ`-algebraic
elements — which also forces `φ₂` injective automatically) extend to an automorphism `τ : ℂ ≃+* ℂ`
satisfying `τ.toRingHom.comp φ₁ = φ₂`. -/
theorem exists_complexAut_extend {A : Type} [CommRing A] [IsDomain A]
    [Algebra ℚ (FractionRing A)] [Algebra.IsAlgebraic ℚ (FractionRing A)]
    (φ₁ φ₂ : A →+* ℂ) (hinj : Function.Injective φ₁) (_hrange : ∀ a, IsAlgebraic ℚ (φ₂ a)) :
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂ := by
  have hinj₂ : Function.Injective φ₂ := injective_of_algebraic_fractionRing φ₂
  obtain ⟨τ, hτ⟩ := exists_aut_of_fieldHoms
    (IsFractionRing.lift hinj : FractionRing A →+* ℂ)
    (IsFractionRing.lift hinj₂ : FractionRing A →+* ℂ)
  refine ⟨τ, RingHom.ext fun a ↦ ?_⟩
  have h1 := congrArg (fun f : FractionRing A →+* ℂ ↦ f (algebraMap A (FractionRing A) a)) hτ
  simpa [IsFractionRing.lift_algebraMap] using h1

/-- Zero-typeclass-friction corollary of `exists_complexAut_extend`: assumes only `[CommRing A]`,
`Function.Injective φ₁`, and `IsAlgebraic ℚ` on the images of `φ₁` and `φ₂` (e.g. `CycAway`). -/
private theorem isAlgebraic_inv {z : ℂ} (hz : IsAlgebraic ℚ z) : IsAlgebraic ℚ z⁻¹ := by
  by_cases hz0 : z = 0
  · subst hz0; simpa using (isAlgebraic_zero : IsAlgebraic ℚ (0 : ℂ))
  obtain ⟨p, hp0, hp⟩ := hz
  let n : ℕ := p.natDegree
  let q : ℚ[X] := ∑ i ∈ Finset.range (n + 1), Polynomial.C (p.coeff (n - i)) * Polynomial.X ^ i
  have hq0 : q ≠ 0 := by
    intro h0
    have hc : q.coeff 0 = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [sum_C_mul_X_pow_coeff] at hc
    simp [Finset.mem_range] at hc
    exact hp0 (Polynomial.leadingCoeff_eq_zero.mp hc)
  refine ⟨q, hq0, mul_left_cancel₀ (pow_ne_zero n hz0) ?_⟩
  rw [mul_zero, map_sum, Finset.mul_sum]
  calc ∑ i ∈ Finset.range (n + 1),
        z ^ n * Polynomial.aeval z⁻¹ (Polynomial.C (p.coeff (n - i)) * Polynomial.X ^ i)
      = ∑ i ∈ Finset.range (n + 1), (algebraMap ℚ ℂ) (p.coeff (n - i)) * z ^ (n - i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          simp only [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
          rw [mul_left_comm]
          congr 1
          conv_lhs => rw [← Nat.sub_add_cancel hi_le]
          rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hz0, one_pow, mul_one]
    _ = ∑ i ∈ Finset.range (n + 1), (algebraMap ℚ ℂ) (p.coeff i) * z ^ i := by
          simpa using Finset.sum_range_reflect (fun i ↦ (algebraMap ℚ ℂ) (p.coeff i) * z ^ i) (n + 1)
    _ = Polynomial.aeval z p := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    _ = 0 := hp

theorem exists_complexAut_extend_of_isAlgebraic {A : Type} [CommRing A]
    (φ₁ φ₂ : A →+* ℂ) (hinj : Function.Injective φ₁)
    (h1 : ∀ a, IsAlgebraic ℚ (φ₁ a)) (h2 : ∀ a, IsAlgebraic ℚ (φ₂ a)) :
    ∃ τ : ℂ ≃+* ℂ, τ.toRingHom.comp φ₁ = φ₂ := by
  let _ : IsDomain A := Function.Injective.isDomain φ₁ hinj
  let _ : CharZero A := ⟨fun m n h ↦
    Nat.cast_injective (by simpa only [map_natCast] using congrArg φ₁ h)⟩
  let _ : CharZero (FractionRing A) := inferInstance
  let _ : Algebra ℚ (FractionRing A) := inferInstance
  let ψ : FractionRing A →+* ℂ := IsFractionRing.lift hinj
  have hψ_inj : Function.Injective ψ := RingHom.injective ψ
  have _ : Algebra.IsAlgebraic ℚ (FractionRing A) := ⟨fun x ↦ by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A) x
    have hx_alg : IsAlgebraic ℚ
        (ψ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b)) := by
      have hmk : ψ (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) =
          φ₁ a * (φ₁ b)⁻¹ := by
        rw [map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap, div_eq_mul_inv]
      rw [hmk]
      exact ((h1 a).isIntegral.mul (isAlgebraic_inv (h1 b)).isIntegral).isAlgebraic
    obtain ⟨p, hp0, hp⟩ := hx_alg
    refine ⟨p, hp0, hψ_inj ?_⟩
    rw [map_zero, ← hp]
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eq_ratCast, map_ratCast]⟩
  exact exists_complexAut_extend φ₁ φ₂ hinj h2

end Lib.HilbertModularForms.Silliman.ConstTerm.ComplexAut
