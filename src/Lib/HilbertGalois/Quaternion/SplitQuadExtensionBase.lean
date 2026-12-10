module

public import Lib.HilbertGalois.Rational.SplittingPrimes
public import Lib.HilbertModularForms.Analytic.Adelic
public import Mathlib.RingTheory.Ideal.Norm.RelNorm
import Lib.ClassField.Places.DecompositionCompletion
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Split totally real quadratic extensions `F₀ = F(√d) ⊆ New.Ω` and lifted level/character

Generalizes `Rational.SplittingPrimes` and `Rational.LiftChar`
to arbitrary totally real `F ⊆ New.Ω`, constructing `quadExtField`, `quadExtGalAut`, `quadExtLevel`,
and `quadExtChar`, and proving all field/level/character clauses of `split_quadratic_baseChange`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms Lib.HilbertGalois.Rational TauCeti.GlobalNumberFields Polynomial
open scoped NumberField nonZeroDivisors

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

/-- The totally real quadratic extension `F₀ = F(√d)` inside `New.Ω`. -/
def quadExtField (d : ℕ) : IntermediateField F New.Ω :=
  IntermediateField.adjoin F {realQuadSqrt d}

/-- `√d` viewed as an element of `quadExtField F d`. -/
def quadExtSqrtMem (d : ℕ) : quadExtField F d :=
  ⟨realQuadSqrt d, IntermediateField.subset_adjoin F {realQuadSqrt d} rfl⟩

/-- `quadExtField F d` is a number field. -/
instance instNumberField_quadExtField (d : ℕ) : NumberField (quadExtField F d) := by
  have hint : IsIntegral F (realQuadSqrt d) :=
    ⟨X ^ 2 - C (d : F), monic_X_pow_sub_C _ two_ne_zero, by simp [realQuadSqrt_sq]⟩
  have : FiniteDimensional F (quadExtField F d) :=
    IntermediateField.adjoin.finiteDimensional hint
  exact NumberField.of_module_finite F (quadExtField F d)

/-- The Galois involution `σ ∈ Gal(F(√d)/F)` characterized by `σ(√d) = -√d`. -/
def quadExtGalAut (d : ℕ) : quadExtField F d ≃ₐ[F] quadExtField F d :=
  Classical.epsilon fun σ : quadExtField F d ≃ₐ[F] quadExtField F d ↦
    σ (quadExtSqrtMem F d) = -quadExtSqrtMem F d

/-- The lifted level ideal `𝔫₀ = 𝔫 · 𝓞_{F(√d)}`. -/
def quadExtLevel (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) : (Ideal (𝓞 (quadExtField F d)))⁰ :=
  ⟨Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1, by
    rw [mem_nonZeroDivisors_iff_ne_zero]; intro h
    have h0 : 𝔫.1 ≠ ⊥ := by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have hmap := Ideal.mem_map_of_mem (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) hx
    rw [show Ideal.map (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) 𝔫.1 = ⊥ from h,
      Ideal.mem_bot] at hmap
    exact hx0 ((FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 (quadExtField F d))) (by simpa using hmap))⟩

/-- Canonical relative norm homomorphism `G_{𝔫₀}^+ →* G_𝔫^+` on narrow ray class groups. -/
def quadNormRayClassMap (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰) :
    NarrowRayClassGroup (quadExtLevel F d 𝔫) →* NarrowRayClassGroup 𝔫 :=
  Classical.epsilon fun φ : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* NarrowRayClassGroup 𝔫 ↦
    ∀ (𝔞 : Ideal (𝓞 (quadExtField F d)))
      (h𝔞 : 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus (quadExtLevel F d 𝔫)))
      (hN : Ideal.relNorm (𝓞 F) 𝔞 ∈ integralIdealsPrimeTo (narrowRayModulus 𝔫)),
      φ (idealClass (narrowRayModulus (quadExtLevel F d 𝔫)) ⟨𝔞, h𝔞⟩) =
        idealClass (narrowRayModulus 𝔫) ⟨Ideal.relNorm (𝓞 F) 𝔞, hN⟩

/-- Base-change nebentypus character `ψ₀ = ψ ∘ N_{F(√d)/F}`. -/
def quadExtChar {A : Type*} [CommRing A] (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (ψ : NarrowRayClassGroup 𝔫 →* Aˣ) : NarrowRayClassGroup (quadExtLevel F d 𝔫) →* Aˣ :=
  ψ.comp (quadNormRayClassMap F d 𝔫)

omit [NumberField F] in
private lemma isIntegral_quadSqrt (d : ℕ) : IsIntegral F (realQuadSqrt d) :=
  ⟨X ^ 2 - C (d : F), monic_X_pow_sub_C _ two_ne_zero, by simp [realQuadSqrt_sq]⟩

omit [NumberField F] in
private lemma quadExtSqrtMem_sq (d : ℕ) : (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
  Subtype.ext (realQuadSqrt_sq d)

omit [NumberField F] in
lemma isTotallyReal_quadExtField [NumberField.IsTotallyReal F] {d : ℕ} (hd : 0 < d) :
    NumberField.IsTotallyReal (quadExtField F d) := by
  rw [NumberField.isTotallyReal_iff]; intro v; rw [← v.mk_embedding, InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
  have h2 : (v.embedding (quadExtSqrtMem F d)) ^ 2 = ((Real.sqrt d : ℂ)) ^ 2 := by
    rw [← map_pow, quadExtSqrtMem_sq, map_natCast, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_pos.mpr hd).le]; simp
  have hreal : starRingEnd ℂ (v.embedding (quadExtSqrtMem F d)) = v.embedding (quadExtSqrtMem F d) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with h | h <;> simp [h]
  have hF_real : ∀ x : F, starRingEnd ℂ (v.embedding (algebraMap F (quadExtField F d) x)) =
      v.embedding (algebraMap F (quadExtField F d) x) := fun x ↦ by
    have hinf : (InfinitePlace.mk (v.embedding.comp (algebraMap F (quadExtField F d)))).IsReal :=
      (NumberField.isTotallyReal_iff (K := F)).mp inferInstance _
    rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff] at hinf; exact RingHom.congr_fun hinf x
  let _ : Algebra F ℂ := (v.embedding.comp (algebraMap F (quadExtField F d))).toAlgebra
  exact RingHom.ext fun x ↦ congrArg (fun h : quadExtField F d →ₐ[F] ℂ ↦ h x)
    ((IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)).algHom_ext
      (f := { toRingHom := (starRingEnd ℂ).comp v.embedding, commutes' := hF_real })
      (g := { toRingHom := v.embedding, commutes' := fun _ ↦ rfl }) hreal)

private lemma minpoly_quadExtSqrt {d : ℕ} (hnsq : ∀ r : F, r ^ 2 ≠ (d : F)) :
    minpoly F (realQuadSqrt d) = X ^ 2 - C (d : F) := by
  refine (minpoly.eq_of_irreducible_of_monic ?_ (by simp [realQuadSqrt_sq]) (monic_X_pow_sub_C _ two_ne_zero)).symm
  rw [irreducible_iff]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; have h2 : (X ^ 2 - C (d : F)).natDegree = 2 := by { compute_degree! }; omega, fun A B hAB ↦ by
    by_contra! hnot
    have hA0 : A ≠ 0 := fun h ↦ (monic_X_pow_sub_C (d : F) two_ne_zero).ne_zero (by simp [h] at hAB; exact hAB)
    have hB0 : B ≠ 0 := fun h ↦ (monic_X_pow_sub_C (d : F) two_ne_zero).ne_zero (by simp [h] at hAB; exact hAB)
    have hdeg : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hA0 hB0, ← hAB]; compute_degree!
    have hAd : A.natDegree ≠ 0 := fun (h : A.natDegree = 0) ↦ hnot.1 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hA0, h]; rfl))
    have hBd : B.natDegree ≠ 0 := fun (h : B.natDegree = 0) ↦ hnot.2 (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hB0, h]; rfl))
    have hA1 : A.natDegree = 1 := by omega
    have hA_eq : A = C (A.coeff 1) * X + C (A.coeff 0) := by simpa [leadingCoeff, hA1] using eq_X_add_C_of_degree_eq_one (p := A) (by rw [degree_eq_natDegree hA0, hA1]; rfl)
    have hc1 : A.coeff 1 ≠ 0 := by simpa [leadingCoeff, hA1] using leadingCoeff_ne_zero.mpr hA0
    have hAr : A.eval (-A.coeff 0 / A.coeff 1) = 0 := by
      let r := -A.coeff 0 / A.coeff 1; change A.eval r = 0; rw [hA_eq, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ hc1, neg_add_cancel]
    exact hnsq _ (by simpa [sub_eq_zero] using (show (X ^ 2 - C (d : F) : F[X]).eval (-A.coeff 0 / A.coeff 1) = 0 by rw [hAB, eval_mul, hAr, zero_mul]))⟩

private lemma quadExtGalAut_sqrt {d : ℕ} (hnsq : ∀ r : F, r ^ 2 ≠ (d : F)) :
    quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d := by
  let pb : PowerBasis F (quadExtField F d) := IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)
  have hmin : minpoly F pb.gen = X ^ 2 - C (d : F) := by
    change minpoly F (quadExtSqrtMem F d) = _; rw [← minpoly.algebraMap_eq (quadExtField F d).val.injective]; exact minpoly_quadExtSqrt F hnsq
  have hroot : aeval (-quadExtSqrtMem F d) (minpoly F pb.gen) = 0 := by rw [hmin]; simp [quadExtSqrtMem_sq]
  let f := pb.lift (-quadExtSqrtMem F d) hroot; have hf_gen : f pb.gen = -pb.gen := pb.lift_gen _ hroot
  have hf_sq : f.comp f = AlgHom.id F (quadExtField F d) := pb.algHom_ext (by rw [AlgHom.comp_apply, hf_gen, map_neg, hf_gen, neg_neg, AlgHom.id_apply])
  exact Classical.epsilon_spec (p := fun σ : quadExtField F d ≃ₐ[F] quadExtField F d ↦ σ (quadExtSqrtMem F d) = -quadExtSqrtMem F d) ⟨AlgEquiv.ofAlgHom f f hf_sq hf_sq, hf_gen⟩

lemma isGalois_quadExtField (d : ℕ) : IsGalois F (quadExtField F d) := by
  have : IsSplittingField F (quadExtField F d) (X ^ 2 - C (d : F)) :=
    { splits' := by
        have hf : (X ^ 2 - C (d : F)).map (algebraMap F (quadExtField F d)) = (X - C (quadExtSqrtMem F d)) * (X - C (-quadExtSqrtMem F d)) := by
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, map_natCast, ← quadExtSqrtMem_sq F d, C_pow, C_neg]; ring
        rw [hf]; exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
      adjoin_rootSet' := by
        rw [eq_top_iff]; rintro x -; obtain ⟨f, _, rfl⟩ := (IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)).exists_eq_aeval x
        have hmem : quadExtSqrtMem F d ∈ (X ^ 2 - C (d : F)).rootSet (quadExtField F d) := by rw [mem_rootSet_of_ne (monic_X_pow_sub_C (d : F) two_ne_zero).ne_zero]; simp [quadExtSqrtMem_sq]
        exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hmem) (aeval_mem_adjoin_singleton F (quadExtSqrtMem F d)) }
  exact { to_isSeparable := inferInstance, to_normal := Normal.of_isSplittingField (X ^ 2 - C (d : F)) }

omit [NumberField F] in
private lemma quadExtGalAut_sq {d : ℕ} (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (x : quadExtField F d) :
    quadExtGalAut F d (quadExtGalAut F d x) = x :=
  congrArg (· x) ((IntermediateField.adjoin.powerBasis (isIntegral_quadSqrt F d)).algHom_ext
    (f := (quadExtGalAut F d).toAlgHom.comp (quadExtGalAut F d).toAlgHom) (g := AlgHom.id F _) (by erw [AlgHom.comp_apply, hσ, map_neg, hσ, neg_neg]; rfl))

private lemma quadExtGalAut_ne_one {d : ℕ} (hd : 0 < d) (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    quadExtGalAut F d ≠ AlgEquiv.refl := fun h ↦ by
  have h1 : -quadExtSqrtMem F d = quadExtSqrtMem F d := by rw [← hσ, h]; rfl
  have h0 : quadExtSqrtMem F d = 0 := (mul_eq_zero.mp (by linear_combination -h1 : (2 : quadExtField F d) * quadExtSqrtMem F d = 0)).resolve_left (by norm_num)
  exact hd.ne' (Nat.cast_injective (R := quadExtField F d) (by rw [← quadExtSqrtMem_sq F d, h0, zero_pow two_ne_zero]; exact Nat.cast_zero.symm))

private lemma eq_ratPlace_of_mem_nat {p : ℕ} (hp : p.Prime) {v : HeightOneSpectrum (𝓞 ℚ)} (hv : (p : 𝓞 ℚ) ∈ v.asIdeal) : v = New.ratPlace hp :=
  v.ext ((New.ratPlace hp).isMaximal.eq_of_le v.isPrime.ne_top (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hv))).symm

open scoped Pointwise in
/-- Existence of a prime `d` (`d ≡ 1 mod 8`) for which `F₀ = F(√d) ⊆ New.Ω` is totally real of
degree `2` over `F`, splits every `v ∣ ℓ`, `v ∈ S`, and `v ∣ 𝔫`, and ramifies at some `q₀ ∉ S`,
`q₀ ∤ 𝔫 ℓ`. -/
theorem exists_splittingPrime_over_field [NumberField.IsTotallyReal F]
    (ℓ : ℕ) [Fact ℓ.Prime] (𝔫 : (Ideal (𝓞 F))⁰) (S : Finset (New.FinPlace F)) :
    ∃ d : ℕ, d.Prime ∧ d % 8 = 1 ∧
      NumberField.IsTotallyReal (quadExtField F d) ∧ Module.finrank F (quadExtField F d) = 2 ∧
      quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d ∧
      (∀ v : New.FinPlace F, (ℓ : 𝓞 F) ∈ v.asIdeal ∨ v ∈ S ∨ v.asIdeal ∣ 𝔫.1 →
        (∃ w₁ w₂ : New.FinPlace (quadExtField F d), w₁ ≠ w₂ ∧ w₁.below F = v ∧ w₂.below F = v ∧
          New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂) ∧
        (∀ w : New.FinPlace (quadExtField F d), w.below F = v → w.q = v.q)) ∧
      (∃ (q₀ : New.FinPlace F) (A : New.ClosurePlace),
        q₀ ∉ S ∧ (ℓ : 𝓞 F) ∉ q₀.asIdeal ∧ ¬ q₀.asIdeal ∣ 𝔫.1 ∧ New.IsPlaceOver A q₀ ∧
        ∃ s ∈ New.inertiaGroup Gal(New.Ω/F) A,
          ∃ x : quadExtField F d, s (algebraMap (quadExtField F d) New.Ω x) ≠
            algebraMap (quadExtField F d) New.Ω x) := by
  classical
  let F_range : IntermediateField ℚ New.Ω := (algebraMap F New.Ω).toRatAlgHom.fieldRange
  let eF : F ≃ₐ[ℚ] F_range := (algebraMap F New.Ω).toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ F_range := eF.toLinearEquiv.finiteDimensional
  let U_F : Subgroup Gal(New.Ω/ℚ) := F_range.fixingSubgroup
  have hU_F_open : U_F.IsOpen := IntermediateField.fixingSubgroup_isOpen F_range
  let S_ram : Finset (HeightOneSpectrum (𝓞 ℚ)) := (Filter.eventually_cofinite.mp (New.finite_ramified hU_F_open)).toFinset
  have hN0 : Ideal.absNorm 𝔫.1 ≠ 0 := Ideal.absNorm_eq_zero_iff.not.mpr (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
  let T : ℕ := max (S.sup New.FinPlace.q) (S_ram.sup New.FinPlace.q)
  obtain ⟨d, hd, hT_lt, hd8, hdN, hd_ell, h_ell_sq, h_odd_sq⟩ := exists_splittingPrime hN0 (Fact.out : ℓ.Prime) T
  have : Fact d.Prime := ⟨hd⟩; let v_d := New.ratPlace hd
  obtain ⟨q₀_id, hq₀_p, hq₀_lo⟩ := (inferInstance : Nonempty (v_d.asIdeal.primesOver (𝓞 F)))
  let q₀ : New.FinPlace F := ⟨q₀_id, hq₀_p, Ideal.ne_bot_of_liesOver_of_ne_bot v_d.ne_bot _⟩
  have hq₀_below : q₀.below ℚ = v_d := HeightOneSpectrum.ext hq₀_lo.over.symm
  have hq₀ : (d : 𝓞 F) ∈ q₀.asIdeal := by
    have := Ideal.mem_map_of_mem (algebraMap (𝓞 ℚ) (𝓞 F)) (Ideal.mem_span_singleton_self (d : 𝓞 ℚ))
    rw [map_natCast] at this; exact Ideal.map_le_iff_le_comap.mpr (le_of_eq hq₀_lo.over) this
  let A₀ := New.placeOver q₀; have hA₀ : New.IsPlaceOver A₀ q₀ := q₀.isPlaceOver_placeOver
  have hA₀_rat : New.IsPlaceOver A₀ v_d := hq₀_below ▸ hA₀.isPlaceOver_below
  have hv_ram : v_d ∉ S_ram := fun hmem ↦ by
    have h1 := Finset.le_sup (f := New.FinPlace.q) hmem; rw [New.q_ratPlace hd] at h1
    have h2 := le_max_right (S.sup New.FinPlace.q) (S_ram.sup New.FinPlace.q); omega
  have h_iner_rat : New.inertiaGroup Gal(New.Ω/ℚ) A₀ ≤ U_F := by
    by_contra hnot; exact hv_ram ((Set.Finite.mem_toFinset (Filter.eventually_cofinite.mp (New.finite_ramified hU_F_open))).mpr fun h ↦ hnot (h A₀ hA₀_rat))
  have : Fact U_F.IsOpen := ⟨hU_F_open⟩; let L_rat := New.fixedFieldOf U_F
  let e_rat : F ≃ₐ[ℚ] L_rat := eF.trans (IntermediateField.equivOfEq (New.fixedFieldOf_fixingSubgroup F_range).symm)
  let w₀ := New.FinPlace.comap e_rat.symm.toRingHom q₀
  have hw₀ : New.IsPlaceOver A₀ w₀ := fun x ↦ by
    have hx : algebraMap L_rat New.Ω x = algebraMap F New.Ω (e_rat.symm x) := by
      have h1 : (e_rat (e_rat.symm x) : New.Ω) = (x : New.Ω) := congrArg Subtype.val (e_rat.apply_symm_apply x)
      exact h1.symm
    change A₀.valuation (algebraMap L_rat New.Ω x) < 1 ↔ RingOfIntegers.mapRingHom e_rat.symm.toRingHom x ∈ q₀.asIdeal
    rw [hx, show (algebraMap F New.Ω) (e_rat.symm ↑x) = algebraMap F New.Ω ↑(RingOfIntegers.mapRingHom e_rat.symm.toRingHom x) from rfl, hA₀]
  have he1 : w₀.asIdeal.ramificationIdx (𝓞 ℚ) = 1 := (hA₀_rat.ramification_in_tower U_F hw₀).2.1 h_iner_rat
  have hw₀_lies : w₀.asIdeal.LiesOver v_d.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal (hw₀.isPlaceOver_below.unique hA₀_rat).symm⟩
  have hw₀_val : w₀.valuation L_rat (d : L_rat) = WithZero.exp (-1) := by
    have hvl := HeightOneSpectrum.valuation_liesOver L_rat v_d w₀ (d : ℚ); rw [New.valuation_ratPlace hd, he1, pow_one] at hvl; exact (by simpa using hvl.symm)
  have hnsq : ∀ r : F, r ^ 2 ≠ (d : F) := fun r hr ↦ by
    have hval := congrArg (w₀.valuation L_rat) (show (e_rat r) ^ 2 = (d : L_rat) by rw [← map_pow, hr, map_natCast])
    rw [map_pow, hw₀_val] at hval; have hlog := congrArg WithZero.log hval; rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at hlog; omega
  have h2 : Module.finrank F (quadExtField F d) = 2 := by
    rw [quadExtField, IntermediateField.adjoin.finrank (isIntegral_quadSqrt F d), minpoly_quadExtSqrt F hnsq]; compute_degree!
  have hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d := quadExtGalAut_sqrt F hnsq
  have hq₀_val : q₀.valuation F (d : F) = WithZero.exp (-1) := by
    have hlt : q₀.valuation F (d : F) < 1 := by change q₀.valuation F (algebraMap (𝓞 F) F (d : 𝓞 F)) < 1; rw [valuation_of_algebraMap, intValuation_lt_one_iff_mem]; exact hq₀
    by_contra hne
    have hle : q₀.valuation F (d : F) ≤ WithZero.exp (-2) := by
      have hnz : q₀.valuation F (d : F) ≠ 0 := (q₀.valuation F).ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hd.ne_zero)
      rw [← WithZero.exp_log hnz] at hlt hne ⊢; rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
      have hne' : (q₀.valuation F (d : F)).log ≠ -1 := fun h ↦ hne (by rw [h])
      exact WithZero.exp_le_exp.mpr (by omega)
    have hmem2 : (d : 𝓞 F) ∈ q₀.asIdeal ^ 2 := by rw [← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := F)]; simpa using hle
    let φ := (RingOfIntegers.mapRingEquiv e_rat.toRingEquiv).toRingHom
    have hw₀_eq : w₀.asIdeal = q₀.asIdeal.map φ := le_antisymm
      (fun z hz ↦ by rw [← (RingOfIntegers.mapRingEquiv e_rat.toRingEquiv).apply_symm_apply z]; exact Ideal.mem_map_of_mem φ hz)
      (Ideal.map_le_iff_le_comap.mpr fun y hy ↦ show RingOfIntegers.mapRingHom e_rat.symm.toRingHom (φ y) ∈ q₀.asIdeal by rwa [show RingOfIntegers.mapRingHom e_rat.symm.toRingHom (φ y) = y from Subtype.ext (e_rat.symm_apply_apply _)])
    have hmem_w : (d : 𝓞 L_rat) ∈ w₀.asIdeal ^ 2 := by
      rw [hw₀_eq, ← Ideal.map_pow, ← map_natCast φ d]; exact Ideal.mem_map_of_mem φ hmem2
    have hle2 : w₀.valuation L_rat (d : L_rat) ≤ WithZero.exp (-2) := by
      rw [show (d : L_rat) = algebraMap (𝓞 L_rat) L_rat (d : 𝓞 L_rat) from rfl, valuation_of_algebraMap]
      simpa using (intValuation_le_pow_iff_mem w₀ (d : 𝓞 L_rat) 2).mpr hmem_w
    rw [hw₀_val, WithZero.exp_le_exp] at hle2; omega
  have hqd_dvd : d ∣ q₀.q := by
    have hpow := Ideal.absNorm_pow_inertiaDeg v_d.asIdeal q₀.asIdeal; rw [← New.FinPlace.q, ← New.FinPlace.q, New.q_ratPlace hd] at hpow
    rw [← hpow]; exact dvd_pow_self d (Ideal.inertiaDeg_pos q₀.asIdeal (𝓞 ℚ)).ne'
  have hq₀_S : q₀ ∉ S := fun hmem ↦ by
    have := Finset.le_sup (f := New.FinPlace.q) hmem; have := Nat.le_of_dvd (New.FinPlace.q_pos q₀) hqd_dvd; have := le_max_left (S.sup New.FinPlace.q) (S_ram.sup New.FinPlace.q); omega
  have hq₀_ell : (ℓ : 𝓞 F) ∉ q₀.asIdeal := fun hmem ↦ hd_ell <| by
    have h1 : q₀.below ℚ = New.ratPlace Fact.out := eq_ratPlace_of_mem_nat Fact.out (by change algebraMap (𝓞 ℚ) (𝓞 F) (ℓ : 𝓞 ℚ) ∈ q₀.asIdeal; rwa [map_natCast])
    have hqeq := congrArg New.FinPlace.q (hq₀_below.symm.trans h1); rwa [New.q_ratPlace hd, New.q_ratPlace Fact.out] at hqeq
  have hq₀_n : ¬ q₀.asIdeal ∣ 𝔫.1 := fun hdvd ↦ hdN <| hqd_dvd.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdvd))
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d; let U₀ := (quadExtField F d).fixingSubgroup
  have : Fact U₀.IsOpen := ⟨IntermediateField.fixingSubgroup_isOpen _⟩; let L₀ := New.fixedFieldOf U₀
  let e₀ : quadExtField F d ≃ₐ[F] L₀ := IntermediateField.equivOfEq (New.fixedFieldOf_fixingSubgroup _).symm; have : IsGalois F L₀ := IsGalois.of_algEquiv e₀
  refine ⟨d, hd, hd8, isTotallyReal_quadExtField F hd.pos, h2, hσ, fun v hv ↦ ?_, q₀, A₀, hq₀_S, hq₀_ell, hq₀_n, hA₀, ?_⟩
  · let v_rat := v.below ℚ; obtain ⟨p, -, -, hp_mem, hp, -⟩ := v_rat.asIdeal.exists_prime_and_absNorm_eq_pow; have : Fact p.Prime := ⟨hp⟩
    have hv_rat : v_rat = New.ratPlace hp := eq_ratPlace_of_mem_nat hp hp_mem
    have hp_dvd_q : p ∣ v.q := by
      have hpow := Ideal.absNorm_pow_inertiaDeg v_rat.asIdeal v.asIdeal; rw [← New.FinPlace.q, ← New.FinPlace.q, hv_rat, New.q_ratPlace hp] at hpow
      rw [← hpow]; exact dvd_pow_self p (Ideal.inertiaDeg_pos v.asIdeal (𝓞 ℚ)).ne'
    have hp_ne : p ≠ d := by
      rcases hv with hℓ | hS | hn
      · have h1 : v_rat = New.ratPlace Fact.out := eq_ratPlace_of_mem_nat Fact.out (by change algebraMap (𝓞 ℚ) (𝓞 F) (ℓ : 𝓞 ℚ) ∈ v.asIdeal; rwa [map_natCast])
        have hpe := congrArg New.FinPlace.q (hv_rat.symm.trans h1); rw [New.q_ratPlace hp, New.q_ratPlace Fact.out] at hpe; exact hpe ▸ hd_ell.symm
      · have := Finset.le_sup (f := New.FinPlace.q) hS; have := Nat.le_of_dvd (New.FinPlace.q_pos v) hp_dvd_q; have := le_max_left (S.sup New.FinPlace.q) (S_ram.sup New.FinPlace.q); omega
      · intro hpd; subst hpd; exact hdN (hp_dvd_q.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hn)))
    have hsplit_p : p = 2 ∨ ∃ x : ZMod p, x ^ 2 = (d : ZMod p) := by
      rcases hv with hℓ | hS | hn
      · have h1 : v_rat = New.ratPlace Fact.out := eq_ratPlace_of_mem_nat Fact.out (by change algebraMap (𝓞 ℚ) (𝓞 F) (ℓ : 𝓞 ℚ) ∈ v.asIdeal; rwa [map_natCast])
        have hpe := congrArg New.FinPlace.q (hv_rat.symm.trans h1); rw [New.q_ratPlace hp, New.q_ratPlace Fact.out] at hpe; subst hpe; exact Or.inr h_ell_sq
      · rcases eq_or_ne p 2 with rfl | hp2; exact Or.inl rfl
        exact Or.inr (h_odd_sq p hp (hp.odd_of_ne_two hp2) (.inl (le_trans (Nat.le_of_dvd (New.FinPlace.q_pos v) hp_dvd_q) (le_trans (Finset.le_sup (f := New.FinPlace.q) hS) (le_max_left _ _)))))
      · rcases eq_or_ne p 2 with rfl | hp2; exact Or.inl rfl
        exact Or.inr (h_odd_sq p hp (hp.odd_of_ne_two hp2) (.inr (hp_dvd_q.trans (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hn)))))
    let A := New.placeOver v; have hA : New.IsPlaceOver A v := v.isPlaceOver_placeOver
    have hdec_rat := decompGroup_le_fixingSubgroup_of_split hd hd8 hp hp_ne hsplit_p hp_mem hA.isPlaceOver_below
    have hdec : New.decompGroup Gal(New.Ω/F) A ≤ U₀ := fun g hg ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ by
      have hsq : g (realQuadSqrt d) = realQuadSqrt d :=
        ((IntermediateField.mem_fixingSubgroup_iff _ _).mp
          (hdec_rat (by rw [New.mem_decompGroup_iff] at hg ⊢; exact hg : g.restrictScalars ℚ ∈ New.decompGroup Gal(New.Ω/ℚ) A)))
          (realQuadSqrt d) (IntermediateField.subset_adjoin _ _ rfl)
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy => obtain rfl : y = realQuadSqrt d := hy; exact hsq
      | algebraMap q => exact g.commutes q
      | add _ _ _ _ a b => exact (map_add g _ _).trans (congrArg₂ (· + ·) a b)
      | mul _ _ _ _ a b => exact (map_mul g _ _).trans (congrArg₂ (· * ·) a b)
      | inv _ _ a => exact (map_inv₀ g _).trans (congrArg Inv.inv a)
    obtain ⟨wL, hwL, hwL_below⟩ := hA.exists_above (L := L₀); have hram := hA.ramification_in_tower U₀ hwL; have hwL_q : wL.q = v.q := (hram.1 hdec).1
    have hcard : {u : New.FinPlace L₀ | u.below F = v}.ncard = 2 := by
      have hmul : {u : New.FinPlace L₀ | u.below F = wL.below F}.ncard *
          (wL.asIdeal.ramificationIdx (𝓞 F) * wL.asIdeal.inertiaDeg (𝓞 F)) = Module.finrank F L₀ :=
        New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg wL
      rw [hwL_below, ← hram.2.2, U₀.relIndex_eq_one.mpr hdec, mul_one, ← e₀.toLinearEquiv.finrank_eq, h2] at hmul; exact hmul
    obtain ⟨uL, huL_below, huL_ne⟩ : ∃ uL : New.FinPlace L₀, uL.below F = v ∧ uL ≠ wL := by
      by_contra! h_all; have hle1 := Set.ncard_le_ncard (show {u : New.FinPlace L₀ | u.below F = v} ⊆ {wL} from fun u hu ↦ h_all u hu) (Set.finite_singleton wL)
      rw [Set.ncard_singleton, hcard] at hle1; omega
    let w₁ := New.FinPlace.comap e₀.toRingHom wL; let w₂ := New.FinPlace.comap e₀.toRingHom uL
    have hw_below : ∀ u : New.FinPlace L₀, u.below F = v → (New.FinPlace.comap e₀.toRingHom u).below F = v := fun u hu ↦ by
      rw [← hu]; ext x; change RingOfIntegers.mapRingHom (algebraMap F L₀) x ∈ u.asIdeal ↔ _
      change RingOfIntegers.mapRingHom e₀.toRingHom (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) ∈ u.asIdeal ↔ _
      rw [show RingOfIntegers.mapRingHom e₀.toRingHom (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) =
        RingOfIntegers.mapRingHom (algebraMap F L₀) x from Subtype.ext (e₀.commutes x)]; rfl
    have hw_ne : w₁ ≠ w₂ := fun h ↦ huL_ne (HeightOneSpectrum.ext (Ideal.ext fun z ↦ by
      let y := RingOfIntegers.mapRingHom e₀.symm.toRingHom z
      have hy : ∀ u : New.FinPlace L₀, z ∈ u.asIdeal ↔ y ∈ (New.FinPlace.comap e₀.toRingHom u).asIdeal := fun u ↦ by
        change z ∈ u.asIdeal ↔ RingOfIntegers.mapRingHom e₀.toRingHom y ∈ u.asIdeal
        rw [show RingOfIntegers.mapRingHom e₀.toRingHom y = z from Subtype.ext (e₀.apply_symm_apply _)]
      exact (hy uL).trans ((iff_of_eq (congrArg (y ∈ ·.asIdeal) h.symm)).trans (hy wL).symm)))
    have hw₁_below : w₁.below F = v := hw_below wL hwL_below; have hw₂_below : w₂.below F = v := hw_below uL huL_below
    have hw₁_q : w₁.q = v.q := by
      let φ := (RingOfIntegers.mapRingEquiv e₀.toRingEquiv).toRingHom
      have hcard_eq : Nat.card (𝓞 (quadExtField F d) ⧸ w₁.asIdeal) = Nat.card (𝓞 L₀ ⧸ wL.asIdeal) :=
        Nat.card_congr (Equiv.ofBijective (Ideal.quotientMap wL.asIdeal φ fun _ hx ↦ hx)
          ⟨fun x y hxy ↦ by obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x; obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y; exact Ideal.Quotient.eq.mpr ((Ideal.Quotient.eq.mp hxy : φ (x - y) ∈ wL.asIdeal)),
           fun y ↦ by obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ (RingOfIntegers.mapRingEquiv e₀.symm.toRingEquiv y), congrArg (Ideal.Quotient.mk wL.asIdeal) (Subtype.ext (e₀.apply_symm_apply _))⟩⟩)
      rw [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply, hcard_eq, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, ← New.FinPlace.q, hwL_q]
    have hcomap : New.FinPlace.comap (quadExtGalAut F d).toRingHom w₁ = w₂ := by
      have : w₁.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₁_below.symm⟩
      have : w₂.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₂_below.symm⟩
      obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup v.asIdeal w₁.asIdeal w₂.asIdeal (quadExtField F d ≃ₐ[F] quadExtField F d)
      have hτ_ne : τ ≠ AlgEquiv.refl := fun h ↦ hw_ne (HeightOneSpectrum.ext (by
        have hτ' := hτ; rw [h] at hτ'
        exact (one_smul (quadExtField F d ≃ₐ[F] quadExtField F d) w₁.asIdeal).symm.trans hτ'))
      have hτ_eq : τ = quadExtGalAut F d := by
        have hcardG : Fintype.card (quadExtField F d ≃ₐ[F] quadExtField F d) = 2 := by rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, h2]
        by_contra hne
        have h3 : ({AlgEquiv.refl, τ, quadExtGalAut F d} : Finset (quadExtField F d ≃ₐ[F] quadExtField F d)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]; simpa using hne; simp [hτ_ne.symm, (quadExtGalAut_ne_one F hd.pos hσ).symm]
        exact absurd (h3 ▸ Finset.card_le_univ _) (by omega)
      subst hτ_eq; ext x; change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom x ∈ w₁.asIdeal ↔ x ∈ w₂.asIdeal
      rw [← hτ, Ideal.mem_pointwise_smul_iff_inv_smul_mem,
        show (quadExtGalAut F d)⁻¹ • x = RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom x from Subtype.ext
          (by change (quadExtGalAut F d)⁻¹ (x : quadExtField F d) = quadExtGalAut F d (x : quadExtField F d)
              exact (quadExtGalAut F d).symm_apply_eq.mpr (quadExtGalAut_sq F hσ _).symm)]
    refine ⟨⟨w₁, w₂, hw_ne, hw₁_below, hw₂_below, hcomap⟩, fun w hw ↦ ?_⟩
    have : w₁.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw₁_below.symm⟩
    have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
    have hf1 : w₁.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      have hpow := Ideal.absNorm_pow_inertiaDeg v.asIdeal w₁.asIdeal; rw [← New.FinPlace.q, ← New.FinPlace.q, hw₁_q] at hpow
      exact Nat.pow_right_injective v.one_lt_q (hpow.trans (pow_one _).symm)
    have hfeq : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
      rw [← Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (quadExtField F d ≃ₐ[F] quadExtField F d),
        Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w₁.asIdeal (quadExtField F d ≃ₐ[F] quadExtField F d), hf1]
    have hpow := Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal; rw [hfeq, pow_one] at hpow; exact hpow.symm
  · obtain ⟨w, hw, hw_below⟩ := hA₀.exists_above (L := L₀)
    have : w.asIdeal.LiesOver q₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw_below.symm⟩
    have hval := HeightOneSpectrum.valuation_liesOver L₀ q₀ w (d : F)
    have hsq : algebraMap F L₀ (d : F) = (e₀ (quadExtSqrtMem F d)) ^ 2 := by rw [← map_pow, quadExtSqrtMem_sq, map_natCast, map_natCast]
    rw [hq₀_val, hsq, map_pow] at hval
    have he_ne : w.asIdeal.ramificationIdx (𝓞 F) ≠ 1 := by
      have hlog := congrArg WithZero.log hval; rw [WithZero.log_pow, WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul, nsmul_eq_mul] at hlog; omega
    by_contra! hsub; exact he_ne ((hA₀.ramification_in_tower U₀ hw).2.1 fun s hs ↦ (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx ↦ hsub s hs ⟨x, hx⟩)

/-- Every prime of `F(√d)` above `ℓ` divides `quadExtLevel F d 𝔫` when every `v ∣ ℓ` divides `𝔫`. -/
theorem quadExtLevel_dvd_of_mem (d ℓ : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (hℓ : ∀ v : HeightOneSpectrum (𝓞 F), (ℓ : 𝓞 F) ∈ v.asIdeal → v.asIdeal ∣ 𝔫.1)
    (w : HeightOneSpectrum (𝓞 (quadExtField F d))) (hw : (ℓ : 𝓞 (quadExtField F d)) ∈ w.asIdeal) :
    w.asIdeal ∣ (quadExtLevel F d 𝔫).1 :=
  Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mpr (Ideal.le_of_dvd (hℓ (New.FinPlace.below F w)
    (by change algebraMap (𝓞 F) (𝓞 (quadExtField F d)) (ℓ : 𝓞 F) ∈ w.asIdeal; simpa using hw))))

/-- If `w.below F ∤ 𝔫`, then `w ∤ quadExtLevel F d 𝔫`. -/
theorem quadExtLevel_not_dvd_of_below_not_dvd (d : ℕ) (𝔫 : (Ideal (𝓞 F))⁰)
    (w : New.FinPlace (quadExtField F d)) (hw : ¬ (w.below F).asIdeal ∣ 𝔫.1) :
    ¬ w.asIdeal ∣ (quadExtLevel F d 𝔫).1 := fun hdvd ↦
  hw (Ideal.dvd_iff_le.mpr (Ideal.map_le_iff_le_comap.mp (Ideal.dvd_iff_le.mp hdvd)))


end Lib.HilbertGalois
