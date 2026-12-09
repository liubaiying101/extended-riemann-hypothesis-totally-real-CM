module

public import Lib.HilbertGalois.Quaternion.QuadRamLevel
import Lib.ClassField.Places.ValuationSubrings
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.Lemma
import TauCeti.FieldTheory.IntermediateField.ScalarTower
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ResidueField

/-!
# Ramified primes in `F(√d)/F` divide `d` (`d ≡ 1 mod 8`)

Proves `mem_ideal_of_mem_quadRamSet`: if `d % 8 = 1`, `[F(√d) : F] = 2`, and `σ(√d) = -√d`, then
every finite place `v ∈ quadRamSet F d` satisfies `(d : 𝓞 F) ∈ v.asIdeal`.
-/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
  Lib.HilbertModularForms TauCeti.GlobalNumberFields
open scoped Classical nonZeroDivisors NumberField

namespace Lib.HilbertGalois

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]

omit [NumberField F] in
private lemma quadExtSqrtMem_sq_eq (d : ℕ) :
    (quadExtSqrtMem F d) ^ 2 = (d : quadExtField F d) :=
  Subtype.ext (Rational.realQuadSqrt_sq d)

/-- If `d ≡ 1 mod 8`, any finite place of `F` ramified in `F(√d)` divides `d`. -/
theorem mem_ideal_of_mem_quadRamSet {d : ℕ} (hd8 : d % 8 = 1)
    {v : New.FinPlace F} (hv : v ∈ quadRamSet F d) :
    (d : 𝓞 F) ∈ v.asIdeal := by
  obtain ⟨w, rfl, he⟩ := hv
  have : IsGalois F (quadExtField F d) := isGalois_quadExtField F d
  have : w.asIdeal.LiesOver (w.below F).asIdeal := ⟨rfl⟩
  have hmul := New.FinPlace.ncard_mul_ramificationIdx_mul_inertiaDeg (K := F) w
  have hf_pos : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos w.asIdeal (𝓞 F)
  have hcard_pos : 1 ≤ {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard := by
    by_contra! h0
    have h0' : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard = 0 := by omega
    rw [h0', zero_mul] at hmul
    have := Module.finrank_pos (R := F) (M := quadExtField F d)
    omega
  have hint : IsIntegral F (Rational.realQuadSqrt d) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (d : F), Polynomial.monic_X_pow_sub_C _ two_ne_zero,
      by simp [Rational.realQuadSqrt_sq]⟩
  have hle2 : Module.finrank F (quadExtField F d) ≤ 2 := by
    let pb : PowerBasis F (quadExtField F d) := IntermediateField.adjoin.powerBasis hint
    rw [pb.finrank, IntermediateField.adjoin.powerBasis_dim]
    have hdvd : minpoly F (Rational.realQuadSqrt d) ∣ Polynomial.X ^ 2 - Polynomial.C (d : F) :=
      minpoly.dvd F _ (by simp [Rational.realQuadSqrt_sq])
    have hne : (Polynomial.X ^ 2 - Polynomial.C (d : F) : Polynomial F) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero).ne_zero
    exact (Polynomial.natDegree_le_of_dvd hdvd hne).trans (by compute_degree!)
  have h2 : Module.finrank F (quadExtField F d) = 2 := by
    rw [he] at hmul
    have : 2 ≤ Module.finrank F (quadExtField F d) := by nlinarith
    omega
  have hnsq : ∀ r : F, r ^ 2 ≠ (d : F) := fun r hr ↦ by
    have hsub : Rational.realQuadSqrt d = algebraMap F New.Ω r ∨
        Rational.realQuadSqrt d = -algebraMap F New.Ω r := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      rw [Rational.realQuadSqrt_sq, ← map_pow, hr, map_natCast]
    have hmem : Rational.realQuadSqrt d ∈ (⊥ : IntermediateField F New.Ω) := by
      rcases hsub with h | h <;> rw [h]
      · exact (⊥ : IntermediateField F New.Ω).algebraMap_mem r
      · exact (⊥ : IntermediateField F New.Ω).neg_mem ((⊥ : IntermediateField F New.Ω).algebraMap_mem r)
    have hbot : quadExtField F d = ⊥ :=
      le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hmem)) bot_le
    have h1 : Module.finrank F (quadExtField F d) = 1 := by
      rw [hbot, (IntermediateField.botEquiv F New.Ω).toLinearEquiv.finrank_eq, Module.finrank_self]
    omega
  have hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d := by
    let pb : PowerBasis F (quadExtField F d) := IntermediateField.adjoin.powerBasis hint
    have hmin : minpoly F pb.gen = Polynomial.X ^ 2 - Polynomial.C (d : F) := by
      change minpoly F (quadExtSqrtMem F d) = _
      rw [← minpoly.algebraMap_eq (quadExtField F d).val.injective]
      refine (minpoly.eq_of_irreducible_of_monic ?_
        (by
          simp only [map_sub, map_pow, Polynomial.aeval_X, map_natCast, sub_eq_zero]
          change Rational.realQuadSqrt d ^ 2 = (d : New.Ω)
          exact Rational.realQuadSqrt_sq d)
        (Polynomial.monic_X_pow_sub_C _ two_ne_zero)).symm
      rw [irreducible_iff]
      refine ⟨fun hu ↦ by
        have := Polynomial.natDegree_eq_zero_of_isUnit hu
        have hdeg : (Polynomial.X ^ 2 - Polynomial.C (d : F) : Polynomial F).natDegree = 2 := by
          compute_degree!
        omega, fun A B hAB ↦ by
        by_contra! hnot
        have hA0 : A ≠ 0 := fun h ↦ (Polynomial.monic_X_pow_sub_C (d : F) two_ne_zero).ne_zero
          (by simp [h] at hAB; exact hAB)
        have hB0 : B ≠ 0 := fun h ↦ (Polynomial.monic_X_pow_sub_C (d : F) two_ne_zero).ne_zero
          (by simp [h] at hAB; exact hAB)
        have hdeg : A.natDegree + B.natDegree = 2 := by
          rw [← Polynomial.natDegree_mul hA0 hB0, ← hAB]; compute_degree!
        have hAd : A.natDegree ≠ 0 := fun h ↦ hnot.1
          (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hA0, h]; rfl))
        have hBd : B.natDegree ≠ 0 := fun h ↦ hnot.2
          (Polynomial.isUnit_iff_degree_eq_zero.mpr (by rw [Polynomial.degree_eq_natDegree hB0, h]; rfl))
        have hA1 : A.natDegree = 1 := by omega
        have hA_eq := Polynomial.eq_X_add_C_of_degree_eq_one (p := A)
          (by rw [Polynomial.degree_eq_natDegree hA0, hA1]; rfl)
        have hc1 : A.coeff 1 ≠ 0 := by simpa [Polynomial.leadingCoeff, hA1] using
          Polynomial.leadingCoeff_ne_zero.mpr hA0
        have hAr : A.eval (-A.coeff 0 / A.coeff 1) = 0 := by
          conv_lhs => rw [hA_eq]
          simp [Polynomial.leadingCoeff, hA1, mul_div_cancel₀ _ hc1]
        have h0 : (Polynomial.X ^ 2 - Polynomial.C (d : F) : Polynomial F).eval
            (-A.coeff 0 / A.coeff 1) = 0 := by
          rw [hAB, Polynomial.eval_mul, hAr, zero_mul]
        exact hnsq (-A.coeff 0 / A.coeff 1) (by simpa [sub_eq_zero] using h0)⟩
    have hroot : Polynomial.aeval (-quadExtSqrtMem F d) (minpoly F pb.gen) = 0 := by
      rw [hmin]; simp [quadExtSqrtMem_sq_eq]
    let f := pb.lift (-quadExtSqrtMem F d) hroot
    have hf_gen : f pb.gen = -pb.gen := pb.lift_gen _ hroot
    have hf_sq : f.comp f = AlgHom.id F (quadExtField F d) :=
      pb.algHom_ext (by rw [AlgHom.comp_apply, hf_gen, map_neg, hf_gen, neg_neg, AlgHom.id_apply])
    exact Classical.epsilon_spec
      (p := fun σ : quadExtField F d ≃ₐ[F] quadExtField F d ↦ σ (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
      ⟨AlgEquiv.ofAlgHom f f hf_sq hf_sq, hf_gen⟩
  have hcard_eq : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard = 1 := by
    rw [he, h2] at hmul
    have hle : {u : New.FinPlace (quadExtField F d) | u.below F = w.below F}.ncard ≤ 1 := by
      nlinarith
    omega
  have hf_eq : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    rw [he, hcard_eq, h2, one_mul] at hmul; omega
  have hw_stab : New.FinPlace.comap (quadExtGalAut F d).toRingHom w = w := by
    obtain ⟨u₀, hu₀⟩ := Set.ncard_eq_one.mp hcard_eq
    have hw_mem : w ∈ ({u : New.FinPlace (quadExtField F d) | u.below F = w.below F} : Set _) :=
      rfl
    have hσw_below : (New.FinPlace.comap (quadExtGalAut F d).toRingHom w).below F = w.below F := by
      ext x
      change RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
          (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) ∈ w.asIdeal ↔ _
      rw [show RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
          (RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x) =
        RingOfIntegers.mapRingHom (algebraMap F (quadExtField F d)) x from
          Subtype.ext ((quadExtGalAut F d).commutes x)]
      rfl
    have hσw_mem : New.FinPlace.comap (quadExtGalAut F d).toRingHom w ∈
        ({u : New.FinPlace (quadExtField F d) | u.below F = w.below F} : Set _) := hσw_below
    rw [hu₀] at hw_mem hσw_mem
    exact hσw_mem.trans hw_mem.symm
  have hq_eq : w.q = (w.below F).q := by
    have hpow := Ideal.absNorm_pow_inertiaDeg (w.below F).asIdeal w.asIdeal
    rw [hf_eq, pow_one] at hpow
    exact hpow.symm
  let _ : (w.below F).asIdeal.IsMaximal := (w.below F).isMaximal
  let _ : w.asIdeal.IsMaximal := w.isMaximal
  let f : (𝓞 F ⧸ (w.below F).asIdeal) →+* (𝓞 (quadExtField F d) ⧸ w.asIdeal) :=
    Ideal.quotientMap w.asIdeal (algebraMap (𝓞 F) (𝓞 (quadExtField F d))) fun _ hx ↦ hx
  let _ := Fintype.ofFinite (𝓞 F ⧸ (w.below F).asIdeal)
  let _ := Fintype.ofFinite (𝓞 (quadExtField F d) ⧸ w.asIdeal)
  have hcard_q : Fintype.card (𝓞 F ⧸ (w.below F).asIdeal) =
      Fintype.card (𝓞 (quadExtField F d) ⧸ w.asIdeal) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    simpa [New.FinPlace.q, Ideal.absNorm_apply, Submodule.cardQuot_apply] using hq_eq.symm
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Ideal.Quotient.eq.mpr ?_
    change algebraMap (𝓞 F) (𝓞 (quadExtField F d)) (x - y) ∈ w.asIdeal
    rw [map_sub]
    exact Ideal.Quotient.eq.mp hxy
  have hsurj : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_q⟩).2
  let a : quadExtField F d := (1 + quadExtSqrtMem F d) / 2
  have ha_sq : a ^ 2 - a - ((d / 4 : ℕ) : quadExtField F d) = 0 := by
    have hd4 : 4 * (d / 4) + 1 = d := by omega
    have h2ne : (2 : quadExtField F d) ≠ 0 := by norm_num
    have h4ne : (4 : quadExtField F d) ≠ 0 := by norm_num
    have hsq : quadExtSqrtMem F d ^ 2 = (d : quadExtField F d) := quadExtSqrtMem_sq_eq F d
    have h4d : ((4 * (d / 4) + 1 : ℕ) : quadExtField F d) = (d : quadExtField F d) :=
      congrArg Nat.cast hd4
    push_cast at h4d
    calc a ^ 2 - a - ((d / 4 : ℕ) : quadExtField F d)
        = ((1 + quadExtSqrtMem F d) ^ 2 - 2 * (1 + quadExtSqrtMem F d) -
            4 * ((d / 4 : ℕ) : quadExtField F d)) / 4 := by dsimp [a]; field_simp [h2ne, h4ne]; ring
      _ = (quadExtSqrtMem F d ^ 2 - (4 * ((d / 4 : ℕ) : quadExtField F d) + 1)) / 4 := by ring
      _ = 0 := by rw [hsq, h4d, sub_self, zero_div]
  let P : Polynomial ℤ :=
    Polynomial.X ^ 2 - Polynomial.C 1 * Polynomial.X - Polynomial.C ((d / 4 : ℕ) : ℤ)
  have hP_monic : P.Monic := by
    dsimp [P]; rw [sub_sub]
    exact Polynomial.monic_X_pow_sub (by compute_degree!)
  have ha_int : IsIntegral ℤ a := ⟨P, hP_monic, by
    dsimp [P]
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_mul,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_C]
    have h1 : Int.castRingHom (quadExtField F d) 1 = 1 := map_one _
    rw [h1, one_mul]
    convert ha_sq using 2
    rw [show ((d : ℤ) / 4) = ((d / 4 : ℕ) : ℤ) by omega]
    norm_cast⟩
  let a₀ : 𝓞 (quadExtField F d) := ⟨a, ha_int⟩
  obtain ⟨y, hy⟩ := hsurj (Ideal.Quotient.mk w.asIdeal a₀)
  obtain ⟨y₀, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hay : a₀ - algebraMap (𝓞 F) (𝓞 (quadExtField F d)) y₀ ∈ w.asIdeal := by
    have hq : Ideal.Quotient.mk w.asIdeal (algebraMap (𝓞 F) (𝓞 (quadExtField F d)) y₀) =
        Ideal.Quotient.mk w.asIdeal a₀ := hy
    exact Ideal.Quotient.eq.mp hq.symm
  let σ_int := RingOfIntegers.mapRingHom (quadExtGalAut F d).toRingHom
  have hσ_mem : σ_int (a₀ - algebraMap (𝓞 F) (𝓞 (quadExtField F d)) y₀) ∈ w.asIdeal := by
    change _ ∈ (New.FinPlace.comap (quadExtGalAut F d).toRingHom w).asIdeal
    rwa [hw_stab]
  have hσy : σ_int (algebraMap (𝓞 F) (𝓞 (quadExtField F d)) y₀) =
      algebraMap (𝓞 F) (𝓞 (quadExtField F d)) y₀ :=
    Subtype.ext ((quadExtGalAut F d).commutes (y₀ : F))
  rw [map_sub, hσy] at hσ_mem
  have hdiff : σ_int a₀ - a₀ ∈ w.asIdeal := by
    simpa using w.asIdeal.sub_mem hσ_mem hay
  have hsq_mem : (σ_int a₀ - a₀) ^ 2 ∈ w.asIdeal := Ideal.pow_mem_of_mem w.asIdeal hdiff 2 two_pos
  have hsq_eq : (σ_int a₀ - a₀) ^ 2 = (d : 𝓞 (quadExtField F d)) := by
    apply Subtype.ext
    change ((σ_int a₀ : quadExtField F d) - (a₀ : quadExtField F d)) ^ 2 = (d : quadExtField F d)
    have hσa : ((σ_int a₀ : 𝓞 (quadExtField F d)) : quadExtField F d) =
        (1 - quadExtSqrtMem F d) / 2 := by
      change quadExtGalAut F d ((1 + quadExtSqrtMem F d) / 2) = _
      rw [map_div₀, map_add, map_one, map_ofNat, hσ, sub_eq_add_neg]
    have ha_coe : (a₀ : quadExtField F d) = (1 + quadExtSqrtMem F d) / 2 := rfl
    rw [hσa, ha_coe]
    have hsub : (1 - quadExtSqrtMem F d) / 2 - (1 + quadExtSqrtMem F d) / 2 =
        -quadExtSqrtMem F d := by ring
    rw [hsub, neg_sq, quadExtSqrtMem_sq_eq]
  rw [hsq_eq] at hsq_mem
  change algebraMap (𝓞 F) (𝓞 (quadExtField F d)) (d : 𝓞 F) ∈ w.asIdeal
  simpa using hsq_mem

end Lib.HilbertGalois
