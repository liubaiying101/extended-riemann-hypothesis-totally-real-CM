module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.PowerSeries.Substitution
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeFormalAux
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.AlgebraicGeometry.Scheme.SpecOver
import TauCeti.RingTheory.AdicCompletion.AlgHom
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! # Formal Group Law of a Smooth Group Scheme (`NewtonSlopeFormal`)
Constructs `formalPowerSeriesGroupOfSmooth` (for Case 1b of Brion's Lemma 4.3.1 in `NewtonSlopeHom`). -/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing MonoidalCategory CartesianMonoidalCategory MonObj
open scoped Classical TensorProduct CategoryTheory.MonObj

attribute [local instance] RingHom.ker_isPrime

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section Helpers

private lemma rescaleAlgHom_apply {K : Type*} [CommRing K] (r : K) (f : PowerSeries K) : PowerSeries.rescaleAlgHom r f = PowerSeries.rescale r f := by
  rw [PowerSeries.rescale_eq]; exact MvPowerSeries.rescaleAlgHom_apply _ _

private lemma hs0 {σ τ K : Type*} [Finite σ] [CommRing K] {a : σ → MvPowerSeries τ K} (ha : ∀ s, MvPowerSeries.constantCoeff (a s) = 0) : MvPowerSeries.HasSubst a :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero ha

private lemma mem_span_range_X_iff {σ K : Type*} [Finite σ] [CommRing K] (f : MvPowerSeries σ K) :
    f ∈ (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries σ K)) ↔ MvPowerSeries.constantCoeff f = 0 := by
  rw [← pow_one (Ideal.span (Set.range MvPowerSeries.X) : Ideal (MvPowerSeries σ K)), MvPowerSeries.mem_pow_span_range_X_iff_le_order, Nat.cast_one, MvPowerSeries.one_le_order_iff_constCoeff_eq_zero]

private lemma mem_ker_of_mk'_mem_max {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) {r : R_U} {s : (RingHom.ker ε_U.toRingHom).primeCompl}
    (hx : IsLocalization.mk' (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) r s ∈ maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) : r ∈ RingHom.ker ε_U.toRingHom := by
  by_contra hnr; have hu := IsLocalization.map_units (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) (⟨r, hnr⟩ : (RingHom.ker ε_U.toRingHom).primeCompl)
  rw [← IsLocalization.mk'_spec' (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) r s] at hu; exact IsLocalRing.notMem_maximalIdeal.mpr (isUnit_of_mul_isUnit_right hu) hx

private lemma liftMaximalAlgHom_eq_zero_of_mem {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K)
    {a : Localization.AtPrime (RingHom.ker ε_U.toRingHom)} (ha : a ∈ maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) : liftMaximalAlgHom ε_U a = 0 := by
  obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker ε_U.toRingHom).primeCompl a
  change IsLocalization.lift (M := (RingHom.ker ε_U.toRingHom).primeCompl) (g := ε_U.toRingHom) _ (IsLocalization.mk' (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) r s) = 0
  rw [IsLocalization.lift_mk', RingHom.mem_ker.mp (mem_ker_of_mk'_mem_max ε_U ha), zero_mul]

private def liftCompletion {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] {ε_U : R_U →ₐ[K] K} {B : Type*} [CommRing B] [Algebra K B]
    {I_B : Ideal B} [IsAdicComplete I_B B] (ψ : R_U →ₐ[K] B) (hunit : ∀ s : R_U, ε_U s ≠ 0 → IsUnit (ψ s)) (hmem : RingHom.ker ε_U.toRingHom ≤ I_B.comap ψ.toRingHom) :
    AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) →ₐ[K] B :=
  let A := Localization.AtPrime (RingHom.ker ε_U.toRingHom)
  let ψ_A : A →ₐ[K] B :=
    { toRingHom := IsLocalization.lift (M := (RingHom.ker ε_U.toRingHom).primeCompl) (g := ψ.toRingHom) (fun s ↦ hunit s.1 fun h0 ↦ s.2 (RingHom.mem_ker.mpr h0))
      commutes' c := by rw [IsScalarTower.algebraMap_apply K R_U A c]; exact (IsLocalization.lift_eq _ _).trans (ψ.commutes c) }
  have h𝔪 : maximalIdeal A ≤ I_B.comap ψ_A := fun x hx ↦ by
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (RingHom.ker ε_U.toRingHom).primeCompl x
    change IsLocalization.lift _ (IsLocalization.mk' A r s) ∈ I_B; rw [IsLocalization.lift_mk']; exact I_B.mul_mem_right _ (hmem (mem_ker_of_mk'_mem_max ε_U hx))
  ((AdicCompletion.ofAlgEquiv I_B).symm.toAlgHom.restrictScalars K).comp (AdicCompletion.mapₐ ψ_A h𝔪)

private lemma liftCompletion_of {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] {ε_U : R_U →ₐ[K] K} {B : Type*} [CommRing B] [Algebra K B]
    {I_B : Ideal B} [IsAdicComplete I_B B] (ψ : R_U →ₐ[K] B) (hunit : ∀ s, ε_U s ≠ 0 → IsUnit (ψ s)) (hmem : RingHom.ker ε_U.toRingHom ≤ I_B.comap ψ.toRingHom) (r : R_U) :
    liftCompletion ψ hunit hmem (AdicCompletion.of _ _ (algebraMap R_U _ r)) = ψ r := by
  rw [liftCompletion, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    show ((AdicCompletion.ofAlgEquiv I_B).symm.toAlgHom : AdicCompletion I_B B → B) = (AdicCompletion.ofAlgEquiv I_B).symm from rfl,
    AdicCompletion.mapₐ_of, AdicCompletion.ofAlgEquiv_symm_of]; exact IsLocalization.lift_eq _ _

private def mvConstAlgHom {σ K : Type*} [CommRing K] : MvPowerSeries σ K →ₐ[K] K := { toRingHom := MvPowerSeries.constantCoeff, commutes' := fun _ ↦ MvPowerSeries.constantCoeff_C _ }

private lemma algHom_mvPS_const {σ K B : Type*} [Field K] [CommRing B] [Algebra K B] (ε : B →ₐ[K] K) (φ : MvPowerSeries σ K →ₐ[K] B) (f : MvPowerSeries σ K) :
    ε (φ f) = MvPowerSeries.constantCoeff f := by
  by_contra hne
  have hu : IsUnit (f - MvPowerSeries.C (ε (φ f))) := MvPowerSeries.isUnit_iff_constantCoeff.mpr (by simp [sub_ne_zero.mpr (Ne.symm hne)])
  have hz : ε (φ (f - MvPowerSeries.C (ε (φ f)))) = 0 := by
    rw [map_sub, map_sub, show MvPowerSeries.C (ε (φ f)) = algebraMap K _ (ε (φ f)) from rfl, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  exact not_isUnit_zero (hz ▸ hu.map (ε.comp φ).toRingHom)

private lemma algHom_mvPS_ext {σ K B : Type*} [Field K] [Finite σ] [CommRing B] [Algebra K B] {I_B : Ideal B} [IsHausdorff I_B B] {φ₁ φ₂ : MvPowerSeries σ K →ₐ[K] B}
    (hx : ∀ i, φ₁ (MvPowerSeries.X i) = φ₂ (MvPowerSeries.X i)) (hmem : ∀ i, φ₁ (MvPowerSeries.X i) ∈ I_B) : φ₁ = φ₂ := by
  let J : Ideal (MvPowerSeries σ K) := Ideal.span (Set.range MvPowerSeries.X)
  have hle₁ : J ≤ I_B.comap φ₁ := Ideal.span_le.mpr (Set.range_subset_iff.mpr hmem)
  have hle₂ : J ≤ I_B.comap φ₂ := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ by show φ₂ (MvPowerSeries.X i) ∈ I_B; rw [← hx i]; exact hmem i)
  ext f; refine sub_eq_zero.mp (IsHausdorff.haus ‹_› (φ₁ f - φ₂ f) fun n ↦ ?_); rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  let p : MvPolynomial σ K := MvPowerSeries.truncTotal n f
  have hpoly : φ₁ (p : MvPowerSeries σ K) = φ₂ (p : MvPowerSeries σ K) := by
    rw [show (p : MvPowerSeries σ K) = MvPolynomial.coeToMvPowerSeries.algHom K p by rw [MvPolynomial.coeToMvPowerSeries.algHom_apply]; simp [Algebra.algebraMap_self]]
    exact AlgHom.congr_fun (MvPolynomial.algHom_ext (f := φ₁.comp (MvPolynomial.coeToMvPowerSeries.algHom K))
      (g := φ₂.comp (MvPolynomial.coeToMvPowerSeries.algHom K)) fun i ↦ by dsimp; rw [MvPolynomial.coe_X, hx i]) p
  have hrem : f - (p : MvPowerSeries σ K) ∈ J ^ n := by rw [MvPowerSeries.mem_pow_span_range_X_iff_le_order, MvPowerSeries.le_order_iff]; intro d hd; simp [p, MvPowerSeries.coeff_truncTotal _ (Nat.cast_lt.mp hd)]
  rw [show φ₁ f - φ₂ f = φ₁ (f - p) - φ₂ (f - p) by rw [map_sub, map_sub, hpoly]; ring]
  exact Ideal.sub_mem _ ((Ideal.pow_right_mono hle₁ n).trans (Ideal.le_comap_pow _ n) hrem) ((Ideal.pow_right_mono hle₂ n).trans (Ideal.le_comap_pow _ n) hrem)

private lemma adicCompletion_algHom_ext {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] [Algebra.Smooth K R_U] (ε_U : R_U →ₐ[K] K)
    {B : Type*} [CommRing B] [Algebra K B] {I_B : Ideal B} [IsHausdorff I_B B] {Φ₁ Φ₂ : AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) →ₐ[K] B}
    (hR : ∀ r : R_U, Φ₁ (AdicCompletion.of _ _ (algebraMap R_U _ r)) = Φ₂ (AdicCompletion.of _ _ (algebraMap R_U _ r)))
    (hI₁ : maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≤ I_B.comap (Φ₁.toRingHom.comp (algebraMap _ _)))
    (hI₂ : maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≤ I_B.comap (Φ₂.toRingHom.comp (algebraMap _ _))) : Φ₁ = Φ₂ := by
  let A := Localization.AtPrime (RingHom.ker ε_U.toRingHom); let 𝔪 := maximalIdeal A; have : IsNoetherianRing R_U := Algebra.FiniteType.isNoetherianRing K R_U; have : IsNoetherianRing A := IsLocalization.isNoetherianRing (RingHom.ker ε_U.toRingHom).primeCompl A inferInstance
  have hA : ∀ a : A, Φ₁ (AdicCompletion.of 𝔪 A a) = Φ₂ (AdicCompletion.of 𝔪 A a) := fun a ↦ congrFun (congrArg DFunLike.coe (IsLocalization.ringHom_ext (RingHom.ker ε_U.toRingHom).primeCompl
    (RingHom.ext hR : (Φ₁.toRingHom.comp (algebraMap A (AdicCompletion 𝔪 A))).comp (algebraMap R_U A) = (Φ₂.toRingHom.comp (algebraMap A (AdicCompletion 𝔪 A))).comp (algebraMap R_U A)))) a
  have hpow : ∀ (Φ : AdicCompletion 𝔪 A →ₐ[K] B), 𝔪 ≤ I_B.comap (Φ.toRingHom.comp (algebraMap A (AdicCompletion 𝔪 A))) → ∀ n (y : AdicCompletion 𝔪 A), y ∈ (𝔪 ^ n • ⊤ : Submodule A (AdicCompletion 𝔪 A)) → Φ y ∈ I_B ^ n := fun Φ hI n y hy ↦
    Submodule.smul_induction_on hy (fun m hm z _ ↦ by rw [Algebra.smul_def, map_mul]; exact Ideal.mul_mem_right _ _ ((Ideal.pow_right_mono hI n).trans (Ideal.le_comap_pow _ n) hm)) (fun _ _ ha hb ↦ by rw [map_add]; exact Ideal.add_mem _ ha hb)
  ext x; refine sub_eq_zero.mp (IsHausdorff.haus ‹_› (Φ₁ x - Φ₂ x) fun n ↦ ?_); rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval 𝔪 A n x)
  have hdiff : x - AdicCompletion.of 𝔪 A a ∈ (𝔪 ^ n • ⊤ : Submodule A (AdicCompletion 𝔪 A)) := by rw [AdicCompletion.pow_smul_top_eq_ker_eval (IsNoetherian.noetherian 𝔪), LinearMap.mem_ker, map_sub, ← ha]; exact sub_self _
  rw [show Φ₁ x - Φ₂ x = Φ₁ (x - AdicCompletion.of 𝔪 A a) - Φ₂ (x - AdicCompletion.of 𝔪 A a) by rw [map_sub, map_sub, hA a]; ring]
  exact Ideal.sub_mem _ (hpow Φ₁ hI₁ n _ hdiff) (hpow Φ₂ hI₂ n _ hdiff)

private lemma coeff_one_subst_single_X {σ K : Type*} [Field K] (F : MvPowerSeries σ K) {s₀ : σ} {a : σ → PowerSeries K} (ha : MvPowerSeries.HasSubst a)
    (ha_self : a s₀ = PowerSeries.X) (ha_ne : ∀ s, s ≠ s₀ → a s = 0) : PowerSeries.coeff 1 (F.subst a) = MvPowerSeries.coeff (Finsupp.single s₀ 1) F := by
  change MvPowerSeries.coeff (Finsupp.single () 1) (F.subst a) = _; rw [MvPowerSeries.coeff_subst ha, finsum_eq_single _ (Finsupp.single s₀ 1)]
  · simp [ha_self, ← PowerSeries.coeff_def]
  · intro d hd; by_cases hne : ∃ s, s ≠ s₀ ∧ d s ≠ 0
    · obtain ⟨s, hss, hds⟩ := hne
      have hp : (d.prod fun t e ↦ a t ^ e) = 0 := Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hds) (by simp [ha_ne s hss, zero_pow hds])
      simp [hp]
    · push Not at hne
      have hd_eq : d = Finsupp.single s₀ (d s₀) := Finsupp.ext fun s ↦ by by_cases h : s = s₀ <;> simp [h, hne s]
      have hd1 : d s₀ ≠ 1 := fun h1 ↦ hd (by simpa [h1] using hd_eq)
      change MvPowerSeries.coeff d F • PowerSeries.coeff 1 (d.prod fun t e ↦ a t ^ e) = 0
      rw [show (d.prod fun t e ↦ a t ^ e) = PowerSeries.X ^ (d s₀) by rw [hd_eq]; simp [ha_self], PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd1, smul_zero]

private lemma finsupp_eq_zero_or_single_one_of_degree_lt_two {σ : Type*} {d : σ →₀ ℕ} (hd : d.degree < 2) : d = 0 ∨ ∃ s : σ, d = Finsupp.single s 1 := by
  by_cases hd0 : d = 0; · exact Or.inl hd0
  · obtain ⟨s, hs⟩ := Finsupp.ne_iff.mp hd0; have hs' : d s ≠ 0 := hs
    have hle : d s ≤ d.degree := Finset.single_le_sum (f := (d : σ → ℕ)) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs')
    refine Or.inr ⟨s, Finsupp.ext fun t ↦ ?_⟩
    by_cases ht : t = s; · subst ht; simp; omega
    · by_cases hdt : d t = 0; · simp [ht, hdt]
      · have hle2 : d s + d t ≤ d.degree := Finset.add_le_sum (f := (d : σ → ℕ)) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hs') (Finsupp.mem_support_iff.mpr hdt) (Ne.symm ht); omega

private lemma specMap_algHom_inj {K R B : Type} [CommRing K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B] {φ₁ φ₂ : R →ₐ[K] B}
    (h : (Spec.map (CommRingCat.ofHom φ₁.toRingHom)).asOver (Spec (CommRingCat.of K)) = (Spec.map (CommRingCat.ofHom φ₂.toRingHom)).asOver (Spec (CommRingCat.of K))) : φ₁ = φ₂ :=
  (TauCeti.AlgebraicGeometry.specOverHomEquivAlgHom (R := K)).symm.injective (Subtype.ext (by simp only [TauCeti.AlgebraicGeometry.coe_specOverHomEquivAlgHom_symm_apply]; exact congrArg Over.Hom.left h))

private lemma inv_point_factors_through_open {K R_U : Type} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [IsOpenImmersion ι_U.left]
    (hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G])
    (ψ : R_U →ₐ[K] PowerSeries K) (hψ : PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom) :
    ∃ ψ_inv : R_U →ₐ[K] PowerSeries K, PowerSeries.constantCoeff.comp ψ_inv.toRingHom = ε_U.toRingHom ∧
      (Spec.map (CommRingCat.ofHom ψ_inv.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U)⁻¹ := by
  let p := ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U)⁻¹
  let π₀ := Spec.map (CommRingCat.ofHom (PowerSeries.constantCoeff : PowerSeries K →+* K))
  let π₀_over : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) ⟶ (Spec (CommRingCat.of (PowerSeries K))).asOver (Spec (CommRingCat.of K)) :=
    Over.homMk π₀ (by change π₀ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K))) = Spec.map (CommRingCat.ofHom (algebraMap K K)); rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2)
  have hπ₀_over : π₀_over ≫ (Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) = (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) :=
    Over.OverMorphism.ext (by change π₀ ≫ Spec.map _ = Spec.map _; simp only [π₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ])
  have hp₀ : π₀_over ≫ p = (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U := by
    have hci : π₀_over ≫ p = (π₀_over ≫ ((Spec.map (CommRingCat.ofHom ψ.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U))⁻¹ := by rw [← mul_eq_one_iff_eq_inv, ← MonObj.comp_mul, inv_mul_cancel, comp_one]
    rw [hci, ← Category.assoc, hπ₀_over, hι_one, show toUnit _ ≫ η[G] = (1 : _ ⟶ G) from rfl, inv_one]
  have : IsLocalHom (PowerSeries.constantCoeff : PowerSeries K →+* K) := ⟨fun _ hx ↦ PowerSeries.isUnit_iff_constantCoeff.mpr hx⟩
  have hclosed_mem : IsLocalRing.closedPoint (PowerSeries K) ∈ p.left ⁻¹ᵁ ι_U.left.opensRange := by
    rw [← IsLocalRing.comap_closedPoint (PowerSeries.constantCoeff : PowerSeries K →+* K)]
    change (π₀ ≫ p.left) (IsLocalRing.closedPoint K) ∈ ι_U.left.opensRange; rw [show π₀ ≫ p.left = (π₀_over ≫ p).left from rfl, hp₀]; exact ⟨_, rfl⟩
  have hrange : Set.range (p.left : Spec (CommRingCat.of (PowerSeries K)) ⟶ G.left) ⊆ Set.range (ι_U.left : Spec (CommRingCat.of R_U) ⟶ G.left) := fun y ⟨x, hx⟩ ↦
    hx ▸ ((IsLocalRing.closedPoint_mem_iff _).mp hclosed_mem ▸ trivial : x ∈ p.left ⁻¹ᵁ ι_U.left.opensRange)
  obtain ⟨ψ_inv, hψ_fac, -⟩ := @TauCeti.AlgebraicGeometry.existsUnique_spec_map_comp_eq_of_range_subset K R_U (PowerSeries K) _ _ _ _ _ G.left ⟨G.hom⟩ ι_U.left ‹IsOpenImmersion ι_U.left› ⟨Over.w ι_U⟩ p.left ⟨Over.w p⟩ hrange
  refine ⟨ψ_inv, ?_, Over.OverMorphism.ext hψ_fac⟩; have : Mono ι_U := Over.mono_of_mono_left ι_U
  have hpt : (Spec.map (CommRingCat.ofHom ((mvConstAlgHom : PowerSeries K →ₐ[K] K).comp ψ_inv).toRingHom)).asOver (Spec (CommRingCat.of K)) = (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) := (cancel_mono ι_U).mp <| by
    rw [show (Spec.map (CommRingCat.ofHom ((mvConstAlgHom : PowerSeries K →ₐ[K] K).comp ψ_inv).toRingHom)).asOver (Spec (CommRingCat.of K)) = π₀_over ≫ (Spec.map (CommRingCat.ofHom ψ_inv.toRingHom)).asOver (Spec (CommRingCat.of K)) from
      Over.OverMorphism.ext (by change Spec.map (CommRingCat.ofHom _) = π₀ ≫ Spec.map (CommRingCat.ofHom _); simp only [π₀, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2),
      Category.assoc, show (Spec.map (CommRingCat.ofHom ψ_inv.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = p from Over.OverMorphism.ext hψ_fac, hp₀]
  exact congrArg AlgHom.toRingHom (specMap_algHom_inj hpt)

private lemma formalSeries_props {g : ℕ} {K : Type} [Field K] (F_series : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K)
    (hF_const : ∀ i, MvPowerSeries.constantCoeff (F_series i) = 0)
    (hadd_zero : ∀ x : Fin g → PowerSeries K, (∀ i, (x i).constantCoeff = 0) → (fun i ↦ MvPowerSeries.subst (Sum.elim x 0) (F_series i)) = x)
    (hzero_add : ∀ y : Fin g → PowerSeries K, (∀ i, (y i).constantCoeff = 0) → (fun i ↦ MvPowerSeries.subst (Sum.elim 0 y) (F_series i)) = y) :
    let F_add : (Fin g → PowerSeries K) → (Fin g → PowerSeries K) → (Fin g → PowerSeries K) := fun x y i ↦ MvPowerSeries.subst (Sum.elim x y) (F_series i)
    (∀ (r : K) x y, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) →
      (fun i ↦ PowerSeries.rescale r (F_add x y i)) = F_add (fun i ↦ PowerSeries.rescale r (x i)) (fun i ↦ PowerSeries.rescale r (y i))) ∧
    (∀ m x x' y y', (∀ i, (x i).constantCoeff = 0) → (∀ i, (x' i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) →
      (∀ i, (y' i).constantCoeff = 0) → (∀ i, ∀ n < m, PowerSeries.coeff n (x i) = PowerSeries.coeff n (x' i)) →
      (∀ i, ∀ n < m, PowerSeries.coeff n (y i) = PowerSeries.coeff n (y' i)) → ∀ i, ∀ n < m, PowerSeries.coeff n (F_add x y i) = PowerSeries.coeff n (F_add x' y' i)) ∧
    (∀ k x y, 1 ≤ k → (∀ i, ∀ n < k, PowerSeries.coeff n (x i) = 0) → (∀ i, ∀ n < k, PowerSeries.coeff n (y i) = 0) →
      ∀ i, ∀ n ≤ k, PowerSeries.coeff n (F_add x y i) = PowerSeries.coeff n (x i) + PowerSeries.coeff n (y i)) := by
  let I_PS : Ideal (PowerSeries K) := Ideal.span (Set.range (MvPowerSeries.X : Unit → PowerSeries K))
  have hmem_IPS : ∀ f : PowerSeries K, f ∈ I_PS ↔ f.constantCoeff = 0 := mem_span_range_X_iff
  have hdeg_unit : ∀ d : Unit →₀ ℕ, d.degree = d () := fun d ↦ by
    rw [Finsupp.degree_apply]; by_cases h : () ∈ d.support
    · exact Finset.sum_eq_single () (fun b _ hb ↦ absurd (Subsingleton.elim b ()) hb) (fun hb ↦ absurd h hb)
    · rw [Finset.sum_eq_zero fun b hb ↦ absurd (Subsingleton.elim b ()) fun he ↦ h (he ▸ hb), Finsupp.notMem_support_iff.mp h]
  refine ⟨fun r x y hx hy ↦ ?_, fun m x x' y y' hx hx' hy hy' hxx hyy i n hn ↦ ?_, fun k x y hk hx hy i n hn ↦ ?_⟩
  · have hrx : ∀ i, (PowerSeries.rescale r (x i)).constantCoeff = 0 := fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [hx i]
    have hry : ∀ i, (PowerSeries.rescale r (y i)).constantCoeff = 0 := fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [hy i]
    funext i; have h := AlgHom.congr_fun (algHom_mvPS_ext (I_B := I_PS)
      (φ₁ := (PowerSeries.rescaleAlgHom r).comp (MvPowerSeries.substAlgHom (hs0 (a := Sum.elim x y) fun | Sum.inl j => hx j | Sum.inr j => hy j)))
      (φ₂ := MvPowerSeries.substAlgHom (hs0 (a := Sum.elim (fun j ↦ PowerSeries.rescale r (x j)) (fun j ↦ PowerSeries.rescale r (y j))) fun | Sum.inl j => hrx j | Sum.inr j => hry j))
      (fun | Sum.inl j => by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, rescaleAlgHom_apply]; rfl
           | Sum.inr j => by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, rescaleAlgHom_apply]; rfl)
      (fun s ↦ (hmem_IPS _).mpr <| by cases s with | inl j => rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, rescaleAlgHom_apply]; exact hrx j | inr j => rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, rescaleAlgHom_apply]; exact hry j)) (F_series i)
    simpa only [AlgHom.comp_apply, rescaleAlgHom_apply, MvPowerSeries.substAlgHom_apply] using h
  · have h1 := MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le (f := F_series i) (hs0 (a := Sum.elim x y) fun | Sum.inl j => hx j | Sum.inr j => hy j) (fun _ ↦ le_rfl (a := m))
    have h2 := MvPowerSeries.truncTotal_subst_eq_truncTotal_subst_truncTotal_of_le (f := F_series i) (hs0 (a := Sum.elim x' y') fun | Sum.inl j => hx' j | Sum.inr j => hy' j) (fun _ ↦ le_rfl (a := m))
    have htr : (fun s ↦ ((Sum.elim x y s).truncTotal m).toMvPowerSeries) = fun s ↦ ((Sum.elim x' y' s).truncTotal m).toMvPowerSeries := funext fun s ↦ congrArg MvPolynomial.toMvPowerSeries <| MvPolynomial.ext _ _ fun d ↦ by
      by_cases hd : d.degree < m
      · rw [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd, show d = Finsupp.single () (d ()) from Finsupp.ext fun u ↦ by cases u; simp]
        cases s with | inl j => exact hxx j (d ()) (hdeg_unit d ▸ hd) | inr j => exact hyy j (d ()) (hdeg_unit d ▸ hd)
      · simp [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hd)]
    rw [htr, ← h2] at h1; have hdeg : (Finsupp.single () n).degree < m := (hdeg_unit _).trans_lt (by simpa using hn)
    have hc := congrArg (fun p : MvPolynomial Unit K ↦ p.coeff (Finsupp.single () n)) h1; rw [MvPowerSeries.coeff_truncTotal _ hdeg, MvPowerSeries.coeff_truncTotal _ hdeg] at hc; dsimp only; rw [PowerSeries.coeff_def]; exact hc; simp
  · have hxy0 : (∀ j, (x j).constantCoeff = 0) ∧ (∀ j, (y j).constantCoeff = 0) :=
      ⟨fun j ↦ (PowerSeries.coeff_zero_eq_constantCoeff_apply (x j)).symm.trans (hx j 0 hk), fun j ↦ (PowerSeries.coeff_zero_eq_constantCoeff_apply (y j)).symm.trans (hy j 0 hk)⟩
    let u (j l : Fin g) : PowerSeries K := if l = j then PowerSeries.X else 0
    have hu : ∀ j l, (u j l).constantCoeff = 0 := fun j l ↦ by by_cases h : l = j <;> simp [u, h]
    have hlinL : ∀ j, MvPowerSeries.coeff (Finsupp.single (Sum.inl j) 1) (F_series i) = if i = j then 1 else 0 := fun j ↦ by
      have hcz := congrArg (PowerSeries.coeff 1) (congrFun (hadd_zero (u j) (hu j)) i)
      rw [coeff_one_subst_single_X (F_series i) (s₀ := Sum.inl j) (hs0 (a := Sum.elim (u j) 0) fun | Sum.inl l => hu j l | Sum.inr _ => rfl) (by simp [u]) (fun | Sum.inl l => fun hl ↦ by simp [u, show l ≠ j from fun h ↦ hl (congrArg Sum.inl h)] | Sum.inr _ => fun _ ↦ rfl)] at hcz
      by_cases h : i = j <;> simp [u, h] at hcz <;> simp [h, hcz]
    have hlinR : ∀ j, MvPowerSeries.coeff (Finsupp.single (Sum.inr j) 1) (F_series i) = if i = j then 1 else 0 := fun j ↦ by
      have hcz := congrArg (PowerSeries.coeff 1) (congrFun (hzero_add (u j) (hu j)) i)
      rw [coeff_one_subst_single_X (F_series i) (s₀ := Sum.inr j) (hs0 (a := Sum.elim 0 (u j)) fun | Sum.inl _ => rfl | Sum.inr l => hu j l) (by simp [u]) (fun | Sum.inl _ => fun _ ↦ rfl | Sum.inr l => fun hl ↦ by simp [u, show l ≠ j from fun h ↦ hl (congrArg Sum.inr h)])] at hcz
      by_cases h : i = j <;> simp [u, h] at hcz <;> simp [h, hcz]
    let rem := F_series i - (MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr i))
    have hrem_ord : (2 : ℕ∞) ≤ rem.order := MvPowerSeries.le_order_iff.mpr fun d hd ↦ by
      rcases finsupp_eq_zero_or_single_one_of_degree_lt_two (Nat.cast_lt.mp hd) with rfl | ⟨s, rfl⟩
      · simp [rem, hF_const i]
      · cases s with | inl j => simp [rem, hlinL j, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, eq_comm] | inr j => simp [rem, hlinR j, MvPowerSeries.coeff_X, Finsupp.single_eq_single_iff, eq_comm]
    have hxy_subst := hs0 (a := Sum.elim x y) fun | Sum.inl j => hxy0.1 j | Sum.inr j => hxy0.2 j
    have hrem_n : PowerSeries.coeff n (rem.subst (Sum.elim x y)) = 0 := MvPowerSeries.coeff_of_lt_order <| lt_of_lt_of_le
      (by change ((Finsupp.single () n).degree : ℕ∞) < (k : ℕ∞) * (2 : ℕ∞); rw [Finsupp.degree_single, show (k : ℕ∞) * 2 = ((k * 2 : ℕ) : ℕ∞) by push_cast; rfl, Nat.cast_lt]; omega) <|
      le_trans (mul_le_mul' (le_iInf fun s ↦ MvPowerSeries.le_order_iff.mpr fun d hd ↦ by
        rw [show d = Finsupp.single () (d ()) from Finsupp.ext fun u ↦ by cases u; simp]; cases s with | inl j => exact hx j (d ()) (hdeg_unit d ▸ Nat.cast_lt.mp hd) | inr j => exact hy j (d ()) (hdeg_unit d ▸ Nat.cast_lt.mp hd)) hrem_ord) (MvPowerSeries.le_order_subst hxy_subst rem)
    have hdecomp : MvPowerSeries.subst (Sum.elim x y) (F_series i) = x i + y i + rem.subst (Sum.elim x y) := by
      rw [← MvPowerSeries.substAlgHom_apply hxy_subst, show F_series i = MvPowerSeries.X (Sum.inl i) + MvPowerSeries.X (Sum.inr i) + rem from (add_sub_cancel _ _).symm, map_add, map_add, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_apply]; rfl
    dsimp only; rw [hdecomp, map_add, map_add, hrem_n, add_zero]

private def smoothTau {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) {g : ℕ}
    (e_comp : AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≃ₐ[K] MvPowerSeries (Fin g) K) : R_U →ₐ[K] MvPowerSeries (Fin g) K :=
  e_comp.toAlgHom.comp { toRingHom := (algebraMap _ (AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)))).comp (algebraMap R_U _), commutes' := fun c ↦ by change (algebraMap _ _) ((algebraMap R_U _) ((algebraMap K R_U) c)) = _; rw [← IsScalarTower.algebraMap_apply K R_U _, ← IsScalarTower.algebraMap_apply K] }

private lemma smoothTau_const {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) {g : ℕ}
    (e_comp : AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≃ₐ[K] MvPowerSeries (Fin g) K)
    (he_const : ∀ a, MvPowerSeries.constantCoeff (e_comp (AdicCompletion.of _ _ a)) = liftMaximalAlgHom ε_U a) (r : R_U) : MvPowerSeries.constantCoeff (smoothTau ε_U e_comp r) = ε_U r := by
  change MvPowerSeries.constantCoeff (e_comp (AdicCompletion.of _ _ (algebraMap R_U _ r))) = ε_U r; rw [he_const]; exact IsLocalization.lift_eq (M := (RingHom.ker ε_U.toRingHom).primeCompl) (g := ε_U.toRingHom) _ r

private def smoothEvalOf {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] {g : ℕ} (τ : R_U →ₐ[K] MvPowerSeries (Fin g) K) (x : Fin g → PowerSeries K) (hx : ∀ i, (x i).constantCoeff = 0) : R_U →ₐ[K] PowerSeries K :=
  (MvPowerSeries.substAlgHom (hs0 hx)).comp τ

private lemma smoothEvalOf_const {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K) {g : ℕ} (τ : R_U →ₐ[K] MvPowerSeries (Fin g) K)
    (hτ : ∀ r, MvPowerSeries.constantCoeff (τ r) = ε_U r) (x : Fin g → PowerSeries K) (hx : ∀ i, (x i).constantCoeff = 0) : PowerSeries.constantCoeff.comp (smoothEvalOf τ x hx).toRingHom = ε_U.toRingHom := RingHom.ext fun r ↦ by
  rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smoothEvalOf, AlgHom.comp_apply, MvPowerSeries.substAlgHom_apply,
    show PowerSeries.constantCoeff (MvPowerSeries.subst x (τ r)) = MvPowerSeries.constantCoeff (MvPowerSeries.subst x (τ r)) from rfl,
    MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hs0 hx) hx, Algebra.algebraMap_self, RingHom.id_apply, hτ r]; rfl

private lemma smooth_evalPt_bij {K R_U : Type} [Field K] [CommRing R_U] [Algebra K R_U] [Algebra.Smooth K R_U] (ε_U : R_U →ₐ[K] K) {g : ℕ}
    (e_comp : AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≃ₐ[K] MvPowerSeries (Fin g) K)
    (he_const : ∀ a, MvPowerSeries.constantCoeff (e_comp (AdicCompletion.of _ _ a)) = liftMaximalAlgHom ε_U a) :
    Function.Bijective (fun y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } ↦ (⟨smoothEvalOf (smoothTau ε_U e_comp) y.1 y.2, smoothEvalOf_const ε_U _ (smoothTau_const ε_U e_comp he_const) y.1 y.2⟩ : { ψ : R_U →ₐ[K] PowerSeries K // PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom })) := by
  let A := Localization.AtPrime (RingHom.ker ε_U.toRingHom); let 𝔪 := maximalIdeal A; let I_PS : Ideal (PowerSeries K) := Ideal.span (Set.range (MvPowerSeries.X : Unit → PowerSeries K))
  have hmem_IPS : ∀ f : PowerSeries K, f ∈ I_PS ↔ f.constantCoeff = 0 := mem_span_range_X_iff
  refine ⟨fun x y hxy ↦ Subtype.ext (funext fun i ↦ ?_), fun ⟨ψ, hψ⟩ ↦ ?_⟩
  · have hR : ∀ r, (MvPowerSeries.substAlgHom (hs0 x.2)).comp e_comp.toAlgHom (AdicCompletion.of 𝔪 A (algebraMap R_U A r)) = (MvPowerSeries.substAlgHom (hs0 y.2)).comp e_comp.toAlgHom (AdicCompletion.of 𝔪 A (algebraMap R_U A r)) := fun r ↦ congrArg (· r) (congrArg Subtype.val hxy)
    have hI : ∀ {z : Fin g → PowerSeries K} (hz : ∀ j, (z j).constantCoeff = 0), 𝔪 ≤ I_PS.comap (((MvPowerSeries.substAlgHom (hs0 hz)).comp e_comp.toAlgHom).toRingHom.comp (algebraMap A (AdicCompletion 𝔪 A))) := fun {z} hz a ha ↦ (hmem_IPS _).mpr <| by
      have hz' : ∀ j, MvPowerSeries.constantCoeff (z j) = 0 := hz
      show PowerSeries.constantCoeff (MvPowerSeries.substAlgHom (hs0 hz') (e_comp (AdicCompletion.of 𝔪 A a))) = 0
      rw [MvPowerSeries.substAlgHom_apply]; show MvPowerSeries.constantCoeff (MvPowerSeries.subst z (e_comp (AdicCompletion.of 𝔪 A a))) = 0
      rw [MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hs0 hz') hz', Algebra.algebraMap_self, RingHom.id_apply, he_const, liftMaximalAlgHom_eq_zero_of_mem ε_U ha]
    exact by simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, MvPowerSeries.substAlgHom_X] using AlgHom.congr_fun (adicCompletion_algHom_ext ε_U (I_B := I_PS) hR (hI x.2) (hI y.2)) (e_comp.symm (MvPowerSeries.X i))
  · have hunit : ∀ s, ε_U s ≠ 0 → IsUnit (ψ s) := fun s hs ↦ PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ((RingHom.congr_fun hψ s).symm ▸ hs))
    have hmem : RingHom.ker ε_U.toRingHom ≤ I_PS.comap ψ.toRingHom := fun r hr ↦ (hmem_IPS _).mpr ((RingHom.congr_fun hψ r).trans (RingHom.mem_ker.mp hr))
    let χ : MvPowerSeries (Fin g) K →ₐ[K] PowerSeries K := (liftCompletion ψ hunit hmem).comp e_comp.symm.toAlgHom; let y_fun : Fin g → PowerSeries K := fun i ↦ χ (MvPowerSeries.X i)
    have hy_const : ∀ i, (y_fun i).constantCoeff = 0 := fun i ↦ (algHom_mvPS_const (mvConstAlgHom : PowerSeries K →ₐ[K] K) χ (MvPowerSeries.X i)).trans (MvPowerSeries.constantCoeff_X _)
    refine ⟨⟨y_fun, hy_const⟩, Subtype.ext (AlgHom.ext fun r ↦ ?_)⟩
    have hχ := algHom_mvPS_ext (I_B := I_PS) (φ₁ := MvPowerSeries.substAlgHom (hs0 hy_const)) (φ₂ := χ) (fun i ↦ MvPowerSeries.substAlgHom_X _ _) fun i ↦ (hmem_IPS _).mpr <| by rw [MvPowerSeries.substAlgHom_X]; exact hy_const i
    change (MvPowerSeries.substAlgHom (hs0 hy_const)) (smoothTau ε_U e_comp r) = ψ r; rw [hχ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change (liftCompletion ψ hunit hmem) (e_comp.symm (e_comp (AdicCompletion.of _ _ (algebraMap R_U _ r)))) = ψ r; rw [e_comp.symm_apply_apply]; exact liftCompletion_of ψ hunit hmem r

private lemma smooth_mul_series {K : Type} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {R_U : Type} [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K)
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [IsOpenImmersion ι_U.left]
    (hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G])
    (d_mul : R_U ⊗[K] R_U) (hd_mul : (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)) d_mul ≠ 0) (μ_loc : R_U →ₐ[K] Localization.Away d_mul)
    (hμ_mul : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_U →ₐ[K] B) (Φ : Localization.Away d_mul →ₐ[K] B), (∀ z, Φ (algebraMap _ _ z) = Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _) z) →
      (Spec.map (CommRingCat.ofHom (Φ.comp μ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) * ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U))
    {g : ℕ} (e_comp : AdicCompletion (maximalIdeal (Localization.AtPrime (RingHom.ker ε_U.toRingHom))) (Localization.AtPrime (RingHom.ker ε_U.toRingHom)) ≃ₐ[K] MvPowerSeries (Fin g) K)
    (he_const : ∀ a, MvPowerSeries.constantCoeff (e_comp (AdicCompletion.of _ _ a)) = liftMaximalAlgHom ε_U a) :
    ∃ F_series : Fin g → MvPowerSeries (Fin g ⊕ Fin g) K, (∀ i, MvPowerSeries.constantCoeff (F_series i) = 0) ∧
      ∀ x y hx hy hxy, (Spec.map (CommRingCat.ofHom (smoothEvalOf (smoothTau ε_U e_comp) (fun i ↦ MvPowerSeries.subst (Sum.elim x y) (F_series i)) hxy).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom (smoothEvalOf (smoothTau ε_U e_comp) x hx).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) * ((Spec.map (CommRingCat.ofHom (smoothEvalOf (smoothTau ε_U e_comp) y hy).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) := by
  let S₂ := MvPowerSeries (Fin g ⊕ Fin g) K; let I₂ : Ideal S₂ := Ideal.span (Set.range MvPowerSeries.X); let I_PS : Ideal (PowerSeries K) := Ideal.span (Set.range (MvPowerSeries.X : Unit → PowerSeries K))
  have hmem_IPS : ∀ f : PowerSeries K, f ∈ I_PS ↔ f.constantCoeff = 0 := mem_span_range_X_iff; have hmem_I₂ : ∀ f : S₂, f ∈ I₂ ↔ MvPowerSeries.constantCoeff f = 0 := mem_span_range_X_iff
  let τ := smoothTau ε_U e_comp; have hτ_const := smoothTau_const ε_U e_comp he_const
  let αL : R_U →ₐ[K] S₂ := (MvPowerSeries.substAlgHom (hs0 (a := fun i ↦ (MvPowerSeries.X (Sum.inl i) : S₂)) fun i ↦ MvPowerSeries.constantCoeff_X _)).comp τ
  let αR : R_U →ₐ[K] S₂ := (MvPowerSeries.substAlgHom (hs0 (a := fun i ↦ (MvPowerSeries.X (Sum.inr i) : S₂)) fun i ↦ MvPowerSeries.constantCoeff_X _)).comp τ
  let α₁₂ := Algebra.TensorProduct.lift αL αR fun _ _ ↦ Commute.all _ _
  have hα₁₂_const : (mvConstAlgHom : S₂ →ₐ[K] K).comp α₁₂ = Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _) := Algebra.TensorProduct.ext' fun r₁ r₂ ↦ by
    have hcm : ∀ (a : Fin g → S₂) (ha : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (r : R_U),
        mvConstAlgHom ((MvPowerSeries.substAlgHom (hs0 ha)).comp τ r) = ε_U r := fun a ha r ↦ by
      change MvPowerSeries.constantCoeff ((MvPowerSeries.substAlgHom (hs0 ha)) (τ r)) = ε_U r
      rw [MvPowerSeries.substAlgHom_apply, MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hs0 ha) ha, Algebra.algebraMap_self, RingHom.id_apply, hτ_const]
    rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul,
      hcm _ (fun _ ↦ MvPowerSeries.constantCoeff_X _) r₁, hcm _ (fun _ ↦ MvPowerSeries.constantCoeff_X _) r₂]
  have hd_unit : IsUnit (α₁₂ d_mul) := MvPowerSeries.isUnit_iff_constantCoeff.mpr <| isUnit_iff_ne_zero.mpr <| by change (mvConstAlgHom : S₂ →ₐ[K] K) (α₁₂ d_mul) ≠ 0; rw [← AlgHom.comp_apply, hα₁₂_const]; exact hd_mul
  let Φ_mul : Localization.Away d_mul →ₐ[K] S₂ := IsLocalization.Away.liftAlgHom d_mul hd_unit; let ψ_mul := Φ_mul.comp μ_loc
  have hψ_mul_const : (mvConstAlgHom : S₂ →ₐ[K] K).comp ψ_mul = ε_U := by
    have : Mono ι_U := Over.mono_of_mono_left ι_U; apply specMap_algHom_inj; rw [← cancel_mono ι_U]
    have hmul := hμ_mul ε_U ε_U ((mvConstAlgHom : S₂ →ₐ[K] K).comp Φ_mul) fun z ↦ by
      rw [AlgHom.comp_apply, show Φ_mul (algebraMap _ _ z) = α₁₂ z from (IsLocalization.Away.liftAlgHom_apply d_mul hd_unit _).trans (IsLocalization.Away.lift_eq d_mul hd_unit z)]
      exact AlgHom.congr_fun hα₁₂_const z
    rw [show ((mvConstAlgHom : S₂ →ₐ[K] K).comp Φ_mul).comp μ_loc = (mvConstAlgHom : S₂ →ₐ[K] K).comp ψ_mul from rfl] at hmul; rw [hmul, hι_one, show (toUnit _ ≫ η[G]) * (toUnit _ ≫ η[G]) = toUnit _ ≫ η[G] from mul_one (1 : _ ⟶ G)]
  have hunit_mul : ∀ s, ε_U s ≠ 0 → IsUnit (ψ_mul s) := fun s hs ↦ MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr <| by change (mvConstAlgHom : S₂ →ₐ[K] K) (ψ_mul s) ≠ 0; rw [← AlgHom.comp_apply, hψ_mul_const]; exact hs)
  have hmem_mul : RingHom.ker ε_U.toRingHom ≤ I₂.comap ψ_mul.toRingHom := fun r hr ↦ (hmem_I₂ _).mpr <| by change (mvConstAlgHom : S₂ →ₐ[K] K) (ψ_mul r) = 0; rw [← AlgHom.comp_apply, hψ_mul_const]; exact RingHom.mem_ker.mp hr
  let χ_mul : MvPowerSeries (Fin g) K →ₐ[K] S₂ := (liftCompletion ψ_mul hunit_mul hmem_mul).comp e_comp.symm.toAlgHom; let F_series : Fin g → S₂ := fun i ↦ χ_mul (MvPowerSeries.X i)
  refine ⟨F_series, fun i ↦ (algHom_mvPS_const (mvConstAlgHom : S₂ →ₐ[K] K) χ_mul (MvPowerSeries.X i)).trans (MvPowerSeries.constantCoeff_X _), ?_⟩
  intro x y hx hy hxy
  let sxy : MvPowerSeries (Fin g ⊕ Fin g) K →ₐ[K] PowerSeries K := MvPowerSeries.substAlgHom (hs0 (a := Sum.elim x y) fun | Sum.inl j => hx j | Sum.inr j => hy j)
  have hcomp_sxy : (MvPowerSeries.substAlgHom (hs0 hxy) : MvPowerSeries (Fin g) K →ₐ[K] PowerSeries K) = sxy.comp χ_mul :=
    algHom_mvPS_ext (K := K) (I_B := I_PS) (fun i ↦ by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X]; dsimp only [sxy, F_series]; rw [MvPowerSeries.substAlgHom_apply])
      fun i ↦ (hmem_IPS _).mpr (by rw [MvPowerSeries.substAlgHom_X]; exact hxy i)
  have hev_eq : smoothEvalOf τ (fun i ↦ MvPowerSeries.subst (Sum.elim x y) (F_series i)) hxy = (sxy.comp Φ_mul).comp μ_loc := by
    refine AlgHom.ext fun r ↦ ?_; rw [smoothEvalOf, AlgHom.comp_apply, hcomp_sxy, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom]
    change sxy ((liftCompletion ψ_mul hunit_mul hmem_mul) (e_comp.symm (e_comp (AdicCompletion.of _ _ (algebraMap R_U _ r))))) = sxy (Φ_mul (μ_loc r))
    rw [e_comp.symm_apply_apply]; exact congrArg sxy (liftCompletion_of ψ_mul hunit_mul hmem_mul r)
  rw [hev_eq]; refine hμ_mul (smoothEvalOf τ x hx) (smoothEvalOf τ y hy) (sxy.comp Φ_mul) fun z ↦ ?_
  rw [AlgHom.comp_apply, show Φ_mul (algebraMap _ _ z) = α₁₂ z from (IsLocalization.Away.liftAlgHom_apply d_mul hd_unit _).trans (IsLocalization.Away.lift_eq d_mul hd_unit z)]
  change (sxy.comp α₁₂) z = _; refine AlgHom.congr_fun (Algebra.TensorProduct.ext' fun r₁ r₂ ↦ ?_) z
  have hL := algHom_mvPS_ext (I_B := I_PS) (φ₁ := sxy.comp (MvPowerSeries.substAlgHom (hs0 (a := fun j ↦ (MvPowerSeries.X (Sum.inl j) : S₂)) fun j ↦ MvPowerSeries.constantCoeff_X _)))
    (φ₂ := MvPowerSeries.substAlgHom (hs0 hx)) (fun i ↦ by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]; rfl) fun i ↦ (hmem_IPS _).mpr (by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]; exact hx i)
  have hR := algHom_mvPS_ext (I_B := I_PS) (φ₁ := sxy.comp (MvPowerSeries.substAlgHom (hs0 (a := fun j ↦ (MvPowerSeries.X (Sum.inr j) : S₂)) fun j ↦ MvPowerSeries.constantCoeff_X _)))
    (φ₂ := MvPowerSeries.substAlgHom (hs0 hy)) (fun i ↦ by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]; rfl) fun i ↦ (hmem_IPS _).mpr (by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X]; exact hy i)
  rw [AlgHom.comp_apply, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul, map_mul]; dsimp only [αL, αR, smoothEvalOf]
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, ← AlgHom.comp_apply (φ₁ := sxy), hL, ← AlgHom.comp_apply (φ₁ := sxy), hR]

private lemma smooth_eval_zero {K : Type} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {R_U : Type} [CommRing R_U] [Algebra K R_U] (ε_U : R_U →ₐ[K] K)
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) (hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G])
    {g : ℕ} (τ : R_U →ₐ[K] MvPowerSeries (Fin g) K) (hτ_const : ∀ r, MvPowerSeries.constantCoeff (τ r) = ε_U r) :
    (Spec.map (CommRingCat.ofHom (smoothEvalOf τ 0 fun _ ↦ rfl).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G] := by
  let I_PS : Ideal (PowerSeries K) := Ideal.span (Set.range (MvPowerSeries.X : Unit → PowerSeries K))
  let π_K : (Spec (CommRingCat.of (PowerSeries K))).asOver (Spec (CommRingCat.of K)) ⟶ (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of K)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K (PowerSeries K)))) (by change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom _) = _; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2)
  have h0s : MvPowerSeries.HasSubst (0 : Fin g → PowerSeries K) := hs0 fun _ ↦ rfl
  have h0 := algHom_mvPS_ext (K := K) (I_B := I_PS) (φ₁ := MvPowerSeries.substAlgHom h0s)
    (φ₂ := (Algebra.ofId K (PowerSeries K)).comp (mvConstAlgHom : MvPowerSeries (Fin g) K →ₐ[K] K)) (fun i ↦ by rw [MvPowerSeries.substAlgHom_X]; change (0 : PowerSeries K) = PowerSeries.C (MvPowerSeries.constantCoeff (MvPowerSeries.X i)); simp)
    fun i ↦ (mem_span_range_X_iff _).mpr (by rw [MvPowerSeries.substAlgHom_X]; rfl)
  have h_ev0 : smoothEvalOf τ 0 (fun _ ↦ rfl) = (Algebra.ofId K (PowerSeries K)).comp ε_U := AlgHom.ext fun r ↦ by
    change (MvPowerSeries.substAlgHom h0s) (τ r) = algebraMap K (PowerSeries K) (ε_U r); rw [h0]; exact congrArg PowerSeries.C (hτ_const r)
  have hπ_unit : π_K ≫ toUnit _ = toUnit _ := comp_toUnit π_K
  rw [show (Spec.map (CommRingCat.ofHom (smoothEvalOf τ 0 fun _ ↦ rfl).toRingHom)).asOver (Spec (CommRingCat.of K)) = π_K ≫ (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) from
    Over.OverMorphism.ext (by change Spec.map (CommRingCat.ofHom _) = Spec.map _ ≫ Spec.map _; simp only [h_ev0, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; congr 2), Category.assoc, hι_one, ← Category.assoc, hπ_unit]

end Helpers

section FormalGroupConstruction

/-- **Formal group law attached to a smooth `K`-group scheme `G` at an affine open neighborhood `U` of `η[G]`.** -/
theorem formalPowerSeriesGroupOfSmooth {K : Type} [Field K] {G : Over (Spec (CommRingCat.of K))} [GrpObj G] {R_U : Type} [CommRing R_U] [Algebra K R_U] [Algebra.Smooth K R_U] (ε_U : R_U →ₐ[K] K)
    (ι_U : (Spec (CommRingCat.of R_U)).asOver (Spec (CommRingCat.of K)) ⟶ G) [IsOpenImmersion ι_U.left] (hι_one : (Spec.map (CommRingCat.ofHom ε_U.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G])
    (d_mul : R_U ⊗[K] R_U) (hd_mul : (Algebra.TensorProduct.lift ε_U ε_U (fun _ _ ↦ Commute.all _ _)) d_mul ≠ 0) (μ_loc : R_U →ₐ[K] Localization.Away d_mul)
    (hμ_mul : ∀ {B : Type} [CommRing B] [Algebra K B] (α₁ α₂ : R_U →ₐ[K] B) (Φ : Localization.Away d_mul →ₐ[K] B), (∀ z, Φ (algebraMap _ _ z) = Algebra.TensorProduct.lift α₁ α₂ (fun _ _ ↦ Commute.all _ _) z) →
      (Spec.map (CommRingCat.ofHom (Φ.comp μ_loc).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = ((Spec.map (CommRingCat.ofHom α₁.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) * ((Spec.map (CommRingCat.ofHom α₂.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U)) :
    ∃ (g : ℕ) (F : FormalPowerSeriesGroup g K) (evalPt : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } → { ψ : R_U →ₐ[K] PowerSeries K // PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom }),
      Function.Bijective evalPt ∧ ((Spec.map (CommRingCat.ofHom (evalPt ⟨0, fun _ ↦ rfl⟩).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = toUnit _ ≫ η[G]) ∧
      (∀ x y, (Spec.map (CommRingCat.ofHom (evalPt ⟨F.add x.1 y.1, F.add_constantCoeff_zero x.1 y.1 x.2 y.2⟩).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U =
        ((Spec.map (CommRingCat.ofHom (evalPt x).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U) * ((Spec.map (CommRingCat.ofHom (evalPt y).1.toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U)) ∧
      (∀ (r : K) (y : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 }),
        (evalPt ⟨fun i ↦ PowerSeries.rescale r (y.1 i), fun i ↦ by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [y.2 i]⟩).1 = (PowerSeries.rescaleAlgHom r).comp (evalPt y).1) := by
  obtain ⟨g, e_comp, he_const⟩ := exists_smoothCompletion_algEquiv ε_U; let τ := smoothTau ε_U e_comp; have hτ_const := smoothTau_const ε_U e_comp he_const
  let evalPt : { y : Fin g → PowerSeries K // ∀ i, (y i).constantCoeff = 0 } → { ψ : R_U →ₐ[K] PowerSeries K // PowerSeries.constantCoeff.comp ψ.toRingHom = ε_U.toRingHom } := fun y ↦ ⟨smoothEvalOf τ y.1 y.2, smoothEvalOf_const ε_U τ hτ_const y.1 y.2⟩
  have heval_bij : Function.Bijective evalPt := smooth_evalPt_bij ε_U e_comp he_const; obtain ⟨F_series, hF_const, h_eval_add_scheme⟩ := smooth_mul_series ε_U ι_U hι_one d_mul hd_mul μ_loc hμ_mul e_comp he_const
  let F_add (x y : Fin g → PowerSeries K) (i : Fin g) : PowerSeries K := MvPowerSeries.subst (Sum.elim x y) (F_series i)
  have hadd_const : ∀ x y, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) → ∀ i, (F_add x y i).constantCoeff = 0 := fun x y hx hy i ↦
    (MvPowerSeries.constantCoeff_subst_of_constantCoeff_zero (hs0 (a := Sum.elim x y) fun | Sum.inl j => hx j | Sum.inr j => hy j) (fun | Sum.inl j => hx j | Sum.inr j => hy j) _).trans (hF_const i)
  have h_eval_zero := smooth_eval_zero ε_U ι_U hι_one τ hτ_const
  have cancel_U : ∀ x hx y hy, (Spec.map (CommRingCat.ofHom (smoothEvalOf τ x hx).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U = (Spec.map (CommRingCat.ofHom (smoothEvalOf τ y hy).toRingHom)).asOver (Spec (CommRingCat.of K)) ≫ ι_U → x = y := fun x hx y hy h ↦ by
    have : Mono ι_U := Over.mono_of_mono_left ι_U; exact congrArg Subtype.val (heval_bij.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext (specMap_algHom_inj ((cancel_mono ι_U).mp h))))
  have hadd_zero : ∀ x, (∀ i, (x i).constantCoeff = 0) → F_add x 0 = x := fun x hx ↦ cancel_U (F_add x 0) (hadd_const x 0 hx (fun _ ↦ rfl)) x hx (by rw [h_eval_add_scheme x 0 hx (fun _ ↦ rfl) (hadd_const x 0 hx (fun _ ↦ rfl)), h_eval_zero]; exact mul_one _)
  have hzero_add : ∀ y, (∀ i, (y i).constantCoeff = 0) → F_add 0 y = y := fun y hy ↦ cancel_U (F_add 0 y) (hadd_const 0 y (fun _ ↦ rfl) hy) y hy (by rw [h_eval_add_scheme 0 y (fun _ ↦ rfl) hy (hadd_const 0 y (fun _ ↦ rfl) hy), h_eval_zero]; exact one_mul _)
  have hadd_assoc : ∀ x y z, (∀ i, (x i).constantCoeff = 0) → (∀ i, (y i).constantCoeff = 0) → (∀ i, (z i).constantCoeff = 0) → F_add (F_add x y) z = F_add x (F_add y z) := fun x y z hx hy hz ↦
    cancel_U (F_add (F_add x y) z) (hadd_const (F_add x y) z (hadd_const x y hx hy) hz) (F_add x (F_add y z)) (hadd_const x (F_add y z) hx (hadd_const y z hy hz)) (by
      rw [h_eval_add_scheme (F_add x y) z (hadd_const x y hx hy) hz _, h_eval_add_scheme x y hx hy _, h_eval_add_scheme x (F_add y z) hx (hadd_const y z hy hz) _, h_eval_add_scheme y z hy hz _]; exact _root_.mul_assoc _ _ _)
  have hexists_neg : ∀ x, (∀ i, (x i).constantCoeff = 0) → ∃ y, (∀ i, (y i).constantCoeff = 0) ∧ F_add x y = 0 ∧ F_add y x = 0 := fun x hx ↦ by
    obtain ⟨ψ_inv, hψ_inv, hfac_inv⟩ := inv_point_factors_through_open ε_U ι_U hι_one (smoothEvalOf τ x hx) (smoothEvalOf_const ε_U τ hτ_const x hx)
    obtain ⟨⟨y, hy⟩, hy_eq⟩ := heval_bij.surjective ⟨ψ_inv, hψ_inv⟩; refine ⟨y, hy, cancel_U (F_add x y) (hadd_const x y hx hy) 0 (fun _ ↦ rfl) ?_, cancel_U (F_add y x) (hadd_const y x hy hx) 0 (fun _ ↦ rfl) ?_⟩
    · rw [h_eval_add_scheme x y hx hy (hadd_const x y hx hy), h_eval_zero, show smoothEvalOf τ y hy = ψ_inv from congrArg Subtype.val hy_eq, hfac_inv, mul_inv_cancel]; exact show (1 : _ ⟶ G) = toUnit _ ≫ η[G] from rfl
    · rw [h_eval_add_scheme y x hy hx (hadd_const y x hy hx), h_eval_zero, show smoothEvalOf τ y hy = ψ_inv from congrArg Subtype.val hy_eq, hfac_inv, inv_mul_cancel]; exact show (1 : _ ⟶ G) = toUnit _ ≫ η[G] from rfl
  obtain ⟨hrescale_add, hcoeff_congr, hcoeff_vanish⟩ := formalSeries_props F_series hF_const hadd_zero hzero_add
  refine ⟨g, ⟨F_add, hadd_const, hadd_zero, hzero_add, hadd_assoc, hexists_neg, hrescale_add, hcoeff_congr, hcoeff_vanish⟩, evalPt, heval_bij, h_eval_zero, fun x y ↦ h_eval_add_scheme x.1 y.1 x.2 y.2 (hadd_const x.1 y.1 x.2 y.2), fun r y ↦ AlgHom.ext fun q ↦ by
    have hyr : ∀ i, MvPowerSeries.constantCoeff (PowerSeries.rescale r (y.1 i)) = 0 := fun i ↦ by show (PowerSeries.rescale r (y.1 i)).constantCoeff = 0; rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]; simp [y.2 i]
    exact AlgHom.congr_fun (algHom_mvPS_ext (K := K) (I_B := Ideal.span (Set.range (MvPowerSeries.X : Unit → PowerSeries K))) (φ₁ := MvPowerSeries.substAlgHom (hs0 hyr))
      (φ₂ := (PowerSeries.rescaleAlgHom r).comp (MvPowerSeries.substAlgHom (hs0 y.2))) (fun i ↦ by rw [AlgHom.comp_apply, MvPowerSeries.substAlgHom_X, MvPowerSeries.substAlgHom_X, rescaleAlgHom_apply])
      fun i ↦ (mem_span_range_X_iff _).mpr (by rw [MvPowerSeries.substAlgHom_X]; exact hyr i)) (τ q)⟩

end FormalGroupConstruction
end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
