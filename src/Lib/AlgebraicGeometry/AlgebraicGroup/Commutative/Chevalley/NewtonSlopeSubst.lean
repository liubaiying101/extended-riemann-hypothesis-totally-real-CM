module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeShift
public import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Bivariate Perturbation Substitution on `BivBounded K` (`NewtonSlopeSubst`)

Auxiliary module for `NewtonSlopeAdd`: constructs the `K`-algebra evaluation
`substBiv : BivBounded K →ₐ[K] LaurentSeries E` sending `t ↦ φ₁` and `a ↦ ξ`, identifies its
restrictions to `laurentCBounded` and `laurentShiftBounded`, and proves `substBiv_order_and_lead`
computing the leading order and coefficient in terms of `weightPoly`.
-/

public section

noncomputable section

open scoped Classical

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

section SubstPerturb

variable {K E : Type} [Field K] [Field E] [Algebra K E]

private def singleOne (R : Type*) [CommRing R] (n : ℤ) : LaurentSeries R := HahnSeries.single n 1
private lemma singleOne_mul {R : Type*} [CommRing R] (a b : ℤ) : singleOne R a * singleOne R b = singleOne R (a + b) := by
  simp [singleOne, HahnSeries.single_mul_single]
private lemma singleOne_zero {R : Type*} [CommRing R] : singleOne R 0 = 1 := by simp [singleOne, HahnSeries.single_zero_one]
private lemma singleOne_pow {R : Type*} [CommRing R] (n : ℕ) : singleOne R 1 ^ n = singleOne R n := by simp [singleOne, HahnSeries.single_pow]
private lemma singleOne_zpow {R : Type*} [Field R] (B : ℤ) : singleOne R 1 ^ B = singleOne R B := by
  rcases B with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, singleOne_pow]
  · rw [zpow_negSucc, singleOne_pow]; exact inv_eq_of_mul_eq_one_right (by rw [singleOne_mul, show ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 by omega, singleOne_zero])

private def shiftPS {R : Type*} [CommRing R] (B : ℤ) (x : LaurentSeries R) : PowerSeries R :=
  PowerSeries.mk fun k : ℕ ↦ x.coeff (B + k)

private lemma ofPowerSeries_coeff_neg {R : Type*} [CommRing R] (x : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R x).coeff n = 0 := by
  rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support]; rintro ⟨k, -, hk⟩; change (k : ℤ) = n at hk; omega

private lemma ofPowerSeries_shiftPS {R : Type*} [CommRing R] (B : ℤ) (x : LaurentSeries R) (hx : ∀ β < B, x.coeff β = 0) :
    HahnSeries.ofPowerSeries ℤ R (shiftPS B x) = singleOne R (-B) * x := by
  ext n; simp only [singleOne, HahnSeries.coeff_single_mul, one_mul, show n - (-B) = B + n by omega]
  by_cases hn : n < 0; · rw [ofPowerSeries_coeff_neg _ hn, hx _ (by omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k := ⟨n.toNat, by omega⟩; rw [HahnSeries.ofPowerSeries_apply_coeff, shiftPS, PowerSeries.coeff_mk]

private lemma singleOne_mul_shiftPS {R : Type*} [CommRing R] (B : ℤ) (x : LaurentSeries R) (hx : ∀ β < B, x.coeff β = 0) :
    singleOne R B * HahnSeries.ofPowerSeries ℤ R (shiftPS B x) = x := by
  rw [ofPowerSeries_shiftPS B x hx, ← _root_.mul_assoc, singleOne_mul, add_neg_cancel, singleOne_zero, _root_.one_mul]

private lemma hahn_coeff_mul_zero {R : Type*} [CommRing R] {f g : LaurentSeries R} {A B : ℤ}
    (hf : ∀ i < A, f.coeff i = 0) (hg : ∀ j < B, g.coeff j = 0) {n : ℤ} (hn : n < A + B) : (f * g).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_antidiagonal.mp hij
  have := not_lt.mp fun h ↦ h1 (hf _ h); have := not_lt.mp fun h ↦ h2 (hg _ h); omega

private lemma hahn_coeff_mul_Icc {R : Type*} [CommRing R] {f g : LaurentSeries R} {A B : ℤ}
    (hf : ∀ i < A, f.coeff i = 0) (hg : ∀ j < B, g.coeff j = 0) (n : ℤ) :
    (f * g).coeff n = ∑ i ∈ Finset.Icc A (n - B), f.coeff i * g.coeff (n - i) := by
  rw [HahnSeries.coeff_mul, ← Finset.sum_image (f := fun ij ↦ f.coeff ij.1 * g.coeff ij.2) (g := fun i ↦ (i, n - i))
    (fun _ _ _ _ h ↦ congrArg Prod.fst h)]
  refine Finset.sum_subset (fun ij hij ↦ ?_) fun ij hmem hnot ↦ ?_
  · obtain ⟨h1, h2, _⟩ := Finset.mem_antidiagonal.mp hij
    exact Finset.mem_image.mpr ⟨ij.1, Finset.mem_Icc.mpr ⟨not_lt.mp fun h ↦ h1 (hf _ h),
      by have := not_lt.mp fun h ↦ h2 (hg _ h); omega⟩, Prod.ext rfl (by omega)⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hmem
    simp only [Finset.mem_antidiagonal, HahnSeries.mem_support, ne_eq, add_sub_cancel, and_true, not_and_or, not_not] at hnot
    rcases hnot with h | h <;> simp [h]

private def laurentSubstHom (K E : Type) [Field K] [Field E] [Algebra K E] (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) :
    PowerSeries K →+* LaurentSeries E :=
  (HahnSeries.ofPowerSeries ℤ E).comp ((PowerSeries.substAlgHom (PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)).restrictScalars K).toRingHom

private lemma laurentSubstHom_inj (K E : Type) [Field K] [Field E] [Algebra K E]
    (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) (hφ_ne : φ ≠ 0) : Function.Injective (laurentSubstHom K E φ hφ0) :=
  HahnSeries.ofPowerSeries_injective.comp (PowerSeries.substAlgHom_injective (PowerSeries.HasSubst.of_constantCoeff_zero' hφ0) hφ_ne)

/-- Substitution `K((t)) →ₐ[K] E((u))` sending `t ↦ φ` for a nonzero series `φ ∈ u · E⟦u⟧`. -/
def laurentSubst (K E : Type) [Field K] [Field E] [Algebra K E]
    (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) (hφ_ne : φ ≠ 0) : LaurentSeries K →ₐ[K] LaurentSeries E where
  toRingHom := IsFractionRing.lift (laurentSubstHom_inj K E φ hφ0 hφ_ne)
  commutes' c := by
    have h1 : algebraMap K (LaurentSeries K) c = algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C c) := by
      rw [LaurentSeries.algebraMap_apply, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply]
    rw [h1]; change IsFractionRing.lift (laurentSubstHom_inj K E φ hφ0 hφ_ne) _ = _
    rw [IsFractionRing.lift_algebraMap]; dsimp only [laurentSubstHom]
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.coe_restrictScalars',
      show PowerSeries.C c = algebraMap K (PowerSeries K) c from by rw [PowerSeries.algebraMap_apply]; rfl,
      AlgHom.commutes, IsScalarTower.algebraMap_apply K E (PowerSeries E) c, PowerSeries.algebraMap_apply,
      HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self, RingHom.id_apply]
    change _ = HahnSeries.ofPowerSeries ℤ E (algebraMap K (PowerSeries E) c)
    rw [IsScalarTower.algebraMap_apply K E (PowerSeries E) c, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem laurentSubst_ofPS (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) (hφ_ne : φ ≠ 0) (x : PowerSeries K) :
    laurentSubst K E φ hφ0 hφ_ne (HahnSeries.ofPowerSeries ℤ K x) = HahnSeries.ofPowerSeries ℤ E (x.subst φ) := by
  change IsFractionRing.lift (laurentSubstHom_inj K E φ hφ0 hφ_ne) (algebraMap (PowerSeries K) (LaurentSeries K) x) = _
  rw [IsFractionRing.lift_algebraMap]; simp [laurentSubstHom, PowerSeries.coe_substAlgHom]

private lemma laurentSubst_singleOne (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) (hφ_ne : φ ≠ 0) (B : ℤ) :
    laurentSubst K E φ hφ0 hφ_ne (singleOne K B) = (HahnSeries.ofPowerSeries ℤ E φ) ^ B := by
  rw [← singleOne_zpow B, map_zpow₀, singleOne, ← HahnSeries.ofPowerSeries_X, laurentSubst_ofPS, PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero' hφ0)]

private lemma laurentSubst_coeff_zero (φ : PowerSeries E) (hφ0 : φ.constantCoeff = 0) (hφ_ne : φ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) {x : LaurentSeries K} {B : ℤ}
    (hx : ∀ β < B, x.coeff β = 0) (α : ℕ) {n : ℤ} (hn : n < ((HahnSeries.ofPowerSeries ℤ E φ) ^ B).order + α) :
    (laurentSubst K E φ hφ0 hφ_ne x * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff n = 0 := by
  rw [← singleOne_mul_shiftPS B x hx, map_mul, laurentSubst_singleOne, laurentSubst_ofPS, ← map_pow]
  refine hahn_coeff_mul_zero
    (fun i hi ↦ hahn_coeff_mul_zero (fun _ h ↦ HahnSeries.coeff_eq_zero_of_lt_order h) (fun _ h ↦ ofPowerSeries_coeff_neg _ h) (by omega))
    (fun j hj ↦ ?_) hn
  by_cases hj0 : j < 0; · exact ofPowerSeries_coeff_neg _ hj0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m := ⟨j.toNat, by omega⟩; rw [HahnSeries.ofPowerSeries_apply_coeff]
    exact PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (PowerSeries.X_dvd_iff.mpr hξ0) α) m (by omega)

private def chooseB (S : BivBounded K) : ℤ := S.property.choose
private lemma chooseB_spec (S : BivBounded K) : ∀ α β, β < chooseB S → (S.1.coeff α).coeff β = 0 := S.property.choose_spec

private lemma finsum_biv_eq_sum (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) {S : PowerSeries (LaurentSeries K)} {B : ℤ}
    (hB : ∀ α β, β < B → (S.coeff α).coeff β = 0) (n : ℤ) {N : ℕ} (hN : n - ((HahnSeries.ofPowerSeries ℤ E φ₁) ^ B).order < N) :
    (∑ᶠ α : ℕ, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S.coeff α) * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff n) =
      ∑ α ∈ Finset.range N, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S.coeff α) * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff n :=
  finsum_eq_sum_of_support_subset _ fun α hα ↦ Finset.mem_coe.mpr <| Finset.mem_range.mpr <| not_le.mp fun hge ↦
    (Function.mem_support.mp hα) (laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (hB α) α (by omega))

private def substBivFun (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) (S : BivBounded K) : LaurentSeries E :=
  HahnSeries.ofSuppBddBelow (fun n ↦ ∑ᶠ α : ℕ, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S.1.coeff α) * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff n)
    ⟨((HahnSeries.ofPowerSeries ℤ E φ₁) ^ chooseB S).order, fun n hn ↦ by
      by_contra! hlt; exact hn (finsum_eq_zero_of_forall_eq_zero fun α ↦ laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S α) α (by omega))⟩

/-- Evaluation `BivBounded K →ₐ[K] E((u))` sending `t ↦ φ₁` and `a ↦ ξ`. -/
def substBiv (K E : Type) [Field K] [Field E] [Algebra K E]
    (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) : BivBounded K →ₐ[K] LaurentSeries E where
  toFun := substBivFun φ₁ hφ₁0 hφ₁_ne ξ hξ0
  map_one' := by ext n; change ∑ᶠ α : ℕ, _ = _; rw [finsum_eq_single _ 0 fun α hα ↦ by simp [PowerSeries.coeff_one, hα]]; simp [HahnSeries.coeff_one]
  map_zero' := by ext n; exact finsum_eq_zero_of_forall_eq_zero fun α ↦ by simp
  map_add' S₁ S₂ := by
    ext n; rw [HahnSeries.coeff_add]; change (∑ᶠ α : ℕ, _) = (∑ᶠ α : ℕ, _) + (∑ᶠ α : ℕ, _)
    let Bₘ := min ((HahnSeries.ofPowerSeries ℤ E φ₁ ^ chooseB S₁).order)
      (min ((HahnSeries.ofPowerSeries ℤ E φ₁ ^ chooseB S₂).order) ((HahnSeries.ofPowerSeries ℤ E φ₁ ^ min (chooseB S₁) (chooseB S₂)).order))
    let M := (n - Bₘ).toNat + 1
    have h12 : ∀ α β, β < min (chooseB S₁) (chooseB S₂) → ((S₁ + S₂).1.coeff α).coeff β = 0 := fun α β hβ ↦ by
      simp only [Subalgebra.coe_add, map_add, HahnSeries.coeff_add]
      rw [chooseB_spec S₁ α β (lt_of_lt_of_le hβ (min_le_left _ _)), chooseB_spec S₂ α β (lt_of_lt_of_le hβ (min_le_right _ _)), add_zero]
    rw [finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 h12 n (N := M) (by omega), finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₁) n (N := M) (by omega),
      finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₂) n (N := M) (by omega), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ by simp [map_add, add_mul]
  map_mul' S₁ S₂ := by
    ext n; dsimp only [substBivFun]
    let B₁ := (HahnSeries.ofPowerSeries ℤ E φ₁ ^ chooseB S₁).order; let B₂ := (HahnSeries.ofPowerSeries ℤ E φ₁ ^ chooseB S₂).order
    let M := (n - min (min B₁ B₂) (min (HahnSeries.ofPowerSeries ℤ E φ₁ ^ (chooseB S₁ + chooseB S₂)).order (B₁ + B₂))).toNat + 1 + (n - min B₁ B₂).toNat
    have hL_bnd : ∀ α β, β < chooseB S₁ + chooseB S₂ → ((S₁ * S₂).1.coeff α).coeff β = 0 :=
      fun α _ hβ ↦ coeff_mul_eq_zero_of_lt (chooseB_spec S₁) (chooseB_spec S₂) α hβ
    let f (α β : ℕ) := (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S₁.1.coeff α) * HahnSeries.ofPowerSeries ℤ E ξ ^ α *
      (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S₂.1.coeff β) * HahnSeries.ofPowerSeries ℤ E ξ ^ β)).coeff n
    have hL2 : (substBivFun φ₁ hφ₁0 hφ₁_ne ξ hξ0 (S₁ * S₂)).coeff n = ∑ α ∈ Finset.range M, ∑ β ∈ Finset.range M, f α β := by
      change (∑ᶠ γ : ℕ, _) = _; rw [finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 hL_bnd n (N := M) (by omega)]
      have hterm (γ : ℕ) : (laurentSubst K E φ₁ hφ₁0 hφ₁_ne ((S₁ * S₂).1.coeff γ) * HahnSeries.ofPowerSeries ℤ E ξ ^ γ).coeff n =
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal γ, f ab.1 ab.2 := by
        rw [Subalgebra.coe_mul, PowerSeries.coeff_mul, map_sum, Finset.sum_mul, HahnSeries.coeff_sum]
        exact Finset.sum_congr rfl fun ab hab ↦ by
          have hab' := Finset.HasAntidiagonal.mem_antidiagonal.mp hab; dsimp only [f]; congr 1; rw [map_mul, ← hab', pow_add]; ring
      simp_rw [hterm]; rw [← (Finset.sum_sigma' (Finset.range M) (fun γ ↦ Finset.HasAntidiagonal.antidiagonal γ) (fun _ ab ↦ f ab.1 ab.2)).symm]
      trans ∑ ab ∈ (Finset.range M ×ˢ Finset.range M).filter (fun ab : ℕ × ℕ ↦ ab.1 + ab.2 < M), f ab.1 ab.2
      · refine Finset.sum_nbij' (fun x ↦ x.2) (fun ab ↦ ⟨ab.1 + ab.2, ab⟩) (fun x hx ↦ ?_) (fun ab hab ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, by omega⟩
        · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hab.2, Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
        · simp only [Finset.mem_sigma, Finset.mem_range, Finset.HasAntidiagonal.mem_antidiagonal] at hx; ext <;> simp [hx.2]
      · rw [Finset.sum_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
        split_ifs with hlt; · rfl
        · push Not at hlt; exact (hahn_coeff_mul_zero (fun _ hi ↦ laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₁ α) α hi)
            (fun _ hj ↦ laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₂ β) β hj) (by omega)).symm
    let g₁ := substBivFun φ₁ hφ₁0 hφ₁_ne ξ hξ0 S₁; let g₂ := substBivFun φ₁ hφ₁0 hφ₁_ne ξ hξ0 S₂
    change (substBivFun φ₁ hφ₁0 hφ₁_ne ξ hξ0 (S₁ * S₂)).coeff n = (g₁ * g₂).coeff n
    have hg1 : ∀ i < B₁, g₁.coeff i = 0 := fun i hi ↦ finsum_eq_zero_of_forall_eq_zero fun α ↦
      laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₁ α) α (lt_of_lt_of_le hi (le_add_of_nonneg_right (Int.natCast_nonneg _)))
    have hg2 : ∀ j < B₂, g₂.coeff j = 0 := fun j hj ↦ finsum_eq_zero_of_forall_eq_zero fun β ↦
      laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₂ β) β (lt_of_lt_of_le hj (le_add_of_nonneg_right (Int.natCast_nonneg _)))
    rw [hL2, hahn_coeff_mul_Icc hg1 hg2 n]
    have hR : (∑ i ∈ Finset.Icc B₁ (n - B₂), g₁.coeff i * g₂.coeff (n - i)) = ∑ i ∈ Finset.Icc B₁ (n - B₂),
        (∑ α ∈ Finset.range M, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S₁.1.coeff α) * HahnSeries.ofPowerSeries ℤ E ξ ^ α).coeff i) *
        (∑ β ∈ Finset.range M, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S₂.1.coeff β) * HahnSeries.ofPowerSeries ℤ E ξ ^ β).coeff (n - i)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
        rw [show g₁.coeff i = _ from finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₁) i (N := M) (by omega),
          show g₂.coeff (n - i) = _ from finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₂) (n - i) (N := M) (by omega)]
    rw [hR]; simp_rw [Finset.sum_mul_sum]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β _ ↦ ?_
    exact hahn_coeff_mul_Icc (A := B₁) (B := B₂)
      (fun _ hi ↦ laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₁ α) α (lt_of_lt_of_le hi (le_add_of_nonneg_right (Int.natCast_nonneg _))))
      (fun _ hj ↦ laurentSubst_coeff_zero φ₁ hφ₁0 hφ₁_ne ξ hξ0 (chooseB_spec S₂ β) β (lt_of_lt_of_le hj (le_add_of_nonneg_right (Int.natCast_nonneg _)))) n
  commutes' c := by
    ext n; change ∑ᶠ α : ℕ, _ = _; rw [finsum_eq_single _ 0 fun α hα ↦ by simp [PowerSeries.algebraMap_apply, PowerSeries.coeff_C, hα]]
    rw [Subalgebra.coe_algebraMap, PowerSeries.algebraMap_apply, pow_zero, mul_one,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, AlgHom.commutes]

private lemma substBiv_coeff_eq_sum (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) (S : BivBounded K) {B : ℤ}
    (hB : ∀ α β, β < B → (S.1.coeff α).coeff β = 0) (n : ℤ) {N : ℕ} (hN : n - ((HahnSeries.ofPowerSeries ℤ E φ₁) ^ B).order < N) :
    (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 S).coeff n =
      ∑ α ∈ Finset.range N, (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S.1.coeff α) * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff n :=
  finsum_biv_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 hB n hN

/-- On constant series `K((t))`, `substBiv` restricts to `laurentSubst φ₁`. -/
theorem substBiv_laurentCBounded (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) (x : LaurentSeries K) :
    substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (laurentCBounded K x) = laurentSubst K E φ₁ hφ₁0 hφ₁_ne x := by
  ext n; change ∑ᶠ α : ℕ, _ = _; rw [finsum_eq_single _ 0 fun α hα ↦ by simp [laurentCBounded, PowerSeries.coeff_C, hα]]; simp [laurentCBounded]

/-- On shifted series `laurentShiftBounded K x`, `substBiv` evaluates to `laurentSubst (φ₁ * (1 + ξ)) x`. -/
theorem substBiv_laurentShiftBounded (φ₁ : PowerSeries E) (hφ₁0 : φ₁.constantCoeff = 0) (hφ₁_ne : φ₁ ≠ 0)
    (ξ : PowerSeries E) (hξ0 : ξ.constantCoeff = 0) (hφ₂_ne : φ₁ * (1 + ξ) ≠ 0) (x : LaurentSeries K) :
    substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (laurentShiftBounded K x) = laurentSubst K E (φ₁ * (1 + ξ)) (by simp [hφ₁0]) hφ₂_ne x := by
  let φ₂ := φ₁ * (1 + ξ); have hφ₂0 : φ₂.constantCoeff = 0 := by simp [φ₂, hφ₁0]
  let Φ := (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0).comp (laurentShiftBounded K)
  have hneg (z : PowerSeries K) : ∀ n < 0, (Φ (HahnSeries.ofPowerSeries ℤ K z)).coeff n = 0 := fun n hn ↦ by
    have h0 : ∀ α β, β < 0 → ((laurentShift K (HahnSeries.ofPowerSeries ℤ K z)).coeff α).coeff β = 0 :=
      fun α β hβ ↦ by rw [laurentShift_coeff, ofPowerSeries_coeff_neg _ hβ, mul_zero]
    change (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (laurentShiftBounded K (HahnSeries.ofPowerSeries ℤ K z))).coeff n = 0
    rw [substBiv_coeff_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 _ (B := 0) h0 n (N := 0) (by simp; omega), Finset.range_zero, Finset.sum_empty]
  have hX_val : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 ⟨PowerSeries.X, hasBoundedTOrder_X⟩ = HahnSeries.ofPowerSeries ℤ E ξ := by
    ext n; change ∑ᶠ α : ℕ, _ = _; rw [finsum_eq_single _ 1 fun α hα ↦ by simp [PowerSeries.coeff_X, hα]]; simp
  have hsingle1 : Φ (singleOne K 1) = HahnSeries.ofPowerSeries ℤ E φ₂ := by
    change substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (laurentShiftBounded K (singleOne K 1)) = _
    rw [show laurentShiftBounded K (singleOne K 1) = laurentCBounded K (singleOne K 1) * (1 + ⟨PowerSeries.X, hasBoundedTOrder_X⟩)
      from Subtype.ext (laurentShift_single_one (K := K)), map_mul, map_add, map_one, substBiv_laurentCBounded,
      laurentSubst_singleOne, zpow_one, hX_val, ← map_one (HahnSeries.ofPowerSeries ℤ E), ← map_add, ← map_mul]
  let σ₀ : PowerSeries K →ₐ[K] PowerSeries E :=
    { toFun y := shiftPS 0 (Φ (HahnSeries.ofPowerSeries ℤ K y))
      map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E) <| by
        rw [ofPowerSeries_shiftPS 0 _ (hneg 1), neg_zero, singleOne_zero, _root_.one_mul, map_one, map_one, map_one]
      map_mul' y₁ y₂ := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E) <| by
        rw [ofPowerSeries_shiftPS 0 _ (hneg (y₁ * y₂)), map_mul (HahnSeries.ofPowerSeries ℤ K), map_mul Φ, map_mul (HahnSeries.ofPowerSeries ℤ E),
          ofPowerSeries_shiftPS 0 _ (hneg y₁), ofPowerSeries_shiftPS 0 _ (hneg y₂), neg_zero, singleOne_zero, _root_.one_mul, _root_.one_mul, _root_.one_mul]
      map_zero' := by ext k; simp [shiftPS]
      map_add' y₁ y₂ := by ext k; simp [shiftPS, map_add]
      commutes' c := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E) <| by
        rw [ofPowerSeries_shiftPS 0 _ (hneg (algebraMap K (PowerSeries K) c)), neg_zero, singleOne_zero, _root_.one_mul,
          PowerSeries.algebraMap_apply (R := K) (A := K), HahnSeries.ofPowerSeries_C, Algebra.algebraMap_self, RingHom.id_apply,
          ← LaurentSeries.algebraMap_apply, AlgHom.commutes, HahnSeries.algebraMap_apply',
          IsScalarTower.algebraMap_apply K E (PowerSeries E) c, PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C] }
  have hσX : σ₀ PowerSeries.X = φ₂ := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E) <| by
    rw [show σ₀ PowerSeries.X = shiftPS 0 (Φ (HahnSeries.ofPowerSeries ℤ K PowerSeries.X)) from rfl, ofPowerSeries_shiftPS 0 _ (hneg PowerSeries.X),
      neg_zero, singleOne_zero, _root_.one_mul, show HahnSeries.ofPowerSeries ℤ K PowerSeries.X = singleOne K 1 from HahnSeries.ofPowerSeries_X, hsingle1]
  have hps (y : PowerSeries K) : Φ (HahnSeries.ofPowerSeries ℤ K y) = HahnSeries.ofPowerSeries ℤ E (y.subst φ₂) := by
    rw [← singleOne_mul_shiftPS 0 _ (hneg y), singleOne_zero, _root_.one_mul]; change HahnSeries.ofPowerSeries ℤ E (σ₀ y) = _
    rw [PowerSeries.algHom_eq_substAlgHom (σ := σ₀) (hσX ▸ PowerSeries.HasSubst.of_constantCoeff_zero' hφ₂0)]; simp [PowerSeries.coe_substAlgHom, hσX]
  let B := x.order
  have hsingleB : Φ (singleOne K B) = (HahnSeries.ofPowerSeries ℤ E φ₂) ^ B := by
    rcases B with n | n; · rw [Int.ofNat_eq_natCast, zpow_natCast, ← singleOne_pow n, map_pow, hsingle1]
    · rw [zpow_negSucc, Int.negSucc_eq]; refine eq_inv_of_mul_eq_one_left ?_
      rw [← hsingle1, ← map_pow Φ, ← map_mul Φ, singleOne_pow, singleOne_mul, show -(n + 1 : ℤ) + ((n + 1 : ℕ) : ℤ) = 0 by omega, singleOne_zero, map_one]
  change Φ x = laurentSubst K E φ₂ hφ₂0 hφ₂_ne x
  conv_lhs => rw [← singleOne_mul_shiftPS B x fun β hβ ↦ HahnSeries.coeff_eq_zero_of_lt_order hβ]
  conv_rhs => rw [← singleOne_mul_shiftPS B x fun β hβ ↦ HahnSeries.coeff_eq_zero_of_lt_order hβ]
  rw [map_mul, map_mul, hps, ← laurentSubst_ofPS φ₂ hφ₂0 hφ₂_ne, laurentSubst_singleOne φ₂ hφ₂0 hφ₂_ne B, hsingleB]

/-- Under `t = u^s (1 + u v₁)` and `a = u^r (c + u b₁)`, `substBiv` vanishes below weight `d` and
its `u^d` coefficient is `(weightPoly S r s d).eval₂ (algebraMap K E) c`. -/
theorem substBiv_order_and_lead {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (S : BivBounded K) {d : ℤ}
    (h_lt : ∀ m < d, (substLead r s hr hs S).coeff m = 0) (c : E) (v₁ b₁ : PowerSeries E) :
    let φ₁ : PowerSeries E := PowerSeries.X ^ s * (1 + PowerSeries.X * v₁)
    let ξ : PowerSeries E := PowerSeries.X ^ r * (PowerSeries.C c + PowerSeries.X * b₁)
    have hφ₁0 : φ₁.constantCoeff = 0 := by simp [φ₁, hs.ne']
    have hφ₁_ne : φ₁ ≠ 0 := fun hz ↦ (one_ne_zero : (1 : E) ≠ 0) (by have := congrArg (PowerSeries.coeff s) hz; simp [φ₁, PowerSeries.coeff_X_pow_mul'] at this)
    have hξ0 : ξ.constantCoeff = 0 := by simp [ξ, hr.ne']
    (∀ m < d, (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 S).coeff m = 0) ∧
      (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 S).coeff d = (weightPoly S r s d).eval₂ (algebraMap K E) c := by
  intro φ₁ ξ hφ₁0 hφ₁_ne hξ0
  have hsupp : ∀ (α : ℕ) (β : ℤ), (S.1.coeff α).coeff β ≠ 0 → d ≤ (α : ℤ) * r + β * s := fun α β hne ↦ by
    by_contra! hlt; have hwc := congrArg (fun p : Polynomial K ↦ p.coeff α) (h_lt _ hlt)
    rw [substLead_coeff, weightPoly_coeff _ hr hs, Polynomial.coeff_zero, ite_eq_left ⟨β, by ring⟩,
      show ((α : ℤ) * r + β * s - (α : ℤ) * r) / s = β by rw [add_sub_cancel_left, mul_comm β _, Int.mul_ediv_cancel_left _ (by omega)]] at hwc
    exact hne hwc
  let u₁ : (PowerSeries E)ˣ := (@PowerSeries.isUnit_iff_constantCoeff E _ (1 + PowerSeries.X * v₁)).mpr (by simp) |>.unit
  have hu₁ : (u₁ : PowerSeries E) = 1 + PowerSeries.X * v₁ := IsUnit.unit_spec _
  let B := chooseB S; let hB := chooseB_spec S; let UB : PowerSeries E := ((u₁ ^ B : (PowerSeries E)ˣ) : PowerSeries E)
  have hUB_c : UB.constantCoeff = 1 := by
    have h2 := congrArg Units.val (congrArg (· ^ B) (Units.ext (by simp [hu₁]) : Units.map (PowerSeries.constantCoeff : PowerSeries E →+* E).toMonoidHom u₁ = 1))
    rwa [← map_zpow, Units.coe_map, one_zpow] at h2
  have hpow_eq : (HahnSeries.ofPowerSeries ℤ E φ₁) ^ B = singleOne E (B * s) * HahnSeries.ofPowerSeries ℤ E UB := by
    have hu_zpow : (HahnSeries.ofPowerSeries ℤ E (u₁ : PowerSeries E)) ^ B = HahnSeries.ofPowerSeries ℤ E UB := by
      rcases B with n | n; · simp [UB, ← map_pow]
      · simp only [UB, zpow_negSucc]; refine (eq_inv_of_mul_eq_one_left ?_).symm
        rw [← map_pow, ← map_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hsingle_s : (HahnSeries.ofPowerSeries ℤ E (PowerSeries.X ^ s) : LaurentSeries E) = singleOne E s := by
      rw [map_pow, HahnSeries.ofPowerSeries_X]; exact singleOne_pow s
    rw [show φ₁ = PowerSeries.X ^ s * (u₁ : PowerSeries E) from by simp [φ₁, hu₁], map_mul, mul_zpow, hsingle_s,
      ← singleOne_zpow (s : ℤ), ← zpow_mul, mul_comm (s : ℤ) B, singleOne_zpow, hu_zpow]
  have hord_φ : B * s ≤ ((HahnSeries.ofPowerSeries ℤ E φ₁) ^ B).order := le_of_not_gt fun hlt ↦ by
    have hne0 : (HahnSeries.ofPowerSeries ℤ E φ₁) ^ B ≠ 0 :=
      zpow_ne_zero B fun h ↦ hφ₁_ne (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E) (by simpa using h))
    have hz : (singleOne E (B * s) * HahnSeries.ofPowerSeries ℤ E UB).coeff ((HahnSeries.ofPowerSeries ℤ E φ₁ ^ B).order) = 0 := by
      rw [singleOne, HahnSeries.coeff_single_mul, one_mul]; exact ofPowerSeries_coeff_neg _ (by omega)
    exact (HahnSeries.coeff_order_eq_zero.not.mpr hne0) (hpow_eq ▸ hz)
  have hterm (α : ℕ) (m : ℤ) :
      (laurentSubst K E φ₁ hφ₁0 hφ₁_ne (S.1.coeff α) * (HahnSeries.ofPowerSeries ℤ E ξ) ^ α).coeff m =
      if m < B * s then 0 else PowerSeries.coeff (m - B * s).toNat (UB * (shiftPS B (S.1.coeff α)).subst φ₁ * ξ ^ α) := by
    nth_rw 1 [← singleOne_mul_shiftPS B (S.1.coeff α) (hB α)]
    rw [map_mul, laurentSubst_singleOne, laurentSubst_ofPS, hpow_eq, _root_.mul_assoc (singleOne E _), ← map_pow, ← map_mul,
      _root_.mul_assoc (singleOne E _), ← map_mul, _root_.mul_assoc UB, singleOne, HahnSeries.coeff_single_mul, one_mul]
    split_ifs with hm; · exact ofPowerSeries_coeff_neg _ (by omega)
    · nth_rw 1 [show m - B * s = ((m - B * s).toNat : ℤ) by omega]; rw [HahnSeries.ofPowerSeries_apply_coeff]
  have hcoeff_ps (α j : ℕ) (hj : B * s + j ≤ d) :
      PowerSeries.coeff j (UB * (shiftPS B (S.1.coeff α)).subst φ₁ * ξ ^ α) =
      if B * s + j < d then 0 else if (s : ℤ) ∣ (d - (α : ℤ) * r) ∧ B ≤ (d - (α : ℤ) * r) / s then
        algebraMap K E ((S.1.coeff α).coeff ((d - (α : ℤ) * r) / s)) * c ^ α else 0 := by
    let g := shiftPS B (S.1.coeff α); let p : PowerSeries K := ∑ k ∈ Finset.range (j + 1), PowerSeries.C (g.coeff k) * PowerSeries.X ^ k
    have hsub : ∀ i < j + 1, PowerSeries.coeff i (g - p) = 0 := fun i hi ↦ by
      rw [map_sub, sub_eq_zero, map_sum]; simp only [PowerSeries.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single i] <;> simp [Finset.mem_range.mpr hi]; exact fun b _ hb ↦ by simp [Ne.symm hb]
    have hφ₁_Alg := PowerSeries.HasSubst.of_constantCoeff_zero' hφ₁0
    have hdvd : PowerSeries.X ^ (j + 1) ∣ UB * ((g - p).subst φ₁) * ξ ^ α := by
      have hX : PowerSeries.X ∣ φ₁ := ⟨PowerSeries.X ^ (s - 1) * (1 + PowerSeries.X * v₁), by rw [← _root_.mul_assoc, ← pow_succ', Nat.sub_add_cancel hs]⟩
      have hxp : φ₁ ^ (j + 1) = PowerSeries.substAlgHom hφ₁_Alg ((PowerSeries.X : PowerSeries K) ^ (j + 1)) := by rw [map_pow, PowerSeries.substAlgHom_X]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow_of_dvd hX (j + 1))
        (by rw [← PowerSeries.coe_substAlgHom hφ₁_Alg, hxp]; exact map_dvd _ (PowerSeries.X_pow_dvd_iff.mpr hsub))) UB) _
    have hdiff : PowerSeries.coeff j (UB * g.subst φ₁ * ξ ^ α) = PowerSeries.coeff j (UB * p.subst φ₁ * ξ ^ α) := by
      rw [← sub_eq_zero, ← map_sub, ← sub_mul, ← mul_sub, ← PowerSeries.subst_sub hφ₁_Alg]; exact PowerSeries.X_pow_dvd_iff.mp hdvd j (Nat.lt_succ_self j)
    rw [hdiff]; simp only [p, ← PowerSeries.coe_substAlgHom hφ₁_Alg, map_sum, Finset.mul_sum, Finset.sum_mul, map_sum]
    have hterm_k (k : ℕ) : PowerSeries.coeff j (UB * (PowerSeries.substAlgHom hφ₁_Alg (PowerSeries.C (g.coeff k) * PowerSeries.X ^ k)) * ξ ^ α) =
        algebraMap K E (g.coeff k) * PowerSeries.coeff j (PowerSeries.X ^ (k * s + α * r) * (UB * (u₁ : PowerSeries E) ^ k * (PowerSeries.C c + PowerSeries.X * b₁) ^ α)) := by
      have hsub_mon : PowerSeries.substAlgHom hφ₁_Alg (PowerSeries.C (g.coeff k) * PowerSeries.X ^ k) =
          PowerSeries.C (algebraMap K E (g.coeff k)) * φ₁ ^ k := by
        rw [map_mul, map_pow, PowerSeries.substAlgHom_X, show PowerSeries.C (g.coeff k) = algebraMap K (PowerSeries K) (g.coeff k) from by rw [PowerSeries.algebraMap_apply]; rfl]
        change ((PowerSeries.substAlgHom hφ₁_Alg).restrictScalars K) (algebraMap K (PowerSeries K) (g.coeff k)) * _ = _
        rw [AlgHom.commutes, PowerSeries.algebraMap_apply (R := K) (A := E)]
      rw [hsub_mon, show UB * (PowerSeries.C (algebraMap K E (g.coeff k)) * φ₁ ^ k) * ξ ^ α = PowerSeries.C (algebraMap K E (g.coeff k)) *
        (PowerSeries.X ^ (k * s + α * r) * (UB * (u₁ : PowerSeries E) ^ k * (PowerSeries.C c + PowerSeries.X * b₁) ^ α)) from by
        have hφ₁_u : φ₁ = PowerSeries.X ^ s * (u₁ : PowerSeries E) := by simp [φ₁, hu₁]
        simp only [hφ₁_u, ξ, mul_pow, ← pow_mul, pow_add]; ring, PowerSeries.coeff_C_mul]
    simp_rw [hterm_k]
    split_ifs with hlt hdvd
    · refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases h0 : g.coeff k = 0; · simp [h0]
      · simp only [g, shiftPS, PowerSeries.coeff_mk] at h0; have := hsupp α (B + k) h0
        rw [PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) j (by zify; linarith), mul_zero]
    · obtain ⟨q, hq⟩ := hdvd.1; have hq_eq : (d - (α : ℤ) * r) / s = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
      rw [hq_eq]; obtain ⟨k₀, hk₀⟩ : ∃ k₀ : ℕ, q - B = k₀ := ⟨(q - B).toNat, by omega⟩
      have hj_eq : j = k₀ * s + α * r := by zify; nlinarith
      rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_range.mpr (by nlinarith)) h), ← hj_eq,
        PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, tsub_self, PowerSeries.coeff_zero_eq_constantCoeff]
      · simp [g, shiftPS, show B + k₀ = q by omega, hu₁, hUB_c]
      · by_cases h0 : g.coeff k = 0; · simp [h0]
        · simp only [g, shiftPS, PowerSeries.coeff_mk] at h0; have := hsupp α (B + k) h0
          rw [PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) j (lt_of_le_of_ne (by zify; linarith) fun heq ↦ hne (by nlinarith)), mul_zero]
    · refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases h0 : g.coeff k = 0; · simp [h0]
      · simp only [g, shiftPS, PowerSeries.coeff_mk] at h0; have := hsupp α (B + k) h0
        have hne : j ≠ k * s + α * r := fun heq ↦ hdvd ⟨⟨B + k, by zify at heq ⊢; linarith⟩, by
          rw [show (d - (α : ℤ) * r) = s * (B + k) by zify at heq ⊢; linarith, Int.mul_ediv_cancel_left _ (by omega)]; omega⟩
        rw [PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) j (lt_of_le_of_ne (by zify; linarith) hne), mul_zero]
  dsimp only [B] at hord_φ; refine ⟨fun m hm ↦ ?_, ?_⟩
  · rw [substBiv_coeff_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 S hB m (N := (m - B * s).toNat + 1) (by dsimp only [B]; omega)]
    refine Finset.sum_eq_zero fun α _ ↦ ?_; rw [hterm]; split_ifs with hmb; · rfl
    · rw [hcoeff_ps α (m - B * s).toNat (by omega), ite_eq_left (by omega)]
  · by_cases hdb : d < B * s
    · have hdb' : d < chooseB S * s := hdb
      rw [substBiv_coeff_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 S hB d (N := 0) (by omega), Finset.range_zero, Finset.sum_empty,
        weightPoly_eq_zero_of_lt_bound hB hr hs hdb', Polynomial.eval₂_zero]
    · obtain ⟨M, hM⟩ : ∃ M : ℕ, d - B * s = M := ⟨(d - B * s).toNat, by omega⟩
      have hM' : d - chooseB S * s = M := hM
      rw [substBiv_coeff_eq_sum φ₁ hφ₁0 hφ₁_ne ξ hξ0 S hB d (N := M + 1) (by omega), weightPoly_eq_sum hB hr hs d,
        show Int.toNat (d - chooseB S * s) = M by omega, ← Polynomial.coe_eval₂RingHom, map_sum]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [hterm, ite_eq_right (not_lt.mpr (by omega)), show (d - B * s).toNat = M by omega,
        hcoeff_ps α M (by omega), ite_eq_right (not_lt.mpr (by omega)), Polynomial.coe_eval₂RingHom]
      by_cases hdvd : (s : ℤ) ∣ (d - (α : ℤ) * r)
      · have ⟨q, hq⟩ := hdvd; have hq_eq : (d - (α : ℤ) * r) / s = q := by rw [hq, Int.mul_ediv_cancel_left _ (by omega)]
        rw [ite_eq_left hdvd, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, hq_eq]
        by_cases hqB : B ≤ q
        · rw [ite_eq_left ⟨hdvd, hq_eq.symm ▸ hqB⟩]
        · rw [ite_eq_right (mt And.right (hq_eq.symm ▸ hqB)), hB α q (not_le.mp hqB), map_zero, zero_mul]
      · rw [ite_eq_right (mt And.left hdvd), ite_eq_right hdvd, Polynomial.eval₂_zero]

end SubstPerturb

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley