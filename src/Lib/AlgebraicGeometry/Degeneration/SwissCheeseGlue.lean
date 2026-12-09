module

public import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseCech
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Degree-0 Gluing, Joint Injectivity, and Ideal-Span Descent on 1D Swiss-Cheese Covers -/
@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.Huber
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

universe u
section Helpers
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
/-- Two `K`-algebra homomorphisms from an affinoid 1D polyannulus into an affinoid algebra are equal if they agree on `swissX r`. -/
theorem polyannulus_algHom_ext_swissX {r : PolyannulusRadii 1} (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    {C : Type*} [CommRing C] [Algebra K C] (hC : IsAffinoidAlgebra K C) {Φ₁ Φ₂ : Polyannulus K 1 r →ₐ[K] C}
    (hX : Φ₁ (swissX r) = Φ₂ (swissX r)) : Φ₁ = Φ₂ := by
  let _ := hC.residueNormedCommRing; let _ := hC.residueNormedAlgebra
  have _ := hC.isUltrametricDist_residueNormedCommRing; have _ := hC.completeSpace_residueNormedCommRing; have _ := hr_aff.isNoetherianRing
  let Xinv : Polyannulus K 1 r := Polyannulus.monomial r (fun _ ↦ -1) (1 : K)
  have hmulX : swissX r * Xinv = 1 := by
    rw [swissX, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = 0 from funext fun _ ↦ by simp, Polyannulus.monomial_zero_one]
  have hu : IsUnit (Φ₁ (swissX r)) := (Polyannulus.isUnit_monomial r (fun _ ↦ 1) one_ne_zero).map Φ₁
  have hXinv : Φ₁ Xinv = Φ₂ Xinv := hu.mul_left_cancel <| by rw [← map_mul, hmulX, map_one, hX, ← map_mul, hmulX, map_one]
  have hpow_pos (n : ℕ) : Polyannulus.monomial r (fun _ : Fin 1 ↦ (n : ℤ)) (1 : K) = swissX r ^ n := by
    induction n with
    | zero => rw [pow_zero, show (fun _ : Fin 1 ↦ ((0 : ℕ) : ℤ)) = 0 from rfl, Polyannulus.monomial_zero_one]
    | succ n ih => rw [pow_succ, ← ih, swissX, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ (n : ℤ)) + (fun _ ↦ 1) = (fun _ ↦ ((n + 1 : ℕ) : ℤ)) from funext fun _ ↦ by simp]
  have hpow_neg (n : ℕ) : Polyannulus.monomial r (fun _ : Fin 1 ↦ -(n : ℤ)) (1 : K) = Xinv ^ n := by
    induction n with
    | zero => rw [pow_zero, show (fun _ : Fin 1 ↦ -((0 : ℕ) : ℤ)) = 0 from rfl, Polyannulus.monomial_zero_one]
    | succ n ih => rw [pow_succ, ← ih, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ -(n : ℤ)) + (fun _ ↦ -1) = (fun _ ↦ -((n + 1 : ℕ) : ℤ)) from funext fun _ ↦ by dsimp; omega]
  have hmon (m : Fin 1 → ℤ) (c : K) : Φ₁ (Polyannulus.monomial r m c) = Φ₂ (Polyannulus.monomial r m c) := by
    rw [show Polyannulus.monomial r m c = algebraMap K _ c * Polyannulus.monomial r m (1 : K) by rw [Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, zero_add, mul_one],
      map_mul, map_mul, Φ₁.commutes, Φ₂.commutes]; congr 1
    rcases le_or_gt (0 : ℤ) (m 0) with hm | hm
    · rw [show m = fun _ ↦ ((m 0).toNat : ℤ) from funext fun i ↦ by rw [Fin.eq_zero i, Int.toNat_of_nonneg hm], hpow_pos, map_pow, map_pow, hX]
    · rw [show m = fun _ ↦ -(((-m 0).toNat : ℤ)) from funext fun i ↦ by rw [Fin.eq_zero i]; omega, hpow_neg, map_pow, map_pow, hXinv]
  ext f; choose S hS using fun n : ℕ ↦ exists_finset_norm_sub_laurentTrunc_lt f (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))
  have htend : Tendsto (fun n ↦ laurentTrunc (S n) f r) atTop (𝓝 f) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_comm, dist_eq_norm]
    exact (hS n).trans_le (((one_div_le_one_div (by positivity) (by positivity)).mpr (by exact_mod_cast Nat.add_le_add_right hn 1)).trans hN.le)
  exact tendsto_nhds_unique (((hC.continuous_algHom Φ₁).tendsto f).comp htend)
    ((((hC.continuous_algHom Φ₂).tendsto f).comp htend).congr fun n ↦ by
      change Φ₂ (laurentTrunc (S n) f r) = Φ₁ (laurentTrunc (S n) f r)
      simp only [laurentTrunc, map_sum]; exact Finset.sum_congr rfl fun m _ ↦ (hmon m _).symm)
private lemma isAffinoidSubdomainMap_comp_algEquiv {A B B' : Type u} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing B'] [Algebra K B'] {φ : A →ₐ[K] B} {V : Set (MaximalSpectrum A)} (h : IsAffinoidSubdomainMap φ V) (e : B ≃ₐ[K] B') :
    IsAffinoidSubdomainMap (e.toAlgHom.comp φ) V where
  isAffinoidAlgebra := h.isAffinoidAlgebra.of_surjective e.toAlgHom e.surjective
  range_maximalSpectrumComap_subset := by
    have hB' := h.isAffinoidAlgebra.of_surjective e.toAlgHom e.surjective
    rw [IsAffinoidAlgebra.maximalSpectrumComap_comp h.isAffinoidAlgebra hB', Set.range_comp]
    exact (Set.image_subset_range _ _).trans h.range_maximalSpectrumComap_subset
  existsUnique_algHom hC ψ hψ := by
    refine ⟨(h.lift hC ψ hψ).comp e.symm.toAlgHom, by ext a; simp, fun χ hχ ↦ ?_⟩
    have h1 : χ.comp e.toAlgHom = h.lift hC ψ hψ := h.eq_lift hC ψ hψ (by rw [AlgHom.comp_assoc]; exact hχ)
    ext b; simpa using congrArg (· (e.symm b)) h1
private lemma pointNorm_prod {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) {ι : Type*} (s : Finset ι) (g : ι → A) : pointNorm K x (∏ i ∈ s, g i) = ∏ i ∈ s, pointNorm K x (g i) := by
  classical induction s using Finset.induction_on with | empty => simp | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, hA.pointNorm_mul, ih]
private lemma pointNorm_sub_eq_one_of_le {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) {r : PolyannulusRadii 1} (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (x : MaximalSpectrum (Polyannulus K 1 r)) {j l : Fin M} (hjl : j ≠ l)
    (hj : pointNorm K x (swissX r - algebraMap K _ (b j)) ≤ ‖(π_ε : K)‖) : pointNorm K x (swissX r - algebraMap K _ (b l)) = 1 := by
  have hlt : pointNorm K x (swissX r - algebraMap K (Polyannulus K 1 r) (b j)) < 1 := hj.trans_lt hπ
  have h1 : pointNorm K x (algebraMap K (Polyannulus K 1 r) (b j - b l)) = 1 := by rw [pointNorm_algebraMap, hb_sep j l hjl]
  refine le_antisymm ?_ ?_
  · rw [show swissX r - algebraMap K (Polyannulus K 1 r) (b l) = (swissX r - algebraMap K (Polyannulus K 1 r) (b j)) +
        algebraMap K (Polyannulus K 1 r) (b j - b l) by rw [map_sub]; ring]
    exact (hr_aff.pointNorm_add_le x _ _).trans (max_le hlt.le h1.le)
  · have hadd := hr_aff.pointNorm_add_le x (swissX r - algebraMap K (Polyannulus K 1 r) (b l)) (-(swissX r - algebraMap K (Polyannulus K 1 r) (b j)))
    rw [show (swissX r - algebraMap K (Polyannulus K 1 r) (b l)) + -(swissX r - algebraMap K (Polyannulus K 1 r) (b j)) =
        algebraMap K (Polyannulus K 1 r) (b j - b l) by rw [map_sub]; ring, h1, MaximalSpectrum.pointNorm_neg] at hadd
    exact (le_max_iff.mp hadd).resolve_right (not_le.mpr hlt)
end Helpers

section SwissCoverCharacterization
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
/-- Standard rational subdomains of the Swiss-cheese cover on `Polyannulus K 1 r`. -/
abbrev swissSubdomain {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (π_ε : Kˣ) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) :
    Option (Fin M) → AffinoidSubdomain K (Polyannulus K 1 r) :=
  standardRationalOfFamily hr_aff (swissFamily b π_ε r) (swissFamily_span_eq_top hM b hb_sep π_ε r)
private lemma pointNorm_swissP_eq {M : ℕ} (b : Fin M → K) {r : PolyannulusRadii 1} (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (x : MaximalSpectrum (Polyannulus K 1 r)) (j : Fin M) :
    pointNorm K x (swissP b r) = pointNorm K x (swissX r - algebraMap K _ (b j)) * ∏ l ∈ Finset.univ.erase j, pointNorm K x (swissX r - algebraMap K _ (b l)) := by
  rw [swissP, pointNorm_prod hr_aff, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
private lemma pointNorm_swissPj_eq {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) {r : PolyannulusRadii 1} (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (x : MaximalSpectrum (Polyannulus K 1 r)) (j : Fin M) :
    pointNorm K x (swissPj b π_ε r j) = ‖(π_ε : K)‖ * ∏ l ∈ Finset.univ.erase j, pointNorm K x (swissX r - algebraMap K _ (b l)) := by
  rw [swissPj, hr_aff.pointNorm_mul, pointNorm_algebraMap, pointNorm_prod hr_aff]
theorem mem_swissSubdomain_none {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (π_ε : Kˣ) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (x : MaximalSpectrum (Polyannulus K 1 r)) :
    x ∈ swissSubdomain hM hb_sep π_ε r hr_aff none ↔ ∀ j : Fin M, ‖(π_ε : K)‖ ≤ pointNorm K x (swissX r - algebraMap K _ (b j)) := by
  rw [swissSubdomain, mem_standardRationalOfFamily]; constructor
  · rintro ⟨hPne, hle⟩ j
    have hPpos : 0 < ∏ l ∈ Finset.univ.erase j, pointNorm K x (swissX r - algebraMap K _ (b l)) :=
      lt_of_le_of_ne (Finset.prod_nonneg fun _ _ ↦ pointNorm_nonneg _) fun h0 ↦ hPne <| by rw [swissFamily, pointNorm_swissP_eq b hr_aff x j, ← h0, mul_zero]
    have hj := hle (some j); simp only [swissFamily, pointNorm_swissPj_eq b π_ε hr_aff x j, pointNorm_swissP_eq b hr_aff x j] at hj
    exact le_of_mul_le_mul_right hj hPpos
  · intro hge; have hπ0 : (0 : ℝ) < ‖(π_ε : K)‖ := norm_pos_iff.mpr π_ε.ne_zero
    refine ⟨by rw [swissFamily, swissP, pointNorm_prod hr_aff]; exact (Finset.prod_pos fun j _ ↦ hπ0.trans_le (hge j)).ne', fun o ↦ ?_⟩
    cases o with | none => exact le_rfl | some j =>
      simp only [swissFamily, pointNorm_swissPj_eq b π_ε hr_aff x j, pointNorm_swissP_eq b hr_aff x j]
      exact mul_le_mul_of_nonneg_right (hge j) (Finset.prod_nonneg fun _ _ ↦ pointNorm_nonneg _)
theorem mem_swissSubdomain_some {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (x : MaximalSpectrum (Polyannulus K 1 r)) (j : Fin M) :
    x ∈ swissSubdomain hM hb_sep π_ε r hr_aff (some j) ↔ pointNorm K x (swissX r - algebraMap K _ (b j)) ≤ ‖(π_ε : K)‖ := by
  rw [swissSubdomain, mem_standardRationalOfFamily]; constructor
  · rintro ⟨hPj_ne, hle⟩
    have hPpos : 0 < ∏ l ∈ Finset.univ.erase j, pointNorm K x (swissX r - algebraMap K _ (b l)) :=
      lt_of_le_of_ne (Finset.prod_nonneg fun _ _ ↦ pointNorm_nonneg _) fun h0 ↦ hPj_ne <| by rw [swissFamily, pointNorm_swissPj_eq b π_ε hr_aff x j, ← h0, mul_zero]
    have hP := hle none; simp only [swissFamily, pointNorm_swissPj_eq b π_ε hr_aff x j, pointNorm_swissP_eq b hr_aff x j] at hP
    exact le_of_mul_le_mul_right hP hPpos
  · intro hj
    have hother (l : Fin M) (hlj : l ≠ j) : pointNorm K x (swissX r - algebraMap K _ (b l)) = 1 := pointNorm_sub_eq_one_of_le hb_sep hπ hr_aff x hlj.symm hj
    have hPj : pointNorm K x (swissPj b π_ε r j) = ‖(π_ε : K)‖ := by
      rw [pointNorm_swissPj_eq b π_ε hr_aff x j, Finset.prod_eq_one fun l hl ↦ hother l (Finset.ne_of_mem_erase hl), mul_one]
    refine ⟨by rw [swissFamily, hPj]; exact norm_ne_zero_iff.mpr π_ε.ne_zero, fun o ↦ ?_⟩
    cases o with
    | none => simpa only [swissFamily, hPj, pointNorm_swissP_eq b hr_aff x j, Finset.prod_eq_one fun l hl ↦ hother l (Finset.ne_of_mem_erase hl), mul_one] using hj
    | some l =>
      by_cases hlj : l = j; · subst hlj; exact le_rfl
      · simp only [swissFamily, hPj, pointNorm_swissPj_eq b π_ε hr_aff x l]
        rw [← Finset.mul_prod_erase (Finset.univ.erase l) _ (Finset.mem_erase.mpr ⟨Ne.symm hlj, Finset.mem_univ j⟩),
          Finset.prod_eq_one fun k hk ↦ hother k (Finset.ne_of_mem_erase hk), mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _) (hj.trans hπ.le)
theorem swissSubdomain_some_inf_eq_bot {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) {j l : Fin M} (hjl : j ≠ l) :
    letI : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
    swissSubdomain hM hb_sep π_ε r hr_aff (some j) ⊓ swissSubdomain hM hb_sep π_ε r hr_aff (some l) = ⊥ := by
  let _ : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
  ext x; rw [AffinoidSubdomain.mem_inf, show (x ∈ (⊥ : AffinoidSubdomain K _)) ↔ False by rw [← SetLike.mem_coe, AffinoidSubdomain.coe_bot]; simp, iff_false]
  rintro ⟨hj, hl⟩; rw [mem_swissSubdomain_some hM hb_sep hπ r hr_aff] at hj hl; linarith [pointNorm_sub_eq_one_of_le hb_sep hπ hr_aff x hjl hj]
theorem mem_swissSubdomain_none_inf_some {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (x : MaximalSpectrum (Polyannulus K 1 r)) (j : Fin M) :
    letI : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
    x ∈ swissSubdomain hM hb_sep π_ε r hr_aff none ⊓ swissSubdomain hM hb_sep π_ε r hr_aff (some j) ↔
      pointNorm K x (swissX r - algebraMap K _ (b j)) = ‖(π_ε : K)‖ := by
  let _ : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
  rw [AffinoidSubdomain.mem_inf, mem_swissSubdomain_none, mem_swissSubdomain_some hM hb_sep hπ r hr_aff]
  refine ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 (h1 j), fun heq ↦ ⟨fun l ↦ ?_, heq.le⟩⟩
  by_cases hlj : l = j; · subst hlj; exact heq.ge
  · rw [pointNorm_sub_eq_one_of_le hb_sep hπ hr_aff x (Ne.symm hlj) heq.le]; exact hπ.le
theorem swissFamily_injective {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (π_ε : Kˣ) (r : PolyannulusRadii 1) (hr_unit : PolyannulusRadii.unit 1 ≤ r) : Function.Injective (swissFamily b π_ε r) := by
  let ev (k : Fin M) : Polyannulus K 1 r →ₐ[K] K :=
    Polyannulus.eval r (fun _ ↦ Units.mk0 (b k) (norm_ne_zero_iff.mp (by rw [hb_norm k]; exact one_ne_zero))) (fun i ↦ by rw [Units.val_mk0, hb_norm k]; exact hr_unit i)
  have hevX (k : Fin M) : ev k (swissX r) = b k := by simp [ev, swissX, evalChar]
  have hevP (k : Fin M) : ev k (swissP b r) = 0 := by
    simp only [swissP, map_prod, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, hevX]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
  have hevPj_self (k : Fin M) : ev k (swissPj b π_ε r k) ≠ 0 := by
    simp only [swissPj, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_prod, map_sub, hevX]
    exact mul_ne_zero π_ε.ne_zero (Finset.prod_ne_zero_iff.mpr fun l hl ↦ norm_ne_zero_iff.mp (by rw [hb_sep k l (Finset.ne_of_mem_erase hl).symm]; exact one_ne_zero))
  have hevPj_ne {j k : Fin M} (hjk : j ≠ k) : ev k (swissPj b π_ε r j) = 0 := by
    simp only [swissPj, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_prod, map_sub, hevX]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩) (sub_self _), mul_zero]
  intro o₁ o₂ h; cases o₁ with
  | none => cases o₂ with | none => rfl | some j => exact absurd (by simpa [swissFamily, hevP j] using congrArg (ev j) h) (hevPj_self j).symm
  | some j => cases o₂ with
    | none => exact absurd (by simpa [swissFamily, hevP j] using congrArg (ev j) h) (hevPj_self j)
    | some l => by_contra hne; exact hevPj_self j (by simpa [swissFamily, hevPj_ne fun h' ↦ hne (congrArg some h'.symm)] using congrArg (ev j) h)
end SwissCoverCharacterization

section SubdomainRepresentations
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
theorem isAffinoidSubdomainMap_swissOuter {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (π_ε : Kˣ) (r : PolyannulusRadii 1) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) :
    IsAffinoidSubdomainMap (IsScalarTower.toAlgHom K (Polyannulus K 1 r) (SwissOuter b π_ε r))
      (swissSubdomain hM hb_sep π_ε r hr_aff none : Set (MaximalSpectrum (Polyannulus K 1 r))) := by
  have hspan : Ideal.span (insert (swissP b r) (Set.range (swissPj b π_ε r))) = ⊤ := by
    rw [show insert (swissP b r) (Set.range (swissPj b π_ε r)) = Set.range (swissFamily b π_ε r) from
      Set.ext fun a ↦ ⟨fun h ↦ h.elim (fun h ↦ ⟨none, h.symm⟩) (fun ⟨j, h⟩ ↦ ⟨some j, h⟩),
        fun ⟨o, h⟩ ↦ match o with | none => Or.inl h.symm | some j => Or.inr ⟨j, h⟩⟩]
    exact swissFamily_span_eq_top hM b hb_sep π_ε r
  have hset : (swissSubdomain hM hb_sep π_ε r hr_aff none : Set _) = rationalDomain K (swissP b r) (swissPj b π_ε r) := by
    ext x; rw [SetLike.mem_coe, swissSubdomain, mem_standardRationalOfFamily, mem_rationalDomain]
    exact and_congr_right fun _ ↦ ⟨fun h j ↦ h (some j), fun h o ↦ match o with | none => le_rfl | some j => h j⟩
  exact hset.symm ▸ RationalFraction.isAffinoidSubdomainMap hr_aff hspan
theorem isAffinoidSubdomainMap_polyannulusToDisk {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1)
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (j : Fin M) :
    IsAffinoidSubdomainMap (polyannulusToDisk hb_norm hπ r hr_unit j)
      (swissSubdomain hM hb_sep π_ε r hr_aff (some j) : Set (MaximalSpectrum (Polyannulus K 1 r))) where
  isAffinoidAlgebra := isAffinoidAlgebra_tate
  range_maximalSpectrumComap_subset := by
    rintro _ ⟨y, rfl⟩
    rw [SetLike.mem_coe, mem_swissSubdomain_some hM hb_sep hπ r hr_aff, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap,
      map_sub, polyannulusToDisk_swissX, AlgHom.commutes, add_sub_cancel_left, isAffinoidAlgebra_tate.pointNorm_mul, pointNorm_algebraMap]
    exact mul_le_of_le_one_right (norm_nonneg _) ((isAffinoidAlgebra_tate.pointNorm_le_norm y (swissZ K)).trans norm_swissZ_le)
  existsUnique_algHom {C} _ _ hC ψ hψ := by
    let _ := hC.residueNormedCommRing; let _ := hC.residueNormedAlgebra
    have _ := hC.isUltrametricDist_residueNormedCommRing; have _ := hC.completeSpace_residueNormedCommRing
    let z : C := algebraMap K C (π_ε⁻¹ : K) * ψ (swissX r - algebraMap K _ (b j))
    have hz_pb : IsPowerBounded z := by
      rw [hC.isPowerBounded_iff_forall_pointNorm_le_one]; intro y; have hy := hψ ⟨y, rfl⟩
      rw [SetLike.mem_coe, mem_swissSubdomain_some hM hb_sep hπ r hr_aff, IsAffinoidAlgebra.pointNorm_maximalSpectrumComap] at hy
      rw [hC.pointNorm_mul, pointNorm_algebraMap, norm_inv]
      exact (mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))).trans_eq (inv_mul_cancel₀ (norm_ne_zero_iff.mpr π_ε.ne_zero))
    let χ : SwissDisk K →ₐ[K] C := isAffinoidAlgebra_self.restrictedLift hC (Algebra.ofId K C) (b := fun _ ↦ z) (fun _ ↦ hz_pb)
    have hχZ : χ (swissZ K) = z := isAffinoidAlgebra_self.restrictedLift_X hC (Algebra.ofId K C) _ 0
    refine ⟨χ, polyannulus_algHom_ext_swissX hr_aff hC ?_, fun χ' hχ' ↦ ?_⟩
    · rw [AlgHom.comp_apply, polyannulusToDisk_swissX, map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hχZ]
      simp only [z, map_sub, AlgHom.commutes, ← mul_assoc, ← map_mul, mul_inv_cancel₀ π_ε.ne_zero, map_one, one_mul, add_sub_cancel]
    · refine isAffinoidAlgebra_self.algHom_ext_isRestricted_subring hC (fun c ↦ by simp) fun i ↦ ?_
      fin_cases i; change χ' (swissZ K) = χ (swissZ K); rw [hχZ]
      have hsub := AlgHom.congr_fun hχ' (swissX r - algebraMap K _ (b j))
      rw [AlgHom.comp_apply, map_sub, polyannulusToDisk_swissX, AlgHom.commutes, add_sub_cancel_left, map_mul, AlgHom.commutes] at hsub
      dsimp only [z]; rw [← hsub, ← mul_assoc, ← map_mul, inv_mul_cancel₀ π_ε.ne_zero, map_one, one_mul]
/-- `diskToOverlap K` represents the unit-circle Laurent subdomain `{y ∈ Sp (SwissDisk K) : |Z(y)| ≥ 1}`. -/
theorem isAffinoidSubdomainMap_diskToOverlap :
    IsAffinoidSubdomainMap (diskToOverlap K) (laurentDomain K (![] : Fin 0 → SwissDisk K) (fun _ : Fin 1 ↦ swissZ K)) := by
  let L := LaurentFraction (![] : Fin 0 → SwissDisk K) (fun _ : Fin 1 ↦ swissZ K)
  have hD_aff : IsAffinoidAlgebra K (SwissDisk K) := isAffinoidAlgebra_tate
  have hL_aff : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra hD_aff _ _
  have hOv_aff : IsAffinoidAlgebra K (SwissOverlap K) := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have hcl : IsClosed (laurentFractionIdeal (![] : Fin 0 → SwissDisk K) (fun _ : Fin 1 ↦ swissZ K) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissDisk K) (fun _ : Fin (0 + 1) ↦ 1))) :=
    (hD_aff.isRestricted_subring (τ := Fin (0 + 1))).isClosed_ideal _
  have hZ_ov : diskToOverlap K (swissZ K) = swissX (PolyannulusRadii.unit 1) := _root_.MvPowerSeries.restrictedEval₂_X _ _ _ _ 0
  let α : L →ₐ[K] SwissOverlap K := LaurentFraction.lift hD_aff hOv_aff (diskToOverlap K) (fun i ↦ Fin.elim0 i)
    (b := fun _ ↦ Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -1) (1 : K))
    (fun _ ↦ IsPowerBounded.of_norm_le_one (by rw [Polyannulus.norm_monomial, show polyannulusWeight (PolyannulusRadii.unit 1).ρ (PolyannulusRadii.unit 1).R _ = 1 from polyannulusWeight_one _, mul_one, norm_one]))
    (fun _ ↦ by rw [hZ_ov, swissX, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = 0 from funext fun _ ↦ by simp, Polyannulus.monomial_zero_one])
  have h1L : ‖(1 : L)‖ ≤ 1 := (Ideal.Quotient.norm_one_le _).trans <| by
    change ‖(⟨_root_.MvPowerSeries.C (1 : SwissDisk K), _root_.MvPowerSeries.isRestricted_C _ 1⟩ : _root_.MvPowerSeries.IsRestricted.subring (R := SwissDisk K) (fun _ : Fin (0 + 1) ↦ 1))‖ ≤ 1
    rw [_root_.MvPowerSeries.norm_C]; exact norm_one_swissDisk
  let uZ : Lˣ := (LaurentFraction.isUnit_algebraMap (f := (![] : Fin 0 → SwissDisk K)) (g := fun _ : Fin 1 ↦ swissZ K) 0).unit
  have huZ : ‖(uZ : L)‖ ≤ 1 := by
    change ‖algebraMap (SwissDisk K) L (swissZ K)‖ ≤ 1; rw [← Ideal.Quotient.mk_algebraMap]
    exact (Ideal.Quotient.norm_mk_le_norm _ _).trans <| by
      change ‖(⟨_root_.MvPowerSeries.C (swissZ K), _root_.MvPowerSeries.isRestricted_C _ (swissZ K)⟩ : _root_.MvPowerSeries.IsRestricted.subring (R := SwissDisk K) (fun _ : Fin (0 + 1) ↦ 1))‖ ≤ 1
      rw [_root_.MvPowerSeries.norm_C]; exact norm_swissZ_le
  have huZ_inv : ‖((uZ⁻¹ : Lˣ) : L)‖ ≤ 1 := by
    have hinv : ((uZ⁻¹ : Lˣ) : L) = Ideal.Quotient.mk (laurentFractionIdeal _ _) ⟨_root_.MvPowerSeries.X (Fin.natAdd 0 0), _root_.MvPowerSeries.isRestricted_X _ _⟩ := by
      rw [← Ring.inverse_unit uZ, LaurentFraction.mk_X_natAdd]; rfl
    rw [hinv]; exact (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by rw [_root_.MvPowerSeries.coeff_X]; split_ifs <;> simp)
  let β : SwissOverlap K →ₐ[K] L := evalUnit h1L uZ huZ huZ_inv
  have hβX : β (swissX (PolyannulusRadii.unit 1)) = (uZ : L) := by
    dsimp only [β, evalUnit, swissX, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [tsum_eq_single (fun _ : Fin 1 ↦ (1 : ℤ)) (fun m hm ↦ by simp [hm])]; simp [evalChar]
  have hβα_disk : (β.comp α).comp (IsScalarTower.toAlgHom K (SwissDisk K) L) = IsScalarTower.toAlgHom K (SwissDisk K) L :=
    isAffinoidAlgebra_self.algHom_ext_isRestricted_subring hL_aff (fun c ↦ by simp) fun i ↦ by
      fin_cases i; change β (α (algebraMap (SwissDisk K) L (swissZ K))) = algebraMap (SwissDisk K) L (swissZ K)
      rw [LaurentFraction.lift_algebraMap, hZ_ov, hβX]; rfl
  let e : L ≃ₐ[K] SwissOverlap K := AlgEquiv.ofAlgHom α β
    (polyannulus_algHom_ext_swissX hOv_aff hOv_aff <| by rw [AlgHom.comp_apply, AlgHom.id_apply, hβX]; exact (LaurentFraction.lift_algebraMap hD_aff hOv_aff _ _ _ _ (swissZ K)).trans hZ_ov)
    (LaurentFraction.algHom_ext hD_aff hL_aff (DFunLike.congr_fun hβα_disk))
  have he : e.toAlgHom.comp (IsScalarTower.toAlgHom K (SwissDisk K) L) = diskToOverlap K :=
    AlgHom.ext fun f ↦ LaurentFraction.lift_algebraMap hD_aff hOv_aff _ _ _ _ f
  exact he ▸ isAffinoidSubdomainMap_comp_algEquiv (LaurentFraction.isAffinoidSubdomainMap hD_aff) e
theorem isAffinoidSubdomainMap_overlap {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1)
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (j : Fin M) :
    letI : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
    IsAffinoidSubdomainMap ((diskToOverlap K).comp (polyannulusToDisk hb_norm hπ r hr_unit j))
      ((swissSubdomain hM hb_sep π_ε r hr_aff none ⊓ swissSubdomain hM hb_sep π_ε r hr_aff (some j) :
        AffinoidSubdomain K (Polyannulus K 1 r)) : Set (MaximalSpectrum (Polyannulus K 1 r))) := by
  let _ : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
  have hD := isAffinoidSubdomainMap_polyannulusToDisk hM hb_norm hb_sep hπ r hr_unit hr_aff j
  have himg : isAffinoidAlgebra_tate.maximalSpectrumComap (polyannulusToDisk hb_norm hπ r hr_unit j) ''
      laurentDomain K (![] : Fin 0 → SwissDisk K) (fun _ : Fin 1 ↦ swissZ K) =
      ((swissSubdomain hM hb_sep π_ε r hr_aff none ⊓ swissSubdomain hM hb_sep π_ε r hr_aff (some j) : AffinoidSubdomain K _) : Set _) := by
    ext x; rw [SetLike.mem_coe, mem_swissSubdomain_none_inf_some hM hb_sep hπ r hr_aff]; constructor
    · rintro ⟨y, hy, rfl⟩; rw [mem_laurentDomain] at hy
      have hle : pointNorm K y (swissZ K) ≤ 1 := (isAffinoidAlgebra_tate.pointNorm_le_norm y (swissZ K)).trans norm_swissZ_le
      rw [IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, map_sub, polyannulusToDisk_swissX,
        AlgHom.commutes, add_sub_cancel_left, isAffinoidAlgebra_tate.pointNorm_mul, pointNorm_algebraMap, le_antisymm hle (hy.2 0), mul_one]
    · intro heq
      have hx : x ∈ (swissSubdomain hM hb_sep π_ε r hr_aff (some j) : Set _) := by rw [SetLike.mem_coe, mem_swissSubdomain_some hM hb_sep hπ r hr_aff]; exact heq.le
      obtain ⟨y, rfl⟩ := (hD.range_maximalSpectrumComap hr_aff).symm ▸ hx
      refine ⟨y, ?_, rfl⟩; rw [mem_laurentDomain]; refine ⟨fun i ↦ Fin.elim0 i, fun _ ↦ ?_⟩
      rw [IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, map_sub, polyannulusToDisk_swissX,
        AlgHom.commutes, add_sub_cancel_left, isAffinoidAlgebra_tate.pointNorm_mul, pointNorm_algebraMap] at heq
      exact (mul_left_cancel₀ (norm_ne_zero_iff.mpr π_ε.ne_zero) (heq.trans (mul_one _).symm)).ge
  exact himg ▸ hD.comp hr_aff (isAffinoidSubdomainMap_diskToOverlap (K := K))
end SubdomainRepresentations

section MainTheorems
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
/-- **Exact degree-0 Čech gluing on the 1D Swiss-cheese cover** to `Polyannulus K 1 r`. -/
theorem swissCheese_cech0_glue {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1)
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (f0 : SwissOuter b π_ε r) (fd : Fin M → SwissDisk K)
    (hcompat : ∀ j : Fin M, diskToOverlap K (fd j) = outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff j f0) :
    ∃! f : Polyannulus K 1 r, algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r) f = f0 ∧
      ∀ j : Fin M, polyannulusToDisk hb_norm hπ r hr_unit j f = fd j := by
  classical
  let _ : Fact (IsAffinoidAlgebra K (Polyannulus K 1 r)) := ⟨hr_aff⟩
  let U := swissSubdomain hM hb_sep π_ε r hr_aff
  let hMapO := isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε r hr_aff
  let hMapD := isAffinoidSubdomainMap_polyannulusToDisk hM hb_norm hb_sep hπ r hr_unit hr_aff
  let hMapOv := isAffinoidSubdomainMap_overlap hM hb_norm hb_sep hπ r hr_unit hr_aff
  let eO : (U none).sections ≃ₐ[K] SwissOuter b π_ε r := (U none).sectionsAlgEquiv hMapO
  let eD (j : Fin M) : (U (some j)).sections ≃ₐ[K] SwissDisk K := (U (some j)).sectionsAlgEquiv (hMapD j)
  let sFam : ∀ o : Option (Fin M), (U o).sections | none => eO.symm f0 | some j => (eD j).symm (fd j)
  have hnone_some (j : Fin M) :
      AffinoidSubdomain.restrict (inf_le_left : U none ⊓ U (some j) ≤ U none) (sFam none) =
        AffinoidSubdomain.restrict (inf_le_right : U none ⊓ U (some j) ≤ U (some j)) (sFam (some j)) := by
    let eOv : (U none ⊓ U (some j)).sections ≃ₐ[K] SwissOverlap K := (U none ⊓ U (some j)).sectionsAlgEquiv (hMapOv j)
    apply eOv.injective
    have hL := DFunLike.congr_fun (AffinoidSubdomain.sectionsAlgEquiv_restrict (inf_le_left : U none ⊓ U (some j) ≤ U none)
      hMapO (hMapOv j) (outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff j)
      (AlgHom.ext fun a ↦ outerToOverlap_algebraMap hb_norm hb_sep hπ r hr_unit hr_aff j a)) (eO.symm f0)
    have hR := DFunLike.congr_fun (AffinoidSubdomain.sectionsAlgEquiv_restrict (inf_le_right : U none ⊓ U (some j) ≤ U (some j))
      (hMapD j) (hMapOv j) (diskToOverlap K) rfl) ((eD j).symm (fd j))
    simp only [AlgHom.comp_apply] at hL hR
    exact hL.trans (Eq.trans (by simpa [eO, eD] using (hcompat j).symm) hR.symm)
  have hres_compat (o₁ o₂ : Option (Fin M)) :
      AffinoidSubdomain.restrict (inf_le_left : U o₁ ⊓ U o₂ ≤ U o₁) (sFam o₁) =
        AffinoidSubdomain.restrict (inf_le_right : U o₁ ⊓ U o₂ ≤ U o₂) (sFam o₂) := by
    cases o₁ with
    | none => cases o₂ with | none => rfl | some j => exact hnone_some j
    | some j => cases o₂ with
      | none =>
        have h := congrArg (AffinoidSubdomain.restrict (le_inf inf_le_right inf_le_left : U (some j) ⊓ U none ≤ U none ⊓ U (some j))) (hnone_some j).symm
        simpa only [← AlgHom.comp_apply, AffinoidSubdomain.restrict_comp] using h
      | some l =>
        by_cases hjl : j = l; · subst hjl; rfl
        · have hbot : U (some j) ⊓ U (some l) = AffinoidSubdomain.empty hr_aff := swissSubdomain_some_inf_eq_bot hM hb_sep hπ r hr_aff hjl
          have : Subsingleton (U (some j) ⊓ U (some l)).sections := hbot ▸ AffinoidSubdomain.subsingleton_sections_empty hr_aff
          exact Subsingleton.elim _ _
  let T : Finset (Polyannulus K 1 r) := Finset.univ.image (swissFamily b π_ε r)
  have hT : T.Nonempty := ⟨swissFamily b π_ε r none, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hspanT : Ideal.span (T : Set (Polyannulus K 1 r)) = ⊤ := by
    simpa [T, Finset.coe_image, Finset.coe_univ, Set.image_univ] using swissFamily_span_eq_top hM b hb_sep π_ε r
  let eT : Option (Fin M) ≃ T :=
    (Equiv.ofInjective (swissFamily b π_ε r) (swissFamily_injective hb_norm hb_sep π_ε r hr_unit)).trans
      (Set.equivOfEq (show Set.range (swissFamily b π_ε r) = (T : Set _) by ext a; simp [T]))
  have heT_symm_val (t : T) : swissFamily b π_ε r (eT.symm t) = t.1 := congrArg Subtype.val (eT.apply_symm_apply t)
  let UT : T → AffinoidSubdomain K (Polyannulus K 1 r) := fun t ↦ U (eT.symm t)
  have hUT (t : T) (x : MaximalSpectrum (Polyannulus K 1 r)) :
      x ∈ UT t ↔ pointNorm K x t.1 ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t.1 := by
    rw [show UT t = U (eT.symm t) from rfl, mem_standardRationalOfFamily, heT_symm_val]
    exact and_congr_right fun _ ↦ ⟨fun h t' ht' ↦ by obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp ht'; exact h o,
      fun h o ↦ h _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))⟩
  obtain ⟨f, hf, huniq⟩ := existsUnique_gluing_of_standardCover hT hspanT UT hUT
    (fun t ↦ sFam (eT.symm t)) (fun t₁ t₂ ↦ hres_compat (eT.symm t₁) (eT.symm t₂))
  have hiff (g : Polyannulus K 1 r) :
      (∀ t : T, (UT t).toSections g = sFam (eT.symm t)) ↔
        algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r) g = f0 ∧ ∀ j : Fin M, polyannulusToDisk hb_norm hπ r hr_unit j g = fd j := by
    constructor
    · intro hg
      have hfam (o : Option (Fin M)) : (U o).toSections g = sFam o :=
        eT.symm_apply_apply o ▸ (hg (eT o) : (U (eT.symm (eT o))).toSections g = sFam (eT.symm (eT o)))
      exact ⟨by simpa [eO, sFam] using congrArg eO (hfam none), fun j ↦ by simpa [eD, sFam] using congrArg (eD j) (hfam (some j))⟩
    · rintro ⟨hg0, hgd⟩ t; change (U (eT.symm t)).toSections g = sFam (eT.symm t)
      cases ho : eT.symm t with
      | none => apply eO.injective; simpa [eO, sFam] using hg0
      | some j => apply (eD j).injective; simpa [eD, sFam] using hgd j
  exact ⟨f, (hiff f).mp hf, fun g hg ↦ huniq g ((hiff g).mpr hg)⟩
/-- **Joint injectivity** of the outer and disk restriction maps on the 1D Swiss-cheese cover. -/
theorem swissCheese_jointly_injective {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1)
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) {f : Polyannulus K 1 r}
    (hf0 : algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r) f = 0)
    (hfd : ∀ j : Fin M, polyannulusToDisk hb_norm hπ r hr_unit j f = 0) : f = 0 :=
  (swissCheese_cech0_glue hM hb_norm hb_sep hπ r hr_unit hr_aff 0 (fun _ ↦ 0) (fun j ↦ by simp)).unique
    ⟨hf0, hfd⟩ ⟨map_zero _, fun _ ↦ map_zero _⟩
/-- **Unit-ideal descent** on the 1D Swiss-cheese cover. -/
theorem swissCheese_ideal_span_eq_top {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1)
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    {κ : Type*} (F : κ → Polyannulus K 1 r)
    (h0 : Ideal.span (Set.range fun j ↦ algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r) (F j)) = ⊤)
    (hd : ∀ l : Fin M, Ideal.span (Set.range fun j ↦ polyannulusToDisk hb_norm hπ r hr_unit l (F j)) = ⊤) :
    Ideal.span (Set.range F) = ⊤ := by
  by_contra hne; obtain ⟨m, hm_max, hle⟩ := Ideal.exists_le_maximal _ hne
  let x : MaximalSpectrum (Polyannulus K 1 r) := ⟨m, hm_max⟩
  by_cases hx : ∀ l : Fin M, ‖(π_ε : K)‖ ≤ pointNorm K x (swissX r - algebraMap K _ (b l))
  · have hxO : x ∈ (swissSubdomain hM hb_sep π_ε r hr_aff none : Set _) := (mem_swissSubdomain_none hM hb_sep π_ε r hr_aff x).mpr hx
    have hmax := (isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε r hr_aff).isMaximal_map hr_aff hxO
    exact hmax.ne_top (top_le_iff.mp (h0 ▸ Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Ideal.mem_map_of_mem _ (hle (Ideal.subset_span ⟨j, rfl⟩))))
  · obtain ⟨l, hl⟩ := not_forall.mp hx
    have hxD : x ∈ (swissSubdomain hM hb_sep π_ε r hr_aff (some l) : Set _) := (mem_swissSubdomain_some hM hb_sep hπ r hr_aff x l).mpr (le_of_not_ge hl)
    have hmax := (isAffinoidSubdomainMap_polyannulusToDisk hM hb_norm hb_sep hπ r hr_unit hr_aff l).isMaximal_map hr_aff hxD
    exact hmax.ne_top (top_le_iff.mp ((hd l) ▸ Ideal.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ Ideal.mem_map_of_mem _ (hle (Ideal.subset_span ⟨j, rfl⟩))))
end MainTheorems
end Lib.AlgebraicGeometry.Degeneration
