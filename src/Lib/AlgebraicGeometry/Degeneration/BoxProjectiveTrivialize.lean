module

public import Lib.AlgebraicGeometry.Degeneration.Polyannulus
public import Lib.General.Geometry.ProjectiveSpace
import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
import Lib.AlgebraicGeometry.Degeneration.StandardCoverCech
import Lib.AlgebraicGeometry.Degeneration.StandardCoverRefine
import Lib.AlgebraicGeometry.Degeneration.UnitTorusPicZero
import Lib.AlgebraicGeometry.Degeneration.UnitTorusSlice
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Trivializing Pullback Line Bundles from `T_{r₀}` to Thin Polyannuli `T_r`
1. `exists_delta_norm_restrict_lt`: norm continuity of `Polyannulus.restrict` at `unit g`.
2. `exists_thin_projective_sections_of_spec_hom`: universal trivializing sections `G : κ → T_r`. -/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry Filter TauCeti
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

private lemma polyannulusWeight_inv_le {g : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (m : Fin g → ℤ) :
    polyannulusWeight (fun _ : Fin g ↦ δ) (fun _ ↦ δ⁻¹) m ≤ δ⁻¹ ^ (∑ i : Fin g, (m i).natAbs) := by
  simp only [polyannulusWeight, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ zpow_nonneg (by split_ifs; exacts [(inv_pos.mpr hδ0).le, hδ0.le]) _) fun i _ ↦ ?_
  split_ifs with hz
  · lift m i to ℕ using hz with k; simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, m i = -(k : ℤ) := ⟨(-m i).toNat, by omega⟩; rw [hk]; simp [Int.natAbs_neg, inv_pow]

/-- Norm continuity of `Polyannulus.restrict` at the unit poly-torus `unit g`. -/
theorem exists_delta_norm_restrict_lt {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {g : ℕ} {r₀ : PolyannulusRadii g}
    (hr₀ : PolyannulusRadii.unit g ≤ r₀) (f : Polyannulus K g r₀) {ε : ℝ}
    (hres_lt : ‖Polyannulus.restrict hr₀ f‖ < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii g) (_hr_u : PolyannulusRadii.unit g ≤ r)
      (hr_le : r ≤ r₀), (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) → ‖Polyannulus.restrict hr_le f‖ < ε := by
  have hε : 0 < ε := (norm_nonneg _).trans_lt hres_lt
  let c : ℝ := ‖Polyannulus.restrict hr₀ f‖; let η : ℝ := (c + ε) / 2
  have ⟨hcη, hηε⟩ : c < η ∧ η < ε := ⟨by dsimp only [c, η]; linarith, by dsimp only [c, η]; linarith⟩
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε)
  let S : Finset (Fin g → ℤ) := hfin.toFinset; let M : ℕ := S.sup fun m ↦ ∑ i : Fin g, (m i).natAbs
  have hC1 : 0 < c + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  have ht2 : Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ M) (𝓝[<] 1) (𝓝 1) := by
    simpa using ((continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds).pow M
  obtain ⟨δ, hlt1, hpos, hhi⟩ := (eventually_mem_nhdsWithin.and
    (((continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds zero_lt_one)).and
      (ht2.eventually (gt_mem_nhds (lt_add_of_pos_right 1 (div_pos (sub_pos.mpr hcη) hC1)))))).exists
  refine ⟨δ, ⟨hpos, hlt1⟩, fun r _ hr_le hr_δ ↦ (Polyannulus.norm_le_iff.mpr fun m ↦ ?_).trans_lt (max_lt (half_lt_self hε) hηε)⟩
  rw [Polyannulus.restrict_coeff]
  by_cases hm : m ∈ S
  · have hfc : ‖f.coeff m‖ ≤ c := by
      have h := Polyannulus.norm_coeff_mul_weight_le (Polyannulus.restrict hr₀ f) m
      rw [Polyannulus.restrict_coeff, show polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 from polyannulusWeight_one m, mul_one] at h; exact h
    have hw_le : polyannulusWeight r.ρ r.R m ≤ δ⁻¹ ^ M :=
      (polyannulusWeight_mono (fun _ ↦ hpos) (fun i ↦ (hr_δ i).1) r.le (fun i ↦ (hr_δ i).2) m).trans
        ((polyannulusWeight_inv_le hpos m).trans (pow_le_pow_right₀ ((one_le_inv₀ hpos).mpr hlt1.le) (Finset.le_sup (f := fun m ↦ ∑ i : Fin g, (m i).natAbs) hm)))
    have hη_bound : ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m ≤ η := by
      calc ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m ≤ c * (1 + (η - c) / (c + 1)) :=
            mul_le_mul hfc (hw_le.trans hhi.le) (polyannulusWeight_pos r.pos r.le m).le (norm_nonneg _)
        _ ≤ c + (c + 1) * ((η - c) / (c + 1)) := by
            have := mul_le_mul_of_nonneg_right (by linarith : c ≤ c + 1) (div_pos (sub_pos.mpr hcη) hC1).le; linarith
        _ = η := by field_simp; ring
    exact hη_bound.trans (le_max_right _ _)
  · exact ((mul_le_mul_of_nonneg_left (polyannulusWeight_mono r₀.pos (fun i ↦ (hr_le i).1) r.le (fun i ↦ (hr_le i).2) m)
      (norm_nonneg _)).trans (lt_of_not_ge fun hle ↦ hm (hfin.mem_toFinset.mpr hle)).le).trans (le_max_left _ _)

private lemma norm_finset_sum_lt' {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c) (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma ideal_span_pow_eq_top {R : Type*} [CommRing R] {m : ℕ} (a : Fin m → R) (hspan : Ideal.span (Set.range a) = ⊤) (N : ℕ) :
    Ideal.span (Set.range fun t : Fin m ↦ a t ^ N) = ⊤ := by
  by_contra hne; obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact hM.ne_top (eq_top_iff.mpr (hspan.symm.le.trans (Ideal.span_le.mpr fun _ ⟨t, ht⟩ ↦ ht ▸ hM.isPrime.mem_of_pow_mem N (hle (Ideal.subset_span ⟨t, rfl⟩)))))

private lemma eq_zero_of_forall_atPrime {R : Type*} [CommRing R] {u : R}
    (hu : ∀ P : PrimeSpectrum R, algebraMap R (Localization.AtPrime P.asIdeal) u = 0) : u = 0 := by
  by_contra hu0
  let I : Ideal R :=
    { carrier := {r | r * u = 0}, zero_mem' := zero_mul u
      add_mem' := fun {a b} ha hb ↦ show (a + b) * u = 0 by rw [add_mul, show a * u = 0 from ha, show b * u = 0 from hb, add_zero]
      smul_mem' := fun c {a} ha ↦ show c * a * u = 0 by rw [mul_assoc, show a * u = 0 from ha, mul_zero] }
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I (fun h ↦ hu0 (by simpa [I] using (h.symm ▸ Submodule.mem_top : (1 : R) ∈ I)))
  obtain ⟨⟨s, hs⟩, hsu⟩ := (IsLocalization.map_eq_zero_iff M.primeCompl (Localization.AtPrime M) u).mp (hu ⟨M, hM.isPrime⟩)
  exact hs (hIM hsu)

private lemma specMap_atPrime_closedPoint {R : Type*} [CommRing R] (P : PrimeSpectrum R) :
    Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal)))
      (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)) = P := by
  refine PrimeSpectrum.ext (Ideal.ext fun x ↦ ?_)
  change algebraMap R (Localization.AtPrime P.asIdeal) x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) ↔ x ∈ P.asIdeal
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; constructor
  · intro hnu; by_contra hxP; exact hnu (IsLocalization.map_units (Localization.AtPrime P.asIdeal) (⟨x, hxP⟩ : P.asIdeal.primeCompl))
  · rintro hxP ⟨u, hu⟩
    obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj P.asIdeal.primeCompl ((u⁻¹ : _) : Localization.AtPrime P.asIdeal)
    have hmul : algebraMap R (Localization.AtPrime P.asIdeal) (x * b) = algebraMap R (Localization.AtPrime P.asIdeal) s.1 := by
      have h1 : algebraMap R (Localization.AtPrime P.asIdeal) x * ((u⁻¹ : _) : Localization.AtPrime P.asIdeal) = 1 := by simp [← hu]
      rw [map_mul, ← hbs, ← mul_assoc, h1, one_mul]
    obtain ⟨⟨t, htP⟩, ht_eq⟩ := (IsLocalization.eq_iff_exists P.asIdeal.primeCompl _).mp hmul
    have hmem : s.1 * t ∈ P.asIdeal := by rw [mul_comm, ← ht_eq]; exact P.asIdeal.mul_mem_left t (P.asIdeal.mul_mem_right b hxP)
    exact (P.isPrime.mul_mem_iff_mem_or_mem.mp hmem).elim s.2 htP

private lemma landsIn_away {R : Type} [CommRing R] {A : Scheme.{0}} {φ : Spec (CommRingCat.of R) ⟶ A}
    {f : R} {W : A.Opens} (hle : PrimeSpectrum.basicOpen f ≤ φ ⁻¹ᵁ W) :
    New.LandsIn (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) ≫ φ) W :=
  fun p _ ↦ hle fun hmem ↦ p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsLocalization.Away.algebraMap_isUnit f))

private lemma exists_sum_eq_one {R ι : Type*} [CommRing R] [Fintype ι] (f : ι → R)
    (hspan : Ideal.span (Set.range f) = ⊤) : ∃ w : ι → R, ∑ i : ι, w i * f i = 1 := by
  classical
  obtain ⟨k, c, g, hsum⟩ := Submodule.mem_span_set'.mp (show (1 : R) ∈ Ideal.span (Set.range f) by rw [hspan]; trivial)
  choose idx_g hidx_g using fun j : Fin k ↦ (g j).2
  refine ⟨fun i ↦ ∑ j : Fin k, if i = idx_g j then c j else 0, ?_⟩
  calc ∑ i : ι, (∑ j : Fin k, if i = idx_g j then c j else 0) * f i
      = ∑ j : Fin k, ∑ i : ι, (if i = idx_g j then c j * f i else 0) := by
          simp only [Finset.sum_mul, ite_mul, zero_mul]; exact Finset.sum_comm
    _ = ∑ j : Fin k, c j * (g j).1 := Finset.sum_congr rfl fun j _ ↦ by simp [hidx_g j]
    _ = 1 := by simpa [smul_eq_mul] using hsum

private lemma away_lift_comp {R B : Type*} [CommRing R] [CommRing B] (x : R) {g : R →+* B} (hg : IsUnit (g x)) :
    (IsLocalization.Away.lift x hg).comp (algebraMap R (Localization.Away x)) = g :=
  IsLocalization.lift_comp _

private lemma isHomogeneousCoords_of_num_linearComb
    {R₀ R κ : Type} [CommRing R₀] [CommRing R] {A : Scheme.{0}}
    {φ : Spec (CommRingCat.of R₀) ⟶ A} {L : New.LineBundle A κ} (hL : L.IsLinearSystem)
    {m : ℕ} (a : Fin m → R₀) (ha_span : Ideal.span (Set.range a) = ⊤) (idx : Fin m → κ) (num : Fin m → κ → R₀)
    (hLands : ∀ t : Fin m, New.LandsIn (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away (a t)))) ≫ φ) (L.opens (idx t)))
    (hnum_rel : ∀ t t₀ : Fin m, ∀ j : κ, algebraMap R₀ (Localization.Away (a t₀)) (num t j) =
      algebraMap R₀ (Localization.Away (a t₀)) (num t (idx t₀)) *
        L.transition (idx t₀) j (.of (Localization.Away (a t₀))) (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away (a t₀)))) ≫ φ))
    (f : R₀ →+* R) (c : Fin m → R) (hspanG : Ideal.span (Set.range fun j : κ ↦ ∑ t : Fin m, c t * f (num t j)) = ⊤) :
    L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom f) ≫ φ) (fun j : κ ↦ ∑ t : Fin m, c t * f (num t j)) := by
  let G : κ → R := fun j ↦ ∑ t : Fin m, c t * f (num t j); let pR : Spec (CommRingCat.of R) ⟶ A := Spec.map (CommRingCat.ofHom f) ≫ φ
  have hAtPrime (P : PrimeSpectrum R) : L.IsHomogeneousCoords
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) ≫ pR) (algebraMap R _ ∘ G) := by
    let R_P := Localization.AtPrime P.asIdeal; let π_P := algebraMap R R_P; let q_P : Spec (CommRingCat.of R_P) ⟶ A := Spec.map (CommRingCat.ofHom π_P) ≫ pR
    have hfa_span : Ideal.span (Set.range fun t : Fin m ↦ f (a t)) = ⊤ := by
      have hsub := Ideal.map_span f (Set.range a); rw [ha_span, Ideal.map_top, ← Set.range_comp] at hsub; exact hsub.symm
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin m, f (a t₀) ∉ P.asIdeal := by
      by_contra! hall; exact P.isPrime.ne_top (eq_top_iff.mpr (hfa_span.symm.le.trans (Ideal.span_le.mpr fun _ ⟨t, ht⟩ ↦ ht ▸ hall t)))
    have hu_t₀ : IsUnit ((π_P.comp f) (a t₀)) := IsLocalization.map_units R_P (⟨f (a t₀), ht₀⟩ : P.asIdeal.primeCompl)
    let lift_P : Localization.Away (a t₀) →+* R_P := IsLocalization.Away.lift (a t₀) hu_t₀
    have hcomp : lift_P.comp (algebraMap R₀ (Localization.Away (a t₀))) = π_P.comp f := away_lift_comp (a t₀) hu_t₀
    have hq_eq : q_P = Spec.map (CommRingCat.ofHom lift_P) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away (a t₀)))) ≫ φ) := by
      change Spec.map (CommRingCat.ofHom π_P) ≫ (Spec.map (CommRingCat.ofHom f) ≫ φ) = _
      rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hcomp]
    have hq_lands : New.LandsIn q_P (L.opens (idx t₀)) := by rw [hq_eq]; exact (hLands t₀).comp _
    have hπG_rel (k : κ) : π_P (G k) = π_P (G (idx t₀)) * L.transition (idx t₀) k (.of R_P) q_P := by
      have hreg : L.transition (idx t₀) k (.of R_P) q_P = lift_P (L.transition (idx t₀) k (.of (Localization.Away (a t₀)))
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away (a t₀)))) ≫ φ)) := by
        rw [hq_eq]; exact hL.isRegularOn_transition (idx t₀) k (CommRingCat.ofHom lift_P) _ (hLands t₀)
      calc π_P (G k) = ∑ t : Fin m, π_P (c t) * lift_P (algebraMap R₀ _ (num t k)) := by
            simp only [G, map_sum, map_mul]; exact Finset.sum_congr rfl fun t _ ↦ congrArg (π_P (c t) * ·) (RingHom.congr_fun hcomp _).symm
        _ = ∑ t : Fin m, π_P (c t) * (lift_P (algebraMap R₀ _ (num t (idx t₀))) * L.transition (idx t₀) k (.of R_P) q_P) :=
            Finset.sum_congr rfl fun t _ ↦ by rw [hnum_rel t t₀ k, map_mul, hreg]
        _ = π_P (G (idx t₀)) * L.transition (idx t₀) k (.of R_P) q_P := by
            simp only [← mul_assoc]; rw [← Finset.sum_mul]; refine congrArg (· * _) ?_
            simp only [G, map_sum, map_mul]; exact Finset.sum_congr rfl fun t _ ↦ congrArg (π_P (c t) * ·) (RingHom.congr_fun hcomp _)
    have hπG_span : Ideal.span (Set.range (π_P ∘ G)) = ⊤ := by
      have hsub := Ideal.map_span π_P (Set.range G); rw [hspanG, Ideal.map_top, ← Set.range_comp] at hsub; exact hsub.symm
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ, IsUnit (π_P (G k₀)) := by
      by_contra! hall; exact (IsLocalRing.maximalIdeal.isMaximal R_P).ne_top (eq_top_iff.mpr (hπG_span.symm.le.trans
        (Ideal.span_le.mpr fun _ ⟨k, hk⟩ ↦ hk ▸ (IsLocalRing.mem_maximalIdeal _).mpr (hall k))))
    rw [show π_P ∘ G = π_P (G (idx t₀)) • fun k : κ ↦ L.transition (idx t₀) k (.of R_P) q_P from funext hπG_rel]
    exact (hL.isHomogeneousCoords_transition hq_lands).smul (by rw [hπG_rel k₀] at hk₀; exact isUnit_of_mul_isUnit_left hk₀)
  have hlands_of (j : κ) (hu : IsUnit (G j)) : New.LandsIn pR (L.opens j) := fun (P : PrimeSpectrum R) _ ↦ by
    have : P.asIdeal.IsPrime := P.isPrime
    let xP : Spec (CommRingCat.of (Localization.AtPrime P.asIdeal)) := IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal)
    have hcp := ((hAtPrime P).landsIn_iff_isUnit j).2 (hu.map (algebraMap R _)) (TopologicalSpace.Opens.mem_top xP)
    change (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) ≫ pR) xP ∈ L.opens j at hcp
    rw [Scheme.Hom.comp_apply, specMap_atPrime_closedPoint] at hcp; exact hcp
  refine New.LineBundle.IsHomogeneousCoords.intro (fun j ↦ ⟨fun hj ↦ ?_, hlands_of j⟩)
    fun j k hu ↦ (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hu).mpr (sub_eq_zero.mp (eq_zero_of_forall_atPrime fun P ↦ ?_))
  · by_contra hnu; obtain ⟨M, hM, hjM⟩ := Ideal.exists_le_maximal (Ideal.span {G j}) (Ideal.span_singleton_ne_top hnu)
    let P : PrimeSpectrum R := ⟨M, hM.isPrime⟩
    have hnu_P : ¬ IsUnit (algebraMap R (Localization.AtPrime P.asIdeal) (G j)) := by
      rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal]
      change G j ∈ (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal)))
        (IsLocalRing.closedPoint (Localization.AtPrime P.asIdeal))).asIdeal
      rw [specMap_atPrime_closedPoint]; exact hjM (Ideal.subset_span (Set.mem_singleton _))
    exact hnu_P (((hAtPrime P).landsIn_iff_isUnit j).1 (hj.comp _))
  · have hreg : L.transition j k (.of (Localization.AtPrime P.asIdeal))
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) ≫ pR) =
        algebraMap R _ (L.transition j k (.of R) pR) :=
      hL.isRegularOn_transition j k (CommRingCat.ofHom (algebraMap R (Localization.AtPrime P.asIdeal))) pR (hlands_of j hu)
    change algebraMap R (Localization.AtPrime P.asIdeal) (L.transition j k (.of R) pR * G j - G k) = 0
    rw [map_sub, map_mul, ← hreg]; exact sub_eq_zero.mpr ((hAtPrime P).transition_mul_eq (hu.map (algebraMap R _)) k)

private lemma eta_mul_bounds (a b c : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    let η := 1 / (4 * (a + b + 1) * c); η ≤ 1 ∧ η * a < 1 / 2 ∧ b * (η * c) < 1 / 2 := by
  dsimp only; have hden1 : 0 < 4 * (a + b + 1) * c := by positivity
  have hc0 : c ≠ 0 := by linarith
  refine ⟨div_le_one_of_le₀ (by nlinarith) hden1.le, ?_, ?_⟩
  · rw [one_div, inv_mul_lt_iff₀ hden1]; nlinarith
  · rw [show b * (1 / (4 * (a + b + 1) * c) * c) = b / (4 * (a + b + 1)) by field_simp, div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith

/-- **Thin-Polyannulus Projective Trivialization**: for any `φ : Spec R₀ ⟶ A` (`unit g ≤ r₀`) and
linear system `L` on `A`, there exists `δ ∈ (0, 1)` such that every polyannulus `r` within `[δ, δ⁻¹]`
(`unit g ≤ r ≤ r₀`) carries unit-ideal-generating coordinates `G : κ → T_r` giving
`L.IsHomogeneousCoords` after base change along any `ψ : T_r →+* B`. -/
theorem exists_thin_projective_sections_of_spec_hom
    {K κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype κ]
    {g : ℕ} {r₀ : PolyannulusRadii g} (hr₀ : PolyannulusRadii.unit g ≤ r₀)
    {A : Scheme.{0}} (φ : Spec (CommRingCat.of (Polyannulus K g r₀)) ⟶ A)
    (L : New.LineBundle A κ) (hL : L.IsLinearSystem) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii g) (_hr_u : PolyannulusRadii.unit g ≤ r)
      (hr_le : r ≤ r₀), (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) →
      ∃ G : κ → Polyannulus K g r, Ideal.span (Set.range G) = ⊤ ∧
        ∀ (B : Type) [CommRing B] (ψ : Polyannulus K g r →+* B),
          L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫
            Spec.map (CommRingCat.ofHom (Polyannulus.restrict hr_le).toRingHom) ≫ φ) (fun j ↦ ψ (G j)) := by
  classical
  let R₀ := Polyannulus K g r₀; let P₁ := Polyannulus K g (PolyannulusRadii.unit g); let res := Polyannulus.restrict (K := K) hr₀
  let _ : IsDomain R₀ := Function.Injective.isDomain res.toRingHom (Polyannulus.restrict_injective hr₀)
  let S_gen : Set R₀ := {a | a ≠ 0 ∧ ∃ j : κ, PrimeSpectrum.basicOpen a ≤ φ ⁻¹ᵁ L.opens j}
  have hcov : Ideal.span S_gen = ⊤ := by
    by_contra hne; obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    let x : Spec (CommRingCat.of R₀) := ⟨M, hm.isPrime⟩
    obtain ⟨j, hj⟩ := (show TopologicalSpace.IsOpenCover (fun i ↦ φ ⁻¹ᵁ L.opens i) from φ.iSup_preimage_eq_top L.cover).exists_mem x
    obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, hxa, haL⟩ := PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hj (φ ⁻¹ᵁ L.opens j).isOpen
    exact hxa (hle (Ideal.subset_span ⟨fun h0 ↦ hxa (h0 ▸ x.asIdeal.zero_mem), j, haL⟩))
  obtain ⟨n₀, c₀, fsub, hsum₀⟩ := Submodule.mem_span_set'.mp (hcov.symm ▸ Submodule.mem_top)
  rcases n₀.eq_zero_or_pos with rfl | hn₀
  · exfalso; simp at hsum₀; exact one_ne_zero hsum₀.symm
  let a : Fin n₀ → R₀ := fun t ↦ (fsub t).1; have ha_ne (t : Fin n₀) : a t ≠ 0 := (fsub t).2.1
  let idx : Fin n₀ → κ := fun t ↦ (fsub t).2.2.choose
  have ha_span : Ideal.span (Set.range a) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hsum₀]; exact Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨t, rfl⟩)
  let locMap (t : Fin n₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ (Localization.Away (a t))))
  have hLands (t : Fin n₀) : New.LandsIn (locMap t ≫ φ) (L.opens (idx t)) := landsIn_away (fsub t).2.2.choose_spec
  let r_loc (t : Fin n₀) (j : κ) : Localization.Away (a t) := L.transition (idx t) j (.of (Localization.Away (a t))) (locMap t ≫ φ)
  have hclear (t : Fin n₀) (j : κ) : ∃ (k : ℕ) (b : R₀), algebraMap R₀ (Localization.Away (a t)) (a t ^ k) * r_loc t j = algebraMap R₀ _ b := by
    obtain ⟨⟨b, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers (a t)) (r_loc t j); obtain ⟨k, hk⟩ := s.2
    exact ⟨k, b, by rw [mul_comm, ← hs, ← hk]⟩
  choose deg num₀ hnum₀ using hclear
  let N : ℕ := Finset.univ.sup fun p : Fin n₀ × κ ↦ deg p.1 p.2
  let num (t : Fin n₀) (j : κ) : R₀ := a t ^ (N - deg t j) * num₀ t j
  have hnum (t : Fin n₀) (j : κ) : algebraMap R₀ (Localization.Away (a t)) (num t j) = algebraMap R₀ (Localization.Away (a t)) (a t ^ N) * r_loc t j := by
    have hsplit : a t ^ N = a t ^ (N - deg t j) * a t ^ deg t j := by rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ (t, j)))]
    rw [show num t j = a t ^ (N - deg t j) * num₀ t j from rfl, map_mul, ← hnum₀ t j, hsplit, map_mul, mul_assoc]
  have hinj_away (x : R₀) (hx : x ≠ 0) : Function.Injective (algebraMap R₀ (Localization.Away x)) :=
    IsLocalization.injective (Localization.Away x) (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx))
  have hnum_diag (t : Fin n₀) : num t (idx t) = a t ^ N := hinj_away (a t) (ha_ne t) (by
    rw [hnum t (idx t), show r_loc t (idx t) = 1 from L.transition_self (idx t) _ (locMap t ≫ φ) (hLands t), mul_one])
  have hnum_rel (t t₀ : Fin n₀) (j : κ) : algebraMap R₀ (Localization.Away (a t₀)) (num t j) =
      algebraMap R₀ (Localization.Away (a t₀)) (num t (idx t₀)) * r_loc t₀ j := by
    let L₁₂ := Localization.Away (a t * a t₀)
    have hu₁₂ : IsUnit (algebraMap R₀ L₁₂ (a t * a t₀)) := IsLocalization.Away.algebraMap_isUnit (S := L₁₂) (a t * a t₀)
    have hu₀ : IsUnit (algebraMap R₀ L₁₂ (a t₀)) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hu₁₂)
    have hu₁ : IsUnit (algebraMap R₀ L₁₂ (a t)) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hu₁₂)
    let ψ₀ : Localization.Away (a t₀) →+* L₁₂ := IsLocalization.Away.lift (a t₀) (g := algebraMap R₀ L₁₂) hu₀
    let ψ₁ : Localization.Away (a t) →+* L₁₂ := IsLocalization.Away.lift (a t) (g := algebraMap R₀ L₁₂) hu₁
    have hψ₀_comp : ψ₀.comp (algebraMap R₀ (Localization.Away (a t₀))) = algebraMap R₀ L₁₂ := away_lift_comp (a t₀) hu₀
    have hψ₁_comp : ψ₁.comp (algebraMap R₀ (Localization.Away (a t))) = algebraMap R₀ L₁₂ := away_lift_comp (a t) hu₁
    have hψ₀_app (x : R₀) : ψ₀ (algebraMap R₀ _ x) = algebraMap R₀ L₁₂ x := RingHom.congr_fun hψ₀_comp x; have hψ₁_app (x : R₀) : ψ₁ (algebraMap R₀ _ x) = algebraMap R₀ L₁₂ x := RingHom.congr_fun hψ₁_comp x
    have hψ₀_inj : Function.Injective ψ₀ := fun u v huv ↦ by
      obtain ⟨⟨b₁, s₁⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers (a t₀)) u
      obtain ⟨⟨b₂, s₂⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers (a t₀)) v
      dsimp only at h₁ h₂
      have hmul : algebraMap R₀ L₁₂ (b₁ * s₂.1) = algebraMap R₀ L₁₂ (b₂ * s₁.1) := by
        have h1' : ψ₀ (algebraMap R₀ _ b₁ * algebraMap R₀ _ s₂.1) = ψ₀ (algebraMap R₀ _ b₂ * algebraMap R₀ _ s₁.1) := by
          rw [map_mul, map_mul, ← h₁, ← h₂, map_mul, map_mul, huv]; ring
        simpa only [← map_mul, hψ₀_app] using h1'
      apply (IsLocalization.map_units (Localization.Away (a t₀)) ⟨_, Submonoid.mul_mem _ s₁.2 s₂.2⟩).mul_left_cancel
      have hb_eq := hinj_away (a t * a t₀) (mul_ne_zero (ha_ne t) (ha_ne t₀)) hmul
      calc algebraMap R₀ _ (s₁.1 * s₂.1) * u = (u * algebraMap R₀ _ s₁.1) * algebraMap R₀ _ s₂.1 := by rw [map_mul]; ring
        _ = algebraMap R₀ _ (s₁.1 * s₂.1) * v := by rw [h₁, ← map_mul, hb_eq, map_mul, ← h₂, map_mul]; ring
    apply hψ₀_inj; let loc₁₂ := Spec.map (CommRingCat.ofHom (algebraMap R₀ L₁₂))
    have hl₀ : Spec.map (CommRingCat.ofHom ψ₀) ≫ locMap t₀ = loc₁₂ := by dsimp only [locMap, loc₁₂]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ₀_comp]
    have hl₁ : Spec.map (CommRingCat.ofHom ψ₁) ≫ locMap t = loc₁₂ := by dsimp only [locMap, loc₁₂]; rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ₁_comp]
    have hsec : ψ₁ (r_loc t j) = ψ₁ (r_loc t (idx t₀)) * ψ₀ (r_loc t₀ j) := by
      rw [show ψ₁ (r_loc t j) = L.transition (idx t) j (.of L₁₂) (loc₁₂ ≫ φ) by rw [← hl₁, Category.assoc]; exact (hL.isRegularOn_transition (idx t) j (CommRingCat.ofHom ψ₁) _ (hLands t)).symm,
        show ψ₁ (r_loc t (idx t₀)) = L.transition (idx t) (idx t₀) (.of L₁₂) (loc₁₂ ≫ φ) by rw [← hl₁, Category.assoc]; exact (hL.isRegularOn_transition (idx t) (idx t₀) (CommRingCat.ofHom ψ₁) _ (hLands t)).symm,
        show ψ₀ (r_loc t₀ j) = L.transition (idx t₀) j (.of L₁₂) (loc₁₂ ≫ φ) by rw [← hl₀, Category.assoc]; exact (hL.isRegularOn_transition (idx t₀) j (CommRingCat.ofHom ψ₀) _ (hLands t₀)).symm]
      exact (hL.isSection j).2 (idx t) (idx t₀) (.of L₁₂) (loc₁₂ ≫ φ) (by rw [← hl₁, Category.assoc]; exact (hLands t).comp _) (by rw [← hl₀, Category.assoc]; exact (hLands t₀).comp _)
    have hmul_eq := congrArg (algebraMap R₀ L₁₂ (a t ^ N) * ·) hsec
    have hLHS : algebraMap R₀ L₁₂ (a t ^ N) * ψ₁ (r_loc t j) = ψ₀ (algebraMap R₀ _ (num t j)) := by rw [← hψ₁_app, ← map_mul, ← hnum t j, hψ₁_app, hψ₀_app]
    have hRHS : algebraMap R₀ L₁₂ (a t ^ N) * (ψ₁ (r_loc t (idx t₀)) * ψ₀ (r_loc t₀ j)) = ψ₀ (algebraMap R₀ _ (num t (idx t₀)) * r_loc t₀ j) := by
      rw [← mul_assoc, ← hψ₁_app, ← map_mul, ← hnum t (idx t₀), hψ₁_app]; symm; rw [map_mul, hψ₀_app]
    rwa [hLHS, hRHS] at hmul_eq
  have hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g); let : Fact (IsAffinoidAlgebra K P₁) := ⟨hA₁⟩
  let T₁ : Finset P₁ := Finset.univ.image fun t : Fin n₀ ↦ res (a t)
  have hT₁_ne : T₁.Nonempty := ⟨res (a ⟨0, hn₀⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hT₁_span : Ideal.span (T₁ : Set P₁) = ⊤ := by
    have hsub := Ideal.map_span res.toRingHom (Set.range a); rw [ha_span, Ideal.map_top, ← Set.range_comp] at hsub; convert hsub.symm; ext x; simp [T₁]
  let U₁ := standardRational hA₁ hT₁_span; let t_of (u : T₁) : Fin n₀ := (Finset.mem_image.mp u.2).choose
  have hu_unit (u : T₁) : IsUnit ((U₁ u).toSections (res (a (t_of u)))) := by
    rw [(Finset.mem_image.mp u.2).choose_spec.2]; refine (U₁ u).isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero.mpr fun y ↦ ?_
    have hx := (mem_standardRational hA₁ hT₁_span u ((U₁ u).isAffinoidAlgebra.maximalSpectrumComap (U₁ u).toSections y)).mp
      ((U₁ u).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩)
    rw [← (U₁ u).isAffinoidAlgebra.pointNorm_maximalSpectrumComap]; exact hx.1
  let liftU (u : T₁) : Localization.Away (a (t_of u)) →+* (U₁ u).sections := IsLocalization.Away.lift (a (t_of u)) (g := (U₁ u).toSections.toRingHom.comp res.toRingHom) (hu_unit u)
  have hliftU (u : T₁) (x : R₀) : liftU u (algebraMap R₀ _ x) = (U₁ u).toSections (res x) := RingHom.congr_fun (away_lift_comp (a (t_of u)) (g := (U₁ u).toSections.toRingHom.comp res.toRingHom) (hu_unit u)) x
  let idx_T (u : T₁) : κ := idx (t_of u); let r_T (u : T₁) (j : κ) : (U₁ u).sections := liftU u (r_loc (t_of u) j)
  have hr_idx (u : T₁) : r_T u (idx_T u) = 1 := by dsimp only [r_T, idx_T]; rw [show r_loc (t_of u) (idx (t_of u)) = 1 from L.transition_self _ _ _ (hLands _), map_one]
  have hr_cocycle (u₁ u₂ : T₁) (j : κ) : AffinoidSubdomain.restrict (inf_le_left : U₁ u₁ ⊓ U₁ u₂ ≤ U₁ u₁) (r_T u₁ j) =
      AffinoidSubdomain.restrict (inf_le_left : U₁ u₁ ⊓ U₁ u₂ ≤ U₁ u₁) (r_T u₁ (idx_T u₂)) * AffinoidSubdomain.restrict (inf_le_right : U₁ u₁ ⊓ U₁ u₂ ≤ U₁ u₂) (r_T u₂ j) := by
    let p₁₂ := U₁ u₁ ⊓ U₁ u₂
    have hunit_a : IsUnit (p₁₂.toSections (res (a (t_of u₁) ^ N))) := by
      simpa [AffinoidSubdomain.restrict_toSections, map_pow] using ((hu_unit u₁).pow N).map (AffinoidSubdomain.restrict (inf_le_left : p₁₂ ≤ U₁ u₁)).toRingHom.toMonoidHom
    apply hunit_a.mul_left_cancel
    have heq1 (k : κ) : p₁₂.toSections (res (a (t_of u₁) ^ N)) * AffinoidSubdomain.restrict (inf_le_left : p₁₂ ≤ U₁ u₁) (r_T u₁ k) = p₁₂.toSections (res (num (t_of u₁) k)) := by
      have hloc := congrArg (fun z ↦ AffinoidSubdomain.restrict (inf_le_left : p₁₂ ≤ U₁ u₁) (liftU u₁ z)) (hnum (t_of u₁) k).symm
      simp only [map_mul, hliftU, AffinoidSubdomain.restrict_toSections] at hloc; exact hloc
    have heq2 : p₁₂.toSections (res (num (t_of u₁) j)) = p₁₂.toSections (res (num (t_of u₁) (idx_T u₂))) * AffinoidSubdomain.restrict (inf_le_right : p₁₂ ≤ U₁ u₂) (r_T u₂ j) := by
      have hloc := congrArg (fun z ↦ AffinoidSubdomain.restrict (inf_le_right : p₁₂ ≤ U₁ u₂) (liftU u₂ z)) (hnum_rel (t_of u₁) (t_of u₂) j)
      simp only [map_mul, hliftU, AffinoidSubdomain.restrict_toSections] at hloc; exact hloc
    rw [heq1 j, ← mul_assoc, heq1 (idx_T u₂), heq2]
  obtain ⟨G₁, h_unit, hG₁_eq, hG₁_span⟩ := exists_global_sections_of_projective_ratios_unitTorus g hT₁_ne hT₁_span U₁ (mem_standardRational hA₁ hT₁_span) idx_T r_T hr_idx hr_cocycle
  have hG₁_rel (t : Fin n₀) (j : κ) : G₁ j * res (a t ^ N) = G₁ (idx t) * res (num t j) := by
    refine (existsUnique_gluing_of_standardCover hT₁_ne hT₁_span U₁ (mem_standardRational hA₁ hT₁_span)
      (fun u ↦ (U₁ u).toSections (G₁ j * res (a t ^ N))) (fun u₁ u₂ ↦ by simp [AffinoidSubdomain.restrict_toSections])).unique (fun _ ↦ rfl) fun u ↦ ?_
    simp only [map_mul, hG₁_eq, ← hliftU u]
    have hmul : algebraMap R₀ (Localization.Away (a (t_of u))) (a t ^ N) * r_loc (t_of u) j = algebraMap R₀ _ (num t j) * r_loc (t_of u) (idx t) := by
      have h1 := hnum_rel t (t_of u) (idx t); rw [hnum_diag t] at h1
      calc algebraMap R₀ _ (a t ^ N) * r_loc (t_of u) j = (algebraMap R₀ _ (num t (idx (t_of u))) * r_loc (t_of u) j) * r_loc (t_of u) (idx t) := by rw [h1]; ring
        _ = algebraMap R₀ _ (num t j) * r_loc (t_of u) (idx t) := by rw [← hnum_rel t (t_of u) j]
    have h1_u : (h_unit u : (U₁ u).sections) * r_T u (idx t) * liftU u (algebraMap R₀ _ (num t j)) =
        (h_unit u : (U₁ u).sections) * liftU u (algebraMap R₀ _ (num t j) * r_loc (t_of u) (idx t)) := by
      dsimp only [r_T]; rw [mul_assoc, ← map_mul, mul_comm (r_loc _ _)]
    have h2_u : (h_unit u : (U₁ u).sections) * r_T u j * liftU u (algebraMap R₀ _ (a t ^ N)) =
        (h_unit u : (U₁ u).sections) * liftU u (algebraMap R₀ _ (a t ^ N) * r_loc (t_of u) j) := by
      dsimp only [r_T]; rw [mul_assoc, ← map_mul, mul_comm (r_loc _ _)]
    rw [h1_u, ← hmul, ← h2_u]
  obtain ⟨w, hw_sum⟩ := exists_sum_eq_one (fun t : Fin n₀ ↦ a t ^ N) (ideal_span_pow_eq_top a ha_span N)
  let c₁ (t : Fin n₀) : P₁ := res (w t) * G₁ (idx t)
  have hG₁_lin (j : κ) : G₁ j = ∑ t : Fin n₀, c₁ t * res (num t j) := by
    calc G₁ j = G₁ j * res (∑ t : Fin n₀, w t * a t ^ N) := by rw [hw_sum]; simp
      _ = G₁ j * ∑ t : Fin n₀, res (w t) * res (a t ^ N) := by simp only [map_sum, map_mul]
      _ = ∑ t : Fin n₀, c₁ t * res (num t j) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [show G₁ j * (res (w t) * res (a t ^ N)) = res (w t) * (G₁ j * res (a t ^ N)) by ring, hG₁_rel t j]; dsimp [c₁]; ring
  obtain ⟨H₁, hH₁_sum⟩ := exists_sum_eq_one G₁ hG₁_span
  let M_num : ℝ := 1 + ∑ t : Fin n₀, ∑ j : κ, ‖res (num t j)‖; let M_G : ℝ := 1 + ∑ j : κ, ‖G₁ j‖; let M_H : ℝ := 1 + ∑ j : κ, ‖H₁ j‖
  have hη_b := eta_mul_bounds M_G M_H M_num (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  let η : ℝ := 1 / (4 * (M_G + M_H + 1) * M_num); have hη_pos : 0 < η := by positivity
  let equivK := Fintype.equivFin κ; let k_len := Fintype.card κ
  let F_trunc : Fin (n₀ + k_len) → P₁ := Fin.append c₁ fun i ↦ H₁ (equivK.symm i)
  have ⟨S, hS⟩ : ∃ S : Finset (Fin g → ℤ), ∀ i ∈ (Finset.univ : Finset (Fin (n₀ + k_len))),
      ‖F_trunc i - laurentTrunc S (F_trunc i) (PolyannulusRadii.unit g)‖ < η :=
    (Finset.univ : Finset (Fin (n₀ + k_len))).induction_on ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
      fun x _ _ ⟨S₁, hS₁⟩ ↦ let ⟨S₂, hS₂⟩ := exists_finset_norm_sub_laurentTrunc_lt (F_trunc x) hη_pos
        ⟨S₁ ∪ S₂, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ (norm_sub_laurentTrunc_mono Finset.subset_union_right _).trans_lt hS₂)
          (fun h ↦ (norm_sub_laurentTrunc_mono Finset.subset_union_left _).trans_lt (hS₁ i h))⟩
  let c_tilde (t : Fin n₀) : R₀ := laurentTrunc S (c₁ t) r₀; let H_tilde (j : κ) : R₀ := laurentTrunc S (H₁ j) r₀
  let G_tilde (j : κ) : R₀ := ∑ t : Fin n₀, c_tilde t * num t j; let u₀ : R₀ := ∑ j : κ, H_tilde j * G_tilde j
  have hc_err (t : Fin n₀) : ‖c₁ t - res (c_tilde t)‖ < η := by simpa [F_trunc, res, c_tilde, restrict_laurentTrunc] using hS (Fin.castAdd k_len t) (Finset.mem_univ _)
  have hH_err (j : κ) : ‖H₁ j - res (H_tilde j)‖ < η := by simpa [F_trunc, res, H_tilde, restrict_laurentTrunc] using hS (Fin.natAdd n₀ (equivK j)) (Finset.mem_univ _)
  have hG_err (j : κ) : ‖res (G_tilde j) - G₁ j‖ < η * M_num := by
    have hdiff : res (G_tilde j) - G₁ j = ∑ t : Fin n₀, (res (c_tilde t) - c₁ t) * res (num t j) := by rw [hG₁_lin j]; simp only [G_tilde, map_sum, map_mul, sub_mul, Finset.sum_sub_distrib]
    rw [hdiff]; refine norm_finset_sum_lt' Finset.univ _ (by positivity) fun t _ ↦ ?_
    have hnorm_lt : ‖res (num t j)‖ < M_num := ((Finset.single_le_sum (f := fun j' ↦ ‖res (num t j')‖) (fun j' _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun t' ↦ ∑ j' : κ, ‖res (num t' j')‖) (fun t' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ t))).trans_lt
      (lt_add_of_pos_left (∑ t' : Fin n₀, ∑ j' : κ, ‖res (num t' j')‖) one_pos)
    exact (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact (hc_err t).le) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hnorm_lt hη_pos))
  have hu₀_err : ‖res (1 - u₀)‖ < 1 / 2 := by
    have hdiff : res (1 - u₀) = ∑ j : κ, ((H₁ j - res (H_tilde j)) * G₁ j + res (H_tilde j) * (G₁ j - res (G_tilde j))) := by
      calc res (1 - u₀) = (∑ j : κ, H₁ j * G₁ j) - ∑ j : κ, res (H_tilde j) * res (G_tilde j) := by
            simp only [u₀, map_sub, map_one, map_sum, map_mul]; rw [← hH₁_sum]
        _ = _ := by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff]; refine norm_finset_sum_lt' Finset.univ _ (by norm_num) fun j _ ↦ ?_
    have hG_lt : ‖G₁ j‖ < M_G := (Finset.single_le_sum (f := fun j' ↦ ‖G₁ j'‖) (fun j' _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans_lt (lt_add_of_pos_left (∑ j' : κ, ‖G₁ j'‖) one_pos)
    have hH_le : ‖res (H_tilde j)‖ ≤ M_H := by
      rw [show res (H_tilde j) = H₁ j + -(H₁ j - res (H_tilde j)) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((Finset.single_le_sum (f := fun j' ↦ ‖H₁ j'‖) (fun j' _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one))
        (by rw [norm_neg]; exact (hH_err j).le.trans (hη_b.1.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun j' _ ↦ norm_nonneg (H₁ j'))))))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      ((norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right (hH_err j).le (norm_nonneg _)).trans_lt ((mul_lt_mul_of_pos_left hG_lt hη_pos).trans hη_b.2.1)))
      ((norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hH_le (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left (by rw [norm_sub_rev]; exact hG_err j) (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg fun j' _ ↦ norm_nonneg (H₁ j'))))).trans hη_b.2.2))))
  obtain ⟨δ, hδ, hδ_lt⟩ := exists_delta_norm_restrict_lt (K := K) hr₀ (1 - u₀) hu₀_err
  refine ⟨δ, hδ, fun r hr_u hr_le hr_δ ↦ ?_⟩
  let f_r := (Polyannulus.restrict (K := K) hr_le).toRingHom; let G : κ → Polyannulus K g r := fun j ↦ ∑ t : Fin n₀, f_r (c_tilde t) * f_r (num t j)
  have hspanG : Ideal.span (Set.range G) = ⊤ := by
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (by simpa [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one (by simpa [f_r, map_sub, map_one] using (hδ_lt r hr_u hr_le hr_δ).trans (by norm_num)))
    rw [sub_sub_cancel]; change f_r u₀ ∈ _
    rw [show f_r u₀ = ∑ j : κ, f_r (H_tilde j) * G j by simp only [u₀, G, G_tilde, map_sum, map_mul]]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  refine ⟨G, hspanG, fun B _ ψ ↦ ?_⟩
  have hG_eq : (fun j : κ ↦ ψ (G j)) = fun j : κ ↦ ∑ t : Fin n₀, ψ (f_r (c_tilde t)) * (ψ.comp f_r) (num t j) :=
    funext fun j ↦ by simp only [G, map_sum, map_mul]; rfl
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hG_eq]
  exact isHomogeneousCoords_of_num_linearComb hL a ha_span idx num hLands hnum_rel (ψ.comp f_r) (fun t ↦ ψ (f_r (c_tilde t)))
    (by have hsub := Ideal.map_span ψ (Set.range G); rw [hspanG, Ideal.map_top, ← Set.range_comp] at hsub; rw [← hG_eq]; exact hsub.symm)

end Lib.AlgebraicGeometry.Degeneration
