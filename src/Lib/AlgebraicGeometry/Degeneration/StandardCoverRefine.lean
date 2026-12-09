module

public import Lib.AlgebraicGeometry.Degeneration.DVRNormedField
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Normed.Group.Quotient
import TauCeti.Analysis.Normed.Ring.Quotient.Basic

/-!
# Two-Step Standard Rational Cover Refinement on the Unit Poly-Torus

Refines a standard rational cover `{U t}_{t ∈ T}` of `Polyannulus (DVRFrac V E) g (unit g)`
(with `‖t‖ ≤ 1` and `∀ x, ∃ t ∈ T, |t(x)| = 1`) together with local unit-ideal families
`f t : Fin (k t) → (U t).sections` into a finer standard rational cover `{V s}_{s ∈ S}` on
which each `V s ≤ U (t_of s)` and `restrict (f (t_of s) (m_of s))` is a unit:
* `standardRational`, `mem_standardRational`
* `exists_laurent_approx_on_U`
* `exists_standardCover_refinement_unitPoly`
-/

@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.MvPowerSeries
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section Helpers

/-- Standard rational subdomain `{x ∈ Sp A | |t(x)| ≠ 0, ∀ t' ∈ T, |t'(x)| ≤ |t(x)|}`
for `t ∈ T`, constructed via `AffinoidSubdomain.rational`. -/
def standardRational {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type*} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) {T : Finset A} (hspan : Ideal.span (T : Set A) = ⊤)
    (t : T) : AffinoidSubdomain K A :=
  AffinoidSubdomain.rational hA (g := t.1) (f := fun i : Fin T.card ↦ (T.equivFin.symm i).1)
    (by
      have hrange : Set.range (fun i : Fin T.card ↦ (T.equivFin.symm i).1) = (T : Set A) := by
        ext a; exact ⟨by rintro ⟨i, rfl⟩; exact (T.equivFin.symm i).2,
          fun ha ↦ ⟨T.equivFin ⟨a, ha⟩, by simp⟩⟩
      rw [hrange, Set.insert_eq_of_mem t.2, hspan])

@[simp]
theorem mem_standardRational {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {A : Type*} [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) {T : Finset A} (hspan : Ideal.span (T : Set A) = ⊤)
    (t : T) (x : MaximalSpectrum A) :
    x ∈ standardRational hA hspan t ↔
      pointNorm K x t.1 ≠ 0 ∧ ∀ t' ∈ T, pointNorm K x t' ≤ pointNorm K x t.1 := by
  rw [standardRational, ← SetLike.mem_coe, AffinoidSubdomain.coe_rational, mem_rationalDomain]
  exact and_congr_right fun _ ↦
    ⟨fun h t' ht' ↦ by simpa using h (T.equivFin ⟨t', ht'⟩), fun h i ↦ h _ (T.equivFin.symm i).2⟩

private lemma exists_pointNorm_le_finset_sum {K A : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CommRing A] [Algebra K A]
    (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A)
    {I : Type*} (s : Finset I) (hs : s.Nonempty) (g : I → A) :
    ∃ a ∈ s, pointNorm K x (∑ i ∈ s, g i) ≤ pointNorm K x (g a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hbt, hble⟩ := ih ht
      rcases le_total (pointNorm K x (g a)) (pointNorm K x (∑ i ∈ t, g i)) with h | h
      · exact ⟨b, Finset.mem_insert_of_mem hbt, by
          rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans ((max_eq_right h).le.trans hble)⟩
      · exact ⟨a, Finset.mem_insert_self a t, by
          rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans (max_le le_rfl h)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]; exact ⟨a, Finset.mem_singleton_self a, by simp⟩

private lemma pointNorm_ge_of_sub_lt {K B : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CommRing B] [Algebra K B]
    (hB : IsAffinoidAlgebra K B) (y : MaximalSpectrum B) {u v : B} {r : ℝ}
    (hu : r ≤ pointNorm K y u) (hdiff : pointNorm K y (u - v) < r) :
    r ≤ pointNorm K y v := by
  have htri : pointNorm K y u ≤ max (pointNorm K y v) (pointNorm K y (u - v)) := by
    simpa [add_sub_cancel] using hB.pointNorm_add_le y v (u - v)
  exact (le_max_iff.mp (hu.trans htri)).resolve_right (not_le_of_gt hdiff)

end Helpers

section LaurentApprox

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]

/-- On a Laurent subdomain `{x | 1 ≤ |t(x)|}`, the image of `t` in `U.sections` is a unit. -/
lemma isUnit_toSections_of_laurent (hA : IsAffinoidAlgebra K A) {t : A} (U : AffinoidSubdomain K A)
    (hU : (U : Set (MaximalSpectrum A)) =
      laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t)) :
    IsUnit (U.toSections t) := by
  have := (hA.isRestricted_subring (τ := Fin 1)).isClosed_ideal
    (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t))
  let heSub : IsAffinoidSubdomainMap U.toSections
      (laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t)) :=
    hU ▸ U.isAffinoidSubdomainMap
  let e := heSub.algEquiv (LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ t))
  have hu : IsUnit (e (U.toSections t)) := by
    change IsUnit (heSub.algEquiv _ (U.toSections t))
    rw [IsAffinoidSubdomainMap.algEquiv_apply]
    exact LaurentFraction.isUnit_algebraMap 0
  simpa using hu.map e.symm.toMonoidHom

/-- Every section on the Laurent subdomain `{x | 1 ≤ |t(x)|}` is approximated uniformly on
classical points by `b * t⁻¹ ^ N` for some `b : A` and `N : ℕ`. -/
theorem exists_laurent_approx_on_U (hA : IsAffinoidAlgebra K A) {t : A} (U : AffinoidSubdomain K A)
    (hU : (U : Set (MaximalSpectrum A)) =
      laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t))
    (z : U.sections) {ε : ℝ} (hε : 0 < ε) :
    ∃ (b : A) (N : ℕ),
      ∀ y : MaximalSpectrum U.sections,
        pointNorm K y (z - U.toSections b * (Ring.inverse (U.toSections t)) ^ N) < ε := by
  classical
  have := (hA.isRestricted_subring (τ := Fin 1)).isClosed_ideal
    (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t))
  let L := LaurentFraction (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t)
  have hL : IsAffinoidAlgebra K L := LaurentFraction.isAffinoidAlgebra hA _ _
  let heSub : IsAffinoidSubdomainMap U.toSections
      (laurentDomain K (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t)) :=
    hU ▸ U.isAffinoidSubdomainMap
  let e : U.sections ≃ₐ[K] L :=
    heSub.algEquiv (LaurentFraction.isAffinoidSubdomainMap hA (f := Fin.elim0) (g := fun _ : Fin 1 ↦ t))
  let qmk : _root_.MvPowerSeries.IsRestricted.subring (R := A) (fun _ : Fin 1 ↦ 1) →ₐ[K] L :=
    Ideal.Quotient.mkₐ K _
  obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (e z)
  obtain ⟨n, hn⟩ := ((TauCeti.MvPowerSeries.tendsto_truncTotal_atTop F).eventually
    (Metric.ball_mem_nhds F hε)).exists
  let p : MvPolynomial (Fin 1) A := _root_.MvPowerSeries.truncTotal n (F : _root_.MvPowerSeries (Fin 1) A)
  let N : ℕ := p.totalDegree
  let b : A := ∑ d ∈ p.support, p.coeff d * t ^ (N - d 0)
  refine ⟨b, N, fun y ↦ ?_⟩
  let y' : MaximalSpectrum L := U.isAffinoidAlgebra.maximalSpectrumComap e.symm.toAlgHom y
  have he_to (a : A) : e (U.toSections a) = algebraMap A L a := heSub.algEquiv_apply _ a
  have hy_eq : pointNorm K y (z - U.toSections b * (Ring.inverse (U.toSections t)) ^ N) =
      pointNorm K y' (e z - algebraMap A L b * (Ring.inverse (algebraMap A L t)) ^ N) := by
    rw [U.isAffinoidAlgebra.pointNorm_maximalSpectrumComap e.symm.toAlgHom y]
    congr 1
    have huU := isUnit_toSections_of_laurent hA U hU
    have hb_eq : e.symm (algebraMap A L b) = U.toSections b := by rw [← he_to b, e.symm_apply_apply]
    have hinv : e.symm (Ring.inverse (algebraMap A L t)) = Ring.inverse (U.toSections t) := by
      rw [← he_to t]; change e.symm (Ring.inverse (e.toRingEquiv.toRingHom (U.toSections t))) = _
      rw [← huU.map_ringInverse e.toRingEquiv.toRingHom]; exact e.symm_apply_apply _
    simp [map_sub, map_mul, map_pow, hb_eq, hinv]
  have hp_qmk : qmk (polynomialToRestricted (fun _ : Fin 1 ↦ 1) p) =
      algebraMap A L b * (Ring.inverse (algebraMap A L t)) ^ N := by
    have hp_sum : p = ∑ d ∈ p.support, MvPolynomial.C (p.coeff d) * MvPolynomial.X 0 ^ (d 0) := by
      conv_lhs => rw [p.as_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [show d = Finsupp.single 0 (d 0) from Finsupp.ext fun i ↦ by fin_cases i; simp,
        MvPolynomial.monomial_eq]; simp
    have hX0 : qmk (polynomialToRestricted (fun _ : Fin 1 ↦ 1) (MvPolynomial.X 0)) =
        Ring.inverse (algebraMap A L t) := by
      rw [polynomialToRestricted_X]
      exact LaurentFraction.mk_X_natAdd (f := Fin.elim0) (g := fun _ : Fin 1 ↦ t) 0
    have hC (c : A) : qmk (polynomialToRestricted (fun _ : Fin 1 ↦ 1) (MvPolynomial.C c)) =
        algebraMap A L c := by
      rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
      change Ideal.Quotient.mk _ (algebraMap A _ c) = algebraMap A L c
      rw [Ideal.Quotient.mk_algebraMap]
    conv_lhs => rw [hp_sum, map_sum, map_sum]
    simp only [map_mul, map_pow, hC, hX0]; dsimp only [b]; rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdN : d 0 ≤ N := by
      have hdeg := MvPolynomial.le_totalDegree (s := d) hd
      rwa [show d = Finsupp.single 0 (d 0) from Finsupp.ext fun i ↦ by fin_cases i; simp,
        Finsupp.sum_single_index rfl] at hdeg
    rw [map_mul, map_pow, mul_assoc]; congr 1
    rw [show (Ring.inverse (algebraMap A L t)) ^ N =
        (Ring.inverse (algebraMap A L t)) ^ (N - d 0) * (Ring.inverse (algebraMap A L t)) ^ (d 0) by
      rw [← pow_add, Nat.sub_add_cancel hdN], ← mul_assoc, ← mul_pow,
      LaurentFraction.algebraMap_mul_inverse_algebraMap 0, one_pow, one_mul]
  have hsub : Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → A) (fun _ : Fin 1 ↦ t))
      (F - polynomialToRestricted (fun _ : Fin 1 ↦ 1) p) =
      Ideal.Quotient.mk _ F - qmk (polynomialToRestricted (fun _ : Fin 1 ↦ 1) p) := by
    rw [map_sub]; rfl
  rw [hy_eq, ← hp_qmk, ← hF, ← hsub]
  exact (hL.pointNorm_le_norm y' _).trans_lt ((Ideal.Quotient.norm_mk_le_norm _ _).trans_lt
    (by simpa [dist_eq_norm, norm_sub_rev] using hn))

end LaurentApprox

section Refinement

private lemma exists_dvrFrac_unit_norm_lt {V E : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E] {η : ℝ} (hη : 0 < η) :
    ∃ a : (DVRFrac V E)ˣ, ‖(a : DVRFrac V E)‖ < η := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hπ_norm : ‖algebraMap V (DVRFrac V E) ϖ‖ = (1 / 2 : ℝ) := norm_uniformizer_eq hϖ
  have hπ_ne : algebraMap V (DVRFrac V E) ϖ ≠ 0 := by rw [← norm_ne_zero_iff, hπ_norm]; norm_num
  obtain ⟨r, hr⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).eventually (gt_mem_nhds hη)).exists
  exact ⟨Units.mk0 _ hπ_ne ^ r, by simpa [norm_pow, hπ_norm] using hr⟩

/-- **Two-stage standard rational cover refinement on the unit poly-torus.**
Given a standard rational cover `{U t}_{t ∈ T}` of `Polyannulus (DVRFrac V E) g (unit g)` with
`‖t‖ ≤ 1` and `∀ x, ∃ t ∈ T, |t(x)| = 1`, and finite unit-ideal generating families
`f t : Fin (k t) → (U t).sections`, there is a standard rational refinement `{V s}_{s ∈ S}`
such that `V s ≤ U (t_of s)` and `restrict (f (t_of s) (m_of s))` is a unit on `V s`. -/
theorem exists_standardCover_refinement_unitPoly
    {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V]
    [Field E] [Algebra V E] [IsFractionRing V E]
    {g : ℕ}
    {T : Finset (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))}
    (hT : T.Nonempty)
    (hspan : Ideal.span (T : Set (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) = ⊤)
    (hnorm_le : ∀ t ∈ T, ‖t‖ ≤ 1)
    (hmax_one : ∀ x : MaximalSpectrum (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)),
      ∃ t ∈ T, pointNorm (DVRFrac V E) x t = 1)
    (U : T → AffinoidSubdomain (DVRFrac V E) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)))
    (hU : ∀ t x, x ∈ U t ↔
      pointNorm (DVRFrac V E) x t.1 ≠ 0 ∧
        ∀ t' ∈ T, pointNorm (DVRFrac V E) x t' ≤ pointNorm (DVRFrac V E) x t.1)
    {k : T → ℕ} (hk : ∀ t : T, 0 < k t)
    (f : ∀ t : T, Fin (k t) → (U t).sections)
    (hf_span : ∀ t : T, Ideal.span (Set.range (f t)) = ⊤) :
    ∃ (S : Finset (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)))
      (_ : S.Nonempty)
      (hS_span : Ideal.span (S : Set (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) = ⊤)
      (t_of : S → T) (m_of : ∀ s : S, Fin (k (t_of s))),
      let V := standardRational
        (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)) hS_span
      ∃ hV_le : ∀ s : S, V s ≤ U (t_of s),
        ∀ s : S, IsUnit (AffinoidSubdomain.restrict (hV_le s) (f (t_of s) (m_of s))) := by
  classical
  let K := DVRFrac V E; let P := Polyannulus K g (PolyannulusRadii.unit g)
  have hA : IsAffinoidAlgebra K P := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)
  have hU_laurent (t : T) : (U t : Set (MaximalSpectrum P)) =
      laurentDomain K (Fin.elim0 : Fin 0 → P) (fun _ : Fin 1 ↦ t.1) := by
    ext x; simp only [SetLike.mem_coe, hU t x, mem_laurentDomain, Fin.forall_fin_one]
    exact ⟨fun ⟨_, hle⟩ ↦ let ⟨t', ht', ht'1⟩ := hmax_one x; ⟨fun i ↦ i.elim0, ht'1.symm.le.trans (hle t' ht')⟩,
      fun ⟨_, hge⟩ ↦ ⟨(zero_lt_one.trans_le hge).ne', fun t' ht' ↦
        ((hA.pointNorm_le_norm x t').trans (hnorm_le t' ht')).trans hge⟩⟩
  have hU_eq_one (t : T) (x : MaximalSpectrum P) (hx : x ∈ U t) : pointNorm K x t.1 = 1 :=
    le_antisymm ((hA.pointNorm_le_norm x t.1).trans (hnorm_le t.1 t.2))
      (by have hx' : x ∈ laurentDomain K Fin.elim0 (fun _ : Fin 1 ↦ t.1) := hU_laurent t ▸ hx
          rw [mem_laurentDomain] at hx'; exact hx'.2 0)
  choose c hc_sum using fun t : T ↦ Ideal.mem_span_range_iff_exists_fun.mp (hf_span t ▸ Submodule.mem_top)
  let M (t : T) : ℝ := 1 + ∑ m : Fin (k t), supSeminorm K (c t m)
  have hM_pos (t : T) : 0 < M t :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (Finset.sum_nonneg fun m _ ↦ supSeminorm_nonneg (c t m)))
  let η (t : T) : ℝ := 1 / (2 * M t); let δ (t : T) : ℝ := 1 / (4 * M t)
  have hη_pos (t : T) : 0 < η t := div_pos one_pos (mul_pos two_pos (hM_pos t))
  have hδ_pos (t : T) : 0 < δ t := div_pos one_pos (mul_pos (by norm_num) (hM_pos t))
  have hδ_lt_η (t : T) : δ t < η t := div_lt_div_of_pos_left one_pos (mul_pos two_pos (hM_pos t)) (by linarith [hM_pos t])
  have hη_lt_invM (t : T) : η t < 1 / M t := div_lt_div_of_pos_left one_pos (hM_pos t) (by linarith [hM_pos t])
  choose b₀ N₀ hb₀ using fun t : T ↦ fun m : Fin (k t) ↦
    exists_laurent_approx_on_U hA (U t) (hU_laurent t) (f t m) (hδ_pos t)
  let N (t : T) : ℕ := Finset.univ.sup (N₀ t)
  let b (t : T) (m : Fin (k t)) : P := b₀ t m * t.1 ^ (N t - N₀ t m)
  have hb_approx (t : T) (m : Fin (k t)) (y : MaximalSpectrum (U t).sections) :
      pointNorm K y (f t m - (U t).toSections (b t m) * (Ring.inverse ((U t).toSections t.1)) ^ N t) < δ t := by
    have hu := isUnit_toSections_of_laurent hA (U t) (hU_laurent t)
    have hsplit : (Ring.inverse ((U t).toSections t.1)) ^ N t =
        (Ring.inverse ((U t).toSections t.1)) ^ (N t - N₀ t m) * (Ring.inverse ((U t).toSections t.1)) ^ N₀ t m := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ m))]
    rw [show (U t).toSections (b t m) * (Ring.inverse ((U t).toSections t.1)) ^ N t =
        (U t).toSections (b₀ t m) * (Ring.inverse ((U t).toSections t.1)) ^ N₀ t m by
      dsimp [b]; rw [map_mul, mul_assoc, map_pow, hsplit,
        ← mul_assoc ((U t).toSections t.1 ^ (N t - N₀ t m)), ← mul_pow,
        Ring.mul_inverse_cancel _ hu, one_pow, one_mul]]
    exact hb₀ t m y
  have hy_uinv (t : T) (y : MaximalSpectrum (U t).sections) :
      pointNorm K y (Ring.inverse ((U t).toSections t.1)) = 1 := by
    have hu := isUnit_toSections_of_laurent hA (U t) (hU_laurent t)
    have hmem := (U t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩
    rw [(U t).isAffinoidAlgebra.pointNorm_inverse y hu,
      ← (U t).isAffinoidAlgebra.pointNorm_maximalSpectrumComap (U t).toSections y t.1, hU_eq_one t _ hmem, inv_one]
  have hb_mul_norm (t : T) (y : MaximalSpectrum (U t).sections) (m : Fin (k t)) :
      pointNorm K y ((U t).toSections (b t m) * (Ring.inverse ((U t).toSections t.1)) ^ N t) =
        pointNorm K y ((U t).toSections (b t m)) := by
    rw [(U t).isAffinoidAlgebra.pointNorm_mul, MaximalSpectrum.pointNorm_pow, hy_uinv t y, one_pow, mul_one]
  have hb_exists (t : T) (y : MaximalSpectrum (U t).sections) :
      ∃ m : Fin (k t), η t ≤ pointNorm K y ((U t).toSections (b t m)) := by
    obtain ⟨m, _, hm⟩ := exists_pointNorm_le_finset_sum (U t).isAffinoidAlgebra y Finset.univ
      ⟨⟨0, hk t⟩, Finset.mem_univ _⟩ (fun m ↦ c t m * f t m)
    rw [hc_sum t, pointNorm_one, (U t).isAffinoidAlgebra.pointNorm_mul] at hm
    have hc_le : pointNorm K y (c t m) ≤ M t := ((U t).isAffinoidAlgebra.pointNorm_le_supSeminorm y (c t m)).trans
      ((Finset.single_le_sum (fun m' _ ↦ supSeminorm_nonneg (c t m')) (Finset.mem_univ m)).trans
        (le_add_of_nonneg_left zero_le_one))
    have hf_ge : 1 / M t ≤ pointNorm K y (f t m) := by
      rw [one_div, inv_le_iff_one_le_mul₀ (hM_pos t), mul_comm]
      exact hm.trans (mul_le_mul_of_nonneg_right hc_le (pointNorm_nonneg _))
    exact ⟨m, (hη_lt_invM t).le.trans ((hb_mul_norm t y m) ▸
      pointNorm_ge_of_sub_lt (U t).isAffinoidAlgebra y hf_ge ((hb_approx t m y).trans ((hδ_lt_η t).trans (hη_lt_invM t))))⟩
  have hf_of_hb (t : T) (y : MaximalSpectrum (U t).sections) (m : Fin (k t))
      (hm : η t ≤ pointNorm K y ((U t).toSections (b t m))) : η t ≤ pointNorm K y (f t m) := by
    have hdiff : pointNorm K y ((U t).toSections (b t m) * (Ring.inverse ((U t).toSections t.1)) ^ N t - f t m) < η t := by
      rw [← MaximalSpectrum.pointNorm_neg, neg_sub]; exact (hb_approx t m y).trans (hδ_lt_η t)
    exact pointNorm_ge_of_sub_lt (U t).isAffinoidAlgebra y (by rwa [hb_mul_norm t y m]) hdiff
  choose a ha_lt using fun t : T ↦ exists_dvrFrac_unit_norm_lt (V := V) (E := E) (hη_pos t)
  let gen (t : T) : Option (Fin (k t)) → P | some m => b t m | none => algebraMap K P (a t : K)
  let elem (p : Σ _ : T, (∀ t' : T, Option (Fin (k t')))) : P := p.1.1 * ∏ t' : T, gen t' (p.2 t')
  let S : Finset P := Finset.univ.image elem
  have hS_ne : S.Nonempty := ⟨elem ⟨⟨hT.choose, hT.choose_spec⟩, fun _ ↦ none⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hS_span : Ideal.span (S : Set P) = ⊤ := by
    let u₀ : Kˣ := ∏ t' : T, a t'
    refine eq_top_iff.mpr (hspan.symm.le.trans (Ideal.span_le.mpr fun t ht ↦ ?_))
    have hmem : t * algebraMap K P (u₀ : K) ∈ S :=
      Finset.mem_image.mpr ⟨⟨⟨t, ht⟩, fun _ ↦ none⟩, Finset.mem_univ _, by simp [elem, gen, u₀, map_prod]⟩
    have hmul := Ideal.mul_mem_left (Ideal.span (S : Set P)) (algebraMap K P (u₀⁻¹ : Kˣ)) (Ideal.subset_span hmem)
    rwa [mul_left_comm, ← map_mul, Units.inv_mul, map_one, mul_one] at hmul
  let rep (s : S) := (Finset.mem_image.mp s.2).choose
  have hrep (s : S) : elem (rep s) = s.1 := (Finset.mem_image.mp s.2).choose_spec.2
  let t_of (s : S) : T := (rep s).1
  let m_of (s : S) : Fin (k (t_of s)) := match (rep s).2 (t_of s) with | some m => m | none => ⟨0, hk (t_of s)⟩
  let V := standardRational hA hS_span
  have hV_le : ∀ s : S, V s ≤ U (t_of s) := fun s x hx ↦ by
    rw [mem_standardRational] at hx; rw [hU (t_of s) x]
    have hs_eq : s.1 = (t_of s).1 * ∏ t' : T, gen t' ((rep s).2 t') := (hrep s).symm
    have hprod_pos : 0 < pointNorm K x (∏ t' : T, gen t' ((rep s).2 t')) :=
      (pointNorm_nonneg _).lt_of_ne' fun h0 ↦ hx.1 (by rw [hs_eq, hA.pointNorm_mul, h0, mul_zero])
    refine ⟨fun h0 ↦ hx.1 (by rw [hs_eq, hA.pointNorm_mul, h0, zero_mul]), fun t' ht' ↦ ?_⟩
    have hle := hx.2 (elem ⟨⟨t', ht'⟩, (rep s).2⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hs_eq, hA.pointNorm_mul, hA.pointNorm_mul] at hle
    exact le_of_mul_le_mul_right hle hprod_pos
  refine ⟨S, hS_ne, hS_span, t_of, m_of, hV_le, fun s ↦
    (V s).isAffinoidAlgebra.isUnit_iff_forall_pointNorm_ne_zero.mpr fun y ↦ ?_⟩
  let t := t_of s; let β := (rep s).2
  let y_U := (V s).isAffinoidAlgebra.maximalSpectrumComap (AffinoidSubdomain.restrict (hV_le s)) y
  let x := (U t).isAffinoidAlgebra.maximalSpectrumComap (U t).toSections y_U
  have hx_mem : x ∈ V s := by
    have hx_eq : x = (V s).isAffinoidAlgebra.maximalSpectrumComap (V s).toSections y :=
      MaximalSpectrum.ext <| SetLike.ext fun a ↦ by
        simp only [x, y_U, IsAffinoidAlgebra.maximalSpectrumComap_asIdeal, Ideal.mem_comap]
        rw [show (U t).toSections a = (U (t_of s)).toSections a from rfl,
          AffinoidSubdomain.restrict_toSections]
    exact hx_eq ▸ (V s).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩
  rw [mem_standardRational] at hx_mem
  have hs_eq : s.1 = t.1 * ∏ r : T, gen r (β r) := (hrep s).symm
  have hrest_pos : 0 < pointNorm K x (t.1 * ∏ r ∈ Finset.univ.erase t, gen r (β r)) := by
    have hsplit : s.1 = (t.1 * ∏ r ∈ Finset.univ.erase t, gen r (β r)) * gen t (β t) := by
      rw [hs_eq, ← Finset.mul_prod_erase Finset.univ (fun r ↦ gen r (β r)) (Finset.mem_univ t)]; ring
    by_contra! h0_le; apply hx_mem.1
    rw [hsplit, hA.pointNorm_mul, le_antisymm h0_le (pointNorm_nonneg _), zero_mul]
  have hgen_le (opt : Option (Fin (k t))) : pointNorm K x (gen t opt) ≤ pointNorm K x (gen t (β t)) := by
    let β' : ∀ r : T, Option (Fin (k r)) := Function.update β t opt
    have hle : pointNorm K x (t.1 * ∏ r : T, gen r (β' r)) ≤ pointNorm K x s.1 :=
      hx_mem.2 _ (Finset.mem_image_of_mem elem (Finset.mem_univ ⟨t, β'⟩))
    have hprod' : ∏ r : T, gen r (β' r) = gen t opt * ∏ r ∈ Finset.univ.erase t, gen r (β r) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun r ↦ gen r (β' r)) (Finset.mem_univ t)]
      exact congrArg₂ (· * ·) (by simp [β']) (Finset.prod_congr rfl fun r hr ↦ by
        simp [β', Function.update_of_ne (Finset.ne_of_mem_erase hr)])
    have hprod : ∏ r : T, gen r (β r) = gen t (β t) * ∏ r ∈ Finset.univ.erase t, gen r (β r) :=
      (Finset.mul_prod_erase Finset.univ (fun r ↦ gen r (β r)) (Finset.mem_univ t)).symm
    have h1 : t.1 * (gen t opt * ∏ r ∈ Finset.univ.erase t, gen r (β r)) =
        (t.1 * ∏ r ∈ Finset.univ.erase t, gen r (β r)) * gen t opt := by ring
    have h2 : t.1 * (gen t (β t) * ∏ r ∈ Finset.univ.erase t, gen r (β r)) =
        (t.1 * ∏ r ∈ Finset.univ.erase t, gen r (β r)) * gen t (β t) := by ring
    rw [hs_eq, hprod', hprod, h1, h2, hA.pointNorm_mul x _ (gen t opt), hA.pointNorm_mul x _ (gen t (β t))] at hle
    exact le_of_mul_le_mul_left hle hrest_pos
  obtain ⟨m', hm'⟩ := hb_exists t y_U
  have hm'_x : η t ≤ pointNorm K x (gen t (some m')) := by
    simpa [x, gen, (U t).isAffinoidAlgebra.pointNorm_maximalSpectrumComap] using hm'
  cases hβ : β t with
  | none =>
    have hlt : pointNorm K x (gen t (β t)) < η t := by
      rw [hβ]; dsimp [gen]; rw [pointNorm_algebraMap]; exact ha_lt t
    exact absurd (hm'_x.trans_lt ((hgen_le (some m')).trans_lt hlt)) (lt_irrefl _)
  | some m =>
    have hm_of : m_of s = m := by simp [m_of, t, β, hβ]
    have hbm_yU : η t ≤ pointNorm K y_U ((U t).toSections (b t m)) := by
      have h1 : η t ≤ pointNorm K x (b t m) :=
        hm'_x.trans ((hgen_le (some m')).trans_eq (by simp [gen, hβ]))
      simpa [x, (U t).isAffinoidAlgebra.pointNorm_maximalSpectrumComap] using h1
    rw [hm_of, ← (V s).isAffinoidAlgebra.pointNorm_maximalSpectrumComap (AffinoidSubdomain.restrict (hV_le s)) y]
    exact ((hη_pos t).trans_le (hf_of_hb t y_U m hbm_yU)).ne'

end Refinement

end Lib.AlgebraicGeometry.Degeneration
