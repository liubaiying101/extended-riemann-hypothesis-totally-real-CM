module

public import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
public import Lib.AlgebraicGeometry.Degeneration.BLExtendCharts
public import Lib.AlgebraicGeometry.Degeneration.PadicTorusExp
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusOps
public import Lib.AlgebraicGeometry.Degeneration.ProjectiveMorphGlue
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseCech
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseGlue
public import Lib.General.Geometry.ProjectiveSpace
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# 1D Swiss-Cheese Approximation, Sup-Norm Principle, and Projective Gluing

* `exists_laurentTrunc_swissOuter`: exact Laurent-polynomial truncation for `swissP` and `swissPj`.
* `norm_le_of_swissCheese_norm_le`: maximum-modulus norm bound on `Polyannulus K 1 (unit 1)`.
* `exists_swissCheese_proj_glue`: projective gluing of 1D Swiss-cheese morphisms to `Polyannulus K 1 r`.
* `eq_of_swissCheese_restrict_eq`: uniqueness of morphisms from `Spec (Polyannulus K 1 r)` via separatedness.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Limits TauCeti TauCeti.Huber Filter
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section TruncAndNorm

private lemma coeff_sum_polyannulus {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {g : ℕ} {r : PolyannulusRadii g} {ι : Type*} (s : Finset ι)
    (f : ι → Polyannulus K g r) (m : Fin g → ℤ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polyannulus.zero_coeff]
  | insert a t ha ih => simp [Finset.sum_insert ha, Polyannulus.add_coeff, ih]

private lemma swissX_pow {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (r : PolyannulusRadii 1) (k : ℕ) :
    swissX (K := K) r ^ k = Polyannulus.monomial r (fun _ ↦ (k : ℤ)) (1 : K) := by
  induction k with
  | zero => rw [pow_zero]; exact (Polyannulus.monomial_zero_one r).symm
  | succ k ih =>
    rw [pow_succ, ih, swissX, Polyannulus.monomial_mul, mul_one,
      show (fun _ : Fin 1 ↦ (k : ℤ)) + (fun _ ↦ 1) = fun _ ↦ ((k + 1 : ℕ) : ℤ) from
        funext fun _ ↦ by simp]

private lemma laurentTrunc_aeval_swissX {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {M : ℕ} (P : Polynomial K) (hdeg : P.natDegree ≤ M)
    (r : PolyannulusRadii 1) :
    laurentTrunc ((Finset.range (M + 1)).image fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ)))
      (Polynomial.aeval (swissX (K := K) (PolyannulusRadii.unit 1)) P) r =
        Polynomial.aeval (swissX r) P := by
  classical
  have hinj : Function.Injective (fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ))) :=
    fun a b h ↦ Nat.cast_injective (congrFun h 0)
  have haeval (r' : PolyannulusRadii 1) :
      Polynomial.aeval (swissX (K := K) r') P =
        ∑ k ∈ Finset.range (M + 1), Polyannulus.monomial r' (fun _ ↦ (k : ℤ)) (P.coeff k) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg)]
    simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, swissX_pow,
      Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, zero_add, mul_one]
  rw [laurentTrunc, Finset.sum_image (fun a _ b _ h ↦ hinj h), haeval r]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hcoeff : (Polynomial.aeval (swissX (K := K) (PolyannulusRadii.unit 1)) P).coeff
      (fun _ ↦ (k : ℤ)) = P.coeff k := by
    rw [haeval, coeff_sum_polyannulus]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ by
      rw [Polyannulus.monomial_coeff]
      exact ite_eq_right_iff.mpr fun h ↦ absurd (hinj h.symm) hj)
      (fun hnk ↦ (hnk hk).elim)]
    simp [Polyannulus.monomial_coeff]
  rw [hcoeff]

/-- Exact Laurent-polynomial truncation for `swissP` and `swissPj`. -/
theorem exists_laurentTrunc_swissOuter {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] (M : ℕ) (b : Fin M → K) (π_ε : Kˣ) :
    ∃ S₀ : Finset (Fin 1 → ℤ), ∀ r : PolyannulusRadii 1,
      laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r = swissP b r ∧
      ∀ l : Fin M, laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r =
        swissPj b π_ε r l := by
  classical
  refine ⟨(Finset.range (M + 1)).image (fun k : ℕ ↦ (fun _ : Fin 1 ↦ (k : ℤ))), fun r ↦ ?_⟩
  let P₀ : Polynomial K := ∏ l : Fin M, (Polynomial.X - Polynomial.C (b l))
  have hP₀_deg : P₀.natDegree ≤ M := (Polynomial.natDegree_prod_le _ _).trans <| by simp
  have hP₀_eval (r' : PolyannulusRadii 1) : Polynomial.aeval (swissX r') P₀ = swissP b r' := by
    simp [P₀, swissP, map_prod]
  refine ⟨by rw [← hP₀_eval, ← hP₀_eval, laurentTrunc_aeval_swissX P₀ hP₀_deg r], fun l ↦ ?_⟩
  let Pj : Polynomial K :=
    Polynomial.C (π_ε : K) * ∏ j ∈ Finset.univ.erase l, (Polynomial.X - Polynomial.C (b j))
  have hPj_deg : Pj.natDegree ≤ M :=
    (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans <| by simp
  have hPj_eval (r' : PolyannulusRadii 1) :
      Polynomial.aeval (swissX r') Pj = swissPj b π_ε r' l := by
    simp [Pj, swissPj, map_prod]
  rw [← hPj_eval, ← hPj_eval]
  exact laurentTrunc_aeval_swissX Pj hPj_deg r

/-- Maximum-modulus norm bound on `Polyannulus K 1 (unit 1)` from the Swiss-cheese cover. -/
theorem norm_le_of_swissCheese_norm_le {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {M : ℕ} (hM : 0 < M) {b : Fin M → K}
    (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (f : Polyannulus K 1 (PolyannulusRadii.unit 1)) {B : ℝ}
    (h0 : ‖algebraMap (Polyannulus K 1 (PolyannulusRadii.unit 1))
      (SwissOuter b π_ε (PolyannulusRadii.unit 1)) f‖ ≤ B)
    (hd : ∀ j : Fin M, ‖polyannulusToDisk hb_norm hπ (PolyannulusRadii.unit 1) le_rfl j f‖ ≤ B) :
    ‖f‖ ≤ B := by
  let r₁ := PolyannulusRadii.unit 1
  have hr₁_aff : IsAffinoidAlgebra K (Polyannulus K 1 r₁) :=
    isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have : IsClosed (rationalIdeal (swissP b r₁) (swissPj b π_ε r₁) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r₁) (fun _ : Fin M ↦ 1))) :=
    (hr₁_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have hO_map := isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε r₁ hr₁_aff
  have hO_aff := hO_map.isAffinoidAlgebra
  have hpt : ∀ x : MaximalSpectrum (Polyannulus K 1 r₁), pointNorm K x f ≤ B := fun x ↦ by
    by_cases hx : ∀ j : Fin M, ‖(π_ε : K)‖ ≤ pointNorm K x (swissX r₁ - algebraMap K _ (b j))
    · obtain ⟨y, hy⟩ := (hO_map.range_maximalSpectrumComap hr₁_aff).ge
        ((mem_swissSubdomain_none hM hb_sep π_ε r₁ hr₁_aff x).mpr hx)
      rw [← hy, hO_aff.pointNorm_maximalSpectrumComap]
      exact (hO_aff.pointNorm_le_norm y _).trans h0
    · obtain ⟨j, hj⟩ := not_forall.mp hx
      have hD_map := isAffinoidSubdomainMap_polyannulusToDisk hM hb_norm hb_sep hπ r₁ le_rfl hr₁_aff j
      obtain ⟨y, hy⟩ := (hD_map.range_maximalSpectrumComap hr₁_aff).ge
        ((mem_swissSubdomain_some hM hb_sep hπ r₁ hr₁_aff x j).mpr (le_of_not_ge hj))
      rw [← hy, isAffinoidAlgebra_tate.pointNorm_maximalSpectrumComap]
      exact (isAffinoidAlgebra_tate.pointNorm_le_norm y _).trans (hd j)
  by_contra! hlt
  have hB0 : 0 ≤ B := (norm_nonneg _).trans h0
  obtain ⟨m, hm⟩ := Polyannulus.exists_norm_coeff_mul_weight_eq_norm f
  have hunit : polyannulusWeight r₁.ρ r₁.R m = 1 := polyannulusWeight_one m
  rw [hunit, mul_one] at hm
  set c : K := f.coeff m
  have hcpos : 0 < ‖c‖ := by rw [hm]; exact hB0.trans_lt hlt
  let g : Polyannulus K 1 r₁ := c⁻¹ • f
  have hgn : ‖g‖ = 1 := by
    change ‖c⁻¹ • f‖ = 1
    rw [norm_smul, norm_inv, ← hm, inv_mul_cancel₀ hcpos.ne']
  have hgpt : ∀ x : MaximalSpectrum (Polyannulus K 1 r₁), pointNorm K x g < 1 := fun x ↦ by
    change pointNorm K x (c⁻¹ • f) < 1
    rw [MaximalSpectrum.pointNorm_smul, norm_inv]
    calc ‖c‖⁻¹ * pointNorm K x f ≤ ‖c‖⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hpt x) (inv_nonneg.mpr hcpos.le)
      _ < ‖c‖⁻¹ * ‖f‖ := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hcpos)
      _ = 1 := by rw [← hm, inv_mul_cancel₀ hcpos.ne']
  have hpow1 : ∀ n : ℕ, ‖g ^ n‖ = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      have hmul : ‖g ^ k * g‖ = ‖g ^ k‖ * ‖g‖ := Polyannulus.norm_mul_sphere (g ^ k) g
      rw [pow_succ, hmul, ih, hgn, mul_one]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hr₁_aff.isTopologicallyNilpotent_iff_forall_pointNorm_lt_one.mpr hgpt) 1 one_pos
  have hn := hN N le_rfl
  rw [dist_zero_right, hpow1 N] at hn
  exact lt_irrefl 1 hn

end TruncAndNorm

section ProjectiveGluing

private lemma isHomogeneousCoords_unit_mul {A : Scheme} {ι : Type} {L : New.LineBundle A ι}
    {B : CommRingCat} {t : Spec B ⟶ A} {v : ι → B} (hv : L.IsHomogeneousCoords t v)
    {u : B} (hu : IsUnit u) : L.IsHomogeneousCoords t (fun j ↦ u * v j) := by
  refine New.LineBundle.IsHomogeneousCoords.intro (fun j ↦ ?_) (fun j k hj ↦ ?_)
  · rw [hv.landsIn_iff_isUnit j]
    exact ⟨fun h ↦ hu.mul h, fun h ↦ (IsUnit.mul_iff.mp h).2⟩
  · have hvj : IsUnit (v j) := (IsUnit.mul_iff.mp hj).2
    refine (Ring.eq_mul_inverse_iff_mul_eq _ _ _ hj).mpr ?_
    calc L.transition j k B t * (u * v j) = u * (L.transition j k B t * v j) := by ring
      _ = u * v k := by rw [hv.transition_mul_eq hvj k]

private lemma ideal_span_unit_mul_eq_top {R : Type*} [CommRing R] {κ : Type*} (u : R) (hu : IsUnit u)
    (F : κ → R) (hF : Ideal.span (Set.range F) = ⊤) :
    Ideal.span (Set.range fun k ↦ u * F k) = ⊤ := by
  rw [eq_top_iff, ← hF, Ideal.span_le]
  rintro _ ⟨k, rfl⟩
  obtain ⟨uinv, huinv⟩ := hu.exists_left_inv
  rw [show F k = uinv * (u * F k) by rw [← mul_assoc, huinv, one_mul]]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)

/-- Gluing morphisms into a projective scheme over `K` along the 1D Swiss-cheese cover. -/
theorem exists_swissCheese_proj_glue {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [Fintype κ]
    {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr_unit : PolyannulusRadii.unit 1 ≤ r)
    (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (A : Over (Spec (CommRingCat.of K))) (L : New.LineBundle A.left κ)
    (hL : L.IsProjEmbedding A.hom) (j₀ : κ)
    (u'_0 : Over.mk (Spec.algebraMap K (SwissOuter b π_ε r)) ⟶ A)
    (F'_0 : κ → SwissOuter b π_ε r) (hF'_0_j₀ : F'_0 j₀ = 1)
    (hF'_0_coords : ∀ (B : Type) [CommRing B] (ψ : SwissOuter b π_ε r →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ u'_0.left) (fun k ↦ ψ (F'_0 k)))
    (u'_d : Fin M → (Over.mk (Spec.algebraMap K (SwissDisk K)) ⟶ A))
    (F'_d : Fin M → κ → SwissDisk K)
    (hF'_d_span : ∀ l, Ideal.span (Set.range (F'_d l)) = ⊤)
    (hF'_d_coords : ∀ (l : Fin M) (B : Type) [CommRing B] (ψ : SwissDisk K →+* B),
      L.IsHomogeneousCoords (Spec.map (CommRingCat.ofHom ψ) ≫ (u'_d l).left) (fun k ↦ ψ (F'_d l k)))
    (h_agree : ∀ l : Fin M,
      Spec.map (CommRingCat.ofHom (outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff l).toRingHom) ≫ u'_0.left =
      Spec.map (CommRingCat.ofHom (diskToOverlap K).toRingHom) ≫ (u'_d l).left)
    (P₀ : (SwissOuter b π_ε r)ˣ)
    (h_close : ∀ l : Fin M,
      ‖diskToOverlap K (F'_d l j₀) *
          (outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff l (↑P₀⁻¹ : SwissOuter b π_ε r)) - 1‖ ≤
        torusExpRadius K 1) :
    ∃ u_til : Over.mk (Spec.algebraMap K (Polyannulus K 1 r)) ⟶ A,
      Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r))) ≫ u_til.left = u'_0.left ∧
      ∀ l : Fin M,
        Spec.map (CommRingCat.ofHom (polyannulusToDisk hb_norm hπ r hr_unit l).toRingHom) ≫ u_til.left = (u'_d l).left := by
  let P_r := Polyannulus K 1 r
  let O_r := SwissOuter b π_ε r
  let D := SwissDisk K
  let Ov := SwissOverlap K
  let π0 (l : Fin M) := outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff l
  let πd := diskToOverlap K
  have : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := P_r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have : Nontrivial Ov := ⟨⟨1, 0, fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrArg norm h)⟩⟩
  have : Nontrivial O_r := RingHom.domain_nontrivial (π0 ⟨0, hM⟩).toRingHom
  have : NormOneClass O_r := Ideal.Quotient.normOneClass
  have : NormOneClass D := ⟨le_antisymm norm_one_swissDisk (by simp)⟩
  let z (l : Fin M) : Ov := πd (F'_d l j₀) * π0 l (↑P₀⁻¹ : O_r) - 1
  let w (l : Fin M) : Ov := mulLog1p (z l) (h_close l)
  have hw_le (l : Fin M) : ‖w l‖ ≤ torusExpRadius K 1 := norm_mulLog1p_le _ _
  obtain ⟨h0, hd, hh0, hhd, hsplit⟩ :=
    swissCheese_cech1_split hM hb_norm hb_sep hπ r hr_unit hr_aff w hw_le
  let u0 : O_r := 1 + mulExp1m h0 hh0
  let hu0 : IsUnit u0 := isUnit_one_add_mulExp1m h0 hh0
  let ud (l : Fin M) : D := 1 + mulExp1m (hd l) (hhd l)
  let hud (l : Fin M) : IsUnit (ud l) := isUnit_one_add_mulExp1m (hd l) (hhd l)
  let u0_inv : O_r := (hu0.unit⁻¹ : O_rˣ)
  let ud_inv (l : Fin M) : D := ((hud l).unit⁻¹ : Dˣ)
  let G0 : κ → O_r := fun k ↦ (u0_inv * (P₀ : O_r)) * F'_0 k
  let Gd (l : Fin M) : κ → D := fun k ↦ ud_inv l * F'_d l k
  have hGd_j₀ (l : Fin M) : πd (Gd l j₀) = π0 l (G0 j₀) := by
    have hexp_d : πd (ud l) = 1 + mulExp1m (πd (hd l)) ((norm_diskToOverlap_le _).trans (hhd l)) := by
      dsimp only [ud]; rw [map_add, map_one, map_mulExp1m πd norm_diskToOverlap_le]
    have hexp_0 : π0 l u0 = 1 + mulExp1m (π0 l h0) ((norm_outerToOverlap_le hb_norm hb_sep hπ r hr_unit hr_aff l _).trans hh0) := by
      dsimp only [u0]; rw [map_add, map_one, map_mulExp1m (π0 l) (norm_outerToOverlap_le hb_norm hb_sep hπ r hr_unit hr_aff l)]
    have h1w : 1 + mulExp1m (w l) (hw_le l) = πd (F'_d l j₀) * π0 l (↑P₀⁻¹ : O_r) := by
      dsimp only [w]; rw [mulExp1m_mulLog1p]; dsimp only [z]; ring
    have hud_eq : πd (ud l) = π0 l u0 * (πd (F'_d l j₀) * π0 l (↑P₀⁻¹ : O_r)) := by
      rw [hexp_d, ← h1w, hexp_0, ← mulExp1m_add ((norm_outerToOverlap_le hb_norm hb_sep hπ r hr_unit hr_aff l _).trans hh0) (hw_le l)]
      congr 2; exact (sub_add_cancel _ _).symm.trans (by rw [← hsplit l]; ring)
    have hmul : πd (ud l) * πd (Gd l j₀) = πd (ud l) * π0 l (G0 j₀) := by
      calc πd (ud l) * πd (Gd l j₀) = πd (ud l * ud_inv l * F'_d l j₀) := by simp [Gd, mul_assoc]
        _ = πd (F'_d l j₀) := by rw [show ud l * ud_inv l = 1 from (hud l).unit.mul_inv, one_mul]
        _ = (π0 l u0 * π0 l u0_inv) * (π0 l (↑P₀⁻¹ : O_r) * π0 l (P₀ : O_r)) * πd (F'_d l j₀) := by
          rw [← map_mul, ← map_mul, show u0 * u0_inv = 1 from hu0.unit.mul_inv, P₀.inv_mul,
            map_one, one_mul, one_mul]
        _ = πd (ud l) * π0 l (G0 j₀) := by
          rw [hud_eq]; simp only [G0, hF'_0_j₀, mul_one, map_mul]; ring
    exact ((hud l).map πd.toRingHom).mul_left_cancel hmul
  have hG_compat (k : κ) (l : Fin M) : πd (Gd l k) = π0 l (G0 k) := by
    let t : Spec (CommRingCat.of Ov) ⟶ A.left := Spec.map (CommRingCat.ofHom (π0 l).toRingHom) ≫ u'_0.left
    have ht0 : L.IsHomogeneousCoords t (fun i ↦ π0 l (G0 i)) := by
      convert isHomogeneousCoords_unit_mul (hF'_0_coords Ov (π0 l).toRingHom)
        ((hu0.unit⁻¹.isUnit.mul P₀.isUnit).map (π0 l).toRingHom) using 1
      funext i; simp [G0, u0_inv, map_mul]
    have htd : L.IsHomogeneousCoords t (fun i ↦ πd (Gd l i)) := by
      have ht' : t = Spec.map (CommRingCat.ofHom πd.toRingHom) ≫ (u'_d l).left := h_agree l
      rw [ht']
      convert isHomogeneousCoords_unit_mul (hF'_d_coords l Ov πd.toRingHom)
        ((hud l).unit⁻¹.isUnit.map πd.toRingHom) using 1
      funext i; simp [Gd, ud_inv, map_mul]
    have hj0 : IsUnit (π0 l (G0 j₀)) := by
      change IsUnit (π0 l ((u0_inv * (P₀ : O_r)) * F'_0 j₀))
      rw [hF'_0_j₀, mul_one]
      exact (hu0.unit⁻¹.isUnit.mul P₀.isUnit).map (π0 l).toRingHom
    have hjd : IsUnit (πd (Gd l j₀)) := hGd_j₀ l ▸ hj0
    rw [← htd.transition_mul_eq hjd k, ← ht0.transition_mul_eq hj0 k, hGd_j₀ l]
  choose F hF0 _ using fun k ↦
    swissCheese_cech0_glue hM hb_norm hb_sep hπ r hr_unit hr_aff (G0 k) (fun l ↦ Gd l k) (hG_compat k)
  have hF_span : Ideal.span (Set.range F) = ⊤ := by
    refine swissCheese_ideal_span_eq_top hM hb_norm hb_sep hπ r hr_unit hr_aff F ?_ ?_
    · rw [show (fun k ↦ algebraMap P_r O_r (F k)) = G0 from funext fun k ↦ (hF0 k).1]
      exact ideal_span_unit_mul_eq_top _ (hu0.unit⁻¹.isUnit.mul P₀.isUnit) F'_0
        (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨j₀, rfl⟩) (by rw [hF'_0_j₀]; exact isUnit_one))
    · intro l
      rw [show (fun k ↦ polyannulusToDisk hb_norm hπ r hr_unit l (F k)) = Gd l from funext fun k ↦ (hF0 k).2 l]
      exact ideal_span_unit_mul_eq_top _ (hud l).unit⁻¹.isUnit (F'_d l) (hF'_d_span l)
  obtain ⟨φ, ⟨hφ_over, _, hφ_res⟩, _⟩ :=
    @exists_lift_of_projEmbedding_of_injective_family K κ _ _ A L hL P_r _ _ F hF_span (Option (Fin M)) _
      (fun α ↦ match α with | none => O_r | some _ => D)
      (fun α ↦ match α with | none => inferInstance | some _ => inferInstance)
      (fun α ↦ match α with | none => inferInstance | some _ => inferInstance)
      (fun α ↦ match α with | none => IsScalarTower.toAlgHom K P_r O_r | some l => polyannulusToDisk hb_norm hπ r hr_unit l)
      (fun x hx ↦ swissCheese_jointly_injective hM hb_norm hb_sep hπ r hr_unit hr_aff (hx none) fun l ↦ hx (some l))
      (fun α ↦ match α with | none => u'_0.left | some l => (u'_d l).left)
      (fun α ↦ by cases α with | none => exact u'_0.w | some l => exact (u'_d l).w)
      (fun α j ↦ by
        cases α with
        | none =>
          dsimp only
          have h_eq : (fun k ↦ algebraMap O_r (Localization.Away ((IsScalarTower.toAlgHom K P_r O_r) (F j)))
                ((IsScalarTower.toAlgHom K P_r O_r) (F k))) =
              fun k ↦ algebraMap O_r _ (u0_inv * (P₀ : O_r)) * algebraMap O_r _ (F'_0 k) := by
            funext k; change algebraMap O_r _ (algebraMap P_r O_r (F k)) = _; rw [(hF0 k).1, map_mul]
          rw [h_eq]
          exact isHomogeneousCoords_unit_mul (hF'_0_coords _ (algebraMap O_r _))
            ((hu0.unit⁻¹.isUnit.mul P₀.isUnit).map _)
        | some l =>
          dsimp only
          have h_eq : (fun k ↦ algebraMap D (Localization.Away (polyannulusToDisk hb_norm hπ r hr_unit l (F j)))
                (polyannulusToDisk hb_norm hπ r hr_unit l (F k))) =
              fun k ↦ algebraMap D _ (ud_inv l) * algebraMap D _ (F'_d l k) := by
            funext k; rw [(hF0 k).2 l, map_mul]
          rw [h_eq]
          exact isHomogeneousCoords_unit_mul (hF'_d_coords l _ (algebraMap D _)) ((hud l).unit⁻¹.isUnit.map _))
  exact ⟨Over.homMk φ hφ_over, hφ_res none, fun l ↦ hφ_res (some l)⟩

/-- Uniqueness of morphisms from `Spec (Polyannulus K 1 r)` into a projective scheme over `K`
that agree on the 1D Swiss-cheese cover. -/
theorem eq_of_swissCheese_restrict_eq {K κ : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {M : ℕ} (hM : 0 < M) {b : Fin M → K}
    (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr_unit : PolyannulusRadii.unit 1 ≤ r)
    (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (A : Over (Spec (CommRingCat.of K))) (L : New.LineBundle A.left κ)
    (hL : L.IsProjEmbedding A.hom)
    (u₁ u₂ : Over.mk (Spec.algebraMap K (Polyannulus K 1 r)) ⟶ A)
    (h0 : Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r))) ≫ u₁.left =
      Spec.map (CommRingCat.ofHom (algebraMap (Polyannulus K 1 r) (SwissOuter b π_ε r))) ≫ u₂.left)
    (hd : ∀ l : Fin M,
      Spec.map (CommRingCat.ofHom (polyannulusToDisk hb_norm hπ r hr_unit l).toRingHom) ≫ u₁.left =
      Spec.map (CommRingCat.ofHom (polyannulusToDisk hb_norm hπ r hr_unit l).toRingHom) ≫ u₂.left) :
    u₁ = u₂ := by
  let P_r := Polyannulus K 1 r
  have : IsProper A.hom := hL.isProper
  let eq_ι := Limits.equalizer.ι u₁ u₂
  obtain ⟨J, e, he⟩ := IsClosedImmersion.Spec_iff.mp (inferInstance : IsClosedImmersion eq_ι.left)
  have hmem_J {S : Type} [CommRing S] [Algebra K S] (φ : P_r →ₐ[K] S)
      (hφ : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₁.left =
        Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ u₂.left)
      {x : P_r} (hx : x ∈ J) : φ x = 0 := by
    let s : Over.mk (Spec.algebraMap K S) ⟶ Over.mk (Spec.algebraMap K P_r) :=
      Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
        change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.algebraMap K P_r = Spec.algebraMap K S
        rw [Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2; exact RingHom.ext fun c ↦ φ.commutes c)
    let lift_s := Limits.equalizer.lift s (Over.OverMorphism.ext hφ)
    have hcomp : Spec.map (CommRingCat.ofHom φ.toRingHom) =
        (lift_s.left ≫ e.hom) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) := by
      have hl : lift_s.left ≫ eq_ι.left = Spec.map (CommRingCat.ofHom φ.toRingHom) := by
        rw [← Over.comp_left, Limits.equalizer.lift_ι]; rfl
      rw [← hl, he, Category.assoc]
    have hring : φ.toRingHom =
        (Spec.preimage (lift_s.left ≫ e.hom)).hom.comp (Ideal.Quotient.mk J) := by
      have hspec : Spec.map (CommRingCat.ofHom φ.toRingHom) =
          Spec.map (CommRingCat.ofHom ((Spec.preimage (lift_s.left ≫ e.hom)).hom.comp (Ideal.Quotient.mk J))) := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp]
        change _ = Spec.map (Spec.preimage (lift_s.left ≫ e.hom)) ≫ _
        rw [Spec.map_preimage]
        exact hcomp
      exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
    change φ.toRingHom x = 0
    rw [hring, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  have hJ : J = ⊥ := eq_bot_iff.mpr fun x hx ↦
    swissCheese_jointly_injective hM hb_norm hb_sep hπ r hr_unit hr_aff
      (hmem_J (Algebra.algHom K P_r (SwissOuter b π_ε r)) h0 hx)
      (fun l ↦ hmem_J (polyannulusToDisk hb_norm hπ r hr_unit l) (hd l) hx)
  let qIso : P_r ≃+* P_r ⧸ J := (RingEquiv.quotientBot P_r).symm.trans (Ideal.quotEquivOfEq hJ.symm)
  have hq_mk : qIso.toRingHom = Ideal.Quotient.mk J := RingHom.ext fun _ ↦ rfl
  have hiso_mk : IsIso (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) := by
    rw [← hq_mk]
    change IsIso (Spec.map qIso.toCommRingCatIso.hom)
    infer_instance
  have hiso_ι : IsIso eq_ι.left := by rw [he]; exact IsIso.comp_isIso
  have hleft : u₁.left = u₂.left := by
    rw [← cancel_epi eq_ι.left, ← Over.comp_left, ← Over.comp_left]
    exact congrArg Over.Hom.left (Limits.equalizer.condition u₁ u₂)
  exact Over.OverMorphism.ext hleft

end ProjectiveGluing

end Lib.AlgebraicGeometry.Degeneration
