module

public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DApproxBase
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DChart
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DCoboundaryBase
public import Lib.AlgebraicGeometry.Degeneration.BLExtend1DOuterChart
public import Lib.AlgebraicGeometry.Degeneration.SwissCheeseCech
import Lib.AlgebraicGeometry.Degeneration.BLExtendCharts
import Lib.AlgebraicGeometry.Degeneration.SwissCheeseGlue
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Thickened Outer-Piece Lifting Helpers for 1D Approximation

Lifts smooth-chart algebra homomorphisms and outer units from `SwissOuter b π_ε (unit 1)`
to thickened outer algebras `SwissOuter b π_ε r`, together with contractivity of `outerRestrict`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti
open scoped CategoryTheory.MonObj CategoryTheory.Obj Topology

namespace Lib.AlgebraicGeometry.Degeneration

lemma outerRestrict_algebraMap {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1)
    (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (a : Polyannulus K 1 r) :
    outerRestrict b π_ε r hr hr_aff (algebraMap _ _ a) = algebraMap _ _ (Polyannulus.restrict hr a) := by
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))) :=
    ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)).isRestricted_subring (τ := Fin M)).isClosed_ideal _
  dsimp only [outerRestrict, AlgHom.coe_mk, RingHom.coe_mk]
  exact RationalFraction.lift_algebraMap ..

lemma outerRestrict_ratio {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1)
    (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (l : Fin M) :
    outerRestrict b π_ε r hr hr_aff (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) =
      RationalFraction.ratio (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) l := by
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))) :=
    ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)).isRestricted_subring (τ := Fin M)).isClosed_ideal _
  dsimp only [outerRestrict, AlgHom.coe_mk, RingHom.coe_mk]
  exact RationalFraction.lift_ratio ..

/-- `outerRestrict : SwissOuter b π_ε r →ₐ[K] SwissOuter b π_ε (unit 1)` is contractive. -/
theorem norm_outerRestrict_le {K : Type*} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {M : ℕ} (hM : 0 < M) {b : Fin M → K}
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) (π_ε : Kˣ) (r : PolyannulusRadii 1)
    (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (f : SwissOuter b π_ε r) : ‖outerRestrict b π_ε r hr hr_aff f‖ ≤ ‖f‖ := by
  have hU_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have hO₁_aff := (isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε (PolyannulusRadii.unit 1) hU_aff).isAffinoidAlgebra
  have _ : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))) :=
    (hU_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  let φ0 : Polyannulus K 1 r →ₐ[K] SwissOuter b π_ε (PolyannulusRadii.unit 1) :=
    (IsScalarTower.toAlgHom K (SwissOverlap K) _).comp (Polyannulus.restrict hr)
  have hφ0 (a : Polyannulus K 1 r) : ‖φ0 a‖ ≤ ‖a‖ := by
    have hC : ‖(⟨_root_.MvPowerSeries.C (Polyannulus.restrict hr a), _root_.MvPowerSeries.isRestricted_C _ _⟩ :
        _root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))‖ ≤ ‖a‖ :=
      (_root_.MvPowerSeries.norm_C _).trans_le (Polyannulus.norm_restrict_le hr a)
    exact (Ideal.Quotient.norm_mk_le_norm _ _).trans hC
  have hrat (l : Fin M) :
      ‖RationalFraction.ratio (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) l‖ ≤ 1 := by
    rw [← RationalFraction.mk_X]; exact (Ideal.Quotient.norm_mk_le_norm _ _).trans
      (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by rw [_root_.MvPowerSeries.coeff_X]; split_ifs <;> simp [norm_one])
  let ev : _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1) →ₐ[K]
      SwissOuter b π_ε (PolyannulusRadii.unit 1) :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂ φ0.toRingHom _ hφ0 hrat
      commutes' c := by
        change _root_.MvPowerSeries.restrictedEval₂ φ0.toRingHom _ _ _ (algebraMap K _ c) = _
        rw [IsScalarTower.algebraMap_apply K (Polyannulus K 1 r), _root_.MvPowerSeries.restrictedEval₂_algebraMap]
        exact φ0.commutes c }
  have heq : (outerRestrict b π_ε r hr hr_aff).comp (Ideal.Quotient.mkₐ K (rationalIdeal (swissP b r) (swissPj b π_ε r))) = ev :=
    have := hr_aff.isRestricted_subring (τ := Fin M)
    hr_aff.algHom_ext_isRestricted_subring hO₁_aff
      (fun a ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mk_algebraMap, outerRestrict_algebraMap]
        change _ = _root_.MvPowerSeries.restrictedEval₂ φ0.toRingHom _ _ _ (algebraMap _ _ a)
        rw [_root_.MvPowerSeries.restrictedEval₂_algebraMap]; rfl)
      (fun l ↦ by
        rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, RationalFraction.mk_X, outerRestrict_ratio]
        change _ = _root_.MvPowerSeries.restrictedEval₂ φ0.toRingHom _ _ _ ⟨_root_.MvPowerSeries.X l, _⟩
        rw [_root_.MvPowerSeries.restrictedEval₂_X])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨x, rfl, hx⟩ := Ideal.Quotient.exists_norm_mk_lt f hε
  rw [show outerRestrict b π_ε r hr hr_aff (Ideal.Quotient.mk _ x) = ev x from congrArg (· x) heq]
  exact (_root_.MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ x).trans hx.le

private def swissOuterQuotEquiv {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {M : ℕ} {b : Fin M → K} {π_ε : Kˣ} {r : PolyannulusRadii 1} (S₀ : Finset (Fin 1 → ℤ))
    (hg : laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r = swissP b r)
    (hf : ∀ l : Fin M, laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r = swissPj b π_ε r l) :
    RationalFraction (laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r)
        (fun l ↦ laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r) ≃ₐ[K] SwissOuter b π_ε r :=
  { (Ideal.quotEquivOfEq (congrArg₂ rationalIdeal hg (funext hf))) with commutes' := fun _ ↦ rfl }

private lemma norm_swissOuterQuotEquiv_le {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {M : ℕ} {b : Fin M → K} {π_ε : Kˣ} {r : PolyannulusRadii 1}
    (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (S₀ : Finset (Fin 1 → ℤ))
    (hg : laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r = swissP b r)
    (hf : ∀ l : Fin M, laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r = swissPj b π_ε r l)
    (x) : ‖swissOuterQuotEquiv S₀ hg hf x‖ ≤ ‖x‖ := by
  have _ : IsClosed (rationalIdeal (laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r)
      (fun l ↦ laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have _ : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨a, rfl, ha⟩ := Ideal.Quotient.exists_norm_mk_lt x hε
  exact (Ideal.Quotient.norm_mk_le_norm _ _).trans ha.le

private lemma swissOuter_trunc_span_top {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    (π_ε : Kˣ) (r : PolyannulusRadii 1) (S₀ : Finset (Fin 1 → ℤ))
    (hg : laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r = swissP b r)
    (hf : ∀ l : Fin M, laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r = swissPj b π_ε r l) :
    Ideal.span (insert (laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r)
      (Set.range fun l ↦ laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r)) = ⊤ := by
  rw [show insert (laurentTrunc S₀ (swissP b (PolyannulusRadii.unit 1)) r)
      (Set.range fun l ↦ laurentTrunc S₀ (swissPj b π_ε (PolyannulusRadii.unit 1) l) r) =
      Set.range (swissFamily b π_ε r) from Set.ext fun a ↦
    ⟨fun h ↦ by rcases h with rfl | ⟨j, rfl⟩; exacts [⟨none, hg.symm⟩, ⟨some j, (hf j).symm⟩],
     fun ⟨o, h⟩ ↦ by cases o with | none => exact Or.inl (h.symm.trans hg.symm) | some j => exact Or.inr ⟨j, (hf j).trans h⟩⟩]
  exact swissFamily_span_eq_top hM b hb_sep π_ε r

private lemma resR_algebraMap' {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {M : ℕ} (S₀ : Finset (Fin 1 → ℤ)) (g₀ : Polyannulus K 1 (PolyannulusRadii.unit 1))
    (f₀ : Fin M → Polyannulus K 1 (PolyannulusRadii.unit 1)) {r : PolyannulusRadii 1}
    (hr_unit : PolyannulusRadii.unit 1 ≤ r) (a : Polyannulus K 1 r) :
    resR S₀ g₀ f₀ hr_unit (algebraMap _ _ a) = algebraMap _ _ (Polyannulus.restrict hr_unit a) := by
  rw [← Ideal.Quotient.mk_algebraMap, resR_mk]
  have hC := tateRes_polynomialToRestricted (K := K) (m_cov := M) hr_unit (MvPolynomial.C a)
  rw [MvPolynomial.algHom_C, MvPolynomial.map_C, MvPolynomial.algHom_C] at hC
  rw [hC, Ideal.Quotient.mk_algebraMap]; rfl

/-- Thickened outer Hensel lifting of a `StandardSmoothChart` homomorphism. -/
theorem exists_swissOuter_algHom_lift {K S : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] [CommRing S] [Algebra K S] {M : ℕ} (hM : 0 < M)
    {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) (π_ε : Kˣ)
    {d m : ℕ} (C : StandardSmoothChart K S d m) (ψ : S →ₐ[K] SwissOuter b π_ε (PolyannulusRadii.unit 1)) :
    letI : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
        Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 (PolyannulusRadii.unit 1)) (fun _ : Fin M ↦ 1))) :=
      ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)).isRestricted_subring (τ := Fin M)).isClosed_ideal _
    ∃ M_out ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : PolyannulusRadii 1) (hr_unit : PolyannulusRadii.unit 1 ≤ r),
        (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) → (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) →
        ∃ ψ_r : S →ₐ[K] SwissOuter b π_ε r,
          (∀ j : Fin d, ‖ψ (C.evalHom (.X (.inl j))) - outerRestrict b π_ε r hr_unit hr_aff (ψ_r (C.evalHom (.X (.inl j))))‖ < ε ∧
            ‖ψ_r (C.evalHom (.X (.inl j)))‖ ≤ M_out) ∧
          (∀ k : Fin m, ‖ψ (C.evalHom (.X (.inr k))) - outerRestrict b π_ε r hr_unit hr_aff (ψ_r (C.evalHom (.X (.inr k))))‖ < ε ∧
            ‖ψ_r (C.evalHom (.X (.inr k)))‖ ≤ M_out) := by
  have hU_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 (PolyannulusRadii.unit 1)) (fun _ : Fin M ↦ 1))) :=
    (hU_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  obtain ⟨S₀, hS₀⟩ := exists_laurentTrunc_swissOuter M b π_ε
  let g₀ := swissP b (PolyannulusRadii.unit 1); let f₀ := swissPj b π_ε (PolyannulusRadii.unit 1)
  let e₁ := swissOuterQuotEquiv S₀ (hS₀ (PolyannulusRadii.unit 1)).1 (hS₀ (PolyannulusRadii.unit 1)).2
  have he₁ := norm_swissOuterQuotEquiv_le hU_aff S₀ (hS₀ (PolyannulusRadii.unit 1)).1 (hS₀ (PolyannulusRadii.unit 1)).2
  have _ : IsClosed (rationalIdeal (laurentTrunc S₀ g₀ (PolyannulusRadii.unit 1))
      (fun l ↦ laurentTrunc S₀ (f₀ l) (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 (PolyannulusRadii.unit 1)) (fun _ : Fin M ↦ 1))) :=
    (hU_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  obtain ⟨M_out, hM_nn, hLift⟩ := exists_thick_algHom_lift_of_standardSmoothChart S₀ g₀ f₀ C (e₁.symm.toAlgHom.comp ψ)
  refine ⟨M_out, hM_nn, fun {ε} hε ↦ ?_⟩; obtain ⟨δ', hδ', hR⟩ := hLift hε; refine ⟨δ', hδ', fun r hr_unit hr_δ hr_aff ↦ ?_⟩
  have _ : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  obtain ⟨φ_r, hφ_inl, hφ_inr⟩ := hR r hr_unit hr_δ hr_aff
  let e_r := swissOuterQuotEquiv S₀ (hS₀ r).1 (hS₀ r).2; have he_r := norm_swissOuterQuotEquiv_le hr_aff S₀ (hS₀ r).1 (hS₀ r).2
  have hcomm : (outerRestrict b π_ε r hr_unit hr_aff).comp e_r.toAlgHom = e₁.toAlgHom.comp (resR S₀ g₀ f₀ hr_unit) :=
    RationalFraction.algHom_ext hr_aff (isAffinoidSubdomainMap_swissOuter hM hb_sep π_ε (PolyannulusRadii.unit 1) hU_aff).isAffinoidAlgebra
      (swissOuter_trunc_span_top hM hb_sep π_ε r S₀ (hS₀ r).1 (hS₀ r).2) fun a ↦ by
        change outerRestrict b π_ε r hr_unit hr_aff (algebraMap _ _ a) = e₁ (resR S₀ g₀ f₀ hr_unit (algebraMap _ _ a))
        rw [resR_algebraMap', outerRestrict_algebraMap]; rfl
  refine ⟨e_r.toAlgHom.comp φ_r, fun j ↦ ⟨?_, (he_r _).trans (hφ_inl j).2⟩, fun k ↦ ⟨?_, (he_r _).trans (hφ_inr k).2⟩⟩
  · have h1 := AlgHom.congr_fun hcomm (φ_r (C.evalHom (.X (.inl j))))
    change outerRestrict b π_ε r hr_unit hr_aff (e_r (φ_r _)) = e₁ (resR S₀ g₀ f₀ hr_unit (φ_r _)) at h1
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1, show ψ (C.evalHom (.X (.inl j))) = e₁ (e₁.symm (ψ _)) from (e₁.apply_symm_apply _).symm, ← map_sub]
    exact (he₁ _).trans_lt (hφ_inl j).1
  · have h1 := AlgHom.congr_fun hcomm (φ_r (C.evalHom (.X (.inr k))))
    change outerRestrict b π_ε r hr_unit hr_aff (e_r (φ_r _)) = e₁ (resR S₀ g₀ f₀ hr_unit (φ_r _)) at h1
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h1, show ψ (C.evalHom (.X (.inr k))) = e₁ (e₁.symm (ψ _)) from (e₁.apply_symm_apply _).symm, ← map_sub]
    exact (he₁ _).trans_lt (hφ_inr k).1

/-- Thickened outer lifting of a unit `u₀ : (SwissOuter b π_ε (unit 1))ˣ` with inverse approximation on overlaps. -/
theorem exists_swissOuter_unit_inv_lift {K : Type} [NontriviallyNormedField K]
    [IsUltrametricDist K] [CompleteSpace K] {M : ℕ} (hM : 0 < M)
    {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (u₀ : (SwissOuter b π_ε (PolyannulusRadii.unit 1))ˣ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    letI : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
        Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 (PolyannulusRadii.unit 1)) (fun _ : Fin M ↦ 1))) :=
      ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)).isRestricted_subring (τ := Fin M)).isClosed_ideal _
    ∃ M_P ≥ 0, ∃ δ_P ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : PolyannulusRadii 1) (hr_unit : PolyannulusRadii.unit 1 ≤ r),
        (∀ i, δ_P ≤ r.ρ i ∧ r.R i ≤ δ_P⁻¹) → (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) →
        ∃ P₀_r : (SwissOuter b π_ε r)ˣ, ‖((P₀_r⁻¹ : (SwissOuter b π_ε r)ˣ) : SwissOuter b π_ε r)‖ ≤ M_P ∧
          ∀ l : Fin M,
            ‖outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff l ((P₀_r⁻¹ : _ˣ) : _) -
              outerToOverlap hb_norm hb_sep hπ (PolyannulusRadii.unit 1) le_rfl
                (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)) l ((u₀⁻¹ : _ˣ) : _)‖ ≤
              max 1 ‖((u₀⁻¹ : _ˣ) : SwissOuter b π_ε (PolyannulusRadii.unit 1))‖ * ε := by
  have hU_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have _ : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 (PolyannulusRadii.unit 1)) (fun _ : Fin M ↦ 1))) :=
    (hU_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  obtain ⟨S₀, hS₀⟩ := exists_laurentTrunc_swissOuter M b π_ε
  let g₀ := swissP b (PolyannulusRadii.unit 1); let f₀ := swissPj b π_ε (PolyannulusRadii.unit 1)
  let e₁ := swissOuterQuotEquiv S₀ (hS₀ (PolyannulusRadii.unit 1)).1 (hS₀ (PolyannulusRadii.unit 1)).2
  have he₁ := norm_swissOuterQuotEquiv_le hU_aff S₀ (hS₀ (PolyannulusRadii.unit 1)).1 (hS₀ (PolyannulusRadii.unit 1)).2
  let z : Fin 2 → RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit 1))
      (fun l ↦ laurentTrunc S₀ (f₀ l) (PolyannulusRadii.unit 1)) := ![e₁.symm (u₀ : _), e₁.symm ((u₀⁻¹ : _ˣ) : _)]
  let Q : Fin 1 → MvPolynomial (Fin 2) K := ![MvPolynomial.X 0 * MvPolynomial.X 1 - 1]
  have hQ : ∀ l : Fin 1, MvPolynomial.aeval z (Q l) = 0 := fun l ↦ by
    fin_cases l
    change MvPolynomial.aeval z (MvPolynomial.X 0 * MvPolynomial.X 1 - 1) = 0
    rw [map_sub, map_mul, map_one, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    change e₁.symm (u₀ : _) * e₁.symm ((u₀⁻¹ : _ˣ) : _) - 1 = 0
    rw [← map_mul, u₀.mul_inv, map_one, sub_self]
  obtain ⟨M_P, hM_P, δ_P, hδ_P, hPoly⟩ := exists_thick_poly_lift_small_quotNorm S₀ g₀ f₀ z Q hQ hε0
  refine ⟨M_P, hM_P, δ_P, hδ_P, fun r hr_unit hr_δ hr_aff ↦ ?_⟩
  have _ : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  obtain ⟨z_r, hz_dist, hz_norm, hz_Q⟩ := hPoly r hr_unit hr_δ hr_aff
  let e_r := swissOuterQuotEquiv S₀ (hS₀ r).1 (hS₀ r).2; have he_r := norm_swissOuterQuotEquiv_le hr_aff S₀ (hS₀ r).1 (hS₀ r).2
  let a_r : SwissOuter b π_ε r := e_r (z_r 0); let b_r : SwissOuter b π_ε r := e_r (z_r 1)
  have hab_lt : ‖1 - a_r * b_r‖ < ε := by
    have h0 := hz_Q 0; simp only [Q, Matrix.cons_val_zero, map_sub, map_mul, map_one, MvPolynomial.aeval_X] at h0
    rw [show 1 - a_r * b_r = -(e_r (z_r 0 * z_r 1 - 1)) by simp [a_r, b_r, map_sub, map_mul], norm_neg]; exact (he_r _).trans_lt h0
  have hv_lt1 : ‖1 - a_r * b_r‖ < 1 := hab_lt.trans_le (hε1.trans (by norm_num))
  have h1O : ‖(1 : SwissOuter b π_ε r)‖ ≤ 1 := (Ideal.Quotient.norm_one_le _).trans <| by
    change ‖(⟨_root_.MvPowerSeries.C 1, _root_.MvPowerSeries.isRestricted_C _ 1⟩ :
      _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))‖ ≤ 1
    rw [_root_.MvPowerSeries.norm_C, norm_one]
  let v_u := (isUnit_one_sub_of_norm_lt_one hv_lt1).unit
  let vu_inv : SwissOuter b π_ε r := ((v_u⁻¹ : (SwissOuter b π_ε r)ˣ) : SwissOuter b π_ε r)
  have hv_spec : (v_u : SwissOuter b π_ε r) = 1 - (1 - a_r * b_r) := (isUnit_one_sub_of_norm_lt_one hv_lt1).unit_spec
  have hv_inv_le : ‖vu_inv‖ ≤ 1 := by
    by_contra! hgt
    have hm := congrArg (fun x : SwissOuter b π_ε r ↦ x * vu_inv) hv_spec
    rw [show (v_u : SwissOuter b π_ε r) * vu_inv = 1 from v_u.mul_inv] at hm
    have hm' : vu_inv = 1 + (1 - a_r * b_r) * vu_inv := by
      have : ∀ u w : SwissOuter b π_ε r, (1 - w) * u = u - w * u := fun _ _ ↦ by ring
      rw [this] at hm; exact eq_add_of_sub_eq hm.symm
    have hmul : ‖(1 - a_r * b_r) * vu_inv‖ < ‖vu_inv‖ :=
      (norm_mul_le _ _).trans_lt ((mul_lt_mul_of_pos_right hv_lt1 (zero_lt_one.trans hgt)).trans_eq (one_mul _))
    exact absurd ((congrArg norm hm').trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1O.trans_lt hgt) hmul))) (lt_irrefl _)
  have hab_inv : a_r * (b_r * vu_inv) = 1 := by
    rw [← mul_assoc, show a_r * b_r = (v_u : SwissOuter b π_ε r) from by rw [hv_spec, sub_sub_cancel]]; exact v_u.mul_inv
  let P₀_r : (SwissOuter b π_ε r)ˣ := ⟨a_r, b_r * vu_inv, hab_inv, by rw [mul_comm]; exact hab_inv⟩
  refine ⟨P₀_r, (norm_mul_le _ _).trans ((mul_le_mul ((he_r _).trans (hz_norm 1)) hv_inv_le (norm_nonneg _) hM_P).trans_eq (mul_one _)), fun l ↦ ?_⟩
  let π_r := outerToOverlap hb_norm hb_sep hπ r hr_unit hr_aff l
  let π_1 := outerToOverlap hb_norm hb_sep hπ (PolyannulusRadii.unit 1) le_rfl hU_aff l
  have hcomm : π_r.comp e_r.toAlgHom = π_1.comp (e₁.toAlgHom.comp (resR S₀ g₀ f₀ hr_unit)) :=
    RationalFraction.algHom_ext hr_aff hU_aff (swissOuter_trunc_span_top hM hb_sep π_ε r S₀ (hS₀ r).1 (hS₀ r).2) fun a ↦ by
      change π_r (algebraMap _ _ a) = π_1 (e₁ (resR S₀ g₀ f₀ hr_unit (algebraMap _ _ a)))
      rw [resR_algebraMap']; dsimp only [π_r, π_1]; rw [outerToOverlap_algebraMap]
      change _ = π_1 (algebraMap _ _ (Polyannulus.restrict hr_unit a))
      rw [outerToOverlap_algebraMap]
      exact congrArg (diskToOverlap K) (congrArg (evalUnit norm_one_swissDisk (diskShiftUnit (hb_norm l) hπ)
        (norm_diskShiftUnit_le (hb_norm l) hπ) (norm_diskShiftUnit_inv_le (hb_norm l) hπ)) (Polyannulus.ext fun _ ↦ rfl))
  have hb_diff : ‖π_r b_r - π_1 ((u₀⁻¹ : _ˣ) : _)‖ < ε := by
    have h1 := AlgHom.congr_fun hcomm (z_r 1)
    change π_r b_r = π_1 (e₁ (resR S₀ g₀ f₀ hr_unit (z_r 1))) at h1
    rw [h1, show ((u₀⁻¹ : _ˣ) : _) = e₁ (z 1) from (e₁.apply_symm_apply _).symm, ← map_sub, ← map_sub]
    exact (norm_outerToOverlap_le hb_norm hb_sep hπ _ le_rfl hU_aff l _).trans_lt
      ((he₁ _).trans_lt ((norm_sub_rev _ _).trans_lt (hz_dist 1)))
  have hv_diff : ‖π_r vu_inv - 1‖ < ε := by
    have hveq : vu_inv - 1 = (1 - a_r * b_r) * vu_inv := by
      have h1 : (1 - (v_u : SwissOuter b π_ε r)) * vu_inv = vu_inv - 1 := by
        rw [sub_mul, one_mul, show (v_u : SwissOuter b π_ε r) * vu_inv = 1 from v_u.mul_inv]
      rw [← h1, hv_spec, sub_sub_cancel]
    rw [← map_one π_r, ← map_sub, hveq]
    exact (norm_outerToOverlap_le hb_norm hb_sep hπ r hr_unit hr_aff l _).trans_lt
      ((norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hv_inv_le).trans_lt hab_lt))
  have hsplit : ∀ x y w : SwissOverlap K, x * y - w = (x - w) * y + w * (y - 1) := fun _ _ _ ↦ by ring
  rw [show ((P₀_r⁻¹ : _ˣ) : SwissOuter b π_ε r) = b_r * vu_inv from rfl, map_mul, hsplit]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    ((norm_mul_le _ _).trans ((mul_le_mul hb_diff.le ((norm_outerToOverlap_le hb_norm hb_sep hπ r hr_unit hr_aff l _).trans hv_inv_le)
      (norm_nonneg _) hε0.le).trans (by rw [mul_one]; exact le_mul_of_one_le_left hε0.le (le_max_left _ _))))
    ((norm_mul_le _ _).trans (mul_le_mul ((norm_outerToOverlap_le hb_norm hb_sep hπ _ le_rfl hU_aff l _).trans (le_max_right _ _))
      hv_diff.le (norm_nonneg _) (by positivity))))

lemma specOver_comp_overPt {K B₁ B₂ : Type} [Field K] [CommRing B₁] [Algebra K B₁]
    [CommRing B₂] [Algebra K B₂] (A : Over (Spec (CommRingCat.of K))) {W' : A.left.Opens}
    (hW' : IsAffineOpen W') (φ : B₁ →ₐ[K] B₂) (ψ : letI := A.hom.sectionsAlgebra W'; Γ(A.left, W') →ₐ[K] B₁) :
    letI := A.hom.sectionsAlgebra W'; specOver φ ≫ overPtOfAffine A hW' ψ = overPtOfAffine A hW' (φ.comp ψ) := by
  let := A.hom.sectionsAlgebra W'
  ext1; change Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ (Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ hW'.fromSpec) = _
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]; rfl

end Lib.AlgebraicGeometry.Degeneration
