module

public import Lib.HilbertModularForms.Geometry.DelignePappas.RamifiedChart
public import Mathlib.RingTheory.KrullDimension.Basic
import Lib.HilbertModularForms.Geometry.DelignePappas.ChartFiberNontrivial
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.KrullDimension.Presentation

/-!
# Krull Dimension of `DPChartRing E r s` over Arbitrary Fields

Proves `ringKrullDim_dpChartRing_field`: over any field `K` and any monic polynomial `E ∈ K[T]` of
degree `r + s`, `ringKrullDim (DPChartRing E r s) = r + s`.
The lower bound follows from `dpChartPresentation` and Krull's height theorem; the upper bound
bounds `trdeg_K(Frac(DPChartRing E r s / Q)) ≤ r + s` for every prime `Q` via `D = normalize(gcd P₁ Q₁)`
(whose coefficients are algebraic over `K` by `isAlgebraic_coeff_of_dvd_map`), `P₁' = P₁ / D`,
`Q₁' = Q₁ / D`, and `H = Q₂ /ₘ P₁'` (giving `(r - k) + (s - k) + k = r + s - k ≤ r + s`
transcendental generators over `K(coeffs D)`).
-/

@[expose] public section

noncomputable section

open MvPolynomial Polynomial

namespace Lib.HilbertModularForms.Geometry.DelignePappas

universe u

/-- Over any field `K` and any monic polynomial `E ∈ K[T]` of degree `r + s`, the Krull dimension
of `DPChartRing E r s` is `r + s`. -/
private lemma ringKrullDim_dpChartRing_ge {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    ((r + s : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (DPChartRing E r s) := by
  have := nontrivial_dpChartRing_field hE hdeg
  obtain ⟨m, _⟩ := Ideal.exists_maximal (DPChartRing E r s)
  have hdim := (dpChartPresentation E r s).dimension_le_height_of_isMaximal m
  have hPdim : (dpChartPresentation E r s).dimension = r + s := by
    simp only [Algebra.Presentation.dimension, ChartVar, Nat.card_sum, Nat.card_fin]
    omega
  rw [hPdim] at hdim
  exact (WithBot.coe_le_coe.mpr hdim).trans Ideal.height_le_ringKrullDim_of_isPrime

private lemma exists_poly_map_eq_of_coeff_mem {M L : Type*} [Field M] [Field L]
    (f : M →+* L) (p : L[X]) (hp : ∀ i, ∃ c : M, f c = p.coeff i) :
    ∃ p₀ : M[X], p₀.map f = p := by
  choose c hc using hp
  refine ⟨∑ i ∈ p.support, Polynomial.C (c i) * Polynomial.X ^ i, ?_⟩
  rw [Polynomial.map_sum]
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [hc i]

private lemma isCoprime_of_gcd_isUnit {R : Type*} [EuclideanDomain R] [DecidableEq R] {a b : R}
    (h : IsUnit (EuclideanDomain.gcd a b)) : IsCoprime a b := by
  obtain ⟨u, hu⟩ := h
  refine ⟨EuclideanDomain.gcdA a b * (u⁻¹ : Rˣ), EuclideanDomain.gcdB a b * (u⁻¹ : Rˣ), ?_⟩
  calc (EuclideanDomain.gcdA a b * (u⁻¹ : Rˣ)) * a + (EuclideanDomain.gcdB a b * (u⁻¹ : Rˣ)) * b
      = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) * (u⁻¹ : Rˣ) := by ring
    _ = EuclideanDomain.gcd a b * (u⁻¹ : Rˣ) := by rw [← EuclideanDomain.gcd_eq_gcd_ab]
    _ = (u : R) * (u⁻¹ : Rˣ) := by rw [hu]
    _ = 1 := Units.mul_inv u

private lemma trdeg_residueField_dpChartRing_le {K : Type u} [Field K] {E : Polynomial K}
    {r s : ℕ} (hE : E.Monic) (hdeg : E.natDegree = r + s)
    (q : Ideal (DPChartRing E r s)) [q.IsPrime] :
    Algebra.trdeg K q.ResidueField ≤ ((r + s : ℕ) : Cardinal.{u}) := by
  classical
  let A := DPChartRing E r s
  let L := q.ResidueField
  let v : ChartVar r s → L := fun w ↦
    algebraMap A L (Ideal.Quotient.mk (chartIdeal E r s) (MvPolynomial.X w))
  have hv_comp : (MvPolynomial.aeval v : MvPolynomial (ChartVar r s) K →ₐ[K] L) =
      (IsScalarTower.toAlgHom K A L).comp (Ideal.Quotient.mkₐ K (chartIdeal E r s)) :=
    MvPolynomial.algHom_ext fun w ↦ by simp [v]; rfl
  have hv : ∀ k : Fin (r + s), MvPolynomial.aeval v (chartRelation E r s k) = 0 := fun k ↦ by
    rw [hv_comp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    have hk : Ideal.Quotient.mk (chartIdeal E r s) (chartRelation E r s k) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨k, rfl⟩)
    simp [hk]
  let P₁ := (polyP₁ K r s).map (MvPolynomial.aeval v).toRingHom
  let P₂ := (polyP₂ K r s).map (MvPolynomial.aeval v).toRingHom
  let Q₁ := (polyQ₁ K r s).map (MvPolynomial.aeval v).toRingHom
  let Q₂ := (polyQ₂ K r s).map (MvPolynomial.aeval v).toRingHom
  let EL := E.map (algebraMap K L)
  have hrel : P₁ * P₂ - Q₁ * Q₂ = EL := (chartHom_iff_polyEq hE hdeg v).mp hv
  have hP₁_sum_deg :
      (∑ i : Fin r, Polynomial.C (v (varA i)) * Polynomial.X ^ (i : ℕ)).degree < (r : WithBot ℕ) :=
    (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2
      fun i _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt)
  have hP₁_eq : P₁ = Polynomial.X ^ r -
      ∑ i : Fin r, Polynomial.C (v (varA i)) * Polynomial.X ^ (i : ℕ) := by
    simp [P₁, polyP₁, Polynomial.map_sub, Polynomial.map_sum]
  have hP₁m : P₁.Monic := hP₁_eq ▸ Polynomial.monic_X_pow_sub hP₁_sum_deg
  have hP₁d : P₁.natDegree = r := by
    have hdegP₁ : P₁.degree = (r : WithBot ℕ) := by
      rw [hP₁_eq, Polynomial.degree_sub_eq_left_of_degree_lt (by simpa using hP₁_sum_deg),
        Polynomial.degree_X_pow]
    exact Nat.cast_injective (WithBot.coe_eq_coe.mp ((Polynomial.degree_eq_natDegree hP₁m.ne_zero).symm.trans hdegP₁))
  have hQ₁deg : Q₁.degree < (s : WithBot ℕ) := by
    simp only [Q₁, polyQ₁, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
    exact (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe s)).2
      fun j _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr j.isLt)
  have hQ₂deg : Q₂.degree < (r : WithBot ℕ) := by
    simp only [Q₂, polyQ₂, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.aeval_X]
    exact (Polynomial.degree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).2
      fun i _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr i.isLt)
  let D := normalize (EuclideanDomain.gcd P₁ Q₁)
  have hgcd0 : EuclideanDomain.gcd P₁ Q₁ ≠ 0 := fun h ↦
    hP₁m.ne_zero (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left P₁ Q₁))
  have hDm : D.Monic := Polynomial.monic_normalize hgcd0
  have hD0 : D ≠ 0 := hDm.ne_zero
  have hDP₁ : D ∣ P₁ :=
    (associated_normalize (EuclideanDomain.gcd P₁ Q₁)).symm.dvd.trans
      (EuclideanDomain.gcd_dvd_left P₁ Q₁)
  have hDQ₁ : D ∣ Q₁ :=
    (associated_normalize (EuclideanDomain.gcd P₁ Q₁)).symm.dvd.trans
      (EuclideanDomain.gcd_dvd_right P₁ Q₁)
  have hDEL : D ∣ EL := hrel ▸ dvd_sub (hDP₁.mul_right P₂) (hDQ₁.mul_right Q₂)
  let P₁' := P₁ /ₘ D
  let Q₁' := Q₁ /ₘ D
  let E' := EL /ₘ D
  have hP₁eq : D * P₁' = P₁ := by
    have h := Polynomial.modByMonic_add_div P₁ D
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDP₁, zero_add] at h
  have hQ₁eq : D * Q₁' = Q₁ := by
    have h := Polynomial.modByMonic_add_div Q₁ D
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDQ₁, zero_add] at h
  have hELeq : D * E' = EL := by
    have h := Polynomial.modByMonic_add_div EL D
    rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hDm).mpr hDEL, zero_add] at h
  have hP₁'m : P₁'.Monic := hDm.of_mul_monic_left (hP₁eq.symm ▸ hP₁m)
  have hELm : EL.Monic := hE.map (algebraMap K L)
  have hE'm : E'.Monic := hDm.of_mul_monic_left (hELeq.symm ▸ hELm)
  have hE'EL : E' ∣ EL := ⟨D, by rw [mul_comm, hELeq]⟩
  let k := D.natDegree
  have hk : k ≤ r := hP₁d ▸ Polynomial.natDegree_le_of_dvd hDP₁ hP₁m.ne_zero
  have hP₁'d : P₁'.natDegree = r - k := by
    have h := hDm.natDegree_mul' hP₁'m.ne_zero
    rw [hP₁eq, hP₁d] at h; omega
  have hQ₁'coeff : ∀ j, s - k ≤ j → Q₁'.coeff j = 0 := by
    rcases eq_or_ne Q₁ 0 with hQ₁0 | hQ₁0
    · intro j _; simp [Q₁', hQ₁0]
    · have hQ₁'0 : Q₁' ≠ 0 := fun h ↦ hQ₁0 (by rw [← hQ₁eq, h, mul_zero])
      have hQ₁d : Q₁.natDegree < s := (Polynomial.natDegree_lt_iff_degree_lt hQ₁0).mpr hQ₁deg
      have hmuld := hDm.natDegree_mul' hQ₁'0
      rw [hQ₁eq] at hmuld
      intro j hj
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let H := Q₂ /ₘ P₁'
  let R := Q₂ %ₘ P₁'
  have hQ₂eq : R + P₁' * H = Q₂ := Polynomial.modByMonic_add_div Q₂ P₁'
  have hRdeg : R.degree < P₁'.degree := Polynomial.degree_modByMonic_lt Q₂ hP₁'m
  have hHcoeff : ∀ i, k ≤ i → H.coeff i = 0 := by
    rcases eq_or_ne H 0 with hH0 | hH0
    · intro i _; simp [hH0]
    · have hP₁'H0 : P₁' * H ≠ 0 := mul_ne_zero hP₁'m.ne_zero hH0
      have hP₁'Hd : (P₁' * H).natDegree = (r - k) + H.natDegree := by
        rw [hP₁'m.natDegree_mul' hH0, hP₁'d]
      have hRd : R.degree < (P₁' * H).degree := by
        refine hRdeg.trans_le ?_
        rw [Polynomial.degree_eq_natDegree hP₁'m.ne_zero,
          Polynomial.degree_eq_natDegree hP₁'H0, hP₁'Hd, hP₁'d]
        exact Nat.cast_le.mpr (Nat.le_add_right _ _)
      have hQ₂0 : Q₂ ≠ 0 := fun hQ₂0 ↦ by
        rw [← hQ₂eq, add_eq_zero_iff_eq_neg] at hQ₂0
        exact hRd.ne ((congr_arg Polynomial.degree hQ₂0).trans (Polynomial.degree_neg _))
      have hQ₂d : Q₂.natDegree < r := (Polynomial.natDegree_lt_iff_degree_lt hQ₂0).mpr hQ₂deg
      have hQ₂eq_d : Q₂.natDegree = (P₁' * H).natDegree := by
        rw [← hQ₂eq, add_comm]
        exact Polynomial.natDegree_add_eq_left_of_degree_lt hRd
      intro i hi
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hcop : IsCoprime P₁' Q₁' := by
    refine isCoprime_of_gcd_isUnit (isUnit_iff_dvd_one.mpr ?_)
    have hg1 : D * EuclideanDomain.gcd P₁' Q₁' ∣ EuclideanDomain.gcd P₁ Q₁ :=
      EuclideanDomain.dvd_gcd
        (hP₁eq ▸ mul_dvd_mul_left D (EuclideanDomain.gcd_dvd_left P₁' Q₁'))
        (hQ₁eq ▸ mul_dvd_mul_left D (EuclideanDomain.gcd_dvd_right P₁' Q₁'))
    have hg2 : D * EuclideanDomain.gcd P₁' Q₁' ∣ D * 1 := by
      rw [mul_one]
      exact hg1.trans (associated_normalize (EuclideanDomain.gcd P₁ Q₁)).dvd
    exact (mul_dvd_mul_iff_left hD0).mp hg2
  let S₀ : Set L := Set.range D.coeff ∪ Set.range E'.coeff
  let F := IntermediateField.adjoin K S₀
  have hS₀_alg : ∀ x ∈ S₀, IsAlgebraic K x := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact isAlgebraic_coeff_of_dvd_map hE.ne_zero hDm hDEL i
    · exact isAlgebraic_coeff_of_dvd_map hE.ne_zero hE'm hE'EL i
  have hF_alg : Algebra.IsAlgebraic K F := by
    have hsub : (F.toSubalgebra : Subalgebra K L) = Algebra.adjoin K S₀ :=
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic hS₀_alg
    have hInt : Algebra.IsIntegral K (Algebra.adjoin K S₀) :=
      Algebra.IsIntegral.adjoin fun x hx ↦ (hS₀_alg x hx).isIntegral
    exact Algebra.isAlgebraic_iff_isIntegral.mpr ⟨fun x : F ↦
      (IntermediateField.coe_isIntegral_iff).mp <|
        (isIntegral_algHom_iff (Algebra.adjoin K S₀).val Subtype.val_injective).mpr
          (hInt.isIntegral ⟨x.1, hsub ▸ x.2⟩)⟩
  let ι := Fin (r - k) ⊕ Fin (s - k) ⊕ Fin k
  let g : ι → L :=
    Sum.elim (fun i ↦ P₁'.coeff i) (Sum.elim (fun j ↦ Q₁'.coeff j) (fun i ↦ H.coeff i))
  let S₁ : Set L := Set.range g
  let M := IntermediateField.adjoin F S₁
  have hD_mem : ∀ i, D.coeff i ∈ M := fun i ↦
    M.algebraMap_mem ⟨D.coeff i, IntermediateField.subset_adjoin K S₀ (Or.inl ⟨i, rfl⟩)⟩
  have hE'_mem : ∀ i, E'.coeff i ∈ M := fun i ↦
    M.algebraMap_mem ⟨E'.coeff i, IntermediateField.subset_adjoin K S₀ (Or.inr ⟨i, rfl⟩)⟩
  have hP₁'_mem : ∀ i, P₁'.coeff i ∈ M := fun i ↦ by
    rcases lt_trichotomy i (r - k) with hi | rfl | hi
    · exact IntermediateField.subset_adjoin F S₁ ⟨Sum.inl ⟨i, hi⟩, rfl⟩
    · rw [← hP₁'d, Polynomial.coeff_natDegree, hP₁'m.leadingCoeff]; exact M.one_mem
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP₁'d.symm ▸ hi)]; exact M.zero_mem
  have hQ₁'_mem : ∀ j, Q₁'.coeff j ∈ M := fun j ↦ by
    by_cases hj : j < s - k
    · exact IntermediateField.subset_adjoin F S₁ ⟨Sum.inr (Sum.inl ⟨j, hj⟩), rfl⟩
    · rw [hQ₁'coeff j (not_lt.mp hj)]; exact M.zero_mem
  have hH_mem : ∀ i, H.coeff i ∈ M := fun i ↦ by
    by_cases hi : i < k
    · exact IntermediateField.subset_adjoin F S₁ ⟨Sum.inr (Sum.inr ⟨i, hi⟩), rfl⟩
    · rw [hHcoeff i (not_lt.mp hi)]; exact M.zero_mem
  obtain ⟨P₁M, hP₁M⟩ :=
    exists_poly_map_eq_of_coeff_mem (M := M) M.subtype P₁' fun i ↦ ⟨⟨P₁'.coeff i, hP₁'_mem i⟩, rfl⟩
  obtain ⟨Q₁M, hQ₁M⟩ :=
    exists_poly_map_eq_of_coeff_mem (M := M) M.subtype Q₁' fun j ↦ ⟨⟨Q₁'.coeff j, hQ₁'_mem j⟩, rfl⟩
  obtain ⟨HM, hHM⟩ :=
    exists_poly_map_eq_of_coeff_mem (M := M) M.subtype H fun i ↦ ⟨⟨H.coeff i, hH_mem i⟩, rfl⟩
  obtain ⟨EM, hEM⟩ :=
    exists_poly_map_eq_of_coeff_mem (M := M) M.subtype E' fun i ↦ ⟨⟨E'.coeff i, hE'_mem i⟩, rfl⟩
  have hP₁Mm : P₁M.Monic := M.subtype_injective <| by
    rw [← Polynomial.leadingCoeff_map_of_injective M.subtype_injective, hP₁M, hP₁'m.leadingCoeff,
      map_one]
  have hcopM : IsCoprime P₁M Q₁M := by
    refine isCoprime_of_gcd_isUnit ?_
    have hg_map : IsUnit ((EuclideanDomain.gcd P₁M Q₁M).map M.subtype) :=
      hcop.isUnit_of_dvd'
        (hP₁M ▸ Polynomial.map_dvd M.subtype (EuclideanDomain.gcd_dvd_left P₁M Q₁M))
        (hQ₁M ▸ Polynomial.map_dvd M.subtype (EuclideanDomain.gcd_dvd_right P₁M Q₁M))
    have h0 : EuclideanDomain.gcd P₁M Q₁M ≠ 0 := fun h0 ↦
      not_isUnit_zero (by rwa [h0, Polynomial.map_zero] at hg_map)
    have hdvd1 : (EuclideanDomain.gcd P₁M Q₁M).natDegree = 0 := by
      rw [← Polynomial.natDegree_map_eq_of_injective M.subtype_injective]
      exact Polynomial.natDegree_eq_zero_of_isUnit hg_map
    exact Polynomial.isUnit_iff_degree_eq_zero.mpr
      ((Polynomial.degree_eq_natDegree h0).trans (by simp [hdvd1]))
  obtain ⟨U, V, hUV⟩ := hcopM
  let RM := (-EM * V) %ₘ P₁M
  let WM := EM * U - Q₁M * ((-EM * V) /ₘ P₁M)
  have hRM_eq : Q₁M * RM + EM = P₁M * WM := by
    have hdiv : RM = -EM * V - P₁M * ((-EM * V) /ₘ P₁M) :=
      eq_sub_of_add_eq (Polynomial.modByMonic_add_div (-EM * V) P₁M)
    rw [hdiv]
    linear_combination -EM * hUV
  let R' := RM.map M.subtype
  have hR'deg : R'.degree < P₁'.degree := by
    rw [← hP₁M, Polynomial.degree_map_eq_of_injective M.subtype_injective,
      Polynomial.degree_map_eq_of_injective M.subtype_injective]
    exact Polynomial.degree_modByMonic_lt (-EM * V) hP₁Mm
  have hrel' : P₁' * P₂ - Q₁' * Q₂ = E' := by
    apply mul_left_cancel₀ hD0
    rw [mul_sub, ← mul_assoc, hP₁eq, ← mul_assoc, hQ₁eq, hELeq, hrel]
  have h2 : Q₁' * R' + E' = P₁' * (WM.map M.subtype) := by
    have hm := congr_arg (Polynomial.map M.subtype) hRM_eq
    rwa [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, hQ₁M, hEM, hP₁M] at hm
  have h1 : Q₁' * R + E' = P₁' * (P₂ - Q₁' * H) := by
    calc Q₁' * R + E' = Q₁' * R + (P₁' * P₂ - Q₁' * (R + P₁' * H)) := by rw [← hrel', hQ₂eq]
      _ = P₁' * (P₂ - Q₁' * H) := by ring
  have hR_eq : R = R' := by
    have hdvd : P₁' ∣ Q₁' * (R - R') :=
      ⟨(P₂ - Q₁' * H) - WM.map M.subtype, by linear_combination h1 - h2⟩
    exact sub_eq_zero.mp (Polynomial.eq_zero_of_dvd_of_degree_lt
      (hcop.dvd_of_dvd_mul_left hdvd)
      (lt_of_le_of_lt (Polynomial.degree_sub_le R R') (max_lt hRdeg hR'deg)))
  have hQ₂_mem : ∀ i, Q₂.coeff i ∈ M := fun i ↦ by
    rw [← hQ₂eq, Polynomial.coeff_add, hR_eq, ← hP₁M, ← hHM, ← Polynomial.map_mul]
    exact M.add_mem (by rw [Polynomial.coeff_map]; exact (RM.coeff i).2)
      (by rw [Polynomial.coeff_map]; exact ((P₁M * HM).coeff i).2)
  have hP₂_mem : ∀ i, P₂.coeff i ∈ M := fun i ↦ by
    have hmul : P₁' * (P₂ - Q₁' * H) = P₁' * (WM.map M.subtype) := by rw [← h1, hR_eq, h2]
    have hP₂eq : P₂ = (WM + Q₁M * HM).map M.subtype := by
      rw [Polynomial.map_add, Polynomial.map_mul, hQ₁M, hHM]
      exact sub_eq_iff_eq_add.mp (mul_left_cancel₀ hP₁'m.ne_zero hmul)
    rw [hP₂eq, Polynomial.coeff_map]
    exact ((WM + Q₁M * HM).coeff i).2
  have hv_mem : ∀ w : ChartVar r s, v w ∈ M := by
    rintro ((i | j) | (j | i))
    · have hc : v (varA i) = -(P₁.coeff i) := by
        simp [P₁, polyP₁, apply_ite, Fin.val_inj]
        exact fun h ↦ absurd h i.isLt.ne
      rw [hc, ← hP₁eq, Polynomial.coeff_mul]
      exact M.neg_mem (M.sum_mem fun p _ ↦ M.mul_mem (hD_mem p.1) (hP₁'_mem p.2))
    · have hc : v (varC j) = -(P₂.coeff j) := by
        simp [P₂, polyP₂, apply_ite, Fin.val_inj]
        exact fun h ↦ absurd h j.isLt.ne
      exact hc ▸ M.neg_mem (hP₂_mem j)
    · have hc : v (varB j) = Q₁.coeff j := by
        simp [Q₁, polyQ₁, apply_ite, Fin.val_inj]
      rw [hc, ← hQ₁eq, Polynomial.coeff_mul]
      exact M.sum_mem fun p _ ↦ M.mul_mem (hD_mem p.1) (hQ₁'_mem p.2)
    · have hc : v (varD i) = Q₂.coeff i := by
        simp [Q₂, polyQ₂, apply_ite, Fin.val_inj]
      exact hc ▸ hQ₂_mem i
  have hM_top : M = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := A ⧸ q) x
    have hmem_aeval : ∀ p : MvPolynomial (ChartVar r s) K, MvPolynomial.aeval v p ∈ M := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K F L c]; exact M.algebraMap_mem _
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact M.add_mem hp₁ hp₂
      | mul_X p w hp => rw [map_mul, MvPolynomial.aeval_X]; exact M.mul_mem hp (hv_mem w)
    have hmem_alg : ∀ y : A ⧸ q, algebraMap (A ⧸ q) L y ∈ M := fun y ↦ by
      obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y'
      have hp : algebraMap (A ⧸ q) L (Ideal.Quotient.mk q (Ideal.Quotient.mk (chartIdeal E r s) p)) =
          MvPolynomial.aeval v p := by
        rw [hv_comp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]; rfl
      exact hp ▸ hmem_aeval p
    exact M.div_mem (hmem_alg a) (hmem_alg b)
  have htr_eq : Algebra.trdeg K L = Algebra.trdeg F L := by
    have h := trdeg_add_eq (A := L) K F
    rw [trdeg_eq_zero_iff.mpr hF_alg, zero_add] at h
    exact h.symm
  have htr_M : Algebra.trdeg F L = Algebra.trdeg F M :=
    (AlgEquiv.trdeg_eq ((IntermediateField.equivOfEq hM_top).trans IntermediateField.topEquiv)).symm
  let B := Algebra.adjoin F S₁
  have htr_B : Algebra.trdeg F M = Algebra.trdeg F B := by
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have : FaithfulSMul F B := (faithfulSMul_iff_algebraMap_injective F B).mpr
      (algebraMap F B).injective
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have h := trdeg_add_eq (A := M) F B
    open scoped IntermediateField.algebraAdjoinAdjoin in
    rw [trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic B M), add_zero] at h
    exact h.symm
  let f : MvPolynomial ι F →ₐ[F] B :=
    MvPolynomial.aeval fun i : ι ↦ ⟨g i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hf_comp : B.val.comp f = MvPolynomial.aeval g :=
    MvPolynomial.algHom_ext fun i ↦ by simp [f]
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [show B = Algebra.adjoin F (Set.range g) from rfl,
      Algebra.adjoin_range_eq_range_aeval] at hx
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext (by rw [← Subalgebra.coe_val, ← AlgHom.comp_apply, hf_comp]; exact hp)⟩
  have htr_le : Algebra.trdeg F B ≤ ((r + s : ℕ) : Cardinal.{u}) := by
    have hsurj := lift_trdeg_le_of_surjective f hf_surj
    rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id'] at hsurj
    refine hsurj.trans ?_
    simp only [ι, Cardinal.mk_sum, Cardinal.mk_fin, Cardinal.lift_add, Cardinal.lift_natCast]
    exact_mod_cast (by omega : (r - k) + ((s - k) + k) ≤ r + s)
  exact htr_eq.trans_le ((htr_M.trans htr_B) ▸ htr_le)

theorem ringKrullDim_dpChartRing_field {K : Type u} [Field K] {E : Polynomial K} {r s : ℕ}
    (hE : E.Monic) (hdeg : E.natDegree = r + s) :
    ringKrullDim (DPChartRing E r s) = (r + s : ℕ) := by
  refine le_antisymm ?_ (ringKrullDim_dpChartRing_ge hE hdeg)
  have := (dpChartPresentation E r s).finitePresentation_of_isFinite
  refine iSup_le fun l ↦ ?_
  have h1 : (l.length : WithBot ℕ∞) ≤ (Order.coheight l.head : WithBot ℕ∞) :=
    WithBot.coe_le_coe.mpr Order.length_le_coheight_head
  rw [PrimeSpectrum.coheight_eq_ringKrullDim_quotient,
    Ideal.ringKrullDim_quotient_eq_toNat_trdeg_residueField K] at h1
  refine h1.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr ?_))
  have h := Cardinal.toNat_le_toNat (trdeg_residueField_dpChartRing_le hE hdeg l.head.asIdeal)
    (Cardinal.natCast_lt_aleph0 (n := r + s))
  rwa [Cardinal.toNat_natCast] at h

end Lib.HilbertModularForms.Geometry.DelignePappas
