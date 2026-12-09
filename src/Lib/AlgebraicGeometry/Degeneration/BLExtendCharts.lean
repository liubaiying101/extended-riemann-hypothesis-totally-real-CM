module

public import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
public import Lib.AlgebraicGeometry.Degeneration.SubmersiveHenselLift
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Hensel Lifting of Smooth-Chart Homomorphisms to Thickened Rational Fractions -/

@[expose] public section
noncomputable section
namespace Lib.AlgebraicGeometry.Degeneration
open TauCeti TauCeti.MvPowerSeries

section ResR
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g m_cov : ℕ}

/-- Canonical contractive restriction on unit-radius restricted series over polyannuli. -/
def tateRes {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r) :
    _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) (fun _ : Fin m_cov ↦ 1) →ₐ[K]
      _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g (PolyannulusRadii.unit g)) (fun _ : Fin m_cov ↦ 1) :=
  { restrictedMap (c := fun _ : Fin m_cov ↦ 1) (Polyannulus.restrict hr_unit).toRingHom (C := 1)
      (fun a ↦ by change ‖Polyannulus.restrict hr_unit a‖ ≤ 1 * ‖a‖; rw [one_mul]; exact Polyannulus.norm_restrict_le hr_unit a) with
    commutes' c := by
      change restrictedMap _ _ (algebraMap K (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) _) c) = _
      rw [IsScalarTower.algebraMap_apply K (Polyannulus K g r) (_root_.MvPowerSeries.IsRestricted.subring _),
        IsScalarTower.algebraMap_apply K (Polyannulus K g (PolyannulusRadii.unit g)) (_root_.MvPowerSeries.IsRestricted.subring _), restrictedMap_algebraMap]
      exact congrArg _ ((Polyannulus.restrict hr_unit).commutes c) }

theorem norm_tateRes_le {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r)
    (f : _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) (fun _ : Fin m_cov ↦ 1)) :
    ‖tateRes (K := K) (m_cov := m_cov) hr_unit f‖ ≤ ‖f‖ :=
  norm_restrictedMap_le_of_norm_le _ _ (fun a ↦ Polyannulus.norm_restrict_le hr_unit a) f

@[simp]
theorem tateRes_polynomialToRestricted {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r)
    (p : MvPolynomial (Fin m_cov) (Polyannulus K g r)) :
    tateRes (K := K) hr_unit (polynomialToRestricted (fun _ : Fin m_cov ↦ 1) p) =
      polynomialToRestricted (fun _ : Fin m_cov ↦ 1) (MvPolynomial.map (Polyannulus.restrict hr_unit).toRingHom p) :=
  restrictedMap_polynomialToRestricted _ _ p

/-- Canonical contractive `K`-algebra restriction `R_r →ₐ[K] R₁` on rational fraction algebras. -/
def resR (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g))
    (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g)) {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r) :
    RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r) →ₐ[K]
      RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (tateRes (K := K) (m_cov := m_cov) hr_unit)) fun _ hx ↦
    RingHom.mem_ker.mp <| (rationalIdeal_eq_span _ _).trans_le (Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, map_sub, map_mul]
      have hC (a : Polyannulus K g r) : tateRes (K := K) (m_cov := m_cov) hr_unit (algebraMap (Polyannulus K g r)
          (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) (fun _ : Fin m_cov ↦ 1)) a) =
          algebraMap (Polyannulus K g (PolyannulusRadii.unit g)) _ (Polyannulus.restrict hr_unit a) := by
        change restrictedMap _ _ (algebraMap _ _ _) = _; rw [restrictedMap_algebraMap]; rfl
      have hX : tateRes (K := K) (m_cov := m_cov) hr_unit ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩ =
          ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩ := by
        simpa [polynomialToRestricted_X] using tateRes_polynomialToRestricted (K := K) hr_unit (MvPolynomial.X i)
      rw [hC, hC, hX, restrict_laurentTrunc, restrict_laurentTrunc, Ideal.Quotient.mk_algebraMap, Ideal.Quotient.mk_algebraMap, RationalFraction.mk_X, RationalFraction.algebraMap_mul_ratio, sub_self])) hx

@[simp] theorem resR_mk (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g))
    (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g)) {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r) (x) :
    resR S₀ g₀ f₀ hr_unit (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (tateRes (K := K) (m_cov := m_cov) hr_unit x) := rfl

theorem norm_resR_le (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g))
    (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g)) {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r)
    (x : RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r)) : ‖resR S₀ g₀ f₀ hr_unit x‖ ≤ ‖x‖ := by
  let f : _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) (fun _ : Fin m_cov ↦ 1) →+*
      RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)) :=
    ((Ideal.Quotient.mkₐ K _).comp (tateRes (K := K) (m_cov := m_cov) hr_unit)).toRingHom
  have hf : ∀ a ∈ rationalIdeal (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r), f a = 0 := fun a ha ↦ by
    change resR S₀ g₀ f₀ hr_unit (Ideal.Quotient.mk _ a) = 0; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  change ‖Ideal.Quotient.lift _ f hf x‖ ≤ ‖x‖
  exact (Ideal.Quotient.norm_lift_apply_le _ f hf (C := 1) (fun a ↦ by rw [one_mul]; exact (Ideal.Quotient.norm_mk_le_norm _ _).trans (norm_tateRes_le hr_unit a)) x).trans_eq (one_mul _)

end ResR

section Helpers
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

private lemma exists_common_laurentTrunc {ι : Type*} [Fintype ι] (f : ι → Polyannulus K g (PolyannulusRadii.unit g)) {η : ℝ} (hη : 0 < η) :
    ∃ S : Finset (Fin g → ℤ), ∀ i : ι, ‖f i - laurentTrunc S (f i) (PolyannulusRadii.unit g)‖ < η := by
  classical
  have h (s : Finset ι) : ∃ S, ∀ i ∈ s, ‖f i - laurentTrunc S (f i) (PolyannulusRadii.unit g)‖ < η := by
    induction s using Finset.induction_on with
    | empty => exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a _ _ ih =>
      obtain ⟨S₁, hS₁⟩ := ih; obtain ⟨S₂, hS₂⟩ := exists_finset_norm_sub_laurentTrunc_lt (f a) hη
      exact ⟨S₁ ∪ S₂, fun i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ (norm_sub_laurentTrunc_mono Finset.subset_union_right _).trans_lt hS₂)
        fun h ↦ (norm_sub_laurentTrunc_mono Finset.subset_union_left _).trans_lt (hS₁ i h)⟩
  exact let ⟨S, hS⟩ := h Finset.univ; ⟨S, fun i ↦ hS i (Finset.mem_univ i)⟩

private lemma exists_common_delta_laurentTrunc {ι : Type*} [Fintype ι] (S : ι → Finset (Fin g → ℤ))
    (f : ι → Polyannulus K g (PolyannulusRadii.unit g)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii g), (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) →
      ∀ i : ι, ‖laurentTrunc (S i) (f i) r‖ ≤ ‖laurentTrunc (S i) (f i) (PolyannulusRadii.unit g)‖ + ε := by
  classical
  have h (s : Finset ι) : ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii g), (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) →
      ∀ i ∈ s, ‖laurentTrunc (S i) (f i) r‖ ≤ ‖laurentTrunc (S i) (f i) (PolyannulusRadii.unit g)‖ + ε := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | insert a _ _ ih =>
      obtain ⟨δ₁, hδ₁, h₁⟩ := ih; obtain ⟨δ₂, hδ₂, h₂⟩ := exists_delta_norm_laurentTrunc_le (S a) (f a) hε
      refine ⟨max δ₁ δ₂, ⟨lt_max_of_lt_left hδ₁.1, max_lt hδ₁.2 hδ₂.2⟩, fun r hr i hi ↦ (Finset.mem_insert.mp hi).elim
        (fun h ↦ h ▸ h₂ r fun j ↦ ⟨(le_max_right _ _).trans (hr j).1, (hr j).2.trans (inv_anti₀ hδ₂.1 (le_max_right _ _))⟩)
        fun h ↦ h₁ r (fun j ↦ ⟨(le_max_left _ _).trans (hr j).1, (hr j).2.trans (inv_anti₀ hδ₁.1 (le_max_left _ _))⟩) i h⟩
  exact let ⟨δ, hδ, hle⟩ := h Finset.univ; ⟨δ, hδ, fun r hr i ↦ hle r hr i (Finset.mem_univ i)⟩

private def laurentSubalg (r : PolyannulusRadii g) : Subalgebra K (Polyannulus K g r) where
  carrier := {f | ∃ S : Finset (Fin g → ℤ), ∀ m ∉ S, f.coeff m = 0}
  zero_mem' := ⟨∅, fun _ _ ↦ rfl⟩
  add_mem' := by classical rintro a b ⟨Sa, hSa⟩ ⟨Sb, hSb⟩; exact ⟨Sa ∪ Sb, fun m hm ↦ by rw [Finset.mem_union, not_or] at hm; simp [hSa m hm.1, hSb m hm.2]⟩
  mul_mem' := by classical rintro a b ⟨Sa, hSa⟩ ⟨Sb, hSb⟩; exact ⟨Finset.image₂ (· + ·) Sa Sb, fun m hm ↦ by
    rw [Polyannulus.mul_coeff]; refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : x ∈ Sa; · exact by simp [hSb (m - x) (fun h ↦ hm (Finset.mem_image₂.mpr ⟨x, hx, m - x, h, add_sub_cancel x m⟩))]
    · exact by simp [hSa x hx]⟩
  algebraMap_mem' c := ⟨{0}, fun m hm ↦ by simp [Polyannulus.algebraMap_eq_monomial, Finset.mem_singleton.not.mp hm]⟩

private lemma hasLaurentCoeffs_aeval {σ τ : Type*} {r : PolyannulusRadii g}
    (f : τ → MvPolynomial σ (Polyannulus K g r)) (hf : ∀ j α, (f j).coeff α ∈ laurentSubalg r) (Q : MvPolynomial τ K) :
    ∀ α, (MvPolynomial.aeval f Q).coeff α ∈ laurentSubalg r := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => intro α; rw [MvPolynomial.aeval_C, IsScalarTower.algebraMap_apply K (Polyannulus K g r), MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]; split_ifs; exacts [Subalgebra.algebraMap_mem _ c, Subalgebra.zero_mem _]
  | add _ _ hp hq => intro α; simp only [map_add]; exact Subalgebra.add_mem _ (hp α) (hq α)
  | mul_X _ j hp => intro α; rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]; exact Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.mul_mem _ (hp x.1) (hf j x.2)

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma continuous_mvPolynomial_aeval {A : Type*} [NormedCommRing A] [NormedAlgebra K A] {k : ℕ} (p : MvPolynomial (Fin k) K) :
    Continuous (fun x : Fin k → A ↦ MvPolynomial.aeval x p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp only [MvPolynomial.aeval_C]; exact continuous_const
  | add _ _ hp hq => simp only [map_add]; exact hp.add hq
  | mul_X _ j hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul (continuous_apply j)

end Helpers

section PolyLift
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g m_cov : ℕ}

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma haeval_poly {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] {k : ℕ} (f : Fin k → A) (φ : A →ₐ[K] B) (p : MvPolynomial (Fin k) K) :
    φ (MvPolynomial.aeval f p) = MvPolynomial.aeval (fun j ↦ φ (f j)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.aeval_C, AlgHom.commutes] | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂] | mul_X _ j h₁ => simp only [map_mul, MvPolynomial.aeval_X, h₁]

private lemma exists_thick_poly_lift_aux
    (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g)) (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g))
    {k q : ℕ} (z : Fin k → RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)))
    (Q : Fin q → MvPolynomial (Fin k) K) (hQ : ∀ l : Fin q, MvPolynomial.aeval z (Q l) = 0) :
    letI : IsClosed (rationalIdeal (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g (PolyannulusRadii.unit g)) (fun _ : Fin m_cov ↦ 1))) :=
      ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
    ∃ M ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) → IsAffinoidAlgebra K (Polyannulus K g r) →
        ∃ z_r : Fin k → RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r),
          (∀ j, ‖z j - resR S₀ g₀ f₀ hr_unit (z_r j)‖ < ε) ∧ (∀ j, ‖z_r j‖ ≤ M) ∧ (∀ l, ‖MvPolynomial.aeval z_r (Q l)‖ < ε) := by
  classical
  let P₁ := Polyannulus K g (PolyannulusRadii.unit g); let Tate₁ := _root_.MvPowerSeries.IsRestricted.subring (R := P₁) (fun _ : Fin m_cov ↦ 1)
  let g₁ : P₁ := laurentTrunc S₀ g₀ (PolyannulusRadii.unit g); let f₁ : Fin m_cov → P₁ := fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)
  have : IsClosed (rationalIdeal g₁ f₁ : Set Tate₁) := ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
  choose F hF using fun j : Fin k ↦ Ideal.Quotient.mk_surjective (z j)
  have hH_exists (l : Fin q) : ∃ H : Fin m_cov → Tate₁, ∑ i : Fin m_cov, H i * (algebraMap P₁ Tate₁ g₁ *
      ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩ - algebraMap P₁ Tate₁ (f₁ i)) = MvPolynomial.aeval F (Q l) := by
    have hl : MvPolynomial.aeval F (Q l) ∈ rationalIdeal g₁ f₁ := by
      have hFz : (fun i ↦ Ideal.Quotient.mkₐ K (rationalIdeal g₁ f₁) (F i)) = z := funext hF
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk K, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hFz, hQ l]
    rw [rationalIdeal_eq_span, Ideal.mem_span_range_iff_exists_fun] at hl; exact let ⟨H, hH⟩ := hl; ⟨H, by simpa only [smul_eq_mul] using hH⟩
  choose H hH using hH_exists
  let M : ℝ := 2 + ∑ j : Fin k, ‖F j‖; refine ⟨M, by positivity, fun {ε} hε ↦ ?_⟩
  let gen₁ (i : Fin m_cov) : Tate₁ := algebraMap P₁ _ g₁ * ⟨_root_.MvPowerSeries.X i, _root_.MvPowerSeries.isRestricted_X _ i⟩ - algebraMap P₁ _ (f₁ i)
  let Φ (p : (Fin k → Tate₁) × (Fin q → Fin m_cov → Tate₁)) (l : Fin q) : Tate₁ := MvPolynomial.aeval p.1 (Q l) - ∑ i : Fin m_cov, p.2 l i * gen₁ i
  have hΦ0 (l : Fin q) : Φ (F, H) l = 0 := by simp [Φ, gen₁, hH l, sub_self]
  have hΦ_sum (l : Fin q) (s : Finset (Fin m_cov)) : Continuous (fun p : (Fin k → Tate₁) × (Fin q → Fin m_cov → Tate₁) ↦ ∑ i ∈ s, p.2 l i * gen₁ i) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((continuous_apply a).comp ((continuous_apply l).comp (continuous_snd : Continuous fun p : (Fin k → Tate₁) × (Fin q → Fin m_cov → Tate₁) ↦ p.2))).mul continuous_const).add ih
  have hΦ_cont : Continuous Φ := continuous_pi fun l ↦ ((continuous_mvPolynomial_aeval (Q l)).comp continuous_fst).sub (hΦ_sum l Finset.univ)
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont.continuousAt (ε / 2) (half_pos hε)
  let η' := min (min η ε) 1; have hη' : 0 < η' := lt_min (lt_min hη hε) one_pos
  let G : (Fin k ⊕ (Fin q × Fin m_cov)) → Tate₁ := Sum.elim F (fun p ↦ H p.1 p.2)
  choose nG hnG using fun u ↦ ((tendsto_truncTotal_atTop (G u)).eventually (Metric.ball_mem_nhds (G u) hη')).exists
  let PG_raw (u) : MvPolynomial (Fin m_cov) P₁ := _root_.MvPowerSeries.truncTotal (nG u) (G u : _root_.MvPowerSeries (Fin m_cov) P₁)
  obtain ⟨S', hS'⟩ := exists_common_laurentTrunc (fun p : Σ u, (PG_raw u).support ↦ (PG_raw p.1).coeff p.2.1) hη'
  let PG (r : PolyannulusRadii g) (u) : MvPolynomial (Fin m_cov) (Polyannulus K g r) :=
    ∑ α ∈ (PG_raw u).support, MvPolynomial.monomial α (laurentTrunc S' ((PG_raw u).coeff α) r)
  let G'_1 (u) : Tate₁ := polynomialToRestricted (fun _ : Fin m_cov ↦ 1) (PG (PolyannulusRadii.unit g) u)
  have hG'_err (u) : ‖G'_1 u - G u‖ < η' := by
    have hP : ‖polynomialToRestricted (fun _ : Fin m_cov ↦ 1) (PG_raw u) - G'_1 u‖ < η' := by
      rw [← map_sub, _root_.MvPowerSeries.norm_lt_iff]; intro β
      have hsub : (PG_raw u - PG (PolyannulusRadii.unit g) u).coeff β = (PG_raw u).coeff β - (PG (PolyannulusRadii.unit g) u).coeff β := rfl
      simp only [coe_polynomialToRestricted, MvPolynomial.coeff_coe, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, hsub, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, PG]
      by_cases hβ : β ∈ (PG_raw u).support
      · simpa only [Finset.sum_ite_eq', hβ, ↓reduceIte] using hS' ⟨u, ⟨β, hβ⟩⟩
      · simp only [MvPolynomial.notMem_support_iff.mp hβ, Finset.sum_ite_eq', hβ, ↓reduceIte, sub_self, norm_zero, hη']
    rw [show G'_1 u - G u = (polynomialToRestricted (fun _ ↦ 1) (PG_raw u) - G u) + -(polynomialToRestricted (fun _ ↦ 1) (PG_raw u) - G'_1 u) by abel]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rw [← dist_eq_norm]; exact hnG u) (by rwa [norm_neg]))
  let F'_1 (j : Fin k) := G'_1 (.inl j); let H'_1 (l : Fin q) (i : Fin m_cov) := G'_1 (.inr (l, i))
  have hΦ_small : ‖Φ (F'_1, H'_1)‖ < ε / 2 := by
    have h0 : Φ (F, H) = 0 := funext hΦ0
    have hdist : dist (F'_1, H'_1) (F, H) < η := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, max_lt_iff]
      refine ⟨(pi_norm_lt_iff hη).mpr fun j ↦ (hG'_err (.inl j)).trans_le ((min_le_left _ _).trans (min_le_left _ _)),
        (pi_norm_lt_iff hη).mpr fun l ↦ (pi_norm_lt_iff hη).mpr fun i ↦ (hG'_err (.inr (l, i))).trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    have h := hη_ball hdist; rwa [h0, dist_zero_right] at h
  let Epoly (r : PolyannulusRadii g) (l : Fin q) : MvPolynomial (Fin m_cov) (Polyannulus K g r) :=
    MvPolynomial.aeval (fun j ↦ PG r (.inl j)) (Q l) - ∑ i : Fin m_cov, PG r (.inr (l, i)) * (MvPolynomial.C (laurentTrunc S₀ g₀ r) * MvPolynomial.X i - MvPolynomial.C (laurentTrunc S₀ (f₀ i) r))
  let φ₁ : MvPolynomial (Fin m_cov) P₁ →ₐ[K] Tate₁ := (polynomialToRestricted (fun _ : Fin m_cov ↦ 1) : MvPolynomial (Fin m_cov) P₁ →ₐ[P₁] Tate₁).restrictScalars K
  have hEpoly_1 (l : Fin q) : φ₁ (Epoly (PolyannulusRadii.unit g) l) = Φ (F'_1, H'_1) l := by
    change φ₁ (MvPolynomial.aeval (fun j ↦ PG (PolyannulusRadii.unit g) (.inl j)) (Q l) - _) = MvPolynomial.aeval F'_1 (Q l) - ∑ i, H'_1 l i * gen₁ i
    rw [map_sub, map_sum, haeval_poly _ φ₁ (Q l)]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [φ₁, AlgHom.coe_restrictScalars', map_mul, map_sub, MvPolynomial.algHom_C, polynomialToRestricted_X, gen₁]; rfl
  have hPG_laurent (u) (α) : (PG (PolyannulusRadii.unit g) u).coeff α ∈ laurentSubalg (PolyannulusRadii.unit g) := by
    rw [MvPolynomial.coeff_sum]; exact Subalgebra.sum_mem _ fun β _ ↦ by rw [MvPolynomial.coeff_monomial]; split_ifs; exacts [⟨S', fun m hm ↦ by simp [laurentTrunc_coeff, hm]⟩, Subalgebra.zero_mem _]
  have hE_laurent (l : Fin q) (α) : (Epoly (PolyannulusRadii.unit g) l).coeff α ∈ laurentSubalg (PolyannulusRadii.unit g) := by
    change (MvPolynomial.aeval (fun j ↦ PG (PolyannulusRadii.unit g) (.inl j)) (Q l) - _).coeff α ∈ _
    rw [show ∀ p q : MvPolynomial (Fin m_cov) P₁, (p - q).coeff α = p.coeff α - q.coeff α from fun _ _ ↦ rfl]
    refine Subalgebra.sub_mem _ (hasLaurentCoeffs_aeval _ (fun j ↦ hPG_laurent (.inl j)) (Q l) α) ?_
    rw [MvPolynomial.coeff_sum]; refine Subalgebra.sum_mem _ fun i _ ↦ ?_; rw [MvPolynomial.coeff_mul]
    refine Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.mul_mem _ (hPG_laurent (.inr (l, i)) x.1) ?_
    have hC (S : Finset (Fin g → ℤ)) (f : P₁) (β) : (MvPolynomial.C (σ := Fin m_cov) (laurentTrunc S f (PolyannulusRadii.unit g))).coeff β ∈ laurentSubalg (PolyannulusRadii.unit g) := by
      rw [MvPolynomial.coeff_C]; split_ifs; exacts [⟨S, fun m hm ↦ by simp [laurentTrunc_coeff, hm]⟩, Subalgebra.zero_mem _]
    have hX (β) : (MvPolynomial.X (R := P₁) i).coeff β ∈ laurentSubalg (PolyannulusRadii.unit g) := by
      rw [MvPolynomial.coeff_X]; split_ifs; exacts [Subalgebra.algebraMap_mem _ 1, Subalgebra.zero_mem _]
    rw [show ∀ p q : MvPolynomial (Fin m_cov) P₁, (p - q).coeff x.2 = p.coeff x.2 - q.coeff x.2 from fun _ _ ↦ rfl, MvPolynomial.coeff_mul]
    exact Subalgebra.sub_mem _ (Subalgebra.sum_mem _ fun y _ ↦ Subalgebra.mul_mem _ (hC S₀ g₀ y.1) (hX y.2)) (hC S₀ (f₀ i) x.2)
  choose S_E hS_E using hE_laurent
  obtain ⟨δ_E, hδ_E, hδ_E_le⟩ := exists_common_delta_laurentTrunc (fun p : Σ l : Fin q, (Epoly (PolyannulusRadii.unit g) l).support ↦ S_E p.1 p.2.1) (fun p ↦ (Epoly (PolyannulusRadii.unit g) p.1).coeff p.2.1) (half_pos hε)
  obtain ⟨δ_F, hδ_F, hδ_F_le⟩ := exists_common_delta_laurentTrunc (fun _ : Σ j : Fin k, (PG_raw (.inl j)).support ↦ S') (fun p ↦ (PG_raw (.inl p.1)).coeff p.2.1) one_pos
  refine ⟨max δ_E δ_F, ⟨lt_max_of_lt_left hδ_E.1, max_lt hδ_E.2 hδ_F.2⟩, fun r hr_unit hr_δ hr_aff ↦ ?_⟩
  let P_r := Polyannulus K g r; let Tate_r := _root_.MvPowerSeries.IsRestricted.subring (R := P_r) (fun _ : Fin m_cov ↦ 1)
  let g_r := laurentTrunc S₀ g₀ r; let f_r : Fin m_cov → P_r := fun i ↦ laurentTrunc S₀ (f₀ i) r
  have : IsClosed (rationalIdeal g_r f_r : Set Tate_r) := (hr_aff.isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
  let z_r (j : Fin k) : RationalFraction g_r f_r := Ideal.Quotient.mk (rationalIdeal g_r f_r) (polynomialToRestricted (fun _ : Fin m_cov ↦ 1) (PG r (.inl j)))
  have hPG_map (u) : MvPolynomial.map (Polyannulus.restrict hr_unit).toRingHom (PG r u) = PG (PolyannulusRadii.unit g) u := by
    simp only [PG, map_sum, MvPolynomial.map_monomial]; exact Finset.sum_congr rfl fun α _ ↦ congrArg (MvPolynomial.monomial α) (by change Polyannulus.restrict hr_unit (laurentTrunc S' ((PG_raw u).coeff α) r) = _; rw [restrict_laurentTrunc])
  refine ⟨z_r, fun j ↦ ?_, fun j ↦ ?_, fun l ↦ ?_⟩
  · have hres_eq : resR S₀ g₀ f₀ hr_unit (z_r j) = Ideal.Quotient.mk (rationalIdeal g₁ f₁) (F'_1 j) := by rw [resR_mk, tateRes_polynomialToRestricted, hPG_map (.inl j)]
    rw [← hF j, hres_eq, ← map_sub, show F j - F'_1 j = -(F'_1 j - F j) by abel, map_neg, norm_neg]
    exact (Ideal.Quotient.norm_mk_le_norm _ _).trans_lt ((hG'_err (.inl j)).trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  · refine (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun α ↦ ?_)
    simp only [coe_polynomialToRestricted, MvPolynomial.coeff_coe, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, PG, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hα : α ∈ (PG_raw (.inl j)).support
    · simp only [Finset.sum_ite_eq', hα, ↓reduceIte]
      have hF1 : ‖F'_1 j‖ ≤ 1 + ‖F j‖ := by
        rw [show F'_1 j = F j + (F'_1 j - F j) by abel]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_add_of_nonneg_left zero_le_one) (((hG'_err (.inl j)).le.trans (min_le_right _ _)).trans (le_add_of_nonneg_right (norm_nonneg _))))
      have h1 : ‖laurentTrunc S' ((PG_raw (.inl j)).coeff α) (PolyannulusRadii.unit g)‖ ≤ 1 + ‖F j‖ := by
        have hle := (_root_.MvPowerSeries.norm_coeff_le_norm (F'_1 j) α).trans hF1
        simpa only [F'_1, G'_1, PG, coe_polynomialToRestricted, MvPolynomial.coeff_coe, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq', hα, ↓reduceIte] using hle
      have hrF := hδ_F_le r (fun i ↦ ⟨(le_max_right _ _).trans (hr_δ i).1, (hr_δ i).2.trans (inv_anti₀ hδ_F.1 (le_max_right _ _))⟩) ⟨j, ⟨α, hα⟩⟩
      linarith [Finset.single_le_sum (fun j' _ ↦ norm_nonneg (F j')) (Finset.mem_univ j)]
    · simp only [Finset.sum_ite_eq', hα, ↓reduceIte, norm_zero]; positivity
  · have hE_map : MvPolynomial.map (Polyannulus.restrict hr_unit).toRingHom (Epoly r l) = Epoly (PolyannulusRadii.unit g) l := by
      simp only [Epoly, map_sub, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]; congr 1
      · change (MvPolynomial.mapAlgHom (Polyannulus.restrict hr_unit)) (MvPolynomial.aeval (fun j ↦ PG r (.inl j)) (Q l)) = _
        rw [haeval_poly]; exact congrArg (fun f ↦ MvPolynomial.aeval f (Q l)) (funext fun j ↦ hPG_map (.inl j))
      · refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1; · exact hPG_map (.inr (l, i))
        · change MvPolynomial.C ((Polyannulus.restrict hr_unit) g_r) * MvPolynomial.X i - MvPolynomial.C ((Polyannulus.restrict hr_unit) (f_r i)) = _; rw [restrict_laurentTrunc, restrict_laurentTrunc]
    let φ_r : MvPolynomial (Fin m_cov) P_r →ₐ[K] RationalFraction g_r f_r :=
      (Ideal.Quotient.mkₐ K _).comp ((polynomialToRestricted (fun _ : Fin m_cov ↦ 1) : MvPolynomial (Fin m_cov) P_r →ₐ[P_r] Tate_r).restrictScalars K)
    have hE_mk : Ideal.Quotient.mk (rationalIdeal g_r f_r) (polynomialToRestricted (fun _ : Fin m_cov ↦ 1) (Epoly r l)) = MvPolynomial.aeval z_r (Q l) := by
      change φ_r (MvPolynomial.aeval (fun j ↦ PG r (.inl j)) (Q l) - _) = _; rw [map_sub, map_sum, haeval_poly _ φ_r (Q l)]
      refine sub_eq_self.mpr (Finset.sum_eq_zero fun i _ ↦ ?_)
      rw [map_mul, show φ_r (MvPolynomial.C g_r * MvPolynomial.X i - MvPolynomial.C (f_r i)) = 0 from by
        simp only [φ_r, AlgHom.comp_apply, AlgHom.coe_restrictScalars', Ideal.Quotient.mkₐ_eq_mk, map_sub, map_mul, MvPolynomial.algHom_C, polynomialToRestricted_X]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (by rw [rationalIdeal_eq_span]; exact Ideal.subset_span ⟨i, rfl⟩), mul_zero]
    rw [← hE_mk]; refine (Ideal.Quotient.norm_mk_le_norm _ _).trans_lt (_root_.MvPowerSeries.norm_lt_iff.mpr fun α ↦ ?_)
    simp only [coe_polynomialToRestricted, MvPolynomial.coeff_coe, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one]
    have hcoeff_eq : Polyannulus.restrict hr_unit ((Epoly r l).coeff α) = (Epoly (PolyannulusRadii.unit g) l).coeff α := by
      change (Polyannulus.restrict hr_unit).toRingHom ((Epoly r l).coeff α) = _; rw [← MvPolynomial.coeff_map, hE_map]
    by_cases hα : α ∈ (Epoly (PolyannulusRadii.unit g) l).support
    · have hlaurent : (Epoly r l).coeff α = laurentTrunc (S_E l α) ((Epoly (PolyannulusRadii.unit g) l).coeff α) r := Polyannulus.ext fun m ↦ by
        rw [laurentTrunc_coeff, ← Polyannulus.restrict_coeff hr_unit ((Epoly r l).coeff α) m, hcoeff_eq]; split_ifs with hm <;> first | rfl | exact hS_E l α m hm
      have hlaurent1 : laurentTrunc (S_E l α) ((Epoly (PolyannulusRadii.unit g) l).coeff α) (PolyannulusRadii.unit g) = (Epoly (PolyannulusRadii.unit g) l).coeff α :=
        Polyannulus.ext fun m ↦ by rw [laurentTrunc_coeff]; split_ifs with hm <;> first | rfl | exact (hS_E l α m hm).symm
      have h1_lt : ‖laurentTrunc (S_E l α) ((Epoly (PolyannulusRadii.unit g) l).coeff α) (PolyannulusRadii.unit g)‖ < ε / 2 := by
        have h0 : ‖(Epoly (PolyannulusRadii.unit g) l).coeff α‖ ≤ ‖φ₁ (Epoly (PolyannulusRadii.unit g) l)‖ := by
          simpa only [φ₁, AlgHom.coe_restrictScalars', coe_polynomialToRestricted, MvPolynomial.coeff_coe] using _root_.MvPowerSeries.norm_coeff_le_norm (φ₁ (Epoly (PolyannulusRadii.unit g) l)) α
        rw [hEpoly_1 l] at h0; rw [hlaurent1]; exact h0.trans_lt ((norm_le_pi_norm (Φ (F'_1, H'_1)) l).trans_lt hΦ_small)
      rw [hlaurent]; linarith [hδ_E_le r (fun i ↦ ⟨(le_max_left _ _).trans (hr_δ i).1, (hr_δ i).2.trans (inv_anti₀ hδ_E.1 (le_max_left _ _))⟩) ⟨l, ⟨α, hα⟩⟩]
    · have h0r : (Epoly r l).coeff α = 0 := Polyannulus.restrict_injective hr_unit (by rw [hcoeff_eq, MvPolynomial.notMem_support_iff.mp hα, map_zero]); rw [h0r, norm_zero]; exact hε

/-- **Polynomial quotient-norm continuity lemma**: given a tuple `z` in `R₁` satisfying polynomial equations `Q l (z) = 0`,
there exist `M ≥ 0` and `δ' ∈ (0, 1)` such that for every thickened `r` within `δ'` of `unit g`, `z` lifts to `z_r` in `R_r`
with `‖z - resR z_r‖ < ε`, `‖z_r‖ ≤ M`, and `‖Q l (z_r)‖ < ε` in `R_r`'s quotient norm. -/
theorem exists_thick_poly_lift_small_quotNorm
    (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g)) (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g))
    {k q : ℕ} (z : Fin k → RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)))
    (Q : Fin q → MvPolynomial (Fin k) K) (hQ : ∀ l : Fin q, MvPolynomial.aeval z (Q l) = 0) {ε : ℝ} (hε : 0 < ε) :
    letI : IsClosed (rationalIdeal (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g (PolyannulusRadii.unit g)) (fun _ : Fin m_cov ↦ 1))) :=
      ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
    ∃ M ≥ 0, ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) → IsAffinoidAlgebra K (Polyannulus K g r) →
        ∃ z_r : Fin k → RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r),
          (∀ j, ‖z j - resR S₀ g₀ f₀ hr_unit (z_r j)‖ < ε) ∧ (∀ j, ‖z_r j‖ ≤ M) ∧ (∀ l, ‖MvPolynomial.aeval z_r (Q l)‖ < ε) :=
  let ⟨M, hM, hrest⟩ := exists_thick_poly_lift_aux S₀ g₀ f₀ z Q hQ; let ⟨δ', hδ', h⟩ := hrest hε; ⟨M, hM, δ', hδ', h⟩

end PolyLift
section SmoothChartLift
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {g m_cov : ℕ}
private def chartEquiv (d m : ℕ) : (Fin d ⊕ Fin m ⊕ (Fin m × Fin m)) ≃ Fin (d + m + m * m) :=
  ((Equiv.refl (Fin d)).sumCongr ((Equiv.refl (Fin m)).sumCongr finProdFinEquiv)).trans <| (Equiv.sumAssoc (Fin d) (Fin m) (Fin (m * m))).symm.trans ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv)

/-- **Smooth-chart Hensel lifting to thickened rational fractions**: any `K`-algebra homomorphism `ψ : S →ₐ[K] R₁` from a
`StandardSmoothChart K S d m` lifts to an exact `K`-algebra homomorphism `ψ_r : S →ₐ[K] R_r` for all `r` sufficiently close
to `unit g`, staying `ε`-close to `ψ` after restriction and uniformly bounded in `R_r`'s quotient norm. -/
theorem exists_thick_algHom_lift_of_standardSmoothChart
    (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g)) (f₀ : Fin m_cov → Polyannulus K g (PolyannulusRadii.unit g))
    {S : Type*} [CommRing S] [Algebra K S] {d m : ℕ} (C : StandardSmoothChart K S d m)
    (ψ : S →ₐ[K] RationalFraction (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g))) :
    letI : IsClosed (rationalIdeal (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g (PolyannulusRadii.unit g)) (fun _ : Fin m_cov ↦ 1))) :=
      ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
    ∃ M ≥ 0, ∀ {ε : ℝ}, 0 < ε → ∃ δ' ∈ Set.Ioo (0 : ℝ) 1,
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) → IsAffinoidAlgebra K (Polyannulus K g r) →
        ∃ ψ_r : S →ₐ[K] RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r),
          (∀ j : Fin d, ‖ψ (C.evalHom (.X (.inl j))) - resR S₀ g₀ f₀ hr_unit (ψ_r (C.evalHom (.X (.inl j))))‖ < ε ∧ ‖ψ_r (C.evalHom (.X (.inl j)))‖ ≤ M) ∧
          (∀ k : Fin m, ‖ψ (C.evalHom (.X (.inr k))) - resR S₀ g₀ f₀ hr_unit (ψ_r (C.evalHom (.X (.inr k))))‖ < ε ∧ ‖ψ_r (C.evalHom (.X (.inr k)))‖ ≤ M) := by
  classical
  let P₁ := Polyannulus K g (PolyannulusRadii.unit g); let g₁ : P₁ := laurentTrunc S₀ g₀ (PolyannulusRadii.unit g); let f₁ : Fin m_cov → P₁ := fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)
  have : IsClosed (rationalIdeal g₁ f₁ : Set (_root_.MvPowerSeries.IsRestricted.subring (R := P₁) (fun _ : Fin m_cov ↦ 1))) := ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
  let eV := chartEquiv d m; let J_S : Matrix (Fin m) (Fin m) S := Matrix.of fun i j ↦ C.evalHom (MvPolynomial.pderiv (.inr j) (C.P i))
  have hJ_unit : IsUnit J_S := by
    have hJ_eq : J_S = C.evalHom.toRingHom.mapMatrix (Matrix.of fun i j : Fin m ↦ MvPolynomial.pderiv (.inr j) (C.P i)) := Matrix.ext fun _ _ ↦ rfl
    rw [Matrix.isUnit_iff_isUnit_det, hJ_eq, ← RingHom.map_det]; exact C.jacDet_isUnit
  obtain ⟨Jinv_S, hJinv_S⟩ := isUnit_iff_exists_inv'.mp hJ_unit
  let w : Fin (d + m + m * m) → RationalFraction g₁ f₁ := fun idx ↦ match eV.symm idx with
    | .inl j => ψ (C.evalHom (.X (.inl j))) | .inr (.inl k) => ψ (C.evalHom (.X (.inr k))) | .inr (.inr (a, b)) => ψ (Jinv_S a b)
  let eQ : (Fin m ⊕ (Fin m × Fin m)) ≃ Fin (m + m * m) := ((Equiv.refl (Fin m)).sumCongr finProdFinEquiv).trans finSumFinEquiv
  let varXZ : Fin d ⊕ Fin m → MvPolynomial (Fin (d + m + m * m)) K := Sum.elim (fun j ↦ MvPolynomial.X (eV (.inl j))) (fun k ↦ MvPolynomial.X (eV (.inr (.inl k))))
  let Q : Fin (m + m * m) → MvPolynomial (Fin (d + m + m * m)) K := fun idx ↦ match eQ.symm idx with
    | .inl i => MvPolynomial.aeval varXZ (C.P i) | .inr (a, b) => (∑ c : Fin m, MvPolynomial.X (eV (.inr (.inr (a, c)))) * MvPolynomial.aeval varXZ (MvPolynomial.pderiv (.inr b) (C.P c))) - (if a = b then 1 else 0)
  have hw_aeval : (fun i ↦ MvPolynomial.aeval w (varXZ i)) = Sum.elim (fun j ↦ ψ (C.evalHom (.X (.inl j)))) (fun k ↦ ψ (C.evalHom (.X (.inr k)))) := by ext (j | k) <;> simp [varXZ, w]
  have hcomp : ψ.comp C.evalHom = MvPolynomial.aeval (Sum.elim (fun j ↦ ψ (C.evalHom (.X (.inl j)))) (fun k ↦ ψ (C.evalHom (.X (.inr k))))) := by apply MvPolynomial.algHom_ext; rintro (j | k) <;> simp
  have hQ0 (l : Fin (m + m * m)) : MvPolynomial.aeval w (Q l) = 0 := by
    rcases hql : eQ.symm l with i | ⟨a, b⟩
    · simp only [Q, hql]
      have hC0 : C.evalHom (C.P i) = 0 := RingHom.mem_ker.mp (by change C.P i ∈ RingHom.ker C.evalHom.toRingHom; rw [C.ker_eq]; exact Ideal.subset_span ⟨i, rfl⟩)
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hw_aeval, ← hcomp, AlgHom.comp_apply, hC0, map_zero]
    · simp only [Q, hql, map_sub, map_sum, map_mul, MvPolynomial.aeval_X]
      have hvar (c : Fin m) : MvPolynomial.aeval w (MvPolynomial.aeval varXZ (MvPolynomial.pderiv (.inr b) (C.P c))) = ψ (C.evalHom (MvPolynomial.pderiv (.inr b) (C.P c))) := by
        rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, hw_aeval, ← hcomp, AlgHom.comp_apply]
      have hmul : ∑ c : Fin m, w (eV (.inr (.inr (a, c)))) * ψ (C.evalHom (MvPolynomial.pderiv (.inr b) (C.P c))) = ψ ((Jinv_S * J_S) a b) := by
        rw [Matrix.mul_apply, map_sum]; exact Finset.sum_congr rfl fun c _ ↦ by rw [map_mul]; dsimp only [w, J_S, Matrix.of_apply]; rw [Equiv.symm_apply_apply]
      simp only [hvar]; rw [hmul, hJinv_S]; split_ifs with hab
      · subst hab; rw [Matrix.one_apply_eq, map_one, map_one, sub_self]
      · rw [Matrix.one_apply_ne hab, map_zero, map_zero, sub_self]
  obtain ⟨M, hM_nn, hpoly⟩ := exists_thick_poly_lift_aux S₀ g₀ f₀ w Q hQ0
  obtain ⟨δ_res, hδ_res, _, _, hHensel⟩ := existsUnique_algHom_of_approx C (max 1 M) M (le_max_left 1 M) hM_nn
  let M1 := max 1 M; have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
  refine ⟨max M 1, le_max_of_le_right zero_le_one, fun {ε} hε ↦ ?_⟩
  let ε' := min (1 / 2) (min δ_res (min 1 (ε / 2) / M1)); have hε' : 0 < ε' := lt_min (by norm_num) (lt_min hδ_res (div_pos (lt_min one_pos (half_pos hε)) hM1))
  obtain ⟨δ', hδ', h_approx⟩ := hpoly hε'; refine ⟨δ', hδ', fun r hr_unit hr_δ hr_aff ↦ ?_⟩
  let P_r := Polyannulus K g r; let R_r := RationalFraction (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r)
  have : IsClosed (rationalIdeal (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r) : Set (_root_.MvPowerSeries.IsRestricted.subring (R := P_r) (fun _ : Fin m_cov ↦ 1))) := (hr_aff.isRestricted_subring (τ := Fin m_cov)).isClosed_ideal _
  by_cases hnt : Nontrivial R_r
  · have : NormOneClass R_r := Ideal.Quotient.normOneClass
    obtain ⟨w_r, hw_dist, hw_norm, hQ_r⟩ := h_approx r hr_unit hr_δ hr_aff
    let x₀ : Fin d → R_r := fun j ↦ w_r (eV (.inl j)); let z₀ : Fin m → R_r := fun k ↦ w_r (eV (.inr (.inl k))); let Jinv : Matrix (Fin m) (Fin m) R_r := Matrix.of fun a b ↦ w_r (eV (.inr (.inr (a, b))))
    have hwr_var : (fun i ↦ MvPolynomial.aeval w_r (varXZ i)) = Sum.elim x₀ z₀ := by ext (j | k) <;> simp [varXZ, x₀, z₀]
    have hQ_inl (i : Fin m) : MvPolynomial.aeval w_r (Q (eQ (.inl i))) = MvPolynomial.aeval (Sum.elim x₀ z₀) (C.P i) := by simp only [Q, Equiv.symm_apply_apply, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hwr_var]
    have hQ_inr (a b : Fin m) : MvPolynomial.aeval w_r (Q (eQ (.inr (a, b)))) = (Jinv * (Matrix.of fun i j : Fin m ↦ MvPolynomial.aeval (Sum.elim x₀ z₀) (MvPolynomial.pderiv (.inr j) (C.P i))) - 1) a b := by
      simp only [Q, Equiv.symm_apply_apply, map_sub, map_sum, map_mul, MvPolynomial.aeval_X, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, hwr_var, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Jinv]
      by_cases hab : a = b <;> simp [hab]
    obtain ⟨φ, hφx, _, hφ_sharp, _⟩ := hHensel x₀ z₀ Jinv ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j ↦ (hw_norm _).trans (le_max_right 1 M))
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k ↦ (hw_norm _).trans (le_max_right 1 M)) (matNorm_le_of_forall_le hM_nn fun a b ↦ hw_norm _)
      ((matNorm_le_of_forall_le (by norm_num : (0 : ℝ) ≤ 1 / 2) fun a b ↦ by rw [← hQ_inr a b]; exact (hQ_r (eQ (.inr (a, b)))).le.trans (min_le_left _ _)).trans_lt (by norm_num))
      (fun i ↦ by rw [← hQ_inl i]; exact (hQ_r (eQ (.inl i))).le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hε'_le : ε' ≤ min 1 (ε / 2) / M1 := (min_le_right _ _).trans (min_le_right _ _)
    have hsharp (k : Fin m) : ‖φ (C.evalHom (.X (.inr k))) - z₀ k‖ ≤ min 1 (ε / 2) := (hφ_sharp k).trans <|
      (mul_le_mul ((matNorm_le_of_forall_le hM_nn fun a b ↦ hw_norm _).trans (le_max_right 1 M))
        ((pi_norm_le_iff_of_nonneg hε'.le).2 fun i ↦ by rw [← hQ_inl i]; exact (hQ_r (eQ (.inl i))).le) (norm_nonneg _) hM1.le).trans
        ((mul_le_mul_of_nonneg_left hε'_le hM1.le).trans_eq (mul_div_cancel₀ _ hM1.ne'))
    have hε'_half : ε' ≤ ε / 2 := hε'_le.trans <| (div_le_iff₀ hM1).mpr ((min_le_right 1 (ε / 2)).trans (le_mul_of_one_le_right (half_pos hε).le (le_max_left 1 M)))
    refine ⟨φ, fun j ↦ ⟨by rw [hφx]; have h0 := hw_dist (eV (.inl j)); dsimp only [w] at h0; rw [Equiv.symm_apply_apply] at h0; exact h0.trans_le (hε'_half.trans (half_lt_self hε).le), by rw [hφx]; exact (hw_norm _).trans (le_max_left M 1)⟩, fun k ↦ ⟨?_, ?_⟩⟩
    · have hres_diff : ‖ψ (C.evalHom (.X (.inr k))) - resR S₀ g₀ f₀ hr_unit (z₀ k)‖ < ε' := by have h0 := hw_dist (eV (.inr (.inl k))); dsimp only [w] at h0; rw [Equiv.symm_apply_apply] at h0; exact h0
      rw [show ψ (C.evalHom (.X (.inr k))) - resR S₀ g₀ f₀ hr_unit (φ (C.evalHom (.X (.inr k)))) = (ψ (C.evalHom (.X (.inr k))) - resR S₀ g₀ f₀ hr_unit (z₀ k)) + -(resR S₀ g₀ f₀ hr_unit (φ (C.evalHom (.X (.inr k))) - z₀ k)) by rw [map_sub]; abel]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt ?_; rw [norm_neg]
      exact max_lt (hres_diff.trans_le (hε'_half.trans (half_lt_self hε).le)) ((norm_resR_le S₀ g₀ f₀ hr_unit _).trans_lt ((hsharp k).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hε))))
    · rw [show φ (C.evalHom (.X (.inr k))) = z₀ k + (φ (C.evalHom (.X (.inr k))) - z₀ k) by abel]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hw_norm _).trans (le_max_left M 1)) ((hsharp k).trans ((min_le_left _ _).trans (le_max_right M 1))))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h10 : (1 : RationalFraction g₁ f₁) = 0 := by simpa only [map_one, map_zero] using congrArg (resR S₀ g₀ f₀ hr_unit) (Subsingleton.elim (1 : R_r) 0)
    have : Subsingleton (RationalFraction g₁ f₁) := subsingleton_of_zero_eq_one h10.symm
    let zeroHom : S →ₐ[K] R_r := { toFun := fun _ ↦ 0, map_one' := Subsingleton.elim _ _, map_mul' := fun _ _ ↦ (mul_zero 0).symm, map_zero' := rfl, map_add' := fun _ _ ↦ (add_zero 0).symm, commutes' := fun _ ↦ Subsingleton.elim _ _ }
    have h0d (a : RationalFraction g₁ f₁) : ‖a - resR S₀ g₀ f₀ hr_unit 0‖ < ε := by rw [Subsingleton.elim a 0, map_zero, sub_zero, norm_zero]; exact hε
    have h0n : ‖(0 : R_r)‖ ≤ max M 1 := by rw [norm_zero]; exact le_max_of_le_right zero_le_one
    exact ⟨zeroHom, fun _ ↦ ⟨h0d _, h0n⟩, fun _ ↦ ⟨h0d _, h0n⟩⟩
end SmoothChartLift
end Lib.AlgebraicGeometry.Degeneration
