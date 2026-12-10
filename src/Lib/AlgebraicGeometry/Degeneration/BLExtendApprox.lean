module

public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Site
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.Subdomain
public import TauCeti.RingTheory.Affinoid.QuotientNorm
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Laurent Polynomial Truncation and Thickening of Standard Rational Covers

Implements Bosch–Lütkebohmert (1984) approximation and thickening from `unit g` to `r ≥ unit g`:
`laurentTrunc`, `standardRationalOfFamily`, `thickRes`, `exists_thick_standardCover_of_unit`,
`exists_thick_approx_of_rational`, and `exists_thick_approx_of_sections`.
-/

@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.MvPowerSeries
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section LaurentTrunc
variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {g : ℕ}

/-- Finite Laurent polynomial truncation `∑ m ∈ S, f_m X^m` transferred to any polyradius `r`. -/
def laurentTrunc {r₀ : PolyannulusRadii g} (S : Finset (Fin g → ℤ)) (f : Polyannulus K g r₀) (r : PolyannulusRadii g) : Polyannulus K g r :=
  ∑ m ∈ S, Polyannulus.monomial r m (f.coeff m)

@[simp]
theorem laurentTrunc_coeff {r₀ : PolyannulusRadii g} (S : Finset (Fin g → ℤ)) (f : Polyannulus K g r₀) (r : PolyannulusRadii g) (n : Fin g → ℤ) :
    (laurentTrunc S f r).coeff n = if n ∈ S then f.coeff n else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [laurentTrunc]
  | insert a S ha ih =>
    rw [laurentTrunc, Finset.sum_insert ha]; change (Polyannulus.monomial r a (f.coeff a)).coeff n + (laurentTrunc S f r).coeff n = _
    rw [Polyannulus.monomial_coeff, ih]; by_cases hna : n = a <;> simp [hna, ha]

@[simp]
theorem restrict_laurentTrunc {r₀ r₁ r₂ : PolyannulusRadii g} (hr : r₁ ≤ r₂) (S : Finset (Fin g → ℤ)) (f : Polyannulus K g r₀) :
    Polyannulus.restrict hr (laurentTrunc S f r₂) = laurentTrunc S f r₁ := Polyannulus.ext fun _ ↦ by simp

theorem norm_sub_laurentTrunc_mono {r₀ : PolyannulusRadii g} {S₁ S₂ : Finset (Fin g → ℤ)} (hS : S₁ ⊆ S₂) (f : Polyannulus K g r₀) :
    ‖f - laurentTrunc S₂ f r₀‖ ≤ ‖f - laurentTrunc S₁ f r₀‖ := by
  refine Polyannulus.norm_le_iff.mpr fun m ↦ ?_; rw [Polyannulus.sub_coeff, laurentTrunc_coeff]; split_ifs with hm
  · simp
  · simpa [show m ∉ S₁ from fun h ↦ hm (hS h)] using Polyannulus.norm_coeff_mul_weight_le (f - laurentTrunc S₁ f r₀) m

theorem exists_finset_norm_sub_laurentTrunc_lt {r₀ : PolyannulusRadii g} (f : Polyannulus K g r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Fin g → ℤ), ‖f - laurentTrunc S f r₀‖ < ε := by
  classical
  have hfin := f.finite_norm_coeff_mul_weight_ge (half_pos hε)
  refine ⟨hfin.toFinset, (Polyannulus.norm_le_iff.mpr fun m ↦ ?_).trans_lt (half_lt_self hε)⟩
  rw [Polyannulus.sub_coeff, laurentTrunc_coeff]; split_ifs with hm; · simp [(half_pos hε).le]
  · simpa using le_of_not_ge fun hle ↦ hm (hfin.mem_toFinset.mpr hle)

private lemma polyannulusWeight_bounds {δ : ℝ} (hδ0 : 0 < δ) {r : PolyannulusRadii g} (hr : ∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) (m : Fin g → ℤ) :
    δ ^ (∑ i : Fin g, (m i).natAbs) ≤ polyannulusWeight r.ρ r.R m ∧ polyannulusWeight r.ρ r.R m ≤ δ⁻¹ ^ (∑ i : Fin g, (m i).natAbs) := by
  have hfac (i : Fin g) : δ ^ (m i).natAbs ≤ (if 0 ≤ m i then r.R i else r.ρ i) ^ (m i) ∧ (if 0 ≤ m i then r.R i else r.ρ i) ^ (m i) ≤ δ⁻¹ ^ (m i).natAbs := by
    set t := if 0 ≤ m i then r.R i else r.ρ i
    have hlo : δ ≤ t := by dsimp [t]; split_ifs; exacts [(hr i).1.trans (r.le i), (hr i).1]
    have hhi : t ≤ δ⁻¹ := by dsimp [t]; split_ifs; exacts [(hr i).2, (r.le i).trans (hr i).2]
    have ht0 : 0 < t := hδ0.trans_le hlo; by_cases hz : 0 ≤ m i
    · lift m i to ℕ using hz with k; simpa [inv_pow] using ⟨pow_le_pow_left₀ hδ0.le hlo k, (pow_le_pow_left₀ ht0.le hhi k).trans_eq (inv_pow δ k)⟩
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m i = -(k : ℤ) := ⟨(-m i).toNat, by omega⟩
      rw [hk]; simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
      exact ⟨pow_le_pow_left₀ hδ0.le (by simpa using inv_anti₀ ht0 hhi) k, pow_le_pow_left₀ (inv_pos.mpr ht0).le (inv_anti₀ hδ0 hlo) k⟩
  simp only [polyannulusWeight, ← Finset.prod_pow_eq_pow_sum]
  exact ⟨Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg hδ0.le _) fun i _ ↦ (hfac i).1, Finset.prod_le_prod₀ (fun i _ ↦ zpow_nonneg (by split_ifs; exacts [(r.pos i).le.trans (r.le i), (r.pos i).le]) _) fun i _ ↦ (hfac i).2⟩

theorem exists_delta_abs_norm_laurentTrunc_sub_le {r₀ : PolyannulusRadii g} (S : Finset (Fin g → ℤ)) (f : Polyannulus K g r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ r : PolyannulusRadii g, (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) → |‖laurentTrunc S f r‖ - ‖laurentTrunc S f (PolyannulusRadii.unit g)‖| ≤ ε := by
  let M : ℕ := S.sup fun m ↦ ∑ i : Fin g, (m i).natAbs; let C : ℝ := ‖laurentTrunc S f (PolyannulusRadii.unit g)‖
  have hC : 0 ≤ C := norm_nonneg _; have hC1 : 0 < C + 1 := by positivity
  have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[<] 1) (𝓝 1) := continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have ht1 : Tendsto (fun δ : ℝ ↦ δ ^ M) (𝓝[<] 1) (𝓝 1) := by simpa using hid.pow M
  have ht2 : Tendsto (fun δ : ℝ ↦ δ⁻¹ ^ M) (𝓝[<] 1) (𝓝 1) := by simpa using ((continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds).pow M
  obtain ⟨δ, hlt1, hpos, hlo, hhi⟩ := (eventually_mem_nhdsWithin.and ((hid.eventually (lt_mem_nhds zero_lt_one)).and
    ((ht1.eventually (lt_mem_nhds (sub_lt_self 1 (div_pos hε hC1)))).and (ht2.eventually (gt_mem_nhds (lt_add_of_pos_right 1 (div_pos hε hC1))))))).exists
  have hδi1 : 1 ≤ δ⁻¹ := (one_le_inv₀ hpos).mpr hlt1.le
  have hCm (m : Fin g → ℤ) (hm : m ∈ S) : ‖f.coeff m‖ ≤ C := by
    have h := Polyannulus.norm_coeff_mul_weight_le (laurentTrunc S f (PolyannulusRadii.unit g)) m; simp only [laurentTrunc_coeff, hm, ↓reduceIte] at h
    rwa [show polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 from polyannulusWeight_one m, mul_one] at h
  have hC_lo : C * (1 - δ ^ M) ≤ ε := (mul_le_mul_of_nonneg_left (by linarith) hC).trans <| (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (div_pos hε hC1).le).trans_eq (mul_div_cancel₀ ε hC1.ne')
  have hC_hi : C * (δ⁻¹ ^ M - 1) ≤ ε := (mul_le_mul_of_nonneg_left (by linarith) hC).trans <| (mul_le_mul_of_nonneg_right (by linarith : C ≤ C + 1) (div_pos hε hC1).le).trans_eq (mul_div_cancel₀ ε hC1.ne')
  refine ⟨δ, ⟨hpos, hlt1⟩, fun r hr ↦ abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 : ‖laurentTrunc S f r‖ ≤ C + ε := Polyannulus.norm_le_iff.mpr fun m ↦ by
      rw [laurentTrunc_coeff]; split_ifs with hm
      · linarith [mul_le_mul (hCm m hm) ((polyannulusWeight_bounds hpos hr m).2.trans (pow_le_pow_right₀ hδi1 (Finset.le_sup (f := fun m ↦ ∑ i : Fin g, (m i).natAbs) hm))) (polyannulusWeight_pos r.pos r.le m).le hC, show C * δ⁻¹ ^ M = C + C * (δ⁻¹ ^ M - 1) by ring]
      · simp; linarith
    linarith
  · have h2 : C ≤ ‖laurentTrunc S f r‖ + ε := Polyannulus.norm_le_iff.mpr fun m ↦ by
      rw [laurentTrunc_coeff]; split_ifs with hm
      · have hpow_le : δ ^ M ≤ δ ^ (∑ i : Fin g, (m i).natAbs) := by simpa [inv_pow] using inv_anti₀ (pow_pos (inv_pos.mpr hpos) _) (pow_le_pow_right₀ hδi1 (Finset.le_sup (f := fun m ↦ ∑ i : Fin g, (m i).natAbs) hm))
        have hterm := Polyannulus.norm_coeff_mul_weight_le (laurentTrunc S f r) m; simp only [laurentTrunc_coeff, hm, ↓reduceIte] at hterm
        rw [show polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 from polyannulusWeight_one m, mul_one]
        calc ‖f.coeff m‖ = ‖f.coeff m‖ * δ ^ M + ‖f.coeff m‖ * (1 - δ ^ M) := by ring
          _ ≤ ‖f.coeff m‖ * polyannulusWeight r.ρ r.R m + C * (1 - δ ^ M) := add_le_add (mul_le_mul_of_nonneg_left (hpow_le.trans (polyannulusWeight_bounds hpos hr m).1) (norm_nonneg _)) (mul_le_mul_of_nonneg_right (hCm m hm) (by linarith [pow_le_one₀ hpos.le hlt1.le (n := M)]))
          _ ≤ ‖laurentTrunc S f r‖ + ε := add_le_add hterm hC_lo
      · simp; linarith [norm_nonneg (laurentTrunc S f r)]
    linarith

theorem exists_delta_norm_laurentTrunc_le {r₀ : PolyannulusRadii g} (S : Finset (Fin g → ℤ)) (f : Polyannulus K g r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ r : PolyannulusRadii g, (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) → ‖laurentTrunc S f r‖ ≤ ‖laurentTrunc S f (PolyannulusRadii.unit g)‖ + ε :=
  let ⟨δ, hδ, h⟩ := exists_delta_abs_norm_laurentTrunc_sub_le S f hε; ⟨δ, hδ, fun r hr ↦ by linarith [(abs_sub_le_iff.mp (h r hr)).1]⟩

theorem exists_finset_aeval_laurentTrunc {k : ℕ} {r₀ : PolyannulusRadii g} (f : Fin k → Polyannulus K g r₀) (S : Finset (Fin g → ℤ)) (Q : MvPolynomial (Fin k) K) :
    ∃ S' : Finset (Fin g → ℤ), ∀ r : PolyannulusRadii g,
      MvPolynomial.aeval (fun j ↦ laurentTrunc S (f j) r) Q = laurentTrunc S' (MvPolynomial.aeval (fun j ↦ laurentTrunc S (f j) (PolyannulusRadii.unit g)) Q) r := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C c => refine ⟨{0}, fun r ↦ Polyannulus.ext fun m ↦ ?_⟩; by_cases hm : m = 0 <;> simp [hm, Polyannulus.algebraMap_eq_monomial, laurentTrunc_coeff]
  | add p q hp hq =>
    obtain ⟨Sp, hSp⟩ := hp; obtain ⟨Sq, hSq⟩ := hq; refine ⟨Sp ∪ Sq, fun r ↦ Polyannulus.ext fun m ↦ ?_⟩
    have hpr := congrArg (·.coeff m) (hSp r); have hp1 := congrArg (·.coeff m) (hSp (PolyannulusRadii.unit g)); have hqr := congrArg (·.coeff m) (hSq r); have hq1 := congrArg (·.coeff m) (hSq (PolyannulusRadii.unit g))
    simp only [laurentTrunc_coeff] at hpr hp1 hqr hq1; simp only [map_add, Polyannulus.add_coeff, laurentTrunc_coeff, Finset.mem_union]
    by_cases hmp : m ∈ Sp <;> by_cases hmq : m ∈ Sq <;> simp [hmp, hmq] at hpr hp1 hqr hq1 ⊢ <;> simp [hpr, hp1, hqr, hq1]
  | mul_X p j hp =>
    obtain ⟨Sp, hSp⟩ := hp; refine ⟨Finset.image₂ (· + ·) Sp S, fun r ↦ Polyannulus.ext fun m ↦ ?_⟩
    have hcp (a : Fin g → ℤ) : (MvPolynomial.aeval (fun i ↦ laurentTrunc S (f i) r) p).coeff a = (MvPolynomial.aeval (fun i ↦ laurentTrunc S (f i) (PolyannulusRadii.unit g)) p).coeff a := by
      rw [congrArg (·.coeff a) (hSp r), laurentTrunc_coeff, ← laurentTrunc_coeff Sp _ (PolyannulusRadii.unit g) a, ← congrArg (·.coeff a) (hSp (PolyannulusRadii.unit g))]
    simp only [map_mul, MvPolynomial.aeval_X, laurentTrunc_coeff, Polyannulus.mul_coeff]; split_ifs with hm
    · exact tsum_congr fun a ↦ by simp only [hcp a]
    · refine (tsum_congr fun a ↦ ?_).trans tsum_zero; by_cases ha : a ∈ Sp
      · have hma : m - a ∉ S := fun h ↦ hm (Finset.mem_image₂.mpr ⟨a, ha, m - a, h, add_sub_cancel a m⟩); simp [hma]
      · simp [show (MvPolynomial.aeval (fun i ↦ laurentTrunc S (f i) r) p).coeff a = 0 by simpa [laurentTrunc_coeff, ha] using congrArg (·.coeff a) (hSp r)]

theorem exists_delta_norm_aeval_laurentTrunc_le {k : ℕ} {r₀ : PolyannulusRadii g} (f : Fin k → Polyannulus K g r₀) (S : Finset (Fin g → ℤ)) (Q : MvPolynomial (Fin k) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ r : PolyannulusRadii g, (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) →
      ‖MvPolynomial.aeval (fun j ↦ laurentTrunc S (f j) r) Q‖ ≤ ‖MvPolynomial.aeval (fun j ↦ laurentTrunc S (f j) (PolyannulusRadii.unit g)) Q‖ + ε :=
  let ⟨S', hS'⟩ := exists_finset_aeval_laurentTrunc f S Q; let ⟨δ, hδ, hle⟩ := exists_delta_norm_laurentTrunc_le S' (MvPolynomial.aeval (fun j ↦ laurentTrunc S (f j) (PolyannulusRadii.unit g)) Q) hε
  ⟨δ, hδ, fun r hr ↦ by simpa only [hS' r, ← hS' (PolyannulusRadii.unit g)] using hle r hr⟩
end LaurentTrunc

section StandardCoverThickening
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Standard rational subdomain `R(f / f i)` for an indexed family `f : ι → A` spanning `⊤`. -/
def standardRationalOfFamily {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) {ι : Type*} [Fintype ι] (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤) (i : ι) : AffinoidSubdomain K A :=
  AffinoidSubdomain.rational hA (g := f i) (f := fun j : Fin (Fintype.card ι) ↦ f ((Fintype.equivFin ι).symm j)) (by
    have hr : Set.range (fun j : Fin (Fintype.card ι) ↦ f ((Fintype.equivFin ι).symm j)) = Set.range f :=
      Set.ext fun a ↦ ⟨fun ⟨j, hj⟩ ↦ ⟨_, hj⟩, fun ⟨x, hx⟩ ↦ ⟨Fintype.equivFin ι x, by simp [hx]⟩⟩
    rw [hr, Set.insert_eq_of_mem (Set.mem_range_self i), hspan])

@[simp]
theorem mem_standardRationalOfFamily {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) {ι : Type*} [Fintype ι] (f : ι → A) (hspan : Ideal.span (Set.range f) = ⊤) (i : ι) (x : MaximalSpectrum A) :
    x ∈ standardRationalOfFamily hA f hspan i ↔ pointNorm K x (f i) ≠ 0 ∧ ∀ j : ι, pointNorm K x (f j) ≤ pointNorm K x (f i) := by
  rw [standardRationalOfFamily, ← SetLike.mem_coe, AffinoidSubdomain.coe_rational, mem_rationalDomain]
  exact and_congr_right fun _ ↦ ⟨fun h j ↦ by simpa using h (Fintype.equivFin ι j), fun h k ↦ h _⟩

private lemma norm_finset_sum_lt {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E] (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c) (hf : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a t ha ih => rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hf a (Finset.mem_insert_self a t)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma exists_pointNorm_le_finset_sum {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → A) :
    ∃ a ∈ s, pointNorm K x (∑ i ∈ s, f i) ≤ pointNorm K x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd rfl hs.ne_empty
  | insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨b, hbt, hble⟩ := ih ht; rcases le_total (pointNorm K x (f a)) (pointNorm K x (∑ i ∈ t, f i)) with h | h
      · exact ⟨b, Finset.mem_insert_of_mem hbt, by rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans ((max_eq_right h).le.trans hble)⟩
      · exact ⟨a, Finset.mem_insert_self a t, by rw [Finset.sum_insert ha]; exact (hA.pointNorm_add_le x _ _).trans (max_le le_rfl h)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]; exact ⟨a, Finset.mem_singleton_self a, by simp⟩

private lemma pointNorm_eq_of_sub_lt {A : Type*} [CommRing A] [Algebra K A] (hA : IsAffinoidAlgebra K A) (x : MaximalSpectrum A) {a b : A} (hlt : pointNorm K x (a - b) < pointNorm K x a) : pointNorm K x b = pointNorm K x a :=
  le_antisymm (by rw [show b = a + -(a - b) by ring]; exact (hA.pointNorm_add_le x _ _).trans (max_le le_rfl (by rw [MaximalSpectrum.pointNorm_neg]; exact hlt.le)))
    (by have hadd := hA.pointNorm_add_le x b (a - b); rw [add_sub_cancel] at hadd; exact (le_max_iff.mp hadd).resolve_right fun hlt' ↦ absurd (hlt'.trans_lt hlt) (lt_irrefl _))

private lemma exists_common_laurentTrunc_finset {g : ℕ} {r₀ : PolyannulusRadii g} {ι : Type*} (s : Finset ι) (f : ι → Polyannulus K g r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (Fin g → ℤ), ∀ i ∈ s, ‖f i - laurentTrunc S (f i) r₀‖ < ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a t ha ih =>
    obtain ⟨S₁, hS₁⟩ := ih; obtain ⟨S₂, hS₂⟩ := exists_finset_norm_sub_laurentTrunc_lt (f a) hε; refine ⟨S₁ ∪ S₂, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hit; exacts [(norm_sub_laurentTrunc_mono Finset.subset_union_right _).trans_lt hS₂, (norm_sub_laurentTrunc_mono Finset.subset_union_left _).trans_lt (hS₁ i hit)]

private lemma exists_common_delta_laurentTrunc_le {g : ℕ} {r₀ : PolyannulusRadii g} {ι : Type*} (s : Finset ι) (S : Finset (Fin g → ℤ)) (f : ι → Polyannulus K g r₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) 1, ∀ (r : PolyannulusRadii g), (∀ j, δ ≤ r.ρ j ∧ r.R j ≤ δ⁻¹) → ∀ i ∈ s, ‖laurentTrunc S (f i) r‖ ≤ ‖laurentTrunc S (f i) (PolyannulusRadii.unit g)‖ + ε := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert a t ha ih =>
    obtain ⟨δ₁, hδ₁, h₁⟩ := ih; obtain ⟨δ₂, hδ₂, h₂⟩ := exists_delta_norm_laurentTrunc_le S (f a) hε
    refine ⟨max δ₁ δ₂, ⟨lt_max_of_lt_left hδ₁.1, max_lt hδ₁.2 hδ₂.2⟩, fun r hr i hi ↦ ?_⟩; rcases Finset.mem_insert.mp hi with rfl | hit
    · exact h₂ r fun j ↦ ⟨(le_max_right _ _).trans (hr j).1, (hr j).2.trans (inv_anti₀ hδ₂.1 (le_max_right _ _))⟩
    · exact h₁ r (fun j ↦ ⟨(le_max_left _ _).trans (hr j).1, (hr j).2.trans (inv_anti₀ hδ₁.1 (le_max_left _ _))⟩) i hit

section ThickRes
variable {g : ℕ} {T : Finset (Polyannulus K g (PolyannulusRadii.unit g))} {S : Finset (Fin g → ℤ)} {U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g))}
  (hU_S : ∀ t x, x ∈ U t ↔ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g)) ≠ 0 ∧ ∀ t' : T, pointNorm K x (laurentTrunc S t'.1 (PolyannulusRadii.unit g)) ≤ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g)))
  {r : PolyannulusRadii g} (hr_unit : PolyannulusRadii.unit g ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K g r)) (hspan_r : Ideal.span (Set.range (fun t : T ↦ laurentTrunc S t.1 r)) = ⊤)

include hU_S hr_unit hr_aff hspan_r in
private lemma comap_mem_standardRational_iff (t : T) (x : MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g))) :
    (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)).maximalSpectrumComap (Polyannulus.restrict hr_unit) x ∈ standardRationalOfFamily hr_aff (fun t' : T ↦ laurentTrunc S t'.1 r) hspan_r t ↔ x ∈ U t := by
  rw [mem_standardRationalOfFamily, hU_S]; simp [IsAffinoidAlgebra.pointNorm_maximalSpectrumComap, restrict_laurentTrunc]

/-- Canonical restriction map `(U_r t).sections →ₐ[K] (U t).sections`. -/
def thickRes (t : T) : (standardRationalOfFamily hr_aff (fun t' : T ↦ laurentTrunc S t'.1 r) hspan_r t).sections →ₐ[K] (U t).sections :=
  (standardRationalOfFamily hr_aff _ hspan_r t).isAffinoidSubdomainMap.lift (U t).isAffinoidAlgebra ((U t).toSections.comp (Polyannulus.restrict hr_unit)) (by
    rintro _ ⟨y, rfl⟩; rw [IsAffinoidAlgebra.maximalSpectrumComap_comp (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)) (U t).isAffinoidAlgebra, Function.comp_apply, SetLike.mem_coe, comap_mem_standardRational_iff hU_S hr_unit hr_aff hspan_r t]
    exact (U t).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩)

@[simp]
theorem thickRes_toSections (t : T) (a : Polyannulus K g r) :
    thickRes hU_S hr_unit hr_aff hspan_r t ((standardRationalOfFamily hr_aff _ hspan_r t).toSections a) = (U t).toSections (Polyannulus.restrict hr_unit a) := IsAffinoidSubdomainMap.lift_apply _ _ _ _ a
end ThickRes

open Classical in
/-- **Ultrametric perturbation and thickening of a standard rational cover from `unit g` to `r ≥ unit g`**. -/
theorem exists_thick_standardCover_of_unit {g : ℕ} {T : Finset (Polyannulus K g (PolyannulusRadii.unit g))}
    (hT : T.Nonempty) (hspan : Ideal.span (T : Set (Polyannulus K g (PolyannulusRadii.unit g))) = ⊤)
    (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g))) (hU : ∀ t x, x ∈ U t ↔ pointNorm K x t.1 ≠ 0 ∧ ∀ t' : T, pointNorm K x t'.1 ≤ pointNorm K x t.1) :
    let : Fact (IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) := ⟨isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g)⟩
    ∃ (S : Finset (Fin g → ℤ)) (δ : ℝ), δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ (t : T) (x : MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g))),
        x ∈ U t ↔ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g)) ≠ 0 ∧ ∀ t' : T, pointNorm K x (laurentTrunc S t'.1 (PolyannulusRadii.unit g)) ≤ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g))) ∧
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ ≤ r.ρ i ∧ r.R i ≤ δ⁻¹) →
        (Finset.univ.image (fun t : T ↦ laurentTrunc S t.1 r)).Nonempty ∧ Ideal.span ((Finset.univ.image (fun t : T ↦ laurentTrunc S t.1 r)) : Set (Polyannulus K g r)) = ⊤ ∧
        ∀ (hr_aff : IsAffinoidAlgebra K (Polyannulus K g r)), let : Fact (IsAffinoidAlgebra K (Polyannulus K g r)) := ⟨hr_aff⟩
          ∃ (U_r : T → AffinoidSubdomain K (Polyannulus K g r)) (resU : ∀ t : T, (U_r t).sections →ₐ[K] (U t).sections) (resUInter : ∀ t₁ t₂ : T, (U_r t₁ ⊓ U_r t₂).sections →ₐ[K] (U t₁ ⊓ U t₂).sections),
            (∀ t x, x ∈ U_r t ↔ pointNorm K x (laurentTrunc S t.1 r) ≠ 0 ∧ ∀ t' : T, pointNorm K x (laurentTrunc S t'.1 r) ≤ pointNorm K x (laurentTrunc S t.1 r)) ∧
            (∀ t a, resU t ((U_r t).toSections a) = (U t).toSections (Polyannulus.restrict hr_unit a)) ∧
            (∀ t₁ t₂, (AffinoidSubdomain.restrict (inf_le_left : U t₁ ⊓ U t₂ ≤ U t₁)).comp (resU t₁) = (resUInter t₁ t₂).comp (AffinoidSubdomain.restrict inf_le_left) ∧
              (AffinoidSubdomain.restrict (inf_le_right : U t₁ ⊓ U t₂ ≤ U t₂)).comp (resU t₂) = (resUInter t₁ t₂).comp (AffinoidSubdomain.restrict inf_le_right)) := by
  have hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g); let : Fact (IsAffinoidAlgebra K (Polyannulus K g (PolyannulusRadii.unit g))) := ⟨hA₁⟩
  obtain ⟨q₀, -, hq₀⟩ := Submodule.mem_span_finset.mp (show (1 : Polyannulus K g (PolyannulusRadii.unit g)) ∈ Ideal.span (T : Set _) by rw [hspan]; trivial)
  let q : T → Polyannulus K g (PolyannulusRadii.unit g) := fun t ↦ q₀ t.1
  have hq_sum : ∑ t : T, q t * t.1 = 1 := by rw [← hq₀]; change ∑ t ∈ (Finset.univ : Finset T), q₀ t.1 * t.1 = ∑ a ∈ T, q₀ a * a; rw [← Finset.sum_coe_sort T (fun a ↦ q₀ a * a)]
  let M : ℝ := 1 + ∑ t : T, (‖t.1‖ + ‖q t‖); have hM : 0 < M := by positivity
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let η : ℝ := (1 / 2) / M; have hη : 0 < η := div_pos (by norm_num) hM; have hη1 : η < 1 := (div_lt_one hM).mpr (by linarith)
  let e := Fintype.equivFin T; let n := Fintype.card T; let F : Fin (n + n) → Polyannulus K g (PolyannulusRadii.unit g) := Fin.append (fun i ↦ (e.symm i).1) (fun i ↦ q (e.symm i))
  obtain ⟨S, hS⟩ := exists_common_laurentTrunc_finset Finset.univ F hη
  let p (t : T) (r : PolyannulusRadii g) := laurentTrunc S t.1 r; let qt (t : T) (r : PolyannulusRadii g) := laurentTrunc S (q t) r
  have hp_err (t : T) : ‖t.1 - p t (PolyannulusRadii.unit g)‖ < η := by simpa [F, Fin.append_left] using hS (Fin.castAdd n (e t)) (Finset.mem_univ _)
  have hq_err (t : T) : ‖q t - qt t (PolyannulusRadii.unit g)‖ < η := by simpa only [F, Fin.append_right, Equiv.symm_apply_apply] using hS (Fin.natAdd n (e t)) (Finset.mem_univ _)
  have hsum_le (t : T) : ‖t.1‖ + ‖q t‖ ≤ ∑ t' : T, (‖t'.1‖ + ‖q t'‖) := Finset.single_le_sum (f := fun t' : T ↦ ‖t'.1‖ + ‖q t'‖) (fun _ _ ↦ by positivity) (Finset.mem_univ t)
  have hU_S (t : T) (x : MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g))) :
      x ∈ U t ↔ pointNorm K x (p t (PolyannulusRadii.unit g)) ≠ 0 ∧ ∀ t' : T, pointNorm K x (p t' (PolyannulusRadii.unit g)) ≤ pointNorm K x (p t (PolyannulusRadii.unit g)) := by
    have hq_lb : ∃ t₀ : T, 1 / M ≤ pointNorm K x t₀.1 := by
      obtain ⟨t₀, -, ht₀⟩ := exists_pointNorm_le_finset_sum hA₁ x Finset.univ ⟨⟨hT.choose, hT.choose_spec⟩, Finset.mem_univ _⟩ (fun t' : T ↦ q t' * t'.1)
      rw [hq_sum, pointNorm_one, hA₁.pointNorm_mul] at ht₀
      exact ⟨t₀, (div_le_iff₀ hM).mpr (ht₀.trans ((mul_le_mul_of_nonneg_right ((hA₁.pointNorm_le_norm x _).trans (by linarith [hsum_le t₀, norm_nonneg t₀.1])) (pointNorm_nonneg _)).trans_eq (mul_comm _ _)))⟩
    have hpert (t' : T) : pointNorm K x (t'.1 - p t' (PolyannulusRadii.unit g)) < 1 / M := (hA₁.pointNorm_le_norm x _).trans_lt ((hp_err t').trans ((div_lt_div_iff_of_pos_right hM).mpr (by norm_num)))
    have hpt_eq {t' : T} (hle : 1 / M ≤ pointNorm K x t'.1) := pointNorm_eq_of_sub_lt hA₁ x ((hpert t').trans_le hle)
    have hp_eq' {t' : T} (hle : 1 / M ≤ pointNorm K x (p t' (PolyannulusRadii.unit g))) := pointNorm_eq_of_sub_lt hA₁ x (by rw [← neg_sub, MaximalSpectrum.pointNorm_neg]; exact (hpert t').trans_le hle)
    rw [hU]; constructor
    · rintro ⟨-, hmax⟩; obtain ⟨t₀, ht₀⟩ := hq_lb; have htle := ht₀.trans (hmax t₀); have heq := hpt_eq htle
      refine ⟨by rw [heq]; exact ne_of_gt ((div_pos one_pos hM).trans_le htle), fun t' ↦ ?_⟩
      rw [heq, show p t' (PolyannulusRadii.unit g) = t'.1 + -(t'.1 - p t' (PolyannulusRadii.unit g)) by ring]
      exact (hA₁.pointNorm_add_le x _ _).trans (max_le (hmax t') (by simpa only [MaximalSpectrum.pointNorm_neg] using (hpert t').le.trans htle))
    · rintro ⟨-, hmax⟩; obtain ⟨t₀, ht₀⟩ := hq_lb; have htle := (ht₀.trans_eq (hpt_eq ht₀).symm).trans (hmax t₀); have heq := hp_eq' htle
      refine ⟨by rw [heq]; exact ne_of_gt ((div_pos one_pos hM).trans_le htle), fun t' ↦ ?_⟩
      rw [heq, show t'.1 = p t' (PolyannulusRadii.unit g) + (t'.1 - p t' (PolyannulusRadii.unit g)) by ring]
      exact (hA₁.pointNorm_add_le x _ _).trans (max_le (hmax t') ((hpert t').le.trans htle))
  let Q : MvPolynomial (Fin (n + n)) K := 1 - ∑ i : Fin n, MvPolynomial.X (Fin.natAdd n i) * MvPolynomial.X (Fin.castAdd n i)
  have hQ1 : ‖MvPolynomial.aeval (fun j ↦ laurentTrunc S (F j) (PolyannulusRadii.unit g)) Q‖ < 1 / 2 := by
    have hsub_eq : MvPolynomial.aeval (fun j ↦ laurentTrunc S (F j) (PolyannulusRadii.unit g)) Q = ∑ t : T, ((q t - qt t (PolyannulusRadii.unit g)) * t.1 + qt t (PolyannulusRadii.unit g) * (t.1 - p t (PolyannulusRadii.unit g))) := by
      simp only [Q, map_sub, map_one, map_sum, map_mul, MvPolynomial.aeval_X, F, Fin.append_left, Fin.append_right]
      change 1 - ∑ i : Fin n, qt (e.symm i) (PolyannulusRadii.unit g) * p (e.symm i) (PolyannulusRadii.unit g) = _
      rw [Fintype.sum_equiv e.symm _ (fun t ↦ qt t (PolyannulusRadii.unit g) * p t (PolyannulusRadii.unit g)) (fun _ ↦ rfl), ← hq_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ by ring
    rw [hsub_eq]; refine norm_finset_sum_lt Finset.univ _ (by norm_num) fun t _ ↦ ?_
    have hqM : ‖q t‖ ≤ M := by linarith [hsum_le t, norm_nonneg t.1]
    have ht_norm : ‖t.1‖ ≤ M := by linarith [hsum_le t, norm_nonneg (q t)]
    have hqt_norm : ‖qt t (PolyannulusRadii.unit g)‖ ≤ M := by
      rw [show qt t (PolyannulusRadii.unit g) = q t + -(q t - qt t (PolyannulusRadii.unit g)) by ring]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hqM (by rw [norm_neg]; exact (hq_err t).le.trans (hη1.le.trans hM1)))
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((norm_mul_le _ _).trans_lt (((mul_lt_mul_of_pos_right (hq_err t) hM).trans_le' (mul_le_mul_of_nonneg_left ht_norm (norm_nonneg _))).trans_eq (div_mul_cancel₀ _ hM.ne')))
      ((norm_mul_le _ _).trans_lt (((mul_lt_mul_of_pos_left (hp_err t) hM).trans_le' (mul_le_mul_of_nonneg_right hqt_norm (norm_nonneg _))).trans_eq (mul_div_cancel₀ _ hM.ne'))))
  obtain ⟨δ, hδ, hQ_r⟩ := exists_delta_norm_aeval_laurentTrunc_le F S Q (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨S, δ, hδ, hU_S, fun r hr_unit hr_δ ↦ ?_⟩
  have hmem_r : 1 - MvPolynomial.aeval (fun j ↦ laurentTrunc S (F j) r) Q ∈ Ideal.span ((Finset.univ.image (fun t : T ↦ p t r)) : Set (Polyannulus K g r)) := by
    have heq : 1 - MvPolynomial.aeval (fun j ↦ laurentTrunc S (F j) r) Q = ∑ t : T, qt t r * p t r := by
      simp only [Q, map_sub, map_one, map_sum, map_mul, MvPolynomial.aeval_X, F, Fin.append_left, Fin.append_right, sub_sub_cancel]; exact Fintype.sum_equiv e.symm _ (fun t ↦ qt t r * p t r) fun _ ↦ rfl
    rw [heq]; exact Ideal.sum_mem _ fun t _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
  have hspan_r_fin : Ideal.span ((Finset.univ.image (fun t : T ↦ p t r)) : Set (Polyannulus K g r)) = ⊤ := Ideal.eq_top_of_isUnit_mem _ hmem_r (isUnit_one_sub_of_norm_lt_one (by linarith [hQ_r r hr_δ]))
  have hspan_r : Ideal.span (Set.range (fun t : T ↦ p t r)) = ⊤ := by simpa [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hspan_r_fin
  refine ⟨⟨p ⟨hT.choose, hT.choose_spec⟩ r, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩, hspan_r_fin, fun hr_aff ↦ ?_⟩
  let : Fact (IsAffinoidAlgebra K (Polyannulus K g r)) := ⟨hr_aff⟩; let U_r := standardRationalOfFamily hr_aff (fun t : T ↦ p t r) hspan_r; let resU := thickRes hU_S hr_unit hr_aff hspan_r
  let resUInter (t₁ t₂ : T) : (U_r t₁ ⊓ U_r t₂).sections →ₐ[K] (U t₁ ⊓ U t₂).sections :=
    (U_r t₁ ⊓ U_r t₂).isAffinoidSubdomainMap.lift (U t₁ ⊓ U t₂).isAffinoidAlgebra ((U t₁ ⊓ U t₂).toSections.comp (Polyannulus.restrict hr_unit)) (by
      rintro _ ⟨y, rfl⟩; rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hA₁ (U t₁ ⊓ U t₂).isAffinoidAlgebra, Function.comp_apply, SetLike.mem_coe, AffinoidSubdomain.mem_inf]
      have hy := (U t₁ ⊓ U t₂).isAffinoidSubdomainMap.range_maximalSpectrumComap_subset ⟨y, rfl⟩; rw [SetLike.mem_coe, AffinoidSubdomain.mem_inf] at hy
      exact ⟨(comap_mem_standardRational_iff hU_S hr_unit hr_aff hspan_r t₁ _).mpr hy.1, (comap_mem_standardRational_iff hU_S hr_unit hr_aff hspan_r t₂ _).mpr hy.2⟩)
  have hresUInter (t₁ t₂ : T) (a : Polyannulus K g r) : resUInter t₁ t₂ ((U_r t₁ ⊓ U_r t₂).toSections a) = (U t₁ ⊓ U t₂).toSections (Polyannulus.restrict hr_unit a) := IsAffinoidSubdomainMap.lift_apply _ _ _ _ a
  refine ⟨U_r, resU, resUInter, fun t x ↦ mem_standardRationalOfFamily hr_aff _ hspan_r t x, fun t a ↦ thickRes_toSections hU_S hr_unit hr_aff hspan_r t a, fun t₁ t₂ ↦ ⟨?_, ?_⟩⟩
  · apply (U_r t₁).isAffinoidSubdomainMap.algHom_ext (U t₁ ⊓ U t₂).isAffinoidAlgebra; ext a; dsimp only [AlgHom.comp_apply, resU]; rw [thickRes_toSections, AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections, hresUInter]
  · apply (U_r t₂).isAffinoidSubdomainMap.algHom_ext (U t₁ ⊓ U t₂).isAffinoidAlgebra; ext a; dsimp only [AlgHom.comp_apply, resU]; rw [thickRes_toSections, AffinoidSubdomain.restrict_toSections, AffinoidSubdomain.restrict_toSections, hresUInter]

private lemma quotientMk_polynomialToRestricted {A' : Type*} [NormedCommRing A'] [IsUltrametricDist A'] {m : ℕ} (g' : A') (f' : Fin m → A') (Q : MvPolynomial (Fin m) A') :
    Ideal.Quotient.mk (rationalIdeal g' f') (polynomialToRestricted (fun _ : Fin m ↦ 1) Q) = MvPolynomial.eval₂ (algebraMap A' (RationalFraction g' f')) (RationalFraction.ratio g' f') Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.eval₂_C]; rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, Ideal.Quotient.mk_algebraMap]
  | add p q hp hq => rw [map_add, map_add, MvPolynomial.eval₂_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, polynomialToRestricted_X, RationalFraction.mk_X, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]

/-- **Section approximation on thickened rational subdomains**. -/
theorem exists_thick_approx_of_rational {g m : ℕ} (S₀ : Finset (Fin g → ℤ)) (g₀ : Polyannulus K g (PolyannulusRadii.unit g)) (f₀ : Fin m → Polyannulus K g (PolyannulusRadii.unit g))
    (hspan₀ : Ideal.span (insert (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) (Set.range fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g))) = ⊤)
    (V : AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g))) (hV : (V : Set (MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g)))) = rationalDomain K (laurentTrunc S₀ g₀ (PolyannulusRadii.unit g)) fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g))
    (z : V.sections) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (_ : 0 ≤ M) (δ' : ℝ) (_ : δ' ∈ Set.Ioo (0 : ℝ) 1),
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) → IsAffinoidAlgebra K (Polyannulus K g r) →
        Ideal.span (insert (laurentTrunc S₀ g₀ r) (Set.range fun i ↦ laurentTrunc S₀ (f₀ i) r)) = ⊤ →
        ∀ (V_r : AffinoidSubdomain K (Polyannulus K g r)), (V_r : Set (MaximalSpectrum (Polyannulus K g r))) = rationalDomain K (laurentTrunc S₀ g₀ r) (fun i ↦ laurentTrunc S₀ (f₀ i) r) →
          ∀ (resV : V_r.sections →ₐ[K] V.sections), (∀ a, resV (V_r.toSections a) = V.toSections (Polyannulus.restrict hr_unit a)) →
            ∃ z_r : V_r.sections, (letI := V.isAffinoidAlgebra.residueNormedCommRing; ‖z - resV z_r‖ < ε) ∧ supSeminorm K z_r ≤ M := by
  classical
  have hA₁ := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K g); let g₁ := laurentTrunc S₀ g₀ (PolyannulusRadii.unit g); let f₁ : Fin m → Polyannulus K g (PolyannulusRadii.unit g) := fun i ↦ laurentTrunc S₀ (f₀ i) (PolyannulusRadii.unit g)
  have : IsClosed (rationalIdeal g₁ f₁ : Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g (PolyannulusRadii.unit g)) (fun _ : Fin m ↦ 1))) := (hA₁.isRestricted_subring (τ := Fin m)).isClosed_ideal _
  let R₁ := RationalFraction g₁ f₁; have hR₁ : IsAffinoidAlgebra K R₁ := RationalFraction.isAffinoidAlgebra hA₁ g₁ f₁; have : IsNoetherianRing R₁ := hR₁.isNoetherianRing
  let e₁ : V.sections ≃ₐ[K] R₁ := V.sectionsAlgEquiv (hV ▸ RationalFraction.isAffinoidSubdomainMap hA₁ hspan₀)
  let := V.isAffinoidAlgebra.residueNormedCommRing; let := V.isAffinoidAlgebra.residueNormedAlgebra; have := V.isAffinoidAlgebra.isUltrametricDist_residueNormedCommRing; have := V.isAffinoidAlgebra.completeSpace_residueNormedCommRing
  have hcont0 : ContinuousAt e₁.symm 0 := (V.isAffinoidAlgebra.continuous_algHom e₁.symm.toAlgHom).continuousAt
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hcont0 ε hε; obtain ⟨F, hF⟩ := Ideal.Quotient.mk_surjective (e₁ z); obtain ⟨n, hn⟩ := ((TauCeti.MvPowerSeries.tendsto_truncTotal_atTop F).eventually (Metric.ball_mem_nhds F hη)).exists
  let P : MvPolynomial (Fin m) (Polyannulus K g (PolyannulusRadii.unit g)) := _root_.MvPowerSeries.truncTotal n (F : _root_.MvPowerSeries (Fin m) _)
  obtain ⟨S', hS'⟩ := exists_common_laurentTrunc_finset P.support (fun α ↦ P.coeff α) hη
  let P_r (r : PolyannulusRadii g) : MvPolynomial (Fin m) (Polyannulus K g r) := ∑ α ∈ P.support, MvPolynomial.monomial α (laurentTrunc S' (P.coeff α) r)
  let M : ℝ := 1 + ∑ α ∈ P.support, ‖laurentTrunc S' (P.coeff α) (PolyannulusRadii.unit g)‖; have hM : 0 ≤ M := by positivity
  obtain ⟨δ', hδ', hδ'_le⟩ := exists_common_delta_laurentTrunc_le P.support S' (fun α ↦ P.coeff α) (by norm_num : (0 : ℝ) < 1)
  refine ⟨M, hM, δ', hδ', fun r hr_unit hr_δ' hr_aff hspan_r V_r hV_r resV hresV ↦ ?_⟩
  let gr := laurentTrunc S₀ g₀ r; let fr : Fin m → Polyannulus K g r := fun i ↦ laurentTrunc S₀ (f₀ i) r
  have : IsClosed (rationalIdeal gr fr : Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K g r) (fun _ : Fin m ↦ 1))) := (hr_aff.isRestricted_subring (τ := Fin m)).isClosed_ideal _
  let R_r := RationalFraction gr fr; have hR_r : IsAffinoidAlgebra K R_r := RationalFraction.isAffinoidAlgebra hr_aff gr fr
  let e_r : V_r.sections ≃ₐ[K] R_r := V_r.sectionsAlgEquiv (hV_r ▸ RationalFraction.isAffinoidSubdomainMap hr_aff hspan_r)
  let q_r : R_r := Ideal.Quotient.mk (rationalIdeal gr fr) (polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r r)); let z_r : V_r.sections := e_r.symm q_r; refine ⟨z_r, ?_, ?_⟩
  · let Ψ : R_r →ₐ[K] R₁ := e₁.toAlgHom.comp (resV.comp e_r.symm.toAlgHom)
    have hΨ_alg (a : Polyannulus K g r) : Ψ (algebraMap _ R_r a) = algebraMap _ R₁ (Polyannulus.restrict hr_unit a) := by
      change e₁ (resV (e_r.symm ((IsScalarTower.toAlgHom K _ R_r) a))) = (IsScalarTower.toAlgHom K _ R₁) (Polyannulus.restrict hr_unit a)
      rw [V_r.sectionsAlgEquiv_symm_apply (hV_r ▸ RationalFraction.isAffinoidSubdomainMap hr_aff hspan_r) a, hresV, V.sectionsAlgEquiv_toSections]
    have hΨ_ratio (i : Fin m) : Ψ (RationalFraction.ratio gr fr i) = RationalFraction.ratio g₁ f₁ i := by
      apply (RationalFraction.isUnit_algebraMap hspan₀).mul_left_cancel; have hmul := congrArg Ψ (RationalFraction.algebraMap_mul_ratio (g := gr) (f := fr) i)
      rw [map_mul, hΨ_alg, hΨ_alg, restrict_laurentTrunc, restrict_laurentTrunc] at hmul; exact hmul.trans (RationalFraction.algebraMap_mul_ratio (g := g₁) (f := f₁) i).symm
    have hΨ_qr : e₁ (resV z_r) = Ideal.Quotient.mk (rationalIdeal g₁ f₁) (polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r (PolyannulusRadii.unit g))) := by
      change (Ψ.toRingHom) q_r = _; dsimp only [q_r]; rw [quotientMk_polynomialToRestricted, quotientMk_polynomialToRestricted, MvPolynomial.hom_eval₂]
      simp only [P_r, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, RingHom.coe_comp, Function.comp_apply]
      refine Finset.sum_congr rfl fun α _ ↦ ?_; change Ψ (algebraMap _ R_r _) * α.prod (fun n e ↦ Ψ (RationalFraction.ratio gr fr n) ^ e) = _; rw [hΨ_alg, restrict_laurentTrunc]; simp only [hΨ_ratio]; rfl
    have hP_err : ‖polynomialToRestricted (fun _ : Fin m ↦ 1) P - polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r (PolyannulusRadii.unit g))‖ < η := by
      rw [← map_sub, _root_.MvPowerSeries.norm_lt_iff]; intro β; have hsub : (P - P_r (PolyannulusRadii.unit g)).coeff β = P.coeff β - (P_r (PolyannulusRadii.unit g)).coeff β := rfl
      simp only [coe_polynomialToRestricted, MvPolynomial.coeff_coe, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, hsub, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, P_r]
      by_cases hβ : β ∈ P.support; · simpa [Finset.sum_ite_eq', hβ] using hS' β hβ
      · simp [MvPolynomial.notMem_support_iff.mp hβ, Finset.sum_ite_eq', hβ, hη]
    have hF_err : ‖F - polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r (PolyannulusRadii.unit g))‖ < η := by
      rw [show F - polynomialToRestricted (fun _ ↦ 1) (P_r (PolyannulusRadii.unit g)) = (F - polynomialToRestricted (fun _ ↦ 1) P) + (polynomialToRestricted (fun _ ↦ 1) P - polynomialToRestricted (fun _ ↦ 1) (P_r (PolyannulusRadii.unit g))) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by simpa [dist_eq_norm, norm_sub_rev] using hn) hP_err)
    have hq_err : ‖e₁ (z - resV z_r)‖ < η := by rw [map_sub, ← hF, hΨ_qr, ← map_sub]; exact (Ideal.Quotient.norm_mk_le_norm _ _).trans_lt hF_err
    have hdist : dist (e₁.symm (e₁ (z - resV z_r))) (e₁.symm 0) < ε := hη_ball (by simpa [dist_zero_right] using hq_err)
    rw [e₁.symm_apply_apply, map_zero, dist_zero_right] at hdist; exact hdist
  · have hPr_norm : ‖polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r r)‖ ≤ M := by
      refine _root_.MvPowerSeries.norm_le_iff.mpr fun β ↦ ?_; simp only [coe_polynomialToRestricted, MvPolynomial.coeff_coe, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one, P_r, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hβ : β ∈ P.support
      · simp only [Finset.sum_ite_eq', hβ, ↓reduceIte]; linarith [hδ'_le r hr_δ' β hβ, Finset.single_le_sum (fun α _ ↦ norm_nonneg (laurentTrunc S' (P.coeff α) (PolyannulusRadii.unit g))) hβ]
      · simp [Finset.sum_ite_eq', hβ, hM]
    calc supSeminorm K z_r = supSeminorm K (e_r z_r) := (e_r.supSeminorm_eq z_r).symm
      _ = supSeminorm K q_r := by simp [z_r]
      _ ≤ ‖q_r‖ := hR_r.supSeminorm_le_norm q_r
      _ ≤ ‖polynomialToRestricted (fun _ : Fin m ↦ 1) (P_r r)‖ := Ideal.Quotient.norm_mk_le_norm _ _
      _ ≤ M := hPr_norm

/-- **Section approximation on a thickened standard rational cover**. -/
theorem exists_thick_approx_of_sections {g : ℕ} {T : Finset (Polyannulus K g (PolyannulusRadii.unit g))}
    (S : Finset (Fin g → ℤ)) (U : T → AffinoidSubdomain K (Polyannulus K g (PolyannulusRadii.unit g)))
    (hU_S : ∀ t x, x ∈ U t ↔ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g)) ≠ 0 ∧ ∀ t' : T, pointNorm K x (laurentTrunc S t'.1 (PolyannulusRadii.unit g)) ≤ pointNorm K x (laurentTrunc S t.1 (PolyannulusRadii.unit g)))
    (hspan_S : Ideal.span (Set.range fun t : T ↦ laurentTrunc S t.1 (PolyannulusRadii.unit g)) = ⊤) (t : T) (z : (U t).sections) {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℝ) (_ : 0 ≤ M) (δ' : ℝ) (_ : δ' ∈ Set.Ioo (0 : ℝ) 1),
      ∀ (r : PolyannulusRadii g) (hr_unit : PolyannulusRadii.unit g ≤ r), (∀ i, δ' ≤ r.ρ i ∧ r.R i ≤ δ'⁻¹) →
        ∀ (hr_aff : IsAffinoidAlgebra K (Polyannulus K g r)) (hspan_r : Ideal.span (Set.range fun t' : T ↦ laurentTrunc S t'.1 r) = ⊤),
          let U_r := standardRationalOfFamily hr_aff (fun t' : T ↦ laurentTrunc S t'.1 r) hspan_r
          ∃ z_r : (U_r t).sections, (letI := (U t).isAffinoidAlgebra.residueNormedCommRing; ‖z - thickRes hU_S hr_unit hr_aff hspan_r t z_r‖ < ε) ∧ supSeminorm K z_r ≤ M := by
  let e := Fintype.equivFin T
  have hr (r' : PolyannulusRadii g) : Set.range (fun i : Fin (Fintype.card T) ↦ laurentTrunc S (e.symm i).1 r') = Set.range (fun t' : T ↦ laurentTrunc S t'.1 r') :=
    Set.ext fun a ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨t', ht'⟩ ↦ ⟨e t', by simp [ht']⟩⟩
  have hspan₀ : Ideal.span (insert (laurentTrunc S t.1 (PolyannulusRadii.unit g)) (Set.range fun i : Fin (Fintype.card T) ↦ laurentTrunc S (e.symm i).1 (PolyannulusRadii.unit g))) = ⊤ := by rw [hr, Set.insert_eq_of_mem (Set.mem_range_self (f := fun t' : T ↦ laurentTrunc S t'.1 (PolyannulusRadii.unit g)) t), hspan_S]
  have hV : (U t : Set (MaximalSpectrum (Polyannulus K g (PolyannulusRadii.unit g)))) = rationalDomain K (laurentTrunc S t.1 (PolyannulusRadii.unit g)) (fun i : Fin (Fintype.card T) ↦ laurentTrunc S (e.symm i).1 (PolyannulusRadii.unit g)) := by ext x; rw [SetLike.mem_coe, hU_S, mem_rationalDomain]; exact and_congr_right fun _ ↦ ⟨fun h i ↦ h _, fun h t' ↦ by simpa using h (e t')⟩
  obtain ⟨M, hM, δ', hδ', happrox⟩ := exists_thick_approx_of_rational S t.1 (fun i ↦ (e.symm i).1) hspan₀ (U t) hV z hε
  refine ⟨M, hM, δ', hδ', fun r hr_unit hr_δ' hr_aff hspan_r ↦ ?_⟩
  have hspan_r' : Ideal.span (insert (laurentTrunc S t.1 r) (Set.range fun i : Fin (Fintype.card T) ↦ laurentTrunc S (e.symm i).1 r)) = ⊤ := by rw [hr, Set.insert_eq_of_mem (Set.mem_range_self (f := fun t' : T ↦ laurentTrunc S t'.1 r) t), hspan_r]
  have hV_r : (standardRationalOfFamily hr_aff (fun t' : T ↦ laurentTrunc S t'.1 r) hspan_r t : Set (MaximalSpectrum (Polyannulus K g r))) = rationalDomain K (laurentTrunc S t.1 r) (fun i : Fin (Fintype.card T) ↦ laurentTrunc S (e.symm i).1 r) := by ext x; rw [SetLike.mem_coe, mem_standardRationalOfFamily, mem_rationalDomain]; exact and_congr_right fun _ ↦ ⟨fun h i ↦ h _, fun h t' ↦ by simpa using h (e t')⟩
  exact happrox r hr_unit hr_δ' hr_aff hspan_r' _ hV_r (thickRes hU_S hr_unit hr_aff hspan_r t) (fun a ↦ thickRes_toSections hU_S hr_unit hr_aff hspan_r t a)
end StandardCoverThickening

end Lib.AlgebraicGeometry.Degeneration
