module

public import Lib.AlgebraicGeometry.Degeneration.BLExtendApprox
public import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
public import TauCeti.Analysis.Normed.Group.Quotient
public import TauCeti.Analysis.Normed.Ring.Quotient.Basic
public import TauCeti.RingTheory.Affinoid.RationalFraction
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-! # Uniform-Constant Čech Splitting on 1D Swiss-Cheese Standard Rational Covers -/
@[expose] public section
noncomputable section
open Filter TauCeti TauCeti.MvPowerSeries TauCeti.Huber
open scoped Topology
namespace Lib.AlgebraicGeometry.Degeneration

section SwissCheeseDefs
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
/-- Coordinate element `X` in `Polyannulus K 1 r`. -/
def swissX (r : PolyannulusRadii 1) : Polyannulus K 1 r := Polyannulus.monomial r (fun _ ↦ 1) (1 : K)
/-- Outer numerator polynomial `∏ l, (X - b l)` on `Polyannulus K 1 r`. -/
def swissP {M : ℕ} (b : Fin M → K) (r : PolyannulusRadii 1) : Polyannulus K 1 r := ∏ l : Fin M, (swissX r - algebraMap K _ (b l))
/-- Disk polynomial `π_ε * ∏ l ∈ univ.erase j, (X - b l)` on `Polyannulus K 1 r`. -/
def swissPj {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1) (j : Fin M) : Polyannulus K 1 r :=
  algebraMap K _ (π_ε : K) * ∏ l ∈ Finset.univ.erase j, (swissX r - algebraMap K _ (b l))
/-- The `(M + 1)`-element Swiss-cheese generating family on `Polyannulus K 1 r`. -/
def swissFamily {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1) : Option (Fin M) → Polyannulus K 1 r
  | none => swissP b r | some j => swissPj b π_ε r j
/-- Outer affinoid piece `R(swissPj / swissP)` on `Polyannulus K 1 r`. -/
abbrev SwissOuter {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1) := RationalFraction (swissP b r) (swissPj b π_ε r)
/-- Standard closed unit disk `K⟨Z⟩` representing `{|X - b j| ≤ ‖π_ε‖}`. -/
abbrev SwissDisk (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  _root_.MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ (1 : ℝ))
/-- Standard unit circle `K⟨Z^{±1}⟩` representing `{|X - b j| = ‖π_ε‖}`. -/
abbrev SwissOverlap (K : Type*) [NontriviallyNormedField K] := Polyannulus K 1 (PolyannulusRadii.unit 1)
private lemma polyannulusWeight_unit {g : ℕ} (m : Fin g → ℤ) :
    polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 := polyannulusWeight_one m
/-- Lagrange interpolation shows `swissFamily b π_ε r` generates the unit ideal for every `r`. -/
theorem swissFamily_span_eq_top {M : ℕ} (hM : 0 < M) (b : Fin M → K)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) (π_ε : Kˣ) (r : PolyannulusRadii 1) :
    Ideal.span (Set.range (swissFamily b π_ε r)) = ⊤ := by
  classical
  have hb_inj : Function.Injective b := fun j l h ↦ by by_contra hne; have h1 := hb_sep j l hne; rw [h, sub_self, norm_zero] at h1; exact one_ne_zero h1.symm
  let c (j : Fin M) : K := (∏ l ∈ Finset.univ.erase j, (b j - b l))⁻¹
  let L : Polynomial K := ∑ j : Fin M, Polynomial.C (c j) * ∏ l ∈ Finset.univ.erase j, (Polynomial.X - Polynomial.C (b l))
  have hQ_deg : (1 - L : Polynomial K).natDegree < M := (Polynomial.natDegree_sub_le _ _).trans_lt <| max_lt (by simpa using hM) <|
    Nat.lt_of_le_pred hM <| (Polynomial.natDegree_sum_le _ _).trans <| Finset.sup_le fun j _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans <| (Polynomial.natDegree_prod_le _ _).trans <| by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hQ_eval (k : Fin M) : (1 - L).eval (b k) = 0 := by
    have hc_ne : ∏ l ∈ Finset.univ.erase k, (b k - b l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l hl ↦ sub_ne_zero.mpr (hb_inj.ne (Finset.ne_of_mem_erase hl).symm)
    have hL_eval : (Polynomial.evalRingHom (b k)) L = 1 := by
      simp only [L, map_sum, map_mul, map_prod, map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ by rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm, Finset.mem_univ k⟩) (sub_self _), mul_zero])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim)]; exact inv_mul_cancel₀ hc_ne
    change (Polynomial.evalRingHom (b k)) (1 - L) = 0; rw [map_sub, map_one, hL_eval, sub_self]
  have hQ_zero : (1 - L : Polynomial K) = 0 := by
    by_contra hne
    have hsub : Finset.univ.image b ⊆ (1 - L).roots.toFinset := fun x hx ↦ by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hQ_eval k))
    have hcard := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (1 - L)))
    rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin] at hcard; omega
  rw [Ideal.eq_top_iff_one]
  have haeval : Polynomial.aeval (R := K) (swissX (K := K) r) L = 1 := by
    rw [← map_one (Polynomial.aeval (R := K) (swissX (K := K) r))]; exact congrArg _ (sub_eq_zero.mp hQ_zero).symm
  rw [← haeval]
  simp only [L, map_sum, map_mul, Polynomial.aeval_C, map_prod, map_sub, Polynomial.aeval_X]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  rw [show algebraMap K (Polyannulus K 1 r) (c j) * ∏ l ∈ Finset.univ.erase j, (swissX (K := K) r - algebraMap K _ (b l)) =
      algebraMap K _ (c j * (π_ε : K)⁻¹) * swissPj (K := K) b π_ε r j by
    rw [swissPj, ← mul_assoc, ← map_mul, mul_assoc (c j), inv_mul_cancel₀ π_ε.ne_zero, mul_one]]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨some j, rfl⟩)
end SwissCheeseDefs
section ContractiveMaps
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
omit [IsUltrametricDist K] [CompleteSpace K] in
lemma norm_algebraMap_le_of_one {R : Type*} [NormedRing R] [NormedAlgebra K R] (h1 : ‖(1 : R)‖ ≤ 1) (c : K) :
    ‖algebraMap K R c‖ ≤ ‖c‖ := by rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le c (1 : R)).trans (mul_le_of_le_one_right (norm_nonneg c) h1)
private lemma norm_sum_le_of_forall_le {E ι : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (s : Finset ι) (f : ι → E) {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical induction s using Finset.induction_on with | empty => simpa using hB | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf a (Finset.mem_insert_self a s)) (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))
private def overlapCoeffHom (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] (m : Fin 1 → ℤ) : SwissOverlap K →+ K :=
  { toFun := fun g ↦ g.coeff m, map_zero' := rfl, map_add' _ _ := rfl }
private lemma continuous_overlapCoeffHom (m : Fin 1 → ℤ) : Continuous (overlapCoeffHom K m) :=
  AddMonoidHomClass.continuous_of_bound (overlapCoeffHom K m) 1 fun g ↦ by have h := Polyannulus.norm_coeff_mul_weight_le g m; rwa [polyannulusWeight_unit, mul_one, ← one_mul ‖g‖] at h
omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_pow_le_one_of_one {L : Type*} [NormedRing L] (h1 : ‖(1 : L)‖ ≤ 1) {x : L} (hx : ‖x‖ ≤ 1) : ∀ k : ℕ, ‖x ^ k‖ ≤ 1
  | 0 => by simpa using h1 | k + 1 => by rw [pow_succ]; exact (norm_mul_le _ _).trans ((mul_le_mul (norm_pow_le_one_of_one h1 hx k) hx (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
omit [IsUltrametricDist K] [CompleteSpace K] in
lemma norm_evalUnitTerm_le {L : Type*} [NormedCommRing L] [NormedAlgebra K L] (h1 : ‖(1 : L)‖ ≤ 1)
    (u : Lˣ) (hu : ‖(u : L)‖ ≤ 1) (hu' : ‖((u⁻¹ : Lˣ) : L)‖ ≤ 1) (f : SwissOverlap K) (m : Fin 1 → ℤ) :
    ‖algebraMap K L (f.coeff m) * (evalChar m (fun _ ↦ u)).val‖ ≤ ‖f.coeff m‖ := by
  have hpow : ‖(u ^ m 0 : Lˣ).val‖ ≤ 1 := by
    rcases le_or_gt (0 : ℤ) (m 0) with h | h
    · lift m 0 to ℕ using h with k; rw [zpow_natCast, Units.val_pow_eq_pow_val]; exact norm_pow_le_one_of_one h1 hu k
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, m 0 = -(k : ℤ) := ⟨(-m 0).toNat, by omega⟩
      rw [hk, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]; exact norm_pow_le_one_of_one h1 hu' k
  rw [show (evalChar m (fun _ ↦ u)).val = (u ^ m 0 : Lˣ).val by simp [evalChar]]
  exact (norm_mul_le _ _).trans ((mul_le_mul (norm_algebraMap_le_of_one h1 _) hpow (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _))
omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma summable_evalUnitTerm {L : Type*} [NormedCommRing L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] (h1 : ‖(1 : L)‖ ≤ 1) (u : Lˣ) (hu : ‖(u : L)‖ ≤ 1) (hu' : ‖((u⁻¹ : Lˣ) : L)‖ ≤ 1)
    (f : SwissOverlap K) : Summable fun m : Fin 1 → ℤ ↦ algebraMap K L (f.coeff m) * (evalChar m (fun _ ↦ u)).val :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm (norm_evalUnitTerm_le h1 u hu hu' f) (f.tendsto_zero.congr fun m ↦ by simp [polyannulusWeight_unit])
/-- Evaluate `SwissOverlap K` at a unit `u : Lˣ` with `‖u‖ ≤ 1` and `‖u⁻¹‖ ≤ 1`. -/
def evalUnit {L : Type*} [NormedCommRing L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (h1 : ‖(1 : L)‖ ≤ 1) (u : Lˣ) (hu : ‖(u : L)‖ ≤ 1) (hu' : ‖((u⁻¹ : Lˣ) : L)‖ ≤ 1) : SwissOverlap K →ₐ[K] L where
  toFun f := ∑' m : Fin 1 → ℤ, algebraMap K L (f.coeff m) * (evalChar m (fun _ ↦ u)).val
  map_one' := by rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun m hm ↦ by simp [← Polyannulus.monomial_zero_one, hm]), ← Polyannulus.monomial_zero_one, Polyannulus.monomial_coeff]; simp
  map_zero' := by simp
  map_add' f h := by simp only [Polyannulus.add_coeff, map_add, add_mul]; exact (summable_evalUnitTerm h1 u hu hu' f).tsum_add (summable_evalUnitTerm h1 u hu hu' h)
  commutes' c := by rw [tsum_eq_single (0 : Fin 1 → ℤ) (fun m hm ↦ by simp [Polyannulus.algebraMap_eq_monomial, hm]), Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_coeff]; simp
  map_mul' f h := by
    let T (p : SwissOverlap K) (m : Fin 1 → ℤ) := algebraMap K L (p.coeff m) * (evalChar m (fun _ ↦ u)).val
    have hf := summable_evalUnitTerm h1 u hu hu' f; have hh := summable_evalUnitTerm h1 u hu hu' h
    let sh : (Fin 1 → ℤ) × (Fin 1 → ℤ) ≃ (Fin 1 → ℤ) × (Fin 1 → ℤ) := ⟨fun p ↦ (p.2, p.1 - p.2), fun p ↦ (p.1 + p.2, p.1), fun p ↦ Prod.ext (add_sub_cancel _ _) rfl, fun p ↦ Prod.ext rfl (add_sub_cancel_left _ _)⟩
    have hprod : Summable fun p : (Fin 1 → ℤ) × (Fin 1 → ℤ) ↦ T f (sh p).1 * T h (sh p).2 := sh.summable_iff.mpr (hf.mul_of_nonarchimedean hh)
    rw [tsum_mul_tsum_of_nonarchimedean hf hh, ← sh.tsum_eq, hprod.tsum_prod' fun s ↦ NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| hprod.tendsto_cofinite_zero.comp (Function.Injective.tendsto_cofinite fun _ _ h ↦ (Prod.mk.inj h).2)]
    refine tsum_congr fun m ↦ ?_
    have hmul := ((Polyannulus.summable_mul_coeff f h m).hasSum.map (algebraMap K L).toAddMonoidHom (continuous_algebraMap K L) |>.mul_right (evalChar m (fun _ ↦ u)).val).tsum_eq
    change ∑' a, algebraMap K L (f.coeff a * h.coeff (m - a)) * _ = algebraMap K L (∑' a, f.coeff a * h.coeff (m - a)) * _ at hmul
    rw [Polyannulus.mul_coeff, ← hmul]; refine tsum_congr fun a ↦ ?_; simp only [T, sh, Equiv.coe_fn_mk, map_mul]
    rw [show (evalChar m (fun _ ↦ u)).val = (evalChar a (fun _ ↦ u)).val * (evalChar (m - a) (fun _ ↦ u)).val by rw [← Units.val_mul, ← evalChar_add, add_sub_cancel]]; ring
theorem norm_evalUnit_le {L : Type*} [NormedCommRing L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    (h1 : ‖(1 : L)‖ ≤ 1) (u : Lˣ) (hu : ‖(u : L)‖ ≤ 1) (hu' : ‖((u⁻¹ : Lˣ) : L)‖ ≤ 1) (f : SwissOverlap K) : ‖evalUnit h1 u hu hu' f‖ ≤ ‖f‖ :=
  IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg f) fun m ↦
    (norm_evalUnitTerm_le h1 u hu hu' f m).trans (by simpa [polyannulusWeight_unit] using Polyannulus.norm_coeff_mul_weight_le f m)
/-- Standard coordinate `Z` on `SwissDisk K`. -/
def swissZ (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] : SwissDisk K := ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩
omit [CompleteSpace K] in lemma norm_swissZ_le : ‖swissZ K‖ ≤ 1 :=
  _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by by_cases h : t = Finsupp.single 0 1 <;> simp [swissZ, _root_.MvPowerSeries.coeff_X, h]
omit [CompleteSpace K] in lemma norm_one_swissDisk : ‖(1 : SwissDisk K)‖ ≤ 1 := by
  change ‖(⟨_root_.MvPowerSeries.C 1, _root_.MvPowerSeries.isRestricted_C _ 1⟩ : SwissDisk K)‖ ≤ 1; rw [_root_.MvPowerSeries.norm_C, norm_one]
omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_inv_eq_one_sub_le {R : Type*} [NormedRing R] [IsUltrametricDist R] (h1 : ‖(1 : R)‖ ≤ 1) {u : Rˣ} {w : R} (hu : (u : R) = 1 - w) (hw : ‖w‖ < 1) : ‖((u⁻¹ : Rˣ) : R)‖ ≤ 1 := by
  by_contra! hgt; have hm := congrArg (· * ((u⁻¹ : Rˣ) : R)) hu; simp only [sub_mul, one_mul, Units.mul_inv] at hm
  have hmul : ‖w * ((u⁻¹ : Rˣ) : R)‖ < ‖((u⁻¹ : Rˣ) : R)‖ := (norm_mul_le _ _).trans_lt ((mul_lt_mul_of_pos_right hw (zero_lt_one.trans hgt)).trans_eq (one_mul _))
  exact absurd ((congrArg norm (eq_add_of_sub_eq hm.symm)).trans_lt ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h1.trans_lt hgt) hmul))) (lt_irrefl _)
omit [CompleteSpace K] in lemma norm_diskShiftW_lt {u π : K} (hu : ‖u‖ = 1) (hπ : ‖π‖ < 1) : ‖-algebraMap K (SwissDisk K) (u⁻¹ * π) * swissZ K‖ < 1 :=
  (by simpa only [neg_mul, norm_neg] using norm_mul_le _ _ : _ ≤ ‖algebraMap K (SwissDisk K) (u⁻¹ * π)‖ * ‖swissZ K‖).trans_lt
    ((mul_le_mul (norm_algebraMap_le_of_one norm_one_swissDisk _) norm_swissZ_le (norm_nonneg _) (norm_nonneg _)).trans_lt (by rwa [mul_one, norm_mul, norm_inv, hu, inv_one, one_mul]))
/-- Unit `u + π * Z` in `SwissDisk K` when `‖u‖ = 1` and `‖π‖ < 1`. -/
def diskShiftUnit {u π : K} (hu : ‖u‖ = 1) (hπ : ‖π‖ < 1) : (SwissDisk K)ˣ :=
  Units.map (algebraMap K (SwissDisk K)).toMonoidHom (Units.mk0 u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))) * (isUnit_one_sub_of_norm_lt_one (norm_diskShiftW_lt hu hπ)).unit
lemma diskShiftUnit_val {u π : K} (hu : ‖u‖ = 1) (hπ : ‖π‖ < 1) : (diskShiftUnit hu hπ : SwissDisk K) = algebraMap K (SwissDisk K) u + algebraMap K (SwissDisk K) π * swissZ K := by
  simp only [diskShiftUnit, Units.val_mul, Units.coe_map, Units.val_mk0, IsUnit.unit_spec, neg_mul, sub_neg_eq_add]
  change algebraMap K (SwissDisk K) u * (1 + algebraMap K (SwissDisk K) (u⁻¹ * π) * swissZ K) = _; rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel_left₀ (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))]
lemma norm_diskShiftUnit_le {u π : K} (hu : ‖u‖ = 1) (hπ : ‖π‖ < 1) : ‖(diskShiftUnit hu hπ : SwissDisk K)‖ ≤ 1 := by
  rw [diskShiftUnit_val hu hπ]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_algebraMap_le_of_one norm_one_swissDisk _).trans_eq hu)
    ((norm_mul_le _ _).trans ((mul_le_mul (norm_algebraMap_le_of_one norm_one_swissDisk _) norm_swissZ_le (norm_nonneg _) (norm_nonneg _)).trans (by simpa using hπ.le))))
lemma norm_diskShiftUnit_inv_le {u π : K} (hu : ‖u‖ = 1) (hπ : ‖π‖ < 1) : ‖((diskShiftUnit hu hπ)⁻¹ : (SwissDisk K)ˣ).val‖ ≤ 1 := by
  have hw := norm_diskShiftW_lt hu hπ; have h1 : ‖(((isUnit_one_sub_of_norm_lt_one hw).unit⁻¹ : (SwissDisk K)ˣ) : SwissDisk K)‖ ≤ 1 := norm_inv_eq_one_sub_le norm_one_swissDisk (isUnit_one_sub_of_norm_lt_one hw).unit_spec hw
  have hu0 : ‖(((Units.map (algebraMap K (SwissDisk K)).toMonoidHom (Units.mk0 u (norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero))))⁻¹ : (SwissDisk K)ˣ) : SwissDisk K)‖ ≤ 1 := by rw [← map_inv, Units.coe_map]; exact (norm_algebraMap_le_of_one norm_one_swissDisk _).trans (by simp [hu])
  change ‖((_ * (isUnit_one_sub_of_norm_lt_one hw).unit)⁻¹ : (SwissDisk K)ˣ).val‖ ≤ 1
  rw [mul_inv, Units.val_mul]; exact (norm_mul_le _ _).trans ((mul_le_mul hu0 h1 (norm_nonneg _) zero_le_one).trans_eq (mul_one _))
/-- Contractive `K`-algebra map `Polyannulus K 1 r →ₐ[K] SwissDisk K` sending `X ↦ b j + π_ε * Z`. -/
def polyannulusToDisk {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (j : Fin M) : Polyannulus K 1 r →ₐ[K] SwissDisk K :=
  (evalUnit norm_one_swissDisk (diskShiftUnit (hb_norm j) hπ) (norm_diskShiftUnit_le (hb_norm j) hπ) (norm_diskShiftUnit_inv_le (hb_norm j) hπ)).comp (Polyannulus.restrict hr)
theorem norm_polyannulusToDisk_le {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (j : Fin M) (f : Polyannulus K 1 r) : ‖polyannulusToDisk hb_norm hπ r hr j f‖ ≤ ‖f‖ :=
  (norm_evalUnit_le norm_one_swissDisk (diskShiftUnit (hb_norm j) hπ) (norm_diskShiftUnit_le (hb_norm j) hπ)
    (norm_diskShiftUnit_inv_le (hb_norm j) hπ) (Polyannulus.restrict hr f)).trans (Polyannulus.norm_restrict_le hr f)
@[simp] theorem polyannulusToDisk_swissX {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (j : Fin M) :
    polyannulusToDisk hb_norm hπ r hr j (swissX r) = algebraMap K (SwissDisk K) (b j) + algebraMap K (SwissDisk K) (π_ε : K) * swissZ K := by
  have hres : Polyannulus.restrict hr (swissX (K := K) r) = swissX (PolyannulusRadii.unit 1) := Polyannulus.ext fun _ ↦ rfl
  rw [polyannulusToDisk, AlgHom.comp_apply, hres]
  dsimp [evalUnit, swissX]; rw [tsum_eq_single (fun _ : Fin 1 ↦ (1 : ℤ)) (fun m hm ↦ by simp [hm])]; simp [evalChar, diskShiftUnit_val]
/-- Isometric `K`-algebra map `SwissDisk K →ₐ[K] SwissOverlap K` sending `Z ↦ X_unit`. -/
def diskToOverlap (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] : SwissDisk K →ₐ[K] SwissOverlap K where
  toRingHom := _root_.MvPowerSeries.restrictedEval₂ (algebraMap K (SwissOverlap K)) (fun _ ↦ swissX (PolyannulusRadii.unit 1))
    (fun c ↦ by rw [norm_algebraMap']) (fun _ ↦ by rw [swissX, Polyannulus.norm_monomial, polyannulusWeight_unit, mul_one, norm_one])
  commutes' c := _root_.MvPowerSeries.restrictedEval₂_algebraMap _ _ _ _ c
theorem norm_diskToOverlap_le (f : SwissDisk K) : ‖diskToOverlap K f‖ ≤ ‖f‖ := _root_.MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ f
theorem diskToOverlap_coeff (f : SwissDisk K) (m : Fin 1 → ℤ) :
    (diskToOverlap K f).coeff m = if 0 ≤ m 0 then _root_.MvPowerSeries.coeff (Finsupp.single 0 (m 0).toNat) (f : _root_.MvPowerSeries (Fin 1) K) else 0 := by
  have hsum := (_root_.MvPowerSeries.hasSum_restrictedEval₂ (algebraMap K (SwissOverlap K)) (fun _ ↦ swissX (K := K) (PolyannulusRadii.unit 1))
    (fun c ↦ by rw [norm_algebraMap']) (fun _ ↦ by rw [swissX, Polyannulus.norm_monomial, polyannulusWeight_unit, mul_one, norm_one]) f).map
    (overlapCoeffHom K m) (continuous_overlapCoeffHom (K := K) m)
  have hval (t : Fin 1 →₀ ℕ) : overlapCoeffHom K m (weightedEvalTerm (algebraMap K (SwissOverlap K)) (fun _ ↦ swissX (K := K) (PolyannulusRadii.unit 1))
      (f : _root_.MvPowerSeries (Fin 1) K) t) = if m = fun _ ↦ (t 0 : ℤ) then _root_.MvPowerSeries.coeff t (f : _root_.MvPowerSeries (Fin 1) K) else 0 := by
    rw [weightedEvalTerm_def]
    have hprod : ∏ i : Fin 1, (swissX (K := K) (PolyannulusRadii.unit 1)) ^ t i = Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ (t 0 : ℤ)) (1 : K) := by
      rw [Fin.prod_univ_one]; generalize t 0 = n
      induction n with | zero => rw [pow_zero, show (fun _ : Fin 1 ↦ ((0 : ℕ) : ℤ)) = 0 from funext fun _ ↦ rfl, Polyannulus.monomial_zero_one] | succ k ih =>
        rw [pow_succ, ih, swissX, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ (k : ℤ)) + (fun _ ↦ 1) = (fun _ ↦ ((k + 1 : ℕ) : ℤ)) from funext fun _ ↦ by simp]
    change (algebraMap K (SwissOverlap K) (_root_.MvPowerSeries.coeff t f.1) * ∏ i : Fin 1, (swissX (K := K) (PolyannulusRadii.unit 1)) ^ t i).coeff m = _
    rw [hprod, Polyannulus.algebraMap_eq_monomial, Polyannulus.monomial_mul, zero_add, mul_one, Polyannulus.monomial_coeff]
  change overlapCoeffHom K m (_root_.MvPowerSeries.restrictedEval₂ _ _ _ _ f) = _; rw [← hsum.tsum_eq]; simp_rw [Function.comp_apply, hval]; split_ifs with hm
  · rw [tsum_eq_single (Finsupp.single 0 (m 0).toNat) (fun t ht ↦ by split_ifs with hmeq; exact absurd (Finsupp.ext fun i ↦ by rw [Fin.eq_zero i, Finsupp.single_eq_same]; have h0 : m 0 = (t 0 : ℤ) := congrFun hmeq 0; omega) ht; rfl)]
    rw [Finsupp.single_eq_same, Int.toNat_of_nonneg hm]; split_ifs with h; rfl; exact absurd (funext fun i ↦ by rw [Fin.eq_zero i]) h
  · have hz (t : Fin 1 →₀ ℕ) : (if m = fun _ ↦ (t 0 : ℤ) then _root_.MvPowerSeries.coeff t (f : _root_.MvPowerSeries (Fin 1) K) else 0) = 0 := by
      split_ifs with hmeq; exact absurd (by have h0 : m 0 = (t 0 : ℤ) := congrFun hmeq 0; omega) hm; rfl
    rw [tsum_congr hz, tsum_zero]
theorem norm_diskToOverlap (f : SwissDisk K) : ‖diskToOverlap K f‖ = ‖f‖ := by
  refine le_antisymm (norm_diskToOverlap_le f) (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_)
  have hm := Polyannulus.norm_coeff_mul_weight_le (diskToOverlap K f) (fun _ ↦ (t 0 : ℤ)); rw [polyannulusWeight_unit, mul_one] at hm
  simpa [diskToOverlap_coeff, show Finsupp.single 0 (t 0) = t from Finsupp.ext fun i ↦ by fin_cases i; simp] using hm
/-- Inverse factor `π_ε / ((b j - b l) + π_ε * Z)` in `SwissDisk K` for `l ≠ j`. -/
def diskInvFactor {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (j l : Fin M) (hjl : l ≠ j) : SwissDisk K :=
  algebraMap K (SwissDisk K) (π_ε : K) * ((diskShiftUnit (hb_sep j l hjl.symm) hπ)⁻¹ : (SwissDisk K)ˣ).val
theorem norm_diskInvFactor_le {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (j l : Fin M) (hjl : l ≠ j) :
    ‖diskInvFactor hb_sep hπ j l hjl‖ ≤ ‖(π_ε : K)‖ :=
  (norm_mul_le _ _).trans <| (mul_le_mul (norm_algebraMap_le_of_one norm_one_swissDisk _) (norm_diskShiftUnit_inv_le _ hπ) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
theorem diskInvFactor_mul {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (j l : Fin M) (hjl : l ≠ j) :
    (algebraMap K (SwissDisk K) (b j - b l) + algebraMap K (SwissDisk K) (π_ε : K) * swissZ K) * diskInvFactor hb_sep hπ j l hjl = algebraMap K (SwissDisk K) (π_ε : K) := by
  rw [← diskShiftUnit_val (hb_sep j l hjl.symm) hπ, diskInvFactor, mul_left_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
def outerRat {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (j l : Fin M) : SwissOverlap K :=
  if hlj : l = j then Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -1) (1 : K) else diskToOverlap K (diskInvFactor hb_sep hπ j l hlj)
lemma norm_outerRat_le {M : ℕ} {b : Fin M → K} (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (j l : Fin M) :
    ‖outerRat hb_sep hπ j l‖ ≤ 1 := by
  dsimp only [outerRat]; split_ifs with hlj
  · rw [Polyannulus.norm_monomial, polyannulusWeight_unit, mul_one, norm_one]
  · exact (norm_diskToOverlap_le _).trans ((norm_diskInvFactor_le hb_sep hπ j l hlj).trans hπ.le)
/-- Contractive `K`-algebra map `SwissOuter b π_ε r →ₐ[K] SwissOverlap K`. -/
def outerToOverlap {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (j : Fin M) : SwissOuter b π_ε r →ₐ[K] SwissOverlap K :=
  let φ := (diskToOverlap K).comp (polyannulusToDisk hb_norm hπ r hr j)
  have hrel (l : Fin M) : φ (swissP b r) * outerRat hb_sep hπ j l = φ (swissPj b π_ε r l) := by
    have hfac (k : Fin M) : polyannulusToDisk hb_norm hπ r hr j (swissX r - algebraMap K _ (b k)) =
        algebraMap K (SwissDisk K) (b j - b k) + algebraMap K (SwissDisk K) (π_ε : K) * swissZ K := by
      rw [map_sub, polyannulusToDisk_swissX, AlgHom.commutes, map_sub]; ring
    dsimp only [φ, AlgHom.comp_apply, outerRat]; split_ifs with hlj
    · subst hlj
      have hP : polyannulusToDisk hb_norm hπ r hr l (swissP b r) = (algebraMap K (SwissDisk K) (π_ε : K) * swissZ K) *
          ∏ k ∈ Finset.univ.erase l, polyannulusToDisk hb_norm hπ r hr l (swissX r - algebraMap K _ (b k)) := by
        rw [swissP, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hfac l, sub_self, map_zero, zero_add]
      have hZ : diskToOverlap K (swissZ K) * Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -1) (1 : K) = 1 := by
        rw [show diskToOverlap K (swissZ K) = swissX (PolyannulusRadii.unit 1) from _root_.MvPowerSeries.restrictedEval₂_X _ _ _ _ 0,
          swissX, Polyannulus.monomial_mul, mul_one, show (fun _ : Fin 1 ↦ (1 : ℤ)) + (fun _ ↦ -1) = 0 from funext fun _ ↦ by simp, Polyannulus.monomial_zero_one]
      rw [hP, swissPj]; simp only [map_mul, map_prod, AlgHom.commutes]
      rw [mul_right_comm (_ * diskToOverlap K (swissZ K)), mul_assoc (algebraMap K _ (π_ε : K)), hZ, mul_one]
    · have hP : polyannulusToDisk hb_norm hπ r hr j (swissP b r) * diskInvFactor hb_sep hπ j l hlj = polyannulusToDisk hb_norm hπ r hr j (swissPj b π_ε r l) := by
        rw [swissP, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l), hfac l, mul_right_comm, diskInvFactor_mul hb_sep hπ j l hlj, swissPj, map_mul, AlgHom.commutes, map_prod]
      rw [← map_mul, hP]
  RationalFraction.lift hr_aff (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)) φ (fun l ↦ IsPowerBounded.of_norm_le_one (norm_outerRat_le hb_sep hπ j l)) hrel
@[simp] theorem outerToOverlap_algebraMap {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (j : Fin M) (a : Polyannulus K 1 r) :
    outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (algebraMap _ _ a) = diskToOverlap K (polyannulusToDisk hb_norm hπ r hr j a) := RationalFraction.lift_algebraMap ..
@[simp] theorem outerToOverlap_ratio_self {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (j : Fin M) :
    outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) j) = Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -1) (1 : K) := by
  dsimp only [outerToOverlap]; rw [RationalFraction.lift_ratio]; simp [outerRat]
@[simp] theorem outerToOverlap_ratio_ne {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) {j l : Fin M} (hlj : l ≠ j) :
    outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) = diskToOverlap K (diskInvFactor hb_sep hπ j l hlj) := by
  dsimp only [outerToOverlap]; rw [RationalFraction.lift_ratio]; simp [outerRat, hlj]
theorem norm_outerToOverlap_le {M : ℕ} {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (j : Fin M) (f : SwissOuter b π_ε r) : ‖outerToOverlap hb_norm hb_sep hπ r hr hr_aff j f‖ ≤ ‖f‖ := by
  have hOverlap_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  let φ := (diskToOverlap K).comp (polyannulusToDisk hb_norm hπ r hr j)
  have hφ_norm (a : Polyannulus K 1 r) : ‖(φ : Polyannulus K 1 r →+* SwissOverlap K) a‖ ≤ ‖a‖ := (norm_diskToOverlap_le _).trans (norm_polyannulusToDisk_le hb_norm hπ r hr j a)
  let ev : _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1) →ₐ[K] SwissOverlap K :=
    { toRingHom := _root_.MvPowerSeries.restrictedEval₂ (φ : Polyannulus K 1 r →+* SwissOverlap K) (outerRat hb_sep hπ j) hφ_norm (norm_outerRat_le hb_sep hπ j),
      commutes' c := by
        change _root_.MvPowerSeries.restrictedEval₂ (φ : Polyannulus K 1 r →+* SwissOverlap K) _ _ _ (algebraMap K _ c) = algebraMap K _ c
        rw [IsScalarTower.algebraMap_apply K (Polyannulus K 1 r), _root_.MvPowerSeries.restrictedEval₂_algebraMap]; exact φ.commutes c }
  have heq : (outerToOverlap hb_norm hb_sep hπ r hr hr_aff j).comp (Ideal.Quotient.mkₐ K (rationalIdeal (swissP b r) (swissPj b π_ε r))) = ev :=
    have := hr_aff.isRestricted_subring (τ := Fin M)
    hr_aff.algHom_ext_isRestricted_subring hOverlap_aff
      (fun a ↦ by change outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (Ideal.Quotient.mk _ (algebraMap _ _ a)) = _root_.MvPowerSeries.restrictedEval₂ _ _ _ _ (algebraMap _ _ a); rw [Ideal.Quotient.mk_algebraMap, outerToOverlap_algebraMap, _root_.MvPowerSeries.restrictedEval₂_algebraMap]; rfl)
      (fun l ↦ by
        change outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (Ideal.Quotient.mk _ ⟨_root_.MvPowerSeries.X l, _⟩) = _root_.MvPowerSeries.restrictedEval₂ _ _ _ _ ⟨_root_.MvPowerSeries.X l, _⟩
        rw [RationalFraction.mk_X, _root_.MvPowerSeries.restrictedEval₂_X]; by_cases hlj : l = j
        · subst hlj; rw [outerToOverlap_ratio_self]; simp [outerRat]
        · rw [outerToOverlap_ratio_ne _ _ _ _ _ _ hlj]; simp [outerRat, hlj])
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; obtain ⟨x, rfl, hx⟩ := Ideal.Quotient.exists_norm_mk_lt f hε
  have hx' : outerToOverlap hb_norm hb_sep hπ r hr hr_aff j (Ideal.Quotient.mk _ x) = ev x := congrArg (· x) heq
  rw [hx']; exact (_root_.MvPowerSeries.norm_restrictedEval₂_le _ _ _ _ x).trans hx.le
/-- Canonical restriction `SwissOuter b π_ε r →ₐ[K] SwissOuter b π_ε (unit 1)`. -/
def outerRestrict {M : ℕ} (b : Fin M → K) (π_ε : Kˣ) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r)
    (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) : SwissOuter b π_ε r →ₐ[K] SwissOuter b π_ε (PolyannulusRadii.unit 1) :=
  let hUnit_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))) := (hUnit_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  let φ0 := (IsScalarTower.toAlgHom K (SwissOverlap K) (SwissOuter b π_ε (PolyannulusRadii.unit 1))).comp (Polyannulus.restrict hr)
  let ψ := RationalFraction.lift (g := swissP b r) (f := swissPj b π_ε r) (B := SwissOuter b π_ε (PolyannulusRadii.unit 1)) hr_aff
    (RationalFraction.isAffinoidAlgebra hUnit_aff (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)))
    { toRingHom := φ0.toRingHom, commutes' := φ0.commutes } (fun l ↦ RationalFraction.isPowerBounded_ratio l) (fun l ↦ by
      have hX : Polyannulus.restrict (K := K) hr (swissX r) = swissX (PolyannulusRadii.unit 1) := Polyannulus.ext fun _ ↦ rfl
      have hresP : Polyannulus.restrict hr (swissP b r) = swissP b (PolyannulusRadii.unit 1) := by simp only [swissP, map_prod, map_sub, AlgHom.commutes, hX]
      have hresPj : Polyannulus.restrict hr (swissPj b π_ε r l) = swissPj b π_ε (PolyannulusRadii.unit 1) l := by simp only [swissPj, map_mul, AlgHom.commutes, map_prod, map_sub, hX]
      change algebraMap (SwissOverlap K) (SwissOuter b π_ε (PolyannulusRadii.unit 1)) (Polyannulus.restrict hr (swissP b r)) *
          RationalFraction.ratio (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) l =
        algebraMap (SwissOverlap K) (SwissOuter b π_ε (PolyannulusRadii.unit 1)) (Polyannulus.restrict hr (swissPj b π_ε r l))
      rw [hresP, hresPj, RationalFraction.algebraMap_mul_ratio])
  { toRingHom := ψ.toRingHom, commutes' := ψ.commutes }
theorem outerToOverlap_comp_outerRestrict {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1) (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1)
    {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1) (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r)) (j : Fin M) :
    (outerToOverlap hb_norm hb_sep hπ (PolyannulusRadii.unit 1) (le_refl _) (isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)) j).comp
      (outerRestrict b π_ε r hr hr_aff) = outerToOverlap hb_norm hb_sep hπ r hr hr_aff j := by
  have hspan : Ideal.span (insert (swissP b r) (Set.range (swissPj b π_ε r))) = ⊤ := by
    rw [show insert (swissP b r) (Set.range (swissPj b π_ε r)) = Set.range (swissFamily b π_ε r) from Set.ext fun a ↦ ⟨fun h ↦ h.elim (fun h ↦ ⟨none, h.symm⟩) (fun ⟨j, h⟩ ↦ ⟨some j, h⟩), fun ⟨o, h⟩ ↦ match o with | none => Or.inl h.symm | some j => Or.inr ⟨j, h⟩⟩]
    exact swissFamily_span_eq_top hM b hb_sep π_ε r
  have : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) : Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  let hUnit_aff := isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit K 1)
  have : IsClosed (rationalIdeal (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1)) :
      Set (_root_.MvPowerSeries.IsRestricted.subring (R := SwissOverlap K) (fun _ : Fin M ↦ 1))) := (hUnit_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  refine RationalFraction.algHom_ext hr_aff hUnit_aff hspan fun a ↦ ?_
  have h1 : outerRestrict b π_ε r hr hr_aff (algebraMap _ _ a) = algebraMap _ _ (Polyannulus.restrict hr a) := by
    dsimp only [outerRestrict, AlgHom.coe_mk, RingHom.coe_mk]
    exact RationalFraction.lift_algebraMap (B := SwissOuter b π_ε (PolyannulusRadii.unit 1)) hr_aff
      (RationalFraction.isAffinoidAlgebra hUnit_aff (swissP b (PolyannulusRadii.unit 1)) (swissPj b π_ε (PolyannulusRadii.unit 1))) _ _ _ a
  change outerToOverlap hb_norm hb_sep hπ (PolyannulusRadii.unit 1) (le_refl _) _ j (outerRestrict b π_ε r hr hr_aff (algebraMap _ _ a)) = _
  rw [h1, outerToOverlap_algebraMap, outerToOverlap_algebraMap]; rfl
end ContractiveMaps
section CechSplitting
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
/-- Nonnegative-exponent Taylor part `∑_{n ≥ 0} f_n Z^n` in `SwissDisk K`. -/
def nonnegPart (f : SwissOverlap K) : SwissDisk K :=
  ⟨fun t ↦ f.coeff (fun _ ↦ (t 0 : ℤ)), by
    change Tendsto _ cofinite (𝓝 0)
    have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ ↦ (fun _ : Fin 1 ↦ (t 0 : ℤ))) := fun t₁ t₂ h ↦ Finsupp.ext fun i ↦ by fin_cases i; exact Int.ofNat.inj (congrFun h 0)
    exact (f.tendsto_zero.comp hinj.tendsto_cofinite).congr fun t ↦ by simp only [polyannulusWeight_unit, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]; rfl⟩
theorem norm_nonnegPart_le (f : SwissOverlap K) : ‖nonnegPart f‖ ≤ ‖f‖ :=
  _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by have h := Polyannulus.norm_coeff_mul_weight_le f (fun _ ↦ (t 0 : ℤ)); rw [polyannulusWeight_unit, mul_one] at h; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]; exact h
private lemma summable_negCoeffTerm {R : Type*} [NormedRing R] [IsUltrametricDist R] [CompleteSpace R]
    [NormedAlgebra K R] (h1 : ‖(1 : R)‖ ≤ 1) (f : SwissOverlap K) {x : R} (hx : ‖x‖ ≤ 1) :
    Summable (fun n : ℕ ↦ algebraMap K R (f.coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * x ^ (n + 1)) ∧
    ∀ n : ℕ, ‖algebraMap K R (f.coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * x ^ (n + 1)‖ ≤ ‖f‖ := by
  have hle (n : ℕ) : ‖algebraMap K R (f.coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * x ^ (n + 1)‖ ≤ ‖f.coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))‖ :=
    (norm_mul_le _ _).trans <| (mul_le_mul (norm_algebraMap_le_of_one h1 _) ((norm_pow_le' _ (Nat.succ_pos n)).trans (pow_le_one₀ (norm_nonneg _) hx)) (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_one _)
  have hinj : Function.Injective (fun n : ℕ ↦ (fun _ : Fin 1 ↦ -((n + 1 : ℕ) : ℤ))) := fun _ _ h ↦ by have h0 := congrFun h 0; dsimp at h0; omega
  exact ⟨NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <|
    squeeze_zero_norm hle ((f.tendsto_zero.comp hinj.tendsto_cofinite).congr fun n ↦ by simp [polyannulusWeight_unit]),
    fun n ↦ (hle n).trans (by simpa [polyannulusWeight_unit] using Polyannulus.norm_coeff_mul_weight_le f (fun _ ↦ -((n + 1 : ℕ) : ℤ)))⟩
private lemma monomial_mul_neg_succ (a : K) (n : ℕ) :
    algebraMap K (SwissOverlap K) a * (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -1) (1 : K)) ^ (n + 1) =
      Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) a := by
  rw [Polyannulus.algebraMap_eq_monomial]
  induction n with | zero => simp [Polyannulus.monomial_mul] | succ n ih =>
    rw [pow_succ _ (n + 1), ← mul_assoc, ih, Polyannulus.monomial_mul, mul_one,
      show (fun _ : Fin 1 ↦ -((n + 1 : ℕ) : ℤ)) + (fun _ ↦ -1) = (fun _ ↦ -((n + 1 + 1 : ℕ) : ℤ)) from funext fun _ ↦ by dsimp; omega]
/-- **Uniform-constant (`C = 1`) Čech 1-coboundary splitting**, completely independent of `r`. -/
theorem swissCheese_cech1_split {M : ℕ} (hM : 0 < M) {b : Fin M → K} (hb_norm : ∀ j, ‖b j‖ = 1)
    (hb_sep : ∀ j l, j ≠ l → ‖b j - b l‖ = 1) {π_ε : Kˣ} (hπ : ‖(π_ε : K)‖ < 1)
    (r : PolyannulusRadii 1) (hr : PolyannulusRadii.unit 1 ≤ r) (hr_aff : IsAffinoidAlgebra K (Polyannulus K 1 r))
    (c : Fin M → SwissOverlap K) {B : ℝ} (hB : ∀ j, ‖c j‖ ≤ B) :
    ∃ (h0 : SwissOuter b π_ε r) (hd : Fin M → SwissDisk K),
      ‖h0‖ ≤ B ∧ (∀ j, ‖hd j‖ ≤ B) ∧ ∀ j, diskToOverlap K (hd j) - outerToOverlap hb_norm hb_sep hπ r hr hr_aff j h0 = c j := by
  have hB0 : 0 ≤ B := (norm_nonneg (c ⟨0, hM⟩)).trans (hB ⟨0, hM⟩)
  have hcl : IsClosed (rationalIdeal (swissP b r) (swissPj b π_ε r) : Set (_root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))) :=
    (hr_aff.isRestricted_subring (τ := Fin M)).isClosed_ideal _
  have h1O : ‖(1 : SwissOuter b π_ε r)‖ ≤ 1 := (Ideal.Quotient.norm_one_le _).trans <| by
    change ‖(⟨_root_.MvPowerSeries.C 1, _root_.MvPowerSeries.isRestricted_C _ 1⟩ : _root_.MvPowerSeries.IsRestricted.subring (R := Polyannulus K 1 r) (fun _ : Fin M ↦ 1))‖ ≤ 1
    rw [_root_.MvPowerSeries.norm_C, norm_one]
  have hratio_norm (l : Fin M) : ‖RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l‖ ≤ 1 := by
    rw [← RationalFraction.mk_X]; exact (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by rw [_root_.MvPowerSeries.coeff_X]; split_ifs <;> simp [norm_one])
  have hsum₀ (l : Fin M) := summable_negCoeffTerm h1O (c l) (hratio_norm l)
  have hsumD (j l : Fin M) (hlj : l ≠ j) := summable_negCoeffTerm norm_one_swissDisk (c l) ((norm_diskInvFactor_le hb_sep hπ j l hlj).trans hπ.le)
  let h0 : SwissOuter b π_ε r := - ∑ l : Fin M, ∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) ^ (n + 1)
  let hd (j : Fin M) : SwissDisk K := nonnegPart (c j) - ∑ l ∈ Finset.univ.erase j, if hlj : l = j then 0 else ∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (diskInvFactor hb_sep hπ j l hlj) ^ (n + 1)
  refine ⟨h0, hd, ?_, ?_, fun j ↦ ?_⟩
  · dsimp only [h0]; exact (norm_neg (E := SwissOuter b π_ε r) _).trans_le (norm_sum_le_of_forall_le _ _ hB0 fun l _ ↦ IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB0 fun n ↦ ((hsum₀ l).2 n).trans (hB l))
  · intro j; dsimp only [hd]; rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_nonnegPart_le _).trans (hB j)) ?_)
    rw [norm_neg]; exact norm_sum_le_of_forall_le _ _ hB0 fun l _ ↦ by split_ifs with hlj; exacts [by simpa using hB0, IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg hB0 fun n ↦ ((hsumD j l hlj).2 n).trans (hB l)]
  · let Φ := outerToOverlap hb_norm hb_sep hπ r hr hr_aff j
    have hΦ_cont : Continuous Φ := AddMonoidHomClass.continuous_of_bound Φ.toAddMonoidHom 1 fun x ↦ by simpa using norm_outerToOverlap_le hb_norm hb_sep hπ r hr hr_aff j x
    have hD_cont : Continuous (diskToOverlap K) := AddMonoidHomClass.continuous_of_bound (diskToOverlap K).toAddMonoidHom 1 fun x ↦ by simpa using norm_diskToOverlap_le x
    have hΦ_eq : Φ (∑' n : ℕ, algebraMap K _ ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) j) ^ (n + 1)) =
        ∑' n : ℕ, Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) := by
      have hts := ((hsum₀ j).1.hasSum.map Φ.toAddMonoidHom hΦ_cont).tsum_eq; change _ = Φ _ at hts; rw [← hts]; dsimp only [Function.comp_def]
      exact tsum_congr fun n ↦ by change Φ _ = _; simp only [Φ, map_mul, AlgHom.commutes, map_pow, outerToOverlap_ratio_self, monomial_mul_neg_succ]
    have hΦ_ne (l : Fin M) (hlj : l ≠ j) : Φ (∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) ^ (n + 1)) =
        diskToOverlap K (∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (diskInvFactor hb_sep hπ j l hlj) ^ (n + 1)) := by
      have ht1 := ((hsum₀ l).1.hasSum.map Φ.toAddMonoidHom hΦ_cont).tsum_eq; have ht2 := ((hsumD j l hlj).1.hasSum.map (diskToOverlap K).toAddMonoidHom hD_cont).tsum_eq
      change _ = Φ _ at ht1; change _ = diskToOverlap K _ at ht2; rw [← ht1, ← ht2]; dsimp only [Function.comp_def]
      exact tsum_congr fun n ↦ by change Φ _ = (diskToOverlap K) _; simp only [Φ, map_mul, AlgHom.commutes, map_pow, outerToOverlap_ratio_ne _ _ _ _ _ _ hlj]
    have h_split : diskToOverlap K (hd j) - Φ h0 = diskToOverlap K (nonnegPart (c j)) +
        ∑' n : ℕ, Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) := by
      have hΦ_h0 : Φ h0 = - ∑ l : Fin M, Φ (∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) ^ (n + 1)) := by dsimp only [h0]; rw [map_neg, map_sum]
      have hsumD_eq : ∑ l ∈ Finset.univ.erase j, diskToOverlap K (if hlj : l = j then 0 else ∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (diskInvFactor hb_sep hπ j l hlj) ^ (n + 1)) =
          ∑ l ∈ Finset.univ.erase j, Φ (∑' n : ℕ, algebraMap K _ ((c l).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ))) * (RationalFraction.ratio (swissP b r) (swissPj b π_ε r) l) ^ (n + 1)) :=
        Finset.sum_congr rfl fun l hl ↦ by have hne := Finset.ne_of_mem_erase hl; split_ifs with hlj; exact (hne hlj).elim; exact (hΦ_ne l hne).symm
      rw [hΦ_h0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hΦ_eq]; dsimp only [hd]; rw [map_sub, map_sum, hsumD_eq]; ring
    rw [h_split]; ext m
    have hsum_neg : Summable (fun n : ℕ ↦ Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ)))) :=
      (summable_negCoeffTerm (by simp : ‖(1 : SwissOverlap K)‖ ≤ 1) (c j) (by rw [Polyannulus.norm_monomial, polyannulusWeight_unit, mul_one, norm_one])).1.congr fun n ↦ monomial_mul_neg_succ _ n
    have hneg_coeff : (∑' n : ℕ, Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ)))).coeff m =
        ∑' n : ℕ, (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ)))).coeff m :=
      (hsum_neg.hasSum.map (overlapCoeffHom K m) (continuous_overlapCoeffHom (K := K) m)).tsum_eq.symm
    rw [Polyannulus.add_coeff, diskToOverlap_coeff, hneg_coeff]
    by_cases hm : 0 ≤ m 0
    · simp only [hm, ↓reduceIte]
      have hzero (n : ℕ) : (Polyannulus.monomial (PolyannulusRadii.unit 1) (fun _ ↦ -((n + 1 : ℕ) : ℤ)) ((c j).coeff (fun _ ↦ -((n + 1 : ℕ) : ℤ)))).coeff m = 0 := by
        rw [Polyannulus.monomial_coeff]; split_ifs with h; exact absurd hm (by have h0 := congrFun h 0; dsimp at h0; omega); rfl
      rw [tsum_congr hzero, tsum_zero, add_zero]
      change (c j).coeff _ = (c j).coeff _; congr 1; ext i; rw [Fin.eq_zero i, Finsupp.single_eq_same, Int.toNat_of_nonneg hm]
    · simp only [hm, ↓reduceIte, zero_add]; have hk : -((((-m 0).toNat - 1) + 1 : ℕ) : ℤ) = m 0 := by omega
      rw [tsum_eq_single ((-m 0).toNat - 1) (fun n hn ↦ by rw [Polyannulus.monomial_coeff]; split_ifs with h; exact absurd (by have h0 := congrFun h 0; dsimp at h0; omega) hn; rfl), Polyannulus.monomial_coeff]
      split_ifs with h; · congr 1; ext i; rw [Fin.eq_zero i]; exact hk
      · exact absurd (funext fun i ↦ by rw [Fin.eq_zero i]; exact hk.symm) h
end CechSplitting
end Lib.AlgebraicGeometry.Degeneration
