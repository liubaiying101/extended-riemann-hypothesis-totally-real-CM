module

public import Lib.AlgebraicGeometry.Degeneration.FourierAlgebraicBase
public import TauCeti.Analysis.Normed.Ring.Quotient.Basic
public import TauCeti.RingTheory.Affinoid.LaurentFraction.Basic
public import TauCeti.RingTheory.Affinoid.QuotientNorm
import Lib.AlgebraicGeometry.Degeneration.PeriodLatticeCompact
import Lib.AlgebraicGeometry.Degeneration.PolyannulusAffinoid
import Mathlib.Tactic.Lemma
import TauCeti.Analysis.Normed.Group.Quotient

/-!
# Closed Unit Ball and Norm Lemmas for `LaurentAway`

Defines `TateSub`, `LaurentAway h`, `LaurentAwayBall h := {x : LaurentAway h | ‖x‖ ≤ 1}`,
and the foundational norm bounds (`exists_lift_norm_le`, `norm_mul_hY_sub_one`,
`norm_pow_mul_unitTorusInt_eq`, `laurentAway_subsingleton_of_norm_lt_one`) used to build
the compatible truncations and `ϖ`-adic inverse-limit property in `FourierAlgebraicLaurent`.
-/

@[expose] public section
noncomputable section

open Filter TauCeti TauCeti.MvPowerSeries
open scoped Topology

namespace Lib.AlgebraicGeometry.Degeneration

section LaurentAwayBase

variable {V E : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]

lemma unit_polyWeight' {g : ℕ} (m : Fin g → ℤ) :
    polyannulusWeight (PolyannulusRadii.unit g).ρ (PolyannulusRadii.unit g).R m = 1 :=
  polyannulusWeight_one m

/-- Restricted 1-variable power series ring over the unit polyannulus `Polyannulus K g (unit g)`. -/
abbrev TateSub (V E : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [IsAdicComplete (IsLocalRing.maximalIdeal V) V] [Field E] [Algebra V E] [IsFractionRing V E]
    (g : ℕ) :=
  _root_.MvPowerSeries.IsRestricted.subring
    (R := Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (fun _ : Fin 1 ↦ 1)

/-- The Laurent localization `T₁⟨h⁻¹⟩` of the unit polyannulus at `h : UnitTorusInt V E g`. -/
abbrev LaurentAway {g : ℕ} (h : UnitTorusInt V E g) :=
  TauCeti.LaurentFraction (Fin.elim0 : Fin 0 → Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
    (fun _ : Fin 1 ↦ (h : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)))

@[instance_reducible]
instance instAlgebraDVRLau {g : ℕ} (h : UnitTorusInt V E g) : Algebra V (LaurentAway h) :=
  Algebra.compHom (LaurentAway h) (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)))

instance instIsScalarTowerDVRLau {g : ℕ} (h : UnitTorusInt V E g) :
    IsScalarTower V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (LaurentAway h) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

instance instIsScalarTowerDVRFracLau {g : ℕ} (h : UnitTorusInt V E g) :
    IsScalarTower V (DVRFrac V E) (LaurentAway h) :=
  IsScalarTower.of_algebraMap_eq fun v ↦
    (IsScalarTower.algebraMap_apply V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
      (LaurentAway h) v).trans rfl

instance instIsClosedLaurentIdealUnitTorus {g : ℕ} (h : UnitTorusInt V E g) :
    IsClosed (laurentFractionIdeal
      (Fin.elim0 : Fin 0 → Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
      (fun _ : Fin 1 ↦ (h : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) : Set (TateSub V E g)) :=
  ((isAffinoidAlgebra_polyannulus (isValueGroupRadii_unit (DVRFrac V E) g)).isRestricted_subring
    (τ := Fin 1)).isClosed_ideal _

/-- The closed unit ball `{x : LaurentAway h | ‖x‖ ≤ 1}` as a `V`-subalgebra. -/
def LaurentAwayBall {g : ℕ} (h : UnitTorusInt V E g) : Subalgebra V (LaurentAway h) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := (norm_mul_le a b).trans ((mul_le_mul_of_nonneg_left hb (norm_nonneg a)).trans (by simpa using ha))
  one_mem' := (Ideal.Quotient.norm_one_le _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ by
    simp only [OneMemClass.coe_one, _root_.MvPowerSeries.coeff_one]; split_ifs <;> simp [Finsupp.prod])
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' v := by
    refine (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_)
    have hcoe : ((algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g)
        (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v) : _root_.MvPowerSeries (Fin 1) _)) =
        _root_.MvPowerSeries.C (algebraMap V (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) v) := rfl
    rw [hcoe, _root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    split_ifs
    · change ‖Polyannulus.monomial (PolyannulusRadii.unit g) 0 (algebraMap V (DVRFrac V E) v)‖ ≤ 1
      rw [Polyannulus.norm_monomial, unit_polyWeight', mul_one]; exact norm_algebraMap_le_one v
    · simp

lemma mvCoeff_norm_le {g : ℕ} (F : TateSub V E g) (t : Fin 1 →₀ ℕ) : ‖F.1.coeff t‖ ≤ ‖F‖ := by
  simpa [Finsupp.prod] using (_root_.MvPowerSeries.norm_le_iff.mp (le_refl ‖F‖)) t

lemma norm_lt_zpow_imp_le_succ {g : ℕ} {c : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)}
    (k₀ : ℤ) (hc : ‖c‖ < (1 / 2 : ℝ) ^ k₀) : ‖c‖ ≤ (1 / 2 : ℝ) ^ (k₀ + 1) := by
  obtain ⟨m, hm⟩ := Polyannulus.exists_norm_coeff_mul_weight_eq_norm c
  rw [unit_polyWeight', mul_one] at hm; rw [← hm] at hc ⊢
  by_cases h0 : c.coeff m = 0
  · rw [h0, norm_zero]; exact zpow_nonneg (by norm_num) _
  · obtain ⟨k, hk⟩ := exists_norm_eq_half_zpow_dvrFrac (Units.mk0 (c.coeff m) h0)
    simp only [Units.val_mk0] at hk; rw [hk] at hc ⊢
    exact zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) (by
      by_contra! hle
      exact ((zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) ≤ 1)
        (by omega : k ≤ k₀)).trans_lt' hc).false)

lemma exists_lift_norm_le {g : ℕ} {h : UnitTorusInt V E g} (x : LaurentAway h) (k₀ : ℤ)
    (hx : ‖x‖ ≤ (1 / 2 : ℝ) ^ (k₀ + 1)) :
    ∃ F : TateSub V E g, Ideal.Quotient.mk _ F = x ∧ ‖F‖ ≤ (1 / 2 : ℝ) ^ (k₀ + 1) := by
  have hlt : ‖x‖ < (1 / 2 : ℝ) ^ k₀ := hx.trans_lt (by
    rw [zpow_add₀ (by norm_num), zpow_one]; exact mul_lt_of_lt_one_right (by positivity) (by norm_num))
  obtain ⟨F, hFx, hFn⟩ := Ideal.Quotient.exists_norm_mk_lt x (sub_pos.mpr hlt); rw [add_sub_cancel] at hFn
  refine ⟨F, hFx, _root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_⟩
  simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  exact norm_lt_zpow_imp_le_succ k₀ ((mvCoeff_norm_le F t).trans_lt hFn)

lemma norm_mul_hY_sub_one {g : ℕ}
    {h₁ : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)} (hh₁ : ‖h₁‖ ≤ 1)
    (G : _root_.MvPowerSeries (Fin 1) (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)))
    {M : ℝ} (hM : ∀ t, ‖((_root_.MvPowerSeries.C h₁ * _root_.MvPowerSeries.X 0 - 1) * G).coeff t‖ ≤ M) :
    ∀ t, ‖G.coeff t‖ ≤ M := by
  have hrec (k : ℕ) : ‖G.coeff (Finsupp.single 0 k)‖ ≤ M := by
    induction k with
    | zero =>
      have h0 := hM 0
      rw [sub_mul, map_sub, _root_.MvPowerSeries.one_mul, mul_assoc, _root_.MvPowerSeries.coeff_C_mul,
        _root_.MvPowerSeries.coeff_mul, Finsupp.antidiagonal_zero, Finset.sum_singleton,
        _root_.MvPowerSeries.coeff_X, ite_eq_right (fun h ↦ absurd (congrArg (· (0 : Fin 1)) h) (by simp)),
        zero_mul, mul_zero, zero_sub, norm_neg] at h0; simpa using h0
    | succ k ih =>
      have hX : (_root_.MvPowerSeries.X (0 : Fin 1) * G).coeff (Finsupp.single 0 (k + 1)) =
          G.coeff (Finsupp.single 0 k) := by
        rw [_root_.MvPowerSeries.coeff_mul, Finset.sum_eq_single (Finsupp.single 0 1, Finsupp.single 0 k)]
        · rw [_root_.MvPowerSeries.coeff_X, ite_eq_left rfl, one_mul]
        · intro p hp hne; rw [_root_.MvPowerSeries.coeff_X]; split_ifs with h1
          · exfalso; apply hne; rw [Prod.ext_iff]; refine ⟨h1, ?_⟩
            rw [Finset.mem_antidiagonal, h1] at hp
            have h0 := congrArg (fun q : Fin 1 →₀ ℕ ↦ q 0) hp
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at h0
            exact Finsupp.ext fun i ↦ by rw [show i = 0 from Subsingleton.elim i 0]; simp only [Finsupp.single_eq_same]; omega
          · simp
        · intro hab; exfalso; apply hab; rw [Finset.mem_antidiagonal, ← Finsupp.single_add, add_comm]
      rw [show G.coeff (Finsupp.single 0 (k + 1)) = h₁ * G.coeff (Finsupp.single 0 k) +
          (-((_root_.MvPowerSeries.C h₁ * _root_.MvPowerSeries.X 0 - 1) * G).coeff (Finsupp.single 0 (k + 1))) by
        rw [sub_mul, map_sub, _root_.MvPowerSeries.one_mul, mul_assoc, _root_.MvPowerSeries.coeff_C_mul, hX]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans
        ((mul_le_mul hh₁ ih (norm_nonneg _) zero_le_one).trans (by simp))) (by simpa [norm_neg] using hM _))
  intro t; rw [show t = Finsupp.single 0 (t 0) from Finsupp.ext fun i ↦ by fin_cases i; simp]; exact hrec (t 0)

omit [IsAdicComplete (IsLocalRing.maximalIdeal V) V] in
private lemma truncZero_domain_mul_ne_zero {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {p q : MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ))} (hp : p ≠ 0) (hq : q ≠ 0) :
    p * q ≠ 0 := by
  classical
  have : (Ideal.span ({ϖ} : Set V)).IsPrime := (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ.prime
  have : IsDomain (TruncRing ϖ 0) := by
    change IsDomain (V ⧸ Ideal.span ({ϖ ^ (0 + 1)} : Set V)); rw [pow_one]; exact Ideal.Quotient.isDomain _
  let Sp : Finset (Lex (Fin g → ℤ)) := p.coeff.support.image fun m ↦ toLex (torusIndexEquiv g m)
  let Sq : Finset (Lex (Fin g → ℤ)) := q.coeff.support.image fun m ↦ toLex (torusIndexEquiv g m)
  have hSp : Sp.Nonempty := (Finsupp.support_nonempty_iff.mpr fun hc ↦ hp (by ext m; exact congrArg (· m) hc)).image _
  have hSq : Sq.Nonempty := (Finsupp.support_nonempty_iff.mpr fun hc ↦ hq (by ext m; exact congrArg (· m) hc)).image _
  let a₀ := Sp.max' hSp; let b₀ := Sq.max' hSq
  let mp := (torusIndexEquiv g).symm (ofLex a₀); let mq := (torusIndexEquiv g).symm (ofLex b₀)
  have hmp : mp ∈ p.coeff.support := by
    obtain ⟨m, _, hma⟩ := Finset.mem_image.mp (Finset.max'_mem Sp hSp)
    rwa [show mp = m from ((torusIndexEquiv g).symm_apply_eq.mpr (congrArg ofLex hma).symm)]
  have hmq : mq ∈ q.coeff.support := by
    obtain ⟨m, _, hmb⟩ := Finset.mem_image.mp (Finset.max'_mem Sq hSq)
    rwa [show mq = m from ((torusIndexEquiv g).symm_apply_eq.mpr (congrArg ofLex hmb).symm)]
  intro h0
  have hc := congrArg (fun r : MonoidAlgebra (TruncRing ϖ 0) (Multiplicative (Fin g →₀ ℤ)) ↦ r.coeff (mp * mq)) h0
  rw [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_mul, Finsupp.sum] at hc
  rw [Finset.sum_eq_single_of_mem mp hmp, Finsupp.sum, Finset.sum_eq_single_of_mem mq hmq, ite_eq_left rfl] at hc
  · exact mul_ne_zero (Finsupp.mem_support_iff.mp hmp) (Finsupp.mem_support_iff.mp hmq) hc
  · intro y _ hyq; rw [ite_eq_right]; exact fun heq ↦ hyq (mul_left_cancel heq)
  · intro x hx hxp; rw [Finsupp.sum, Finset.sum_eq_zero]; intro y hy; rw [ite_eq_right]; intro heq
    have hax : toLex (torusIndexEquiv g x) ≤ a₀ := Finset.le_max' Sp _ (Finset.mem_image_of_mem _ hx)
    have hby : toLex (torusIndexEquiv g y) ≤ b₀ := Finset.le_max' Sq _ (Finset.mem_image_of_mem _ hy)
    have hsum : toLex (torusIndexEquiv g x) + toLex (torusIndexEquiv g y) = a₀ + b₀ := by
      have h2 (u v : Multiplicative (Fin g →₀ ℤ)) : torusIndexEquiv g (u * v) = torusIndexEquiv g u + torusIndexEquiv g v := by
        ext i; simp [torusIndexEquiv]
      have h1 := congrArg (torusIndexEquiv g) heq; rw [h2, h2] at h1; simpa [mp, mq] using congrArg toLex h1
    have hax_eq : toLex (torusIndexEquiv g x) = a₀ :=
      le_antisymm hax (not_lt.mp fun hlt ↦ (add_lt_add_of_lt_of_le hlt hby).ne hsum)
    exact hxp ((torusIndexEquiv g).eq_symm_apply.mpr (congrArg ofLex hax_eq))

private lemma norm_mul_eq_one_of_norm_eq_one {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {h f : UnitTorusInt V E g} (hh : ‖h.1‖ = 1) (hf : ‖f.1‖ = 1) : ‖h.1 * f.1‖ = 1 := by
  refine le_antisymm ((norm_mul_le _ _).trans (by rw [hh, hf, mul_one])) ?_
  have h0h : unitTorusIntToTrunc hϖ 0 h ≠ 0 := by rw [ne_eq, unitTorusIntToTrunc_eq_zero_iff, hh]; norm_num
  have h0f : unitTorusIntToTrunc hϖ 0 f ≠ 0 := by rw [ne_eq, unitTorusIntToTrunc_eq_zero_iff, hf]; norm_num
  have hgt : (1 / 2 : ℝ) ^ (0 + 1 : ℕ) < ‖h.1 * f.1‖ := by
    by_contra! hle
    exact truncZero_domain_mul_ne_zero hϖ h0h h0f (by
      rw [← map_mul]; exact (unitTorusIntToTrunc_eq_zero_iff hϖ 0 (h * f)).mpr hle)
  by_contra! hlt
  have hle2 := norm_lt_zpow_imp_le_succ 0 (by rwa [zpow_zero] : ‖h.1 * f.1‖ < (1 / 2 : ℝ) ^ (0 : ℤ))
  norm_num at hgt hle2; linarith

lemma norm_pow_mul_unitTorusInt_eq {ϖ : V} (hϖ : Irreducible ϖ) {g : ℕ}
    {h : UnitTorusInt V E g} (hh : ‖h.1‖ = 1) (d : ℕ) (f : UnitTorusInt V E g) :
    ‖h.1 ^ d * f.1‖ = ‖f.1‖ := by
  have h1 (f : UnitTorusInt V E g) : ‖h.1 * f.1‖ = ‖f.1‖ := by
    by_cases hf : f = 0; · simp [hf]
    have hne : f.1 ≠ 0 := Subtype.coe_ne_coe.mpr hf
    obtain ⟨m, hm⟩ := Polyannulus.exists_norm_coeff_mul_weight_eq_norm f.1; rw [unit_polyWeight', mul_one] at hm
    have hm0 : f.1.coeff m ≠ 0 := fun hc ↦ hne (norm_eq_zero.mp (by rw [← hm, hc, norm_zero]))
    obtain ⟨k_int, hk⟩ := exists_norm_eq_half_zpow_dvrFrac (Units.mk0 (f.1.coeff m) hm0); simp only [Units.val_mk0] at hk
    have hk_nn : 0 ≤ k_int := by
      have : (1 / 2 : ℝ) ^ k_int ≤ 1 := by rw [← hk, hm]; exact f.2
      by_contra! hneg; linarith [show (1 : ℝ) < (1 / 2 : ℝ) ^ k_int by
        simpa using zpow_lt_zpow_right_of_lt_one₀ (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hneg]
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hk_nn
    let π := algebraMap V (DVRFrac V E) ϖ
    have hπ_ne : π ≠ 0 := by rw [← norm_ne_zero_iff, norm_uniformizer_eq hϖ]; norm_num
    let f' : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g) := π ^ (-(k : ℤ)) • f.1
    have hf'_norm : ‖f'‖ = 1 := by rw [norm_smul, norm_zpow, norm_uniformizer_eq hϖ, ← hm, hk]; simp
    have hprod_norm : ‖h.1 * f'‖ = 1 := norm_mul_eq_one_of_norm_eq_one hϖ hh (f := ⟨f', hf'_norm.le⟩) hf'_norm
    have hsmul : h.1 * f.1 = π ^ k • (h.1 * f') := by
      dsimp [f']; rw [mul_smul_comm, smul_smul, ← zpow_natCast π k, ← zpow_add₀ hπ_ne]; simp
    rw [hsmul, norm_smul, hprod_norm, mul_one, norm_pow, norm_uniformizer_eq hϖ, ← hm, hk, zpow_natCast]
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ', mul_assoc]; exact (h1 (h ^ d * f)).trans ih

lemma laurentAway_eq_zero_of_norm_eq_zero {g : ℕ} {h : UnitTorusInt V E g} {x : LaurentAway h}
    (hx : ‖x‖ = 0) : x = 0 := by
  obtain ⟨F₀, hF₀⟩ := Ideal.Quotient.mk_surjective x
  have hcl : F₀ ∈ closure (laurentFractionIdeal (Fin.elim0 : Fin 0 → _)
      (fun _ : Fin 1 ↦ (h : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) : Set (TateSub V E g)) := by
    rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨G, hGx, hGn⟩ := Ideal.Quotient.exists_norm_mk_lt x hε
    have hGlt : ‖G‖ < ε := by simpa [hx] using hGn
    refine ⟨F₀ - G, ?_, by simpa [dist_eq_norm] using hGlt⟩
    change F₀ - G ∈ laurentFractionIdeal _ _
    rw [← Ideal.Quotient.eq, hF₀, hGx]
  rw [(instIsClosedLaurentIdealUnitTorus h).closure_eq] at hcl
  exact hF₀.symm.trans ((Ideal.Quotient.eq_zero_iff_mem).mpr hcl)

lemma laurentAway_subsingleton_of_norm_lt_one {g : ℕ} {h : UnitTorusInt V E g}
    (hh : ‖h.1‖ < 1) : Subsingleton (LaurentAway h) := by
  have hh_half : ‖h.1‖ ≤ 1 / 2 := by
    simpa using norm_lt_zpow_imp_le_succ 0 (by rwa [zpow_zero] : ‖h.1‖ < (1 / 2 : ℝ) ^ (0 : ℤ))
  have hnorm_h : ‖(Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
      (algebraMap _ _ h.1) : LaurentAway h)‖ ≤ 1 / 2 := by
    refine (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_)
    have hcoe : ((algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) h.1 :
        _root_.MvPowerSeries (Fin 1) _)) = _root_.MvPowerSeries.C h.1 := rfl
    rw [hcoe, _root_.MvPowerSeries.coeff_C]; simp only [one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
    split_ifs; exact hh_half; simp
  have hnorm_X : ‖(Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
      ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X _ 0⟩ : LaurentAway h)‖ ≤ 1 := by
    refine (Ideal.Quotient.norm_mk_le_norm _ _).trans (_root_.MvPowerSeries.norm_le_iff.mpr fun t ↦ ?_)
    simp only [_root_.MvPowerSeries.coeff_X, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]; split_ifs <;> simp
  have h1 : (1 : LaurentAway h) = Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
      (algebraMap _ _ h.1) * Ideal.Quotient.mk (laurentFractionIdeal (Fin.elim0 : Fin 0 → _) fun _ : Fin 1 ↦ h.1)
      ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X (fun _ : Fin 1 ↦ 1) 0⟩ :=
    (TauCeti.LaurentFraction.algebraMap_mul_mk_X_natAdd (f := (Fin.elim0 : Fin 0 → _))
      (g := fun _ : Fin 1 ↦ h.1) 0).symm
  have hn1 : ‖(1 : LaurentAway h)‖ ≤ 1 / 2 := by
    rw [h1]; exact (norm_mul_le _ _).trans ((mul_le_mul hnorm_h hnorm_X (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hn0 : ‖(1 : LaurentAway h)‖ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hpow (m : ℕ) : ‖(1 : LaurentAway h)‖ ≤ (1 / 2 : ℝ) ^ m := by
      induction m with
      | zero => rw [pow_zero]; exact (LaurentAwayBall h).one_mem
      | succ m ih => rw [← one_mul (1 : LaurentAway h), pow_succ']
                     exact (norm_mul_le _ _).trans ((mul_le_mul hn1 ih (norm_nonneg _) (by norm_num)).trans_eq rfl)
    exact (hpow m).trans (by linarith)
  exact subsingleton_of_zero_eq_one (laurentAway_eq_zero_of_norm_eq_zero hn0).symm

lemma laurentFractionIdeal_unitTorus_eq_span {g : ℕ} (h : UnitTorusInt V E g) :
    laurentFractionIdeal (Fin.elim0 : Fin 0 → Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))
      (fun _ : Fin 1 ↦ (h : Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g))) =
      Ideal.span {(algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) h.1 *
        ⟨_root_.MvPowerSeries.X 0, _root_.MvPowerSeries.isRestricted_X (fun _ : Fin 1 ↦ 1) 0⟩ - 1 : TateSub V E g)} := by
  rw [laurentFractionIdeal_def]
  have h0 : (Set.range fun i : Fin 0 ↦
      ⟨_root_.MvPowerSeries.X (Fin.castAdd 1 i), _root_.MvPowerSeries.isRestricted_X (fun _ : Fin 1 ↦ 1) _⟩ -
        algebraMap (Polyannulus (DVRFrac V E) g (PolyannulusRadii.unit g)) (TateSub V E g) (Fin.elim0 i)) = ∅ := by
    ext x; simp
  rw [h0, Ideal.span_empty, bot_sup_eq]
  congr 1; ext x; simp only [Set.mem_range, Set.mem_singleton_iff, Fin.exists_fin_one, eq_comm]; rfl

end LaurentAwayBase

end Lib.AlgebraicGeometry.Degeneration
