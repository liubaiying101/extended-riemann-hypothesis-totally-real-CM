module

public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.FormalCocycle
public import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeSubst
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Scheme
public import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley.NewtonSlopeAlg
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Connected
import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Auxiliary Lemmas for Case 2 of Brion's Lemma 4.3.1 (`NewtonSlopeAddAux`)

Provides the Laurent-series Case 2 ratio and leading-homomorphism lemmas
(`substBiv_ratio_of_case2`, `exists_leadAlgHom_of_case2`) together with the `𝔾_a` open-chart and
generic-pair infrastructure (`gaBasicOpen`, `gaBasicOpenIso`, `gaPointOfEval`, `gaGenericPair`,
`gaGenericPair_isDominant`, `ga_smooth`, `ga_geometricallyConnected`).
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory TauCeti
open scoped Classical TensorProduct CategoryTheory.MonObj

namespace Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley

private lemma laurent_div_of_order_ge {E : Type} [Field E] {f g : LaurentSeries E} (d : ℤ)
    {c_f c_g : E} (hc_g : c_g ≠ 0) (hf_lt : ∀ m < d, f.coeff m = 0) (hf_d : f.coeff d = c_f)
    (hg_lt : ∀ m < d, g.coeff m = 0) (hg_d : g.coeff d = c_g) :
    ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = f * g⁻¹ ∧ z.constantCoeff = c_f / c_g := by
  let shift (x : LaurentSeries E) : PowerSeries E := PowerSeries.mk fun k : ℕ ↦ x.coeff (d + k)
  have hshift (x : LaurentSeries E) (hx : ∀ m < d, x.coeff m = 0) :
      HahnSeries.single d (1 : E) * HahnSeries.ofPowerSeries ℤ E (shift x) = x := by
    ext n; rw [HahnSeries.coeff_single_mul, _root_.one_mul]
    by_cases hn : n - d < 0
    · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_notin_image_support, hx n (by omega)]
      rintro ⟨k, -, hk⟩; change (k : ℤ) = n - d at hk; omega
    · obtain ⟨k, hk⟩ : ∃ k : ℕ, n - d = k := ⟨(n - d).toNat, by omega⟩
      rw [hk, HahnSeries.ofPowerSeries_apply_coeff]; simp [shift, show d + k = n by omega]
  have hu : IsUnit (shift g) := PowerSeries.isUnit_iff_constantCoeff.mpr <|
    IsUnit.mk0 _ (by simpa [shift, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hg_d] using hc_g)
  let v := (hu.unit⁻¹ : (PowerSeries E)ˣ)
  have hv_mul : shift g * (v : PowerSeries E) = 1 := hu.unit_spec ▸ hu.unit.mul_inv
  have hv_c : (v : PowerSeries E).constantCoeff = c_g⁻¹ := eq_inv_of_mul_eq_one_right <| by
    have h1 := congrArg PowerSeries.constantCoeff hv_mul
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (shift g).coeff 0 = c_g by simp [shift, hg_d]] at h1; exact h1
  have hsd : HahnSeries.single d (1 : E) * HahnSeries.single (-d) (1 : E) = 1 := by
    rw [HahnSeries.single_mul_single, add_neg_cancel, _root_.mul_one, HahnSeries.single_zero_one]
  have hginv : g⁻¹ = HahnSeries.single (-d) (1 : E) * HahnSeries.ofPowerSeries ℤ E (v : PowerSeries E) :=
    inv_eq_of_mul_eq_one_right <| by
      conv_lhs => lhs; rw [← hshift g hg_lt]
      calc (HahnSeries.single d (1 : E) * HahnSeries.ofPowerSeries ℤ E (shift g)) *
            (HahnSeries.single (-d) (1 : E) * HahnSeries.ofPowerSeries ℤ E (v : PowerSeries E))
          = (HahnSeries.single d (1 : E) * HahnSeries.single (-d) (1 : E)) *
              HahnSeries.ofPowerSeries ℤ E (shift g * (v : PowerSeries E)) := by rw [map_mul]; ring
        _ = 1 := by rw [hsd, _root_.one_mul, hv_mul, map_one]
  refine ⟨shift f * (v : PowerSeries E), ?_, ?_⟩
  · conv_rhs => lhs; rw [← hshift f hf_lt]
    rw [hginv, map_mul, ← _root_.one_mul (HahnSeries.ofPowerSeries ℤ E (shift f) * _), ← hsd]; ring
  · rw [map_mul, hv_c, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (shift f).coeff 0 = c_f by simp [shift, hf_d], div_eq_mul_inv]

@[expose] def ofPowerSeriesAlgHom (K E : Type) [Field K] [Field E] [Algebra K E] : PowerSeries E →ₐ[K] LaurentSeries E where
  toRingHom := HahnSeries.ofPowerSeries ℤ E; commutes' c := (HahnSeries.algebraMap_apply' (Γ := ℤ) c).symm

@[expose] def constantCoeffAlgHom (K E : Type) [Field K] [Field E] [Algebra K E] : PowerSeries E →ₐ[K] E where
  toRingHom := PowerSeries.constantCoeff; commutes' _ := PowerSeries.constantCoeff_C _

lemma away_lift_invSelf {K R B : Type} [CommSemiring K] [CommRing R] [Field B] [Algebra K R] [Algebra K B]
    {x : R} {f : R →ₐ[K] B} (hf : IsUnit (f x)) :
    IsLocalization.Away.liftAlgHom (S := Localization.Away x) x hf (IsLocalization.Away.invSelf x) = (f x)⁻¹ := by
  have h1 := congrArg (IsLocalization.Away.liftAlgHom (S := Localization.Away x) x hf)
    (IsLocalization.mk'_spec' (Localization.Away x) (1 : R) ⟨x, Submonoid.mem_powers x⟩)
  simp only [map_mul, map_one, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq] at h1
  exact eq_inv_of_mul_eq_one_right (by simpa [IsLocalization.Away.invSelf] using h1)

lemma lift_ofPowerSeries_of_adjoin {K E R_U : Type} [Field K] [Field E] [Algebra K E] [CommRing R_U] [Algebra K R_U]
    {M : ℕ} {y : Fin M → R_U} (hy_gen : Algebra.adjoin K (Set.range y) = ⊤) (f : R_U →ₐ[K] LaurentSeries E) (g₀ : R_U →ₐ[K] E)
    (hz : ∀ j : Fin M, ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = f (y j) ∧ z.constantCoeff = g₀ (y j)) :
    ∃ Ψ : R_U →ₐ[K] PowerSeries E, (ofPowerSeriesAlgHom K E).comp Ψ = f ∧ (constantCoeffAlgHom K E).comp Ψ = g₀ := by
  have hr (r : R_U) : r ∈ Algebra.adjoin K (Set.range y) := hy_gen ▸ Algebra.mem_top
  have hmem (r : R_U) : f r ∈ (ofPowerSeriesAlgHom K E).range :=
    Algebra.adjoin_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ let ⟨z, hzf, _⟩ := hz j; ⟨z, hzf⟩)
      (fun c ↦ ⟨algebraMap K (PowerSeries E) c, ((ofPowerSeriesAlgHom K E).commutes c).trans (f.commutes c).symm⟩)
      (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Subalgebra.add_mem _ ha hb)
      (fun _ _ _ _ ha hb ↦ by rw [map_mul]; exact Subalgebra.mul_mem _ ha hb) (hr r)
  let eS := AlgEquiv.ofInjective (ofPowerSeriesAlgHom K E) HahnSeries.ofPowerSeries_injective
  let Ψ := eS.symm.toAlgHom.comp (f.codRestrict (ofPowerSeriesAlgHom K E).range hmem)
  have hΨ_comp : (ofPowerSeriesAlgHom K E).comp Ψ = f := AlgHom.ext fun r ↦ congrArg Subtype.val (eS.apply_symm_apply ⟨f r, hmem r⟩)
  refine ⟨Ψ, hΨ_comp, AlgHom.ext fun r ↦ Algebra.adjoin_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ by
    obtain ⟨z, hzf, hzg⟩ := hz j
    have hzΨ : Ψ (y j) = z := HahnSeries.ofPowerSeries_injective <|
      (show (ofPowerSeriesAlgHom K E) (Ψ (y j)) = f (y j) by rw [← AlgHom.comp_apply, hΨ_comp]).trans hzf.symm
    change (Ψ (y j)).constantCoeff = g₀ (y j); rw [hzΨ, hzg])
    (fun c ↦ by simp) (fun _ _ _ _ ha hb ↦ by simp only [map_add] at *; rw [ha, hb])
    (fun _ _ _ _ ha hb ↦ by simp only [map_mul] at *; rw [ha, hb]) (hr r)⟩

private lemma laurent_pow_order_and_lead {E : Type} [Field E] {f : LaurentSeries E} {d : ℤ} {c : E} (hc : c ≠ 0)
    (h_lt : ∀ m < d, f.coeff m = 0) (h_d : f.coeff d = c) (n : ℕ) :
    (∀ m < (n : ℤ) * d, (f ^ n).coeff m = 0) ∧ (f ^ n).coeff ((n : ℤ) * d) = c ^ n := by
  induction n with
  | zero => refine ⟨fun m hm ↦ ?_, by simp⟩; simp only [pow_zero, HahnSeries.coeff_one]; split_ifs with h0 <;> [subst h0; rfl]; simp at hm
  | succ n ih =>
    have hsucc : (n : ℤ) * d + d = ((n + 1 : ℕ) : ℤ) * d := by push_cast; ring
    refine ⟨fun m hm ↦ ?_, ?_⟩
    · rw [pow_succ, HahnSeries.coeff_mul]; refine Finset.sum_eq_zero fun ij hij ↦ ?_
      obtain ⟨h1, h2, hsum⟩ := Finset.mem_antidiagonal.mp hij
      have hi := not_lt.mp fun hlt ↦ h1 (ih.1 ij.1 hlt); have hj := not_lt.mp fun hlt ↦ h2 (h_lt ij.2 hlt); omega
    · rw [pow_succ, HahnSeries.coeff_mul, ← hsucc, Finset.sum_eq_single ((n : ℤ) * d, d)]
      · rw [ih.2, h_d, pow_succ]
      · intro ij hij hne; by_contra h0
        have hi := not_lt.mp fun hlt ↦ left_ne_zero_of_mul h0 (ih.1 ij.1 hlt)
        have hj := not_lt.mp fun hlt ↦ right_ne_zero_of_mul h0 (h_lt ij.2 hlt)
        have hsum := (Finset.mem_antidiagonal.mp hij).2.2; exact hne (Prod.ext (by omega) (by omega))
      · intro hnot; by_contra; exact hnot (Finset.mem_antidiagonal.mpr ⟨by
          rw [HahnSeries.mem_support, ih.2]; exact pow_ne_zero _ hc, by rw [HahnSeries.mem_support, h_d]; exact hc, rfl⟩)

lemma substBiv_ratio_of_case2 {K E : Type} [Field K] [Field E] [Algebra K E] {M : ℕ} {R_U : Type} [CommRing R_U] [Algebra K R_U]
    (y : Fin M → R_U) (h : BivBounded K) (hh0 : h.1.constantCoeff = 1) (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0)
    (e : Fin M → ℕ) (Φ_loc : R_U →ₐ[K] Localization.Away h)
    (hΦ_y : ∀ j : Fin M, Φ_loc (y j) = algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j))
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {j₀ : Fin M}
    (hle : ∀ j : Fin M, e j • gaussVal h.1 ((r : ℚ) / s) ≤ gaussVal (q j).1 ((r : ℚ) / s))
    (heq : gaussVal (q j₀).1 ((r : ℚ) / s) = e j₀ • gaussVal h.1 ((r : ℚ) / s)) (hqj₀ : (q j₀).1 ≠ 0)
    (c : E) (v₁ b₁ : PowerSeries E) (hc : (weightPoly h r s (substLead r s hr hs h).order).eval₂ (algebraMap K E) c ≠ 0) :
    let d_h := (substLead r s hr hs h).order; let φ₁ : PowerSeries E := PowerSeries.X ^ s * (1 + PowerSeries.X * v₁)
    let ξ : PowerSeries E := PowerSeries.X ^ r * (PowerSeries.C c + PowerSeries.X * b₁)
    have hφ₁0 : φ₁.constantCoeff = 0 := by simp [φ₁, hs.ne']
    have hφ₁_ne : φ₁ ≠ 0 := mul_ne_zero (pow_ne_zero s PowerSeries.X_ne_zero) fun h0 ↦ (one_ne_zero : (1 : E) ≠ 0) (by simpa using congrArg PowerSeries.constantCoeff h0)
    have hξ0 : ξ.constantCoeff = 0 := by simp [ξ, hr.ne']
    ∃ (hh_ne : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ≠ 0),
      let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
      ∀ j : Fin M, ∃ z : PowerSeries E, HahnSeries.ofPowerSeries ℤ E z = S_away (Φ_loc (y j)) ∧
        z.constantCoeff = (weightPoly (q j) r s ((e j : ℤ) * d_h)).eval₂ (algebraMap K E) c / ((weightPoly h r s d_h).eval₂ (algebraMap K E) c) ^ (e j) := by
  intro d_h φ₁ ξ hφ₁0 hφ₁_ne hξ0
  obtain ⟨_, _, hq_lt, _, _, _⟩ := newton_slope_case2_substLead h hh0 q hq0 e hr hs hle heq hqj₀
  obtain ⟨hh_lt, hh_d⟩ := substBiv_order_and_lead hr hs h (fun _ hm ↦ HahnSeries.coeff_eq_zero_of_lt_order hm) c v₁ b₁
  have hh_ne : substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ≠ 0 := fun hz ↦ by rw [hz, HahnSeries.coeff_zero] at hh_d; exact hc hh_d.symm
  refine ⟨hh_ne, fun j ↦ ?_⟩
  let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
  have hS_y : S_away (Φ_loc (y j)) = substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 (q j) * (substBiv K E φ₁ hφ₁0 hφ₁_ne ξ hξ0 h ^ (e j))⁻¹ := by
    rw [hΦ_y j, map_mul, map_pow, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf (IsUnit.mk0 _ hh_ne), inv_pow]; rfl
  obtain ⟨hq_lt_j, hq_d_j⟩ := substBiv_order_and_lead hr hs (q j) (hq_lt j) c v₁ b₁
  obtain ⟨hpow_lt, hpow_d⟩ := laurent_pow_order_and_lead hc hh_lt hh_d (e j)
  obtain ⟨z, hz_eq, hz_c⟩ := laurent_div_of_order_ge ((e j : ℤ) * d_h) (pow_ne_zero _ hc) hq_lt_j hq_d_j hpow_lt hpow_d
  exact ⟨z, hz_eq.trans hS_y.symm, hz_c⟩

lemma exists_leadAlgHom_of_case2 {K : Type} [Field K] {M : ℕ} {R_U : Type} [CommRing R_U] [Algebra K R_U]
    (y : Fin M → R_U) (hy_gen : Algebra.adjoin K (Set.range y) = ⊤) (h : BivBounded K) (hh0 : h.1.constantCoeff = 1)
    (q : Fin M → BivBounded K) (hq0 : ∀ j, (q j).1.constantCoeff = 0) (e : Fin M → ℕ) (Φ_loc : R_U →ₐ[K] Localization.Away h)
    (hΦ_y : ∀ j : Fin M, Φ_loc (y j) = algebraMap (BivBounded K) (Localization.Away h) (q j) * (IsLocalization.Away.invSelf h) ^ (e j))
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {j₀ : Fin M}
    (hle : ∀ j : Fin M, e j • gaussVal h.1 ((r : ℚ) / s) ≤ gaussVal (q j).1 ((r : ℚ) / s))
    (heq : gaussVal (q j₀).1 ((r : ℚ) / s) = e j₀ • gaussVal h.1 ((r : ℚ) / s)) (hqj₀ : (q j₀).1 ≠ 0) :
    let d_h := (substLead r s hr hs h).order; let H_lead := weightPoly h r s d_h
    ∃ ψ_lead : R_U →ₐ[K] Localization.Away H_lead,
      ∀ j : Fin M, ψ_lead (y j) = algebraMap (Polynomial K) (Localization.Away H_lead) (weightPoly (q j) r s ((e j : ℤ) * d_h)) *
        (IsLocalization.Away.invSelf H_lead) ^ (e j) := by
  intro d_h H_lead
  obtain ⟨_, hH_ne, _, _, _, _⟩ := newton_slope_case2_substLead h hh0 q hq0 e hr hs hle heq hqj₀
  let E := FractionRing (Polynomial K); let c : E := algebraMap (Polynomial K) E Polynomial.X
  have heval (p : Polynomial K) : p.eval₂ (algebraMap K E) c = algebraMap (Polynomial K) E p := by
    rw [← Polynomial.aeval_def]; exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K (Polynomial K) E) Polynomial.X p).trans (by simp)
  have hc_ne : H_lead.eval₂ (algebraMap K E) c ≠ 0 := by rw [heval]; exact fun h0 ↦ hH_ne (IsFractionRing.injective (Polynomial K) E (h0.trans (map_zero _).symm))
  obtain ⟨hh_ne, hz⟩ := substBiv_ratio_of_case2 y h hh0 q hq0 e Φ_loc hΦ_y hr hs hle heq hqj₀ c 0 0 hc_ne
  let S_away := IsLocalization.Away.liftAlgHom (S := Localization.Away h) h (IsUnit.mk0 _ hh_ne)
  let vals (j : Fin M) := algebraMap (Polynomial K) (Localization.Away H_lead) (weightPoly (q j) r s ((e j : ℤ) * d_h)) * (IsLocalization.Away.invSelf H_lead) ^ (e j)
  let huH : IsUnit (IsScalarTower.toAlgHom K (Polynomial K) E H_lead) :=
    IsUnit.mk0 _ fun h0 ↦ hH_ne (IsFractionRing.injective (Polynomial K) E (h0.trans (map_zero _).symm))
  let ι_E : Localization.Away H_lead →ₐ[K] E :=
    IsLocalization.Away.liftAlgHom (f := IsScalarTower.toAlgHom K (Polynomial K) E) H_lead huH
  have hι_inj : Function.Injective ι_E := fun a b hab ↦ by
    rw [← sub_eq_zero, ← map_sub] at hab
    have hsurj := IsLocalization.surj (Submonoid.powers H_lead) (a - b)
    have hpsE := congrArg ι_E hsurj.choose_spec
    rw [map_mul, hab, zero_mul, show ι_E (algebraMap (Polynomial K) (Localization.Away H_lead) hsurj.choose.1) =
      algebraMap (Polynomial K) E hsurj.choose.1 from IsLocalization.Away.lift_eq (S := Localization.Away H_lead) H_lead huH _] at hpsE
    have hp0 : hsurj.choose.1 = 0 := IsFractionRing.injective (Polynomial K) E (hpsE.symm.trans (map_zero _).symm)
    have hps0 := hsurj.choose_spec
    rw [hp0, map_zero] at hps0
    exact sub_eq_zero.mp ((IsLocalization.map_units (Localization.Away H_lead) hsurj.choose.2).mul_left_eq_zero.mp hps0)
  let g₀ : MvPolynomial (Fin M) K →ₐ[K] R_U := MvPolynomial.aeval y
  have hg₀_surj : Function.Surjective g₀ := fun r ↦
    (hy_gen ▸ (Algebra.adjoin_le fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨MvPolynomial.X j, MvPolynomial.aeval_X y j⟩ :
      Algebra.adjoin K (Set.range y) ≤ g₀.range)) Algebra.mem_top
  have hker : RingHom.ker g₀.toRingHom ≤ RingHom.ker (MvPolynomial.aeval vals).toRingHom := fun P hP ↦ by
    rw [RingHom.mem_ker] at hP ⊢; apply hι_inj; rw [map_zero]
    have h1 : ι_E (MvPolynomial.aeval vals P) = (constantCoeffAlgHom K E) (MvPolynomial.aeval (fun j ↦ (hz j).choose) P) := by
      rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro j
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, vals, map_mul, map_pow, ι_E,
        IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq, away_lift_invSelf huH, inv_pow]
      change algebraMap (Polynomial K) E _ * (algebraMap (Polynomial K) E H_lead ^ e j)⁻¹ = ((hz j).choose).constantCoeff
      rw [(hz j).choose_spec.2, heval, heval, div_eq_mul_inv]
    have h2 : HahnSeries.ofPowerSeries ℤ E (MvPolynomial.aeval (fun j ↦ (hz j).choose) P) = 0 := by
      change (ofPowerSeriesAlgHom K E) (MvPolynomial.aeval (fun j ↦ (hz j).choose) P) = 0
      rw [← AlgHom.comp_apply (ofPowerSeriesAlgHom K E)]
      have hcomp : (ofPowerSeriesAlgHom K E).comp (MvPolynomial.aeval fun j ↦ (hz j).choose) = (S_away.comp Φ_loc).comp g₀ :=
        MvPolynomial.algHom_ext fun j ↦ by simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, g₀]; exact (hz j).choose_spec.1
      rw [hcomp, AlgHom.comp_apply]; change S_away (Φ_loc (g₀ P)) = 0; rw [show g₀ P = 0 from hP, map_zero, map_zero]
    change ι_E (MvPolynomial.aeval vals P) = 0
    rw [h1]; change (MvPolynomial.aeval (fun j ↦ (hz j).choose) P).constantCoeff = 0
    rw [HahnSeries.ofPowerSeries_injective (h2.trans (map_zero _).symm), map_zero]
  exact ⟨AlgHom.liftOfSurjective g₀ hg₀_surj (MvPolynomial.aeval vals) hker, fun j ↦ by
    simpa [g₀] using AlgHom.liftOfSurjective_apply g₀ hg₀_surj (MvPolynomial.aeval vals) hker (MvPolynomial.X j)⟩

private def symmEquivPoly (K : Type) [Field K] : SymmetricAlgebra K K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom (SymmetricAlgebra.lift ((LinearMap.ringLmapEquivSelf K K (Polynomial K)).symm Polynomial.X))
    (Polynomial.aeval (SymmetricAlgebra.ι K K 1)) (Polynomial.algHom_ext (by simp)) (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring (by simp)))

@[simp] private lemma symmEquivPoly_symm_X (K : Type) [Field K] : (symmEquivPoly K).symm Polynomial.X = SymmetricAlgebra.ι K K 1 := by simp [symmEquivPoly]

private def gaPolyIso (K : Type) [Field K] : (TauCeti.AdditiveGroup.groupScheme K).X.left ≅ Spec (CommRingCat.of (Polynomial K)) :=
  eqToIso (TauCeti.AdditiveGroup.groupScheme_X_left K) ≪≫ Scheme.Spec.mapIso (symmEquivPoly K).symm.toRingEquiv.toCommRingCatIso.op

private lemma gaPolyIso_over (K : Type) [Field K] :
    (gaPolyIso K).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = (TauCeti.AdditiveGroup.groupScheme K).X.hom := by
  rw [TauCeti.AdditiveGroup.groupScheme_X_hom, gaPolyIso]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, Quiver.Hom.unop_op, Category.assoc, ← Spec.map_comp]
  congr 2; exact congrArg CommRingCat.ofHom <| RingHom.ext fun c ↦ (symmEquivPoly K).symm.commutes c

def gaBasicOpen (K : Type) [Field K] (H_lead : Polynomial K) : (TauCeti.AdditiveGroup.groupScheme K).X.left.Opens :=
  (gaPolyIso K).hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (R := CommRingCat.of (Polynomial K)) H_lead)

lemma gaBasicOpen_nonempty {K : Type} [Field K] {H_lead : Polynomial K} (hH : H_lead ≠ 0) : Nonempty (gaBasicOpen K H_lead) := by
  let x0 : Spec (CommRingCat.of (Polynomial K)) := (⊥ : PrimeSpectrum (CommRingCat.of (Polynomial K)))
  refine ⟨⟨(gaPolyIso K).inv x0, ?_⟩⟩
  change (gaPolyIso K).hom ((gaPolyIso K).inv x0) ∈ (PrimeSpectrum.basicOpen (R := CommRingCat.of (Polynomial K)) H_lead).1
  rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; change H_lead ∉ (⊥ : PrimeSpectrum (CommRingCat.of (Polynomial K))).asIdeal; simpa using hH

private def gaBasicOpenSchemeIso (K : Type) [Field K] (H_lead : Polynomial K) :
    (gaBasicOpen K H_lead).toScheme ≅ Spec (CommRingCat.of (Localization.Away H_lead)) :=
  let U : (Spec (CommRingCat.of (Polynomial K))).Opens := PrimeSpectrum.basicOpen (R := CommRingCat.of (Polynomial K)) H_lead
  IsOpenImmersion.isoOfRangeEq ((gaBasicOpen K H_lead).ι ≫ (gaPolyIso K).hom) U.ι (by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact (gaPolyIso K).hom.homeomorph.image_preimage _) ≪≫ basicOpenIsoSpecAway (R := CommRingCat.of (Polynomial K)) H_lead

private lemma gaBasicOpenSchemeIso_hom_fac (K : Type) [Field K] (H_lead : Polynomial K) :
    (gaBasicOpenSchemeIso K H_lead).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away H_lead))) =
      (gaBasicOpen K H_lead).ι ≫ (gaPolyIso K).hom := by
  dsimp only [gaBasicOpenSchemeIso]; rw [Iso.trans_hom, Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]
  let U : (Spec (CommRingCat.of (Polynomial K))).Opens := PrimeSpectrum.basicOpen (R := CommRingCat.of (Polynomial K)) H_lead
  exact IsOpenImmersion.isoOfRangeEq_hom_fac ((gaBasicOpen K H_lead).ι ≫ (gaPolyIso K).hom) U.ι _

def gaBasicOpenIso (K : Type) [Field K] (H_lead : Polynomial K) :
    Over.mk ((gaBasicOpen K H_lead).ι ≫ (TauCeti.AdditiveGroup.groupScheme K).X.hom) ≅
      Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead)))) :=
  Over.isoMk (gaBasicOpenSchemeIso K H_lead) <| by
    change (gaBasicOpenSchemeIso K H_lead).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead))) = (gaBasicOpen K H_lead).ι ≫ _
    rw [IsScalarTower.algebraMap_eq K (Polynomial K) (Localization.Away H_lead), CommRingCat.ofHom_comp,
      Spec.map_comp, reassoc_of% (gaBasicOpenSchemeIso_hom_fac K H_lead), gaPolyIso_over]

private lemma gaBasicOpenIso_inv_ι {K : Type} [Field K] (H_lead : Polynomial K) :
    (gaBasicOpenIso K H_lead).inv.left ≫ (gaBasicOpen K H_lead).ι ≫ (gaPolyIso K).hom =
      Spec.map (CommRingCat.ofHom (algebraMap (Polynomial K) (Localization.Away H_lead))) := by
  have hid : (gaBasicOpenIso K H_lead).inv.left ≫ (gaBasicOpenSchemeIso K H_lead).hom = 𝟙 _ := congrArg Over.Hom.left (gaBasicOpenIso K H_lead).inv_hom_id
  exact (congrArg ((gaBasicOpenIso K H_lead).inv.left ≫ ·) (gaBasicOpenSchemeIso_hom_fac K H_lead)).symm.trans (by rw [← Category.assoc, hid, Category.id_comp])

private lemma gaPoint_comp_gaPolyIso {K E : Type} [Field K] [CommRing E] [Algebra K E] (c : E) :
    ((TauCeti.AdditiveGroup.schemePointsMulEquiv E).symm (Multiplicative.ofAdd c)).left ≫ (gaPolyIso K).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval c).toRingHom) := by
  rw [TauCeti.AdditiveGroup.schemePointsMulEquiv_symm_apply, TauCeti.AdditiveGroup.groupSchemePointMulEquiv_apply_left, gaPolyIso]
  change (Spec.map _ ≫ eqToHom (TauCeti.AdditiveGroup.groupScheme_X_left K).symm) ≫ eqToHom (TauCeti.AdditiveGroup.groupScheme_X_left K) ≫ Spec.map _ = _
  rw [← Category.assoc _ (eqToHom _), Category.assoc _ (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl, Category.comp_id, ← Spec.map_comp]
  congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
  exact AlgHom.congr_fun (Polynomial.algHom_ext (by simp) :
    (((TauCeti.AdditiveGroup.gaPointsMulEquiv (R := K) (A := E)).symm (Multiplicative.ofAdd c)).ofConv.comp (symmEquivPoly K).symm.toAlgHom) = Polynomial.aeval c) p

def gaPointOfEval {K E : Type} [Field K] [CommRing E] [Algebra K E] (H_lead : Polynomial K) (c : E) (hc : IsUnit (Polynomial.aeval c H_lead)) :
    (Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K)) ⟶ Over.mk ((gaBasicOpen K H_lead).ι ≫ (TauCeti.AdditiveGroup.groupScheme K).X.hom) :=
  @Over.homMk _ _ _ ((Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K))) (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead)))))
    (Spec.map (CommRingCat.ofHom (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead hc : Localization.Away H_lead →+* E)))
    (Spec.map_algHom_comp_map_algebraMap (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead hc)) ≫ (gaBasicOpenIso K H_lead).inv

lemma gaPointOfEval_comp_gaBasicOpenIso {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (H_lead : Polynomial K) (c : E) (hc : IsUnit (Polynomial.aeval c H_lead)) :
    gaPointOfEval H_lead c hc ≫ (gaBasicOpenIso K H_lead).hom =
      @Over.homMk _ _ _ ((Spec (CommRingCat.of E)).asOver (Spec (CommRingCat.of K)))
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (Localization.Away H_lead)))))
        (Spec.map (CommRingCat.ofHom (IsLocalization.Away.liftAlgHom (S := Localization.Away H_lead) H_lead hc : Localization.Away H_lead →+* E)))
        (Spec.map_algHom_comp_map_algebraMap _) := by simp only [gaPointOfEval, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma gaPointOfEval_comp_openι {K E : Type} [Field K] [CommRing E] [Algebra K E]
    (H_lead : Polynomial K) (c : E) (hc : IsUnit (Polynomial.aeval c H_lead)) :
    gaPointOfEval H_lead c hc ≫ openι (gaBasicOpen K H_lead) = (TauCeti.AdditiveGroup.schemePointsMulEquiv E).symm (Multiplicative.ofAdd c) := by
  ext1; rw [← cancel_mono (gaPolyIso K).hom, gaPoint_comp_gaPolyIso]
  change (Spec.map _ ≫ (gaBasicOpenIso K H_lead).inv.left) ≫ (gaBasicOpen K H_lead).ι ≫ (gaPolyIso K).hom = _
  rw [Category.assoc, gaBasicOpenIso_inv_ι, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2; exact RingHom.ext fun p ↦ IsLocalization.Away.lift_eq (S := Localization.Away H_lead) H_lead hc p

private def polyTensorEquivMvPoly (K : Type) [Field K] : Polynomial K ⊗[K] Polynomial K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (Algebra.TensorProduct.lift (Polynomial.aeval (MvPolynomial.X 0)) (Polynomial.aeval (MvPolynomial.X 1)) (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval ![Polynomial.X ⊗ₜ[K] 1, 1 ⊗ₜ[K] Polynomial.X]) (MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp)
    (Algebra.TensorProduct.ext (Polynomial.algHom_ext (by simp)) (Polynomial.algHom_ext (by simp)))

lemma mvPoly_eval_ne_zero {K : Type} [Field K] {H_lead : Polynomial K} (hH : H_lead ≠ 0)
    (p : MvPolynomial (Fin 2) K) (ev : MvPolynomial (Fin 2) K →ₐ[K] Polynomial K) (hev : ev p = Polynomial.X) :
    H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) p) ≠ 0 := by
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂; intro h0
  have h1 : Polynomial.eval₂ (algebraMap K A₂) p H_lead = 0 := IsFractionRing.injective A₂ E <| by
    rw [map_zero, Polynomial.hom_eval₂, ← IsScalarTower.algebraMap_eq K A₂ E]; exact h0
  have h2 := congrArg ev.toRingHom h1
  have hevc : ev.toRingHom.comp (algebraMap K A₂) = algebraMap K (Polynomial K) := RingHom.ext fun c ↦ ev.commutes c
  rw [map_zero, Polynomial.hom_eval₂, hevc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hev, ← Polynomial.aeval_def] at h2
  exact hH (by simpa [Polynomial.aeval_X_left] using h2)

def gaGenericPair {K : Type} [Field K] (H_lead : Polynomial K)
    (hc₁ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0)) ≠ 0)
    (hc₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0)
    (hc₁₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0) +
       algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0) :
    (Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 2) K)))).asOver (Spec (CommRingCat.of K)) ⟶
      Over.mk ((mulDomain (TauCeti.AdditiveGroup.groupScheme K).X (gaBasicOpen K H_lead)).ι ≫
        ((TauCeti.AdditiveGroup.groupScheme K).X ⊗ (TauCeti.AdditiveGroup.groupScheme K).X).hom) :=
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂; let W := gaBasicOpen K H_lead
  let c₁ : E := algebraMap A₂ E (MvPolynomial.X 0); let c₂ : E := algebraMap A₂ E (MvPolynomial.X 1)
  let p₁ := gaPointOfEval H_lead c₁ (IsUnit.mk0 _ hc₁); let p₂ := gaPointOfEval H_lead c₂ (IsUnit.mk0 _ hc₂)
  let p₁₂ := gaPointOfEval H_lead (c₁ + c₂) (IsUnit.mk0 _ hc₁₂); let p_lift := lift (p₁ ≫ openι W) (p₂ ≫ openι W)
  liftToOpen (mulDomain (TauCeti.AdditiveGroup.groupScheme K).X W) p_lift fun t ↦ ⟨⟨
    by change (p_lift ≫ fst _ _).left t ∈ W; rw [lift_fst, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₁.left t).2,
    by change (p_lift ≫ snd _ _).left t ∈ W; rw [lift_snd, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₂.left t).2⟩,
    by change (p_lift ≫ μ[_]).left t ∈ W
       have hmul : p_lift ≫ μ[(TauCeti.AdditiveGroup.groupScheme K).X] = p₁₂ ≫ openι W := by
         change (p₁ ≫ openι W) * (p₂ ≫ openι W) = p₁₂ ≫ openι W
         rw [gaPointOfEval_comp_openι, gaPointOfEval_comp_openι, gaPointOfEval_comp_openι, ← map_mul, ← ofAdd_add]
       rw [hmul, Over.comp_left, Scheme.Hom.comp_apply]; exact (p₁₂.left t).2⟩

lemma gaGenericPair_comp_openι {K : Type} [Field K] (H_lead : Polynomial K)
    {hc₁ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0)) ≠ 0}
    {hc₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0}
    {hc₁₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0) +
       algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0} :
    gaGenericPair H_lead hc₁ hc₂ hc₁₂ ≫ openι (mulDomain (TauCeti.AdditiveGroup.groupScheme K).X (gaBasicOpen K H_lead)) =
      lift (gaPointOfEval H_lead (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0)) (IsUnit.mk0 _ (by simpa [Polynomial.aeval_def] using hc₁)) ≫ openι (gaBasicOpen K H_lead))
           (gaPointOfEval H_lead (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) (IsUnit.mk0 _ (by simpa [Polynomial.aeval_def] using hc₂)) ≫ openι (gaBasicOpen K H_lead)) := by apply Over.OverMorphism.ext; exact IsOpenImmersion.lift_fac _ _ _

lemma gaGenericPair_isDominant {K : Type} [Field K] (H_lead : Polynomial K)
    (hc₁ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0)) ≠ 0)
    (hc₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K))) (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0)
    (hc₁₂ : H_lead.eval₂ (algebraMap K (FractionRing (MvPolynomial (Fin 2) K)))
      (algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 0) +
       algebraMap (MvPolynomial (Fin 2) K) (FractionRing (MvPolynomial (Fin 2) K)) (MvPolynomial.X 1)) ≠ 0) :
    IsDominant (gaGenericPair H_lead hc₁ hc₂ hc₁₂).left := by
  let A₂ := MvPolynomial (Fin 2) K; let E := FractionRing A₂; let W := gaBasicOpen K H_lead
  let c₁ : E := algebraMap A₂ E (MvPolynomial.X 0); let c₂ : E := algebraMap A₂ E (MvPolynomial.X 1)
  let p₁ := gaPointOfEval H_lead c₁ (IsUnit.mk0 _ hc₁); let p₂ := gaPointOfEval H_lead c₂ (IsUnit.mk0 _ hc₂)
  let H_Ga := (TauCeti.AdditiveGroup.groupScheme K).X; let p_lift := lift (p₁ ≫ openι W) (p₂ ≫ openι W)
  have hp_comp : (gaGenericPair H_lead hc₁ hc₂ hc₁₂).left ≫ (mulDomain H_Ga W).ι = p_lift.left := IsOpenImmersion.lift_fac _ _ _
  suffices IsDominant p_lift.left by rw [← hp_comp] at this; exact IsDominant.of_comp_of_isOpenImmersion _ (mulDomain H_Ga W).ι
  let e_poly_pb : pullback H_Ga.hom H_Ga.hom ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) (Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K)))) :=
    { hom := pullback.map _ _ _ _ (gaPolyIso K).hom (gaPolyIso K).hom (𝟙 _) (by rw [Category.comp_id, gaPolyIso_over]) (by rw [Category.comp_id, gaPolyIso_over])
      inv := pullback.map _ _ _ _ (gaPolyIso K).inv (gaPolyIso K).inv (𝟙 _) (by rw [Category.comp_id, ← gaPolyIso_over, Iso.inv_hom_id_assoc]) (by rw [Category.comp_id, ← gaPolyIso_over, Iso.inv_hom_id_assoc])
      hom_inv_id := pullback.hom_ext (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]) (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp])
      inv_hom_id := pullback.hom_ext (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]) (by dsimp only [pullback.map]; rw [Category.assoc, pullback.lift_snd, ← Category.assoc, pullback.lift_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]) }
  let e_prod : pullback H_Ga.hom H_Ga.hom ≅ Spec (CommRingCat.of A₂) :=
    e_poly_pb ≪≫ pullbackSpecIso K (Polynomial K) (Polynomial K) ≪≫ Scheme.Spec.mapIso (polyTensorEquivMvPoly K).symm.toRingEquiv.toCommRingCatIso.op
  let p_lift_left : Spec (CommRingCat.of E) ⟶ pullback H_Ga.hom H_Ga.hom := p_lift.left
  have hp_eq : p_lift_left = Spec.map (CommRingCat.ofHom (algebraMap A₂ E)) ≫ e_prod.inv := by
    apply pullback.hom_ext
    · rw [← cancel_mono (gaPolyIso K).hom, show p_lift_left ≫ pullback.fst H_Ga.hom H_Ga.hom = (p₁ ≫ openι W).left by change (p_lift ≫ fst H_Ga H_Ga).left = _; rw [lift_fst]]
      erw [gaPointOfEval_comp_openι, gaPoint_comp_gaPolyIso]
      simp only [e_prod, e_poly_pb, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
        Category.assoc, pullback.lift_fst, Iso.inv_hom_id, Category.comp_id, pullbackSpecIso_inv_fst_assoc, ← Spec.map_comp]
      symm; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      exact RingHom.congr_fun (congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp [c₁, polyTensorEquivMvPoly]) :
        ((IsScalarTower.toAlgHom K A₂ E).comp (polyTensorEquivMvPoly K).toAlgHom).comp Algebra.TensorProduct.includeLeft = Polynomial.aeval c₁)) p
    · rw [← cancel_mono (gaPolyIso K).hom, show p_lift_left ≫ pullback.snd H_Ga.hom H_Ga.hom = (p₂ ≫ openι W).left by change (p_lift ≫ snd H_Ga H_Ga).left = _; rw [lift_snd]]
      erw [gaPointOfEval_comp_openι, gaPoint_comp_gaPolyIso]
      simp only [e_prod, e_poly_pb, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, Quiver.Hom.unop_op,
        Category.assoc, pullback.lift_snd, Iso.inv_hom_id, Category.comp_id, pullbackSpecIso_inv_snd_assoc, ← Spec.map_comp]
      symm; congr 1; apply CommRingCat.hom_ext; apply RingHom.ext; intro p
      exact RingHom.congr_fun (congrArg AlgHom.toRingHom (Polynomial.algHom_ext (by simp [c₂, polyTensorEquivMvPoly]) :
        ((IsScalarTower.toAlgHom K A₂ E).comp (polyTensorEquivMvPoly K).toAlgHom).comp Algebra.TensorProduct.includeRight = Polynomial.aeval c₂)) p
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom (algebraMap A₂ E))) := ⟨RingHom.denseRange_comap_of_injective _ (IsFractionRing.injective A₂ E)⟩
  change IsDominant p_lift_left; rw [hp_eq]; exact ⟨e_prod.inv.surjective.denseRange.comp hdom.denseRange e_prod.inv.continuous⟩

lemma ga_smooth (K : Type) [Field K] : Smooth (TauCeti.AdditiveGroup.groupScheme K).X.hom := by
  have hsm := (TauCeti.algebraSmooth_iff_smooth_hopfSpec K (TauCeti.AdditiveGroup.coordinateHopfAlgebra K)).mp ((TauCeti.smoothCommHopfAlgProperty_iff _).mpr inferInstance)
  rw [TauCeti.smoothAffineGroupSchemeProperty_iff] at hsm; dsimp only at hsm; rwa [← TauCeti.AdditiveGroup.groupScheme_def K] at hsm

lemma ga_geometricallyConnected (K : Type) [Field K] : GeometricallyConnected (TauCeti.AdditiveGroup.groupScheme K).X.hom := by
  have hgc := (TauCeti.geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec K (TauCeti.AdditiveGroup.coordinateHopfAlgebra K)).mp (TauCeti.AdditiveGroup.geometricallyConnectedCommHopfAlgProperty_coordinateHopfAlgebra K)
  rwa [← TauCeti.AdditiveGroup.groupScheme_def K] at hgc

end Lib.AlgebraicGeometry.AlgebraicGroup.Commutative.Chevalley
