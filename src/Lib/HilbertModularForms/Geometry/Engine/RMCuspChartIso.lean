module

public import Lib.HilbertModularForms.Geometry.Compactification.DualPosBasisRefinement
public import Lib.HilbertModularForms.Geometry.Engine.RMCuspChartCriterion
public import Lib.HilbertModularForms.Geometry.Engine.RMFormalQSeriesUniq
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.AlgebraicGeometry.Fibers
import Lib.HilbertModularForms.Geometry.Engine.AnalyticallyNormalOfGRing
import Lib.HilbertModularForms.Geometry.Engine.RMThetaHolomorphic
import Lib.HilbertModularForms.Geometry.Engine.SpecialFiberConnectedBridge
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UniformSpace.Uniformizable
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import TauCeti.AlgebraicGeometry.SpecialFiber.Subscheme
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.MvPowerSeries.Ideal.Basic

/-!
# A4 Cusp Chart Homomorphism, Completion Isomorphism, and Special-Fiber Irreducibility
1. `AugC0CuspHom`: convergence, `rmAugCuspUnitSubgroup`-invariance, relation vanishing, and cusp homs into `FormalRingQ0`.
2. `AugMinCompactCuspIso`: `IsAdicComplete` on `MvPowerSeries`, `IsHausdorff` on `FormalRingQ0`, lift to `FormalRingQ0`, and `𝒪̂_{Y,x} ≃+* FormalRingQ0`.
3. `SpecialFiberIrred`: mod-`ϖ` stalk-completion descent and special-fiber normality/integrality.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex IsLocalRing Limits NumberField Over TauCeti TauCeti.AlgebraicGeometry TauCeti.Excellence
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification Lib.HilbertModularForms.Geometry.RMModuli
open scoped nonZeroDivisors NumberField Topology

namespace Lib.HilbertModularForms.Geometry.Engine

section AugC0CuspHom
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma summable_norm_quadQSeries {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F} (he : NumberField.IsTotallyPositive e) {n : ℕ} (hn : n ≠ 0) (a : F)
    (hq : ∀ x : 𝓞 F, ((n : F) / 2) * e * ((x : F) + a) ^ 2 ∈ (M : FractionalIdeal (𝓞 F)⁰ F) ∧ (((n : F) / 2) * e * ((x : F) + a) ^ 2 = 0 ∨ NumberField.IsTotallyPositive (((n : F) / 2) * e * ((x : F) + a) ^ 2)))
    (hf : ∀ ν : F, {x : 𝓞 F | ((n : F) / 2) * e * ((x : F) + a) ^ 2 = ν}.Finite) (c : 𝓞 F → ℂ) (hc : ∀ x, ‖c x‖ = 1) (τ : HilbertHalfSpace F) :
    Summable (fun ν : PosSupport M ↦ ‖(∑ x ∈ (hf ν.1).toFinset, c x) * eF ν.1 τ‖) := by
  classical
  let τ_im : HilbertHalfSpace F := fun w ↦ ⟨Complex.I * (τ w).im, by simp [(τ w).im_pos]⟩
  have hnorm_x : Summable (fun x : 𝓞 F ↦ ‖c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖) := by
    refine ((Complex.reCLM.summable (summable_rmThetaTerm he hn τ_im a 0)).congr fun x ↦ ?_).congr fun x ↦ by rw [norm_mul, hc, one_mul]
    have hre : ‖eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖ = Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) := (by rw [eF, Complex.norm_exp]; congr 1; rw [Finset.mul_sum, Complex.re_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [show 2 * Real.pi * Complex.I * (((realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (τ w : ℂ)) = ((2 * Real.pi * realEmb w (((n : F) / 2) * e * ((x : F) + a) ^ 2) : ℝ) : ℂ) * (Complex.I * (τ w : ℂ)) by simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring]; simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, sub_zero, map_mul, map_div₀, map_natCast, map_pow, map_ofNat]; ring)
    have him : rmThetaTerm e n τ_im a 0 x = (Real.exp (-Real.pi * (n : ℝ) * ∑ w : InfinitePlace F, realEmb w e * realEmb w ((x : F) + a) ^ 2 * (τ w).im) : ℂ) := (by rw [rmThetaTerm, Complex.ofReal_exp]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [show (τ_im w : ℂ) = Complex.I * ((τ w).im : ℂ) from rfl, show (0 : RMComplexSpace F) w = 0 from rfl, mul_zero, add_zero, ← Complex.ofReal_pow]; apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, zero_add]; ring)
    rw [him, Complex.reCLM_apply, Complex.ofReal_re, hre]
  let proj : 𝓞 F → PosSupport M := fun x ↦ ⟨_, hq x⟩; let g (x : 𝓞 F) : ℝ := ‖c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ‖
  have hfib (ν : PosSupport M) : HasSum (fun y : {x // proj x = ν} ↦ g y.1) (∑ x ∈ (hf ν.1).toFinset, g x) := (by have : Finite {x // proj x = ν} := ((hf ν.1).subset fun x (hx : x ∈ {y : 𝓞 F | proj y = ν}) ↦ congrArg Subtype.val hx).to_subtype; let : Fintype {x // proj x = ν} := Fintype.ofFinite _; let heqv : {x // proj x = ν} ≃ (hf ν.1).toFinset := ⟨fun y ↦ ⟨y.1, (Set.Finite.mem_toFinset _).mpr (congrArg Subtype.val y.2)⟩, fun y ↦ ⟨y.1, Subtype.ext ((Set.Finite.mem_toFinset _).mp y.2)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩; exact (Equiv.hasSum_iff heqv).mpr ((Finset.sum_coe_sort (hf ν.1).toFinset g) ▸ hasSum_fintype (fun x : (hf ν.1).toFinset ↦ g x.1)))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun ν ↦ ?_) (((Equiv.sigmaFiberEquiv proj).hasSum_iff.mpr hnorm_x.hasSum).sigma hfib).summable
  have hsum : ∑ x ∈ (hf ν.1).toFinset, c x * eF (((n : F) / 2) * e * ((x : F) + a) ^ 2) τ = (∑ x ∈ (hf ν.1).toFinset, c x) * eF ν.1 τ := (by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x hx ↦ by rw [(Set.Finite.mem_toFinset _).mp hx])
  exact hsum ▸ norm_sum_le _ _

open Classical in
private lemma isConvergentQSeries_prod_X_sub_C_coeff {ι : Type*} {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} (f : ι → FormalQSeries F M ℂ) (Ffn : ι → HilbertHalfSpace F → ℂ) (s : Finset ι) (hf : ∀ i ∈ s, IsConvergentQSeries (f i) (Ffn i)) (k : ℕ) :
    IsConvergentQSeries ((∏ i ∈ s, (Polynomial.X - Polynomial.C (f i))).coeff k) (fun τ ↦ (∏ i ∈ s, (Polynomial.X - Polynomial.C (Ffn i τ))).coeff k) := by
  induction s using Finset.induction generalizing k with
  | empty => simp only [Finset.prod_empty, Polynomial.coeff_one]; split_ifs; exact isConvergentQSeries_one; exact isConvergentQSeries_zero
  | @insert a s has ih => have ha := hf a (Finset.mem_insert_self a s); have hs := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi); simp_rw [Finset.prod_insert has, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]; cases k with | zero => simp only [Polynomial.coeff_X_mul_zero, zero_sub]; exact (hasSum_formalQSeries_mul ha (ih hs 0)).neg | succ k' => simp only [Polynomial.coeff_X_mul]; exact (ih hs k').sub (hasSum_formalQSeries_mul ha (ih hs (k' + 1)))

open Classical in
theorem isConvergentQSeries_rmLevelThetaNull_aug (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) :
    IsConvergentQSeries (rmThetaQLatticeToAug P he hn hr ℂ (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r))) (fun τ ↦ rmLevelThetaCoord P e n r τ s 0) := fun τ ↦ by
  let ι : PosSupport (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) → PosSupport (rmAugQLattice P he hn hr) := fun ν ↦ ⟨ν.1, rmThetaQLattice_le_rmAugQLattice P he hn hr ν.2.1, ν.2.2⟩
  have hι : Function.Injective ι := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
  have hζ1 (x : 𝓞 F) : ‖((zetaLevelComplex P e n r ^ rmLevelPhaseInt P e n r s x : ℂˣ) : ℂ)‖ = 1 := (by rw [Units.val_zpow_eq_zpow_val, norm_zpow]; dsimp [zetaLevelComplex]; rw [show 2 * Real.pi * Complex.I / (Nat.card (RMLevelIndex P e (r * r * n)) : ℂ) = ((2 * Real.pi / (Nat.card (RMLevelIndex P e (r * r * n)) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_zpow])
  have hnorm_sub := summable_norm_quadQSeries he.2.1 hn.pos.ne' ((r : F) * rmLevelU0 P e (r * r * n) s) (rmLevelQuadExp_mem_posSupport P he hn hr s) (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s) _ hζ1 τ
  refine ⟨(hι.summable_iff (f := fun ν ↦ ‖(rmThetaQLatticeToAug P he hn hr ℂ (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r))).coeff ν * eF ν.1 τ‖) fun ν hν ↦ by simp [rmThetaQLatticeToAug, formalQSeriesOfLe, show ν.1 ∉ _ from fun h ↦ hν ⟨⟨ν.1, h, ν.2.2⟩, rfl⟩]).mp (hnorm_sub.congr fun ν ↦ congrArg (fun z ↦ ‖z * eF ν.1 τ‖) (by change _ = (if h : _ then (rmLevelThetaNullQSeries P he hn hr s (zetaLevelComplex P e n r)).coeff ⟨ν.1, h, ν.2.2⟩ else 0); simp only [ν.2.1, ↓reduceDIte]; rfl)), hasSum_rmThetaQLatticeToAug P he hn hr _ (hasSum_rmLevelThetaCoord_zero_eq_qSeries P he hn hr τ s)⟩

theorem isConvergentQSeries_rmAugNullNum (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (j : RMLevelIndex P e (r * r * n) ⊕ Unit) :
    IsConvergentQSeries (rmAugNullNumQSeries P he hn hr j (zetaLevelComplex P e n r)) (fun τ ↦ rmAugNullCoords P e n r τ j) := by
  rcases j with s | ⟨⟩; · exact (isConvergentQSeries_rmLevelThetaNull_aug P he hn hr s).pow _
  · classical let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
    have h4 (δ : RMTwoTorsionIndex P) : IsConvergentQSeries (rmTwoTorsionTheta4QSeries P he hn hr δ ℂ) (fun τ ↦ rmTwoTorsionTheta4 P e n r τ δ) := fun τ ↦ by have hsn (τ' : HilbertHalfSpace F) := summable_norm_quadQSeries he.2.1 hn.pos.ne' ((r : F) * rmTwoTorsionLift0 P δ) (rmTwoTorsionQuadExp_mem_posSupport P he hn hr δ) (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' δ) (fun m ↦ (((-1 : ℂˣ) ^ rmTwoTorsionSignInt P e n r δ m : ℂˣ) : ℂ)) (fun m ↦ by simp [Units.val_zpow_eq_zpow_val]) τ'; have hb : IsConvergentQSeries (rmTwoTorsionThetaBaseQSeries P he hn hr δ ℂ) _ := fun τ' ↦ ⟨hsn τ', (hsn τ').of_norm.hasSum⟩; exact ⟨(hb.pow 4 τ).1, hasSum_rmTwoTorsionTheta4_eq_qSeries P he hn hr τ δ⟩
    exact fun τ ↦ ⟨((isConvergentQSeries_prod_X_sub_C_coeff (fun δ ↦ rmTwoTorsionTheta4QSeries P he hn hr δ ℂ) (fun δ τ ↦ rmTwoTorsionTheta4 P e n r τ δ) Finset.univ (fun δ _ ↦ h4 δ) (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)) τ).1, hasSum_rmAugE0_eq_qSeries P he hn hr τ⟩

theorem isConvergentQSeries_rmAugNullDenom (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    IsConvergentQSeries (rmAugNullDenomQSeries P he hn hr (zetaLevelComplex P e n r)) (fun τ ↦ rmAugNullCoords P e n r τ (Sum.inl 0)) := isConvergentQSeries_rmAugNullNum P he hn hr (Sum.inl 0)

/-- Totally positive unit subgroup `{u = v² | v ≡ 1 (mod 4 * r * |T|)}` fixing `rmAugNullRatioQSeries`. -/
def rmAugCuspUnitSubgroup (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : Subgroup (𝓞 F)ˣ :=
  let I : Ideal (𝓞 F) := Ideal.span {(4 * r * Nat.card (RMLevelIndex P e (r * r * n)) : 𝓞 F)}
  Subgroup.map (powMonoidHom 2 : (𝓞 F)ˣ →* (𝓞 F)ˣ)
    ({ carrier := {v : (𝓞 F)ˣ | (v : 𝓞 F) - 1 ∈ I}, one_mem' := by simp
       mul_mem' := fun {a b} ha hb ↦ by show (a : 𝓞 F) * b - 1 ∈ I; rw [show (a : 𝓞 F) * b - 1 = a * ((b : 𝓞 F) - 1) + ((a : 𝓞 F) - 1) by ring]; exact I.add_mem (I.mul_mem_left _ hb) ha
       inv_mem' := fun {a} ha ↦ by show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 ∈ I; rw [show ((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) - 1 = -(((a⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * ((a : 𝓞 F) - 1)) by rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; ring]; exact I.neg_mem (I.mul_mem_left _ ha) } : Subgroup (𝓞 F)ˣ)

omit [NumberField.IsTotallyReal F] in
theorem rmAugCuspUnitSubgroup_le_totPos (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ) : rmAugCuspUnitSubgroup P e n r ≤ NumberField.totallyPositiveIntegerUnits (K := F) := by
  rintro u ⟨v, _, rfl⟩; rw [NumberField.mem_totallyPositiveIntegerUnits, powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; exact NumberField.isTotallyPositive_sq ((map_ne_zero_iff _ (IsFractionRing.injective (𝓞 F) F)).mpr (Units.ne_zero v))

omit [NumberField.IsTotallyReal F] in
private lemma trace_int_dual_eq_num {x : F} (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) : (Algebra.trace ℚ F x).num = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1 (FractionalIdeal.one_mem_one _); rw [← (show (k : ℚ) = Algebra.trace ℚ F x by simpa [Algebra.traceForm_apply] using hk), Rat.num_intCast]

omit [NumberField F] [NumberField.IsTotallyReal F] in open Classical in
private lemma sum_fiber_unit_invar {qExp : 𝓞 F → F} (hf : ∀ ν, {x : 𝓞 F | qExp x = ν}.Finite) {v : (𝓞 F)ˣ} (d_shift : 𝓞 F) (hq : ∀ x : 𝓞 F, qExp ((v : 𝓞 F) * x + d_shift) = ((powMonoidHom 2 v : (𝓞 F)ˣ) : F) * qExp x) {R : Type*} [CommRing R] (c : 𝓞 F → R) (hc : ∀ x, c ((v : 𝓞 F) * x + d_shift) = c x) (ν : F) :
    ∑ x ∈ (hf ((((powMonoidHom 2 v)⁻¹ : (𝓞 F)ˣ) : F) * ν)).toFinset, c x = ∑ x ∈ (hf ν).toFinset, c x := by
  let φ : 𝓞 F → 𝓞 F := fun x ↦ (v : 𝓞 F) * x + d_shift; let ψ : 𝓞 F → 𝓞 F := fun x ↦ ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (x - d_shift); let u := powMonoidHom 2 v
  have hφψ (x) : φ (ψ x) = x := (by dsimp [φ, ψ]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_add_cancel])
  have hψφ (x) : ψ (φ x) = x := (by dsimp [φ, ψ]; rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
  have hinv_u (x : F) : ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : F) * x) = x := (by rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul])
  have hu_inv (x : F) : ((u⁻¹ : (𝓞 F)ˣ) : F) * (((u : 𝓞 F) : F) * x) = x := (by rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul])
  refine Finset.sum_bij (fun x _ ↦ φ x) (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (by change qExp (φ x) = ν; rw [hq x, (Set.Finite.mem_toFinset _).mp hx, hinv_u])) (fun x₁ _ x₂ _ h ↦ hψφ x₁ ▸ hψφ x₂ ▸ congrArg ψ h)
    (fun y hy ↦ ⟨ψ y, (Set.Finite.mem_toFinset _).mpr (by have h1 := hq (ψ y); change qExp (φ (ψ y)) = _ at h1; rw [hφψ] at h1; change qExp (ψ y) = _; rw [← hu_inv (qExp (ψ y)), ← h1, (Set.Finite.mem_toFinset _).mp hy]), hφψ y⟩) fun x _ ↦ (hc x).symm

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma quad_arg_sq_shift {v d_in : 𝓞 F} {u0 : F} {r : ℕ} (hd : ((v : F) - 1) * u0 = (d_in : F)) (x : 𝓞 F) : (((v : 𝓞 F) * x + (r : 𝓞 F) * d_in : 𝓞 F) : F) + (r : F) * u0 = (v : F) * ((x : F) + (r : F) * u0) := by
  simp only [map_add, map_mul, map_natCast]; linear_combination -(r : F) * hd

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma zpow_unit_shift {R : Type*} [CommRing R] (ξ : Rˣ) {K : ℕ} (hξ : ξ ^ K = 1) (a m : ℤ) : (ξ ^ (a + (K : ℤ) * m) : Rˣ) = ξ ^ a := by rw [zpow_add, zpow_mul, zpow_natCast, hξ, one_zpow, mul_one]

open Classical in
theorem rmLevelThetaNullQSeries_mem_formalRingQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (s : RMLevelIndex P e (r * r * n)) {R : Type*} [CommRing R] {ζ : Rˣ} (hζ : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1) :
    rmLevelThetaNullQSeries P he hn hr s ζ ∈ FormalRingQ0 (rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R := by
  rintro ⟨_, ⟨v, hv, rfl⟩⟩; ext ν; let N := r * r * n; let M := Nat.card (RMLevelIndex P e N); have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hrM : r ∣ M := (by rw [show M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 from card_rmLevelIndex P he hN0]; exact dvd_trans (dvd_trans ⟨r * n, by ring⟩ (dvd_pow_self N Module.finrank_pos.ne')) (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero)))
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv; have hvF : ((v : 𝓞 F) : F) - 1 = 4 * (r : F) * (M : F) * (w : F) := (by dsimp [M, N]; simpa [map_sub, map_one, map_mul, map_natCast, map_ofNat] using congrArg (algebraMap (𝓞 F) F) hw)
  have h0_mem : rmLevelU0 P e N s ∈ rmDualIdeal0 P e N := (by by_cases h1 : s.1 = 0 <;> simp [rmLevelU0, h1, rmThetaLift_mem]); have h1_mem : rmLevelU1 P e N s ∈ rmDualIdeal1 e N := (by by_cases h2 : s.2 = 0 <;> simp [rmLevelU1, h2]; exact (Quotient.out s.2 : rmDualIdeal1 e N).2)
  have hu0_int : (M : F) * rmLevelU0 P e N s ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (by by_cases hs0 : s.1 = 0; { simp [rmLevelU0, hs0, FractionalIdeal.zero_mem] }; { let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩; obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN0 τ₀ ((mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN0 τ₀ ![rmLevelU0 P e N s, rmLevelU1 P e N s]).mpr ⟨h0_mem, h1_mem⟩); have hy0 := congrFun (rmPeriodMap_injective τ₀ (a₁ := y) (a₂ := M • ![rmLevelU0 P e N s, rmLevelU1 P e N s]) (by rw [hy_eq, map_nsmul])) 0; simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero] at hy0; exact hy0 ▸ (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1 })
  obtain ⟨c₀, hc₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hu0_int; let d : 𝓞 F := 4 * w * c₀
  have hd_eq : ((v : F) - 1) * rmLevelU0 P e N s = (((r : 𝓞 F) * d : 𝓞 F) : F) := (by rw [hvF]; simp only [d, map_mul, map_natCast, map_ofNat]; linear_combination (4 * (r : F) * (w : F)) * hc₀.symm)
  have hu1_dual : ((N : F) * e) * rmLevelU1 P e N s ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := (by have h := h1_mem; rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h; obtain ⟨z, _, hyz⟩ := h; rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN0) (ne_zero_of_isTotallyPositive he.2.1)), one_mul])
  refine sum_fiber_unit_invar (finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' s) ((r : 𝓞 F) * ((r : 𝓞 F) * d)) (fun x ↦ by dsimp only [rmLevelQuadExp]; rw [quad_arg_sq_shift hd_eq x]; simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; ring) _ (fun x ↦ ?_) ν.1
  let φx := (v : 𝓞 F) * x + (r : 𝓞 F) * ((r : 𝓞 F) * d)
  have hdiff_x : (φx : F) - (x : F) = (r * M : ℕ) * (((4 : 𝓞 F) * w * x : 𝓞 F) : F) + (r : F) * ((r : 𝓞 F) * d : F) := (by simp only [φx, map_add, map_mul, map_natCast, map_ofNat]; push_cast; linear_combination (x : F) * hvF)
  have hmd (a : 𝓞 F) : (a : F) * (((N : F) * e) * rmLevelU1 P e N s) ∈ FractionalIdeal.dual ℤ ℚ 1 := (by change (algebraMap (𝓞 F) F a) * _ ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ a hu1_dual)
  have hz_diff : (Algebra.trace ℚ F ((φx : F) * (((N : F) * e) * rmLevelU1 P e N s))).num - (Algebra.trace ℚ F ((x : F) * (((N : F) * e) * rmLevelU1 P e N s))).num = (r * M : ℤ) * (Algebra.trace ℚ F (((4 : 𝓞 F) * w * x : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s))).num + (r : ℤ) * (Algebra.trace ℚ F (((r : 𝓞 F) * d : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s))).num := by
    rw [← @Int.cast_inj ℚ]; simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]; rw [trace_int_dual_eq_num (hmd φx), trace_int_dual_eq_num (hmd x), trace_int_dual_eq_num (hmd ((4 : 𝓞 F) * w * x)), trace_int_dual_eq_num (hmd ((r : 𝓞 F) * d)), ← map_sub, ← sub_mul, hdiff_x, add_mul, map_add,
      show ((r * M : ℕ) : F) * ((4 : 𝓞 F) * w * x : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s) = ((r * M : ℕ) : ℚ) • (((4 : 𝓞 F) * w * x : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s)) by rw [Rat.smul_def, Rat.cast_natCast]; ring,
      show (r : F) * (((r : 𝓞 F) : F) * (d : F)) * (((N : F) * e) * rmLevelU1 P e N s) = (r : ℚ) • (((r : 𝓞 F) * d : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s)) by simp only [Rat.smul_def, Rat.cast_natCast, map_mul, map_natCast]; ring, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; push_cast; ring
  have hint : rmLevelPhaseInt P e n r s φx = rmLevelPhaseInt P e n r s x + M * ((M : ℤ) * (Algebra.trace ℚ F (((4 : 𝓞 F) * w * x : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s))).num + (Algebra.trace ℚ F (((r : 𝓞 F) * d : 𝓞 F) * (((N : F) * e) * rmLevelU1 P e N s))).num) := by
    dsimp only [N] at hz_diff
    have hsub : rmLevelPhaseInt P e n r s φx - rmLevelPhaseInt P e n r s x = M * ((M : ℤ) * (Algebra.trace ℚ F (((4 : 𝓞 F) * w * x : 𝓞 F) * (((r * r * n : ℕ) : F) * e * rmLevelU1 P e (r * r * n) s))).num + (Algebra.trace ℚ F (((r : 𝓞 F) * d : 𝓞 F) * (((r * r * n : ℕ) : F) * e * rmLevelU1 P e (r * r * n) s))).num) := (by dsimp only [rmLevelPhaseInt]; rw [show ∀ a b c d₁ e₁ : ℤ, -a * b + c * d₁ - (-a * b + c * e₁) = c * (d₁ - e₁) from fun _ _ _ _ _ ↦ by ring, hz_diff]; linear_combination ((Algebra.trace ℚ F (((r : 𝓞 F) * d : 𝓞 F) * (((r * r * n : ℕ) : F) * e * rmLevelU1 P e (r * r * n) s))).num + (M : ℤ) * (Algebra.trace ℚ F (((4 : 𝓞 F) * w * x : 𝓞 F) * (((r * r * n : ℕ) : F) * e * rmLevelU1 P e (r * r * n) s))).num) * (by exact_mod_cast Nat.div_mul_cancel hrM : ((M / r : ℕ) : ℤ) * (r : ℤ) = (M : ℤ)))
    dsimp only [N]; linear_combination hsub
  exact congrArg Units.val (hint ▸ zpow_unit_shift ζ hζ (rmLevelPhaseInt P e n r s x) _)

open Classical in
theorem rmTwoTorsionTheta4QSeries_mem_formalRingQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (δ : RMTwoTorsionIndex P) (R : Type*) [CommRing R] :
    rmTwoTorsionTheta4QSeries P he hn hr δ R ∈ FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R := by
  refine pow_mem (fun ⟨_, ⟨v, hv, rfl⟩⟩ ↦ ?_) 4; ext ν; obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv; let M := Nat.card (RMLevelIndex P e (r * r * n))
  have hvF : ((v : 𝓞 F) : F) - 1 = 4 * (r : F) * (M : F) * (w : F) := (by dsimp [M]; simpa [map_sub, map_one, map_mul, map_natCast, map_ofNat] using congrArg (algebraMap (𝓞 F) F) hw)
  have h2α : (2 : F) * rmTwoTorsionLift0 P δ ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (by dsimp only [rmTwoTorsionLift0]; split_ifs; { rw [mul_zero]; exact FractionalIdeal.zero_mem _ }; { have h : (Quotient.out δ.1 : rmHalfIdeal0 F).1 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := (Quotient.out δ.1 : rmHalfIdeal0 F).2; rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h; obtain ⟨z, _, hy⟩ := h; rwa [hy, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul] })
  obtain ⟨c₂, hc₂⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp h2α; let d₂ : 𝓞 F := 2 * (r * M : ℕ) * w * c₂
  have hd₂ : ((v : F) - 1) * rmTwoTorsionLift0 P δ = (d₂ : F) := (by rw [hvF]; simp only [d₂, map_mul, map_natCast, map_ofNat]; push_cast; linear_combination (2 * (r : F) * (M : F) * (w : F)) * hc₂.symm)
  have h2β : (2 : F) * e * rmTwoTorsionLift1 P δ ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := (by dsimp only [rmTwoTorsionLift1]; split_ifs; { rw [mul_zero]; exact FractionalIdeal.zero_mem _ }; { have h : (Quotient.out δ.2 : rmHalfIdeal1 P).1 ∈ (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).restrictScalars ℤ := (Quotient.out δ.2 : rmHalfIdeal1 P).2; rw [Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h; obtain ⟨z, hz, hy⟩ := h; rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P] at hz; rw [show (2 : F) * e * (Quotient.out δ.2 : rmHalfIdeal1 P).1 = e * z by rw [hy]; linear_combination (e * z) * (mul_inv_cancel₀ (two_ne_zero : (2 : F) ≠ 0))]; simpa only [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] using FractionalIdeal.mul_mem_mul he.1 hz })
  refine sum_fiber_unit_invar (finite_rmTwoTorsionQuadExp_fiber P he.2.1 hn.pos.ne' δ) ((r : 𝓞 F) * d₂) (fun m ↦ by dsimp only [rmTwoTorsionQuadExp]; rw [quad_arg_sq_shift hd₂ m]; simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; ring) _ (fun m ↦ ?_) ν.1
  let φm := (v : 𝓞 F) * m + (r : 𝓞 F) * d₂; let k : 𝓞 F := 2 * (r * M : ℕ) * w * m + (r * (r * M : ℕ) : ℕ) * w * c₂
  have hdiff : (φm : F) - (m : F) = (2 : F) * (k : F) := (by simp only [φm, k, d₂, map_add, map_mul, map_natCast, map_ofNat]; push_cast; linear_combination (m : F) * hvF)
  have hmd (a : 𝓞 F) : (a : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) ∈ FractionalIdeal.dual ℤ ℚ 1 := (by change (algebraMap (𝓞 F) F a) * _ ∈ (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ a h2β)
  have hint : rmTwoTorsionSignInt P e n r δ φm = rmTwoTorsionSignInt P e n r δ m + ((2 : ℕ) : ℤ) * ((n * r : ℤ) * (Algebra.trace ℚ F ((k : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ))).num) := by
    have hz (x : 𝓞 F) : 2 * (n : F) * (r : F) * e * (x : F) * rmTwoTorsionLift1 P δ = (((n * r : ℕ) : 𝓞 F) * x : 𝓞 F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) := (by push_cast; ring)
    have hsub : rmTwoTorsionSignInt P e n r δ φm - rmTwoTorsionSignInt P e n r δ m = 2 * ((n * r : ℤ) * (Algebra.trace ℚ F ((k : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ))).num) := by
      dsimp only [rmTwoTorsionSignInt]; rw [hz φm, hz m, ← @Int.cast_inj ℚ]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; rw [trace_int_dual_eq_num (hmd (((n * r : ℕ) : 𝓞 F) * φm)), trace_int_dual_eq_num (hmd (((n * r : ℕ) : 𝓞 F) * m)), trace_int_dual_eq_num (hmd k), ← map_sub,
        show (((n * r : ℕ) : 𝓞 F) * φm : 𝓞 F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) - (((n * r : ℕ) : 𝓞 F) * m : 𝓞 F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) = ((2 * (n * r : ℕ) : ℕ) : ℚ) • ((k : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ)) by rw [Rat.smul_def, Rat.cast_natCast]; push_cast; rw [show (n : F) * (r : F) * (φm : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) - (n : F) * (r : F) * (m : F) * ((2 : F) * e * rmTwoTorsionLift1 P δ) = (n : F) * (r : F) * ((φm : F) - (m : F)) * ((2 : F) * e * rmTwoTorsionLift1 P δ) by ring, hdiff]; ring, map_smul, smul_eq_mul]; push_cast; ring
    linear_combination hsub
  exact congrArg Units.val (hint ▸ zpow_unit_shift (-1 : Rˣ) (Units.ext (by simp)) (rmTwoTorsionSignInt P e n r δ m) _)

private lemma inv_mem_formalRingQ0 {M U hU R} [CommRing R] {f : FormalQSeries F M R} (hf : f ∈ FormalRingQ0 M U hU R) (hu : IsUnit f) : ((hu.unit⁻¹ : (FormalQSeries F M R)ˣ) : FormalQSeries F M R) ∈ FormalRingQ0 M U hU R := fun u ↦ by
  have h1 := congrArg (FormalQSeries.smulUnit u.1 (hU u.2)) hu.mul_val_inv; rw [map_mul, map_one, hf u] at h1; have h2 := congrArg (((hu.unit⁻¹ : (FormalQSeries F M R)ˣ) : FormalQSeries F M R) * ·) h1; rwa [← mul_assoc, hu.val_inv_mul, one_mul, mul_one] at h2

open Classical in
theorem rmAugNullRatioQSeries_mem_formalRingQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (j : RMLevelIndex P e (r * r * n) ⊕ Unit) {R : Type*} [CommRing R] {ζ : Rˣ} (hζ : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1) :
    rmAugNullRatioQSeries P he hn hr j ζ ∈ FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R := by
  let hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; let S := FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R
  have hle : (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) ≤ rmAugQLattice P he hn hr := rmThetaQLattice_le_rmAugQLattice P he hn hr
  have hmem_le {f} (hf : f ∈ FormalRingQ0 _ (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) R) : formalQSeriesOfLe hle R f ∈ S := fun u ↦ by
    ext ν; have hm : (algebraMap (𝓞 F) F ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F)) * ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F) ↔ ν.1 ∈ _ := ⟨fun h ↦ by have h' := Submodule.smul_mem _ (u.1 : 𝓞 F) h; rwa [Algebra.smul_def, ← mul_assoc, show algebraMap (𝓞 F) F (u.1 : 𝓞 F) * algebraMap (𝓞 F) F ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) = 1 from by rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one], one_mul] at h', fun h ↦ by simpa [Algebra.smul_def] using Submodule.smul_mem _ ((u.1⁻¹ : (𝓞 F)ˣ) : 𝓞 F) h⟩
    change (if h : _ then f.coeff ⟨_, h, (PosSupport.smulUnit u.1⁻¹ (inv_mem (rmAugCuspUnitSubgroup_le_totPos P e n r u.2)) ν).2.2⟩ else 0) = if h : _ then f.coeff ⟨ν.1, h, ν.2.2⟩ else 0
    by_cases h1 : (PosSupport.smulUnit u.1⁻¹ (inv_mem (rmAugCuspUnitSubgroup_le_totPos P e n r u.2)) ν).1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F)
    · by_cases h2 : ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F); · simp [h1, h2]; exact congrArg (fun s : FormalQSeries F _ R ↦ s.coeff ⟨ν.1, h2, ν.2.2⟩) (hf u)
      · exact absurd (hm.mp h1) h2
    · by_cases h2 : ν.1 ∈ (rmThetaQLattice P he.2.1 hN0 : FractionalIdeal (𝓞 F)⁰ F); · exact absurd (hm.mpr h2) h1
      · simp [h1, h2]
  have hden := pow_mem (hmem_le (rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr 0 hζ)) (4 * 2 ^ Module.finrank ℚ F)
  have hnum : rmAugNullNumQSeries P he hn hr j ζ ∈ S := (by rcases j with s | ⟨⟩; { exact pow_mem (hmem_le (rmLevelThetaNullQSeries_mem_formalRingQ0 P he hn hr s hζ)) _ }; { let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P); let p : Polynomial S := ∏ δ : RMTwoTorsionIndex P, (Polynomial.X - Polynomial.C ⟨_, rmTwoTorsionTheta4QSeries_mem_formalRingQ0 P he hn hr δ R⟩); have hmem : S.subtype (p.coeff (2 ^ (2 * Module.finrank ℚ F) - 2 ^ Module.finrank ℚ F)) ∈ S := (p.coeff _).2; rw [← Polynomial.coeff_map S.subtype] at hmem; convert hmem using 1; simp [p, Polynomial.map_prod, rmAugNullNumQSeries, rmAugE0QSeries] })
  exact S.mul_mem hnum (inv_mem_formalRingQ0 hden (isUnit_rmAugNullDenomQSeries P he hn hr ζ))

/-- Pullback of `O(1)` along `C0.proj ()` to `C0.scheme.left`. -/
def rmAugC0Bundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    New.LineBundle C0.scheme.left (RMLevelIndex P e (r * r * n) ⊕ Unit) := ((New.ProjSpace.hyperplaneBundle _).pull Limits.prod.fst).pull (C0.proj ()).left

theorem isProjEmbedding_rmAugC0Bundle {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (C0 : RMAugNullClosure P he hn hr hr1 ιO) : (rmAugC0Bundle C0).IsProjEmbedding C0.scheme.hom := by
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'); have : IsClosedImmersion (C0.proj ()).left := isClosedImmersion_rmAugNullClosure_proj C0
  exact { isLinearSystem := New.isProjEmbedding_projSpace.isLinearSystem.pull (C0.proj ()).left, isProper := isProper_rmAugNullClosure C0, eq_of_transition_eq {i A a b} ha hb hc hb' := (cancel_mono (C0.proj ()).left).1 <| New.isProjEmbedding_projSpace.eq_of_transition_eq ha hb hc (by have hw : (C0.proj ()).left ≫ Limits.prod.snd = C0.scheme.hom := Over.w (C0.proj ()); rw [Category.assoc, Category.assoc, hw, hb']) }

private lemma clear_denom_eval₂ {σ R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (a : σ → S) (u uinv : S) (hu : u * uinv = 1) (P : MvPolynomial σ R) :
    u ^ P.totalDegree * MvPolynomial.eval₂ φ (fun i ↦ a i * uinv) P = ∑ s ∈ P.support, φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, a i ^ s i := by
  rw [MvPolynomial.eval₂_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_; have hpow : u ^ P.totalDegree = u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ∏ i ∈ s.support, u ^ s i := (by rw [Finset.prod_pow_eq_pow_sum, ← pow_add]; congr 1; exact (Nat.sub_add_cancel (MvPolynomial.le_totalDegree hs)).symm)
  change u ^ P.totalDegree * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = _; rw [hpow, show u ^ (P.totalDegree - s.sum fun _ k ↦ k) * (∏ i ∈ s.support, u ^ s i) * (φ (P.coeff s) * ∏ i ∈ s.support, (a i * uinv) ^ s i) = φ (P.coeff s) * u ^ (P.totalDegree - s.sum fun _ k ↦ k) * ((∏ i ∈ s.support, u ^ s i) * ∏ i ∈ s.support, (a i * uinv) ^ s i) by ring]; congr 1; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_pow, mul_left_comm, ← mul_pow, hu, one_pow, mul_one]

private lemma rmAugNullCoords_inl_zero_at_I_ne_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) : rmAugNullCoords P e n r (fun _ ↦ ⟨Complex.I, by simp⟩) (Sum.inl 0) ≠ 0 := by
  let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩; refine pow_ne_zero _ ?_; have hsum := hasSum_rmLevelThetaCoord_zero_eq_qSeries P he hn hr τ₀ 0; let M := rmThetaQLattice P he.2.1 (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have hre_nonneg (ν : PosSupport M) : 0 ≤ ((rmLevelThetaNullQSeries P he hn hr 0 (zetaLevelComplex P e n r)).coeff ν * eF ν.1 τ₀).re := (by have hk : (rmLevelThetaNullQSeries P he hn hr 0 (zetaLevelComplex P e n r)).coeff ν = ((finite_rmLevelQuadExp_fiber P he.2.1 hn.pos.ne' (r := r) 0 ν.1).toFinset.card : ℂ) := (by simp [rmLevelThetaNullQSeries, rmLevelPhaseInt, show rmLevelU0 P e (r * r * n) 0 = 0 from by simp [rmLevelU0], show rmLevelU1 P e (r * r * n) 0 = 0 from by simp [rmLevelU1]]); have heF_pos : eF ν.1 τ₀ = (Real.exp (-2 * Real.pi * ∑ w : InfinitePlace F, realEmb w ν.1) : ℂ) := (by simp only [eF, τ₀, Complex.ofReal_exp]; congr 1; rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_; rw [show (2 : ℂ) * Real.pi * I * (((realEmb w ν.1 : ℝ) : ℂ) * I) = (((realEmb w ν.1 : ℝ) : ℂ) * (2 * Real.pi)) * I ^ 2 by ring, Complex.I_sq]; ring); rw [hk, heF_pos, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]; positivity)
  have hge1 : 1 ≤ (rmLevelThetaCoord P e n r τ₀ 0 0).re := (by rw [rmLevelThetaNullQSeries_constCoeff_zero, one_mul]; simp [PosSupport.zero, eF] : ((rmLevelThetaNullQSeries P he hn hr 0 (zetaLevelComplex P e n r)).coeff (PosSupport.zero M) * eF (PosSupport.zero M).1 τ₀).re = 1) ▸ le_hasSum (Complex.reCLM.hasSum hsum) (PosSupport.zero M) fun ν _ ↦ hre_nonneg ν
  intro h0; rw [h0, Complex.zero_re] at hge1; linarith

theorem eval₂_rmAugNullRatio_eq_zero_of_vanish_C0 {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO)
    {π₀ : MvPolynomial (RMLevelIndex P e (r * r * n) ⊕ Unit) (CommRingCat.of O) →+* Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0))}
    (hπ₀ : ∀ {A : CommRingCat} {t : Spec A ⟶ C0.scheme.left}, New.LandsIn t ((rmAugC0Bundle C0).opens (Sum.inl 0)) → ∀ Q, New.PointFn.ofSection (π₀ Q) A t = MvPolynomial.eval₂Hom (Scheme.Spec.preimage (t ≫ C0.scheme.hom)).unop.hom (fun j ↦ (rmAugC0Bundle C0).transition (Sum.inl 0) j A t) Q)
    {Q : MvPolynomial (RMLevelIndex P e (r * r * n) ⊕ Unit) (CommRingCat.of O)} (hQ : Q ∈ RingHom.ker π₀) : MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) Q = 0 := by
  have : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'); let L_C0 := rmAugC0Bundle C0; let num := fun j ↦ rmAugNullNumQSeries P he hn hr j ζ; let denom := rmAugNullDenomQSeries P he hn hr ζ
  let A_ℂ (j) (τ : InfinitePlace F → ℂ) : ℂ := rmAugNullCoords P e n r (fun w ↦ UpperHalfPlane.ofComplex (τ w)) j; let G (τ : InfinitePlace F → ℂ) : ℂ := ∑ s ∈ Q.support, ιO (Q.coeff s) * A_ℂ (Sum.inl 0) τ ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, A_ℂ j τ ^ s j
  have hAn (j) (τ₀ : InfinitePlace F → ℂ) (hτ₀ : τ₀ ∈ halfSpaceSet F) : AnalyticAt ℂ (A_ℂ j) τ₀ := (by rcases j with s | ⟨⟩; { refine ((rmLevelThetaCoord_levelLift_scaled_analyticAt_tau P he hn.pos.ne' (r * r * n) 0 s hτ₀).pow (4 * 2 ^ Module.finrank ℚ F)).congr (Filter.Eventually.of_forall fun τ ↦ ?_); simp [A_ℂ, rmAugNullCoords, rmLevelLift_zero, show rmGaussFactor e (r * r * n) (fun w ↦ UpperHalfPlane.ofComplex (τ w)) 0 = 1 from by simp [rmGaussFactor]] }; { exact analyticAt_rmAugE0 P he hn hr hτ₀ })
  have hG_an : AnalyticOnNhd ℂ G (halfSpaceSet F) := fun τ₀ hτ₀ ↦ (by have hsum : AnalyticAt ℂ (∑ s ∈ Q.support, (fun τ ↦ ιO (Q.coeff s) * A_ℂ (Sum.inl 0) τ ^ (Q.totalDegree - s.sum fun _ k ↦ k)) * (∏ j ∈ s.support, fun τ ↦ A_ℂ j τ ^ s j)) τ₀ := Finset.analyticAt_sum Q.support fun s _ ↦ (analyticAt_const.mul ((hAn (Sum.inl 0) τ₀ hτ₀).pow _)).mul (Finset.analyticAt_prod s.support fun j _ ↦ (hAn j τ₀ hτ₀).pow _); exact hsum.congr (Filter.Eventually.of_forall fun τ ↦ by simp [G]))
  let τI : InfinitePlace F → ℂ := fun _ ↦ Complex.I; have hτI_mem : τI ∈ halfSpaceSet F := (fun _ ↦ by simp [τI]); have hτI_ne : A_ℂ (Sum.inl 0) τI ≠ 0 := (by convert rmAugNullCoords_inl_zero_at_I_ne_zero P he hn hr using 2; ext w; simp [τI, UpperHalfPlane.ofComplex_apply_of_im_pos (by simp : 0 < Complex.I.im)])
  have hG_ev : ∀ᶠ τ in 𝓝 τI, G τ = 0 := by
    filter_upwards [isOpen_halfSpaceSet.mem_nhds hτI_mem, ((hAn (Sum.inl 0) τI hτI_mem).continuousAt.eventually_ne hτI_ne)] with τ _ hτ0
    let τ' : HilbertHalfSpace F := fun w ↦ UpperHalfPlane.ofComplex (τ w); have hcoords : L_C0.IsHomogeneousCoords (C0.point τ').left (rmAugNullCoords P e n r τ') := (by dsimp only [L_C0, rmAugC0Bundle]; rw [New.LineBundle.IsHomogeneousCoords.pull_iff, ← Over.comp_left, C0.point_comp_proj]; exact rmAugNullCoordPoint_isHomogeneousCoords P he hn hr hr1 ιO τ')
    have hlands := (hcoords.landsIn_iff_isUnit (Sum.inl 0)).mpr hτ0.isUnit; have hev := hπ₀ hlands Q; have hmap : Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom ιO)) = (CommRingCat.ofHom ιO).op := Scheme.Spec.preimage_map (CommRingCat.ofHom ιO).op
    have hbase : CommRingCat.Hom.hom (Scheme.Spec.preimage ((C0.point τ').left ≫ C0.scheme.hom)).unop = ιO := (by rw [Over.w (C0.point τ')]; change CommRingCat.Hom.hom (Scheme.Spec.preimage (Spec.map (CommRingCat.ofHom ιO))).unop = ιO; rw [hmap]; rfl)
    rw [RingHom.mem_ker.mp hQ, ← map_zero π₀, hπ₀ hlands 0, map_zero, hbase, show (fun j ↦ L_C0.transition (Sum.inl 0) j (.of ℂ) (C0.point τ').left) = (fun j ↦ A_ℂ j τ * (A_ℂ (Sum.inl 0) τ)⁻¹) from funext fun j ↦ by simpa only [A_ℂ, Ring.inverse_eq_inv'] using hcoords.transition_eq_mul_inverse hτ0.isUnit j] at hev
    have hmul := congrArg (A_ℂ (Sum.inl 0) τ ^ Q.totalDegree * ·) (by simpa only [MvPolynomial.coe_eval₂Hom] using hev.symm : MvPolynomial.eval₂ ιO (fun j ↦ A_ℂ j τ * (A_ℂ (Sum.inl 0) τ)⁻¹) Q = 0); rw [mul_zero, clear_denom_eval₂ ιO (fun j ↦ A_ℂ j τ) _ _ (mul_inv_cancel₀ hτ0) Q] at hmul; exact hmul
  have hG_zero : ∀ τ ∈ halfSpaceSet F, G τ = 0 := hG_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_halfSpaceSet.isPreconnected hτI_mem hG_ev
  let Q_hom : FormalQSeries F (rmAugQLattice P he hn hr) O := ∑ s ∈ Q.support, FormalQSeries.constHom (Q.coeff s) * denom ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, num j ^ s j
  have hQ_conv : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO Q_hom) 0 := by
    have hζ_u : Units.map ιO.toMonoidHom ζ = zetaLevelComplex P e n r := Units.ext hζ
    have hnum_c (j) : IsConvergentQSeries (TateCuspData.mapFormalQSeries ιO (num j)) (fun τ ↦ rmAugNullCoords P e n r τ j) := (by dsimp only [num]; rw [rmAugNullNumQSeries.eq_def]; rcases j with s | ⟨⟩; { rw [map_pow, rmThetaQLatticeToAug_map, rmLevelThetaNullQSeries_map, hζ_u]; exact (isConvergentQSeries_rmLevelThetaNull_aug P he hn hr s).pow _ }; { rw [rmAugE0QSeries_map]; exact isConvergentQSeries_rmAugNullNum P he hn hr (Sum.inr ()) })
    have hconst (r : O) : TateCuspData.mapFormalQSeries (M := rmAugQLattice P he hn hr) ιO (FormalQSeries.constHom r) = FormalQSeries.constHom (ιO r) := (by classical ext ν; change ιO (if ν = PosSupport.zero _ then r else 0) = if ν = PosSupport.zero _ then ιO r else 0; split_ifs <;> simp)
    have hmap : TateCuspData.mapFormalQSeries ιO Q_hom = ∑ s ∈ Q.support, FormalQSeries.constHom (ιO (Q.coeff s)) * (TateCuspData.mapFormalQSeries ιO (num (Sum.inl 0))) ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, (TateCuspData.mapFormalQSeries ιO (num j)) ^ s j := (by dsimp [Q_hom, denom, num, rmAugNullDenomQSeries, rmAugNullNumQSeries]; simp [map_sum, map_mul, map_pow, map_prod, hconst])
    have hsum := isConvergentQSeries_sum Q.support (Ffn := fun s τ ↦ ιO (Q.coeff s) * rmAugNullCoords P e n r τ (Sum.inl 0) ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, rmAugNullCoords P e n r τ j ^ s j) fun s _ ↦ hasSum_formalQSeries_mul (hasSum_formalQSeries_mul (isConvergentQSeries_constHom (ιO (Q.coeff s))) ((hnum_c (Sum.inl 0)).pow _)) (isConvergentQSeries_prod s.support fun j _ ↦ (hnum_c j).pow _)
    have hfn0 : (fun τ ↦ ∑ s ∈ Q.support, ιO (Q.coeff s) * rmAugNullCoords P e n r τ (Sum.inl 0) ^ (Q.totalDegree - s.sum fun _ k ↦ k) * ∏ j ∈ s.support, rmAugNullCoords P e n r τ j ^ s j) = 0 := funext fun τ ↦ by have hτ_eq : (fun w ↦ UpperHalfPlane.ofComplex (τ w : ℂ)) = τ := funext fun w ↦ UpperHalfPlane.ext (by simp [UpperHalfPlane.ofComplex_apply_of_im_pos (τ w).im_pos]); simpa only [G, A_ℂ, hτ_eq, Pi.zero_apply] using hG_zero (fun w ↦ (τ w : ℂ)) (fun w ↦ (τ w).im_pos)
    rwa [← hmap, hfn0] at hsum
  have hQ0 : Q_hom = 0 := FormalQSeries.ext (funext fun ν ↦ hιO ((congrArg (fun f : FormalQSeries F _ ℂ ↦ f.coeff ν) (formalQSeries_eq_zero_of_isConvergentQSeries_zero hQ_conv)).trans (map_zero ιO).symm))
  let uinv : FormalQSeries F (rmAugQLattice P he hn hr) O := ↑((isUnit_rmAugNullDenomQSeries P he hn hr ζ).unit⁻¹); have huuinv : denom * uinv = 1 := (isUnit_rmAugNullDenomQSeries P he hn hr ζ).mul_val_inv
  calc MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) Q = uinv ^ Q.totalDegree * (denom ^ Q.totalDegree * MvPolynomial.eval₂ FormalQSeries.constHom (fun j ↦ num j * uinv) Q) := by rw [← mul_assoc, ← mul_pow, mul_comm uinv denom, huuinv, one_pow, one_mul]; rfl
    _ = 0 := by rw [(clear_denom_eval₂ FormalQSeries.constHom num denom uinv huuinv Q).trans hQ0, mul_zero]

/-- Cusp chart homomorphism `Γ(C0, V₀) →+* FormalRingQ0 (rmAugQLattice ...) U_c O` for `C0 : RMAugNullClosure`. -/
def rmAugNullChartToFormalRingQ0 {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) →+* FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O :=
  let : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'); let hch := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)); let π₀ := Classical.choose hch; let hπ₀ := Classical.choose_spec hch
  have hζ_M : ζ ^ Nat.card (RMLevelIndex P e (r * r * n)) = 1 := Units.ext <| hιO <| by rw [Units.val_pow_eq_pow_val, map_pow, hζ, Units.val_one, map_one]; dsimp [zetaLevelComplex]; rw [← Complex.exp_natCast_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := RMLevelIndex P e (r * r * n))).ne'), Complex.exp_two_pi_mul_I]
  (affineChartQSeriesHom π₀ hπ₀.1 (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) fun _ hQ ↦ eval₂_rmAugNullRatio_eq_zero_of_vanish_C0 hιO ζ hζ C0 hπ₀.2.2 hQ).codRestrict _ fun b ↦ by
    obtain ⟨Q, rfl⟩ := hπ₀.1 b; rw [affineChartQSeriesHom_apply]; induction Q using MvPolynomial.induction_on with | C a => rw [MvPolynomial.eval₂_C]; exact constHom_mem_formalRingQ0 _ _ _ (a : O) | add _ _ hp hq => rw [MvPolynomial.eval₂_add]; exact Subring.add_mem _ hp hq | mul_X p j hp => rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]; exact Subring.mul_mem _ hp (rmAugNullRatioQSeries_mem_formalRingQ0 P he hn hr j hζ_M)

theorem rmAugNullChartToFormalRingQ0_const_surj {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    Function.Surjective (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O).subtype.comp (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) := fun o ↦ by
  let : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'); let hch := Classical.choose_spec ((isProjEmbedding_rmAugC0Bundle C0).exists_affine_chart (Sum.inl 0)); let π₀ := Classical.choose hch; let hπ₀ := Classical.choose_spec hch
  refine ⟨π₀ (MvPolynomial.C o), ?_⟩; change FormalQSeries.constCoeffHom (affineChartQSeriesHom π₀ hπ₀.1 (fun j ↦ rmAugNullRatioQSeries P he hn hr j ζ) (fun _ hQ ↦ eval₂_rmAugNullRatio_eq_zero_of_vanish_C0 hιO ζ hζ C0 hπ₀.2.2 hQ) (π₀ (MvPolynomial.C o))) = o; rw [affineChartQSeriesHom_apply, MvPolynomial.eval₂_C]; classical change (if PosSupport.zero _ = PosSupport.zero _ then o else 0) = o; simp

/-- Localized cusp stalk homomorphism `𝒪_{V₀, c₀} →+* FormalRingQ0` at the infinity cusp `c₀` over local `O`. -/
def rmAugNullStalkToFormalRingQ0 {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {O : Type} [CommRing O] [IsLocalRing O] {ιO : O →+* ℂ} (hιO : Function.Injective ιO) (ζ : Oˣ) (hζ : ιO ζ = zetaLevelComplex P e n r) (C0 : RMAugNullClosure P he hn hr hr1 ιO) :
    let : Finite (RMLevelIndex P e (r * r * n)) := finite_rmLevelIndex P he (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
    let c₀ : Ideal Γ(C0.scheme.left, (rmAugC0Bundle C0).opens (Sum.inl 0)) := Ideal.comap (FormalQSeries.constCoeffHom.comp ((FormalRingQ0 _ _ _ O).subtype.comp (rmAugNullChartToFormalRingQ0 hιO ζ hζ C0))) (maximalIdeal O)
    have : c₀.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (rmAugNullChartToFormalRingQ0_const_surj hιO ζ hζ C0)
    Localization.AtPrime c₀ →+* FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O := by
  intro _ c₀ _; let φ := rmAugNullChartToFormalRingQ0 hιO ζ hζ C0; let Φ := (FormalRingQ0 (rmAugQLattice P he hn hr) (rmAugCuspUnitSubgroup P e n r) (rmAugCuspUnitSubgroup_le_totPos P e n r) O).subtype.comp φ
  have hm : c₀.map Φ ≤ (maximalIdeal O).map FormalQSeries.constHom ⊔ formalQSeriesAugIdeal (rmAugQLattice P he hn hr) O := (by rw [← comap_constCoeffHom_maximalIdeal O]; exact Ideal.map_le_iff_le_comap.mpr le_rfl)
  exact (localizedQSeriesHom_of_isLocalRing Φ c₀ hm).codRestrict _ fun x ↦ by
    obtain ⟨⟨a, s⟩, hx⟩ := IsLocalization.mk'_surjective c₀.primeCompl x; dsimp only at hx
    have hunit_s : IsUnit (φ s.1).1 := (isUnit_iff_constCoeff_formalQSeries _).mpr (by have hs : s.1 ∉ c₀ := s.2; rwa [Ideal.mem_comap, RingHom.comp_apply, RingHom.comp_apply, Subring.coe_subtype, IsLocalRing.notMem_maximalIdeal] at hs)
    have hs_eq : localizedQSeriesHom_of_isLocalRing Φ c₀ hm (algebraMap _ (Localization.AtPrime c₀) s.1) = (φ s.1).1 := localizedQSeriesHom_algebraMap Φ c₀ _ s.1; have ha_eq : localizedQSeriesHom_of_isLocalRing Φ c₀ hm (algebraMap _ (Localization.AtPrime c₀) a) = (φ a).1 := localizedQSeriesHom_algebraMap Φ c₀ _ a
    have heq : localizedQSeriesHom_of_isLocalRing Φ c₀ hm (IsLocalization.mk' (Localization.AtPrime c₀) a s) = (φ a).1 * ((hunit_s.unit⁻¹ : (FormalQSeries F _ O)ˣ) : FormalQSeries F _ O) := (by refine hunit_s.mul_left_cancel ?_; (conv_lhs => rw [← hs_eq]); rw [← map_mul, mul_comm (algebraMap _ _ s.1), IsLocalization.mk'_spec, ha_eq, mul_left_comm, hunit_s.mul_val_inv, mul_one])
    exact (hx ▸ heq) ▸ Subring.mul_mem _ (φ a).2 (inv_mem_formalRingQ0 (φ s.1).2 hunit_s)

end AugC0CuspHom

section AugMinCompactCuspIso
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField F] [NumberField.IsTotallyReal F] in open Classical in
private lemma mem_pow_maximalIdeal_mvPowerSeries_iff {σ O : Type*} [Finite σ] [CommRing O] [IsLocalRing O] (f : MvPowerSeries σ O) (n : ℕ) :
    f ∈ maximalIdeal (MvPowerSeries σ O) ^ n ↔ ∀ α : σ →₀ ℕ, α.degree < n → MvPowerSeries.coeff α f ∈ maximalIdeal O ^ (n - α.degree) := by
  have hspan_le : Ideal.span (Set.range (MvPowerSeries.X : σ → MvPowerSeries σ O)) ≤ maximalIdeal (MvPowerSeries σ O) := Ideal.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ (mem_maximalIdeal _).mpr <| mem_nonunits_iff.mpr fun hu ↦ (MvPowerSeries.isUnit_iff_constantCoeff.mp hu).ne_zero (by simp)
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · induction n generalizing f with | zero => intro α hα; exact absurd hα (Nat.not_lt_zero _) | succ n ih =>
      rw [pow_succ'] at hf; refine Submodule.mul_induction_on hf (fun a ha b hb α hα ↦ ?_) (fun x y hx hy α hα ↦ by simpa using add_mem (hx α hα) (hy α hα))
      rw [MvPowerSeries.coeff_mul]; refine Ideal.sum_mem _ fun ⟨p1, p2⟩ hp ↦ ?_; have hdeg : p1.degree + p2.degree = α.degree := (by rw [← map_add, (by simpa using hp : p1 + p2 = α)])
      by_cases hp1 : p1 = 0
      · subst hp1; simp only [map_zero, zero_add] at hdeg; have ha0 : MvPowerSeries.coeff 0 a ∈ maximalIdeal O := (by simpa [IsLocalRing.mem_maximalIdeal, MvPowerSeries.isUnit_iff_constantCoeff] using ha); by_cases hαn : α.degree = n; · rw [show n + 1 - α.degree = 1 by omega, pow_one]; exact Ideal.mul_mem_right _ _ ha0
        · rw [show n + 1 - α.degree = (n - α.degree) + 1 by omega, pow_succ']; refine Ideal.mul_mem_mul ha0 ?_; rw [← hdeg]; exact ih b hb p2 (by omega)
      · have : 0 < p1.degree := Nat.pos_of_ne_zero fun h0 ↦ hp1 <| Finsupp.ext fun i ↦ Nat.eq_zero_of_le_zero <| if hi : i ∈ p1.support then h0 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi else (Finsupp.notMem_support_iff.mp hi).le; exact Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) (ih b hb p2 (by omega)))
  · let g : MvPowerSeries σ O := (MvPowerSeries.truncTotal n f : MvPowerSeries σ O); have hrem : f - g ∈ maximalIdeal (MvPowerSeries σ O) ^ n := (Ideal.pow_right_mono hspan_le n) <| MvPowerSeries.mem_pow_span_range_X_iff_le_order.mpr <| MvPowerSeries.nat_le_order fun α hα ↦ by simp [g, MvPowerSeries.coeff_truncTotal _ hα]
    have hg : g ∈ maximalIdeal (MvPowerSeries σ O) ^ n := by
      have hsum : MvPowerSeries.truncTotal n f = ∑ α ∈ (MvPowerSeries.truncTotal n f).support, MvPolynomial.C ((MvPowerSeries.truncTotal n f).coeff α) * MvPolynomial.monomial α 1 := (by conv_lhs => rw [MvPolynomial.as_sum (MvPowerSeries.truncTotal n f)]; refine Finset.sum_congr rfl fun α _ ↦ by rw [← mul_one ((MvPowerSeries.truncTotal n f).coeff α), ← MvPolynomial.C_mul_monomial])
      change MvPolynomial.coeToMvPowerSeries.ringHom (MvPowerSeries.truncTotal n f) ∈ _; rw [hsum, map_sum]; refine Ideal.sum_mem _ fun α hα ↦ ?_; have hdeg : α.degree < n := (by by_contra! hge; exact (MvPolynomial.mem_support_iff.mp hα) (by simp [MvPowerSeries.truncTotal, MvPowerSeries.coeff_truncFinset, not_lt.mpr hge]))
      have hC_map := Ideal.mem_map_of_mem (MvPowerSeries.C : O →+* MvPowerSeries σ O) (hf α hdeg); rw [Ideal.map_pow] at hC_map
      have hC : MvPowerSeries.C (MvPowerSeries.coeff α f) ∈ maximalIdeal (MvPowerSeries σ O) ^ (n - α.degree) := (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr fun o ho ↦ (mem_maximalIdeal _).mpr <| mem_nonunits_iff.mpr <| by rw [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.constantCoeff_C]; exact mem_nonunits_iff.mp ((mem_maximalIdeal _).mp ho)) _) hC_map
      have hmon : MvPowerSeries.monomial α (1 : O) ∈ maximalIdeal (MvPowerSeries σ O) ^ α.degree := (Ideal.pow_right_mono hspan_le _) <| MvPowerSeries.mem_pow_span_range_X_iff_le_order.mpr <| MvPowerSeries.nat_le_order fun β hβ ↦ by rw [MvPowerSeries.coeff_monomial]; split_ifs with h; exact False.elim (by subst h; exact lt_irrefl _ hβ); rfl
      rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_monomial, MvPowerSeries.coeff_truncTotal f hdeg, show n = (n - α.degree) + α.degree by omega, pow_add]; exact Ideal.mul_mem_mul hC hmon
    simpa only [sub_add_cancel] using add_mem hrem hg

omit [NumberField F] [NumberField.IsTotallyReal F] in
theorem isAdicComplete_maximalIdeal_mvPowerSeries {σ O : Type*} [Finite σ] [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] : IsAdicComplete (maximalIdeal (MvPowerSeries σ O)) (MvPowerSeries σ O) where
  haus' f hf := by ext α; refine IsHausdorff.haus' (I := maximalIdeal O) (MvPowerSeries.coeff α f) fun k ↦ SModEq.zero.mpr ?_; rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right (by omega : k ≤ α.degree + 1 + k - α.degree) ((mem_pow_maximalIdeal_mvPowerSeries_iff f (α.degree + 1 + k)).mp (by simpa [smul_eq_mul] using SModEq.zero.mp (hf (α.degree + 1 + k))) α (by omega))
  prec' {u} hu := by
    have hcoeff (α : σ →₀ ℕ) : ∃ c : O, ∀ k, u (k + α.degree) α - c ∈ maximalIdeal O ^ k := by
      have hcau : AdicCompletion.IsAdicCauchy (maximalIdeal O) O (fun k ↦ u (k + α.degree) α) := (AdicCompletion.isAdicCauchy_iff (maximalIdeal O) O (fun k ↦ u (k + α.degree) α)).mpr fun k ↦ by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; by_cases hk0 : k = 0; { subst hk0; simp }; { have hmem : u (k + α.degree) - u ((k + 1) + α.degree) ∈ maximalIdeal (MvPowerSeries σ O) ^ (k + α.degree) := (by simpa [SModEq.sub_mem, Nat.add_right_comm] using hu (Nat.le_add_right (k + α.degree) 1)); change MvPowerSeries.coeff α (u (k + α.degree) - u ((k + 1) + α.degree)) ∈ maximalIdeal O ^ k; simpa [Nat.add_sub_cancel] using (mem_pow_maximalIdeal_mvPowerSeries_iff _ (k + α.degree)).mp hmem α (by omega) }
      obtain ⟨c, hc⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance hcau; exact ⟨c, fun k ↦ by simpa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] using hc k⟩
    choose L hL using hcoeff; let Lser : MvPowerSeries σ O := L; refine ⟨Lser, fun k ↦ ?_⟩; rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; refine (mem_pow_maximalIdeal_mvPowerSeries_iff (u k - Lser) k).mpr fun α hα ↦ ?_; have hdiff : u k α - u ((k - α.degree) + α.degree) α ∈ maximalIdeal O ^ (k - α.degree) := (by rw [Nat.sub_add_cancel hα.le, sub_self]; exact Ideal.zero_mem _); change MvPowerSeries.coeff α (u k - Lser) ∈ _; rw [map_sub, MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]; simpa [Lser] using add_mem hdiff (hL α (k - α.degree))

theorem isHausdorff_maximalIdeal_formalRingQ0 {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {O : Type} [CommRing O] [IsLocalRing O] [IsHausdorff (maximalIdeal O) O] [IsLocalRing (FormalRingQ0 M U hU O)] :
    IsHausdorff (maximalIdeal (FormalRingQ0 M U hU O)) (FormalRingQ0 M U hU O) := by
  obtain ⟨B⟩ := exists_dualPosBasis M; refine ⟨fun f hf ↦ Subtype.ext <| B.embedSeriesHom_injective ?_⟩; ext α; change MvPowerSeries.coeff α (B.embedSeriesHom f.1) = MvPowerSeries.coeff α (B.embedSeriesHom 0); rw [map_zero, map_zero]
  refine IsHausdorff.haus' (I := maximalIdeal O) (MvPowerSeries.coeff α (B.embedSeriesHom f.1)) fun k ↦ SModEq.zero.mpr ?_; rw [smul_eq_mul, Ideal.mul_top]; have hf' : f ∈ maximalIdeal (FormalRingQ0 M U hU O) ^ (α.degree + 1 + k) := (by simpa [smul_eq_mul] using SModEq.zero.mp (hf (α.degree + 1 + k))); have h0 : B.natCoord (PosSupport.zero M).1 = 0 := (by ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord])
  have hle : (maximalIdeal (FormalRingQ0 M U hU O)).map (B.embedSeriesHom.comp (FormalRingQ0 M U hU O).subtype) ≤ maximalIdeal _ := Ideal.map_le_iff_le_comap.mpr fun g hg ↦ by change B.embedSeriesHom g.1 ∈ maximalIdeal _; rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]; change ¬ IsUnit (B.embedSeries g.1 0); rw [← h0, B.embedSeries_natCoord]; exact (isUnit_iff_constCoeff_formalRingQ0 g).not.mp (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hg))
  have hf_map := Ideal.mem_map_of_mem (B.embedSeriesHom.comp (FormalRingQ0 M U hU O).subtype) hf'; rw [Ideal.map_pow] at hf_map; exact Ideal.pow_le_pow_right (by omega : k ≤ α.degree + 1 + k - α.degree) (by simpa using (mem_pow_maximalIdeal_mvPowerSeries_iff (B.embedSeriesHom f.1) (α.degree + 1 + k)).mp ((Ideal.pow_right_mono hle _) hf_map) α (by omega))

/-- Lift a local ring hom `ψ : R →+* FormalRingQ0 M U hU O` to `AdicCompletion (maximalIdeal R) R →+* FormalRingQ0 M U hU O`. -/
def formalRingQ0AdicLiftHom {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R O : Type*}
    [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (ψ : R →+* FormalRingQ0 M U hU O) [IsLocalHom ψ] : AdicCompletion (maximalIdeal R) R →+* FormalRingQ0 M U hU O :=
  letI := isLocalRing_formalRingQ0 (M := M) (U := U) (hU := hU) (R := O); letI := isAdicComplete_maximalIdeal_mvPowerSeries (σ := Fin (Fintype.card (InfinitePlace F))) (O := O); let B : DualPosBasis M := (exists_dualPosBasis M).some; let emb : FormalRingQ0 M U hU O →+* MvPowerSeries (Fin (Fintype.card (InfinitePlace F))) O := B.embedSeriesHom.comp (FormalRingQ0 M U hU O).subtype
  have h0 : B.natCoord (PosSupport.zero M).1 = 0 := (by ext i; change (B.coord 0 i).num.toNat = 0; simp [DualPosBasis.coord])
  have hmax : (maximalIdeal R).map (emb.comp ψ) ≤ maximalIdeal (MvPowerSeries _ O) := Ideal.map_le_iff_le_comap.mpr fun r hr ↦ by have hr' : ¬ IsUnit (ψ r) := fun hu ↦ (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hr)) (IsLocalHom.map_nonunit r hu); change B.embedSeriesHom (ψ r).1 ∈ maximalIdeal _; rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]; change ¬ IsUnit (B.embedSeries (ψ r).1 0); rw [← h0, B.embedSeries_natCoord]; exact (isUnit_iff_constCoeff_formalRingQ0 (ψ r)).not.mp hr'
  let ΦP := adicCompletionLiftHom (maximalIdeal R) (maximalIdeal (MvPowerSeries _ O)) (emb.comp ψ) hmax
  have happrox (x : AdicCompletion (maximalIdeal R) R) (n : ℕ) : ∃ r : R, ΦP x - emb (ψ r) ∈ maximalIdeal (MvPowerSeries _ O) ^ n := (by obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x); refine ⟨r, ?_⟩; rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; change Ideal.Quotient.mk _ (ΦP x) = Ideal.Quotient.mk _ ((emb.comp ψ) r); rw [← adicCompletionLiftHom_of (maximalIdeal R) (maximalIdeal _) (emb.comp ψ) hmax r]; simp only [ΦP, adicCompletionLiftHom, IsAdicComplete.mk_liftRingHom, RingHom.comp_apply, RingHom.coe_coe, AdicCompletion.evalₐ_of, hr])
  let fq (x : AdicCompletion (maximalIdeal R) R) : FormalQSeries F M O := ⟨fun ν ↦ MvPowerSeries.coeff (B.natCoord ν.1) (ΦP x)⟩
  have hfq_emb (x) : B.embedSeriesHom (fq x) = ΦP x := (by ext α; by_cases h : ∃ ν : PosSupport M, B.natCoord ν.1 = α; { obtain ⟨ν, rfl⟩ := h; change B.embedSeries (fq x) (B.natCoord ν.1) = ΦP x (B.natCoord ν.1); rw [B.embedSeries_natCoord]; rfl }; { change B.embedSeries (fq x) α = MvPowerSeries.coeff α (ΦP x); rw [B.embedSeries_of_not _ h]; symm; refine IsHausdorff.haus' (I := maximalIdeal O) _ fun k ↦ SModEq.zero.mpr ?_; rw [smul_eq_mul, Ideal.mul_top]; obtain ⟨r, hr⟩ := happrox x (α.degree + 1 + k); have h0' : MvPowerSeries.coeff α (emb (ψ r)) = 0 := B.embedSeries_of_not _ h; exact Ideal.pow_le_pow_right (by omega : k ≤ α.degree + 1 + k - α.degree) (by simpa [h0'] using (mem_pow_maximalIdeal_mvPowerSeries_iff _ (α.degree + 1 + k)).mp hr α (by omega)) })
  have hfq_inv (x) : fq x ∈ FormalRingQ0 M U hU O := fun u ↦ by
    ext ν; refine IsHausdorff.eq_iff_smodEq (I := maximalIdeal O).mpr fun k ↦ SModEq.sub_mem.mpr ?_; rw [smul_eq_mul, Ideal.mul_top]; change (fq x).coeff (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν) - (fq x).coeff ν ∈ maximalIdeal O ^ k; dsimp only [fq]; let α₁ := B.natCoord (PosSupport.smulUnit u.1⁻¹ (inv_mem (hU u.2)) ν).1; let α₂ := B.natCoord ν.1; obtain ⟨r, hr⟩ := happrox x (max α₁.degree α₂.degree + 1 + k)
    have h1 := (mem_pow_maximalIdeal_mvPowerSeries_iff _ (max α₁.degree α₂.degree + 1 + k)).mp hr α₁ (by omega); have h2 := (mem_pow_maximalIdeal_mvPowerSeries_iff _ (max α₁.degree α₂.degree + 1 + k)).mp hr α₂ (by omega); have heq : MvPowerSeries.coeff α₁ (emb (ψ r)) = MvPowerSeries.coeff α₂ (emb (ψ r)) := (by change B.embedSeries (ψ r).1 _ = B.embedSeries (ψ r).1 _; rw [B.embedSeries_natCoord, B.embedSeries_natCoord]; exact congrArg (fun s : FormalQSeries F M O ↦ s.coeff ν) ((ψ r).2 u)); simpa [heq] using sub_mem (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₁.degree) h1) (Ideal.pow_le_pow_right (by omega : k ≤ max α₁.degree α₂.degree + 1 + k - α₂.degree) h2)
  { toFun := fun x ↦ ⟨fq x, hfq_inv x⟩, map_one' := Subtype.ext <| B.embedSeriesHom_injective <| by rw [hfq_emb 1, map_one]; exact (map_one B.embedSeriesHom).symm
    map_zero' := Subtype.ext <| B.embedSeriesHom_injective <| by rw [hfq_emb 0, map_zero]; exact (map_zero B.embedSeriesHom).symm
    map_add' := fun x y ↦ Subtype.ext <| B.embedSeriesHom_injective <| by rw [hfq_emb (x + y), map_add, ← hfq_emb x, ← hfq_emb y]; exact (map_add B.embedSeriesHom _ _).symm
    map_mul' := fun x y ↦ Subtype.ext <| B.embedSeriesHom_injective <| by rw [hfq_emb (x * y), map_mul, ← hfq_emb x, ← hfq_emb y]; exact (map_mul B.embedSeriesHom _ _).symm }

@[simp] theorem formalRingQ0AdicLiftHom_of {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R O : Type*}
    [CommRing R] [IsLocalRing R] [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] (ψ : R →+* FormalRingQ0 M U hU O) [IsLocalHom ψ] (r : R) : formalRingQ0AdicLiftHom ψ (AdicCompletion.of (maximalIdeal R) R r) = ψ r := by
  let := isAdicComplete_maximalIdeal_mvPowerSeries (σ := Fin (Fintype.card (InfinitePlace F))) (O := O); let B : DualPosBasis M := (exists_dualPosBasis M).some; refine Subtype.ext <| B.embedSeriesHom_injective ?_; ext α; change B.embedSeries (formalRingQ0AdicLiftHom ψ (AdicCompletion.of _ R r)).1 α = B.embedSeries (ψ r).1 α
  by_cases h : ∃ ν : PosSupport M, B.natCoord ν.1 = α; { obtain ⟨ν, rfl⟩ := h; rw [B.embedSeries_natCoord, B.embedSeries_natCoord]; change MvPowerSeries.coeff (B.natCoord ν.1) (adicCompletionLiftHom _ _ _ _ (AdicCompletion.of _ R r)) = (ψ r).1.coeff ν; rw [adicCompletionLiftHom_of, RingHom.comp_apply, RingHom.comp_apply, Subring.coe_subtype]; exact B.embedSeries_natCoord (ψ r).1 ν }; { rw [B.embedSeries_of_not _ h, B.embedSeries_of_not _ h] }

/-- Completed cusp chart isomorphism `AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0 M U hU O`. -/
def cuspChartIso_of_isGRing {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {R O : Type}
    [CommRing R] [IsLocalRing R] [IsDomain R] [IsIntegrallyClosed R] [IsGRing R] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (ψ : R →+* FormalRingQ0 M U hU O) [IsLocalHom ψ] (hinj : Function.Injective (formalRingQ0AdicLiftHom ψ)) (hint : (formalRingQ0AdicLiftHom ψ).IsIntegral) (hfrac : ∀ s : FormalRingQ0 M U hU O, ∃ a b : AdicCompletion (maximalIdeal R) R, b ≠ 0 ∧ formalRingQ0AdicLiftHom ψ b * s = formalRingQ0AdicLiftHom ψ a) :
    AdicCompletion (maximalIdeal R) R ≃+* FormalRingQ0 M U hU O :=
  let := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).1; let := isDomain_and_isIntegrallyClosed_adicCompletion_of_isGRing (R := R).2; let := isDomain_formalRingQ0 (F := F) (M := M) (U := U) (hU := hU) (R := O)
  ringEquiv_of_injective_isIntegral_normal_domain_of_frac_surj (formalRingQ0AdicLiftHom ψ) hinj hint hfrac
end AugMinCompactCuspIso

section SpecialFiberIrred
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Functorial map `AdicCompletion I A →+* AdicCompletion J B` induced by `f : A →+* B` with `I.map f ≤ J`. -/
def adicCompletionLiftQuotHom {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) : AdicCompletion I A →+* AdicCompletion J B :=
  let hA (n : ℕ) : (I ^ n • ⊤ : Submodule A A) = I ^ n := by simp [smul_eq_mul, Ideal.mul_top]
  let hB (n : ℕ) : (J ^ n • ⊤ : Submodule B B) = J ^ n := by simp [smul_eq_mul, Ideal.mul_top]
  let q (n : ℕ) : (A ⧸ (I ^ n • ⊤ : Submodule A A)) →+* (B ⧸ (J ^ n • ⊤ : Submodule B B)) := (Ideal.quotEquivOfEq (hB n)).symm.toRingHom.comp ((Ideal.quotientMap (J ^ n) f (Ideal.map_le_iff_le_comap.mp (by rw [Ideal.map_pow]; exact Ideal.pow_right_mono hf n))).comp (Ideal.quotEquivOfEq (hA n)).toRingHom)
  { toFun := fun x ↦ ⟨fun n ↦ q n (x.val n), fun {m n} hmn ↦ by dsimp only; have hx := x.property hmn; induction h : x.val n using Submodule.Quotient.induction_on with | H a => have hm : x.val m = Submodule.Quotient.mk a := (by rw [← hx, h]; rfl); rw [hm]; rfl⟩
    map_one' := by ext n; exact map_one (q n), map_zero' := by ext n; exact map_zero (q n), map_add' := fun _ _ ↦ by ext n; exact map_add (q n) _ _, map_mul' := fun _ _ ↦ by ext n; exact map_mul (q n) _ _ }

theorem adicCompletionLiftQuotHom_val {A B : Type} [CommRing A] [CommRing B] (I : Ideal A) (J : Ideal B) (f : A →+* B) (hf : I.map f ≤ J) (x : AdicCompletion I A) (n : ℕ) (a : A) (h : x.val n = Submodule.Quotient.mk a) :
    (adicCompletionLiftQuotHom I J f hf x).val n = Submodule.Quotient.mk (f a) := by
  change ((Ideal.quotEquivOfEq _).symm.toRingHom.comp ((Ideal.quotientMap (J ^ n) f _).comp (Ideal.quotEquivOfEq _).toRingHom)) (x.val n) = _; rw [h]; rfl

/-- Canonical quotient-completion isomorphism `R̂ ⧸ (r̂) ≃+* (R ⧸ (r))^∧` for a Noetherian local ring `R`. -/
def adicCompletion_quot_span_equiv {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (r : R) (hr : r ∈ maximalIdeal R) :
    let Rk := R ⧸ Ideal.span {r}; have : Nontrivial Rk := Ideal.Quotient.nontrivial_iff.mpr ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hr)).trans_lt (maximalIdeal.isMaximal R).lt_top).ne; have : IsLocalRing Rk := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
    AdicCompletion (maximalIdeal R) R ⧸ Ideal.span {AdicCompletion.of (maximalIdeal R) R r} ≃+* AdicCompletion (maximalIdeal Rk) Rk := by
  intro Rk _ _; let I := maximalIdeal R; let mk := Ideal.Quotient.mk (Ideal.span {r}); have hmk_max : I.map mk = maximalIdeal Rk := map_maximalIdeal_of_surjective mk Ideal.Quotient.mk_surjective
  letI : Algebra R Rk := mk.toAlgebra; have hpowRk (n : ℕ) : (maximalIdeal Rk ^ n • (⊤ : Submodule Rk Rk)) = maximalIdeal Rk ^ n := (by simp [smul_eq_mul, Ideal.mul_top])
  have hpow (n : ℕ) : (I ^ n • (⊤ : Submodule R Rk)) = Submodule.restrictScalars R (maximalIdeal Rk ^ n • (⊤ : Submodule Rk Rk)) := by
    rw [hpowRk]; refine le_antisymm (Submodule.smul_le.mpr fun a ha y _ ↦ (Submodule.restrictScalars_mem R _ _).mpr <| by change mk a * y ∈ _; exact Ideal.mul_mem_right _ _ (hmk_max ▸ Ideal.map_pow mk I n ▸ Ideal.mem_map_of_mem mk ha)) fun y hy ↦ ?_; rw [Submodule.restrictScalars_mem, ← hmk_max, ← Ideal.map_pow, Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective] at hy; obtain ⟨a, ha, rfl⟩ := hy; exact (show mk a = a • (1 : Rk) from (mul_one (mk a)).symm.trans (Algebra.smul_def a 1).symm) ▸ Submodule.smul_mem_smul ha trivial
  let πhat := adicCompletionLiftQuotHom I (maximalIdeal Rk) mk hmk_max.le
  let eRk : AdicCompletion I Rk ≃ₗ[R] AdicCompletion (maximalIdeal Rk) Rk :=
    { toFun := fun x ↦ ⟨fun n ↦ (Submodule.quotEquivOfEq _ _ (hpow n)) (x.val n), fun {m n} hmn ↦ by dsimp only; have hx := x.property hmn; induction h : x.val n using Submodule.Quotient.induction_on with | H a => have hm : x.val m = Submodule.Quotient.mk a := (by rw [← hx, h]; rfl); rw [hm]; rfl⟩
      invFun := fun x ↦ ⟨fun n ↦ (Submodule.quotEquivOfEq _ _ (hpow n)).symm (x.val n), fun {m n} hmn ↦ by dsimp only; have hx := x.property hmn; induction h : x.val n using Submodule.Quotient.induction_on with | H a => have hm : x.val m = Submodule.Quotient.mk a := (by rw [← hx, h]; rfl); rw [hm]; rfl⟩
      left_inv := fun x ↦ by ext n; exact (Submodule.quotEquivOfEq _ _ (hpow n)).symm_apply_apply (x.val n), right_inv := fun x ↦ by ext n; exact (Submodule.quotEquivOfEq _ _ (hpow n)).apply_symm_apply (x.val n), map_add' := fun x y ↦ by ext n; exact map_add (Submodule.quotEquivOfEq _ _ (hpow n)) _ _, map_smul' := fun c x ↦ by ext n; exact map_smul (Submodule.quotEquivOfEq _ _ (hpow n)) c _ }
  let g : R →ₗ[R] Rk := (Ideal.Quotient.mkₐ R (Ideal.span {r})).toLinearMap
  have hπ_eq (x : AdicCompletion I R) : πhat x = eRk (AdicCompletion.map I g x) := by ext n; induction h : x.val n using Submodule.Quotient.induction_on with | H a => have hval : (AdicCompletion.map I g x).val n = Submodule.Quotient.mk (g a) := (by simp [AdicCompletion.map_val_apply, h]; rfl); exact (adicCompletionLiftQuotHom_val I (maximalIdeal Rk) mk hmk_max.le x n a h).trans (by change _ = (Submodule.quotEquivOfEq _ _ (hpow n)) ((AdicCompletion.map I g x).val n); rw [hval]; rfl)
  have hsurj : Function.Surjective πhat := fun y ↦ by obtain ⟨x, hx⟩ := AdicCompletion.map_surjective I (f := g) Ideal.Quotient.mk_surjective (eRk.symm y); exact ⟨x, by rw [hπ_eq, hx, eRk.apply_symm_apply]⟩
  have hex : Function.Exact (AdicCompletion.map I (Ideal.span {r}).subtype) (AdicCompletion.map I g) := AdicCompletion.map_exact (Ideal.span {r}).injective_subtype (fun y ↦ ⟨fun hy ↦ ⟨⟨y, Ideal.Quotient.eq_zero_iff_mem.mp hy⟩, rfl⟩, fun ⟨⟨_, hx⟩, hxy⟩ ↦ hxy ▸ Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩) Ideal.Quotient.mk_surjective
  let rmap : R →ₗ[R] Ideal.span {r} := { toFun := fun x ↦ ⟨r * x, Ideal.mem_span_singleton.mpr ⟨x, rfl⟩⟩, map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_eq_mul]; ring) }
  have hmul_eq (z : AdicCompletion I R) : AdicCompletion.map I (Ideal.span {r}).subtype (AdicCompletion.map I rmap z) = AdicCompletion.of I R r * z := by ext n; induction hz : z.val n using Submodule.Quotient.induction_on with | H a => have h1 : (AdicCompletion.map I (Ideal.span {r}).subtype (AdicCompletion.map I rmap z)).val n = Submodule.Quotient.mk (r * a) := (by simp [AdicCompletion.map_val_apply, hz]; rfl); have h2 : (AdicCompletion.of I R r * z).val n = Submodule.Quotient.mk r * Submodule.Quotient.mk a := (by change (AdicCompletion.of I R r).val n * z.val n = _; rw [hz]; rfl); rw [h1, h2]; rfl
  have hker : RingHom.ker πhat = Ideal.span {AdicCompletion.of I R r} := by
    ext x; rw [RingHom.mem_ker, hπ_eq, eRk.map_eq_zero_iff, ← LinearMap.mem_ker, hex.linearMap_ker_eq]; refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨z, rfl⟩ := AdicCompletion.map_surjective I (f := rmap) (fun ⟨_, hy⟩ ↦ by obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hy; exact ⟨z, Subtype.ext rfl⟩) w; rw [hmul_eq] at hw; exact Ideal.mem_span_singleton.mpr ⟨z, hw.symm⟩
    · obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx; exact ⟨AdicCompletion.map I rmap z, hmul_eq z⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private def adicCompletionEquivOfRingEquiv {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] (e : A ≃+* B) : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B :=
  have hmax : (maximalIdeal A).map (e : A →+* B) ≤ maximalIdeal B := (map_maximalIdeal_of_surjective (e : A →+* B) e.surjective).le; have hmax' : (maximalIdeal B).map (e.symm : B →+* A) ≤ maximalIdeal A := (map_maximalIdeal_of_surjective (e.symm : B →+* A) e.symm.surjective).le
  { toFun := adicCompletionLiftQuotHom (maximalIdeal A) (maximalIdeal B) e hmax, invFun := adicCompletionLiftQuotHom (maximalIdeal B) (maximalIdeal A) e.symm hmax', left_inv := fun x ↦ by ext n; induction h : x.val n using Submodule.Quotient.induction_on with | H a => exact (adicCompletionLiftQuotHom_val _ _ _ _ _ n (e a) (adicCompletionLiftQuotHom_val _ _ _ _ x n a h)).trans (congrArg Submodule.Quotient.mk (e.symm_apply_apply a)), right_inv := fun y ↦ by ext n; induction h : y.val n using Submodule.Quotient.induction_on with | H b => exact (adicCompletionLiftQuotHom_val _ _ _ _ _ n (e.symm b) (adicCompletionLiftQuotHom_val _ _ _ _ y n b h)).trans (congrArg Submodule.Quotient.mk (e.apply_symm_apply b)), map_add' := fun _ _ ↦ map_add _ _ _, map_mul' := fun _ _ ↦ map_mul _ _ _ }

theorem nonempty_ringEquiv_adicCompletion_specialFiber_stalk_of_ringEquiv_formalRingQ0
    {M : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {U : Subgroup (𝓞 F)ˣ} {hU : U ≤ NumberField.totallyPositiveIntegerUnits (K := F)} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O) (hϖ : Irreducible ϖ)
    {k : Type} [Field k] (π : O →+* k) (hπ : Function.Surjective π) (hker : RingHom.ker π = Ideal.span {ϖ}) {Y : Scheme.{0}} [IsLocallyNoetherian Y] (toBase : Y ⟶ Spec (.of O)) (x_k : (specialFiber O toBase).left)
    (e : AdicCompletion (maximalIdeal (Y.presheaf.stalk (specialFiberι O toBase x_k))) (Y.presheaf.stalk (specialFiberι O toBase x_k)) ≃+* FormalRingQ0 M U hU O)
    (hϖ_hat : e (AdicCompletion.of _ _ (Y.presheaf.germ ⊤ (specialFiberι O toBase x_k) trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)))) = formalRingQ0Const M U hU ϖ) :
    Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x_k)) ((specialFiber O toBase).left.presheaf.stalk x_k) ≃+* FormalRingQ0 M U hU k) := by
  let x := specialFiberι O toBase x_k; let R := Y.presheaf.stalk x; let ϖ_x : R := Y.presheaf.germ ⊤ x trivial (toBase.appTop ((Scheme.ΓSpecIso (.of O)).inv ϖ)); have : IsClosedImmersion (specialFiberι O toBase) := isClosedImmersion_specialFiberι O toBase
  have hker_stalk : RingHom.ker ((specialFiberι O toBase).stalkMap x_k).hom = Ideal.span {ϖ_x} := by rw [Scheme.Hom.ker_stalkMap_of_isClosedImmersion, ker_specialFiberι_eq_ofIdealTop_span toBase hϖ.maximalIdeal_eq]; obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (X := Y) (TopologicalSpace.Opens.mem_top x); rw [Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp, Y.presheaf.germ_res (homOfLE le_top) x hxU, Ideal.map_span, Set.image_singleton]
  have he_stalk : R ⧸ Ideal.span {ϖ_x} ≃+* (specialFiber O toBase).left.presheaf.stalk x_k := (Ideal.quotEquivOfEq hker_stalk.symm).trans (RingHom.quotientKerEquivOfSurjective ((specialFiberι O toBase).stalkMap_surjective x_k))
  have hϖ_mem : ϖ_x ∈ maximalIdeal R := (by rw [← Ideal.span_singleton_le_iff_mem, ← hker_stalk]; exact le_maximalIdeal (RingHom.ker_ne_top _)); have : Nontrivial (R ⧸ Ideal.span {ϖ_x}) := Ideal.Quotient.nontrivial_iff.mpr ((Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖ_mem)).trans_lt (maximalIdeal.isMaximal R).lt_top).ne; let : IsLocalRing (R ⧸ Ideal.span {ϖ_x}) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  let e_hat : AdicCompletion (maximalIdeal R) R ⧸ Ideal.span {AdicCompletion.of (maximalIdeal R) R ϖ_x} ≃+* FormalRingQ0 M U hU k := (Ideal.quotientEquiv _ _ e (by rw [Ideal.map_span, Set.image_singleton, RingEquiv.coe_toRingHom, hϖ_hat, ker_formalRingQ0Map_eq_span M U hU hker])).trans (RingHom.quotientKerEquivOfSurjective (formalRingQ0Map_surjective M U hU hπ))
  exact ⟨((adicCompletionEquivOfRingEquiv he_stalk.symm).trans (adicCompletion_quot_span_equiv ϖ_x hϖ_mem).symm).trans e_hat⟩

/-- **Special-fiber normality, connectedness, and integrality** from a normal open `U_k ⊆ Y_k`, completed `FormalRingQ0 M_x U_x hU_x k` cusp charts outside `U_k`, and idempotent lifting. -/
theorem isIntegral_specialFiber_of_normal_open_and_cusp_charts (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {Y : Scheme.{0}} [IsIntegral Y] [Nonempty Y] [IsLocallyNoetherian Y] (toBase : Y ⟶ Spec (.of O)) [IsProper toBase]
    (U_k : (specialFiber O toBase).left.Opens) [IsNormalScheme U_k.toScheme] (F : Type) [Field F] [NumberField F] [NumberField.IsTotallyReal F]
    (hcusp : ∀ x ∉ U_k, ∃ (M : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (U_sub : Subgroup (𝓞 F)ˣ) (hU : U_sub ≤ NumberField.totallyPositiveIntegerUnits (K := F)), Nonempty (AdicCompletion (maximalIdeal ((specialFiber O toBase).left.presheaf.stalk x)) ((specialFiber O toBase).left.presheaf.stalk x) ≃+* FormalRingQ0 M U_sub hU (ResidueField O)))
    (hlift : ∀ e : Γ((specialFiber O toBase).left, ⊤), e * e = e → ∃ E : Γ(Y, ⊤), E * E = E ∧ (specialFiberι O toBase).appTop E = e) :
    IsNormalScheme (specialFiber O toBase).left ∧ ConnectedSpace (specialFiber O toBase).left ∧ AlgebraicGeometry.IsIntegral (specialFiber O toBase).left := by
  let S := (specialFiber O toBase).left; have : LocallyOfFiniteType (specialFiber O toBase).hom := inferInstance; have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian (specialFiber O toBase).hom; have hnorm : IsNormalScheme S := isNormalScheme_specialFiber_of_open_and_cusp_formalRingQ0 U_k F (ResidueField O) hcusp; have : IsDomain Γ(Y, ⊤) := inferInstance; have hconn : ConnectedSpace S := connectedSpace_specialFiber_of_idempotent_lift O toBase hlift; exact ⟨hnorm, hconn, (isIntegral_of_connected_normal_over_field (specialFiber O toBase).hom).1⟩

end SpecialFiberIrred

end Lib.HilbertModularForms.Geometry.Engine
