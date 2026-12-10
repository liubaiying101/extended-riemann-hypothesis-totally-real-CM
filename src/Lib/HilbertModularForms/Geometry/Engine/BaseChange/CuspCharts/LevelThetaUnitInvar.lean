module

public import Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts.LevelThetaQSeries
import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Finite Index & Unit Invariance of Level-`r^i r² n` Torsion `q`-Series (`M2b`)

1. `sqCongUnitSubgroup_finiteIndex` & `rmLevelTorsionUnitSubgroup_finiteIndex`.
2. `rmLevelTorsionQSeries_mem_formalRingQ0`: `rmLevelTorsionQSeries` lies in `FormalRingQ0` for
   `rmLevelTorsionUnitSubgroup`.
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField Classical

namespace Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts

section UnitInvariance

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- For any `C ≠ 0`, `sqCongUnitSubgroup C` has finite index in `(𝓞 F)ˣ`. -/
theorem sqCongUnitSubgroup_finiteIndex (C : ℕ) (hC : C ≠ 0) :
    (sqCongUnitSubgroup (F := F) C).FiniteIndex := by
  let I : Ideal (𝓞 F) := Ideal.span {(C : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]; exact Nat.cast_ne_zero.mpr hC
  have _ : Finite (𝓞 F ⧸ I) := Ideal.finiteQuotientOfFreeOfNeBot I hI
  let redU : (𝓞 F)ˣ →* (𝓞 F ⧸ I)ˣ := Units.map (Ideal.Quotient.mk I).toMonoidHom
  let U₁ := redU.ker
  have _ : Finite ((𝓞 F)ˣ ⧸ U₁) := Finite.of_injective _ (QuotientGroup.kerLift_injective redU)
  let sqHom : (𝓞 F)ˣ →* (𝓞 F)ˣ := powMonoidHom 2
  let U₁sq := U₁.map sqHom
  have _ : Finite ((𝓞 F)ˣ ⧸ sqHom.range) := finite_units_quot_sq F
  have _ : Finite (sqHom.range ⧸ U₁sq.subgroupOf sqHom.range) :=
    Finite.of_surjective
      (QuotientGroup.lift U₁ ((QuotientGroup.mk' (U₁sq.subgroupOf sqHom.range)).comp
        sqHom.rangeRestrict) fun u hu ↦ (QuotientGroup.eq_one_iff _).mpr ⟨u, hu, rfl⟩)
      fun q ↦ by
        obtain ⟨⟨_, u, rfl⟩, rfl⟩ := QuotientGroup.mk_surjective q
        exact ⟨QuotientGroup.mk u, rfl⟩
  have hU₁sq_fi : U₁sq.FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (show U₁sq ≤ sqHom.range from fun _ ⟨u, _, h⟩ ↦ ⟨u, h⟩)]
    exact mul_ne_zero (Subgroup.finiteIndex_of_finite_quotient (H := U₁sq.subgroupOf sqHom.range)).index_ne_zero
      (Subgroup.finiteIndex_of_finite_quotient (H := sqHom.range)).index_ne_zero⟩
  refine Subgroup.finiteIndex_of_le (H := U₁sq) fun _ ⟨v, hv, hveq⟩ ↦ ?_
  refine ⟨v, ?_, hveq⟩
  show (v : 𝓞 F) - 1 ∈ I
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, sub_eq_zero]
  exact congrArg Units.val hv

theorem rmLevelTorsionUnitSubgroup_finiteIndex (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ) :
    (rmLevelTorsionUnitSubgroup P e n r i).FiniteIndex := by
  have hN₁0 : r ^ i * (r * r * n) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i hr.pos.ne') (mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne')
  have _ : Finite (RMLevelIndex P e (r ^ i * (r * r * n))) := finite_rmLevelIndex P he hN₁0
  have hC0 : 4 * r * r ^ i * Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hr.pos.ne') (pow_ne_zero i hr.pos.ne'))
      Nat.card_pos.ne'
  exact sqCongUnitSubgroup_finiteIndex _ hC0

omit [NumberField.IsTotallyReal F] in
theorem trace_int_dual_eq_num_cusp {x : F}
    (hx : x ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    (Algebra.trace ℚ F x).num = Algebra.trace ℚ F x := by
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1
    (FractionalIdeal.one_mem_one _)
  rw [← (show (k : ℚ) = Algebra.trace ℚ F x by simpa [Algebra.traceForm_apply] using hk),
    Rat.num_intCast]

omit [NumberField F] [NumberField.IsTotallyReal F] in
private lemma sum_fiber_unit_invar_cusp {qExp : 𝓞 F → F} (hf : ∀ ν, {x : 𝓞 F | qExp x = ν}.Finite)
    {v : (𝓞 F)ˣ} (d_shift : 𝓞 F)
    (hq : ∀ x : 𝓞 F, qExp ((v : 𝓞 F) * x + d_shift) = ((powMonoidHom 2 v : (𝓞 F)ˣ) : F) * qExp x)
    {R : Type*} [CommRing R] (c : 𝓞 F → R) (hc : ∀ x, c ((v : 𝓞 F) * x + d_shift) = c x) (ν : F) :
    ∑ x ∈ (hf ((((powMonoidHom 2 v)⁻¹ : (𝓞 F)ˣ) : F) * ν)).toFinset, c x =
      ∑ x ∈ (hf ν).toFinset, c x := by
  let φ : 𝓞 F → 𝓞 F := fun x ↦ (v : 𝓞 F) * x + d_shift
  let ψ : 𝓞 F → 𝓞 F := fun x ↦ ((v⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (x - d_shift)
  let u := powMonoidHom 2 v
  have hφψ (x) : φ (ψ x) = x := by
    dsimp [φ, ψ]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul,
      sub_add_cancel]
  have hψφ (x) : ψ (φ x) = x := by
    dsimp [φ, ψ]; rw [add_sub_cancel_right, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]
  have hinv_u (x : F) : ((u : 𝓞 F) : F) * (((u⁻¹ : (𝓞 F)ˣ) : F) * x) = x := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one, one_mul]
  have hu_inv (x : F) : ((u⁻¹ : (𝓞 F)ˣ) : F) * (((u : 𝓞 F) : F) * x) = x := by
    rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one, one_mul]
  refine Finset.sum_bij (fun x _ ↦ φ x)
    (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr (by
      change qExp (φ x) = ν; rw [hq x, (Set.Finite.mem_toFinset _).mp hx, hinv_u]))
    (fun x₁ _ x₂ _ h ↦ hψφ x₁ ▸ hψφ x₂ ▸ congrArg ψ h)
    (fun y hy ↦ ⟨ψ y, (Set.Finite.mem_toFinset _).mpr (by
      have h1 := hq (ψ y); change qExp (φ (ψ y)) = _ at h1; rw [hφψ] at h1
      change qExp (ψ y) = _; rw [← hu_inv (qExp (ψ y)), ← h1, (Set.Finite.mem_toFinset _).mp hy]),
      hφψ y⟩)
    fun x _ ↦ (hc x).symm

/-- Every `rmLevelTorsionQSeries` lies in `FormalRingQ0` for `rmLevelTorsionUnitSubgroup`. -/
theorem rmLevelTorsionQSeries_mem_formalRingQ0 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (i : ℕ)
    (ω : RMLevelIndex P e (r ^ i * (r * r * n))) (s : RMLevelIndex P e (r * r * n))
    {R : Type*} [CommRing R] {ζ₁ : Rˣ}
    (hζ₁ : ζ₁ ^ Nat.card (RMLevelIndex P e (r ^ i * (r * r * n))) = 1) :
    rmLevelTorsionQSeries P he hn hr i ω s ζ₁ ∈
      FormalRingQ0 (rmLevelTorsionQLattice P he hn hr i)
        (rmLevelTorsionUnitSubgroup P e n r i)
        (rmLevelTorsionUnitSubgroup_le_totPos P e n r i) R := by
  rintro ⟨_, ⟨v, hv, rfl⟩⟩; ext ν
  let N := r * r * n; let N₁ := r ^ i * N
  let M := Nat.card (RMLevelIndex P e N); let M₁ := Nat.card (RMLevelIndex P e N₁)
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hN₁0 : N₁ ≠ 0 := mul_ne_zero (pow_ne_zero i hr.pos.ne') hN0
  have hdiv := card_rmLevelIndex_divisibilities P he hn hr i
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp hv
  have hvF : ((v : 𝓞 F) : F) - 1 = 4 * (r : F) * ((r : F) ^ i) * (M₁ : F) * (w : F) := by
    dsimp [M₁, N₁, N]
    simpa [map_sub, map_one, map_mul, map_natCast, map_ofNat] using
      congrArg (algebraMap (𝓞 F) F) hw
  have hM_int (N' : ℕ) (hN' : N' ≠ 0) (t : RMLevelIndex P e N') :
      (Nat.card (RMLevelIndex P e N') : F) * rmLevelU0 P e N' t ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    by_cases ht : t.1 = 0
    · simp [rmLevelU0, ht, FractionalIdeal.zero_mem]
    · let τ₀ : HilbertHalfSpace F := fun _ ↦ ⟨Complex.I, by simp⟩
      obtain ⟨y, hy, hy_eq⟩ := card_rmLevelIndex_nsmul_mem_rmLattice P he hN' τ₀
        ((mem_rmDualLattice_periodMap_iff P (ne_zero_of_isTotallyPositive he.2.1) hN' τ₀
          ![rmLevelU0 P e N' t, rmLevelU1 P e N' t]).mpr
            ⟨rmLevelU0_mem_dualIdeal0 P e N' t, rmLevelU1_mem_dualIdeal1 P e N' t⟩)
      have hy0 := congrFun (rmPeriodMap_injective τ₀ (a₁ := y)
        (a₂ := Nat.card (RMLevelIndex P e N') • ![rmLevelU0 P e N' t, rmLevelU1 P e N' t])
        (by rw [hy_eq, map_nsmul])) 0
      simp only [Pi.smul_apply, nsmul_eq_mul, Matrix.cons_val_zero] at hy0
      exact hy0 ▸ (TauCeti.HilbertModular.mem_polarizationLattice.mp hy).1
  have hsum_int : (M₁ : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s) ∈
      (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_add]
    obtain ⟨k, hk⟩ := hdiv.1
    have hu_int : (M₁ : F) * rmLevelU0 P e N s ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show (M₁ : F) * rmLevelU0 P e N s = (k : 𝓞 F) • ((M : F) * rmLevelU0 P e N s) by
        rw [Algebra.smul_def, map_natCast]; dsimp only [M₁, M, N₁, N]; rw [hk]; push_cast; ring]
      exact Submodule.smul_mem _ _ (hM_int N hN0 s)
    exact Submodule.add_mem _ (hM_int N₁ hN₁0 ω) hu_int
  obtain ⟨c₀, hc₀⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hsum_int
  let d_sh : 𝓞 F := 4 * (r : 𝓞 F) * (r : 𝓞 F) * ((r ^ i : ℕ) : 𝓞 F) * w * c₀
  have hquad (x : 𝓞 F) :
      rmLevelTorsionQuadExp P e n r i ω s ((v : 𝓞 F) * x + d_sh) =
        ((powMonoidHom 2 v : (𝓞 F)ˣ) : F) * rmLevelTorsionQuadExp P e n r i ω s x := by
    have hshift : (((v : 𝓞 F) * x + d_sh : 𝓞 F) : F) +
        (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s) =
        (v : F) * ((x : F) + (r : F) * (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s)) := by
      have hdF : (d_sh : F) = (r : F) * (((v : 𝓞 F) : F) - 1) *
          (rmLevelU0 P e N₁ ω + rmLevelU0 P e N s) := by
        rw [hvF]; dsimp [d_sh]; simp only [map_mul, map_natCast, map_ofNat]
        rw [Nat.cast_pow]
        linear_combination (4 * (r : F) * (r : F) * (r : F) ^ i * (w : F)) * hc₀
      simp only [map_add, map_mul, hdF]; ring
    dsimp only [rmLevelTorsionQuadExp]
    rw [hshift, powMonoidHom_apply, Units.val_pow_eq_pow_val, map_pow]; ring
  have hdual (N' : ℕ) (hN' : N' ≠ 0) (t : RMLevelIndex P e N') :
      ((N' : F) * e) * rmLevelU1 P e N' t ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have h := rmLevelU1_mem_dualIdeal1 P e N' t
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at h
    obtain ⟨z, _, hyz⟩ := h
    rwa [hyz, ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.mpr hN')
      (ne_zero_of_isTotallyPositive he.2.1)), one_mul]
  refine sum_fiber_unit_invar_cusp (finite_rmLevelTorsionQuadExp_fiber P he.2.1 hn.pos.ne' i ω s)
    d_sh hquad _ (fun x ↦ ?_) ν.1
  let φx := (v : 𝓞 F) * x + d_sh
  let z_step : 𝓞 F := 4 * (M₁ : 𝓞 F) * w * x + 4 * (r : 𝓞 F) * w * c₀
  have hdiff_x : (φx : F) - (x : F) = ((r * r ^ i : ℕ) : F) * (z_step : F) := by
    simp only [φx, d_sh, z_step, map_add, map_mul, map_natCast, map_ofNat]
    rw [Nat.cast_mul, Nat.cast_pow]
    linear_combination (x : F) * hvF
  have htr_diff (N' : ℕ) (hN' : N' ≠ 0) (t : RMLevelIndex P e N') :
      (Algebra.trace ℚ F ((φx : F) * (((N' : F) * e) * rmLevelU1 P e N' t))).num -
        (Algebra.trace ℚ F ((x : F) * (((N' : F) * e) * rmLevelU1 P e N' t))).num =
        ((r * r ^ i : ℕ) : ℤ) *
          (Algebra.trace ℚ F ((z_step : F) * (((N' : F) * e) * rmLevelU1 P e N' t))).num := by
    have hmd (a : 𝓞 F) : (a : F) * (((N' : F) * e) * rmLevelU1 P e N' t) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
      change (algebraMap (𝓞 F) F a) * _ ∈
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F).coeToSubmodule
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ a (hdual N' hN' t)
    rw [← @Int.cast_inj ℚ]; simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [trace_int_dual_eq_num_cusp (hmd φx), trace_int_dual_eq_num_cusp (hmd x),
      trace_int_dual_eq_num_cusp (hmd z_step), ← map_sub, ← sub_mul, hdiff_x,
      show ((r * r ^ i : ℕ) : F) * (z_step : F) * (((N' : F) * e) * rmLevelU1 P e N' t) =
        ((r * r ^ i : ℕ) : ℚ) • ((z_step : F) * (((N' : F) * e) * rmLevelU1 P e N' t)) by
        rw [Rat.smul_def, Rat.cast_natCast]; ring,
      map_smul, smul_eq_mul]
  set A1 := (Algebra.trace ℚ F ((φx : F) * (((N₁ : F) * e) * rmLevelU1 P e N₁ ω))).num
  set B1 := (Algebra.trace ℚ F ((x : F) * (((N₁ : F) * e) * rmLevelU1 P e N₁ ω))).num
  set C1 := (Algebra.trace ℚ F ((z_step : F) * (((N₁ : F) * e) * rmLevelU1 P e N₁ ω))).num
  set A2 := (Algebra.trace ℚ F ((φx : F) * (((N : F) * e) * rmLevelU1 P e N s))).num
  set B2 := (Algebra.trace ℚ F ((x : F) * (((N : F) * e) * rmLevelU1 P e N s))).num
  set C2 := (Algebra.trace ℚ F ((z_step : F) * (((N : F) * e) * rmLevelU1 P e N s))).num
  have h1 : A1 - B1 = ((r * r ^ i : ℕ) : ℤ) * C1 := htr_diff N₁ hN₁0 ω
  have h2 : A2 - B2 = ((r * r ^ i : ℕ) : ℤ) * C2 := htr_diff N hN0 s
  have hd1 : ((M₁ / (r * r ^ i) : ℕ) : ℤ) * ((r * r ^ i : ℕ) : ℤ) = (M₁ : ℤ) := by
    exact_mod_cast Nat.div_mul_cancel hdiv.2.2.1
  have hd2 : ((M₁ / r : ℕ) : ℤ) * ((r * r ^ i : ℕ) : ℤ) = (M₁ : ℤ) * ((r ^ i : ℕ) : ℤ) := by
    have hr1 : ((M₁ / r : ℕ) : ℤ) * (r : ℤ) = (M₁ : ℤ) := by
      exact_mod_cast Nat.div_mul_cancel hdiv.2.2.2
    rw [Nat.cast_mul]; linear_combination ((r ^ i : ℕ) : ℤ) * hr1
  have hph : rmLevelTorsionPhaseInt P e n r i ω s φx =
      rmLevelTorsionPhaseInt P e n r i ω s x + (M₁ : ℤ) * (C1 + ((r ^ i : ℕ) : ℤ) * C2) := by
    change _ + ((M₁ / (r * r ^ i) : ℕ) : ℤ) * A1 + ((M₁ / r : ℕ) : ℤ) * A2 =
      _ + ((M₁ / (r * r ^ i) : ℕ) : ℤ) * B1 + ((M₁ / r : ℕ) : ℤ) * B2 + _
    linear_combination ((M₁ / (r * r ^ i) : ℕ) : ℤ) * h1 + ((M₁ / r : ℕ) : ℤ) * h2 +
      C1 * hd1 + C2 * hd2
  rw [hph, zpow_add, zpow_mul, zpow_natCast, hζ₁, one_zpow, mul_one]

end UnitInvariance

end Lib.HilbertModularForms.Geometry.Engine.BaseChange.CuspCharts
