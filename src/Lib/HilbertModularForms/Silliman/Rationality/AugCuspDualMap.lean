module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspCharacters
import Mathlib.Tactic.Lemma

/-!
# Dual Pairing Bijection `Q_M ≃+ (K →+ ZMod 2)`

Defines `CuspHalfDual` (`2⁻¹ · M`), `CuspHalfDualQuot` (`Q_M = (2⁻¹ · M) / M`), and the binary
trace pairing `quotMToDual : Q_M →+ (K →+ ZMod 2)`, proving `quotMToDual_bijective`.
-/

@[expose] public section

noncomputable section

open Complex Finset Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section DualMap

/-- Half-dual fractional ideal `2⁻¹ · M` as an `𝓞_F`-submodule of `F`. -/
abbrev CuspHalfDual {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) : Submodule (𝓞 F) F :=
  (((FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
    (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
    Submodule (𝓞 F) F)

/-- Quotient `Q_M = (2⁻¹ · M) / M`. -/
abbrev CuspHalfDualQuot {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) : Type :=
  CuspHalfDual he hn ac ⧸
    ((cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).submoduleOf
      (CuspHalfDual he hn ac)

omit [NumberField.IsTotallyReal F] in
lemma cusp_neJM_eq_dual {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
      (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) *
      (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) =
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hneI : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr hn) he)
  rw [cuspBaseUnit_val]
  calc _ = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
        (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)) *
        (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
          (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (mul_ne_zero hneI (cuspDualUnit he hn ac).ne_zero), one_mul]

omit [NumberField.IsTotallyReal F] in
lemma two_mul_dual_mem {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F)
    (x : CuspHalfDual he hn ac) (h : cuspBaseIntIdeal he hn ac) :
    (2 : F) * ((n : F) * e * (h.1 : F) * x.1) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have hx : x.1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mem_coeToSubmodule.mp x.2
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx
  obtain ⟨m, hm, hm_eq⟩ := hx
  have h2x : (2 : F) * x.1 ∈ (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [hm_eq]; simpa [← mul_assoc] using hm
  have hneJ : (n : F) * e * (h.1 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
      (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩
  have hprod := FractionalIdeal.mul_mem_mul hneJ h2x
  rw [cusp_neJM_eq_dual he hn ac] at hprod
  convert hprod using 1; ring

omit [NumberField.IsTotallyReal F] in
/-- Dual pairing homomorphism `Q_M →+ (K →+ ZMod 2)`, `(x mod M, h mod 2 J_K) ↦ Tr(2 n e h x) mod 2`. -/
def quotMToDual {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    CuspHalfDualQuot he hn ac →+ (CuspBaseQuot he hn ac →+ ZMod 2) :=
  let pairX (x : CuspHalfDual he hn ac) : CuspBaseQuot he hn ac →+ ZMod 2 :=
    QuotientAddGroup.lift
      ((cuspPeriodIntIdeal he hn ac).submoduleOf (cuspBaseIntIdeal he hn ac)).toAddSubgroup
      { toFun := fun h ↦ (dualIntTrace (two_mul_dual_mem he hn ac x h) : ZMod 2)
        map_zero' := by
          have hq : ((dualIntTrace (two_mul_dual_mem he hn ac x 0) : ℤ) : ℚ) = 0 := by
            rw [dualIntTrace_eq]; simp
          rw [Int.cast_eq_zero.mp hq, Int.cast_zero]
        map_add' := fun h₁ h₂ ↦ by
          have hq : ((dualIntTrace (two_mul_dual_mem he hn ac x (h₁ + h₂)) : ℤ) : ℚ) =
              ((dualIntTrace (two_mul_dual_mem he hn ac x h₁) +
                dualIntTrace (two_mul_dual_mem he hn ac x h₂) : ℤ) : ℚ) := by
            push_cast; rw [dualIntTrace_eq, dualIntTrace_eq, dualIntTrace_eq]
            rw [show (2 : F) * ((n : F) * e * ((h₁.1 : F) + (h₂.1 : F)) * x.1) =
                (2 : F) * ((n : F) * e * (h₁.1 : F) * x.1) + (2 : F) * ((n : F) * e * (h₂.1 : F) * x.1) by ring,
              map_add]
          have hz : dualIntTrace (two_mul_dual_mem he hn ac x (h₁ + h₂)) =
              dualIntTrace (two_mul_dual_mem he hn ac x h₁) +
                dualIntTrace (two_mul_dual_mem he hn ac x h₂) := by exact_mod_cast hq
          rw [hz, Int.cast_add] }
      fun h hh ↦ by
        have hz' : (h.1 : F) ∈ (cuspPeriodUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := hh
        rw [cuspPeriodUnit, Units.val_mul, Units.val_mk0, FractionalIdeal.mem_singleton_mul] at hz'
        obtain ⟨y, hy, hy_eq⟩ := hz'
        obtain ⟨y0, hy0⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (cuspBaseUnit_le_one he hn ac hy)
        let yJ : cuspBaseIntIdeal he hn ac :=
          ⟨y0, by change algebraMap (𝓞 F) F y0 ∈ (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F); rwa [hy0]⟩
        have hq : ((dualIntTrace (two_mul_dual_mem he hn ac x h) : ℤ) : ℚ) =
            ((2 * dualIntTrace (two_mul_dual_mem he hn ac x yJ) : ℤ) : ℚ) := by
          push_cast; rw [dualIntTrace_eq, dualIntTrace_eq]
          have heq : (2 : F) * ((n : F) * e * (h.1 : F) * x.1) =
              (2 : ℚ) • ((2 : F) * ((n : F) * e * (yJ.1 : F) * x.1)) := by
            rw [Algebra.smul_def, hy_eq, show (yJ.1 : F) = y from hy0]; simp; ring
          rw [heq, map_smul, smul_eq_mul]
        have hz : dualIntTrace (two_mul_dual_mem he hn ac x h) =
            2 * dualIntTrace (two_mul_dual_mem he hn ac x yJ) := by exact_mod_cast hq
        change (dualIntTrace (two_mul_dual_mem he hn ac x h) : ZMod 2) = 0
        rw [hz]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]
  QuotientAddGroup.lift
    (((cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).submoduleOf
      (CuspHalfDual he hn ac)).toAddSubgroup
    { toFun := pairX
      map_zero' := by
        ext q; induction q using Submodule.Quotient.induction_on with | _ h =>
        change (dualIntTrace (two_mul_dual_mem he hn ac 0 h) : ZMod 2) = 0
        have hq : ((dualIntTrace (two_mul_dual_mem he hn ac 0 h) : ℤ) : ℚ) = 0 := by
          rw [dualIntTrace_eq]; simp
        rw [Int.cast_eq_zero.mp hq, Int.cast_zero]
      map_add' := fun x₁ x₂ ↦ by
        ext q; induction q using Submodule.Quotient.induction_on with | _ h =>
        change (dualIntTrace (two_mul_dual_mem he hn ac (x₁ + x₂) h) : ZMod 2) =
          (dualIntTrace (two_mul_dual_mem he hn ac x₁ h) : ZMod 2) +
          (dualIntTrace (two_mul_dual_mem he hn ac x₂ h) : ZMod 2)
        have hq : ((dualIntTrace (two_mul_dual_mem he hn ac (x₁ + x₂) h) : ℤ) : ℚ) =
            ((dualIntTrace (two_mul_dual_mem he hn ac x₁ h) +
              dualIntTrace (two_mul_dual_mem he hn ac x₂ h) : ℤ) : ℚ) := by
          push_cast; rw [dualIntTrace_eq, dualIntTrace_eq, dualIntTrace_eq]
          rw [show (2 : F) * ((n : F) * e * (h.1 : F) * (x₁.1 + x₂.1)) =
              (2 : F) * ((n : F) * e * (h.1 : F) * x₁.1) + (2 : F) * ((n : F) * e * (h.1 : F) * x₂.1) by ring,
            map_add]
        have hz : dualIntTrace (two_mul_dual_mem he hn ac (x₁ + x₂) h) =
            dualIntTrace (two_mul_dual_mem he hn ac x₁ h) +
              dualIntTrace (two_mul_dual_mem he hn ac x₂ h) := by exact_mod_cast hq
        rw [hz, Int.cast_add] }
    fun x hx ↦ by
      ext q; induction q using Submodule.Quotient.induction_on with | _ h =>
      change (dualIntTrace (two_mul_dual_mem he hn ac x h) : ZMod 2) = 0
      have hneJ : (n : F) * e * (h.1 : F) ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e) *
          (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) :=
        FractionalIdeal.mem_singleton_mul.mpr ⟨(h.1 : F), h.2, rfl⟩
      have hxM : x.1 ∈ (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := hx
      have hhalf : (n : F) * e * (h.1 : F) * x.1 ∈
          FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
        have hprod := FractionalIdeal.mul_mem_mul hneJ hxM
        rwa [cusp_neJM_eq_dual he hn ac] at hprod
      have hq : ((dualIntTrace (two_mul_dual_mem he hn ac x h) : ℤ) : ℚ) =
          ((2 * dualIntTrace hhalf : ℤ) : ℚ) := by
        push_cast; rw [dualIntTrace_eq, dualIntTrace_eq]
        rw [show (2 : F) * ((n : F) * e * (h.1 : F) * x.1) =
            (2 : ℚ) • ((n : F) * e * (h.1 : F) * x.1) by rw [Algebra.smul_def]; simp,
          map_smul, smul_eq_mul]
      have hz : dualIntTrace (two_mul_dual_mem he hn ac x h) = 2 * dualIntTrace hhalf := by
        exact_mod_cast hq
      rw [hz]; push_cast; simp [show (2 : ZMod 2) = 0 from rfl]

omit [NumberField.IsTotallyReal F] in
lemma quotMToDual_apply_mk {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F)
    (x : CuspHalfDual he hn ac) (h : cuspBaseIntIdeal he hn ac) :
    quotMToDual he hn ac (Submodule.Quotient.mk x) (Submodule.Quotient.mk h) =
      (dualIntTrace (two_mul_dual_mem he hn ac x h) : ZMod 2) := rfl

omit [NumberField.IsTotallyReal F] in
lemma quotMToDual_bijective {e : F} (he : e ≠ 0) {n : ℕ} (hn : n ≠ 0) (ac : F) :
    Function.Bijective (quotMToDual he hn ac) := by
  have hinj : Function.Injective (quotMToDual he hn ac) := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    induction q using Submodule.Quotient.induction_on with | _ x =>
    rw [Submodule.Quotient.mk_eq_zero]
    change x.1 ∈ (cuspDualUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F)
    rw [← cuspBaseUnit_dual_eq he hn ac]
    have hne_ne : (n : F) * e ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hn) he
    have hmem_dual : (n : F) * e * x.1 ∈
        FractionalIdeal.dual ℤ ℚ (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) (cuspBaseUnit he hn ac).ne_zero]
      intro y hy
      obtain ⟨y0, hy0⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (cuspBaseUnit_le_one he hn ac hy)
      let yJ : cuspBaseIntIdeal he hn ac :=
        ⟨y0, by change algebraMap (𝓞 F) F y0 ∈ (cuspBaseUnit he hn ac : FractionalIdeal (𝓞 F)⁰ F); rwa [hy0]⟩
      have h0 : (dualIntTrace (two_mul_dual_mem he hn ac x yJ) : ZMod 2) = 0 :=
        congrArg (fun f ↦ f (Submodule.Quotient.mk yJ)) hq
      obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h0
      refine ⟨k, ?_⟩
      have hq' := dualIntTrace_eq (two_mul_dual_mem he hn ac x yJ)
      rw [hk, show (2 : F) * ((n : F) * e * (yJ.1 : F) * x.1) =
          (2 : ℚ) • ((n : F) * e * x.1 * y) by
        rw [Algebra.smul_def, show (yJ.1 : F) = y from hy0]; simp; ring,
        map_smul, smul_eq_mul] at hq'
      have h2q : ((k : ℤ) : ℚ) = Algebra.trace ℚ F ((n : F) * e * x.1 * y) := by
        push_cast at hq'; linarith
      simpa [Algebra.traceForm_apply] using h2q
    rw [FractionalIdeal.dual_eq_mul_inv, mul_comm] at hmem_dual
    rw [mul_inv, FractionalIdeal.spanSingleton_inv, mul_assoc]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(n : F) * e * x.1, hmem_dual, by field_simp [hne_ne]⟩
  have hfin1 : Finite (CuspHalfDualQuot he hn ac) :=
    Nat.finite_of_card_ne_zero (by rw [card_half_fracIdeal_quot]; positivity)
  have hfinK : Finite (CuspBaseQuot he hn ac) :=
    Nat.finite_of_card_ne_zero (by rw [card_cuspBaseQuot_eq]; positivity)
  have hfin2 : Finite (CuspBaseQuot he hn ac →+ ZMod 2) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_addMonoidHom_zmod2_eq (cuspBaseQuot_add_self he hn ac), card_cuspBaseQuot_eq]; positivity)
  let _ : Fintype (CuspHalfDualQuot he hn ac) := Fintype.ofFinite _
  let _ : Fintype (CuspBaseQuot he hn ac →+ ZMod 2) := Fintype.ofFinite _
  have hcard : Fintype.card (CuspHalfDualQuot he hn ac) = Fintype.card (CuspBaseQuot he hn ac →+ ZMod 2) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      card_half_fracIdeal_quot, card_addMonoidHom_zmod2_eq (cuspBaseQuot_add_self he hn ac),
      card_cuspBaseQuot_eq]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩

end DualMap

end Lib.HilbertModularForms.Silliman.Rationality
