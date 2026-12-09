module

public import Lib.HilbertModularForms.Silliman.Rationality.AugCuspDualMap
import Lib.HilbertModularForms.Geometry.Engine.RMLatticePoisson
import Mathlib.Tactic.Lemma

/-!
# Surjectivity of `cuspLinChar` and Fiber Cardinality `2^[F:ℚ]`

Constructs `cuspLinChar := quotMToDual ∘ halfToQuotM : RMTwoTorsionIndex P →+ (K →+ ZMod 2)`,
proves `halfToQuotM_surjective`, and deduces `card_cuspLinChar_fiber_eq`: every fiber
`{δ₂ | cuspLinChar δ₂ = ψ}` has cardinality `2^[F:ℚ]`.
-/

@[expose] public section

noncomputable section

open Complex Finset Module NumberField NumberField.InfinitePlace Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField Real

namespace Lib.HilbertModularForms.Silliman.Rationality

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

section Duality

lemma halfToQuotM_mem0 {p0 : ℕ} {e : F} {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F) (α : rmHalfIdeal0 F) :
    (r : F) * α.1 * ac ∈ CuspHalfDual (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hα : α.1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (1 : FractionalIdeal (𝓞 F)⁰ F) := α.2
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hα
  obtain ⟨u, hu, hu_eq⟩ := hα
  have hru : (r : F) * u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hs := ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r : 𝓞 F) hu
    simpa [Algebra.smul_def, map_natCast] using FractionalIdeal.mem_coeToSubmodule.mp hs
  have hac : (r : F) * u * ac ∈ (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) :=
    (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ ac ≤
      (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F))
      (by simpa [mul_one] using FractionalIdeal.mem_singleton_mul.mpr ⟨(r : F) * u, hru, mul_comm _ _⟩)
  exact FractionalIdeal.mem_coeToSubmodule.mpr <| by
    rw [FractionalIdeal.spanSingleton_inv]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(r : F) * u * ac, hac, by rw [hu_eq]; ring⟩

lemma halfToQuotM_mem1 {p0 : ℕ} {e : F} {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F) (β : rmHalfIdeal1 P) :
    (r : F) * β.1 ∈ CuspHalfDual (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  have hβ : β.1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := β.2
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hβ
  obtain ⟨v, hv, hv_eq⟩ := hβ
  rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
    inv_one, mul_one] at hv
  have hve : e * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hm := FractionalIdeal.mul_mem_mul he.1 hv
    rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
  have hvM : (r : F) * v ∈ (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) := by
    refine (le_sup_left : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F)) ?_
    rw [FractionalIdeal.spanSingleton_inv]
    have hrv : ((r * n : ℕ) : 𝓞 F) • (e * v) ∈
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
      FractionalIdeal.mem_coeToSubmodule.mp <|
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hve
    refine FractionalIdeal.mem_singleton_mul.mpr ⟨((r * n : ℕ) : 𝓞 F) • (e * v), hrv, ?_⟩
    rw [Algebra.smul_def, map_natCast]; push_cast; field_simp [he0, Nat.cast_ne_zero.mpr hn.pos.ne']
  exact FractionalIdeal.mem_coeToSubmodule.mpr <| by
    rw [FractionalIdeal.spanSingleton_inv]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(r : F) * v, hvM, by rw [hv_eq]; ring⟩

/-- Surjective homomorphism `RMTwoTorsionIndex P →+ Q_M`, `(α, β) ↦ (r α ac + r β) mod M`. -/
def halfToQuotM (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (n r : ℕ) (hn : Odd n) (ac : F) :
    RMTwoTorsionIndex P →+ CuspHalfDualQuot (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac :=
  let he0 := ne_zero_of_isTotallyPositive he.2.1
  let f0 : (rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) →+
      CuspHalfDualQuot he0 hn.pos.ne' ac :=
    QuotientAddGroup.lift ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)).toAddSubgroup
      { toFun := fun α ↦ Submodule.Quotient.mk ⟨(r : F) * α.1 * ac, halfToQuotM_mem0 he hn ac α⟩
        map_zero' := (Submodule.Quotient.mk_eq_zero _).mpr (by simp [Submodule.submoduleOf])
        map_add' := fun a b ↦ by
          rw [← Submodule.Quotient.mk_add]; congr 1; ext; simp [Submodule.coe_add]; ring }
      fun α hα ↦ by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        have hrα : (r : F) * α.1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hs := ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem (r : 𝓞 F) hα
          simpa [Algebra.smul_def, map_natCast] using FractionalIdeal.mem_coeToSubmodule.mp hs
        exact (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ ac ≤
          (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F))
          (by simpa [mul_one] using FractionalIdeal.mem_singleton_mul.mpr ⟨(r : F) * α.1, hrα, mul_comm _ _⟩)
  let f1 : (rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)) →+
      CuspHalfDualQuot he0 hn.pos.ne' ac :=
    QuotientAddGroup.lift ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)).toAddSubgroup
      { toFun := fun β ↦ Submodule.Quotient.mk ⟨(r : F) * β.1, halfToQuotM_mem1 he hn ac β⟩
        map_zero' := (Submodule.Quotient.mk_eq_zero _).mpr (by simp [Submodule.submoduleOf])
        map_add' := fun a b ↦ by
          rw [← Submodule.Quotient.mk_add]; congr 1; ext; simp [Submodule.coe_add]; ring }
      fun β hβ ↦ by
        change Submodule.Quotient.mk _ = 0
        rw [Submodule.Quotient.mk_eq_zero]
        change (r : F) * β.1 ∈ (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F)
        have hv : β.1 ∈ (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hb : β.1 ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := hβ
          rwa [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
            inv_one, mul_one] at hb
        have hve : e * β.1 ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
          have hm := FractionalIdeal.mul_mem_mul he.1 hv
          rwa [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm
        refine (le_sup_left : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
          (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F)) ?_
        rw [FractionalIdeal.spanSingleton_inv]
        have hrv : ((r * n : ℕ) : 𝓞 F) • (e * β.1) ∈
            FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
          FractionalIdeal.mem_coeToSubmodule.mp <|
            (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ hve
        refine FractionalIdeal.mem_singleton_mul.mpr ⟨((r * n : ℕ) : 𝓞 F) • (e * β.1), hrv, ?_⟩
        rw [Algebra.smul_def, map_natCast]; push_cast; field_simp [he0, Nat.cast_ne_zero.mpr hn.pos.ne']
  f0.comp (AddMonoidHom.fst _ _) + f1.comp (AddMonoidHom.snd _ _)

lemma halfToQuotM_apply_mk (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F)
    (α : rmHalfIdeal0 F) (β : rmHalfIdeal1 P) :
    halfToQuotM P he n r hn ac (Submodule.Quotient.mk α, Submodule.Quotient.mk β) =
      Submodule.Quotient.mk
        (⟨(r : F) * α.1 * ac, halfToQuotM_mem0 he hn ac α⟩ +
          ⟨(r : F) * β.1, halfToQuotM_mem1 he hn ac β⟩) := rfl

lemma halfToQuotM_surjective (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (ac : F) :
    Function.Surjective (halfToQuotM P he n r hn ac) := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  intro q; induction q using Submodule.Quotient.induction_on with | _ x =>
  have hx : x.1 ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) :=
    FractionalIdeal.mem_coeToSubmodule.mp x.2
  rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx
  obtain ⟨m, hm, hm_eq⟩ := hx
  have hm_sup : m ∈ ((((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
        Submodule (𝓞 F) F) ⊔
      ((FractionalIdeal.spanSingleton (𝓞 F)⁰ ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F)) := hm
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp hm_sup
  have hz' : z ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ ac * (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [mul_one]; exact FractionalIdeal.mem_coeToSubmodule.mp hz
  obtain ⟨uF, huF, huF_eq⟩ := FractionalIdeal.mem_singleton_mul.mp hz'
  obtain ⟨u, hu_cast⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp huF
  have hu_eq : (u : 𝓞 F) • ac = z := by
    rw [Algebra.smul_def, hu_cast, mul_comm, ← huF_eq]
  have hα : (2 : F)⁻¹ * (u : F) ∈ rmHalfIdeal0 F := by
    rw [rmHalfIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(u : F), (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨u, rfl⟩, rfl⟩
  let N_odd : ℕ := n * polDegree P e
  have hN_odd : Odd (r * N_odd) := hr.mul (hn.mul (odd_polDegree_of_isOddPolChoice he))
  have hNy : (N_odd : F) * y ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal, FractionalIdeal.dual_eq_mul_inv,
      inv_one, mul_one]
    have hy' : y ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := FractionalIdeal.mem_coeToSubmodule.mp hy
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hy'
    obtain ⟨d₁, hd₁, hd₁_eq⟩ := hy'
    have hpol : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((polDegree P e : F) * e⁻¹) ≤
        (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
      have hle := mul_le_mul_of_nonneg_right (polDegree_mul_inv_e_P_le P he)
        (FractionalIdeal.zero_le (P : FractionalIdeal (𝓞 F)⁰ F)⁻¹)
      rwa [mul_assoc, mul_inv_cancel₀ P.ne_zero, mul_one, one_mul] at hle
    have hmem := FractionalIdeal.mul_mem_mul (hpol (FractionalIdeal.mem_spanSingleton_self _ _)) hd₁
    convert hmem using 1
    rw [hd₁_eq]; dsimp only [N_odd]; push_cast; field_simp [he0, Nat.cast_ne_zero.mpr hn.pos.ne']
  have hβ : (2 : F)⁻¹ * ((N_odd : F) * y) ∈ rmHalfIdeal1 P := by
    rw [rmHalfIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv]
    exact FractionalIdeal.mem_singleton_mul.mpr ⟨(N_odd : F) * y, hNy, rfl⟩
  refine ⟨(Submodule.Quotient.mk ⟨(2 : F)⁻¹ * (u : F), hα⟩,
    Submodule.Quotient.mk ⟨(2 : F)⁻¹ * ((N_odd : F) * y), hβ⟩), ?_⟩
  rw [halfToQuotM_apply_mk, Submodule.Quotient.eq]
  change (r : F) * ((2 : F)⁻¹ * (u : F)) * ac + (r : F) * ((2 : F)⁻¹ * ((N_odd : F) * y)) - x.1 ∈
    (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F)
  obtain ⟨k₁, hk₁⟩ := hr; obtain ⟨k₂, hk₂⟩ := hN_odd
  have hdiff : (r : F) * ((2 : F)⁻¹ * (u : F)) * ac + (r : F) * ((2 : F)⁻¹ * ((N_odd : F) * y)) - x.1 =
      (k₁ : F) * z + (k₂ : F) * y := by
    have h1 : (r : F) = 2 * (k₁ : F) + 1 := by exact_mod_cast hk₁
    have h2 : (r : F) * (N_odd : F) = 2 * (k₂ : F) + 1 := by exact_mod_cast hk₂
    rw [hm_eq, ← hyz, ← hu_eq, Algebra.smul_def]
    calc (r : F) * ((2 : F)⁻¹ * (u : F)) * ac + (r : F) * ((2 : F)⁻¹ * ((N_odd : F) * y)) -
            2⁻¹ * (y + (u : F) * ac)
        = 2⁻¹ * ((r : F) - 1) * ((u : F) * ac) + 2⁻¹ * ((r : F) * (N_odd : F) - 1) * y := by ring
      _ = (k₁ : F) * ((u : F) * ac) + (k₂ : F) * y := by rw [h2, h1]; ring
  rw [hdiff]
  have hkz : (k₁ : F) * z ∈ (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) := by
    have hs := (FractionalIdeal.spanSingleton (𝓞 F)⁰ ac : Submodule (𝓞 F) F).smul_mem (k₁ : 𝓞 F) hz
    exact (le_sup_right : FractionalIdeal.spanSingleton (𝓞 F)⁰ ac ≤
      (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F))
      (by simpa [Algebra.smul_def, map_natCast] using FractionalIdeal.mem_coeToSubmodule.mp hs)
  have hky : (k₂ : F) * y ∈ (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) := by
    have hs := (((FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) : FractionalIdeal (𝓞 F)⁰ F) :
      Submodule (𝓞 F) F).smul_mem (k₂ : 𝓞 F) hy
    exact (le_sup_left : (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((n : F) * e))⁻¹ *
        FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) ≤
      (cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F))
      (by simpa [Algebra.smul_def, map_natCast] using FractionalIdeal.mem_coeToSubmodule.mp hs)
  exact FractionalIdeal.mem_coeToSubmodule.mp <|
    ((cuspDualUnit he0 hn.pos.ne' ac : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem hkz hky

/-- Linear character homomorphism `RMTwoTorsionIndex P →+ (K →+ ZMod 2)`. -/
def cuspLinChar (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    (n r : ℕ) (hn : Odd n) (ac : F) :
    RMTwoTorsionIndex P →+ (CuspBaseQuot (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac →+ ZMod 2) :=
  (quotMToDual (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac).comp (halfToQuotM P he n r hn ac)

lemma cuspLinChar_apply_mk (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (ac : F)
    (δ₂ : RMTwoTorsionIndex P) (h : cuspBaseIntIdeal (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac) :
    cuspLinChar P he n r hn ac δ₂ (Submodule.Quotient.mk h) =
      (dualIntTrace (cusp_lin_mem_dual (r := r) he hn.pos.ne' ac δ₂ h) : ZMod 2) := by
  have hα : rmTwoTorsionLift0 P δ₂ ∈ rmHalfIdeal0 F := by
    dsimp only [rmTwoTorsionLift0]; split_ifs
    · exact zero_mem _
    · exact (Quotient.out δ₂.1 : rmHalfIdeal0 F).2
  have hβ : rmTwoTorsionLift1 P δ₂ ∈ rmHalfIdeal1 P := by
    dsimp only [rmTwoTorsionLift1]; split_ifs
    · exact zero_mem _
    · exact (Quotient.out δ₂.2 : rmHalfIdeal1 P).2
  have hq1 : (Submodule.Quotient.mk ⟨rmTwoTorsionLift0 P δ₂, hα⟩ :
      rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) = δ₂.1 := by
    dsimp only [rmTwoTorsionLift0]; split_ifs with h0
    · subst h0; exact (Submodule.Quotient.mk_eq_zero _).mpr (zero_mem _)
    · exact Quotient.out_eq δ₂.1
  have hq2 : (Submodule.Quotient.mk ⟨rmTwoTorsionLift1 P δ₂, hβ⟩ :
      rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)) = δ₂.2 := by
    dsimp only [rmTwoTorsionLift1]; split_ifs with h0
    · subst h0; exact (Submodule.Quotient.mk_eq_zero _).mpr (zero_mem _)
    · exact Quotient.out_eq δ₂.2
  have hpair : δ₂ = (Submodule.Quotient.mk ⟨rmTwoTorsionLift0 P δ₂, hα⟩,
      Submodule.Quotient.mk ⟨rmTwoTorsionLift1 P δ₂, hβ⟩) := Prod.ext hq1.symm hq2.symm
  nth_rw 1 [hpair]
  rw [cuspLinChar, AddMonoidHom.comp_apply, halfToQuotM_apply_mk, quotMToDual_apply_mk]

/-- **Exact fiber cardinality (`2^[F:ℚ]`):** for EVERY `ψ : K →+ ZMod 2`,
`Nat.card {δ₂ : RMTwoTorsionIndex P // cuspLinChar δ₂ = ψ} = 2^[F:ℚ]`. -/
theorem card_cuspLinChar_fiber_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (ac : F)
    (ψ : CuspBaseQuot (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' ac →+ ZMod 2) :
    Nat.card {δ₂ : RMTwoTorsionIndex P // cuspLinChar P he n r hn ac δ₂ = ψ} =
      2 ^ Module.finrank ℚ F := by
  have he0 := ne_zero_of_isTotallyPositive he.2.1
  let Φ := cuspLinChar P he n r hn ac
  have hsurj : Function.Surjective Φ :=
    (quotMToDual_bijective he0 hn.pos.ne' ac).2.comp (halfToQuotM_surjective P he hn hr ac)
  obtain ⟨δ₀, hδ₀⟩ := hsurj ψ
  have hfiber : Nat.card {δ₂ : RMTwoTorsionIndex P // Φ δ₂ = ψ} = Nat.card Φ.ker :=
    Nat.card_congr
      { toFun := fun ⟨δ₂, h⟩ ↦ ⟨δ₂ - δ₀, by simp [AddMonoidHom.mem_ker, h, hδ₀]⟩
        invFun := fun ⟨k, hk⟩ ↦ ⟨k + δ₀, by simp [AddMonoidHom.mem_ker.mp hk, hδ₀]⟩
        left_inv := fun ⟨δ₂, _⟩ ↦ Subtype.ext (sub_add_cancel δ₂ δ₀)
        right_inv := fun ⟨k, _⟩ ↦ Subtype.ext (add_sub_cancel_right k δ₀) }
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P
  have hcard_mul : Nat.card (CuspBaseQuot he0 hn.pos.ne' ac →+ ZMod 2) * Nat.card Φ.ker =
      Nat.card (RMTwoTorsionIndex P) := by
    have hbij := Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective Φ hsurj).toEquiv
    rw [← hbij, mul_comm]; exact AddSubgroup.card_mul_index Φ.ker
  have : Finite (CuspBaseQuot he0 hn.pos.ne' ac) :=
    Nat.finite_of_card_ne_zero (by rw [card_cuspBaseQuot_eq]; positivity)
  have hcard_cod : Nat.card (CuspBaseQuot he0 hn.pos.ne' ac →+ ZMod 2) = 2 ^ Module.finrank ℚ F := by
    rw [card_addMonoidHom_zmod2_eq (cuspBaseQuot_add_self he0 hn.pos.ne' ac), card_cuspBaseQuot_eq]
  have h2pow : 2 ^ (2 * Module.finrank ℚ F) = 2 ^ Module.finrank ℚ F * 2 ^ Module.finrank ℚ F := by
    rw [two_mul, pow_add]
  rw [hcard_cod, card_rmTwoTorsionIndex P, h2pow] at hcard_mul
  rw [hfiber]
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hcard_mul

end Duality

end Lib.HilbertModularForms.Silliman.Rationality
