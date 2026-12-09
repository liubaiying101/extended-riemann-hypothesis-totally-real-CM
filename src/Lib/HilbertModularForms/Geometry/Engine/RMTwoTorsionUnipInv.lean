module

public import Lib.HilbertModularForms.Geometry.Engine.Compactification.AugmentedLevel.TwoTorsionAnalytic
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaDualLattice
import Lib.HilbertModularForms.Geometry.Engine.RMTrueAugCuspSeries
import Mathlib.Tactic.Lemma

/-!
# Translation Invariance of `rmTwoTorsionTheta4` and `rmAugE0` under `rmThetaUnipLat`

1. `rmTwoTorsionUnipPerm`: explicit permutation of `RMTwoTorsionIndex P` induced by
   translation `τ ↦ addReal b τ` for `b ∈ rmThetaBaseIdeal P e n r`.
2. `rmTwoTorsionTheta4_addReal_eq` and `rmAugE0_addReal_eq`: exact invariance of
   `rmAugE0 P e n r` under real translations by `b ∈ rmThetaUnipLat P e n r`.
-/

@[expose] public section

noncomputable section

open Complex NumberField Submodule
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
open Lib.HilbertModularForms.Geometry.RMModuli
open scoped Real nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Geometry.Engine

section TwoTorsionUnipInv

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
private lemma rmThetaBaseIdeal_mul_one_le_latIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r : ℕ) {b y : F} (hb : b ∈ rmThetaBaseIdeal P e n r)
    (hy : y ∈ (rmLatIdeal0 (F := F) : Submodule ℤ F)) :
    b * y ∈ (rmLatIdeal1 P : Submodule ℤ F) := by
  have hb_pol := rmThetaBaseIdeal_le_polCoord P e n r hb
  have hy1 : y ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := hy
  change b * y ∈
    (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F)
  have hmul := FractionalIdeal.mul_mem_mul hb_pol hy1
  rwa [mul_one] at hmul

omit [NumberField.IsTotallyReal F] in
theorem b_mul_out_mem_halfIdeal1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r)
    (q : rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) :
    b * (Quotient.out q : rmHalfIdeal0 F).1 ∈ rmHalfIdeal1 P := by
  have hmem : (Quotient.out q : rmHalfIdeal0 F).1 ∈ rmHalfIdeal0 F := (Quotient.out q).2
  change (Quotient.out q : rmHalfIdeal0 F).1 ∈
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ * (1 : FractionalIdeal (𝓞 F)⁰ F) at hmem
  have h2sp : FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F) ≠ 0 :=
    FractionalIdeal.spanSingleton_ne_zero_iff.mpr two_ne_zero
  have hmul := FractionalIdeal.mul_mem_mul
    (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ (2 : F)) hmem
  rw [← mul_assoc, mul_inv_cancel₀ h2sp, one_mul] at hmul
  have hb_pol := rmThetaBaseIdeal_le_polCoord P e n r hb
  have hprod : (2 : F) * (b * (Quotient.out q : rmHalfIdeal0 F).1) ∈
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [show (2 : F) * (b * (Quotient.out q : rmHalfIdeal0 F).1) =
      b * ((2 : F) * (Quotient.out q : rmHalfIdeal0 F).1) by ring]
    have := FractionalIdeal.mul_mem_mul hb_pol hmul
    rwa [mul_one] at this
  have h2inv : (2 : F)⁻¹ ∈ (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ := by
    rw [FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_spanSingleton]; exact ⟨1, by simp⟩
  change b * (Quotient.out q : rmHalfIdeal0 F).1 ∈
    (FractionalIdeal.spanSingleton (𝓞 F)⁰ (2 : F))⁻¹ *
      (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F)
  rw [show b * (Quotient.out q : rmHalfIdeal0 F).1 =
    (2 : F)⁻¹ * ((2 : F) * (b * (Quotient.out q : rmHalfIdeal0 F).1)) by field_simp]
  exact FractionalIdeal.mul_mem_mul h2inv hprod

def rmTwoTorsionShift1 (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r)
    (q : rmHalfIdeal0 F ⧸ (rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F)) :
    rmHalfIdeal1 P ⧸ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P) :=
  open Classical in
  if q = 0 then 0 else
    Submodule.Quotient.mk
      ⟨b * (Quotient.out q : rmHalfIdeal0 F).1, b_mul_out_mem_halfIdeal1 P e n r hb q⟩

/-- Permutation of `RMTwoTorsionIndex P` induced by translating `τ ↦ τ + b`
for `b ∈ rmThetaBaseIdeal`. -/
def rmTwoTorsionUnipPerm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r) :
    RMTwoTorsionIndex P ≃ RMTwoTorsionIndex P where
  toFun δ := (δ.1, δ.2 + rmTwoTorsionShift1 P e n r hb δ.1)
  invFun δ := (δ.1, δ.2 - rmTwoTorsionShift1 P e n r hb δ.1)
  left_inv δ := by ext <;> simp
  right_inv δ := by ext <;> simp

omit [NumberField.IsTotallyReal F] in
private lemma rmTwoTorsionUnipPerm_eq_zero_iff (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ)
    (e : F) (n r : ℕ) {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r)
    (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionUnipPerm P e n r hb δ = 0 ↔ δ = 0 := by
  constructor
  · intro h
    dsimp [rmTwoTorsionUnipPerm] at h
    have h1 : δ.1 = 0 := congrArg Prod.fst h
    have h2 : δ.2 + rmTwoTorsionShift1 P e n r hb δ.1 = 0 := congrArg Prod.snd h
    rw [h1] at h2
    have hs0 : rmTwoTorsionShift1 P e n r hb 0 = 0 := by simp [rmTwoTorsionShift1]
    rw [hs0, add_zero] at h2
    exact Prod.ext h1 h2
  · rintro rfl
    exact Prod.ext rfl (by simp [rmTwoTorsionUnipPerm, rmTwoTorsionShift1])

omit [NumberField.IsTotallyReal F] in
private lemma rmTwoTorsionLift0_unipPerm (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r) (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift0 P (rmTwoTorsionUnipPerm P e n r hb δ) = rmTwoTorsionLift0 P δ := by
  classical
  dsimp only [rmTwoTorsionLift0]
  rw [if_congr (rmTwoTorsionUnipPerm_eq_zero_iff P e n r hb δ) rfl rfl]
  rfl

omit [NumberField.IsTotallyReal F] in
private lemma rmTwoTorsionLift1_unipPerm_sub (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    {b : F} (hb : b ∈ rmThetaBaseIdeal P e n r) (δ : RMTwoTorsionIndex P) :
    rmTwoTorsionLift1 P (rmTwoTorsionUnipPerm P e n r hb δ) -
        (rmTwoTorsionLift1 P δ + b * rmTwoTorsionLift0 P δ) ∈
      (rmLatIdeal1 P : Submodule ℤ F) := by
  classical
  let δ' := rmTwoTorsionUnipPerm P e n r hb δ
  change rmTwoTorsionLift1 P δ' - (rmTwoTorsionLift1 P δ + b * rmTwoTorsionLift0 P δ) ∈
    (rmLatIdeal1 P : Submodule ℤ F)
  by_cases hδ : δ = 0
  · subst hδ
    have hδ'0 : δ' = 0 := (rmTwoTorsionUnipPerm_eq_zero_iff P e n r hb 0).mpr rfl
    rw [hδ'0]
    simp only [rmTwoTorsionLift0_zero, rmTwoTorsionLift1_zero, mul_zero, add_zero, sub_zero]
    exact Submodule.zero_mem _
  · have hδ' : δ' ≠ 0 := mt (rmTwoTorsionUnipPerm_eq_zero_iff P e n r hb δ).mp hδ
    by_cases h1 : δ.1 = 0
    · have hs0 : rmTwoTorsionShift1 P e n r hb δ.1 = 0 := by simp [rmTwoTorsionShift1, h1]
      have hδ'_eq : δ' = δ := Prod.ext rfl (by
        dsimp [δ', rmTwoTorsionUnipPerm]; rw [hs0, add_zero])
      rw [hδ'_eq]
      have hα_mem : rmTwoTorsionLift0 P δ ∈ (rmLatIdeal0 (F := F) : Submodule ℤ F) := by
        dsimp only [rmTwoTorsionLift0]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ]
        exact (Submodule.Quotient.mk_eq_zero
          ((rmLatIdeal0 (F := F)).submoduleOf (rmHalfIdeal0 F))).mp
          (show Submodule.Quotient.mk (Quotient.out δ.1) = 0 from (Quotient.out_eq δ.1).trans h1)
      rw [show rmTwoTorsionLift1 P δ - (rmTwoTorsionLift1 P δ + b * rmTwoTorsionLift0 P δ) =
        -(b * rmTwoTorsionLift0 P δ) by ring]
      exact Submodule.neg_mem _ (rmThetaBaseIdeal_mul_one_le_latIdeal1 P e n r hb hα_mem)
    · have hβ'_mem : rmTwoTorsionLift1 P δ' ∈ rmHalfIdeal1 P := by
        dsimp only [rmTwoTorsionLift1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ']
        exact (Quotient.out δ'.2).2
      have hβ_mem : rmTwoTorsionLift1 P δ ∈ rmHalfIdeal1 P := by
        dsimp only [rmTwoTorsionLift1]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hδ]
        exact (Quotient.out δ.2).2
      have hbα_mem : b * rmTwoTorsionLift0 P δ ∈ rmHalfIdeal1 P :=
        b_mul_lift0_mem_halfIdeal1 P e n r hb δ
      have hdiff_mem :
          rmTwoTorsionLift1 P δ' - (rmTwoTorsionLift1 P δ + b * rmTwoTorsionLift0 P δ) ∈
            rmHalfIdeal1 P := Submodule.sub_mem _ hβ'_mem (Submodule.add_mem _ hβ_mem hbα_mem)
      change (⟨rmTwoTorsionLift1 P δ' - (rmTwoTorsionLift1 P δ + b * rmTwoTorsionLift0 P δ),
        hdiff_mem⟩ : rmHalfIdeal1 P) ∈ (rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P)
      rw [← Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmHalfIdeal1 P))]
      change Submodule.Quotient.mk ((⟨rmTwoTorsionLift1 P δ', hβ'_mem⟩ : rmHalfIdeal1 P) -
        ((⟨rmTwoTorsionLift1 P δ, hβ_mem⟩ : rmHalfIdeal1 P) +
          (⟨b * rmTwoTorsionLift0 P δ, hbα_mem⟩ : rmHalfIdeal1 P))) = 0
      rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add]
      have hq_out (d : RMTwoTorsionIndex P) (hd : d ≠ 0)
          (hm : rmTwoTorsionLift1 P d ∈ rmHalfIdeal1 P) :
          Submodule.Quotient.mk (⟨rmTwoTorsionLift1 P d, hm⟩ : rmHalfIdeal1 P) = d.2 := by
        dsimp only [rmTwoTorsionLift1]
        rw [show (⟨if d = 0 then 0 else (Quotient.out d.2 : rmHalfIdeal1 P).1, hm⟩ :
            rmHalfIdeal1 P) = Quotient.out d.2 from
          Subtype.ext (ite_eq_right_iff.mpr fun h ↦ absurd h hd)]
        exact Quotient.out_eq d.2
      have hqshift : Submodule.Quotient.mk
          (⟨b * rmTwoTorsionLift0 P δ, hbα_mem⟩ : rmHalfIdeal1 P) =
          rmTwoTorsionShift1 P e n r hb δ.1 := by
        dsimp only [rmTwoTorsionShift1, rmTwoTorsionLift0]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1]
        congr 1; ext; simp [hδ]
      rw [hq_out δ' hδ' hβ'_mem, hq_out δ hδ hβ_mem, hqshift]
      exact sub_self (δ.2 + rmTwoTorsionShift1 P e n r hb δ.1)

omit [NumberField.IsTotallyReal F] in
private lemma trace_int_of_mul_polCoord {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {e : F}
    (he : e ∈ (P : FractionalIdeal (𝓞 F)⁰ F)) {l : F}
    (hl : l ∈ (rmLatIdeal1 P : Submodule ℤ F)) :
    ∃ k : ℤ, Algebra.trace ℚ F (e * l) = k := by
  have hl_p :
      l ∈ (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := hl
  rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal P] at hl_p
  have hprod : e * l ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hmul := FractionalIdeal.mul_mem_mul he hl_p
    rwa [← mul_assoc, mul_inv_cancel₀ (Units.ne_zero P), one_mul] at hmul
  obtain ⟨k, hk⟩ :=
    (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hprod 1 (by simp)
  exact ⟨k, by simpa [Algebra.traceForm_apply] using hk.symm⟩

/-- Exact transformation of `rmTwoTorsionTheta4` under real unipotent translation `addReal b τ`
for `b ∈ rmThetaUnipLat P e n r`. -/
theorem rmTwoTorsionTheta4_addReal_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    (δ : RMTwoTorsionIndex P) {b : F} (hb : b ∈ rmThetaUnipLat P e n r) :
    rmTwoTorsionTheta4 P e n r (addReal b τ) δ =
      rmTwoTorsionTheta4 P e n r τ (rmTwoTorsionUnipPerm P e n r hb.1 δ) := by
  let δ' := rmTwoTorsionUnipPerm P e n r hb.1 δ
  let α := rmTwoTorsionLift0 P δ
  let β := rmTwoTorsionLift1 P δ
  let β' := rmTwoTorsionLift1 P δ'
  have hα' : rmTwoTorsionLift0 P δ' = α := rmTwoTorsionLift0_unipPerm P e n r hb.1 δ
  let l₁ : F := β' - (β + b * α)
  have hl₁_mem : l₁ ∈ (rmLatIdeal1 P : Submodule ℤ F) :=
    rmTwoTorsionLift1_unipPerm_sub P e n r hb.1 δ
  obtain ⟨w₀, hw₀⟩ :=
    (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp (two_mul_rmTwoTorsionLift0_mem P δ)
  have hw₀F : (2 : F) * α = (w₀ : F) := hw₀.symm
  have htr_c (x : F) :
      (∑ w : InfinitePlace F, (realEmb w x : ℂ)) = (Algebra.trace ℚ F x : ℂ) := by
    rw [← Complex.ofReal_ratCast, ← sum_realEmb_eq_trace, Complex.ofReal_sum]
  let Φ₀ : ℂ := Real.pi * Complex.I * ∑ w : InfinitePlace F,
    ((n : ℝ) * realEmb w e : ℂ) *
      (-((r : ℂ) ^ 2 * (realEmb w α : ℂ) ^ 2 * (realEmb w b : ℂ)) -
        2 * (r : ℂ) ^ 2 * (realEmb w α : ℂ) * (realEmb w l₁ : ℂ))
  have hΦ₀_4 : Complex.exp Φ₀ ^ 4 = 1 := by
    obtain ⟨kb, hkb⟩ := hb.2 w₀
    obtain ⟨kl, hkl⟩ := trace_int_of_mul_polCoord he.1
      (Submodule.smul_mem _ ((n * r * r : ℕ) • w₀) hl₁_mem)
    have hsum1 : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((r : ℂ) ^ 2 * (realEmb w α : ℂ) ^ 2 * (realEmb w b : ℂ)) =
        ((r * r : ℕ) : ℂ) * (kb : ℂ) / 2 := by
      have heq1 : (∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((r : ℂ) ^ 2 * (realEmb w α : ℂ) ^ 2 * (realEmb w b : ℂ))) * 4 =
          ((r * r : ℕ) : ℂ) *
            ∑ w : InfinitePlace F, (realEmb w (b * (n : F) * e * (w₀ : F) ^ 2) : ℂ) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hw2 : (2 : ℂ) * (realEmb w α : ℂ) = (realEmb w (w₀ : F) : ℂ) := by
          have := congrArg (fun x : F ↦ (realEmb w x : ℂ)) hw₀F
          simpa only [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
        have hsq : (4 : ℂ) * (realEmb w α : ℂ) ^ 2 = (realEmb w (w₀ : F) : ℂ) ^ 2 := by
          linear_combination ((2 : ℂ) * realEmb w α + realEmb w (w₀ : F)) * hw2
        simp only [map_mul, map_pow, map_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_natCast]
        push_cast
        linear_combination ((n : ℂ) * realEmb w e * realEmb w b * (r : ℂ) ^ 2) * hsq
      rw [htr_c, hkb] at heq1
      have : (∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((r : ℂ) ^ 2 * (realEmb w α : ℂ) ^ 2 * (realEmb w b : ℂ))) * 4 =
          (((r * r : ℕ) : ℂ) * (kb : ℂ) / 2) * 4 := by
        rw [heq1]; push_cast; ring
      exact mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) this
    have hsum2 : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        (2 * (r : ℂ) ^ 2 * (realEmb w α : ℂ) * (realEmb w l₁ : ℂ)) =
        (kl : ℂ) := by
      have heq2 : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            (2 * (r : ℂ) ^ 2 * (realEmb w α : ℂ) * (realEmb w l₁ : ℂ)) =
          ∑ w : InfinitePlace F,
            (realEmb w (e * ((((n * r * r : ℕ) • w₀ : 𝓞 F) : F) * l₁)) : ℂ) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hw2 : (2 : ℂ) * (realEmb w α : ℂ) = (realEmb w (w₀ : F) : ℂ) := by
          have := congrArg (fun x : F ↦ (realEmb w x : ℂ)) hw₀F
          simpa only [map_mul, map_ofNat, Complex.ofReal_mul, Complex.ofReal_ofNat] using this
        simp only [nsmul_eq_mul, map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
        push_cast
        linear_combination ((n : ℂ) * realEmb w e * (r : ℂ) ^ 2 * realEmb w l₁) * hw2
      rw [heq2, htr_c]
      have hkl' : e * ((((n * r * r : ℕ) • w₀ : 𝓞 F) : F) * l₁) =
          e * (((n * r * r : ℕ) • w₀ : 𝓞 F) • l₁) := by
        rw [← Algebra.smul_def]
      rw [hkl', hkl]; push_cast; rfl
    have h4 : (4 : ℕ) * Φ₀ =
        (-(((r * r : ℕ) : ℤ) * kb) - 2 * kl : ℤ) * (2 * Real.pi * Complex.I) := by
      dsimp only [Φ₀]
      simp only [mul_sub, Finset.sum_sub_distrib, mul_neg, Finset.sum_neg_distrib]
      rw [hsum1, hsum2]; push_cast; ring
    rw [← Complex.exp_natCast_mul, h4, Complex.exp_int_mul_two_pi_mul_I]
  have hterm (m : 𝓞 F) :
      Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 *
              ((addReal b τ w : UpperHalfPlane) : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ)))) =
      Complex.exp Φ₀ * Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
        ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β' : ℂ)))) := by
    obtain ⟨km, hkm⟩ := hb.2 m
    obtain ⟨klm, hklm⟩ := trace_int_of_mul_polCoord he.1
      (Submodule.smul_mem _ ((n * r : ℕ) • m) hl₁_mem)
    have hkm_c : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        (realEmb w (m : F) : ℂ) ^ 2 * (realEmb w b : ℂ) = 2 * (km : ℂ) := by
      have hsum : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          (realEmb w (m : F) : ℂ) ^ 2 * (realEmb w b : ℂ) =
          ∑ w : InfinitePlace F, (realEmb w (b * (n : F) * e * (m : F) ^ 2) : ℂ) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        simp only [map_mul, map_pow, map_natCast, Complex.ofReal_mul, Complex.ofReal_pow,
          Complex.ofReal_natCast]; ring
      rw [hsum, htr_c, hkm]; push_cast; ring
    have hklm_c : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
        ((r : ℂ) * (realEmb w (m : F) : ℂ) * (realEmb w l₁ : ℂ)) = (klm : ℂ) := by
      have hsum : ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((r : ℂ) * (realEmb w (m : F) : ℂ) * (realEmb w l₁ : ℂ)) =
          ∑ w : InfinitePlace F, (realEmb w (e * (((n * r : ℕ) • m : 𝓞 F) • l₁)) : ℂ) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Algebra.smul_def, nsmul_eq_mul]
        simp only [map_mul, map_natCast, Complex.ofReal_mul, Complex.ofReal_natCast]
        push_cast; ring
      rw [hsum, htr_c, hklm]; push_cast; rfl
    have hl₁_w (w : InfinitePlace F) : (realEmb w l₁ : ℂ) =
        (realEmb w β' : ℂ) - ((realEmb w β : ℂ) + (realEmb w b : ℂ) * (realEmb w α : ℂ)) := by
      simp only [l₁, map_sub, map_add, map_mul, Complex.ofReal_sub, Complex.ofReal_add,
        Complex.ofReal_mul]
    have hdiff :
        Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 *
              ((addReal b τ w : UpperHalfPlane) : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ))) -
        (Φ₀ + Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β' : ℂ)))) =
        ((km - klm : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have halg :
          Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 *
                ((addReal b τ w : UpperHalfPlane) : ℂ) +
              2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ))) -
          (Φ₀ + Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β' : ℂ)))) =
          Real.pi * Complex.I * (∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            (realEmb w (m : F) : ℂ) ^ 2 * (realEmb w b : ℂ)) -
          2 * Real.pi * Complex.I * (∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
            ((r : ℂ) * (realEmb w (m : F) : ℂ) * (realEmb w l₁ : ℂ))) := by
        dsimp only [Φ₀]
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have haddw : ((addReal b τ w : UpperHalfPlane) : ℂ) = (realEmb w b : ℂ) + (τ w : ℂ) := by
          change ((realEmb w b +ᵥ τ w : UpperHalfPlane) : ℂ) = _; rw [UpperHalfPlane.coe_vadd]
        rw [haddw, hl₁_w w]
        simp only [map_add, map_mul, map_natCast, Complex.ofReal_add, Complex.ofReal_mul,
          Complex.ofReal_natCast]; ring
      rw [halg, hkm_c, hklm_c]; push_cast; ring
    have hexp_eq :
        Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F, ((n : ℝ) * realEmb w e : ℂ) *
          ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 *
              ((addReal b τ w : UpperHalfPlane) : ℂ) +
            2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β : ℂ)))) =
        Complex.exp (Φ₀ + Real.pi * Complex.I * ∑ w : InfinitePlace F,
          ((n : ℝ) * realEmb w e : ℂ) *
            ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) +
              2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) *
                ((r : ℂ) * (realEmb w β' : ℂ)))) := by
      rw [← sub_eq_zero]
      have := congrArg Complex.exp hdiff
      rw [Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,
        div_eq_one_iff_eq (Complex.exp_ne_zero _)] at this
      exact sub_eq_zero.mpr this
    rw [hexp_eq, Complex.exp_add]
  rw [rmTwoTorsionTheta4_eq_fourier P he hn hr (addReal b τ) δ,
    rmTwoTorsionTheta4_eq_fourier P he hn hr τ δ']
  change (∑' m : 𝓞 F, _) ^ 4 = (∑' m : 𝓞 F, _) ^ 4
  have hsum' : Summable fun m : 𝓞 F ↦ Complex.exp (Real.pi * Complex.I * ∑ w : InfinitePlace F,
      ((n : ℝ) * realEmb w e : ℂ) *
        ((realEmb w ((m : F) + (r : F) * α) : ℂ) ^ 2 * (τ w : ℂ) +
          2 * (realEmb w ((m : F) + (r : F) * α) : ℂ) * ((r : ℂ) * (realEmb w β' : ℂ)))) := by
    have hs := summable_rmThetaTerm he.2.1 hn.pos.ne' τ ((r : F) * α)
      ((r : ℂ) • rmPeriodMap τ ![0, β'])
    refine hs.congr fun m ↦ ?_
    simp [rmThetaTerm, rmPeriodMap, β']
  simp_rw [hα']
  rw [tsum_congr hterm, hsum'.tsum_mul_left, mul_pow, hΦ₀_4, one_mul]

/-- Exact invariance of `rmAugE0` under real unipotent translation `addReal b τ`
for `b ∈ rmThetaUnipLat`. -/
theorem rmAugE0_addReal_eq (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) (τ : HilbertHalfSpace F)
    {b : F} (hb : b ∈ rmThetaUnipLat P e n r) :
    rmAugE0 P e n r (addReal b τ) = rmAugE0 P e n r τ := by
  classical
  let := @Fintype.ofFinite _ (finite_rmTwoTorsionIndex P)
  rw [rmAugE0_eq_coeff_prod, rmAugE0_eq_coeff_prod]
  congr 1
  rw [← Fintype.prod_equiv (rmTwoTorsionUnipPerm P e n r hb.1)
    (fun δ ↦ (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4 P e n r (addReal b τ) δ)))
    (fun δ' ↦ (Polynomial.X - Polynomial.C (rmTwoTorsionTheta4 P e n r τ δ')))]
  intro δ
  rw [rmTwoTorsionTheta4_addReal_eq P he hn hr τ δ hb]

end TwoTorsionUnipInv

end Lib.HilbertModularForms.Geometry.Engine
