module

public import Lib.HilbertModularForms.Analytic.Forms
public import Lib.HilbertModularForms.Geometry.Engine.RMConcreteCyclotomicModelInst
public import Lib.HilbertModularForms.Geometry.Engine.RMTateAugCuspSeries
public import Lib.HilbertModularForms.Geometry.Engine.RMTateLevelQSeries
import Lib.Adelic.Adeles.Basic
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.Coherent.Basic
import TauCeti.RingTheory.Henselian.Basic

/-!
# Cyclotomic `galL` Shimura Reciprocity on `Y_{full}` and `diag(1, u)` Action on `K₁(𝔫)`

Formalizes the Shimura reciprocity action on `Y_{full}` together with the adelic action of
`diag(1, u)` on `K₁(𝔫)`:
1. **Adelic `K₁(𝔫)` diagonal action (`AdelicK1Trap`):** `diag(1, u)` normalizes `K1 𝔫`, lies in `K1 𝔫` iff
   `u ≡ 1 mod 𝔫`, and acts on `ModularForms k (K1 𝔫)` as `rightTranslate (scalarGL u)` (a
   nontrivial diamond operator when `u ≢ 1 mod 𝔫`), commuting with `diamond 𝔫 𝔞`.
2. **Full-level `Y_{full}` cyclotomic twist (`FullLevelN3Reciprocity`):** on `RMLevelClosure`
   over `CycAway m N = ℤ[1/N, ζ_m]`, `galAwayEquiv N σ` acts on `rmLevelThetaNullQSeries` and
   `rmAugNullRatioQSeries` by `ζ ↦ ζ ^ c`, matching `(u₀, u₁) ↦ (u₀, c • u₁)` (exponent `+1`)
   on `RMLevelIndex` and fixing the `p = 2` augmented coordinate `rmAugE0QSeries`.
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Submodule
  TauCeti.GlobalNumberFields
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
open scoped Classical Matrix nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality

/-! ### 1. Adelic `K₁(𝔫)` `diag(1, u)` diamond action -/

section AdelicK1Trap

variable {F : Type*} [Field F] [NumberField F]

/-- `diagGL 1 u` lies in `K1 𝔫` iff `u ∈ Ô_Fˣ` and `u - 1 ∈ 𝔫 Ô_F`. -/
theorem diagGL_one_mem_K1_iff (𝔫 : (Ideal (𝓞 F))⁰) (u : 𝔸ᶠ[𝓞 F, F]ˣ) :
    diagGL (F := F) 1 u ∈ K1 𝔫 ↔
      ∃ hu : u ∈ integralUnits (𝓞 F) F,
        (⟨(u : 𝔸ᶠ[𝓞 F, F]), (mem_integralUnits_iff_val_mem_and_inv_mem.mp hu).1⟩ - 1 :
          integralAdeles (𝓞 F) F) ∈ completedIdeal F 𝔫.1 := by
  have hinv_diag : (diagGL (F := F) 1 u)⁻¹ = diagGL (F := F) 1 u⁻¹ := by
    apply inv_eq_of_mul_eq_one_left
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [diagGL, Matrix.mul_apply, Fin.sum_univ_two]
  rw [K1, mem_level1_iff]
  constructor
  · rintro ⟨hg, hginv, _, hd⟩
    have hu_mem : (u : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      simpa [diagGL] using hg 1 1
    have hu_inv : ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) ∈ integralAdeles (𝓞 F) F := by
      have h11 : ((↑(diagGL (F := F) 1 u)⁻¹ : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1) =
          ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]) := by
        rw [hinv_diag]; simp [diagGL]
      rw [← h11]; exact hginv 1 1
    refine ⟨mem_integralUnits_iff_val_mem_and_inv_mem.mpr ⟨hu_mem, hu_inv⟩, ?_⟩
    convert hd using 1
    exact Subtype.ext (by ext v; simp [diagGL])
  · rintro ⟨hu, hcong⟩
    obtain ⟨hu_mem, hu_inv⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [diagGL, one_mem, zero_mem, hu_mem]
    · rw [hinv_diag]
      fin_cases i <;> fin_cases j <;> simp [diagGL, one_mem, zero_mem, hu_inv]
    · convert Submodule.zero_mem (completedIdeal F 𝔫.1) using 1
      ext v; simp [diagGL]
    · convert hcong using 1
      exact Subtype.ext (by ext v; simp [diagGL])

/-- Any diagonal matrix `diag(1, u)` with `u ∈ Ô_Fˣ` normalizes `K1 𝔫`. -/
theorem diagGL_one_conj_mem_K1 (𝔫 : (Ideal (𝓞 F))⁰)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    {g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]} (hg : g ∈ K1 𝔫) :
    diagGL (F := F) 1 u * g * (diagGL (F := F) 1 u)⁻¹ ∈ K1 𝔫 := by
  rw [K1, mem_level1_iff] at hg ⊢
  obtain ⟨hg_int, hg_inv_int, hc, hd⟩ := hg
  obtain ⟨hu_mem, hu_inv⟩ := mem_integralUnits_iff_val_mem_and_inv_mem.mp hu
  have hentry (k : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
      ((diagGL (F := F) 1 u * k * (diagGL (F := F) 1 u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) =
      !![(k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 0,
          (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 0 1 * ((u⁻¹ : 𝔸ᶠ[𝓞 F, F]ˣ) : 𝔸ᶠ[𝓞 F, F]);
         (u : 𝔸ᶠ[𝓞 F, F]) * (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0,
          (k : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1] := by
    ext i j
    have hD : diagGL (F := F) 1 u * k * (diagGL (F := F) 1 u)⁻¹ =
        TauCeti.diagGL ![1, u] * k * (TauCeti.diagGL ![1, u])⁻¹ := rfl
    fin_cases i <;> fin_cases j
    · rw [hD, TauCeti.diagGL_mul_mul_inv_apply_self]; rfl
    · rw [hD, TauCeti.diagGL_mul_mul_inv_apply]; simp
    · rw [hD, TauCeti.diagGL_mul_mul_inv_apply]; simp
    · rw [hD, TauCeti.diagGL_mul_mul_inv_apply_self]; rfl
  have hconj_inv : (diagGL (F := F) 1 u * g * (diagGL (F := F) 1 u)⁻¹)⁻¹ =
      diagGL (F := F) 1 u * g⁻¹ * (diagGL (F := F) 1 u)⁻¹ := by group
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, ?_, ?_⟩
  · rw [hentry g]
    fin_cases i <;> fin_cases j
    · exact hg_int 0 0
    · exact mul_mem (hg_int 0 1) hu_inv
    · exact mul_mem hu_mem (hg_int 1 0)
    · exact hg_int 1 1
  · rw [hconj_inv, hentry g⁻¹]
    fin_cases i <;> fin_cases j
    · exact hg_inv_int 0 0
    · exact mul_mem (hg_inv_int 0 1) hu_inv
    · exact mul_mem hu_mem (hg_inv_int 1 0)
    · exact hg_inv_int 1 1
  · have h10 : ((diagGL (F := F) 1 u * g * (diagGL (F := F) 1 u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 =
        (u : 𝔸ᶠ[𝓞 F, F]) * (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0 := by
      rw [hentry g]; rfl
    have hc' : (⟨(u : 𝔸ᶠ[𝓞 F, F]), hu_mem⟩ : integralAdeles (𝓞 F) F) *
        ⟨(g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 0, hg_int 1 0⟩ ∈ completedIdeal F 𝔫.1 :=
      (completedIdeal F 𝔫.1).mul_mem_left _ hc
    convert hc' using 1
    exact Subtype.ext h10
  · have h11 : ((diagGL (F := F) 1 u * g * (diagGL (F := F) 1 u)⁻¹ : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) :
        Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 =
        (g : Matrix (Fin 2) (Fin 2) 𝔸ᶠ[𝓞 F, F]) 1 1 := by
      rw [hentry g]; rfl
    convert hd using 1
    exact Subtype.ext (by simp [h11])

/-- On `ModularForms k (K1 𝔫)`, `diagGL 1 u` acts as `rightTranslate (scalarGL u)` (a diamond
operator, NOT the identity when `u ≢ 1 mod 𝔫`). -/
theorem rightTranslate_diagGL_one_eq_scalar [NumberField.IsTotallyReal F]
    (k : ℤ) (𝔫 : (Ideal (𝓞 F))⁰)
    {u : 𝔸ᶠ[𝓞 F, F]ˣ} (hu : u ∈ integralUnits (𝓞 F) F)
    {f : AdelicFn F} (hf : f ∈ ModularForms k (K1 𝔫)) :
    rightTranslate (diagGL (F := F) 1 u) f = rightTranslate (scalarGL (F := F) u) f := by
  have hu_inv : u⁻¹ ∈ integralUnits (𝓞 F) F := (integralUnits (𝓞 F) F).inv_mem hu
  have hK1 : diagGL (F := F) u⁻¹ 1 ∈ K1 𝔫 := diagGL_mem_K1_of_mem_integralUnits 𝔫 hu_inv
  have hfac : diagGL (F := F) 1 u = scalarGL (F := F) u * diagGL (F := F) u⁻¹ 1 := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL, scalarGL, Matrix.mul_apply, Fin.sum_univ_two]
  ext z g
  change f z (g * diagGL (F := F) 1 u) = f z (g * scalarGL (F := F) u)
  rw [hfac, ← mul_assoc, mem_invariantSubmodule_iff.mp hf.1.1.2 _ hK1]

/-- `rightTranslate (diagGL 1 u)` commutes with `diamond 𝔫 𝔞`. -/
theorem rightTranslate_diagGL_one_comm_diamond (𝔫 : (Ideal (𝓞 F))⁰)
    (u : 𝔸ᶠ[𝓞 F, F]ˣ) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (f : AdelicFn F) :
    rightTranslate (diagGL (F := F) 1 u) (diamond 𝔫 𝔞 f) =
      diamond 𝔫 𝔞 (rightTranslate (diagGL (F := F) 1 u) f) := by
  ext z g
  change f z (g * diagGL (F := F) 1 u * scalarGL (primeToIdele 𝔫 𝔞)) =
    f z (g * scalarGL (primeToIdele 𝔫 𝔞) * diagGL (F := F) 1 u)
  have hcomm : diagGL (F := F) 1 u * scalarGL (primeToIdele 𝔫 𝔞) =
      scalarGL (primeToIdele 𝔫 𝔞) * diagGL (F := F) 1 u := by
    apply Units.ext; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagGL, scalarGL, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  rw [mul_assoc, hcomm, ← mul_assoc]

end AdelicK1Trap

/-! ### 2. Full-level `Y_{full}` cyclotomic reciprocity (`+1` exponent on `s.2`) -/

section FullLevelN3Reciprocity

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Base-changing `rmLevelThetaNullQSeries` by a ring hom `φ` sending `ζ ↦ ζ ^ c` replaces
`ζ` by `ζ ^ c`. -/
theorem rmLevelThetaNullQSeries_map_pow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) {R : Type*} [CommRing R] (φ : R →+* R)
    (ζ : Rˣ) (c : ℤ) (hφ : φ (ζ : R) = ((ζ ^ c : Rˣ) : R)) :
    TateCuspData.mapFormalQSeries φ (rmLevelThetaNullQSeries P he hn hr s ζ) =
      rmLevelThetaNullQSeries P he hn hr s (ζ ^ c) := by
  rw [rmLevelThetaNullQSeries_map]; congr 1; exact Units.ext hφ

/-- Specialization of `rmLevelThetaNullQSeries_map_pow` to `galAwayEquiv N σ` on `CycAway m N`. -/
theorem rmLevelThetaNullQSeries_galAway_pow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r m : ℕ} (hn : Odd n) (hr : Odd r) [NeZero m]
    (N : ℕ) (σ : Gal(CyclotomicField m ℚ/ℚ)) (s : RMLevelIndex P e (r * r * n))
    (ζ : (CycAway m N)ˣ) (c : ℤ)
    (hσ : (galAwayEquiv N σ) (ζ : CycAway m N) = ((ζ ^ c : (CycAway m N)ˣ) : CycAway m N)) :
    TateCuspData.mapFormalQSeries (galAwayEquiv N σ).toRingHom
        (rmLevelThetaNullQSeries P he hn hr s ζ) =
      rmLevelThetaNullQSeries P he hn hr s (ζ ^ c) :=
  rmLevelThetaNullQSeries_map_pow P he hn hr s (galAwayEquiv N σ).toRingHom ζ c hσ

/-- Augmented `p = 2` coordinate `rmAugE0QSeries` is pointwise fixed by `galAwayEquiv N σ`. -/
theorem rmAugE0QSeries_galAway_fixed (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r m : ℕ} (hn : Odd n) (hr : Odd r) [NeZero m]
    (N : ℕ) (σ : Gal(CyclotomicField m ℚ/ℚ)) :
    TateCuspData.mapFormalQSeries (galAwayEquiv N σ).toRingHom
        (rmAugE0QSeries P he hn hr (CycAway m N)) =
      rmAugE0QSeries P he hn hr (CycAway m N) :=
  rmAugE0QSeries_map P he hn hr (galAwayEquiv N σ).toRingHom

/-- Augmented theta-null ratio `q`-series transforms by `ζ ↦ ζ ^ c` under `galAwayEquiv N σ`. -/
theorem rmAugNullRatioQSeries_galAway_pow (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r m : ℕ} (hn : Odd n) (hr : Odd r) [NeZero m]
    (N : ℕ) (σ : Gal(CyclotomicField m ℚ/ℚ)) (j : RMLevelIndex P e (r * r * n) ⊕ Unit)
    (ζ : (CycAway m N)ˣ) (c : ℤ)
    (hσ : (galAwayEquiv N σ) (ζ : CycAway m N) = ((ζ ^ c : (CycAway m N)ˣ) : CycAway m N)) :
    TateCuspData.mapFormalQSeries (galAwayEquiv N σ).toRingHom
        (rmAugNullRatioQSeries P he hn hr j ζ) =
      rmAugNullRatioQSeries P he hn hr j (ζ ^ c) := by
  rw [rmAugNullRatioQSeries_map]; congr 1; exact Units.ext hσ

omit [IsTotallyReal F] in
/-- Twisting the second index coordinate `s.2 ↦ c • s.2` leaves `rmLevelQuadExp` unchanged. -/
theorem rmLevelQuadExp_twist_second (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (e : F) (n r : ℕ)
    (s : RMLevelIndex P e (r * r * n)) (c : ℤ) (x : 𝓞 F) :
    rmLevelQuadExp P e n r (s.1, c • s.2) x = rmLevelQuadExp P e n r s x := rfl

omit [IsTotallyReal F] in
private lemma rat_num_of_trace_mem_dual {u v : F} (hu : u ∈ (1 : FractionalIdeal (𝓞 F)⁰ F))
    (hv : v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ((Algebra.trace ℚ F (u * v)).num : ℚ) = Algebra.trace ℚ F (u * v) := by
  have huv : u * v ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa only [one_mul] using FractionalIdeal.mul_mem_mul hu hv
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp huv
    1 (FractionalIdeal.one_mem_one _)
  have hk' : (k : ℚ) = Algebra.trace ℚ F (u * v) := by simpa [Algebra.traceForm_apply] using hk
  rw [← hk', Rat.num_intCast]

/-- Exact `+1` cyclotomic exponent congruence on the full theta level `RMLevelIndex`:
the phase integer for `(s.1, c • s.2)` matches `c` times the phase integer for `s` modulo
`|RMLevelIndex P e (r * r * n)|` (Spike 5 §3). -/
theorem rmLevelPhaseInt_twist_x_mod_card (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F}
    (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r)
    (s : RMLevelIndex P e (r * r * n)) (c : ℤ) (x : 𝓞 F) :
    (Nat.card (RMLevelIndex P e (r * r * n)) : ℤ) ∣
      ((Nat.card (RMLevelIndex P e (r * r * n)) / r : ℕ) : ℤ) *
        (Algebra.trace ℚ F ((x : F) * ((((r * r * n : ℕ) : F) * e) *
          rmLevelU1 P e (r * r * n) (s.1, c • s.2)))).num -
      c * (((Nat.card (RMLevelIndex P e (r * r * n)) / r : ℕ) : ℤ) *
        (Algebra.trace ℚ F ((x : F) * ((((r * r * n : ℕ) : F) * e) *
          rmLevelU1 P e (r * r * n) s))).num) := by
  let N := r * r * n
  let M := Nat.card (RMLevelIndex P e N)
  have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'
  have hNe0 : (N : F) * e ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hN0) (ne_zero_of_isTotallyPositive he.2.1)
  have hr_dvd_M : r ∣ M := by
    rw [show M = (N ^ Module.finrank ℚ F * polDegree P e) ^ 2 from card_rmLevelIndex P he hN0]
    exact dvd_trans (dvd_trans ⟨r * n, by ring⟩
      (dvd_pow_self N (by have := Module.finrank_pos (R := ℚ) (M := F); omega)))
      (dvd_trans (dvd_mul_right _ _) (dvd_pow_self _ two_ne_zero))
  have hr_mul_Mdivr : r * (M / r) = M := Nat.mul_div_cancel' hr_dvd_M
  have hu1_mem (t : RMLevelIndex P e N) : rmLevelU1 P e N t ∈ rmDualIdeal1 e N := by
    by_cases ht : t.2 = 0 <;> simp [rmLevelU1, ht]
    exact (Quotient.out t.2 : rmDualIdeal1 e N).2
  have hsub_u1 (t : RMLevelIndex P e N) :
      rmLevelU1 P e N t - (Quotient.out t.2 : rmDualIdeal1 e N).1 ∈ rmLatIdeal1 P := by
    by_cases ht : t.2 = 0
    · simp only [rmLevelU1, ht, ↓reduceIte, zero_sub, neg_mem_iff]
      exact (Submodule.Quotient.mk_eq_zero ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp
        (by rw [← ht]; exact Quotient.out_eq t.2)
    · simp only [rmLevelU1, ht, ↓reduceIte, rmDualLift1, sub_self, zero_mem]
  have hquot_diff : (Quotient.out (c • s.2) : rmDualIdeal1 e N).1 -
      c • (Quotient.out s.2 : rmDualIdeal1 e N).1 ∈ rmLatIdeal1 P := by
    have hmk : Submodule.Quotient.mk (Quotient.out (c • s.2)) =
        ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N)).mkQ
          (c • (Quotient.out s.2 : rmDualIdeal1 e N)) := by
      have hL : Submodule.Quotient.mk (Quotient.out (c • s.2)) = c • s.2 := Quotient.out_eq _
      have hR : ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N)).mkQ
          (c • (Quotient.out s.2 : rmDualIdeal1 e N)) = c • s.2 := by
        rw [map_zsmul]; exact congrArg (c • ·) (Quotient.out_eq s.2)
      exact hL.trans hR.symm
    exact (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp hmk
  have hdiff_lat : rmLevelU1 P e N (s.1, c • s.2) - c • rmLevelU1 P e N s ∈ rmLatIdeal1 P := by
    have heq : rmLevelU1 P e N (s.1, c • s.2) - c • rmLevelU1 P e N s =
        (rmLevelU1 P e N (s.1, c • s.2) - (Quotient.out (c • s.2) : rmDualIdeal1 e N).1) +
        ((Quotient.out (c • s.2) : rmDualIdeal1 e N).1 - c • (Quotient.out s.2 : rmDualIdeal1 e N).1) -
        c • (rmLevelU1 P e N s - (Quotient.out s.2 : rmDualIdeal1 e N).1) := by rw [smul_sub]; abel
    rw [heq]; exact sub_mem (add_mem (hsub_u1 _) hquot_diff) ((rmLatIdeal1 P).smul_mem c (hsub_u1 s))
  have hx1 : (x : F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨x, rfl⟩
  have htr_mem : (x : F) * (((r * n : ℕ) : F) * e *
      (rmLevelU1 P e N (s.1, c • s.2) - c • rmLevelU1 P e N s)) ∈
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have hrn_e : ((r * n : ℕ) : F) * e ∈ (P : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [show ((r * n : ℕ) : F) * e = ((r * n : ℕ) : 𝓞 F) • e by rw [Algebra.smul_def, map_natCast]]
      exact ((P : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem _ he.1
    have hlat : rmLevelU1 P e N (s.1, c • s.2) - c • rmLevelU1 P e N s ∈
        (TauCeti.HilbertModular.polarizationCoordinateIdeal P : FractionalIdeal (𝓞 F)⁰ F) := hdiff_lat
    rw [TauCeti.HilbertModular.coe_polarizationCoordinateIdeal] at hlat
    have hm1 := FractionalIdeal.mul_mem_mul hrn_e hlat
    rw [← mul_assoc, mul_inv_cancel₀ P.ne_zero, one_mul] at hm1
    simpa [one_mul] using FractionalIdeal.mul_mem_mul hx1 hm1
  obtain ⟨k, hk⟩ := (FractionalIdeal.mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp htr_mem
    1 (FractionalIdeal.one_mem_one _)
  have hk_tr : (k : ℚ) = Algebra.trace ℚ F ((x : F) * (((r * n : ℕ) : F) * e *
      (rmLevelU1 P e N (s.1, c • s.2) - c • rmLevelU1 P e N s))) := by
    simpa [Algebra.traceForm_apply] using hk
  have hNe_dual (t : RMLevelIndex P e N) :
      (((N : F) * e) * rmLevelU1 P e N t) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    have ht := hu1_mem t
    rw [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule,
      FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at ht
    obtain ⟨z, hz, hyz⟩ := ht
    rwa [hyz, ← mul_assoc, mul_inv_cancel₀ hNe0, one_mul]
  have hnum1 := rat_num_of_trace_mem_dual hx1 (hNe_dual (s.1, c • s.2))
  have hnum2 := rat_num_of_trace_mem_dual hx1 (hNe_dual s)
  have hq_diff : (((Algebra.trace ℚ F ((x : F) * (((N : F) * e) *
        rmLevelU1 P e N (s.1, c • s.2)))).num : ℤ) -
      c * ((Algebra.trace ℚ F ((x : F) * (((N : F) * e) *
        rmLevelU1 P e N s))).num) : ℚ) = (r : ℚ) * (k : ℚ) := by
    push_cast [hnum1, hnum2]
    rw [hk_tr, ← smul_eq_mul (r : ℚ), ← map_smul (Algebra.trace ℚ F) (r : ℚ),
      show (c : ℚ) * Algebra.trace ℚ F ((x : F) * (((N : F) * e) * rmLevelU1 P e N s)) =
        Algebra.trace ℚ F ((c : F) * ((x : F) * (((N : F) * e) * rmLevelU1 P e N s))) from by
        rw [← zsmul_eq_mul, ← map_zsmul (Algebra.trace ℚ F) c, zsmul_eq_mul], ← map_sub]
    congr 1; simp only [N, Algebra.smul_def, eq_intCast]; push_cast; ring
  have hz_diff : ((Algebra.trace ℚ F ((x : F) * (((N : F) * e) *
        rmLevelU1 P e N (s.1, c • s.2)))).num : ℤ) -
      c * ((Algebra.trace ℚ F ((x : F) * (((N : F) * e) * rmLevelU1 P e N s))).num) =
      (r : ℤ) * k := Rat.intCast_injective (by simpa using hq_diff)
  refine ⟨k, ?_⟩
  have hm' : ((M / r : ℕ) : ℤ) * (r : ℤ) = (M : ℤ) := by
    exact_mod_cast (mul_comm r (M / r) ▸ hr_mul_Mdivr)
  calc ((M / r : ℕ) : ℤ) * (Algebra.trace ℚ F ((x : F) * (((N : F) * e) *
        rmLevelU1 P e N (s.1, c • s.2)))).num -
      c * (((M / r : ℕ) : ℤ) * (Algebra.trace ℚ F ((x : F) * (((N : F) * e) *
        rmLevelU1 P e N s))).num)
      = ((M / r : ℕ) : ℤ) * ((r : ℤ) * k) := by rw [← hz_diff]; ring
    _ = (M : ℤ) * k := by rw [← mul_assoc, hm']

end FullLevelN3Reciprocity

end Lib.HilbertModularForms.Silliman.Rationality
