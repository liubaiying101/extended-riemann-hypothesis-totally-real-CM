module

public import Lib.HilbertModularForms.Geometry.Compactification.SturmPrincipalEmbedding
public import Lib.HilbertModularForms.Geometry.Engine.RMLevel2NSubgroups
public import Lib.HilbertModularForms.Geometry.Engine.RMThetaIndex
public import Lib.HilbertModularForms.Silliman.ConstTerm.NormModel.MuTorsionIndex
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Lemma

/-!
# Scalar Matrices, RM Level Ideal, and Fractional-Ideal Helpers (`RMStabHelpers`)

Shared algebraic helpers for `RMExactStabFwd`, `RMExactStabBwd`, and `SplitStabArithmetic`:
- `scalarGLF`, `scalarUnitGL`, `scalarGLF_smul`, `scalarUnitGL_mem_gammaPrincipal_one`, `inv_of_det_one`
- `rmLevelIdeal` (`= (L · e) · 𝔠⁻¹`), `coe_rmLevelIdeal`, `mem_inv_rmLevelIdeal_iff`,
  `mem_inv_rmLevelIdeal_mul_period_iff`
- `mem_inv_mul_of_forall_mul_mem`, `vecMul_mem_polLattice_of_gammaPrincipal_one`,
  `mem_muTorsSubmod_iff_mem_inv_mul`
-/

@[expose] public section

noncomputable section

open FractionalIdeal NumberField NumberField.InfinitePlace TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm.NormModel
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel

section Helpers

variable {F : Type} [Field F] [NumberField F]

/-- Scalar matrix in `GL (Fin 2) F` (named `scalarGLF` to avoid clashing with adelic `scalarGL`). -/
def scalarGLF (r : Fˣ) : GL (Fin 2) F :=
  Units.map (Matrix.scalar (Fin 2)).toMonoidHom r

/-- Scalar unit matrix from `(𝓞 F)ˣ` in `GL (Fin 2) F`. -/
def scalarUnitGL (u : (𝓞 F)ˣ) : GL (Fin 2) F :=
  scalarGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)

omit [NumberField F] in
lemma scalarGLF_coe (r : Fˣ) :
    (scalarGLF r : Matrix (Fin 2) (Fin 2) F) = (r : F) • (1 : Matrix (Fin 2) (Fin 2) F) := by
  ext i j; simp [scalarGLF, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]

omit [NumberField F] in
lemma scalarGLF_det (r : Fˣ) : ((scalarGLF r).det : F) = (r : F) ^ 2 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, scalarGLF_coe, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one]

omit [NumberField F] in
lemma scalarGLF_mul_comm (r : Fˣ) (g : GL (Fin 2) F) :
    scalarGLF r * g = g * scalarGLF r := by
  apply Units.ext
  change (scalarGLF r : Matrix (Fin 2) (Fin 2) F) * (g : Matrix (Fin 2) (Fin 2) F) =
    (g : Matrix (Fin 2) (Fin 2) F) * (scalarGLF r : Matrix (Fin 2) (Fin 2) F)
  rw [scalarGLF_coe, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]

lemma scalarGLF_mem_GL2Plus [NumberField.IsTotallyReal F] (r : Fˣ) : scalarGLF r ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, scalarGLF_det]
  exact isTotallyPositive_iff.mpr fun w _ ↦ by
    rw [map_pow]; exact sq_pos_of_ne_zero ((_root_.map_ne_zero _).mpr r.ne_zero)

lemma scalarGLF_smul [NumberField.IsTotallyReal F] (r : Fˣ) (τ : HilbertHalfSpace F) :
    scalarGLF r • τ = τ := by
  funext w; apply UpperHalfPlane.ext
  have hpos := toGLReal_det_pos (scalarGLF_mem_GL2Plus r) w
  rw [smul_apply, UpperHalfPlane.coe_smul_of_det_pos hpos]
  have hr : (realEmb w (r : F) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr ((_root_.map_ne_zero _).mpr r.ne_zero)
  change ((realEmb w ((scalarGLF r : Matrix (Fin 2) (Fin 2) F) 0 0) : ℂ) * (τ w : ℂ) +
      (realEmb w ((scalarGLF r : Matrix (Fin 2) (Fin 2) F) 0 1) : ℂ)) /
    ((realEmb w ((scalarGLF r : Matrix (Fin 2) (Fin 2) F) 1 0) : ℂ) * (τ w : ℂ) +
      (realEmb w ((scalarGLF r : Matrix (Fin 2) (Fin 2) F) 1 1) : ℂ)) = (τ w : ℂ)
  simp only [scalarGLF_coe, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    Fin.isValue, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    map_zero, Complex.ofReal_zero, zero_mul, add_zero, zero_add]
  exact mul_div_cancel_left₀ _ hr

lemma scalarUnitGL_mem_gammaPrincipal_one [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (c : NarrowClassGroup F) (u : (𝓞 F)ˣ) :
    scalarUnitGL u ∈ GammaPrincipal P 1 c := by
  rw [mem_GammaPrincipal_iff]
  have hu1 : algebraMap (𝓞 F) F (u : 𝓞 F) ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) :=
    (mem_one_iff (𝓞 F)⁰).mpr ⟨u, rfl⟩
  have hsub : algebraMap (𝓞 F) F (u : 𝓞 F) - 1 ∈
      (((1 : (Ideal (𝓞 F))⁰).1 : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := by
    rw [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top]
    exact (mem_one_iff (𝓞 F)⁰).mpr ⟨(u : 𝓞 F) - 1, by simp⟩
  have h00 : (scalarUnitGL u : Matrix (Fin 2) (Fin 2) F) 0 0 = algebraMap (𝓞 F) F u := by
    simp [scalarUnitGL, scalarGLF_coe]
  have h11 : (scalarUnitGL u : Matrix (Fin 2) (Fin 2) F) 1 1 = algebraMap (𝓞 F) F u := by
    simp [scalarUnitGL, scalarGLF_coe]
  have h01 : (scalarUnitGL u : Matrix (Fin 2) (Fin 2) F) 0 1 = 0 := by
    simp [scalarUnitGL, scalarGLF_coe]
  have h10 : (scalarUnitGL u : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
    simp [scalarUnitGL, scalarGLF_coe]
  refine ⟨scalarGLF_mem_GL2Plus _, by rwa [h00], by rwa [h00],
    by rw [h01]; exact FractionalIdeal.zero_mem _,
    by rw [h10]; exact FractionalIdeal.zero_mem _,
    by rwa [h11], by rwa [h11], ⟨u ^ 2, Units.ext ?_⟩⟩
  change algebraMap (𝓞 F) F ((u ^ 2 : (𝓞 F)ˣ) : 𝓞 F) = ((scalarGLF (Units.map (algebraMap (𝓞 F) F).toMonoidHom u)).det : F)
  rw [scalarGLF_det, Units.val_pow_eq_pow_val, map_pow]; rfl

omit [NumberField F] in
lemma inv_of_det_one {γ : GL (Fin 2) F} (hdet : (γ.det : F) = 1) :
    ((γ⁻¹ : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![(γ : Matrix (Fin 2) (Fin 2) F) 1 1, -(γ : Matrix (Fin 2) (Fin 2) F) 0 1;
         -(γ : Matrix (Fin 2) (Fin 2) F) 1 0, (γ : Matrix (Fin 2) (Fin 2) F) 0 0] := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, ← Matrix.GeneralLinearGroup.val_det_apply,
    hdet, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]

lemma det_one_mem_GL2Plus [NumberField.IsTotallyReal F] {γ : GL (Fin 2) F}
    (hdet : (γ.det : F) = 1) : γ ∈ GL2Plus F := by
  rw [mem_GL2Plus_iff, hdet]
  exact isTotallyPositive_iff.mpr fun w _ ↦ by rw [map_one]; exact one_pos

/-- The integral level ideal `𝔨 = (L · e) · 𝔠⁻¹ ⊆ 𝓞_F` attached to an RM theta level `L`. -/
def rmLevelIdeal (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {L : ℕ} (hL : L ≠ 0) :
    (Ideal (𝓞 F))⁰ :=
  have hLe : (L : F) * e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Algebra.smul_def] using ((𝔠 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
      (L : 𝓞 F) he
  have hne := polIndexIdeal_ne_bot_of_mem_ne_zero 𝔠 hLe (mul_ne_zero (Nat.cast_ne_zero.mpr hL) he0)
  ⟨polIndexIdeal 𝔠 ((L : F) * e), mem_nonZeroDivisors_of_ne_zero (by simpa [Ideal.zero_eq_bot] using hne)⟩

lemma coe_rmLevelIdeal (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {L : ℕ} (hL : L ≠ 0) :
    ((rmLevelIdeal 𝔠 he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F) =
      spanSingleton (𝓞 F)⁰ ((L : F) * e) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
  have hLe : (L : F) * e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F) := by
    simpa [Algebra.smul_def] using ((𝔠 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
      (L : 𝓞 F) he
  have hle : spanSingleton (𝓞 F)⁰ ((L : F) * e) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ≤ 1 := by
    calc spanSingleton (𝓞 F)⁰ ((L : F) * e) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹
        ≤ (𝔠 : FractionalIdeal (𝓞 F)⁰ F) * (𝔠 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ := by
          gcongr; exact spanSingleton_le_iff_mem.mpr hLe
      _ = 1 := mul_inv_cancel₀ 𝔠.ne_zero
  ext x
  simp only [rmLevelIdeal, mem_coeIdeal, polIndexIdeal, Submodule.mem_comap,
    Algebra.linearMap_apply, mem_coeToSubmodule]
  refine ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ?_⟩
  obtain ⟨a, ha⟩ := (mem_one_iff (𝓞 F)⁰).mp (hle hx)
  exact ⟨a, ha.symm ▸ hx, ha⟩

lemma mem_inv_rmLevelIdeal_iff (𝔠 : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F}
    (he : e ∈ (𝔠 : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {L : ℕ} (hL : L ≠ 0) (x : F) :
    x ∈ ((rmLevelIdeal 𝔠 he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ ↔ x ∈ rmDualIdeal0 𝔠 e L := by
  rw [coe_rmLevelIdeal, mul_inv, inv_inv, rmDualIdeal0, Submodule.restrictScalars_mem,
    mem_coeToSubmodule]

lemma mem_inv_rmLevelIdeal_mul_period_iff (P : PolarizationData F) (c : NarrowClassGroup F) {e : F}
    (he : e ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) (he0 : e ≠ 0) {L : ℕ} (hL : L ≠ 0) (y : F) :
    y ∈ ((rmLevelIdeal (P.t c) he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) ↔ y ∈ rmDualIdeal1 e L := by
  have heq : ((rmLevelIdeal (P.t c) he he0 hL).1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ *
        (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) =
      (spanSingleton (𝓞 F)⁰ ((L : F) * e))⁻¹ * dual ℤ ℚ 1 := by
    rw [coe_rmLevelIdeal, mul_inv, inv_inv, periodIdeal, coe_polarizationCoordinateIdeal,
      mul_assoc, ← mul_assoc (P.t c : FractionalIdeal (𝓞 F)⁰ F), mul_inv_cancel₀ (P.t c).ne_zero,
      one_mul]
  rw [heq, rmDualIdeal1, Submodule.restrictScalars_mem, mem_coeToSubmodule]

lemma coe_periodIdeal (P : PolarizationData F) (c : NarrowClassGroup F) :
    (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) =
      (P.t c : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * dual ℤ ℚ 1 := by
  rw [periodIdeal, coe_polarizationCoordinateIdeal]

lemma coeIdeal_nz_ne_zero (I : (Ideal (𝓞 F))⁰) : (I.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
  rw [ne_eq, coeIdeal_eq_zero, ← Ideal.zero_eq_bot]
  exact nonZeroDivisors.ne_zero I.2

lemma mem_inv_mul_of_forall_mul_mem {I J : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {z : F}
    (hz : ∀ x ∈ I, x * z ∈ J) : z ∈ I⁻¹ * J := by
  have hle : I * spanSingleton (𝓞 F)⁰ z ≤ J := mul_le.mpr fun x hx y hy ↦ by
    rw [mem_spanSingleton] at hy; obtain ⟨a, rfl⟩ := hy
    rw [Algebra.smul_def, mul_left_comm, ← Algebra.smul_def]
    exact (J : Submodule (𝓞 F) F).smul_mem a (hz x hx)
  have hle' : spanSingleton (𝓞 F)⁰ z ≤ I⁻¹ * J := by
    calc spanSingleton (𝓞 F)⁰ z = I⁻¹ * (I * spanSingleton (𝓞 F)⁰ z) := by
          rw [inv_mul_cancel_left₀ hI]
      _ ≤ I⁻¹ * J := by gcongr
  exact hle' (mem_spanSingleton_self _ z)

lemma mem_muTorsSubmod_iff_mem_inv_mul (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (c : NarrowClassGroup F) (u₁ : F) :
    u₁ ∈ muTorsSubmod P 𝔫 c ↔
      u₁ ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) := by
  have h𝔟 : muTorsFracIdeal P c = (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) :=
    (coe_periodIdeal P c).symm
  have h𝔫0 : (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := coeIdeal_nz_ne_zero 𝔫
  constructor
  · intro hu
    refine mem_inv_mul_of_forall_mul_mem h𝔫0 fun x hx ↦ ?_
    rw [mem_coeIdeal] at hx; obtain ⟨a, ha, rfl⟩ := hx
    simpa only [muTorsDualIdeal, Submodule.restrictScalars_mem, mem_coeToSubmodule, h𝔟] using hu a ha
  · intro hu a ha
    change algebraMap (𝓞 F) F a * u₁ ∈ muTorsFracIdeal P c
    rw [h𝔟]
    have ha' : algebraMap (𝓞 F) F a ∈ (𝔫.1 : FractionalIdeal (𝓞 F)⁰ F) := by
      rw [mem_coeIdeal]; exact ⟨a, ha, rfl⟩
    have hm := FractionalIdeal.mul_mem_mul ha' hu
    rwa [mul_inv_cancel_left₀ h𝔫0] at hm

lemma vecMul_mem_polLattice_of_gammaPrincipal_one [NumberField.IsTotallyReal F]
    (P : PolarizationData F) (c : NarrowClassGroup F) {γ : GL (Fin 2) F}
    (hγ : γ ∈ GammaPrincipal P 1 c) {v : Fin 2 → F}
    (hv : v ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F)) :
    v ᵥ* (γ : Matrix (Fin 2) (Fin 2) F) ∈ polarizationLattice (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
  obtain ⟨-, ha, -, hb, hc, hd, -, -⟩ := (mem_GammaPrincipal_iff P 1 c).mp hγ
  simp only [Submonoid.coe_one, Ideal.one_eq_top, coeIdeal_top, mul_one] at hb hc
  obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
  rw [← coe_periodIdeal P c] at hv1
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have h1 := FractionalIdeal.mul_mem_mul hv0 ha
    have h2 := FractionalIdeal.mul_mem_mul hv1 hc
    rw [mul_one] at h1; rw [mul_inv_cancel₀ (periodIdeal P c).ne_zero] at h2
    exact ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2
  · rw [← coe_periodIdeal P c]; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have h1 := FractionalIdeal.mul_mem_mul hv0 hb
    have h2 := FractionalIdeal.mul_mem_mul hv1 hd
    rw [one_mul] at h1; rw [mul_one] at h2
    exact ((periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem h1 h2

lemma trace_mem_int_of_mem_dual {x : F} (hx : x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)) :
    ∃ m₀ : ℤ, Algebra.trace ℚ F x = m₀ := by
  obtain ⟨m₀, hm₀⟩ := (mem_dual (A := ℤ) (K := ℚ) one_ne_zero).mp hx 1 (one_mem_one _)
  exact ⟨m₀, by simpa [Algebra.traceForm_apply] using hm₀.symm⟩

lemma e_mul_period_le_dual (P : PolarizationData F) (c : NarrowClassGroup F) {e : F}
    (he : e ∈ (P.t c : FractionalIdeal (𝓞 F)⁰ F)) {x : F}
    (hx : x ∈ (periodIdeal P c : FractionalIdeal (𝓞 F)⁰ F)) :
    e * x ∈ dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  have h := FractionalIdeal.mul_mem_mul he hx
  rwa [coe_periodIdeal P c, ← mul_assoc, mul_inv_cancel₀ (P.t c).ne_zero, one_mul] at h

end Helpers

end Lib.HilbertModularForms.Silliman.ConstTerm.GeneralCuspSiegel
