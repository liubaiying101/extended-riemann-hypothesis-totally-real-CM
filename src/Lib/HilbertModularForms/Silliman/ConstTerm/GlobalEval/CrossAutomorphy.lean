module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame.RescaledComplexEval
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.AutomorphyCompat
public import Lib.HilbertModularForms.Silliman.ConstTerm.RMMoebiusIsogeny
import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.OrbitLattice
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cross-Polarization Automorphy Factor and Rescaling Identities

Generalizes `HodgeLinearization/AutomorphyCompat.lean` to two distinct polarizations `P₁, P₂` and
proves the weight-1 determinant / rescaling identities used by `GammaEquiv`, `DiamondEquiv`, and `Main`:
1. `spanSingleton_det_inv_eq_of_cross_lattice`: `(γ⁻¹.det) = 𝔞² * P₂⁻¹ * P₁`.
2. `abs_norm_det_inv_of_cross_lattice`: `|N_{F/ℚ}(det γ⁻¹)| = N(𝔞)² * N(P₂)⁻¹ * N(P₁)`.
3. `normFactorScale_inv_pow_inv_eq_normFactor_one`: `((normFactorScale P c)⁻¹ ^ g)⁻¹ = normFactor P 1 c`.
4. `cross_automorphyFactor_inv_eq`:
   `((normFactorScale P c₂)⁻¹ ^ g)⁻¹ * N(𝔞) * (det(rmMoebiusMap 1 γ (γ⁻¹ • τ)))⁻¹ =
     ((normFactorScale P c₁)⁻¹ ^ g)⁻¹ * automorphyFactor 1 γ⁻¹ τ`.
5. `normFactorScale_inv_pow_inv_mul_normFactor`:
   `(((normFactorScale P c)⁻¹ ^ g)⁻¹) ^ k * normFactor P k c = (N(P.t c)⁻¹) ^ k`.
6. Weight-1 `automorphyFactor` cocycle and inverse identities (`automorphyFactor_one_mul`,
   `automorphyFactor_one_inv`, `automorphyFactor_one_one`).
-/

@[expose] public section

noncomputable section

open Complex NumberField NumberField.InfinitePlace TauCeti TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
  Lib.HilbertModularForms.Silliman.ConstTerm.BoundaryFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticFrame
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization
  Lib.HilbertModularForms.Silliman.ConstTerm.HodgeLinearization.GlobalAssembly
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval

section CrossAutomorphy

variable {F : Type} [Field F] [NumberField F]

/-- Cross-polarization exterior-determinant identity: if `v ↦ v ᵥ* γ⁻¹` carries
`polarizationLattice P₁` bijectively onto `𝔞 • polarizationLattice P₂`, then
`FractionalIdeal.spanSingleton (γ⁻¹.det) = 𝔞² * P₂⁻¹ * P₁`. -/
theorem spanSingleton_det_inv_eq_of_cross_lattice
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) =
      (𝔞 : FractionalIdeal (𝓞 F)⁰ F) ^ 2 *
        (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
  let M : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  let A : FractionalIdeal (𝓞 F)⁰ F := (𝔞 : FractionalIdeal (𝓞 F)⁰ F)
  let D : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F)
  let J₁ : FractionalIdeal (𝓞 F)⁰ F := (P₁ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D
  let J₂ : FractionalIdeal (𝓞 F)⁰ F := (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D
  have hD0 : D ≠ 0 := FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero
  have hP₁0 : (P₁ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := Units.ne_zero P₁
  have hJ₁0 : J₁ ≠ 0 := mul_ne_zero (inv_ne_zero hP₁0) hD0
  have hdet_mul (u v : Fin 2 → F) :
      (Matrix.of ![u ᵥ* M, v ᵥ* M]).det = (Matrix.of ![u, v]).det * M.det := by
    have hmul : Matrix.of ![u ᵥ* M, v ᵥ* M] = Matrix.of ![u, v] * M := by
      ext i j; fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    rw [hmul, Matrix.det_mul]
  have hMdet : M.det = ((γ⁻¹).det : F) := by simp [M, Matrix.GeneralLinearGroup.det]
  have hle₁ : FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J₁ ≤ A ^ 2 * J₂ := by
    rw [FractionalIdeal.mul_le]
    intro x hx y hy
    obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
    let u : Fin 2 → F := ![1, 0]
    let v : Fin 2 → F := ![0, y]
    have hu : u ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) :=
      mem_polarizationLattice.mpr ⟨FractionalIdeal.one_mem_one _, FractionalIdeal.zero_mem _⟩
    have hv : v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) :=
      mem_polarizationLattice.mpr ⟨FractionalIdeal.zero_mem _, hy⟩
    obtain ⟨hu0, hu1⟩ := (mem_ideal_smul_polarizationLattice_iff 𝔞 P₂ _).mp ((hlat u).mp hu)
    obtain ⟨hv0, hv1⟩ := (mem_ideal_smul_polarizationLattice_iff 𝔞 P₂ _).mp ((hlat v).mp hv)
    have hdet_uv : (Matrix.of ![u, v]).det = y := by simp [u, v, Matrix.det_fin_two]
    have hdet_y : y * ((γ⁻¹).det : F) =
        (u ᵥ* M) 0 * (v ᵥ* M) 1 - (u ᵥ* M) 1 * (v ᵥ* M) 0 := by
      rw [← hMdet, ← hdet_uv, ← hdet_mul u v, Matrix.det_fin_two]; rfl
    have hmem : y * ((γ⁻¹).det : F) ∈ A ^ 2 * J₂ := by
      rw [hdet_y, sq, mul_assoc]
      refine (A * (A * J₂)).coeToSubmodule.sub_mem
        (FractionalIdeal.mul_mem_mul hu0 hv1) ?_
      rw [mul_comm ((u ᵥ* M) 1)]
      exact FractionalIdeal.mul_mem_mul hv0 hu1
    have hreq : (r • ((γ⁻¹).det : F)) * y = r • (y * ((γ⁻¹).det : F)) := by
      simp only [Algebra.smul_def]; ring
    rw [hreq]
    exact (A ^ 2 * J₂).coeToSubmodule.smul_mem r hmem
  have hle₂ : A ^ 2 * J₂ ≤ FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J₁ := by
    rw [sq, mul_assoc, FractionalIdeal.mul_le]
    intro x₁ hx₁ z hz
    obtain ⟨a₁, ha₁, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx₁
    have hz' : z ∈ (A : Submodule (𝓞 F) F) * (J₂ : Submodule (𝓞 F) F) := by
      rw [← FractionalIdeal.coeToSubmodule_mul]; exact hz
    refine Submodule.mul_induction_on hz' (fun x₂ hx₂ y hy ↦ ?_) (fun u v hu hv ↦ ?_)
    · obtain ⟨a₂, ha₂, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mp hx₂
      let w₁ : Fin 2 → F := ![(a₁ : F), 0]
      let w₂ : Fin 2 → F := ![0, (a₂ : F) * y]
      have hw₁ : w₁ ∈ 𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_ideal_smul_polarizationLattice_iff 𝔞 P₂ w₁).mpr
          ⟨(FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a₁, ha₁, rfl⟩, FractionalIdeal.zero_mem _⟩
      have hw₂ : w₂ ∈ 𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) :=
        (mem_ideal_smul_polarizationLattice_iff 𝔞 P₂ w₂).mpr
          ⟨FractionalIdeal.zero_mem _,
            FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal (𝓞 F)⁰).mpr ⟨a₂, ha₂, rfl⟩) hy⟩
      let u := w₁ ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)
      let v := w₂ ᵥ* (γ : Matrix (Fin 2) (Fin 2) F)
      have huM : u ᵥ* M = w₁ := by dsimp only [u, M]; rw [Matrix.vecMul_vecMul]; simp
      have hvM : v ᵥ* M = w₂ := by dsimp only [v, M]; rw [Matrix.vecMul_vecMul]; simp
      obtain ⟨hu0, hu1⟩ := mem_polarizationLattice.mp ((hlat u).mpr (huM ▸ hw₁))
      obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp ((hlat v).mpr (hvM ▸ hw₂))
      have hdetJ : (Matrix.of ![u, v]).det ∈ J₁ := by
        rw [Matrix.det_fin_two]
        have h1 : u 0 * v 1 ∈ J₁ := by simpa using FractionalIdeal.mul_mem_mul hu0 hv1
        have h2 : v 0 * u 1 ∈ J₁ := by simpa using FractionalIdeal.mul_mem_mul hv0 hu1
        exact J₁.coeToSubmodule.sub_mem h1 (by rwa [mul_comm])
      have hprod : (a₁ : F) * ((a₂ : F) * y) = ((γ⁻¹).det : F) * (Matrix.of ![u, v]).det := by
        have h1 := hdet_mul u v
        rw [huM, hvM, hMdet] at h1
        have hw : (Matrix.of ![w₁, w₂]).det = (a₁ : F) * ((a₂ : F) * y) := by
          simp [w₁, w₂, Matrix.det_fin_two]
        rw [hw] at h1; rw [h1, mul_comm]
      rw [hprod]
      exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ _) hdetJ
    · rw [mul_add]
      exact (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J₁).coeToSubmodule.add_mem hu hv
  have heq := le_antisymm hle₁ hle₂
  have hJ_ratio : J₂ * J₁⁻¹ = (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    dsimp only [J₁, J₂]
    rw [mul_inv, inv_inv]
    calc ((P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * D) * ((P₁ : FractionalIdeal (𝓞 F)⁰ F) * D⁻¹)
        = (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (D * D⁻¹) * (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by ac_rfl
      _ = (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [mul_inv_cancel₀ hD0, mul_one]
  calc FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F)
      = (FractionalIdeal.spanSingleton (𝓞 F)⁰ ((γ⁻¹).det : F) * J₁) * J₁⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hJ₁0, mul_one]
    _ = (A ^ 2 * J₂) * J₁⁻¹ := by rw [heq]
    _ = A ^ 2 * (J₂ * J₁⁻¹) := mul_assoc _ _ _
    _ = A ^ 2 * (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
          rw [hJ_ratio, mul_assoc]

/-- Exact rational determinant norm for a cross-polarization lattice relation. -/
theorem abs_norm_det_inv_of_cross_lattice [NumberField.IsTotallyReal F]
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    |(Algebra.norm ℚ ((γ⁻¹).det : F) : ℝ)| =
      (Ideal.absNorm 𝔞 : ℝ) ^ 2 *
        (FractionalIdeal.absNorm (P₂ : FractionalIdeal (𝓞 F)⁰ F) : ℝ)⁻¹ *
        (FractionalIdeal.absNorm (P₁ : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := by
  have hsp := spanSingleton_det_inv_eq_of_cross_lattice hlat
  have hnorm := congrArg (fun I : FractionalIdeal (𝓞 F)⁰ F ↦ (FractionalIdeal.absNorm I : ℝ)) hsp
  have hP₂_inv : FractionalIdeal.absNorm ((P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹) =
      (FractionalIdeal.absNorm (P₂ : FractionalIdeal (𝓞 F)⁰ F))⁻¹ := by
    have hP₂0 : FractionalIdeal.absNorm (P₂ : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 :=
      FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero P₂)
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel₀ (Units.ne_zero P₂), map_one]
  simpa only [FractionalIdeal.absNorm_span_singleton, map_mul, map_pow,
    FractionalIdeal.coeIdeal_absNorm, hP₂_inv, Rat.cast_abs, Rat.cast_mul, Rat.cast_pow,
    Rat.cast_inv, Rat.cast_natCast] using hnorm

/-- Weight-1 `detNormFactor` of `γ⁻¹` under a cross-polarization lattice relation. -/
theorem detNormFactor_one_inv_of_cross_lattice [NumberField.IsTotallyReal F]
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {γ : GL (Fin 2) F} {𝔞 : Ideal (𝓞 F)}
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F)) :
    detNormFactor 1 γ⁻¹ =
      (Ideal.absNorm 𝔞 : ℂ) *
        ((((FractionalIdeal.absNorm (P₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(1 : ℝ) / 2) : ℝ) : ℂ) *
        ((((FractionalIdeal.absNorm (P₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((1 : ℝ) / 2) : ℝ) : ℂ) := by
  have hN𝔞 : (0 : ℝ) ≤ (Ideal.absNorm 𝔞 : ℝ) := Nat.cast_nonneg _
  have hP₁ : (0 : ℝ) < FractionalIdeal.absNorm (P₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero P₁)))
  have hP₂ : (0 : ℝ) < FractionalIdeal.absNorm (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero P₂)))
  unfold detNormFactor
  rw [abs_norm_det_inv_of_cross_lattice hlat, Int.cast_one]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  rw [Real.mul_rpow (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hP₂.le)) hP₁.le,
    Real.mul_rpow (sq_nonneg _) (inv_nonneg.mpr hP₂.le),
    ← Real.rpow_natCast (Ideal.absNorm 𝔞 : ℝ) 2, ← Real.rpow_mul hN𝔞,
    show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
    Real.inv_rpow hP₂.le, ← Real.rpow_neg hP₂.le, neg_div]

lemma normFactorScale_inv_pow_inv_eq_normFactor_one (P : PolarizationData F) (c : NarrowClassGroup F)
    {g : ℕ} (hg : Fintype.card (InfinitePlace F) = g) :
    (((normFactorScale P c)⁻¹ ^ g)⁻¹) = normFactor P 1 c := by
  have hg_pos : (0 : ℝ) < (g : ℝ) := by
    rw [← hg]; exact Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  rw [inv_pow, inv_inv]
  unfold normFactorScale normFactor
  rw [hg, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast _ g, ← Real.rpow_mul hpos.le]
  congr 1
  have hg0 : (g : ℝ) ≠ 0 := hg_pos.ne'
  push_cast; field_simp

/-- Rational cancellation of `normFactor P k c` under `(normFactorScale P c)⁻¹` rescaling:
the product equals `(N(P.t c)⁻¹)^k ∈ ℚ_{>0}` (completely `√N`-free for all weights `k`). -/
theorem normFactorScale_inv_pow_inv_mul_normFactor (P : PolarizationData F) (c : NarrowClassGroup F)
    {g : ℕ} (hg : Fintype.card (InfinitePlace F) = g) (k : ℕ) :
    ((((normFactorScale P c)⁻¹ ^ g)⁻¹) ^ k) * normFactor P (k : ℤ) c =
      (((FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℂ)⁻¹) ^ k := by
  have hpos : (0 : ℝ) < FractionalIdeal.absNorm (P.t c : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  rw [normFactorScale_inv_pow_inv_eq_normFactor_one P c hg]
  unfold normFactor
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ratCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow]
  congr 1
  rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos,
    ← Real.rpow_neg_one, ← Real.rpow_natCast _ k, ← Real.rpow_mul hpos.le]
  congr 1; push_cast; ring

theorem automorphyFactor_one_one [NumberField.IsTotallyReal F] (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (1 : GL (Fin 2) F) τ = 1 := by
  simp [automorphyFactor, detNormFactor]

theorem automorphyFactor_one_mul [NumberField.IsTotallyReal F] {γ₁ γ₂ : GL (Fin 2) F}
    (_h₁ : γ₁ ∈ GL2Plus F) (h₂ : γ₂ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 (γ₁ * γ₂) τ =
      automorphyFactor 1 γ₁ (γ₂ • τ) * automorphyFactor 1 γ₂ τ := by
  have hdet : detNormFactor 1 (γ₁ * γ₂) = detNormFactor 1 γ₁ * detNormFactor 1 γ₂ := by
    unfold detNormFactor
    rw [← Complex.ofReal_mul]; congr 1
    simp only [map_mul, Units.val_mul, Rat.cast_mul, abs_mul]
    exact Real.mul_rpow (abs_nonneg _) (abs_nonneg _)
  have hden (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w (γ₁ * γ₂)) (τ w) =
        UpperHalfPlane.denom (toGLReal w γ₁) ((γ₂ • τ) w) *
          UpperHalfPlane.denom (toGLReal w γ₂) (τ w) := by
    rw [map_mul, smul_apply,
      UpperHalfPlane.denom_cocycle (toGLReal w γ₁) (toGLReal w γ₂) (τ w).im_ne_zero,
      ← UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos h₂ w)]
  unfold automorphyFactor
  rw [hdet]
  have hprod : ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w (γ₁ * γ₂)) (τ w)) ^ (-(1 : ℤ)) =
      (∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ₁) ((γ₂ • τ) w)) ^ (-(1 : ℤ))) *
        ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ₂) (τ w)) ^ (-(1 : ℤ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [hden w, zpow_neg_one, zpow_neg_one, zpow_neg_one, mul_inv]
  rw [hprod]; ring

theorem automorphyFactor_one_inv [NumberField.IsTotallyReal F] {γ : GL (Fin 2) F}
    (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    automorphyFactor 1 γ⁻¹ τ = (automorphyFactor 1 γ (γ⁻¹ • τ))⁻¹ := by
  have h1 := automorphyFactor_one_mul hγ (inv_mem hγ) τ
  rw [mul_inv_cancel, automorphyFactor_one_one] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

/-- **Exact cross-polarization rescaling & automorphy factor match:**
for `v ∈ L(P.t c₁) ↔ v ᵥ* γ⁻¹ ∈ 𝔞 • L(P.t c₂)`, the rescaled determinant factor on `c₂` equals
the rescaled `automorphyFactor 1 γ⁻¹ τ` on `c₁`. -/
theorem cross_automorphyFactor_inv_eq [NumberField.IsTotallyReal F]
    (P : PolarizationData F) {c₁ c₂ : NarrowClassGroup F}
    {g : ℕ} (hg : Fintype.card (InfinitePlace F) = g)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) {𝔞 : Ideal (𝓞 F)} (_h𝔞 : 𝔞 ≠ ⊥)
    (hlat : ∀ v : Fin 2 → F,
      v ∈ polarizationLattice ((P.t c₁) : FractionalIdeal (𝓞 F)⁰ F) ↔
        v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F) ∈
          𝔞 • polarizationLattice ((P.t c₂) : FractionalIdeal (𝓞 F)⁰ F))
    (τ : HilbertHalfSpace F) :
    (((normFactorScale P c₂)⁻¹ ^ g)⁻¹) * (Ideal.absNorm 𝔞 : ℂ) *
        ((rmMoebiusMap 1 γ (γ⁻¹ • τ)).toLinearMap.det)⁻¹ =
      (((normFactorScale P c₁)⁻¹ ^ g)⁻¹) * automorphyFactor 1 γ⁻¹ τ := by
  have hP₁ : (0 : ℝ) < FractionalIdeal.absNorm (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) := by
    exact_mod_cast lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg _)
      (Ne.symm (FractionalIdeal.absNorm_eq_zero_iff.not.mpr (Units.ne_zero _)))
  have hprod_inv :
      ((rmMoebiusMap 1 γ (γ⁻¹ • τ)).toLinearMap.det)⁻¹ =
        ∏ w : InfinitePlace F, (UpperHalfPlane.denom (toGLReal w γ⁻¹) (τ w)) ^ (-(1 : ℤ)) := by
    have hmul := automorphyFactor_one_mul hγ (inv_mem hγ) τ
    rw [mul_inv_cancel, automorphyFactor_one_one] at hmul
    have hden_one (w : InfinitePlace F) :
        UpperHalfPlane.denom (toGLReal w γ) ((γ⁻¹ • τ) w) *
          UpperHalfPlane.denom (toGLReal w γ⁻¹) (τ w) = 1 := by
      have hc := (UpperHalfPlane.denom_cocycle (toGLReal w γ) (toGLReal w γ⁻¹) (τ w).im_ne_zero).symm
      rw [← UpperHalfPlane.coe_smul_of_det_pos (toGLReal_det_pos (inv_mem hγ) w),
        ← map_mul, mul_inv_cancel, map_one] at hc
      simpa [UpperHalfPlane.denom, smul_apply] using hc
    rw [det_rmMoebiusMap_one_eq, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [inv_inv, zpow_neg_one]
    exact eq_inv_of_mul_eq_one_left (hden_one w)
  have hcancel :
      normFactor P 1 c₁ *
        ((((FractionalIdeal.absNorm (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          ((1 : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    unfold normFactor
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]; congr 1
    rw [← Real.rpow_add hP₁]; norm_num
  rw [normFactorScale_inv_pow_inv_eq_normFactor_one P c₂ hg,
    normFactorScale_inv_pow_inv_eq_normFactor_one P c₁ hg,
    automorphyFactor, detNormFactor_one_inv_of_cross_lattice hlat, ← hprod_inv]
  have hnf2 : normFactor P 1 c₂ =
      ((((FractionalIdeal.absNorm (P.t c₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
        (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    unfold normFactor; simp
  rw [hnf2]
  calc ((((FractionalIdeal.absNorm (P.t c₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(1 : ℝ) / 2) : ℝ) : ℂ) * (Ideal.absNorm 𝔞 : ℂ) *
        ((rmMoebiusMap 1 γ (γ⁻¹ • τ)).toLinearMap.det)⁻¹
      = (normFactor P 1 c₁ *
          ((((FractionalIdeal.absNorm (P.t c₁ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
            ((1 : ℝ) / 2) : ℝ) : ℂ)) *
        (((((FractionalIdeal.absNorm (P.t c₂ : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ^
          (-(1 : ℝ) / 2) : ℝ) : ℂ) * (Ideal.absNorm 𝔞 : ℂ) *
          ((rmMoebiusMap 1 γ (γ⁻¹ • τ)).toLinearMap.det)⁻¹) := by
        rw [hcancel, one_mul]
    _ = _ := by ring

end CrossAutomorphy

end Lib.HilbertModularForms.Silliman.ConstTerm.GlobalEval
