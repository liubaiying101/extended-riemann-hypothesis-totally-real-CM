module

public import Lib.HilbertModularForms.Geometry.Engine.RMArcSpanningCoords
import Lib.HilbertModularForms.Silliman.ConstTerm.RMFiberIsogeny
import Lib.Shimura.ArcExtension
import Mathlib.Tactic.Lemma

/-!
# Möbius Isogeny Pairs for Arbitrary `γ ∈ GL₂⁺(F)`

Constructs `rmMoebiusMap` and proves `exists_rm_moebius_isogeny_pair`: for any two concrete RM
universal abelian families `X₁, X₂`, any `γ ∈ GL₂⁺(F)`, and any `τ : HilbertHalfSpace F`, produces
algebraic `𝓞_F`-linear isogenies
`φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ))` and `φ_dual` with
`φ ≫ φ_dual = M_ker • 𝟙`, `φ_dual ≫ φ = M_ker • 𝟙`, and the exact `Pic` identity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory
  NumberField NumberField.InfinitePlace Over TauCeti.HilbertModular
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ThetaTori New.Variety
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertModularForms.Silliman.ConstTerm

section MoebiusIsogeny

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Diagonal `ℂ`-linear Möbius map `z ↦ (s_w / denom(γ_w, τ_w)) · z_w` from `V_F` to `V_F`. -/
def rmMoebiusMap (s : F) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F) :
    RMComplexSpace F →L[ℂ] RMComplexSpace F :=
  ContinuousLinearMap.pi fun w ↦
    ((realEmb w s : ℂ) / UpperHalfPlane.denom (toGLReal w γ) (τ w)) •
      ContinuousLinearMap.proj (R := ℂ) w

lemma rmMoebiusMap_smul (s : F) (γ : GL (Fin 2) F) (τ : HilbertHalfSpace F)
    (d : 𝓞 F) (z : RMComplexSpace F) :
    rmMoebiusMap s γ τ (rmIntAction d z) = rmIntAction d (rmMoebiusMap s γ τ z) := by
  ext w; simp [rmMoebiusMap, rmIntAction]; ring

lemma rmMoebiusMap_rmPeriodMap (s : F) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (τ : HilbertHalfSpace F) (v : Fin 2 → F) :
    rmMoebiusMap s γ τ (rmPeriodMap τ v) =
      rmPeriodMap (γ • τ) (s • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F))) := by
  ext w
  have hden : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero _ _
  have hdet : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
  have hcoe : (((γ • τ) w : UpperHalfPlane) : ℂ) =
      UpperHalfPlane.num (toGLReal w γ) (τ w) / UpperHalfPlane.denom (toGLReal w γ) (τ w) :=
    UpperHalfPlane.coe_smul_of_det_pos hdet (τ w)
  let u : Fin 2 → F := v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  have hmul : u ᵥ* (γ : Matrix (Fin 2) (Fin 2) F) = v := by
    dsimp only [u]; rw [Matrix.vecMul_vecMul]; simp
  have h0 : u 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 0 +
      u 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 0 = v 0 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hmul 0
  have h1 : u 0 * (γ : Matrix (Fin 2) (Fin 2) F) 0 1 +
      u 1 * (γ : Matrix (Fin 2) (Fin 2) F) 1 1 = v 1 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hmul 1
  have hnum0 : (realEmb w (u 0) : ℂ) * (realEmb w (γ 0 0) : ℂ) +
      (realEmb w (u 1) : ℂ) * (realEmb w (γ 1 0) : ℂ) = (realEmb w (v 0) : ℂ) := by
    exact_mod_cast (by simpa [map_add, map_mul] using congrArg (realEmb w) h0)
  have hnum1 : (realEmb w (u 0) : ℂ) * (realEmb w (γ 0 1) : ℂ) +
      (realEmb w (u 1) : ℂ) * (realEmb w (γ 1 1) : ℂ) = (realEmb w (v 1) : ℂ) := by
    exact_mod_cast (by simpa [map_add, map_mul] using congrArg (realEmb w) h1)
  change ((realEmb w s : ℂ) / UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
      ((realEmb w (v 0) : ℂ) * (τ w : ℂ) + (realEmb w (v 1) : ℂ)) =
    (realEmb w (s * u 0) : ℂ) * (((γ • τ) w : UpperHalfPlane) : ℂ) + (realEmb w (s * u 1) : ℂ)
  rw [hcoe, map_mul, map_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    div_mul_eq_mul_div, ← mul_div_assoc, div_eq_iff hden, add_mul,
    div_mul_cancel₀ _ hden]
  have h_num : UpperHalfPlane.num (toGLReal w γ) (τ w) =
      (realEmb w (γ 0 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ 0 1) : ℂ) := rfl
  have h_den : UpperHalfPlane.denom (toGLReal w γ) (τ w) =
      (realEmb w (γ 1 0) : ℂ) * (τ w : ℂ) + (realEmb w (γ 1 1) : ℂ) := rfl
  rw [h_num, h_den, ← hnum0, ← hnum1]
  ring

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_mul_mem_fractional {J : FractionalIdeal (𝓞 F)⁰ F} (hJ : J ≠ 0) (x : F) :
    ∃ m : ℕ, m ≠ 0 ∧ (m : F) * x ∈ J := by
  obtain ⟨d, hdx⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 F)⁰ ({x} : Finset F)
  obtain ⟨x', hx'⟩ := hdx x (Finset.mem_singleton_self x)
  obtain ⟨y, hyJ, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show (J : Submodule (𝓞 F) F) ≠ ⊥ from fun hbot ↦
      hJ (FractionalIdeal.coeToSubmodule_injective (hbot.trans FractionalIdeal.coeToSubmodule_zero.symm)))
  obtain ⟨dy, hdy'⟩ := IsLocalization.exist_integer_multiples_of_finset (𝓞 F)⁰ ({y} : Finset F)
  obtain ⟨y', hy'⟩ := hdy' y (Finset.mem_singleton_self y)
  have hdy_ne : algebraMap (𝓞 F) F (dy : 𝓞 F) ≠ 0 := by
    have : ((dy : 𝓞 F) : F) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp dy.2
    exact this
  have hy'_ne : y' ≠ 0 := fun h0 ↦ hy0 (by
    have := hy'; rw [h0, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hdy_ne)
  have hd_ne : (d : 𝓞 F) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.2
  obtain ⟨m, c', hm0, hcm⟩ := exists_nat_dvd_of_ne_zero (mul_ne_zero hd_ne hy'_ne)
  refine ⟨m, hm0, ?_⟩
  have h_eq : (m : F) * x = ((c' * x' * (dy : 𝓞 F) : 𝓞 F) : F) * y := by
    have h1 : ((d : 𝓞 F) : F) * x = (x' : F) := by simpa [Algebra.smul_def] using hx'.symm
    have h2 : ((dy : 𝓞 F) : F) * y = (y' : F) := by simpa [Algebra.smul_def] using hy'.symm
    have h3 : (c' : F) * (((d : 𝓞 F) : F) * (y' : F)) = (m : F) := by exact_mod_cast hcm
    calc (m : F) * x = (c' : F) * (((d : 𝓞 F) : F) * (y' : F)) * x := by rw [h3]
      _ = (c' : F) * (((d : 𝓞 F) : F) * x) * (y' : F) := by ring
      _ = (c' : F) * (x' : F) * (((dy : 𝓞 F) : F) * y) := by rw [h1, h2]
      _ = ((c' * x' * (dy : 𝓞 F) : 𝓞 F) : F) * y := by push_cast; ring
  rw [h_eq]
  exact (J : Submodule (𝓞 F) F).smul_mem (c' * x' * (dy : 𝓞 F)) hyJ

omit [NumberField.IsTotallyReal F] in
private lemma exists_nat_mul_mem_polarizationLattice
    (P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (γ : GL (Fin 2) F) :
    ∃ s : ℕ, s ≠ 0 ∧ ∀ v ∈ polarizationLattice (P₁ : FractionalIdeal (𝓞 F)⁰ F),
      (s : F) • (v ᵥ* (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)) ∈
        polarizationLattice (P₂ : FractionalIdeal (𝓞 F)⁰ F) := by
  let L₁ := (P₁ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  let L₂ := (P₂ : FractionalIdeal (𝓞 F)⁰ F)⁻¹ * FractionalIdeal.dual ℤ ℚ 1
  have h1_ne : (1 : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := one_ne_zero
  have hL2_ne : L₂ ≠ 0 := mul_ne_zero (inv_ne_zero (Units.ne_zero P₂)) (by
    intro h0; exact one_ne_zero (FractionalIdeal.dual_eq_zero_iff.mp h0))
  obtain ⟨cL1, hcL1_ne, hcL1⟩ := L₁.isFractional
  obtain ⟨mL1, rL1, hmL1, hcmL1⟩ :=
    exists_nat_dvd_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hcL1_ne)
  let M : Matrix (Fin 2) (Fin 2) F := (γ⁻¹ : Matrix (Fin 2) (Fin 2) F)
  obtain ⟨m00, hm00, h00⟩ := exists_nat_mul_mem_fractional h1_ne (M 0 0)
  obtain ⟨m01, hm01, h01⟩ := exists_nat_mul_mem_fractional hL2_ne (M 0 1)
  obtain ⟨m10, hm10, h10⟩ := exists_nat_mul_mem_fractional h1_ne (M 1 0)
  obtain ⟨m11, hm11, h11⟩ := exists_nat_mul_mem_fractional hL2_ne (M 1 1)
  let s : ℕ := mL1 * m00 * m01 * m10 * m11
  refine ⟨s, by positivity, fun v hv ↦ ?_⟩
  obtain ⟨hv0, hv1⟩ := mem_polarizationLattice.mp hv
  have hv1_int : (mL1 : F) * v 1 ∈ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
    obtain ⟨b, hb⟩ := hcL1 (v 1) hv1
    have hcm : (rL1 : F) * (cL1 : F) = (mL1 : F) := by exact_mod_cast hcmL1
    rw [Algebra.smul_def] at hb
    rw [← hcm, mul_assoc, ← hb]
    exact (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mpr ⟨rL1 * b, by push_cast; ring⟩
  refine mem_polarizationLattice.mpr ⟨?_, ?_⟩
  · have h_eq : ((s : F) • (v ᵥ* M)) 0 =
        ((mL1 * m01 * m10 * m11 : ℕ) : F) * (v 0 * ((m00 : F) * M 0 0)) +
        ((m00 * m01 * m11 : ℕ) : F) * (((mL1 : F) * v 1) * ((m10 : F) * M 1 0)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, s]
      push_cast; ring
    rw [h_eq]
    refine ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).add_mem ?_ ?_
    · simpa [Algebra.smul_def] using ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
        ((mL1 * m01 * m10 * m11 : ℕ) : 𝓞 F) (by simpa using FractionalIdeal.mul_mem_mul hv0 h00)
    · simpa [Algebra.smul_def] using ((1 : FractionalIdeal (𝓞 F)⁰ F) : Submodule (𝓞 F) F).smul_mem
        ((m00 * m01 * m11 : ℕ) : 𝓞 F) (by simpa using FractionalIdeal.mul_mem_mul hv1_int h10)
  · have h_eq : ((s : F) • (v ᵥ* M)) 1 =
        ((mL1 * m00 * m10 * m11 : ℕ) : F) * (v 0 * ((m01 : F) * M 0 1)) +
        ((m00 * m01 * m10 : ℕ) : F) * (((mL1 : F) * v 1) * ((m11 : F) * M 1 1)) := by
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.vecMul, dotProduct, Fin.sum_univ_two, s]
      push_cast; ring
    rw [h_eq]
    refine (L₂ : Submodule (𝓞 F) F).add_mem ?_ ?_
    · simpa [Algebra.smul_def] using (L₂ : Submodule (𝓞 F) F).smul_mem
        ((mL1 * m00 * m10 * m11 : ℕ) : 𝓞 F) (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hv0 h01)
    · simpa [Algebra.smul_def] using (L₂ : Submodule (𝓞 F) F).smul_mem
        ((m00 * m01 * m10 : ℕ) : 𝓞 F) (by simpa [one_mul] using FractionalIdeal.mul_mem_mul hv1_int h11)

private lemma exists_nat_rmAutomorphyForm_moebius
    {e₁ e₂ : F} (he₁ : NumberField.IsTotallyPositive e₁) (he₂ : NumberField.IsTotallyPositive e₂)
    {N₁ N₂ : ℕ} (hN₁ : N₁ ≠ 0) (hN₂ : N₂ ≠ 0) {s : ℕ} (hs : s ≠ 0)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (q : ℕ) (a : 𝓞 F), q ≠ 0 ∧ NumberField.IsTotallyPositive (a : F) ∧
      ∀ u v : RMComplexSpace F,
        (q : ℝ) * (rmAutomorphyForm e₂ N₂ (γ • τ)).riemannForm
            (rmMoebiusMap (s : F) γ τ u) (rmMoebiusMap (s : F) γ τ v) =
          (rmAutomorphyForm e₁ N₁ τ).riemannForm (rmIntAction a u) v := by
  let lam : F := ((N₂ : F) * e₂ * (s : F) ^ 2) / ((N₁ : F) * e₁ * (γ.det : F))
  have hlam_pos : NumberField.IsTotallyPositive lam := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have h1 : 0 < realEmb w e₁ := NumberField.isTotallyPositive_iff.mp he₁ w hw
    have h2 : 0 < realEmb w e₂ := NumberField.isTotallyPositive_iff.mp he₂ w hw
    have hd : 0 < realEmb w (γ.det : F) :=
      NumberField.isTotallyPositive_iff.mp (mem_GL2Plus_iff.mp hγ) w hw
    have hN1' : (0 : ℝ) < N₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₁)
    have hN2' : (0 : ℝ) < N₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₂)
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    change 0 < realEmb w lam
    simp only [lam, map_div₀, map_mul, map_pow, map_natCast]
    positivity
  obtain ⟨q, hq0, hq_mem⟩ :=
    exists_nat_mul_mem_fractional (one_ne_zero (α := FractionalIdeal (𝓞 F)⁰ F)) lam
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).mp hq_mem
  have ha_pos : NumberField.IsTotallyPositive (a : F) := by
    rw [NumberField.isTotallyPositive_iff]
    intro w hw
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq0)
    have hl : 0 < realEmb w lam := NumberField.isTotallyPositive_iff.mp hlam_pos w hw
    change 0 < realEmb w (algebraMap (𝓞 F) F a)
    rw [ha, map_mul, map_natCast]
    exact mul_pos hq_pos hl
  refine ⟨q, a, hq0, ha_pos, fun u v ↦ ?_⟩
  have hform (x y : RMComplexSpace F) :
      ((q : ℝ) : ℂ) * rmAutomorphyForm e₂ N₂ (γ • τ)
          (rmMoebiusMap (s : F) γ τ x) (rmMoebiusMap (s : F) γ τ y) =
        rmAutomorphyForm e₁ N₁ τ (rmIntAction a x) y := by
    simp only [rmAutomorphyForm_apply, rmMoebiusMap, rmIntAction, ContinuousLinearMap.pi_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hdet_pos : 0 < ((toGLReal w γ).det : ℝ) := toGLReal_det_pos hγ w
    have hdet_eq : ((toGLReal w γ).det : ℝ) = realEmb w (γ.det : F) := by
      change ((realEmb w).mapMatrix (γ : Matrix (Fin 2) (Fin 2) F)).det =
        realEmb w (γ : Matrix (Fin 2) (Fin 2) F).det
      rw [RingHom.map_det]
    have him : ((γ • τ) w).im =
        realEmb w (γ.det : F) * (τ w).im /
          Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) := by
      rw [smul_apply, UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hdet_pos, hdet_eq]
    have hden_ne : UpperHalfPlane.denom (toGLReal w γ) (τ w) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero _ _
    have hden_conj_ne : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hden_ne
    have hns_ne : (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Complex.normSq_pos.mpr hden_ne).ne'
    have hns_eq : starRingEnd ℂ (UpperHalfPlane.denom (toGLReal w γ) (τ w)) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) =
        (Complex.normSq (UpperHalfPlane.denom (toGLReal w γ) (τ w)) : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have htau_ne : ((τ w).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (τ w).im_pos.ne'
    have he1_ne : (realEmb w e₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (NumberField.isTotallyPositive_iff.mp he₁ w (IsTotallyReal.isReal w)).ne'
    have hdet_ne : (realEmb w (γ.det : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hdet_eq ▸ hdet_pos).ne'
    have hN1_ne : (N₁ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN₁
    have ha_w : (realEmb w (a : F) : ℂ) =
        (q : ℂ) * (((N₂ : ℂ) * (realEmb w e₂ : ℂ) * (s : ℂ) ^ 2) /
          ((N₁ : ℂ) * (realEmb w e₁ : ℂ) * (realEmb w (γ.det : F) : ℂ))) := by
      have h1 := congrArg (realEmb w) ha
      simp only [lam, map_mul, map_div₀, map_pow, map_natCast] at h1
      exact_mod_cast h1
    rw [him, map_mul, map_div₀, map_mul, Complex.conj_ofReal, map_natCast, Complex.conj_ofReal,
      ha_w]
    push_cast
    field_simp [hden_ne, hden_conj_ne, htau_ne, he1_ne, hdet_ne, hN1_ne, hns_ne]
    rw [← hns_eq]
    ring
  rw [New.riemannForm_def, New.riemannForm_def, ← mul_div_assoc, ← Complex.im_ofReal_mul, mul_sub,
    hform u v, hform v u, rmAutomorphyForm_rmIntAction_adj e₁ N₁ τ a v u]

/-- Full Möbius isogeny pair `(φ, φ_dual)` between `X₁.fiber (X₁.ηU τ)` and
`X₂.fiber (X₂.ηU (γ • τ))` for ANY `γ ∈ GL₂⁺(F)`, with `φ ≫ φ_dual = M_ker • 𝟙`,
`φ_dual ≫ φ = M_ker • 𝟙`, and the exact `Pic` identity. -/
theorem exists_rm_moebius_isogeny_pair
    {P₁ P₂ : (FractionalIdeal (𝓞 F)⁰ F)ˣ} {p0₁ p0₂ : ℕ} {e₁ e₂ : F}
    {he₁ : IsOddPolChoice P₁ p0₁ e₁} {he₂ : IsOddPolChoice P₂ p0₂ e₂}
    {n₁ r₁ n₂ r₂ : ℕ} {hn₁ : Odd n₁} {hr₁ : Odd r₁} {hr3₁ : 3 ≤ r₁} (hpad₁ : RMHasPadding F r₁ 1)
    {hn₂ : Odd n₂} {hr₂ : Odd r₂} {hr3₂ : 3 ≤ r₂} (hpad₂ : RMHasPadding F r₂ 1) {i₁ i₂ : ℕ}
    [Fintype (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁))]
    [Finite (RMLevelIndex P₁ e₁ (r₁ ^ i₁ * (r₁ * r₁ * n₁)))]
    [Fintype (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂))]
    [Finite (RMLevelIndex P₂ e₂ (r₂ ^ i₂ * (r₂ * r₂ * n₂)))]
    {O : Type} [CommRing O] [IsNoetherianRing O] {ιO : O →+* ℂ}
    (hT₁ : IsUnit (Nat.card (RMLevelIndex P₁ e₁ (r₁ * r₁ * n₁)) : O))
    (hT₂ : IsUnit (Nat.card (RMLevelIndex P₂ e₂ (r₂ * r₂ * n₂)) : O))
    {C₁ : RMLevelClosure P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO}
    {C₂ : RMLevelClosure P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO}
    (X₁ : RMConcreteFamily P₁ he₁ hn₁ hr₁ (by omega) i₁ ιO C₁)
    (X₂ : RMConcreteFamily P₂ he₂ hn₂ hr₂ (by omega) i₂ ιO C₂)
    {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F) (τ : HilbertHalfSpace F) :
    ∃ (φ : X₁.fiber (X₁.ηU τ) ⟶ X₂.fiber (X₂.ηU (γ • τ)))
      (φ_dual : X₂.fiber (X₂.ηU (γ • τ)) ⟶ X₁.fiber (X₁.ηU τ))
      (M_ker q : ℕ) (a : 𝓞 F),
      M_ker ≠ 0 ∧ q ≠ 0 ∧ IsAdditive φ ∧ IsAdditive φ_dual ∧
      (∀ d : 𝓞 F, (d • 𝟙 (X₁.fiber (X₁.ηU τ))) ≫ φ = φ ≫ (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))))) ∧
      (∀ d : 𝓞 F,
        (d • 𝟙 (X₂.fiber (X₂.ηU (γ • τ)))) ≫ φ_dual = φ_dual ≫ (d • 𝟙 (X₁.fiber (X₁.ηU τ)))) ∧
      φ ≫ φ_dual = M_ker • 𝟙 (X₁.fiber (X₁.ηU τ)) ∧
      φ_dual ≫ φ = M_ker • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) ∧
      (4 * q) • ((X₂.fiberBundle (X₂.ηU (γ • τ))).picClass.pull φ.left) +
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull (a • 𝟙 (X₁.fiber (X₁.ηU τ))).left) +
        2 • (X₁.fiberBundle (X₁.ηU τ)).picClass =
        2 • ((X₁.fiberBundle (X₁.ηU τ)).picClass.pull
          ((a + 1) • 𝟙 (X₁.fiber (X₁.ηU τ))).left) := by
  have hN1_0 : r₁ * r₁ * n₁ ≠ 0 := mul_ne_zero (mul_ne_zero hr₁.pos.ne' hr₁.pos.ne') hn₁.pos.ne'
  have hN2_0 : r₂ * r₂ * n₂ ≠ 0 := mul_ne_zero (mul_ne_zero hr₂.pos.ne' hr₂.pos.ne') hn₂.pos.ne'
  have hγ_inv : γ⁻¹ ∈ GL2Plus F := (GL2Plus F).inv_mem hγ
  obtain ⟨s₁, hs₁, hs₁_lat⟩ := exists_nat_mul_mem_polarizationLattice P₁ P₂ γ
  obtain ⟨s₂, hs₂, hs₂_lat⟩ := exists_nat_mul_mem_polarizationLattice P₂ P₁ γ⁻¹
  obtain ⟨q₁, a₁, hq₁, ha₁_pos, hriem₁⟩ :=
    exists_nat_rmAutomorphyForm_moebius he₁.2.1 he₂.2.1 hN1_0 hN2_0 hs₁ hγ τ
  obtain ⟨q₂, a₂, hq₂, ha₂_pos, hriem₂⟩ :=
    exists_nat_rmAutomorphyForm_moebius he₂.2.1 he₁.2.1 hN2_0 hN1_0 hs₂ hγ_inv (γ • τ)
  have hF1_lat : ∀ l ∈ rmLattice P₁ τ, rmMoebiusMap (s₁ : F) γ τ l ∈ rmLattice P₂ (γ • τ) := by
    rintro _ ⟨v, hv, rfl⟩; rw [rmMoebiusMap_rmPeriodMap _ hγ]; exact ⟨_, hs₁_lat v hv, rfl⟩
  have hF2_lat : ∀ l ∈ rmLattice P₂ (γ • τ),
      rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) l ∈ rmLattice P₁ τ := by
    rintro _ ⟨v, hv, rfl⟩
    have h := rmMoebiusMap_rmPeriodMap (s₂ : F) hγ_inv (γ • τ) v
    rw [inv_smul_smul] at h
    rw [h]; exact ⟨_, hs₂_lat v hv, rfl⟩
  obtain ⟨φ, hφ_add, hφ_lin, hφ_exp, hφ_pic⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₁) hpad₁ hT₁ X₁ X₂ τ (γ • τ)
      (rmMoebiusMap (s₁ : F) γ τ) hF1_lat (rmMoebiusMap_smul _ _ _) hq₁ ha₁_pos hriem₁
  obtain ⟨φ_dual, hφd_add, hφd_lin, hφd_exp, -⟩ :=
    exists_rm_fiber_isogeny_of_linear (hr3₁ := hr3₂) hpad₂ hT₂ X₂ X₁ (γ • τ) τ
      (rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ)) hF2_lat (rmMoebiusMap_smul _ _ _) hq₂ ha₂_pos
      (by simpa [inv_smul_smul] using hriem₂)
  have h_cocycle (w : InfinitePlace F) :
      UpperHalfPlane.denom (toGLReal w γ⁻¹) ((γ • τ) w) *
        UpperHalfPlane.denom (toGLReal w γ) (τ w) = 1 := by
    have hσ : UpperHalfPlane.σ (toGLReal w γ) = .refl ℝ ℂ := by
      rw [UpperHalfPlane.σ, ite_eq_left (toGLReal_det_pos hγ w)]
    have hc := UpperHalfPlane.denom_cocycle_σ (toGLReal w γ⁻¹) (toGLReal w γ) (τ w)
    rw [← map_mul, inv_mul_cancel, map_one, UpperHalfPlane.denom_one, hσ,
      ContinuousAlgEquiv.refl_apply] at hc
    exact hc.symm
  have h_comp1 (z : RMComplexSpace F) :
      rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) (rmMoebiusMap (s₁ : F) γ τ z) = (s₁ * s₂) • z := by
    ext w
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, map_natCast, Complex.ofReal_natCast,
      nsmul_eq_mul, Nat.cast_mul]
    rw [← mul_assoc, div_mul_div_comm, h_cocycle w, div_one]; ring
  have h_comp2 (z : RMComplexSpace F) :
      rmMoebiusMap (s₁ : F) γ τ (rmMoebiusMap (s₂ : F) γ⁻¹ (γ • τ) z) = (s₁ * s₂) • z := by
    ext w
    simp only [rmMoebiusMap, ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, map_natCast, Complex.ofReal_natCast,
      nsmul_eq_mul, Nat.cast_mul]
    rw [← mul_assoc, div_mul_div_comm, mul_comm (UpperHalfPlane.denom (toGLReal w γ) _),
      h_cocycle w, div_one]
  have hunit {X : Over (Spec (.of ℂ))} (x : 𝟙_ (Over (Spec (.of ℂ))) ⟶ X) :
      toUnit (Over.mk ValuativeArc.genericPt) ≫ x = x := by
    apply OverMorphism.ext; simp [ValuativeArc.genericPt]
  have h12 : φ ≫ φ_dual = (s₁ * s₂) • 𝟙 (X₁.fiber (X₁.ηU τ)) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₁.u τ).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφ_exp, hφd_exp, h_comp1, map_nsmul, comp_nsmul, Category.comp_id]
  have h21 : φ_dual ≫ φ = (s₁ * s₂) • 𝟙 (X₂.fiber (X₂.ηU (γ • τ))) := by
    refine (isSeparatingFamily_atGeneric_of_surjective (X₂.u (γ • τ)).surjective).hom_ext fun z ↦ ?_
    simp_rw [hunit]
    rw [← Category.assoc, hφd_exp, hφ_exp, h_comp2, map_nsmul, comp_nsmul, Category.comp_id]
  exact ⟨φ, φ_dual, s₁ * s₂, q₁, a₁, mul_ne_zero hs₁ hs₂, hq₁, hφ_add, hφd_add, hφ_lin, hφd_lin,
    h12, h21, hφ_pic⟩

end MoebiusIsogeny

end Lib.HilbertModularForms.Silliman.ConstTerm
