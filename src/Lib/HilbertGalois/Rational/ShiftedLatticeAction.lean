module

public import Lib.HilbertGalois.Rational.KernelTransportDefs
public import Lib.HilbertGalois.Rational.ShiftedKernelDefs
import Lib.HilbertGalois.Rational.KernelCharProps
import Lib.HilbertGalois.Rational.KernelConvergence
import Lib.HilbertGalois.Rational.KernelGammaAction
import Lib.HilbertGalois.Rational.KernelLiftSeries
import Lib.HilbertGalois.Rational.KernelOmegaAtInfty
import Lib.HilbertGalois.Rational.KernelOmegaMAutomorphy
import Lib.HilbertGalois.Rational.KernelOmegaSeries
import Lib.HilbertGalois.Rational.KernelPolyProps
import Lib.HilbertGalois.Rational.KernelWeightInvariance
import Lib.HilbertGalois.Rational.RealQuadDifferent
import Lib.HilbertGalois.Rational.RealQuadOddNarrowClass
import Lib.HilbertGalois.Rational.ShiftedBasis
import Lib.HilbertGalois.Rational.ShiftedFiberEquiv
import Lib.HilbertGalois.Rational.SquareClassMatrixProps
import Lib.HilbertModularForms.Analytic.Components
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Action of `γ_c⁻¹` on the theta-kernel lattice and `shiftedOmega`
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain Module NumberField Lib.HilbertModularForms UpperHalfPlane
  TauCeti.GlobalNumberFields
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.Rational

/-- `shiftedBasisElem d 𝔟` is a `ℤ`-basis of `shiftedSqConjIdeal d 𝔟` with
`shiftedBasisElem d 𝔟 j = B · √d · β_j'`. -/
theorem shiftedBasisElem_spec {d : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (𝔟 : (Ideal (𝓞 (realQuadField d)))⁰) :
    (∀ j, (shiftedBasisElem d 𝔟 j : realQuadField d) =
        (Ideal.absNorm 𝔟.1 : realQuadField d) * realQuadSqrtMem d *
          quadGalAut d (basisOfFractionalIdeal (realQuadField d) (shiftedPeriod d 𝔟) j) ∧
        shiftedBasisElem d 𝔟 j ∈ shiftedSqConjIdeal d 𝔟) ∧
      (∀ y : 𝓞 (realQuadField d), y ∈ shiftedSqConjIdeal d 𝔟 ↔
        ∃! c : Free.ChooseBasisIndex ℤ
            (shiftedPeriod d 𝔟 : FractionalIdeal (𝓞 (realQuadField d))⁰ (realQuadField d)) → ℤ,
          y = ∑ j, (c j : 𝓞 (realQuadField d)) * shiftedBasisElem d 𝔟 j) :=
  shiftedBasisElem_spec_aux hd8 𝔟

private lemma shiftedTerm_eq {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    [NumberField.IsTotallyReal (realQuadField d)] (𝔫 : (Ideal (𝓞 ℚ))⁰) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d), ∃ b, b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) (m : ℕ) :
    let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    let γ := squareClassMatrix d 𝔫' hsurj c
    ∃ e : kernelFiber d 𝔫 ψ m ≃ shiftedFiber d 𝔫 ψ 𝔟 m,
      ∀ z (X : kernelFiber d 𝔫 ψ m),
        charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z * kernelTerm d k 𝔫 ψ X.1 (γ⁻¹ • z) =
          ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * shiftedTerm d k 𝔫 ψ 𝔟 (e X).1 (scaleByAbsNormInv d 𝔟 z) := by
  have hd : d.Prime := Fact.out
  have hγinv_det : ((squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹).det = 1 := by
    simp only [map_inv]; rw [(squareClassMatrix_spec d (liftLevel d (dLevel d 𝔫)) hsurj c).1, inv_one]
  have hγinv_pos : (squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹ ∈ GL2Plus (realQuadField d) :=
    (GL2Plus (realQuadField d)).inv_mem (squareClassMatrix_spec d (liftLevel d (dLevel d 𝔫)) hsurj c).2.1
  obtain ⟨e, hmat, hwt⟩ := shiftedFiber_equiv hd8 𝔫 ψ hsurj c m
  refine ⟨e, fun z X ↦ ?_⟩
  let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
  let γ := squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c
  have hdetN : detNormFactor (k : ℤ) γ⁻¹ = 1 := by
    rw [detNormFactor]
    have hdet1 : (γ⁻¹.det : realQuadField d) = 1 := congrArg Units.val hγinv_det
    rw [hdet1, map_one, Rat.cast_one, abs_one, Real.one_rpow, Complex.ofReal_one]
  obtain ⟨hne, huniv⟩ := realQuad_places_univ hd
  have hprod : ∏ w : InfinitePlace (realQuadField d), (UpperHalfPlane.denom (toGLReal w γ⁻¹) (z w)) ^ (-(k : ℤ)) =
      (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ⁻¹) (z (realQuadPosPlace d)) : ℂ) ^ (-(k : ℤ)) *
        (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ⁻¹) (z (realQuadNegPlace d)) : ℂ) ^ (-(k : ℤ)) := by rw [huniv, Finset.prod_pair hne]
  have hpoly : (UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ⁻¹) (z (realQuadPosPlace d)) : ℂ) *
      (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ⁻¹) (z (realQuadNegPlace d)) : ℂ) * kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 (γ⁻¹ • z) =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) * kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (e X).1) (scaleByAbsNormInv d 𝔟 z) := by
    change _ * kernelPolyMatrix d (kernelMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1) (γ⁻¹ • z) = _
    have hmatX := hmat X; dsimp only [𝔟, γ] at hmatX ⊢
    rw [kernelPolyMatrix_mobius hd _ hγinv_pos z, Matrix.coe_units_inv, ← hmatX, kernelPolyMatrix_scaledShifted]
  simp only [automorphyFactor, kernelTerm, shiftedTerm]
  rw [hdetN, one_mul, hprod]
  have hpow : ((UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) γ⁻¹) (z (realQuadPosPlace d)) : ℂ) ^ (-(k : ℤ)) *
        (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) γ⁻¹) (z (realQuadNegPlace d)) : ℂ) ^ (-(k : ℤ))) *
        (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 (γ⁻¹ • z)) ^ (-(k : ℤ)) =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
        (kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (e X).1) (scaleByAbsNormInv d 𝔟 z)) ^ (-(k : ℤ)) := by
    rw [← mul_zpow, ← mul_zpow, hpoly, mul_zpow]
  dsimp only [𝔟, γ]
  calc charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 *
        ((UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) (squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹) (z (realQuadPosPlace d)) : ℂ) ^ (-(k : ℤ)) *
          (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) (squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹) (z (realQuadNegPlace d)) : ℂ) ^ (-(k : ℤ))) *
        (kernelWeight d 𝔫 ψ X.1 * (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 ((squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹ • z)) ^ (-(k : ℤ)))
      = (charOnIdeal (liftNebentypus d 𝔫 ψ) (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 * kernelWeight d 𝔫 ψ X.1) *
          (((UpperHalfPlane.denom (toGLReal (realQuadPosPlace d) (squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹) (z (realQuadPosPlace d)) : ℂ) ^ (-(k : ℤ)) *
            (UpperHalfPlane.denom (toGLReal (realQuadNegPlace d) (squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹) (z (realQuadNegPlace d)) : ℂ) ^ (-(k : ℤ))) *
            (kernelPoly d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) X.1 ((squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c)⁻¹ • z)) ^ (-(k : ℤ))) := by ring
    _ = kernelWeight d 𝔫 ψ (e X).1 * (((Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
          (kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1) (e X).1) (scaleByAbsNormInv d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c) z)) ^ (-(k : ℤ))) := by
        dsimp only [𝔟, γ] at hpow; rw [hwt X, hpow]
    _ = _ := by ring

/-- Exact identification `χ'([𝔟_c]) · (ω_m ∣_k γ_c⁻¹)(z) = B^{-k} · ω_{m, 𝔟_c}(z / B)`. -/
theorem slash_gammaInv_kernelOmegaM_eq_shifted {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) {m : ℕ} (hm : 1 ≤ m)
    (z : HilbertHalfSpace (realQuadField d)) :
    let 𝔫' := liftLevel d (dLevel d 𝔫)
    let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    let γ := squareClassMatrix d 𝔫' hsurj c
    charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
        slash (k : ℤ) γ⁻¹ (kernelOmegaM d k 𝔫 ψ m) z =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
        shiftedOmegaM d k 𝔫 ψ 𝔟 m (scaleByAbsNormInv d 𝔟 z) := by
  let _ := hdN; let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c; let γ := squareClassMatrix d 𝔫' hsurj c
  obtain ⟨e, he⟩ := shiftedTerm_eq (k := k) hd8 𝔫 ψ hsurj c m
  have hsum : Summable fun X : kernelFiber d 𝔫 ψ m ↦ kernelTerm d k 𝔫 ψ X.1 (γ⁻¹ • z) :=
    ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm (γ⁻¹ • z)).of_norm
  calc charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * slash (k : ℤ) γ⁻¹ (kernelOmegaM d k 𝔫 ψ m) z
      = (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z) *
          ∑' X : kernelFiber d 𝔫 ψ m, kernelTerm d k 𝔫 ψ X.1 (γ⁻¹ • z) := by rw [slash, kernelOmegaM, mul_assoc]
    _ = ∑' X : kernelFiber d 𝔫 ψ m, (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
          automorphyFactor (k : ℤ) γ⁻¹ z * kernelTerm d k 𝔫 ψ X.1 (γ⁻¹ • z)) := by rw [← hsum.tsum_mul_left]
    _ = ∑' X : kernelFiber d 𝔫 ψ m, ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
          shiftedTerm d k 𝔫 ψ 𝔟 (e X).1 (scaleByAbsNormInv d 𝔟 z) := tsum_congr (he z)
    _ = ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
          ∑' X : kernelFiber d 𝔫 ψ m, shiftedTerm d k 𝔫 ψ 𝔟 (e X).1 (scaleByAbsNormInv d 𝔟 z) := by rw [tsum_mul_left]
    _ = ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * shiftedOmegaM d k 𝔫 ψ 𝔟 m (scaleByAbsNormInv d 𝔟 z) :=
        congrArg (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * ·)
          (e.tsum_eq (fun X : shiftedFiber d 𝔫 ψ 𝔟 m ↦ shiftedTerm d k 𝔫 ψ 𝔟 X.1 (scaleByAbsNormInv d 𝔟 z)))

/-- Absolute summability of `shiftedTerm` and `±X` folding
`ω_{m, 𝔟_c} = ω_{m, 𝔟_c}^{(0)} + 2 · ω_{m, 𝔟_c}^{(+)}` for odd `k ≥ 3` and odd `ψ`. -/
theorem shiftedOmegaM_summable_and_fold {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d)) {m : ℕ} (hm : 1 ≤ m)
    (w : HilbertHalfSpace (realQuadField d)) :
    let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
    Summable (fun X : shiftedFiber d 𝔫 ψ 𝔟 m ↦ ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 w‖) ∧
      shiftedOmegaM d k 𝔫 ψ 𝔟 m w =
        shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w + 2 * shiftedOmegaMPos d k 𝔫 ψ 𝔟 m w := by
  have hd : d.Prime := Fact.out; let _ := hdN; dsimp only
  let 𝔟 := squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c
  let γ := squareClassMatrix d (liftLevel d (dLevel d 𝔫)) hsurj c
  let u : (realQuadField d)ˣ := Units.mk0 (Ideal.absNorm 𝔟.1 : realQuadField d) (Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟))
  let z := diagGLF u 1 • w
  have hzw : scaleByAbsNormInv d 𝔟 z = w := by
    dsimp only [scaleByAbsNormInv, z]
    rw [← mul_smul, show diagGLF u⁻¹ 1 * diagGLF u 1 = 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [diagGLF], one_smul]
  obtain ⟨e, he⟩ := shiftedTerm_eq (k := k) hd8 𝔫 ψ hsurj c m
  have hB_ne : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hnorm_sum : Summable (fun X : shiftedFiber d 𝔫 ψ 𝔟 m ↦ ‖shiftedTerm d k 𝔫 ψ 𝔟 X.1 w‖) := by
    refine (e.summable_iff).mp ?_
    have hker := ((summable_kernelTerm_and_box_bound hd8 hk3 𝔫 ψ).1 hm (γ⁻¹ • z)).mul_left
      ‖((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z‖
    refine hker.congr fun X ↦ ?_
    have hpow : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [← zpow_add₀ hB_ne, add_neg_cancel, zpow_zero]
    have hX : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
          automorphyFactor (k : ℤ) γ⁻¹ z * kernelTerm d k 𝔫 ψ X.1 (γ⁻¹ • z)) =
        shiftedTerm d k 𝔫 ψ 𝔟 (e X).1 w := by
      have h0 := congrArg (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * ·) (he z X)
      dsimp only [𝔟, γ] at h0 hpow ⊢; rw [hzw] at h0; rw [h0, ← mul_assoc, hpow, one_mul]
    dsimp only [Function.comp_def]; rw [← hX]; simp only [norm_mul]; ring
  refine ⟨hnorm_sum, ?_⟩
  let f : shiftedFiber d 𝔫 ψ 𝔟 m → ℂ := fun X ↦ shiftedTerm d k 𝔫 ψ 𝔟 X.1 w
  let S0 := { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a = 0 }
  let Sp := { X : shiftedFiber d 𝔫 ψ 𝔟 m // 0 < X.1.a }
  let Sn := { X : shiftedFiber d 𝔫 ψ 𝔟 m // X.1.a < 0 }
  let eSplit : shiftedFiber d 𝔫 ψ 𝔟 m ≃ S0 ⊕ (Sp ⊕ Sn) :=
    { toFun := fun X ↦ if h0 : X.1.a = 0 then Sum.inl ⟨X, h0⟩
        else if hp : 0 < X.1.a then Sum.inr (Sum.inl ⟨X, hp⟩) else Sum.inr (Sum.inr ⟨X, lt_of_le_of_ne (not_lt.mp hp) h0⟩)
      invFun := fun | Sum.inl X => X.1 | Sum.inr (Sum.inl X) => X.1 | Sum.inr (Sum.inr X) => X.1
      left_inv := fun X ↦ by by_cases h0 : X.1.a = 0 <;> [simp [h0]; by_cases hp : 0 < X.1.a <;> simp [h0, hp]]
      right_inv := fun s ↦ by rcases s with ⟨X, h⟩ | ⟨X, h⟩ | ⟨X, h⟩; simp [h]; simp [h.ne', h]; simp [h.ne, not_lt.mpr h.le] }
  have hq_neg : ∀ X : KernelVec d, shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) (-X) =
      shiftedQuadLat d (kernelCofactor 𝔫 ψ) (Ideal.absNorm 𝔟.1) X := fun X ↦ by
    have hn : realQuadNorm d (-X.y) = realQuadNorm d X.y := Int.cast_injective (α := 𝓞 (realQuadField d))
      (by rw [← realQuadConj_mul_self hd hd8 (-X.y), ← realQuadConj_mul_self hd hd8 X.y, map_neg]; ring)
    simp [shiftedQuadLat, hn]
  let eNeg : Sp ≃ Sn :=
    { toFun := fun X ↦ ⟨⟨-X.1.1, Submodule.neg_mem _ X.1.2.1, (hq_neg X.1.1).trans X.1.2.2⟩, neg_lt_zero.mpr X.2⟩
      invFun := fun X ↦ ⟨⟨-X.1.1, Submodule.neg_mem _ X.1.2.1, (hq_neg X.1.1).trans X.1.2.2⟩, neg_pos.mpr X.2⟩
      left_inv := fun X ↦ Subtype.ext (Subtype.ext (by ext <;> simp))
      right_inv := fun X ↦ Subtype.ext (Subtype.ext (by ext <;> simp)) }
  have hfs : Summable (f ∘ eSplit.symm) := hnorm_sum.of_norm.comp_injective eSplit.symm.injective
  have hfi : Summable (fun X : S0 ↦ f (eSplit.symm (Sum.inl X))) := hfs.comp_injective Sum.inl_injective
  have hfr : Summable (fun s : Sp ⊕ Sn ↦ f (eSplit.symm (Sum.inr s))) := hfs.comp_injective Sum.inr_injective
  have hfsp : Summable (fun X : Sp ↦ f (eSplit.symm (Sum.inr (Sum.inl X)))) := hfr.comp_injective Sum.inl_injective
  have hfsn : Summable (fun X : Sn ↦ f (eSplit.symm (Sum.inr (Sum.inr X)))) := hfr.comp_injective Sum.inr_injective
  have hterm_neg : ∀ X : KernelVec d, shiftedTerm d k 𝔫 ψ 𝔟 (-X) w = shiftedTerm d k 𝔫 ψ 𝔟 X w := fun X ↦ by
    have hM : shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (-X) =
        -shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [shiftedMatrix, map_neg] <;> ring
    have hP : kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) (-X)) w =
        -kernelPolyMatrix d (shiftedMatrix d (Ideal.absNorm 𝔫.1) (kernelModulus 𝔫 ψ) (Ideal.absNorm 𝔟.1) X) w := by
      rw [hM]; simp only [kernelPolyMatrix, Matrix.neg_apply, map_neg, Complex.ofReal_neg]; ring
    simp only [shiftedTerm]; rw [kernelWeight_neg hd8 𝔫 ψ X, hodd, map_neg, map_one, hP, zpow_neg, zpow_natCast, hk.neg_pow, inv_neg, ← zpow_natCast, ← zpow_neg]; ring
  have hneg_sum : (∑' X : Sn, f X.1) = ∑' X : Sp, f X.1 :=
    (eNeg.tsum_eq (fun X : Sn ↦ f X.1)).symm.trans (tsum_congr fun X ↦ hterm_neg X.1.1)
  calc shiftedOmegaM d k 𝔫 ψ 𝔟 m w
      = ∑' s : S0 ⊕ (Sp ⊕ Sn), f (eSplit.symm s) := (eSplit.symm.tsum_eq f).symm
    _ = (∑' X : S0, f X.1) + ∑' s : Sp ⊕ Sn, f (eSplit.symm (Sum.inr s)) := by rw [hfi.tsum_sum hfr]; rfl
    _ = (∑' X : S0, f X.1) + ((∑' X : Sp, f X.1) + (∑' X : Sn, f X.1)) := by rw [hfsp.tsum_sum hfsn]; rfl
    _ = shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w + 2 * shiftedOmegaMPos d k 𝔫 ψ 𝔟 m w := by
        rw [hneg_sum]; change shiftedOmegaMZero d k 𝔫 ψ 𝔟 m w + (shiftedOmegaMPos d k 𝔫 ψ 𝔟 m w + shiftedOmegaMPos d k 𝔫 ψ 𝔟 m w) = _; ring

/-- Pointwise identification of `conj(Ω_𝔟^c(z / B; τ))` with `B^k · χ'([𝔟]) · (conj(Ω^c(·; τ)) ∣_k γ_c⁻¹)(z)`. -/
theorem shiftedOmegaConj_eq_slash_kernelOmegaConj {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    (c : NarrowClassGroup (realQuadField d))
    (z : HilbertHalfSpace (realQuadField d)) (τ : UpperHalfPlane) :
    let 𝔫' := liftLevel d (dLevel d 𝔫)
    let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    let γ := squareClassMatrix d 𝔫' hsurj c
    starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 (scaleByAbsNormInv d 𝔟 z) τ) =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) *
        charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
        slash (k : ℤ) γ⁻¹ (fun z' ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z' τ)) z := by
  let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c; let γ := squareClassMatrix d 𝔫' hsurj c
  let τ' : UpperHalfPlane := ⟨-starRingEnd ℂ (τ : ℂ), by simpa using τ.im_pos⟩
  have hB_ne : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hs := (summable_norm_kernelOmega_and_conj hd8 hk3 𝔫 ψ (γ⁻¹ • z) τ').1.of_norm
  have hconj : (fun z' ↦ starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ z' τ)) = fun z' ↦ kernelOmega d k 𝔫 ψ z' τ' :=
    funext fun z' ↦ conj_kernelOmegaConj_eq_kernelOmega hd8 hk3 𝔫 ψ z' τ
  dsimp only [shiftedOmegaConj]; rw [starRingEnd_self_apply, hconj]
  change shiftedOmega d k 𝔫 ψ 𝔟 (scaleByAbsNormInv d 𝔟 z) τ' =
    ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
      (automorphyFactor (k : ℤ) γ⁻¹ z * kernelOmega d k 𝔫 ψ (γ⁻¹ • z) τ')
  symm; rw [kernelOmega]
  calc ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 *
          (automorphyFactor (k : ℤ) γ⁻¹ z * ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) *
            kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • z) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)))
      = (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z)) *
          ∑' m : ℕ, ((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • z) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) := by ring
    _ = ∑' m : ℕ, (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z)) *
          (((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • z) *
            Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ))) := (hs.tsum_mul_left _).symm
    _ = shiftedOmega d k 𝔫 ψ 𝔟 (scaleByAbsNormInv d 𝔟 z) τ' := by
        refine tsum_congr fun m ↦ ?_
        have hm := slash_gammaInv_kernelOmegaM_eq_shifted hd8 hk3 𝔫 hdN ψ hsurj c (Nat.succ_pos m) z; dsimp only [slash] at hm
        calc (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * automorphyFactor (k : ℤ) γ⁻¹ z)) *
                (((m + 1 : ℕ) : ℂ) ^ (k - 1) * kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • z) * Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)))
            = ((m + 1 : ℕ) : ℂ) ^ (k - 1) * (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) *
                (charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (automorphyFactor (k : ℤ) γ⁻¹ z * kernelOmegaM d k 𝔫 ψ (m + 1) (γ⁻¹ • z)))) *
                Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) := by ring
          _ = ((m + 1 : ℕ) : ℂ) ^ (k - 1) * shiftedOmegaM d k 𝔫 ψ 𝔟 (m + 1) (scaleByAbsNormInv d 𝔟 z) *
                Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) := by
              have hBpow : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) * ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) = 1 := by
                rw [← zpow_add₀ hB_ne, add_neg_cancel, zpow_zero]
              dsimp only [𝔟, γ, 𝔫'] at hm hBpow ⊢
              calc _ = ((m + 1 : ℕ) : ℂ) ^ (k - 1) * ((((Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 : ℕ) : ℂ) ^ (k : ℤ) *
                      ((Ideal.absNorm (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c).1 : ℕ) : ℂ) ^ (-(k : ℤ))) *
                    shiftedOmegaM d k 𝔫 ψ (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c) (m + 1)
                      (scaleByAbsNormInv d (squareClassIdeal d (liftLevel d (dLevel d 𝔫)) hsurj c) z)) *
                      Complex.exp (2 * Real.pi * Complex.I * ((m + 1 : ℕ) : ℂ) * (τ' : ℂ)) := by rw [hm]; ring
                _ = _ := by rw [hBpow, one_mul]

/-- Identification of the `c`-component of `kernelLiftAdelic` with `B^{-k} · shiftedLiftFun (z / B)`. -/
theorem component_kernelLiftAdelic_eq_shifted {d k : ℕ} [Fact d.Prime] (hd8 : d % 8 = 1)
    (hk : Odd k) (hk3 : 3 ≤ k) [NumberField.IsTotallyReal (realQuadField d)]
    (𝔫 : (Ideal (𝓞 ℚ))⁰) (hdN : ¬ d ∣ Ideal.absNorm 𝔫.1) (ψ : NarrowRayClassGroup 𝔫 →* ℂˣ)
    (hodd : ratDirichletChar 𝔫 ψ (-1 : ZMod (Ideal.absNorm 𝔫.1)) = -1)
    (hsurj : ∀ c : NarrowClassGroup (realQuadField d),
      ∃ b : NarrowClassGroup (realQuadField d), b⁻¹ ^ 2 = c)
    {g : AdelicFn ℚ} (hg : g ∈ CuspFormsChar (k : ℤ) 𝔫 ψ)
    (c : NarrowClassGroup (realQuadField d)) (z : HilbertHalfSpace (realQuadField d)) :
    let 𝔫' := liftLevel d (dLevel d 𝔫)
    let 𝔟 := squareClassIdeal d 𝔫' hsurj c
    component (squareClassPolarization d 𝔫' hsurj) c (kernelLiftAdelic d k 𝔫 ψ hsurj g) z =
      ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
        shiftedLiftFun d k 𝔫 ψ 𝔟 g (scaleByAbsNormInv d 𝔟 z) := by
  let _ := hk; let _ := hodd; let _ := hg
  let 𝔫' := liftLevel d (dLevel d 𝔫); let 𝔟 := squareClassIdeal d 𝔫' hsurj c; let γ := squareClassMatrix d 𝔫' hsurj c
  have hB_ne : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (absNorm_quadIdeal_ne_zero 𝔟)
  have hcomp := congr_fun (component_ofComponents (squareClassPolarization d 𝔫' hsurj)
    (fun c' _ hδ ↦ kernelLiftComponents_gamma_inv hd8 hk3 𝔫 ψ hsurj g c' hδ) c) z
  dsimp only [kernelLiftAdelic]; rw [hcomp]
  change charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (automorphyFactor (k : ℤ) γ⁻¹ z * kernelLiftFun d k 𝔫 ψ g (γ⁻¹ • z)) = _
  unfold kernelLiftFun shiftedLiftFun peterssonGamma0
  rw [UpperHalfPlane.peterssonInner_def, UpperHalfPlane.peterssonInner_def]
  unfold UpperHalfPlane.petersson
  rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine congrArg (fun φ : UpperHalfPlane → ℂ ↦ ∫ τ in gamma0FundDom (Ideal.absNorm 𝔫.1), φ τ) (funext fun τ ↦ ?_)
  have hω := shiftedOmegaConj_eq_slash_kernelOmegaConj hd8 hk3 𝔫 hdN ψ hsurj c z τ; dsimp only [slash] at hω
  have hpow : ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ) = 1 := by
    rw [← zpow_add₀ hB_ne, neg_add_cancel, zpow_zero]
  calc charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (automorphyFactor (k : ℤ) γ⁻¹ z *
          (starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ⁻¹ • z) τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)))
      = (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ)) *
          charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (automorphyFactor (k : ℤ) γ⁻¹ z *
            starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ⁻¹ • z) τ)) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ) := by
        rw [hpow, one_mul]; ring
    _ = ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
          (starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 (scaleByAbsNormInv d 𝔟 z) τ) * ratClassical g τ * (τ.im : ℂ) ^ (k : ℤ)) := by
        have h1 : (((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) * ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (k : ℤ)) *
              charOnIdeal (liftNebentypus d 𝔫 ψ) 𝔟.1 * (automorphyFactor (k : ℤ) γ⁻¹ z *
                starRingEnd ℂ (kernelOmegaConj d k 𝔫 ψ (γ⁻¹ • z) τ)) =
            ((Ideal.absNorm 𝔟.1 : ℕ) : ℂ) ^ (-(k : ℤ)) *
              starRingEnd ℂ (shiftedOmegaConj d k 𝔫 ψ 𝔟 (scaleByAbsNormInv d 𝔟 z) τ) := by
          dsimp only [𝔟, γ, 𝔫'] at hω ⊢; rw [hω]; ring
        rw [h1]; ring

end Lib.HilbertGalois.Rational
