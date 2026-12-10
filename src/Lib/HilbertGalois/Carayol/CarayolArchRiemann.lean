module

public import Lib.HilbertGalois.Carayol.CarayolAdelicLatticeBase
public import Lib.HilbertGalois.Carayol.CarayolCMOrder
import Lib.PadicComparison.Descent.TestCategory
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Speed

/-!
# Polarizing Riemann form and `New.ThetaTori.IsHermitianAction` on `4g`-dim Carayol tori

Constructs the archimedean alternating Riemann form `carayolArchRiemann` on `carayolComplexMatrix F`
matching `carayolForm α (√(-d) · α)`, builds the positive-definite Hermitian `LatticeForm`
`B_z(u, v) = π (E(u, J_z v) + i E(u, v))` transported along `carayolTangentMap`, defines the
central `𝓞 (cmCompositum F d)`-action `carayolCMAction`, and proves
`New.ThetaTori.IsHermitianAction` (giving `IsAppellHumbert`, `IsAmpleType`,
`CarayolComplexTorus`, and `hasMultiplicativeNorm_of_expanding`), plus left
`Dˣ¹`-equivariance on `ℍ × Dˣ(𝔸_F^f)`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section ArchimedeanForm

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Archimedean alternating `ℝ`-bilinear form on `carayolComplexMatrix F` matching
`carayolForm α (√(-d) · α)`:
`2 ∑_τ Re((i √d) · tr(X_τ · star_τ(Y_τ) · α_τ))`. -/
def carayolArchRiemann {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (X Y : carayolComplexMatrix F) : ℝ :=
  2 * (Complex.I * (Real.sqrt d : ℂ) *
    (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α).trace).re +
  2 * ∑ τ ∈ Finset.univ.erase τ₀,
    (Complex.I * (Real.sqrt d : ℂ) * (X τ * (Y τ)ᴴ * ramQuatToMat F d τ α).trace).re

/-- The scaled Hermitian pairing `π · N₀ · (E(Φ⁻¹ u, J_z (Φ⁻¹ v)) + i E(Φ⁻¹ u, Φ⁻¹ v))` on
`carayolTangentSpace F`. -/
def carayolHermitianPair {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (N₀ : ℕ) (z : UpperHalfPlane) (u v : carayolTangentSpace F) : ℂ :=
  let X := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ))
  let Y := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ))
  ((Real.pi * (N₀ : ℝ) : ℝ) : ℂ) *
    ((carayolArchRiemann d e₀ α X (carayolJ τ₀ sgn z Y) : ℂ) +
      Complex.I * (carayolArchRiemann d e₀ α X Y : ℂ))

/-- Central action of `c ∈ 𝓞 (cmCompositum F d)` on `carayolTangentSpace F` transported via
`carayolTangentMap τ₀ sgn z`. -/
def carayolCMActionFun (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (d : ℕ) [Fact (d % 4 = 3)] (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d))
    (u : carayolTangentSpace F) : carayolTangentSpace F :=
  fun τ i j ↦
    carayolTangentMap τ₀ sgn z
      (fun τ' ↦ cmEmbAt F d τ' (c : cmCompositum F d) •
        carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ') τ i j

end ArchimedeanForm

section HermitianProperties

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma splitQuatToMat_skew {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) :
    splitQuatToMat F d e₀ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by
  simp [splitQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ₀).2.1]

private lemma ramQuatToMat_skew {D : QuatAlg F}
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (τ : InfinitePlace F) :
    ramQuatToMat F (D := D) d τ (carayolSkewElem F D d) = (Complex.I * (Real.sqrt d : ℂ)) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ramQuatToMat, carayolSkewElem, (cmEmbAt_spec d τ).2.1]

/-- On `carayolRealEmb`, `carayolArchRiemann` coincides with `carayolForm α (√(-d) · α)`. -/
theorem carayolArchRiemann_eq_carayolForm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : (carayolAlg D (cmCompositum F d))ˣ)
    (x y : carayolAlg D (cmCompositum F d)) :
    carayolArchRiemann d e₀ α.val (carayolRealEmb F d e₀ x) (carayolRealEmb F d e₀ y) =
      (carayolForm α (carayolTwistSkew F D d α) x y : ℝ) := by
  have hcomm : x * carayolSkewElem F D d = carayolSkewElem F D d * x := by
    rcases x with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolSkewElem] <;> ring
  have hR : α.val * (α⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  let z := carayolSkewElem F D d * x * carayolStar y * α.val
  have hz : x * carayolTwistSkew F D d α * carayolInv α y = z := by
    simp only [carayolTwistSkew, carayolInv, z]
    calc x * (carayolSkewElem F D d * α.val) * ((α⁻¹ : _).val * carayolStar y * α.val)
        = (x * carayolSkewElem F D d) * (α.val * (α⁻¹ : _).val) * carayolStar y * α.val := by
            simp only [mul_assoc]
      _ = z := by rw [hcomm, hR, mul_one]
  rw [carayolForm, hz, (carayolRealEmb_injective_and_trace hindef d e₀).2 z]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ τ₀), mul_add]
  have hs0 := (splitQuatToMat_hom_and_trace (F := F) d e₀).2.2.1
  have h0 : (carayolRealEmb F d e₀ z τ₀).trace.re =
      (Complex.I * (Real.sqrt d : ℂ) *
        (carayolRealEmb F d e₀ x τ₀ * ((-sympJ0C) * (carayolRealEmb F d e₀ y τ₀)ᴴ * sympJ0C) *
          splitQuatToMat F d e₀ α.val).trace).re := by
    simp only [carayolRealEmb, ↓reduceIte, z, hs0, splitQuatToMat_skew, splitQuatToMat_star,
      smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]
  have hτ : ∀ τ ∈ Finset.univ.erase τ₀, (carayolRealEmb F d e₀ z τ).trace.re =
      (Complex.I * (Real.sqrt d : ℂ) *
        (carayolRealEmb F d e₀ x τ * (carayolRealEmb F d e₀ y τ)ᴴ *
          ramQuatToMat F d τ α.val).trace).re := fun τ hmem ↦ by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hmem).1
    have hram := (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hne)).2.2.1
    simp only [carayolRealEmb, hne, ↓reduceIte, z, hram, ramQuatToMat_skew,
      ramQuatToMat_star d (hindef.2 τ hne), smul_mul_assoc, one_mul, Matrix.trace_smul,
      smul_eq_mul, mul_assoc]
  rw [h0, Finset.sum_congr rfl hτ, carayolArchRiemann]

private lemma carayolArchRiemann_neg_right {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (X Y : carayolComplexMatrix F) :
    carayolArchRiemann d e₀ α X (-Y) = -carayolArchRiemann d e₀ α X Y := by
  simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul,
    Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]
  ring

private lemma carayolArchRiemann_carayolJ {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (z : UpperHalfPlane) (X Y : carayolComplexMatrix F) :
    carayolArchRiemann d e₀ α X (carayolJ τ₀ sgn z Y) =
      2 * Real.sqrt d *
        (((((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)) *
            X τ₀ * (uhpPosSymMatrix z).map (algebraMap ℝ ℂ) * (Y τ₀)ᴴ).trace.re +
          ∑ τ ∈ Finset.univ.erase τ₀,
            (((sgn τ : ℂ) • ramQuatToMat F d τ α) * X τ * (Y τ)ᴴ).trace.re) := by
  let A₀ := splitQuatToMat F d e₀ α
  let P := (uhpPosSymMatrix z).map (algebraMap ℝ ℂ)
  have hP0 : (-sympJ0C) * ((uhpComplexMatrix z).map (algebraMap ℝ ℂ))ᴴ = -P := by
    let φ : Matrix (Fin 2) (Fin 2) ℝ →+* Matrix (Fin 2) (Fin 2) ℂ := (algebraMap ℝ ℂ).mapMatrix
    have hJ : sympJ0C = φ sympJ0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [φ, sympJ0C, sympJ0]
    have hconj : ((uhpComplexMatrix z).map (algebraMap ℝ ℂ))ᴴ = φ (uhpComplexMatrix z)ᵀ := by
      ext i j; simp [φ, Matrix.conjTranspose_apply]
    change (-sympJ0C) * ((uhpComplexMatrix z).map (algebraMap ℝ ℂ))ᴴ = -φ (uhpPosSymMatrix z)
    rw [hJ, hconj, ← map_neg φ, ← map_mul φ, uhpSymp_mul_transpose z, map_neg φ]
  have h0_tr : (Complex.I * (Real.sqrt d : ℂ) *
      (X τ₀ * ((-sympJ0C) * (carayolJ τ₀ sgn z Y τ₀)ᴴ * sympJ0C) * A₀).trace).re =
      Real.sqrt d * ((((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * A₀)) * X τ₀ * P * (Y τ₀)ᴴ).trace.re := by
    have hJ : (carayolJ τ₀ sgn z Y τ₀)ᴴ =
        (-(sgn τ₀ : ℂ)) • (((uhpComplexMatrix z).map (algebraMap ℝ ℂ))ᴴ * (Y τ₀)ᴴ) := by
      open scoped Classical in
      simp [carayolJ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, star_trivial]
    rw [hJ, mul_smul_comm, smul_mul_assoc, ← mul_assoc (-sympJ0C), hP0]
    simp only [neg_mul, smul_neg, neg_smul, neg_neg, mul_smul_comm, smul_mul_assoc,
      Matrix.trace_smul, smul_eq_mul]
    rw [show (X τ₀ * (P * (Y τ₀)ᴴ * sympJ0C) * A₀).trace =
        (sympJ0C * A₀ * (X τ₀ * P * (Y τ₀)ᴴ)).trace by
        rw [← Matrix.trace_mul_comm (X τ₀ * P * (Y τ₀)ᴴ)]; simp [mul_assoc]]
    rw [show Complex.I * (Real.sqrt d : ℂ) * ((sgn τ₀ : ℂ) *
        (sympJ0C * A₀ * (X τ₀ * P * (Y τ₀)ᴴ)).trace) = (Real.sqrt d : ℂ) *
        (((sgn τ₀ : ℂ) * Complex.I) * (sympJ0C * A₀ * (X τ₀ * P * (Y τ₀)ᴴ)).trace) by ring,
      Complex.re_ofReal_mul]; simp [mul_assoc]
  have hram_tr : ∀ τ ∈ Finset.univ.erase τ₀,
      (Complex.I * (Real.sqrt d : ℂ) *
        (X τ * (carayolJ τ₀ sgn z Y τ)ᴴ * ramQuatToMat F d τ α).trace).re =
      Real.sqrt d * (((sgn τ : ℂ) • ramQuatToMat F d τ α) * X τ * (Y τ)ᴴ).trace.re := fun τ hτ ↦ by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hτ).1
    have hJ : (carayolJ τ₀ sgn z Y τ)ᴴ = (-(sgn τ : ℂ) * Complex.I) • (Y τ)ᴴ := by
      open scoped Classical in simp [carayolJ, hne, Matrix.conjTranspose_smul, Complex.star_def]
    rw [hJ, mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_mul_comm (X τ * (Y τ)ᴴ) (ramQuatToMat F d τ α)]
    have hc : Complex.I * (Real.sqrt d : ℂ) * (-(sgn τ : ℂ) * Complex.I *
        (ramQuatToMat F d τ α * (X τ * (Y τ)ᴴ)).trace) =
        (Real.sqrt d : ℂ) * ((sgn τ : ℂ) * (ramQuatToMat F d τ α * (X τ * (Y τ)ᴴ)).trace) := by
      calc _ = -(Complex.I * Complex.I) * (Real.sqrt d : ℂ) * (sgn τ : ℂ) *
              (ramQuatToMat F d τ α * (X τ * (Y τ)ᴴ)).trace := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hc, Complex.re_ofReal_mul]; simp [Matrix.trace_smul, mul_assoc]
  rw [carayolArchRiemann, h0_tr, Finset.sum_congr rfl hram_tr, ← Finset.mul_sum]; ring

/-- `carayolArchRiemann` is `ℝ`-bilinear, alternating, `carayolJ`-invariant, and strictly positive
on `(X, carayolJ z X)` for every nonzero `X`. -/
theorem carayolArchRiemann_pos_and_J_inv {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ α).PosDef)
    (z : UpperHalfPlane) :
    (∀ X Y, carayolArchRiemann d e₀ α Y X = -carayolArchRiemann d e₀ α X Y) ∧
    (∀ X Y, carayolArchRiemann d e₀ α (carayolJ τ₀ sgn z X) (carayolJ τ₀ sgn z Y) =
      carayolArchRiemann d e₀ α X Y) ∧
    (∀ X, X ≠ 0 → 0 < carayolArchRiemann d e₀ α X (carayolJ τ₀ sgn z X)) := by
  let A₀ := splitQuatToMat F d e₀ α
  let H₀ := ((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * A₀)
  let P := (uhpPosSymMatrix z).map (algebraMap ℝ ℂ)
  have hsgn_ne : ∀ τ, (sgn τ : ℂ) ≠ 0 := fun τ ↦ by rcases hsgn τ with h | h <;> simp [h]
  have hJ0H : sympJ0Cᴴ = -sympJ0C := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hA0H : A₀ᴴ * sympJ0C = sympJ0C * A₀ := by
    have hH : H₀ᴴ = H₀ := h0.isHermitian
    rw [Matrix.conjTranspose_smul, Complex.star_def, map_mul, Complex.conj_ofReal,
      Complex.conj_I, Matrix.conjTranspose_mul, hJ0H] at hH
    exact smul_right_injective _ (mul_ne_zero (hsgn_ne τ₀) Complex.I_ne_zero)
      (by simpa [H₀, mul_neg, smul_neg, neg_smul, neg_neg] using hH)
  have hAτH : ∀ τ, τ ≠ τ₀ → (ramQuatToMat F d τ α)ᴴ = ramQuatToMat F d τ α := fun τ hτ ↦ by
    have hH := (hram τ hτ).isHermitian.eq
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal] at hH
    exact smul_right_injective _ (hsgn_ne τ) hH
  have halt : ∀ X Y, carayolArchRiemann d e₀ α Y X = -carayolArchRiemann d e₀ α X Y := fun X Y ↦ by
    have hre_star (c : ℂ) : (Complex.I * (Real.sqrt d : ℂ) * star c).re =
        -(Complex.I * (Real.sqrt d : ℂ) * c).re := by simp [Complex.mul_re]
    have h0_eq : (Y τ₀ * ((-sympJ0C) * (X τ₀)ᴴ * sympJ0C) * A₀).trace =
        star (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * A₀).trace := by
      rw [← Matrix.trace_conjTranspose]
      calc (Y τ₀ * ((-sympJ0C) * (X τ₀)ᴴ * sympJ0C) * A₀).trace
          = (Y τ₀ * sympJ0C * (X τ₀)ᴴ * (-(sympJ0C * A₀))).trace := by simp [mul_assoc]
        _ = (-(sympJ0C * A₀) * (Y τ₀ * sympJ0C * (X τ₀)ᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * A₀)ᴴ).trace := by
            simp [Matrix.conjTranspose_mul, hJ0H, ← hA0H, mul_assoc]
    have hτ_eq : ∀ τ ∈ Finset.univ.erase τ₀, (Y τ * (X τ)ᴴ * ramQuatToMat F d τ α).trace =
        star (X τ * (Y τ)ᴴ * ramQuatToMat F d τ α).trace := fun τ hmem ↦ by
      rw [← Matrix.trace_conjTranspose]
      calc (Y τ * (X τ)ᴴ * ramQuatToMat F d τ α).trace
          = (ramQuatToMat F d τ α * (Y τ * (X τ)ᴴ)).trace := Matrix.trace_mul_comm _ _
        _ = ((X τ * (Y τ)ᴴ * ramQuatToMat F d τ α)ᴴ).trace := by
            simp [Matrix.conjTranspose_mul, hAτH τ (Finset.mem_erase.mp hmem).1, mul_assoc]
    simp only [carayolArchRiemann]
    change 2 * (Complex.I * (Real.sqrt d : ℂ) * (Y τ₀ * ((-sympJ0C) * (X τ₀)ᴴ * sympJ0C) * A₀).trace).re +
        2 * ∑ τ ∈ Finset.univ.erase τ₀, (Complex.I * (Real.sqrt d : ℂ) * (Y τ * (X τ)ᴴ * ramQuatToMat F d τ α).trace).re = _
    rw [h0_eq, hre_star, Finset.sum_congr rfl fun τ hmem ↦ by rw [hτ_eq τ hmem, hre_star],
      Finset.sum_neg_distrib]
    ring
  have hsymm : ∀ U V, carayolArchRiemann d e₀ α U (carayolJ τ₀ sgn z V) =
      carayolArchRiemann d e₀ α V (carayolJ τ₀ sgn z U) := fun U V ↦ by
    rw [carayolArchRiemann_carayolJ, carayolArchRiemann_carayolJ]
    have hP_herm := (uhpPosSymMatrix_posDef z).isHermitian
    have htr0 : (H₀ * U τ₀ * P * (V τ₀)ᴴ).trace.re = (H₀ * V τ₀ * P * (U τ₀)ᴴ).trace.re := by
      have hconj : ((H₀ * U τ₀ * P * (V τ₀)ᴴ)ᴴ).trace = (H₀ * V τ₀ * P * (U τ₀)ᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [h0.isHermitian.eq, hP_herm.eq, ← mul_assoc P, ← mul_assoc (V τ₀),
          Matrix.trace_mul_comm _ H₀]; simp [mul_assoc]
      rw [← Complex.conj_re, ← Complex.star_def, ← Matrix.trace_conjTranspose, hconj]
    have htr_ram : ∀ τ ∈ Finset.univ.erase τ₀,
        (((sgn τ : ℂ) • ramQuatToMat F d τ α) * U τ * (V τ)ᴴ).trace.re =
        (((sgn τ : ℂ) • ramQuatToMat F d τ α) * V τ * (U τ)ᴴ).trace.re := fun τ hmem ↦ by
      let Hτ := (sgn τ : ℂ) • ramQuatToMat F d τ α
      have hconj : ((Hτ * U τ * (V τ)ᴴ)ᴴ).trace = (Hτ * V τ * (U τ)ᴴ).trace := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        rw [(hram τ (Finset.mem_erase.mp hmem).1).isHermitian.eq, ← mul_assoc,
          Matrix.trace_mul_comm _ Hτ]; simp [mul_assoc]
      rw [← Complex.conj_re, ← Complex.star_def, ← Matrix.trace_conjTranspose, hconj]
    exact congrArg (2 * Real.sqrt d * ·) (congrArg₂ (· + ·) htr0 (Finset.sum_congr rfl htr_ram))
  refine ⟨halt, fun X Y ↦ ?_, fun X hX ↦ ?_⟩
  · calc carayolArchRiemann d e₀ α (carayolJ τ₀ sgn z X) (carayolJ τ₀ sgn z Y)
        = carayolArchRiemann d e₀ α Y (carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X)) := hsymm _ _
      _ = carayolArchRiemann d e₀ α Y (-X) := by
          rw [(carayolJ_sq_and_left_mul τ₀ sgn hsgn z X 0).1]
      _ = -carayolArchRiemann d e₀ α Y X := carayolArchRiemann_neg_right d e₀ α Y X
      _ = carayolArchRiemann d e₀ α X Y := by rw [halt X Y, neg_neg]
  · rw [carayolArchRiemann_carayolJ]
    have hd : (0 : ℝ) < Real.sqrt d :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by have := Fact.out (p := d % 4 = 3); omega)))
    exact mul_pos (by positivity) (carayol_archimedean_form_pos d e₀ α sgn h0 hram z hX)

/-- `carayolArchRiemann` satisfies `E(c • X, Y) = E(X, (star c) • Y)` for all `c ∈ E_d`. -/
theorem carayolArchRiemann_cm_adjoint {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d))
    (c : cmCompositum F d) (X Y : carayolComplexMatrix F) :
    carayolArchRiemann d e₀ α (fun τ ↦ cmEmbAt F d τ c • X τ) Y =
      carayolArchRiemann d e₀ α X (fun τ ↦ cmEmbAt F d τ (star c) • Y τ) := by
  have hstar (τ : InfinitePlace F) : star (cmEmbAt F d τ (star c)) = cmEmbAt F d τ c := by
    rw [(cmEmbAt_spec d τ).2.2, star_star]
  simp only [carayolArchRiemann, Matrix.conjTranspose_smul, hstar, smul_mul_assoc, mul_smul_comm,
    Matrix.trace_smul, smul_eq_mul]


end HermitianProperties

end Lib.HilbertGalois.Carayol
