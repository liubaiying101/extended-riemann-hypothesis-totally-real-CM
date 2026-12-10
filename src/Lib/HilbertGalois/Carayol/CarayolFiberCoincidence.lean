module

public import Lib.HilbertGalois.Carayol.CarayolOrbital1D
public import Lib.HilbertGalois.Carayol.CarayolSimilModuliPoint
public import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.HilbertGalois.Carayol.CarayolTangentPoly
import Mathlib.RingTheory.PiTensorProduct

/-!
# Carayol Kuga–Sato right-multiplication coincidence & geometric local term (`K5`)

* `carayol_elliptic_trace_det_of_fixedPt`, `carayol_elliptic_inv_mobius_deriv`,
  `carayol_base_factor_eval_eq`: elliptic `M⁻¹` Möbius derivative & normalized base factor.
* `carayolRightMulLin`, `carayolRightMulFun_blocks`: `ℂ`-linear right multiplication `X ↦ X * Γ`
  commuting with `carayolJ z₀` and `carayolCMAction`, acting as scalar `ξ` at `τ₀`.
* `carayol_right_coincidence_isTangentPoly`, `carayolGeomLieRoots`, `carayolGeomLocalTerm`,
  `carayol_finsum_image_eq_zero_of_fibers`: `IsTangentPoly` & fiber-grouped Lefschetz vanishing.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Polynomial Finset
open scoped Quaternion Matrix NumberField UpperHalfPlane

namespace Lib.HilbertGalois.Carayol

section EllipticMobiusDifferential

/-- At an elliptic fixed point `z₀ = UpperHalfPlane.fixedPt M hell` with `0 < M.det.val`,
`μ₁ = UpperHalfPlane.denom M z₀` and `μ₂ = star μ₁` are distinct and give trace and det of `M`. -/
theorem carayol_elliptic_trace_det_of_fixedPt {M : GL (Fin 2) ℝ} (hM : 0 < M.det.val)
    (hell : M.IsElliptic) :
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ξ := UpperHalfPlane.denom M z₀
    let μ₂ := starRingEnd ℂ ξ
    ξ + μ₂ = (M.val.map (algebraMap ℝ ℂ)).trace ∧
    ξ * μ₂ = (M.val.map (algebraMap ℝ ℂ)).det ∧
    ξ ≠ μ₂ ∧
    (M.val.map (algebraMap ℝ ℂ)) * uhpDiagMatrix z₀ =
      uhpDiagMatrix z₀ * Matrix.diagonal ![ξ, μ₂] := by
  intro z₀ ξ μ₂
  have hfix : M • z₀ = z₀ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hM hell).mpr rfl
  have hξ_ne : ξ ≠ 0 := UpperHalfPlane.denom_ne_zero M z₀
  have hnum : UpperHalfPlane.num M z₀ = (z₀ : ℂ) * ξ := by
    have hc := congrArg UpperHalfPlane.coe hfix
    rw [UpperHalfPlane.coe_smul_of_det_pos hM z₀] at hc
    exact (div_eq_iff hξ_ne).mp hc
  have hnum' : UpperHalfPlane.num M (starRingEnd ℂ (z₀ : ℂ)) = starRingEnd ℂ (z₀ : ℂ) * μ₂ := by
    simpa [μ₂, UpperHalfPlane.num, UpperHalfPlane.denom] using congrArg (starRingEnd ℂ) hnum
  let MC : Matrix (Fin 2) (Fin 2) ℂ := M.val.map (algebraMap ℝ ℂ)
  have hC_det : (uhpDiagMatrix z₀).det ≠ 0 := by
    rw [uhpDiagMatrix, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    intro h0
    have him := congrArg Complex.im (sub_eq_zero.mp h0)
    simp only [Complex.star_def, Complex.conj_im, UpperHalfPlane.coe_im] at him
    linarith [z₀.im_pos]
  have hconj : MC * uhpDiagMatrix z₀ = uhpDiagMatrix z₀ * Matrix.diagonal ![ξ, μ₂] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [MC, uhpDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [UpperHalfPlane.num] using hnum
    · simpa [UpperHalfPlane.num] using hnum'
    · simp [ξ, UpperHalfPlane.denom]
    · simp [μ₂, ξ, UpperHalfPlane.denom]
  have hsim : (uhpDiagMatrix z₀)⁻¹ * MC * uhpDiagMatrix z₀ = Matrix.diagonal ![ξ, μ₂] := by
    rw [mul_assoc, hconj, ← mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hC_det), one_mul]
  have htr : MC.trace = ξ + μ₂ := by
    have h : ((uhpDiagMatrix z₀)⁻¹ * MC * uhpDiagMatrix z₀).trace = MC.trace := by
      rw [Matrix.trace_mul_comm, ← mul_assoc, Matrix.mul_nonsing_inv _ (Ne.isUnit hC_det), one_mul]
    rw [← h, hsim, Matrix.trace_diagonal, Fin.sum_univ_two]; rfl
  have hdet : MC.det = ξ * μ₂ := by
    have h : ((uhpDiagMatrix z₀)⁻¹ * MC * uhpDiagMatrix z₀).det = MC.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv,
        mul_comm _ MC.det, mul_assoc, inv_mul_cancel₀ hC_det, mul_one]
    rw [← h, hsim, Matrix.det_diagonal, Fin.prod_univ_two]; rfl
  refine ⟨htr.symm, hdet.symm, fun h_eq ↦ ?_, hconj⟩
  exact ellipticMultiplier_ne_one hell z₀
    ((div_eq_one_iff_eq ((_root_.map_ne_zero (starRingEnd ℂ)).mpr hξ_ne)).mpr h_eq)

/-- The Möbius derivative of `M⁻¹` at `z₀ = fixedPt M hell` equals `ellipticMultiplier M z₀ = ξ / star ξ ≠ 1`. -/
theorem carayol_elliptic_inv_mobius_deriv {M : GL (Fin 2) ℝ} (hM : 0 < M.det.val)
    (hell : M.IsElliptic) :
    let z₀ := UpperHalfPlane.fixedPt M hell
    let ξ := UpperHalfPlane.denom M z₀
    let lam := ellipticMultiplier M z₀
    HasDerivAt (fun z : ℂ ↦ (((M⁻¹ : GL (Fin 2) ℝ).val 0 0 : ℂ) * z + (M⁻¹ : GL (Fin 2) ℝ).val 0 1) /
        ((M⁻¹ : GL (Fin 2) ℝ).val 1 0 * z + (M⁻¹ : GL (Fin 2) ℝ).val 1 1)) lam (z₀ : ℂ) ∧
    lam = ξ / starRingEnd ℂ ξ ∧ lam ≠ 1 := by
  intro z₀ ξ lam
  have hξ_ne : ξ ≠ 0 := UpperHalfPlane.denom_ne_zero M z₀
  obtain ⟨_, hdetC, _, hconj⟩ := carayol_elliptic_trace_det_of_fixedPt hM hell
  let MC : Matrix (Fin 2) (Fin 2) ℂ := M.val.map (algebraMap ℝ ℂ)
  let MinvC : Matrix (Fin 2) (Fin 2) ℂ := (M⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)
  have hMC_inv : MinvC * MC = 1 := by
    change (algebraMap ℝ ℂ).mapMatrix (M⁻¹ : GL (Fin 2) ℝ).val * (algebraMap ℝ ℂ).mapMatrix M.val = 1
    rw [← map_mul, show (M⁻¹ : GL (Fin 2) ℝ).val * M.val = 1 from by rw [← Units.val_mul, inv_mul_cancel, Units.val_one], map_one]
  have hconj_inv : MinvC * uhpDiagMatrix z₀ = uhpDiagMatrix z₀ * Matrix.diagonal ![ξ⁻¹, (starRingEnd ℂ ξ)⁻¹] := by
    have h1 : MinvC * (MC * uhpDiagMatrix z₀) = MinvC * (uhpDiagMatrix z₀ * Matrix.diagonal ![ξ, starRingEnd ℂ ξ]) := congrArg (MinvC * ·) hconj
    rw [← mul_assoc, hMC_inv, one_mul] at h1
    have hD : Matrix.diagonal ![ξ, starRingEnd ℂ ξ] * Matrix.diagonal ![ξ⁻¹, (starRingEnd ℂ ξ)⁻¹] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hξ_ne]
    calc MinvC * uhpDiagMatrix z₀ = MinvC * uhpDiagMatrix z₀ * (Matrix.diagonal ![ξ, starRingEnd ℂ ξ] * Matrix.diagonal ![ξ⁻¹, (starRingEnd ℂ ξ)⁻¹]) := by rw [hD, mul_one]
      _ = (MinvC * (uhpDiagMatrix z₀ * Matrix.diagonal ![ξ, starRingEnd ℂ ξ])) * Matrix.diagonal ![ξ⁻¹, (starRingEnd ℂ ξ)⁻¹] := by simp only [mul_assoc]
      _ = uhpDiagMatrix z₀ * Matrix.diagonal ![ξ⁻¹, (starRingEnd ℂ ξ)⁻¹] := by rw [← h1]
  have hden_inv : ((M⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * (z₀ : ℂ) + (M⁻¹ : GL (Fin 2) ℝ).val 1 1 = ξ⁻¹ := by
    have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ ↦ A 1 0) hconj_inv
    simpa [MinvC, uhpDiagMatrix, Matrix.mul_apply, Fin.sum_univ_two] using h10
  have hdet_mul : (M⁻¹ : GL (Fin 2) ℝ).val.det * M.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  have hdet_eq_inv : (M⁻¹ : GL (Fin 2) ℝ).val.det = (M.val.det)⁻¹ := eq_inv_of_mul_eq_one_left hdet_mul
  have hdet_pos : 0 < (M⁻¹ : GL (Fin 2) ℝ).val.det := by rw [hdet_eq_inv]; exact inv_pos.mpr hM
  have hdet_inv : ((M⁻¹ : GL (Fin 2) ℝ).val.det : ℂ) = (ξ * starRingEnd ℂ ξ)⁻¹ := by
    rw [hdet_eq_inv, Complex.ofReal_inv]
    congr 1; rw [show (M.val.det : ℂ) = algebraMap ℝ ℂ M.val.det from rfl, RingHom.map_det]
    exact hdetC.symm
  have hd := carayol_uhp_mobius_deriv (M⁻¹ : GL (Fin 2) ℝ).val hdet_pos z₀
  have hval : ((M⁻¹ : GL (Fin 2) ℝ).val.det : ℂ) /
      (((M⁻¹ : GL (Fin 2) ℝ).val 1 0 : ℂ) * (z₀ : ℂ) + (M⁻¹ : GL (Fin 2) ℝ).val 1 1) ^ 2 = lam := by
    rw [hden_inv, hdet_inv, show lam = ξ / starRingEnd ℂ ξ from rfl, sq]
    field_simp [hξ_ne]
  rw [hval] at hd
  exact ⟨hd, rfl, ellipticMultiplier_ne_one hell z₀⟩

/-- With `λ = μ₁ / μ₂`, `(1 - t * λ) / (1 - λ)` matches `(C μ₁ * X - C μ₂) * C ((μ₁ - μ₂)⁻¹)` at `t`. -/
theorem carayol_base_factor_eval_eq {μ₁ μ₂ : ℂ} (hμ : μ₁ ≠ μ₂) (hμ₂ : μ₂ ≠ 0) (t : ℂ) :
    (1 - t * (μ₁ / μ₂)) / (1 - μ₁ / μ₂) = ((C μ₁ * X - C μ₂) * C ((μ₁ - μ₂)⁻¹)).eval t := by
  have hsub : μ₁ - μ₂ ≠ 0 := sub_ne_zero.mpr hμ
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hμ₂, hsub]; ring

end EllipticMobiusDifferential

section RightMulOperator

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Determinant polynomial `t ↦ det (1 - t • L)` for a `ℂ`-linear endomorphism `L`. -/
def carayolEndDetPoly {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (L : Module.End ℂ V) : Polynomial ℂ :=
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) (Polynomial ℂ) :=
    (LinearMap.toMatrix b b L).map (Polynomial.C : ℂ →+* Polynomial ℂ)
  (1 - (Polynomial.X : Polynomial ℂ) • M).det

theorem eval_carayolEndDetPoly {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (L : Module.End ℂ V) (t : ℂ) :
    (carayolEndDetPoly L).eval t = LinearMap.det ((1 : Module.End ℂ V) - t • L) := by
  classical
  let b := Module.finBasis ℂ V
  let M : Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) (Polynomial ℂ) :=
    (LinearMap.toMatrix b b L).map (Polynomial.C : ℂ →+* Polynomial ℂ)
  have hev : (carayolEndDetPoly L).eval t = (1 - t • LinearMap.toMatrix b b L).det := by
    change Polynomial.evalRingHom t (1 - (Polynomial.X : Polynomial ℂ) • M).det = _
    rw [RingHom.map_det]; congr 1; ext i j
    by_cases hij : i = j
    · subst hij; simp [M, Polynomial.evalRingHom]; ring
    · simp [M, Polynomial.evalRingHom, hij]; ring
  rw [hev, ← LinearMap.det_toMatrix b ((1 : Module.End ℂ V) - t • L)]; simp

/-- Right multiplication by `carayolRealEmb q` on `carayolTangentSpace F` (`sgn = -1`). -/
def carayolRightMulFun {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z₀ : UpperHalfPlane)
    (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) : carayolTangentSpace F :=
  fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z₀
    (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z₀ (fun τ'' ↦ Matrix.of (u τ'')) τ' *
      carayolRealEmb F d e₀ q τ') τ i j

omit [IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolJ_right_mul_fixedPt (τ₀ : InfinitePlace F) (z₀ : UpperHalfPlane)
    (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val) (hfix : gℝ • z₀ = z₀)
    (Γ : carayolComplexMatrix F) (hΓ₀ : Γ τ₀ = gℝ.val.map (algebraMap ℝ ℂ))
    (X : carayolComplexMatrix F) :
    (fun τ ↦ (carayolJ τ₀ (fun _ ↦ -1) z₀ X) τ * Γ τ) =
      carayolJ τ₀ (fun _ ↦ -1) z₀ (fun τ ↦ X τ * Γ τ) := by
  funext τ; open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    have hconj : gℝ.val * uhpComplexMatrix z₀ = uhpComplexMatrix z₀ * gℝ.val := by
      have h := uhpComplexMatrix_conj_eq gℝ hg z₀; rw [hfix] at h
      calc gℝ.val * uhpComplexMatrix z₀ = gℝ.val * uhpComplexMatrix z₀ * ((gℝ⁻¹ : GL (Fin 2) ℝ).val * gℝ.val) := by
            rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        _ = (gℝ.val * uhpComplexMatrix z₀ * (gℝ⁻¹ : GL (Fin 2) ℝ).val) * gℝ.val := by simp only [mul_assoc]
        _ = uhpComplexMatrix z₀ * gℝ.val := by rw [h]
    have hconjC : Γ τ * (uhpComplexMatrix z₀).map (algebraMap ℝ ℂ) =
        (uhpComplexMatrix z₀).map (algebraMap ℝ ℂ) * Γ τ := by
      rw [hΓ₀, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
    simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm, smul_mul_assoc,
      mul_assoc, hconjC]
  · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]

/-- `carayolRightMulFun` as a `ℂ`-linear endomorphism of `carayolTangentSpace F` when `gℝ • z₀ = z₀`. -/
def carayolRightMulLin {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z₀ : UpperHalfPlane)
    (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val)
    (hfix : gℝ • z₀ = z₀) (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ)) :
    Module.End ℂ (carayolTangentSpace F) :=
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  let htw := carayolTangentMap_intertwines τ₀ sgn hsgn z₀
  let Γ := carayolRealEmb F d e₀ q
  let invX (u : carayolTangentSpace F) : carayolComplexMatrix F :=
    carayolTangentInvMap τ₀ sgn z₀ (fun τ'' ↦ Matrix.of (u τ''))
  have hinv_add (u v) : invX (u + v) = invX u + invX v := by
    rw [← htw.1 (invX u + invX v), htw.2.2.1]; dsimp [invX]; rw [htw.2.1, htw.2.1]; rfl
  have hinv_r (r : ℝ) (u) : invX (r • u) = r • invX u := by
    rw [← htw.1 (r • invX u), htw.2.2.2.1]; dsimp [invX]; rw [htw.2.1]; rfl
  have hinv_I (u) : invX (Complex.I • u) = carayolJ τ₀ sgn z₀ (invX u) := by
    rw [← htw.1 (carayolJ τ₀ sgn z₀ (invX u)), htw.2.2.2.2]; dsimp [invX]; rw [htw.2.1]; rfl
  { toFun := carayolRightMulFun d e₀ z₀ q
    map_add' u v := by
      have hm : (fun τ' ↦ invX (u + v) τ' * Γ τ') = (fun τ' ↦ invX u τ' * Γ τ') + (fun τ' ↦ invX v τ' * Γ τ') := by funext τ'; simp [hinv_add, add_mul]
      ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, htw.2.2.1]; rfl
    map_smul' c u := by
      have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
        ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; nth_rw 1 [← Complex.re_add_im c]; ring
      have hmR (r : ℝ) (w) : carayolRightMulFun d e₀ z₀ q (r • w) = r • carayolRightMulFun d e₀ z₀ q w := by
        have hm : (fun τ' ↦ invX (r • w) τ' * Γ τ') = r • (fun τ' ↦ invX w τ' * Γ τ') := by funext τ'; simp [hinv_r]
        ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, htw.2.2.2.1]; rfl
      have hmI : carayolRightMulFun d e₀ z₀ q (Complex.I • u) = Complex.I • carayolRightMulFun d e₀ z₀ q u := by
        have hΓ₀ : Γ τ₀ = gℝ.val.map (algebraMap ℝ ℂ) := by open scoped Classical in simp only [Γ, carayolRealEmb, ↓reduceIte, hq₀]
        have hm : (fun τ' ↦ invX (Complex.I • u) τ' * Γ τ') = carayolJ τ₀ sgn z₀ (fun τ' ↦ invX u τ' * Γ τ') := by
          rw [hinv_I]; exact carayolJ_right_mul_fixedPt τ₀ z₀ gℝ hg hfix Γ hΓ₀ (invX u)
        ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, htw.2.2.2.2]; rfl
      have hadd' : carayolRightMulFun d e₀ z₀ q (c.re • u + c.im • (Complex.I • u)) =
          carayolRightMulFun d e₀ z₀ q (c.re • u) + carayolRightMulFun d e₀ z₀ q (c.im • (Complex.I • u)) := by
        have hm : (fun τ' ↦ invX (c.re • u + c.im • (Complex.I • u)) τ' * Γ τ') =
            (fun τ' ↦ invX (c.re • u) τ' * Γ τ') + (fun τ' ↦ invX (c.im • (Complex.I • u)) τ' * Γ τ') := by funext τ'; simp [hinv_add, add_mul]
        ext τ i j; change carayolTangentMap τ₀ sgn z₀ _ τ i j = _; rw [hm, htw.2.2.1]; rfl
      rw [hc, RingHom.id_apply, hadd', hmR, hmR, hmI]
      ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; nth_rw 3 [← Complex.re_add_im c]; ring }

/-- `carayolRightMulLin` acts as scalar `ξ = UpperHalfPlane.denom gℝ z₀` at `τ₀` and right
multiplication by `(ramQuatToMat F d τ q).map star` at `τ ≠ τ₀`, commuting with `carayolCMActionLin`. -/
theorem carayolRightMulFun_blocks {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) {gℝ : GL (Fin 2) ℝ}
    (hg : 0 < gℝ.det.val) (hell : gℝ.IsElliptic)
    (q : carayolAlg D (cmCompositum F d)) (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (u : carayolTangentSpace F) :
    let z₀ := UpperHalfPlane.fixedPt gℝ hell
    let ξ := UpperHalfPlane.denom gℝ z₀
    (carayolRightMulFun d e₀ z₀ q u τ₀ = ξ • u τ₀) ∧
    (∀ τ, τ ≠ τ₀ → ∀ i j, carayolRightMulFun d e₀ z₀ q u τ i j =
      ((Matrix.of (u τ)) * (ramQuatToMat F d τ q).map star) i j) := by
  intro z₀ ξ
  obtain ⟨_, _, _, hconj⟩ := carayol_elliptic_trace_det_of_fixedPt hg hell
  have hsgn_neg : ¬ (0 < (-1 : ℝ)) := by norm_num
  refine ⟨?_, fun τ hτ i j ↦ ?_⟩
  · ext i j
    let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i' j' ↦ if j' = 0 then u τ₀ i' 0 else star (u τ₀ i' 1)
    have hmul : (A * uhpDiagMatrixInv z₀ * splitQuatToMat F d e₀ q) * uhpDiagMatrix z₀ =
        A * Matrix.diagonal ![ξ, starRingEnd ℂ ξ] := by
      rw [hq₀, mul_assoc (A * _)]
      change A * uhpDiagMatrixInv z₀ * ((gℝ.val.map (algebraMap ℝ ℂ)) * uhpDiagMatrix (UpperHalfPlane.fixedPt gℝ hell)) = _
      rw [hconj]
      change (A * uhpDiagMatrixInv z₀) * (uhpDiagMatrix z₀ * Matrix.diagonal ![ξ, starRingEnd ℂ ξ]) = _
      rw [← mul_assoc (A * uhpDiagMatrixInv z₀), mul_assoc A (uhpDiagMatrixInv z₀), (uhpDiagMatrix_spec z₀).2.2, mul_one]
    have hinv : splitTangentInv (-1) z₀ (Matrix.of (u τ₀)) = A * uhpDiagMatrixInv z₀ := by simp [splitTangentInv, hsgn_neg, A]
    have hq' : carayolRealEmb F d e₀ q τ₀ = splitQuatToMat F d e₀ q := by open scoped Classical in simp [carayolRealEmb]
    open scoped Classical in simp only [carayolRightMulFun, carayolTangentMap, carayolTangentInvMap, ↓reduceIte, hq', hinv, splitTangentFun, hsgn_neg, hmul]
    fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  · open scoped Classical in
    simp only [carayolRightMulFun, carayolTangentMap, carayolTangentInvMap, carayolRealEmb, hτ, ↓reduceIte, hsgn_neg]
    change (starRingEnd ℂ) (((Matrix.of (fun i j ↦ (starRingEnd ℂ) (u τ i j))) * ramQuatToMat F d τ q) i j) = _
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Fin.sum_univ_two, map_add, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply]; rfl

/-- Kuga–Sato coincidence differential `Prod.map (lam • 1) (pi fun i ↦ (2 α_i) • R_γ)` on `ℂ × (Fin ν → V)`. -/
def carayolRightCoincidenceDiff {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z₀ : UpperHalfPlane) (lam : ℂ)
    {ν : ℕ} (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val)
    (hfix : gℝ • z₀ = z₀) (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (α : Fin ν → 𝓞 (cmCompositum F d)) : Module.End ℂ (ℂ × (Fin ν → carayolTangentSpace F)) :=
  let R := carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀
  LinearMap.prodMap (lam • (1 : Module.End ℂ ℂ))
    (LinearMap.pi fun i : Fin ν ↦ ((carayolCMActionLin τ₀ d z₀ (2 * α i)).comp R).comp (LinearMap.proj i))

/-- Tangent polynomial `det(1 - t • K)` for `carayolRightCoincidenceDiff`. -/
def carayolRightCoincidencePoly {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z₀ : UpperHalfPlane) (lam : ℂ)
    {ν : ℕ} (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val)
    (hfix : gℝ • z₀ = z₀) (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (α : Fin ν → 𝓞 (cmCompositum F d)) : Polynomial ℂ :=
  (1 - C lam * X) * ∏ i : Fin ν, carayolEndDetPoly
    ((carayolCMActionLin τ₀ d z₀ (2 * α i)).comp (carayolRightMulLin d e₀ z₀ q gℝ hg hfix hq₀))

theorem eval_carayolRightCoincidencePoly {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z₀ : UpperHalfPlane) (lam : ℂ)
    {ν : ℕ} (q : carayolAlg D (cmCompositum F d)) (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val)
    (hfix : gℝ • z₀ = z₀) (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (α : Fin ν → 𝓞 (cmCompositum F d)) (t : ℂ) :
    (carayolRightCoincidencePoly d e₀ z₀ lam q gℝ hg hfix hq₀ α).eval t =
      LinearMap.det ((1 : Module.End ℂ (ℂ × (Fin ν → carayolTangentSpace F))) -
        t • carayolRightCoincidenceDiff d e₀ z₀ lam q gℝ hg hfix hq₀ α) := by
  rw [carayolRightCoincidenceDiff, carayol_tangent_det_prod]
  simp only [carayolRightCoincidencePoly, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_prod,
    eval_carayolEndDetPoly, mul_comm lam t]

/-- **Carayol Kuga–Sato Coincidence `New.Variety.IsTangentPoly`** for right multiplication `R_γ`. -/
theorem carayol_right_coincidence_isTangentPoly {R : Type} [CommRing R] [Algebra R ℂ]
    {W Y : Over (Spec (CommRingCat.of R))} {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (z₀ : UpperHalfPlane) (lam : ℂ) {ν : ℕ} (q : carayolAlg D (cmCompositum F d))
    (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val) (hfix : gℝ • z₀ = z₀)
    (hq₀ : splitQuatToMat F d e₀ q = gℝ.val.map (algebraMap ℝ ℂ))
    (α : Fin ν → 𝓞 (cmCompositum F d)) (c v : W ⟶ Y) (pt : New.specOver R ℂ ⟶ W)
    (φ : ℂ × (Fin ν → carayolTangentSpace F) → (New.specOver R ℂ ⟶ W)) (hφ0 : φ 0 = pt)
    (hhol : New.HolomorphicAt (fun x ↦ (φ x).left) 0)
    (himm : New.IsHolomorphicImmersionAt (fun x ↦ (φ x ≫ c).left) 0)
    (hK : ∀ᶠ x in nhds (0 : ℂ × (Fin ν → carayolTangentSpace F)),
      φ x ≫ v = φ (carayolRightCoincidenceDiff d e₀ z₀ lam q gℝ hg hfix hq₀ α x) ≫ c) :
    New.Variety.IsTangentPoly (ν * carayolAbelianDim F + 1)
      ((New.Variety.algPoints ℂ (CommRingCat.of R)).map c)
      ((New.Variety.algPoints ℂ (CommRingCat.of R)).map v)
      ⟨pt⟩ (carayolRightCoincidencePoly d e₀ z₀ lam q gℝ hg hfix hq₀ α) := by
  refine carayol_kugaSato_isTangentPoly c v pt φ hφ0 hhol himm _ hK _ fun t ↦ ?_
  have h0 : (carayolRightCoincidencePoly d e₀ z₀ lam q gℝ hg hfix hq₀ α).eval 0 = 1 := by
    simp only [carayolRightCoincidencePoly, eval_mul, eval_sub, eval_one, eval_C, eval_X, eval_prod,
      eval_carayolEndDetPoly, zero_smul, sub_zero, Module.End.one_eq_id, LinearMap.det_id,
      Finset.prod_const_one, mul_zero, mul_one]
  rw [h0, one_mul, eval_carayolRightCoincidencePoly]

end RightMulOperator

section GeometricLocalTermAndIndex

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- Actual geometric Lie roots coming from `P_fib(t) * star (P_fib(1))`:
`(2, 2)` at `τ₀` (`μ₁` on `X`, `μ₂` on `1`) for both `cmEmbAt τ₀` and `star (cmEmbAt τ₀)`;
`(0, 4)` at `cmEmbAt τ` (`τ ≠ τ₀`), and `(4, 0)` at `star (cmEmbAt τ)` (`τ ≠ τ₀`). -/
def carayolGeomLieRoots (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ)
    {d : ℕ} [Fact (d % 4 = 3)] (σ : cmCompositum F d →+* ℂ) : Multiset (Polynomial ℂ) :=
  let τ := InfinitePlace.mk (σ.comp (algebraMap F (cmCompositum F d)))
  open scoped Classical in
  if τ = τ₀ then Multiset.ofList [C (μ₁ τ₀) * X, C (μ₁ τ₀) * X, C (μ₂ τ₀), C (μ₂ τ₀)]
  else if σ = cmEmbAt F d τ then Multiset.ofList [C (μ₁ τ), C (μ₂ τ), C (μ₁ τ), C (μ₂ τ)]
  else Multiset.ofList [C (μ₁ τ) * X, C (μ₂ τ) * X, C (μ₁ τ) * X, C (μ₂ τ) * X]

omit [IsTotallyReal F] in
lemma carayolGeomLieRoots_card {d : ℕ} [Fact (d % 4 = 3)] (τ₀ : InfinitePlace F)
    (μ₁ μ₂ : InfinitePlace F → ℂ) (σ : cmCompositum F d →+* ℂ) :
    (carayolGeomLieRoots τ₀ μ₁ μ₂ σ).card = 4 := by
  unfold carayolGeomLieRoots; dsimp only; split_ifs <;> rfl

/-- Geometric Woods Hole fiber local term polynomial matching `P_base(t)/P_base(1) * P_fib(t) * star(P_fib(1))`. -/
def carayolGeomLocalTerm {d ν : ℕ} [Fact (d % 4 = 3)] (τ₀ : InfinitePlace F) (μ₁ μ₂ : InfinitePlace F → ℂ)
    (α : Fin ν → 𝓞 (cmCompositum F d)) : Polynomial ℂ :=
  ((C (μ₁ τ₀) * X - C (μ₂ τ₀)) * C ((μ₁ τ₀ - μ₂ τ₀)⁻¹)) *
    ∏ i : Fin ν, ∏ σ : cmCompositum F d →+* ℂ,
      ((carayolGeomLieRoots τ₀ μ₁ μ₂ σ).map fun t ↦ 1 - C (σ (α i : cmCompositum F d)) * t).prod

/-- Fiber-grouped Lefschetz summation lemma (`Lefschetz.finsum_image_eq_zero_of_fibers` analogue):
if `∑ᶠ s ∈ S, f s = 0` for finite `S` and each fiber `{s' ∈ S | cls s' = cls s}` has cardinality
`m (cls s) * D` (`D ≠ 0`) with `f` constant on fibers, then `∑ᶠ b ∈ cls '' S, m b * f_base b = 0`. -/
theorem carayol_finsum_image_eq_zero_of_fibers {α β : Type*} {S : Set α} (hS : S.Finite)
    (cls : α → β) (f : α → ℂ) (f_base : β → ℂ) (m : β → ℕ) (D : ℕ) (hD : (D : ℂ) ≠ 0)
    (hf_eq : ∀ s ∈ S, f s = f_base (cls s))
    (h_card : ∀ b ∈ cls '' S, Nat.card {s ∈ S | cls s = b} = m b * D)
    (h_sum : ∑ᶠ s ∈ S, f s = 0) :
    ∑ᶠ b ∈ cls '' S, (m b : ℂ) * f_base b = 0 := by
  classical
  have hB : (cls '' S).Finite := hS.image cls
  have hB_eq : hB.toFinset = hS.toFinset.image cls := by ext b; simp [hB.mem_toFinset, hS.mem_toFinset]
  rw [finsum_mem_eq_finite_toFinset_sum _ hS] at h_sum
  rw [finsum_mem_eq_finite_toFinset_sum _ hB, hB_eq]
  rw [← Finset.sum_fiberwise_of_maps_to (t := hS.toFinset.image cls)
    (fun s hs ↦ Finset.mem_image_of_mem cls hs) f] at h_sum
  have h_fiber (b : β) (hb : b ∈ hS.toFinset.image cls) :
      (∑ s ∈ hS.toFinset.filter (fun s ↦ cls s = b), f s) = (D : ℂ) * ((m b : ℂ) * f_base b) := by
    have hbS : b ∈ cls '' S := by simpa [← hB_eq, hB.mem_toFinset] using hb
    have hcongr : ∑ s ∈ hS.toFinset.filter (fun s ↦ cls s = b), f s =
        ∑ _ ∈ hS.toFinset.filter (fun s ↦ cls s = b), f_base b :=
      Finset.sum_congr rfl fun s hs ↦ by
        obtain ⟨hsS, rfl⟩ := Finset.mem_filter.mp hs; exact hf_eq s (hS.mem_toFinset.mp hsS)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard' : (hS.toFinset.filter (fun s ↦ cls s = b)).card = m b * D := by
      have hset : ({s ∈ S | cls s = b} : Set α) = (hS.toFinset.filter (fun s ↦ cls s = b) : Finset α) := by
        ext s; simp [hS.mem_toFinset]
      rw [← h_card b hbS, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset]
    rw [hcard', Nat.cast_mul]; ring
  have h_sum' : (D : ℂ) * ∑ b ∈ hS.toFinset.image cls, (m b : ℂ) * f_base b = 0 := by
    rw [Finset.mul_sum]; rw [← Finset.sum_congr rfl h_fiber]; exact h_sum
  exact (mul_eq_zero.mp h_sum').resolve_left hD

end GeometricLocalTermAndIndex

end Lib.HilbertGalois.Carayol
