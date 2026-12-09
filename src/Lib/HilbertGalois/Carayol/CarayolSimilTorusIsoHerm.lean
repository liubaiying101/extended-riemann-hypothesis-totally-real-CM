module

public import Lib.HilbertGalois.Carayol.CarayolSimilTorusIso

/-!
# Hermitian-Form Scaling Under `carayolSimilTorusIso`

Proves `carayolSimilTorusIso_herm`: the explicit torus isomorphism `Φ_{g₁, g₂, γ}` scales
`carayolHermitianPair` by `scale(g₂) / (scale(γ) * scale(g₁))` (exact isometry for `K_base`,
and exact polarized isogeny of multiplier `scale(h)` when `γ = 1, g₂ = g₁ * h`).
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

theorem carayolSimilTorusIso_herm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) (N₁ : ℕ)
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (u v : carayolTangentSpace F) :
    let e₀ := Classical.choice hsplit
    let s_rat : ℚ := carayolSimilScaleVal g₂ / (carayolSimilRatScale γ * carayolSimilScaleVal g₁)
    carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁
        (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁))
        (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u)
        (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ v) =
      (s_rat : ℂ) * carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁
        (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) u v := by
  intro e₀ s_rat
  classical
  let E := cmCompositum F d
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
  let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
  let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁)
  let Γ := carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ
  let c₁ := carayolSimilScaleVal g₁; let c₂ := carayolSimilScaleVal g₂; let q := carayolSimilRatScale γ
  have hc₁_pos := carayolSimilScaleVal_pos g₁; have hq_pos := carayolSimilRatScale_pos γ
  have hc₁C : (c₁ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc₁_pos.ne'
  have hqC : (q : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hq_pos.ne'
  have hγinv_sq : (γ.1⁻¹ : (carayolAlg D E)ˣ).val * carayolStar (γ.1⁻¹ : (carayolAlg D E)ˣ).val =
      ⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ := by
    have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
    have hcomm (x : carayolAlg D E) : x * ⟨(q : E), 0, 0, 0⟩ = ⟨(q : E), 0, 0, 0⟩ * x := by
      rcases x with ⟨_, _, _, _⟩; ext <;> simp <;> ring
    have hγm : (γ.1⁻¹ : _).val * γ.1.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 : carayolStar γ.1.val * carayolStar (γ.1⁻¹ : _).val = 1 := by
      rw [← carayolStar_mul ha hb, hγm]; ext <;> simp [carayolStar]
    have hmul : ((γ.1⁻¹ : _).val * γ.1.val) * (carayolStar γ.1.val * carayolStar (γ.1⁻¹ : _).val) =
        ⟨(q : E), 0, 0, 0⟩ * ((γ.1⁻¹ : _).val * carayolStar (γ.1⁻¹ : _).val) := by
      calc _ = (γ.1⁻¹ : _).val * (γ.1.val * carayolStar γ.1.val) * carayolStar (γ.1⁻¹ : _).val := by simp only [mul_assoc]
        _ = (γ.1⁻¹ : _).val * ⟨(q : E), 0, 0, 0⟩ * carayolStar (γ.1⁻¹ : _).val := by rw [carayolSimilRatScale_spec γ]
        _ = _ := by rw [hcomm, mul_assoc]
    rw [hγm, h1, one_mul] at hmul
    have hqinv := congrArg (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ * ·) hmul
    have hqq : (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ : carayolAlg D E) * ⟨(q : E), 0, 0, 0⟩ = 1 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_
      · simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.re_one, zero_mul, mul_zero,
          sub_zero, add_zero]
        rw [← Rat.cast_mul, inv_mul_cancel₀ hq_pos.ne', Rat.cast_one]
      · simp
      · simp
      · simp
    rw [← mul_assoc, hqq, one_mul, mul_one] at hqinv
    exact hqinv.symm
  let conjJ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (-sympJ0C) * Xᴴ * sympJ0C
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hconjJ_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : conjJ (A * B) = conjJ B * conjJ A := by
    dsimp [conjJ]; rw [Matrix.conjTranspose_mul]
    calc (-sympJ0C) * (Bᴴ * Aᴴ) * sympJ0C = (-sympJ0C) * Bᴴ * (sympJ0C * (-sympJ0C)) * Aᴴ * sympJ0C := by rw [hJ0]; simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hconjJ_conjJ (A : Matrix (Fin 2) (Fin 2) ℂ) : conjJ (conjJ A) = A := by
    have hJ0H : sympJ0Cᴴ = -sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    have hnegJ2 : (-sympJ0C) * (-sympJ0C) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    have hJ2 : sympJ0C * sympJ0C = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    dsimp [conjJ]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hJ0H, Matrix.conjTranspose_neg, hJ0H]
    simp only [← mul_assoc, hnegJ2]; rw [neg_mul, one_mul, mul_assoc, neg_neg, hJ2]; simp
  have h_prod_scale (invOp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (hmul : ∀ A B, invOp (A * B) = invOp B * invOp A) (hinv : ∀ A, invOp (invOp A) = A)
      (hsm : ∀ (r₀ : ℚ) A, invOp ((r₀ : ℂ) • A) = (r₀ : ℂ) • invOp A)
      {A Ainv B C : Matrix (Fin 2) (Fin 2) ℂ} (hAA : Ainv * A = 1) (hA : A * invOp A = (c₁ : ℂ) • 1)
      (hB : B * invOp B = ((q⁻¹ : ℚ) : ℂ) • 1) (hC : C * invOp C = (c₂ : ℂ) • 1) :
      (Ainv * B * C) * invOp (Ainv * B * C) = (s_rat : ℂ) • 1 := by
    have hAinv_eq : Ainv = ((c₁⁻¹ : ℚ) : ℂ) • invOp A := by
      have hm : A * (((c₁⁻¹ : ℚ) : ℂ) • invOp A) = 1 := by
        rw [mul_smul_comm, hA, smul_smul]; push_cast; rw [inv_mul_cancel₀ hc₁C, one_smul]
      calc Ainv = Ainv * (A * (((c₁⁻¹ : ℚ) : ℂ) • invOp A)) := by rw [hm, mul_one]
        _ = _ := by rw [← mul_assoc, hAA, one_mul]
    have hAinv_inv : Ainv * invOp Ainv = ((c₁⁻¹ : ℚ) : ℂ) • 1 := by
      rw [hAinv_eq, hsm c₁⁻¹, hinv, mul_smul_comm, ← hAinv_eq, hAA]
    calc (Ainv * B * C) * invOp (Ainv * B * C)
        = Ainv * B * (C * invOp C) * invOp B * invOp Ainv := by rw [hmul, hmul]; simp only [mul_assoc]
      _ = (c₂ : ℂ) • (Ainv * (B * invOp B) * invOp Ainv) := by
          rw [hC]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = (c₂ : ℂ) • (((q⁻¹ : ℚ) : ℂ) • (Ainv * invOp Ainv)) := by
          rw [hB]; simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ = (s_rat : ℂ) • 1 := by
          rw [hAinv_inv, smul_smul, smul_smul]
          congr 1
          dsimp [s_rat, c₁, c₂, q]; push_cast; field_simp [hc₁C, hqC]
  have hβ₁ : f₁.β.val = ⟨(c₁ : E), 0, 0, 0⟩ := by change (c₁ : E) • (1 : carayolAlg D E) = _; ext <;> simp [Algebra.smul_def]
  have hβ₂ : f₂.β.val = ⟨(c₂ : E), 0, 0, 0⟩ := by change (c₂ : E) • (1 : carayolAlg D E) = _; ext <;> simp [Algebra.smul_def]
  have hsplit_smul (r₀ : ℚ) : splitQuatToMat F d e₀ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by simp [splitQuatToMat]
  have hram_smul (τ : InfinitePlace F) (r₀ : ℚ) : ramQuatToMat F (D := D) d τ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
  have hΓ_0 : Γ τ₀ * conjJ (Γ τ₀) = (s_rat : ℂ) • 1 := by
    have hΓ0_eq : Γ τ₀ = ((carayolBetaRightMat f₁ τ₀)⁻¹ : GL (Fin 2) ℂ).val *
        splitQuatToMat F d e₀ (γ.1⁻¹ : _).val * (carayolBetaRightMat f₂ τ₀).val := by
      simp only [Γ, carayolTorusIsoMat, carayolRealEmb, ↓reduceIte]; rfl
    rw [hΓ0_eq]
    refine h_prod_scale conjJ hconjJ_mul hconjJ_conjJ
      (fun r₀ A ↦ by simp [conjJ, Matrix.conjTranspose_smul])
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) ?_ ?_ ?_
    · simpa [carayolBetaRightMat, conjJ, hβ₁, hsplit_smul] using f₁.isPos.1.choose_spec.symm
    · dsimp [conjJ]; rw [← splitQuatToMat_star d e₀ (γ.1⁻¹ : _).val,
        ← (splitQuatToMat_hom_and_trace d e₀).2.2.1, hγinv_sq, hsplit_smul]
    · simpa [carayolBetaRightMat, conjJ, hβ₂, hsplit_smul] using f₂.isPos.1.choose_spec.symm
  have hΓ_τ (τ : InfinitePlace F) (hne : τ ≠ τ₀) : Γ τ * (Γ τ)ᴴ = (s_rat : ℂ) • 1 := by
    have hram := hindef.2 τ hne
    have hΓτ_eq : Γ τ = ((carayolBetaRightMat f₁ τ)⁻¹ : GL (Fin 2) ℂ).val *
        ramQuatToMat F d τ (γ.1⁻¹ : _).val * (carayolBetaRightMat f₂ τ).val := by
      simp only [Γ, carayolTorusIsoMat, carayolRealEmb, hne, ↓reduceIte]; rfl
    rw [hΓτ_eq]
    refine h_prod_scale Matrix.conjTranspose Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose
      (fun r₀ A ↦ by simp [Matrix.conjTranspose_smul])
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]) ?_ ?_ ?_
    · simpa [carayolBetaRightMat, hne, hβ₁, hram_smul] using
        (exists_gl2_mul_conjTranspose_eq (f₁.isPos.2 τ hne)).choose_spec
    · rw [← ramQuatToMat_star d hram (γ.1⁻¹ : _).val, ← (ramQuatToMat_hom_and_trace d hram).2.2.1,
        hγinv_sq, hram_smul]
    · simpa [carayolBetaRightMat, hne, hβ₂, hram_smul] using
        (exists_gl2_mul_conjTranspose_eq (f₂.isPos.2 τ hne)).choose_spec
  have hArch (X Y : carayolComplexMatrix F) :
      carayolArchRiemann d e₀ P.α.val (fun τ ↦ X τ * Γ τ) (fun τ ↦ Y τ * Γ τ) =
        (s_rat : ℝ) * carayolArchRiemann d e₀ P.α.val X Y := by
    have h0_term : (X τ₀ * Γ τ₀) * ((-sympJ0C) * (Y τ₀ * Γ τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val =
        (s_rat : ℂ) • (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val) := by
      change (X τ₀ * Γ τ₀) * conjJ (Y τ₀ * Γ τ₀) * splitQuatToMat F d e₀ P.α.val =
        (s_rat : ℂ) • (X τ₀ * conjJ (Y τ₀) * splitQuatToMat F d e₀ P.α.val)
      rw [hconjJ_mul, mul_assoc (X τ₀) (Γ τ₀), ← mul_assoc (Γ τ₀), hΓ_0]
      simp [mul_assoc]
    have hτ_term (τ : InfinitePlace F) (hne : τ ≠ τ₀) :
        (X τ * Γ τ) * (Y τ * Γ τ)ᴴ * ramQuatToMat F d τ P.α.val =
          (s_rat : ℂ) • (X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val) := by
      rw [Matrix.conjTranspose_mul, mul_assoc (X τ) (Γ τ), ← mul_assoc (Γ τ), hΓ_τ τ hne]
      simp [mul_assoc]
    have hsC : (s_rat : ℂ) = ((s_rat : ℝ) : ℂ) := by push_cast; rfl
    have h0_re : (Complex.I * (Real.sqrt d : ℂ) *
          ((X τ₀ * Γ τ₀) * ((-sympJ0C) * (Y τ₀ * Γ τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val).trace).re =
        (s_rat : ℝ) * (Complex.I * (Real.sqrt d : ℂ) *
          (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val).trace).re := by
      rw [h0_term, Matrix.trace_smul, smul_eq_mul, hsC, mul_left_comm _ ((s_rat : ℝ) : ℂ), Complex.re_ofReal_mul]
    have hτ_re (τ : InfinitePlace F) (hne : τ ≠ τ₀) :
        (Complex.I * (Real.sqrt d : ℂ) *
          ((X τ * Γ τ) * (Y τ * Γ τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re =
        (s_rat : ℝ) * (Complex.I * (Real.sqrt d : ℂ) *
          (X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re := by
      rw [hτ_term τ hne, Matrix.trace_smul, smul_eq_mul, hsC, mul_left_comm _ ((s_rat : ℝ) : ℂ), Complex.re_ofReal_mul]
    simp only [carayolArchRiemann, h0_re]
    rw [Finset.sum_congr rfl fun τ hmem ↦ hτ_re τ (Finset.mem_erase.mp hmem).1, ← Finset.mul_sum]; ring
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz' := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w₂
  have hinv_u : carayolTangentInvMap τ₀ sgn w₂ (fun τ ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u τ)) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (u τ'')) τ' * Γ τ' := htz'.1 _
  have hinv_v : carayolTangentInvMap τ₀ sgn w₂ (fun τ ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ v τ)) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ' := htz'.1 _
  have hJ_v : carayolJ τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') =
      fun τ' ↦ (carayolJ τ₀ sgn w₁ (carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')))) τ' * Γ τ' := by
    have hIv : carayolTangentInvMap τ₀ sgn w₂ (fun τ ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ (Complex.I • v) τ)) =
        carayolJ τ₀ sgn w₂ (carayolTangentInvMap τ₀ sgn w₂ (fun τ ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ v τ))) := by
      rw [ContinuousLinearEquiv.map_smul]
      have h1 : (fun τ ↦ Matrix.of ((Complex.I • carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ v) τ)) =
          carayolTangentMap τ₀ sgn w₂ (carayolJ τ₀ sgn w₂ (carayolTangentInvMap τ₀ sgn w₂
            (fun τ ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ v τ)))) := by
        rw [htz'.2.2.2.2, htz'.2.1]; rfl
      rw [h1, htz'.1]
    have hIv₁ : carayolTangentInvMap τ₀ sgn w₁ (fun τ ↦ Matrix.of ((Complex.I • v) τ)) =
        carayolJ τ₀ sgn w₁ (carayolTangentInvMap τ₀ sgn w₁ (fun τ ↦ Matrix.of (v τ))) := by
      have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w₁
      have h1 : (fun τ ↦ Matrix.of ((Complex.I • v) τ)) =
          carayolTangentMap τ₀ sgn w₁ (carayolJ τ₀ sgn w₁ (carayolTangentInvMap τ₀ sgn w₁ (fun τ ↦ Matrix.of (v τ)))) := by
        rw [htz.2.2.2.2, htz.2.1]; rfl
      rw [h1, htz.1]
    rw [← hinv_v, ← hIv]
    exact (htz'.1 _).trans (by rw [hIv₁])
  simp only [carayolHermitianPair]
  rw [hinv_u, hinv_v, hJ_v, hArch, hArch]
  push_cast; ring

theorem carayolSimilTorusIso_comp {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ g₃ : carayolSimilAdelic D d) (γ₁ γ₂ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (u : carayolTangentSpace F) :
    carayolSimilTorusIso hindef hsplit d g₂ g₃ γ₂ (carayolSimilActUHP τ₀ hsplit γ₁ z₁)
      (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ₁ z₁ u) =
      carayolSimilTorusIso hindef hsplit d g₁ g₃ (γ₂ * γ₁) z₁ u := by
  let e₀ := Classical.choice hsplit
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz₂ := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl)
    (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ₁ z₁))
  have hact_mul : carayolSimilActUHP τ₀ hsplit γ₂ (carayolSimilActUHP τ₀ hsplit γ₁ z₁) =
      carayolSimilActUHP τ₀ hsplit (γ₂ * γ₁) z₁ :=
    (carayolSimilActUHP_mul τ₀ hsplit γ₂ γ₁ z₁).symm
  have hmat (τ : InfinitePlace F) :
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ₁ τ *
        carayolTorusIsoMat hindef d (e₀ := e₀) g₂ g₃ γ₂ τ =
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₃ (γ₂ * γ₁) τ := by
    dsimp [carayolTorusIsoMat]; simp only [mul_assoc]
    rw [← mul_assoc (carayolBetaRightMat _ τ).val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, ← mul_assoc (carayolRealEmb _ _ _ _ τ), ← carayolRealEmb_mul hindef d]
    congr 2
  ext τ i j
  have hinv : carayolTangentInvMap τ₀ sgn
      (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ₁ z₁))
      (fun τ'' ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ₁ z₁ u τ'')) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
        (fun τ'' ↦ Matrix.of (u τ'')) τ' * carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ₁ τ' :=
    htz₂.1 _
  change carayolTangentMap τ₀ sgn
    (carayolCanonZ hindef d (e₀ := e₀) g₃ (carayolSimilActUHP τ₀ hsplit γ₂ (carayolSimilActUHP τ₀ hsplit γ₁ z₁)))
    (fun τ' ↦ carayolTangentInvMap τ₀ sgn _
      (fun τ'' ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ₁ z₁ u τ'')) τ' *
      carayolTorusIsoMat hindef d (e₀ := e₀) g₂ g₃ γ₂ τ') τ i j = _
  rw [hinv, hact_mul]
  simp only [mul_assoc, hmat]; rfl

end Lib.HilbertGalois.Carayol
