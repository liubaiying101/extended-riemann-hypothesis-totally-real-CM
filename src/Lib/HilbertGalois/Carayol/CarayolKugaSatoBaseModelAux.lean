module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolComplexBClassifyAux1
public import Mathlib.Algebra.Order.Star.Rat
import Lib.HilbertGalois.Carayol.CarayolHermitianLandherr
import Lib.HilbertGalois.Carayol.CarayolSimilTorusIso
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Lib.Speed
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.TotallySplit

/-!
# Landherr & Symplectic Adjustment to a `G'(𝔸_f)`-Similitude Frame

Proves `carayol_adjust_classify_to_simil`: given the `carayol_complex_B_classify` output
`(β_big, w_big, g₀_big, Rτ_big, Φ_big)` and an adelic frame `IsCarayolFrameFor (N₁⁻¹ • β_big) x_ad_u`,
applies `carayol_hermitian_congruence_one` (`γ * star γ = β_x`) and `carayol_symp_unitary_decomp`
to produce `(g_x, z_x, γ, Ψ)` modelling the fibre directly on `carayolSignedFrameMulSimil f₁ g_x`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section AdjustClassify

/-- Adjusts the output of `carayol_complex_B_classify` (at scale `N₁`) via Landherr congruence
`γ * γ* = β_x` and `carayol_symp_unitary_decomp` to a scale-1 `g_x ∈ carayolSimilAdelic D d`,
`z_x ∈ ℍ`, and `ℂ`-linear equivalence `Ψ : V ≃L[ℂ] carayolTangentSpace F` matching
`carayolBetaPeriodMap f_x z_x (· * γ)`, `carayolQuatActionFun`, and `N₁ • carayolArchRiemann`. -/
theorem carayol_adjust_classify_to_simil {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hF2 : 2 ≤ Module.finrank ℚ F)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {N₁ : ℕ} (hN₁_pos : 0 < N₁)
    {V : Type} [New.FinComplexSpace V]
    (FB : carayolAlg D (cmCompositum F d) →+* (V →L[ℂ] V)) (v₀ : V)
    (E_V : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (β_big : (carayolAlg D (cmCompositum F d))ˣ) (w_big : UpperHalfPlane)
    (g₀_big : GL (Fin 2) ℂ) (Rτ_big : ∀ τ : InfinitePlace F, τ ≠ τ₀ → GL (Fin 2) ℂ)
    (Φ_big : V ≃L[ℂ] carayolTangentSpace F)
    (hβ_pos : IsCarayolPosBeta e₀ β_big)
    (hg₀_big : splitQuatToMat F d e₀ β_big.val = g₀_big.val * carayolSplitStar g₀_big.val)
    (hRτ_big : ∀ τ (hτ : τ ≠ τ₀), ramQuatToMat F d τ β_big.val = (Rτ_big τ hτ).val * (Rτ_big τ hτ).valᴴ)
    (hΦ_gen : ∀ a, Φ_big (FB a v₀) = fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) w_big
      (fun τ' ↦ carayolRealEmb F d e₀ a τ' * (if h : τ' = τ₀ then g₀_big.val else (Rτ_big τ' h).val)) τ i j)
    (hΦ_quat : ∀ q u, Φ_big (FB q u) = carayolQuatActionFun d e₀ w_big q (Φ_big u))
    (hΦ_E : ∀ u v, E_V u v = carayolArchRiemann d e₀ P.α.val
      (carayolTangentInvMap τ₀ (fun _ ↦ -1) w_big (fun τ ↦ Matrix.of (Φ_big u τ)))
      (carayolTangentInvMap τ₀ (fun _ ↦ -1) w_big (fun τ ↦ Matrix.of (Φ_big v τ))))
    (x_ad_u : carayolAdelicUnits D (cmCompositum F d))
    (hframe_x : IsCarayolFrameFor
      (carayolScaleUnit (N₁ : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hN₁_pos)) β_big) x_ad_u) :
    let E := cmCompositum F d
    ∃ (g_x : carayolSimilAdelic D d) (z_x : UpperHalfPlane) (γ : (carayolAlg D E)ˣ)
      (Ψ : V ≃L[ℂ] carayolTangentSpace F),
      carayolSimilScaleVal g_x = 1 ∧
      g_x.val = (Units.map (carayolDiagEmbE D E).toMonoidHom γ)⁻¹ * x_ad_u ∧
      (∀ b : carayolAlg D E,
        Ψ (FB b v₀) = carayolBetaPeriodMap
          (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_x) z_x (b * γ.val)) ∧
      (∀ q : carayolAlg D E, ∀ u : V, Ψ (FB q u) = carayolQuatActionFun d e₀ z_x q (Ψ u)) ∧
      (∀ u v : V, E_V u v = (N₁ : ℝ) * carayolArchRiemann d e₀ P.α.val
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) z_x (fun τ ↦ Matrix.of (Ψ u τ)))
        (carayolTangentInvMap τ₀ (fun _ ↦ -1) z_x (fun τ ↦ Matrix.of (Ψ v τ)))) := by
  let E := cmCompositum F d; let B := carayolAlg D E
  let β_x := carayolScaleUnit (N₁ : ℚ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hN₁_pos)) β_big
  let sN : ℝ := Real.sqrt N₁
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN₁_pos)
  have hsNC : (sN : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsN_pos.ne'
  have hsN_sq : (sN : ℂ) * (sN : ℂ) = (N₁ : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N₁)
  have hsN_inv_sq : (sN : ℂ)⁻¹ * (sN : ℂ)⁻¹ = ((N₁ : ℚ)⁻¹ : ℂ) := by
    rw [← mul_inv, hsN_sq]; push_cast; rfl
  let scGL (M : GL (Fin 2) ℂ) : GL (Fin 2) ℂ :=
    ⟨(sN : ℂ)⁻¹ • M.val, (sN : ℂ) • (M⁻¹ : _).val,
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hsNC, one_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one],
      by rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hsNC, one_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]⟩
  let g₀_x : GL (Fin 2) ℂ := scGL g₀_big
  let Rτ_x (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : GL (Fin 2) ℂ := scGL (Rτ_big τ hτ)
  have hβx_val : β_x.val = ((N₁ : ℚ)⁻¹ : E) • β_big.val := by
    simp [β_x, carayolScaleUnit]
  have hsp_scale : splitQuatToMat F d e₀ β_x.val = ((N₁ : ℚ)⁻¹ : ℂ) • splitQuatToMat F d e₀ β_big.val := by
    rw [hβx_val]; rcases β_big.val with ⟨_, _, _, _⟩; simp [splitQuatToMat, smul_eq_mul, smul_add, smul_smul]
  have hram_scale (τ : InfinitePlace F) : ramQuatToMat F d τ β_x.val = ((N₁ : ℚ)⁻¹ : ℂ) • ramQuatToMat F d τ β_big.val := by
    rw [hβx_val]; rcases β_big.val with ⟨_, _, _, _⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat, smul_eq_mul] <;> ring
  have hg₀_x : splitQuatToMat F d e₀ β_x.val = g₀_x.val * carayolSplitStar g₀_x.val := by
    have hst : carayolSplitStar g₀_x.val = (sN : ℂ)⁻¹ • carayolSplitStar g₀_big.val := by
      simp [g₀_x, scGL, carayolSplitStar, Matrix.conjTranspose_smul, Complex.star_def]
    rw [hsp_scale, hg₀_big, hst, show g₀_x.val = (sN : ℂ)⁻¹ • g₀_big.val from rfl,
      smul_mul_assoc, mul_smul_comm, smul_smul, hsN_inv_sq]
  have hRτ_x (τ : InfinitePlace F) (hτ : τ ≠ τ₀) :
      ramQuatToMat F d τ β_x.val = (Rτ_x τ hτ).val * (Rτ_x τ hτ).valᴴ := by
    rw [hram_scale τ, hRτ_big τ hτ, show (Rτ_x τ hτ).val = (sN : ℂ)⁻¹ • (Rτ_big τ hτ).val from rfl,
      Matrix.conjTranspose_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      smul_mul_assoc, mul_smul_comm, smul_smul, hsN_inv_sq]
  have hpos_x : IsCarayolPosBeta e₀ β_x :=
    ⟨⟨g₀_x, by simpa [carayolSplitStar] using hg₀_x⟩, fun τ hτ ↦ by
      rw [hram_scale τ, show ((N₁ : ℚ)⁻¹ : ℂ) = (((N₁ : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact (hβ_pos.2 τ hτ).smul (Complex.zero_lt_real.mpr (by positivity))⟩
  obtain ⟨γ, hγ⟩ := carayol_hermitian_congruence_one hindef hF2 d e₀ hframe_x hpos_x
  obtain ⟨-, ε_x, hframe_eq⟩ := hframe_x
  let g_x_u : carayolAdelicUnits D E := (Units.map (carayolDiagEmbE D E).toMonoidHom γ)⁻¹ * x_ad_u
  have hg_x_simil : g_x_u.val * carayolStarAdelic g_x_u.val =
      carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((1 : New.𝔸f ℚ) * ((ε_x⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    have hcm_comm (c : New.𝔸f E) (w : carayolAdelicAlg D E) :
        w * carayolCMInclAdelic D E c = carayolCMInclAdelic D E c * w := by
      rcases w with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolCMInclAdelic] <;> ring
    let ε_ad := carayolCMInclAdelic D E (New.finAdeleIncl ℚ E (ε_x.val : New.𝔸f ℚ))
    let ε_inv_ad := carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((ε_x⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))
    have hε_prod : ε_inv_ad * ε_ad = 1 := by
      dsimp [ε_ad, ε_inv_ad]; rw [← map_mul, ← map_mul,
        show ((ε_x⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ) * (ε_x.val : New.𝔸f ℚ) = 1 from by
          exact_mod_cast (show (ε_x⁻¹ * ε_x : (New.Ô ℚ)ˣ).val.val = 1 by simp), map_one, map_one]
    have hxx : x_ad_u.val * carayolStarAdelic x_ad_u.val = ε_inv_ad * carayolDiagEmbE D E β_x.val := by
      rw [hframe_eq, ← mul_assoc, hε_prod, one_mul]
    have hγi_mul : carayolDiagEmbE D E (γ⁻¹ : Bˣ).val * carayolDiagEmbE D E γ.val = 1 := by
      rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    have hγi_st : carayolStarAdelic (carayolDiagEmbE D E γ.val) *
        carayolStarAdelic (carayolDiagEmbE D E (γ⁻¹ : Bˣ).val) = 1 := by
      rw [← carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), hγi_mul]
      ext <;> simp [carayolStarAdelic]
    have hε_comm (w : carayolAdelicAlg D E) : w * ε_inv_ad = ε_inv_ad * w := hcm_comm _ w
    rw [one_mul]
    change (carayolDiagEmbE D E (γ⁻¹ : Bˣ).val * x_ad_u.val) *
      carayolStarAdelic (carayolDiagEmbE D E (γ⁻¹ : Bˣ).val * x_ad_u.val) = ε_inv_ad
    rw [carayolStarAdelic_mul (cmCompositum_star_algebraMap F d), mul_assoc,
      ← mul_assoc x_ad_u.val, hxx, ← hγ, map_mul, ← carayolStarAdelic_diagEmbE,
      mul_assoc ε_inv_ad, ← mul_assoc (carayolDiagEmbE D E (γ⁻¹ : Bˣ).val) ε_inv_ad, hε_comm,
      mul_assoc ε_inv_ad, mul_assoc (carayolDiagEmbE D E γ.val),
      ← mul_assoc (carayolDiagEmbE D E (γ⁻¹ : Bˣ).val), hγi_mul, one_mul, hγi_st, mul_one]
  let g_x : carayolSimilAdelic D d := ⟨g_x_u, ⟨1, ε_x⁻¹, one_pos, by simpa using hg_x_simil⟩⟩
  have hg_scale : carayolSimilScaleVal g_x = 1 := by
    have h1 := g_x.property.choose_spec.choose_spec.2
    have h2 : g_x.val.val * carayolStarAdelic g_x.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((algebraMap ℚ (New.𝔸f ℚ) 1) *
          ((ε_x⁻¹ : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by simpa using hg_x_simil
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos g_x) one_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h1.symm.trans h2)))
  let f_x := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g_x
  have hfx_β : f_x.β.val = 1 := by
    change ((carayolSimilScaleVal g_x : E) • (1 : B)) = 1; rw [hg_scale]; simp
  let g_x_mat (τ : InfinitePlace F) : GL (Fin 2) ℂ := if h : τ = τ₀ then g₀_x else Rτ_x τ h
  let γ_mat (τ : InfinitePlace F) : GL (Fin 2) ℂ :=
    ⟨carayolRealEmb F d e₀ γ.val τ, carayolRealEmb F d e₀ (γ⁻¹ : Bˣ).val τ,
      by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, mul_inv_cancel, Units.val_one, carayolRealEmb_one hindef d],
      by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, inv_mul_cancel, Units.val_one, carayolRealEmb_one hindef d]⟩
  let T (τ : InfinitePlace F) : GL (Fin 2) ℂ := (g_x_mat τ)⁻¹ * γ_mat τ * carayolBetaRightMat f_x τ
  have hT_0 : (T τ₀).val * carayolSplitStar (T τ₀).val = 1 := by
    have hfx_0 : (carayolBetaRightMat f_x τ₀).val * carayolSplitStar (carayolBetaRightMat f_x τ₀).val = 1 := by
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = (carayolBetaRightMat f_x τ₀).val *
          carayolSplitStar (carayolBetaRightMat f_x τ₀).val := by
        rw [← (splitQuatToMat_hom_and_trace (F := F) d e₀).1, ← hfx_β]
        simpa [carayolBetaRightMat, carayolSplitStar] using f_x.isPos.1.choose_spec
      exact h1.symm
    have hγ_0 : (γ_mat τ₀).val * carayolSplitStar (γ_mat τ₀).val = splitQuatToMat F d e₀ β_x.val := by
      have hre : (γ_mat τ₀).val = splitQuatToMat F d e₀ γ.val := by simp [γ_mat, carayolRealEmb]
      rw [hre]; dsimp only [carayolSplitStar]
      rw [← splitQuatToMat_star d e₀ γ.val, ← (splitQuatToMat_hom_and_trace d e₀).2.2.1, hγ]
    have hg0_eq : g_x_mat τ₀ = g₀_x := dite_eq_left rfl
    have hg0_st : carayolSplitStar g₀_x.val * carayolSplitStar (g₀_x⁻¹ : _).val = 1 := by
      rw [← carayolSplitStar_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, carayolSplitStar_one]
    change ((g_x_mat τ₀)⁻¹ : _).val * (γ_mat τ₀).val * (carayolBetaRightMat f_x τ₀).val *
      carayolSplitStar (((g_x_mat τ₀)⁻¹ : _).val * (γ_mat τ₀).val * (carayolBetaRightMat f_x τ₀).val) = 1
    rw [hg0_eq, carayolSplitStar_mul, carayolSplitStar_mul]
    calc (g₀_x⁻¹ : _).val * (γ_mat τ₀).val * (carayolBetaRightMat f_x τ₀).val *
          (carayolSplitStar (carayolBetaRightMat f_x τ₀).val *
            (carayolSplitStar (γ_mat τ₀).val * carayolSplitStar (g₀_x⁻¹ : _).val))
        = (g₀_x⁻¹ : _).val * ((γ_mat τ₀).val * ((carayolBetaRightMat f_x τ₀).val *
            carayolSplitStar (carayolBetaRightMat f_x τ₀).val) * carayolSplitStar (γ_mat τ₀).val) *
            carayolSplitStar (g₀_x⁻¹ : _).val := by simp only [mul_assoc]
      _ = (g₀_x⁻¹ : _).val * (g₀_x.val * carayolSplitStar g₀_x.val) * carayolSplitStar (g₀_x⁻¹ : _).val := by
            rw [hfx_0, mul_one, hγ_0, hg₀_x]
      _ = ((g₀_x⁻¹ : _).val * g₀_x.val) * (carayolSplitStar g₀_x.val * carayolSplitStar (g₀_x⁻¹ : _).val) := by
            simp only [mul_assoc]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hg0_st]
  have hT_τ (τ : InfinitePlace F) (hτ : τ ≠ τ₀) : (T τ).val * (T τ).valᴴ = 1 := by
    have hfx_τ : (carayolBetaRightMat f_x τ).val * (carayolBetaRightMat f_x τ).valᴴ = 1 := by
      have hram1 : ramQuatToMat F (D := D) d τ 1 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
      have h1 : (carayolBetaRightMat f_x τ).val * (carayolBetaRightMat f_x τ).valᴴ =
          ramQuatToMat F d τ f_x.β.val := by
        simpa [carayolBetaRightMat, hτ] using (exists_gl2_mul_conjTranspose_eq (f_x.isPos.2 τ hτ)).choose_spec
      rw [h1, hfx_β, hram1]
    have hγ_τ : (γ_mat τ).val * (γ_mat τ).valᴴ = ramQuatToMat F d τ β_x.val := by
      have hre : (γ_mat τ).val = ramQuatToMat F d τ γ.val := by simp [γ_mat, carayolRealEmb, hτ]
      rw [hre, ← ramQuatToMat_star d (hindef.2 τ hτ) γ.val,
        ← (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1, hγ]
    have hgτ_eq : g_x_mat τ = Rτ_x τ hτ := dite_eq_right hτ
    have hgτ_st : (Rτ_x τ hτ).valᴴ * ((Rτ_x τ hτ)⁻¹ : _).valᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.conjTranspose_one]
    change ((g_x_mat τ)⁻¹ : _).val * (γ_mat τ).val * (carayolBetaRightMat f_x τ).val *
      (((g_x_mat τ)⁻¹ : _).val * (γ_mat τ).val * (carayolBetaRightMat f_x τ).val)ᴴ = 1
    rw [hgτ_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc ((Rτ_x τ hτ)⁻¹ : _).val * (γ_mat τ).val * (carayolBetaRightMat f_x τ).val *
          ((carayolBetaRightMat f_x τ).valᴴ * ((γ_mat τ).valᴴ * ((Rτ_x τ hτ)⁻¹ : _).valᴴ))
        = ((Rτ_x τ hτ)⁻¹ : _).val * ((γ_mat τ).val * ((carayolBetaRightMat f_x τ).val *
            (carayolBetaRightMat f_x τ).valᴴ) * (γ_mat τ).valᴴ) * ((Rτ_x τ hτ)⁻¹ : _).valᴴ := by simp only [mul_assoc]
      _ = ((Rτ_x τ hτ)⁻¹ : _).val * ((Rτ_x τ hτ).val * (Rτ_x τ hτ).valᴴ) * ((Rτ_x τ hτ)⁻¹ : _).valᴴ := by
            rw [hfx_τ, mul_one, hγ_τ, hRτ_x τ hτ]
      _ = (((Rτ_x τ hτ)⁻¹ : _).val * (Rτ_x τ hτ).val) * ((Rτ_x τ hτ).valᴴ * ((Rτ_x τ hτ)⁻¹ : _).valᴴ) := by
            simp only [mul_assoc]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, hgτ_st]
  obtain ⟨u₀, gℝ, hu₀, hgℝ_pos, hT₀_eq⟩ := carayol_symp_unitary_decomp (T τ₀).val hT_0
  let z_x : UpperHalfPlane := gℝ⁻¹ • w_big
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htw_big := carayolTangentMap_intertwines τ₀ sgn hsgn w_big
  have htw_x := carayolTangentMap_intertwines τ₀ sgn hsgn z_x
  have hJ_conj (X : carayolComplexMatrix F) :
      (fun τ' ↦ (carayolJ τ₀ sgn w_big X) τ' * (T τ').val) = carayolJ τ₀ sgn z_x (fun τ' ↦ X τ' * (T τ').val) := by
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ
      have hconj : gℝ.val * uhpComplexMatrix z_x = uhpComplexMatrix w_big * gℝ.val := by
        have hw : gℝ • z_x = w_big := by simp [z_x]
        simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hw] using
          congrArg (· * gℝ.val) (uhpComplexMatrix_conj_eq gℝ hgℝ_pos z_x)
      have hconjC : (T τ).val * (uhpComplexMatrix z_x).map (algebraMap ℝ ℂ) =
          (uhpComplexMatrix w_big).map (algebraMap ℝ ℂ) * (T τ).val := by
        rw [hT₀_eq, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm,
        smul_mul_assoc, mul_assoc, hconjC]
    · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]
  let R_T_fun : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn z_x
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w τ'')) τ' * (T τ').val) τ i j
  let R_T_inv : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn w_big
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn z_x (fun τ'' ↦ Matrix.of (w τ'')) τ' * ((T τ')⁻¹ : _).val) τ i j
  have hinv_add (W₁ W₂ : carayolComplexMatrix F) :
      carayolTangentInvMap τ₀ sgn w_big (W₁ + W₂) =
        carayolTangentInvMap τ₀ sgn w_big W₁ + carayolTangentInvMap τ₀ sgn w_big W₂ := by
    rw [← htw_big.1 (carayolTangentInvMap τ₀ sgn w_big W₁ + carayolTangentInvMap τ₀ sgn w_big W₂),
      htw_big.2.2.1, htw_big.2.1, htw_big.2.1]
  have hinv_smul (r : ℝ) (W : carayolComplexMatrix F) :
      carayolTangentInvMap τ₀ sgn w_big (r • W) = r • carayolTangentInvMap τ₀ sgn w_big W := by
    rw [← htw_big.1 (r • carayolTangentInvMap τ₀ sgn w_big W), htw_big.2.2.2.1, htw_big.2.1]
  have hRT_add (w₁ w₂) : R_T_fun (w₁ + w₂) = R_T_fun w₁ + R_T_fun w₂ := by
    ext τ i j; change carayolTangentMap τ₀ sgn z_x _ τ i j = _
    have h1 : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of ((w₁ + w₂) τ'')) τ' * (T τ').val) =
        (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w₁ τ'')) τ' * (T τ').val) +
        (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w₂ τ'')) τ' * (T τ').val) := by
      funext τ'; change carayolTangentInvMap τ₀ sgn w_big ((fun τ'' ↦ Matrix.of (w₁ τ'')) + (fun τ'' ↦ Matrix.of (w₂ τ''))) τ' * _ = _
      rw [hinv_add, Pi.add_apply, add_mul]; rfl
    rw [h1, htw_x.2.2.1]; rfl
  have hRT_I (w) : R_T_fun (Complex.I • w) = Complex.I • R_T_fun w := by
    have hIw : carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of ((Complex.I • w) τ'')) =
        carayolJ τ₀ sgn w_big (carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w τ''))) := by
      have h1 : (fun τ'' ↦ Matrix.of ((Complex.I • w) τ'')) =
          carayolTangentMap τ₀ sgn w_big (carayolJ τ₀ sgn w_big (carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w τ'')))) := by
        rw [htw_big.2.2.2.2, htw_big.2.1]; rfl
      rw [h1, htw_big.1]
    ext τ i j; change carayolTangentMap τ₀ sgn z_x _ τ i j = Complex.I * carayolTangentMap τ₀ sgn z_x _ τ i j
    rw [hIw, hJ_conj, htw_x.2.2.2.2]; rfl
  have hRT_smul (c : ℂ) (w) : R_T_fun (c • w) = c • R_T_fun w := by
    have hre (r : ℝ) (u) : R_T_fun ((r : ℂ) • u) = (r : ℂ) • R_T_fun u := by
      ext τ i j; change carayolTangentMap τ₀ sgn z_x _ τ i j = (r : ℂ) * carayolTangentMap τ₀ sgn z_x _ τ i j
      have h1 : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (((r : ℂ) • u) τ'')) τ' * (T τ').val) =
          r • (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (u τ'')) τ' * (T τ').val) := by
        funext τ'; change carayolTangentInvMap τ₀ sgn w_big (r • fun τ'' ↦ Matrix.of (u τ'')) τ' * _ = _
        rw [hinv_smul, Pi.smul_apply, smul_mul_assoc]; rfl
      rw [h1, htw_x.2.2.2.1]; rfl
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, hRT_add, hre c.re, mul_comm (c.im : ℂ), mul_smul, hRT_I, hre c.im,
      ← mul_smul, mul_comm Complex.I, ← add_smul, Complex.re_add_im]
  let R_T_lin : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := R_T_fun, invFun := R_T_inv, map_add' := hRT_add, map_smul' := hRT_smul
      left_inv := fun w ↦ by
        ext τ i j; change carayolTangentMap τ₀ sgn w_big _ τ i j = w τ i j
        have h1 : (fun τ' ↦ carayolTangentInvMap τ₀ sgn z_x (fun τ'' ↦ Matrix.of (R_T_fun w τ'')) τ' * ((T τ')⁻¹ : _).val) =
            carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (w τ'')) := by
          funext τ'; rw [show carayolTangentInvMap τ₀ sgn z_x (fun τ'' ↦ Matrix.of (R_T_fun w τ'')) =
            fun τ'' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ₃ ↦ Matrix.of (w τ₃)) τ'' * (T τ'').val from htw_x.1 _,
            mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        rw [h1]; exact congrFun (congrFun (congrFun (htw_big.2.1 _) τ) i) j
      right_inv := fun w ↦ by
        ext τ i j; change carayolTangentMap τ₀ sgn z_x _ τ i j = w τ i j
        have h1 : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (R_T_inv w τ'')) τ' * (T τ').val) =
            carayolTangentInvMap τ₀ sgn z_x (fun τ'' ↦ Matrix.of (w τ'')) := by
          funext τ'; rw [show carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (R_T_inv w τ'')) =
            fun τ'' ↦ carayolTangentInvMap τ₀ sgn z_x (fun τ₃ ↦ Matrix.of (w τ₃)) τ'' * ((T τ'')⁻¹ : _).val from htw_big.1 _,
            mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
        rw [h1]; exact congrFun (congrFun (congrFun (htw_x.2.1 _) τ) i) j }
  let scV : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := fun w ↦ (sN : ℂ)⁻¹ • w, invFun := fun w ↦ (sN : ℂ) • w
      map_add' := fun _ _ ↦ smul_add _ _ _, map_smul' := fun _ _ ↦ smul_comm _ _ _
      left_inv := fun w ↦ by dsimp only; rw [smul_smul, mul_inv_cancel₀ hsNC, one_smul]
      right_inv := fun w ↦ by dsimp only; rw [smul_smul, inv_mul_cancel₀ hsNC, one_smul] }
  let Ψ : V ≃L[ℂ] carayolTangentSpace F :=
    Φ_big.trans (scV.trans R_T_lin).toContinuousLinearEquiv
  have hΨ_inv (u : V) : carayolTangentInvMap τ₀ sgn z_x (fun τ ↦ Matrix.of (Ψ u τ)) =
      fun τ' ↦ sN⁻¹ • (carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (Φ_big u τ'')) τ' * (T τ').val) := by
    have h1 : carayolTangentInvMap τ₀ sgn z_x (fun τ ↦ Matrix.of (Ψ u τ)) =
        fun τ' ↦ carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (((sN : ℂ)⁻¹ • Φ_big u) τ'')) τ' * (T τ').val :=
      htw_x.1 _
    rw [h1]; funext τ'
    have h2 : (fun τ'' ↦ Matrix.of (((sN : ℂ)⁻¹ • Φ_big u) τ'')) = sN⁻¹ • (fun τ'' ↦ Matrix.of (Φ_big u τ'')) := by
      ext τ'' i j; simp [Complex.real_smul]
    rw [h2, hinv_smul, Pi.smul_apply, smul_mul_assoc]
  refine ⟨g_x, z_x, γ, Ψ, hg_scale, rfl, fun b ↦ ?_, fun q u ↦ ?_, fun u v ↦ ?_⟩
  · ext τ i j
    have hinv_b : carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (Φ_big (FB b v₀) τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ b τ' * (if h : τ' = τ₀ then g₀_big.val else (Rτ_big τ' h).val) := by
      rw [show (fun τ'' ↦ Matrix.of (Φ_big (FB b v₀) τ'')) = carayolTangentMap τ₀ sgn w_big _ from by
        ext τ'' a' b'; exact congrFun (congrFun (congrFun (hΦ_gen b) τ'') a') b', htw_big.1]
    have hmat_eq : carayolTangentInvMap τ₀ sgn z_x (fun τ'' ↦ Matrix.of (Ψ (FB b v₀) τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ (b * γ.val) τ' * (carayolBetaRightMat f_x τ').val := by
      rw [hΨ_inv]; funext τ'; rw [hinv_b,
        show sN⁻¹ • (carayolRealEmb F d e₀ b τ' * (if h : τ' = τ₀ then g₀_big.val else (Rτ_big τ' h).val) * (T τ').val) =
          carayolRealEmb F d e₀ b τ' * (g_x_mat τ').val * (T τ').val from by
          rw [← smul_mul_assoc]; congr 1
          have hsc : sN⁻¹ • (if h : τ' = τ₀ then g₀_big.val else (Rτ_big τ' h).val) = (g_x_mat τ').val := by
            by_cases h : τ' = τ₀ <;>
              · simp only [g_x_mat, h, ↓reduceDIte, g₀_x, Rτ_x, scGL]
                ext a' b'; simp [Complex.real_smul]
          rw [← mul_smul_comm, hsc],
        carayolRealEmb_mul hindef d]
      dsimp only [T, γ_mat]
      rw [mul_assoc (carayolRealEmb F d e₀ b τ'), ← Units.val_mul, mul_assoc (g_x_mat τ')⁻¹,
        mul_inv_cancel_left, Units.val_mul]
      simp only [mul_assoc]
    change Matrix.of (Ψ (FB b v₀) τ) i j = _
    rw [← congrFun (congrFun (congrFun (htw_x.2.1 (fun τ'' ↦ Matrix.of (Ψ (FB b v₀) τ''))) τ) i) j, hmat_eq]; rfl
  · ext τ i j
    have hinv_q : carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (Φ_big (FB q u) τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ q τ' * carayolTangentInvMap τ₀ sgn w_big (fun τ'' ↦ Matrix.of (Φ_big u τ'')) τ' := by
      rw [hΦ_quat q u]; exact htw_big.1 _
    change Matrix.of (Ψ (FB q u) τ) i j = _
    rw [← congrFun (congrFun (congrFun (htw_x.2.1 (fun τ'' ↦ Matrix.of (Ψ (FB q u) τ''))) τ) i) j,
      hΨ_inv (FB q u), hinv_q, carayolQuatActionFun]
    congr 1; funext τ'; rw [hΨ_inv u]; simp [mul_assoc]
  · rw [hΦ_E u v, hΨ_inv u, hΨ_inv v]
    have hArch_T (X Y : carayolComplexMatrix F) :
        carayolArchRiemann d e₀ P.α.val (fun τ ↦ sN⁻¹ • (X τ * (T τ).val)) (fun τ ↦ sN⁻¹ • (Y τ * (T τ).val)) =
          ((N₁ : ℝ)⁻¹) * carayolArchRiemann d e₀ P.α.val X Y := by
      have hsN2 : sN⁻¹ * sN⁻¹ = (N₁ : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg N₁)]
      have h0_term : (sN⁻¹ • (X τ₀ * (T τ₀).val)) * ((-sympJ0C) * (sN⁻¹ • (Y τ₀ * (T τ₀).val))ᴴ * sympJ0C) *
            splitQuatToMat F d e₀ P.α.val =
          (((N₁ : ℝ)⁻¹ : ℝ) : ℂ) • (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val) := by
        have h1 : ((-sympJ0C) * (Y τ₀ * (T τ₀).val)ᴴ * sympJ0C) =
            carayolSplitStar (T τ₀).val * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) := by
          simpa [carayolSplitStar] using carayolSplitStar_mul (Y τ₀) (T τ₀).val
        simp only [Matrix.conjTranspose_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul, hsN2]
        rw [h1, mul_assoc (X τ₀) (T τ₀).val, ← mul_assoc (T τ₀).val (carayolSplitStar (T τ₀).val), hT_0, one_mul]
        ext a' b'; simp [Complex.real_smul]
      have hτ_term (τ : InfinitePlace F) (hτ : τ ≠ τ₀) :
          (sN⁻¹ • (X τ * (T τ).val)) * (sN⁻¹ • (Y τ * (T τ).val))ᴴ * ramQuatToMat F d τ P.α.val =
            (((N₁ : ℝ)⁻¹ : ℝ) : ℂ) • (X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val) := by
        simp only [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, smul_mul_assoc,
          mul_smul_comm, smul_smul, hsN2]
        rw [mul_assoc (X τ) (T τ).val, ← mul_assoc (T τ).val (T τ).valᴴ, hT_τ τ hτ, one_mul]
        ext a' b'; simp [Complex.real_smul]
      have h0_re : (Complex.I * (Real.sqrt d : ℂ) * ((sN⁻¹ • (X τ₀ * (T τ₀).val)) *
            ((-sympJ0C) * (sN⁻¹ • (Y τ₀ * (T τ₀).val))ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val).trace).re =
          (N₁ : ℝ)⁻¹ * (Complex.I * (Real.sqrt d : ℂ) *
            (X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val).trace).re := by
        rw [h0_term, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ (((N₁ : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
      have hτ_re (τ : InfinitePlace F) (hτ : τ ≠ τ₀) :
          (Complex.I * (Real.sqrt d : ℂ) * ((sN⁻¹ • (X τ * (T τ).val)) *
            (sN⁻¹ • (Y τ * (T τ).val))ᴴ * ramQuatToMat F d τ P.α.val).trace).re =
          (N₁ : ℝ)⁻¹ * (Complex.I * (Real.sqrt d : ℂ) *
            (X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val).trace).re := by
        rw [hτ_term τ hτ, Matrix.trace_smul, smul_eq_mul, mul_left_comm _ (((N₁ : ℝ)⁻¹ : ℝ) : ℂ), Complex.re_ofReal_mul]
      simp only [carayolArchRiemann, h0_re]
      rw [Finset.sum_congr rfl fun τ hm ↦ hτ_re τ (Finset.mem_erase.mp hm).1, ← Finset.mul_sum]; ring
    rw [hArch_T, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN₁_pos.ne'), one_mul]

end AdjustClassify

end Lib.HilbertGalois.Carayol
