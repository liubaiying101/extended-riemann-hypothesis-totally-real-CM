module

public import Lib.HilbertGalois.Carayol.CarayolConcreteThetaData
public import Lib.HilbertGalois.Carayol.CarayolSimilCongr
import Lib.HilbertGalois.Carayol.CarayolHolomorphicImmersion
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

/-! Canonical `𝓞 E_d`-linear level lifts, analyticity of `carayolBetaPeriodMap`,
left-`B` tangent operator `carayolQuatActionFun`, and left `G'(ℚ)⁺` / right `carayolCongruenceSimil`
invariance. -/
@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField Complex Submodule UpperHalfPlane
open scoped NumberField ComplexOrder Matrix

namespace Lib.HilbertGalois.Carayol
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

def carayolQuatActionFun {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z : UpperHalfPlane)
    (q : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) : carayolTangentSpace F :=
  fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z
    (fun τ' ↦ carayolRealEmb F d e₀ q τ' *
      carayolTangentInvMap τ₀ (fun _ ↦ -1) z (fun τ'' ↦ Matrix.of (u τ'')) τ') τ i j

def carayolDualToLevel {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (N₁ r i : ℕ) :
    carayolBaseDualQuot 𝒪 d α Q b N₁ →+ carayolLevelQuot 𝒪 d α Q b N₁ r i :=
  QuotientAddGroup.map _ _ (Submodule.inclusion (fun _ hy ↦ by
    change (r ^ i : ℤ) • _ ∈ carayolBaseDualLat 𝒪 d α Q b N₁; exact Submodule.smul_mem _ _ hy)).toAddMonoidHom
    (fun _ hx ↦ hx)

theorem carayolLevelQuot_smul_mem {D : QuatAlg F} (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] {α : (carayolAlg D (cmCompositum F d))ˣ}
    (hα_herm : carayolStar α.val = α.val) {Q : Finset ℕ} {b : ℕ → ℤ}
    (hα_unit : ∀ w : New.FinPlace (cmCompositum F d), (∃ q ∈ Q, (q : 𝓞 _) ∈ w.asIdeal) →
      carayolEvalAtE D _ w (carayolDiagEmbE D _ α.val) ∈ localCarayolOrder 𝒪 d w ∧
      carayolEvalAtE D _ w (carayolDiagEmbE D _ (α⁻¹ : _).val) ∈ localCarayolOrder 𝒪 d w)
    (N₁ r i : ℕ) (c : 𝓞 (cmCompositum F d)) :
    (∀ y ∈ carayolLevelLat 𝒪 d α Q b N₁ r i, (c : cmCompositum F d) • y ∈ carayolLevelLat 𝒪 d α Q b N₁ r i) ∧
    (∀ y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1, (c : cmCompositum F d) • y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1) := by
  have h_frame (c₀ : 𝓞 (cmCompositum F d)) {y : carayolAlg D (cmCompositum F d)}
      (hy : y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1) :
      (c₀ : cmCompositum F d) • y ∈ carayolSelfDualFrameLat 𝒪 d α Q b 1 := by
    have hr : (⟨(c₀ : cmCompositum F d), 0, 0, 0⟩ : carayolAlg D (cmCompositum F d)) ∈ carayolOrder 𝒪 d :=
      Subring.subset_closure (Or.inl ⟨c₀, rfl⟩)
    have hmul : (c₀ : cmCompositum F d) • y = ⟨(c₀ : cmCompositum F d), 0, 0, 0⟩ * y := by
      rcases y with ⟨_, _, _, _⟩; refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [Algebra.smul_def]
    exact hmul ▸ carayolSelfDualFrameLat_left_stable 𝒪 d hα_herm hα_unit 1 hr hy
  refine ⟨fun y hy ↦ ?_, fun _ hy ↦ h_frame c hy⟩
  change (r ^ i : ℤ) • ((c : cmCompositum F d) • y) ∈ carayolBaseDualLat 𝒪 d α Q b N₁
  rw [smul_comm]; intro a ha
  obtain ⟨m, hm⟩ := hy (((star c : 𝓞 (cmCompositum F d)) : cmCompositum F d) • a) (h_frame (star c) ha)
  have hstar_smul (z : carayolAlg D (cmCompositum F d)) :
      carayolStar ((c : cmCompositum F d) • z) = star (c : cmCompositum F d) • carayolStar z := by
    rcases z with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, Algebra.smul_def]
  have hform : carayolForm α (carayolTwistSkew F D d α) a ((c : cmCompositum F d) • ((r ^ i : ℤ) • y)) =
      carayolForm α (carayolTwistSkew F D d α) (((star c : 𝓞 (cmCompositum F d)) : cmCompositum F d) • a)
        ((r ^ i : ℤ) • y) := by
    simp only [carayolForm, carayolInv, hstar_smul, mul_smul_comm, smul_mul_assoc]; rfl
  exact ⟨m, by rw [hform, hm]⟩

theorem carayolBetaPeriodMap_analyticAt {D : QuatAlg F} {τ₀ : InfinitePlace F} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (f : CarayolSignedFrame d e₀) (a : carayolAlg D (cmCompositum F d)) (z₀ : UpperHalfPlane) :
    AnalyticAt ℂ
      (fun w : ℂ ↦ if hw : 0 < w.im then carayolBetaPeriodMap f ⟨w, hw⟩ a else 0) (z₀ : ℂ) := by
  let X : carayolComplexMatrix F := fun τ' ↦ carayolRealEmb F d e₀ a τ' * (carayolBetaRightMat f τ').val
  let L : carayolTangentSpace F := fun τ i j ↦ open scoped Classical in
    if τ = τ₀ then (if j = 0 then X τ₀ i 0 else star (X τ₀ i 0)) else 0
  let C : carayolTangentSpace F := fun τ i j ↦ open scoped Classical in
    if τ = τ₀ then (if j = 0 then X τ₀ i 1 else star (X τ₀ i 1)) else star (X τ i j)
  let g : ℂ → carayolTangentSpace F := fun w ↦ ((ContinuousLinearMap.id ℂ ℂ).smulRight L) w + C
  have hg : AnalyticAt ℂ g (z₀ : ℂ) := (((ContinuousLinearMap.id ℂ ℂ).smulRight L).analyticAt _).add analyticAt_const
  refine hg.congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds z₀.im_pos] with w hw
  simp only [hw, ↓reduceDIte]; ext τ i j
  open scoped Classical in by_cases hτ : τ = τ₀
  · subst hτ
    have hsp := (splitTangentFun_neg_one_affine_and_analytic (X τ)).1 ⟨w, hw⟩ i
    fin_cases j <;> simp [g, L, C, carayolBetaPeriodMap, carayolTangentMap, X, hsp.1, hsp.2, mul_comm]
  · simp [g, L, C, carayolBetaPeriodMap, carayolTangentMap, X, hτ, show ¬((0 : ℝ) < -1) by norm_num]


omit [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma symp_unitary_decomp (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hM : M * ((-sympJ0C) * Mᴴ * sympJ0C) = 1) :
    ∃ (u : ℂ) (gℝ : GL (Fin 2) ℝ), u * star u = 1 ∧ 0 < gℝ.det.val ∧ M = u • gℝ.val.map (algebraMap ℝ ℂ) := by
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hMJ : M * sympJ0C * Mᴴ = sympJ0C := by
    have h1 : M * (-sympJ0C) * Mᴴ = -sympJ0C := by simpa only [mul_assoc, hJ0, mul_one, one_mul] using congrArg (· * (-sympJ0C)) hM
    simpa [mul_assoc] using congrArg (-·) h1
  have hentN (N : Matrix (Fin 2) (Fin 2) ℂ) (hN : N * sympJ0C * Nᴴ = sympJ0C) :
      (N 0 0 * star (N 0 1) = N 0 1 * star (N 0 0)) ∧ (N 1 0 * star (N 1 1) = N 1 1 * star (N 1 0)) ∧
      (N 0 0 * star (N 1 1) - N 0 1 * star (N 1 0) = 1) := by
    have h (i j : Fin 2) := congrArg (· i j) hN
    simp only [Matrix.mul_apply, Fin.sum_univ_two, sympJ0C, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, add_zero, mul_one, mul_neg] at h
    have h00 := h 0 0; have h11 := h 1 1; have h01 := h 0 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h11 h01
    exact ⟨eq_of_sub_eq_zero (by linear_combination -h00), eq_of_sub_eq_zero (by linear_combination -h11), by linear_combination -h01⟩
  obtain ⟨h00, -, h01⟩ := hentN M hMJ
  have hunit_mul (z : ℂ) (hz : z ≠ 0) : (z / (‖z‖ : ℂ)) * star (z / (‖z‖ : ℂ)) = 1 ∧ star (z / (‖z‖ : ℂ)) * z = (‖z‖ : ℂ) := by
    have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    have hzz : z * star z = ((‖z‖ : ℂ) * (‖z‖ : ℂ)) := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul]
    exact ⟨by rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, ← Complex.star_def, hzz, div_self (mul_ne_zero hn hn)],
      by rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div, ← Complex.star_def, mul_comm (star z) z, hzz, mul_div_cancel_right₀ _ hn]⟩
  have hu_ex : ∃ u : ℂ, u * star u = 1 ∧ (star u * M 0 0).im = 0 ∧ (star u * M 0 1).im = 0 := by
    by_cases ha : M 0 0 ≠ 0
    · refine ⟨M 0 0 / ‖M 0 0‖, (hunit_mul _ ha).1, by rw [(hunit_mul _ ha).2, Complex.ofReal_im], ?_⟩
      have hc : star (star (M 0 0) * M 0 1) = star (M 0 0) * M 0 1 := by
        calc star (star (M 0 0) * M 0 1) = star (M 0 1) * star (star (M 0 0)) := star_mul _ _
          _ = M 0 0 * star (M 0 1) := by rw [star_star, mul_comm]
          _ = M 0 1 * star (M 0 0) := h00
          _ = star (M 0 0) * M 0 1 := mul_comm _ _
      have him0 : (star (M 0 0) * M 0 1).im = 0 := by have him := congrArg Complex.im hc; rw [Complex.star_def, Complex.conj_im, ← Complex.star_def] at him; linarith
      have hr : star (M 0 0 / (‖M 0 0‖ : ℂ)) * M 0 1 = ((‖M 0 0‖⁻¹ : ℝ) : ℂ) * (star (M 0 0) * M 0 1) := by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, div_eq_mul_inv, Complex.ofReal_inv]; ring
      rw [hr, Complex.mul_im, him0]; simp
    · have ha0 : M 0 0 = 0 := not_ne_iff.mp ha
      have hb : M 0 1 ≠ 0 := fun hb0 ↦ by simp [ha0, hb0] at h01
      exact ⟨M 0 1 / ‖M 0 1‖, (hunit_mul _ hb).1, by rw [ha0, mul_zero, Complex.zero_im], by rw [(hunit_mul _ hb).2, Complex.ofReal_im]⟩
  obtain ⟨u, hu_norm, ha_im, hb_im⟩ := hu_ex
  let M' : Matrix (Fin 2) (Fin 2) ℂ := star u • M
  have ha'im : (M' 0 0).im = 0 := ha_im
  have hb'im : (M' 0 1).im = 0 := hb_im
  have hM'J : M' * sympJ0C * M'ᴴ = sympJ0C := by
    simp only [M', Matrix.conjTranspose_smul, star_star, smul_mul_assoc, mul_smul_comm, smul_smul]; rw [hu_norm, one_smul, hMJ]
  obtain ⟨-, h11', h01'⟩ := hentN M' hM'J
  have hre : (M' 0 0).re * (M' 1 1).re - (M' 0 1).re * (M' 1 0).re = 1 := by
    simpa [Complex.sub_re, Complex.mul_re, Complex.star_def, ha'im, hb'im] using congrArg Complex.re h01'
  have him1 : (M' 0 0).re * (M' 1 1).im - (M' 0 1).re * (M' 1 0).im = 0 := by
    have h := congrArg Complex.im h01'; simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, ha'im, hb'im, zero_mul, add_zero, Complex.one_im] at h; linarith
  have him2 : (M' 1 0).im * (M' 1 1).re - (M' 1 0).re * (M' 1 1).im = 0 := by
    have h := congrArg Complex.im (sub_eq_zero.mpr h11'); simp only [Complex.sub_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.zero_im] at h; linarith
  have hc'im : (M' 1 0).im = 0 := by linear_combination -(M' 1 0).im * hre + (M' 1 0).re * him1 + (M' 0 0).re * him2
  have hd'im : (M' 1 1).im = 0 := by linear_combination -(M' 1 1).im * hre + (M' 1 1).re * him1 + (M' 0 1).re * him2
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := M'.map Complex.re
  have hB₀_det : B₀.det = 1 := by simp [B₀, Matrix.det_fin_two, hre]
  let gℝ : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero B₀ (by rw [hB₀_det]; exact one_ne_zero)
  refine ⟨u, gℝ, hu_norm, by simp [gℝ, hB₀_det], ?_⟩
  rw [show M = u • M' from (by simp [M', smul_smul]; rw [← Complex.star_def, hu_norm, one_smul] : u • M' = M).symm]
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [gℝ, B₀, ha'im, hb'im, hc'im, hd'im]

theorem carayol_levelCoords_simil_invariant {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [New.PrimeSevenModEight d]
    [IsCMField (cmCompositum F d)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ} {b : ℕ → ℤ} {N₁ r i : ℕ}
    (g : carayolSimilAdelic D d) (γ : (carayolAlg D (cmCompositum F d))ˣ)
    (hγ : γ ∈ carayolSimilRatPos D d) (k : carayolSimilAdelic D d)
    (M : ℕ) (hk : k ∈ carayolCongruenceSimil 𝒪 d M)
    (hM_kill : ∀ y ∈ carayolBaseDualLat 𝒪 d P.α Q b (r ^ i * N₁),
      (M : ℤ) • y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b 1)
    (z : UpperHalfPlane) :
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    let g₂ : carayolSimilAdelic D d :=
      ⟨Units.map (carayolDiagEmbE D (cmCompositum F d)).toMonoidHom γ,
        diagEmbE_mem_carayolSimilAdelic hγ⟩ * g * k
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    ∃ (z' : UpperHalfPlane) (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F),
      (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ z ↔
        Φ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ z') ∧
      (∀ u v, carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z' (Φ u) (Φ v) =
        carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u v) ∧
      (∀ c u, Φ (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) =
        carayolCMActionFun τ₀ (fun _ ↦ -1) d z' c (Φ u)) ∧
      (∀ a ∈ carayolBaseDualLat 𝒪 d P.α Q b (r ^ i * N₁),
        ∀ y₁ y₂ : carayolAlg D (cmCompositum F d),
          carayolDiagEmbE D _ y₁ * f₁.x.val - carayolDiagEmbE D _ a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
          carayolDiagEmbE D _ y₂ * f₂.x.val - carayolDiagEmbE D _ a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
          Φ (carayolBetaPeriodMap f₁ z y₁) - carayolBetaPeriodMap f₂ z' y₂ ∈
            carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ z') := by
  intro f₁ g₂ f₂; classical
  let E := cmCompositum F d
  let γ_ad : carayolSimilAdelic D d := ⟨Units.map (carayolDiagEmbE D E).toMonoidHom γ, diagEmbE_mem_carayolSimilAdelic hγ⟩
  obtain ⟨q, hq_pos, hq⟩ := hγ
  have hγ_scale : carayolSimilScaleVal γ_ad = q := by
    have h₁ := γ_ad.property.choose_spec.choose_spec.2
    have h₂ : γ_ad.val.val * carayolStarAdelic γ_ad.val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((q : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      change carayolDiagEmbE D E γ.val * carayolStarAdelic (carayolDiagEmbE D E γ.val) = _
      rw [carayolStarAdelic_diagEmbE, ← map_mul, hq]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos γ_ad) hq_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))
  let c₁ : ℚ := carayolSimilScaleVal g; let c₂ : ℚ := carayolSimilScaleVal g₂
  have hc₁_pos : 0 < c₁ := carayolSimilScaleVal_pos g
  have hc₂_eq : c₂ = q * c₁ := by
    change carayolSimilScaleVal (γ_ad * g * k) = q * carayolSimilScaleVal g
    rw [carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, hγ_scale, hk.1, mul_one]
  let R₁ (τ : InfinitePlace F) := (carayolBetaRightMat f₁ τ).val; let R₂ (τ : InfinitePlace F) := (carayolBetaRightMat f₂ τ).val
  let R₁inv (τ : InfinitePlace F) := ((carayolBetaRightMat f₁ τ)⁻¹ : GL (Fin 2) ℂ).val; let R₂inv (τ : InfinitePlace F) := ((carayolBetaRightMat f₂ τ)⁻¹ : GL (Fin 2) ℂ).val
  let γinv : (carayolAlg D E)ˣ := γ⁻¹
  let Γ : carayolComplexMatrix F := fun τ ↦ R₁inv τ * carayolRealEmb F d e₀ γinv.val τ * R₂ τ
  let Γinv : carayolComplexMatrix F := fun τ ↦ R₂inv τ * carayolRealEmb F d e₀ γ.val τ * R₁ τ
  have hreal_mul (x y : carayolAlg D E) (τ : InfinitePlace F) : carayolRealEmb F d e₀ (x * y) τ = carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ := by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y
  have hreal_one (τ : InfinitePlace F) : carayolRealEmb F d e₀ 1 τ = 1 := by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace (F := F) d e₀).1
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)).1
  have hR_mul (f : CarayolSignedFrame d e₀) (τ : InfinitePlace F) : (carayolBetaRightMat f τ).val * ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val = 1 ∧ ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val * (carayolBetaRightMat f τ).val = 1 := ⟨by simp, by simp⟩
  have hγ_mul : γinv.val * γ.val = 1 := by simp [γinv]
  have hΓ_mul (τ : InfinitePlace F) : Γ τ * Γinv τ = 1 := by
    dsimp [Γ, Γinv]; simp only [mul_assoc]; rw [← mul_assoc (R₂ τ), (hR_mul f₂ τ).1, one_mul, ← mul_assoc (carayolRealEmb F d e₀ γinv.val τ), ← hreal_mul, hγ_mul, hreal_one, one_mul, (hR_mul f₁ τ).2]
  have hΓ_inv_mul (τ : InfinitePlace F) : Γinv τ * Γ τ = 1 := by
    dsimp [Γ, Γinv]; simp only [mul_assoc]; rw [← mul_assoc (R₁ τ), (hR_mul f₁ τ).1, one_mul, ← mul_assoc (carayolRealEmb F d e₀ γ.val τ), ← hreal_mul, show γ.val * γinv.val = 1 by simp [γinv], hreal_one, one_mul, (hR_mul f₂ τ).2]
  have hγinv_sq : γinv.val * carayolStar γinv.val = ⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ := by
    have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
    have hcomm (x : carayolAlg D E) : x * ⟨(q : E), 0, 0, 0⟩ = ⟨(q : E), 0, 0, 0⟩ * x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp <;> ring
    have hmul : (γinv.val * γ.val) * (carayolStar γ.val * carayolStar γinv.val) = ⟨(q : E), 0, 0, 0⟩ * (γinv.val * carayolStar γinv.val) := by
      calc _ = γinv.val * (γ.val * carayolStar γ.val) * carayolStar γinv.val := by simp only [mul_assoc]
        _ = γinv.val * ⟨(q : E), 0, 0, 0⟩ * carayolStar γinv.val := by rw [hq]
        _ = _ := by rw [hcomm, mul_assoc]
    have h1 : carayolStar γ.val * carayolStar γinv.val = 1 := by rw [← carayolStar_mul ha hb, hγ_mul]; ext <;> simp [carayolStar]
    rw [hγ_mul, h1, one_mul] at hmul; have hqinv := congrArg (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ * ·) hmul
    rw [← mul_assoc, show (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ : carayolAlg D E) * ⟨(q : E), 0, 0, 0⟩ = 1 from by ext <;> simp [hq_pos.ne'], one_mul, mul_one] at hqinv; exact hqinv.symm
  have hsplit_smul (r₀ : ℚ) : splitQuatToMat F d e₀ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by simp [splitQuatToMat]
  have hram_smul (τ : InfinitePlace F) (r₀ : ℚ) : ramQuatToMat F (D := D) d τ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
  let conjJ (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (-sympJ0C) * Xᴴ * sympJ0C
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hconjJ_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) : conjJ (A * B) = conjJ B * conjJ A := by
    dsimp [conjJ]; rw [Matrix.conjTranspose_mul]; calc (-sympJ0C) * (Bᴴ * Aᴴ) * sympJ0C = (-sympJ0C) * Bᴴ * (sympJ0C * (-sympJ0C)) * Aᴴ * sympJ0C := by rw [hJ0]; simp [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hconjJ_conjJ (A : Matrix (Fin 2) (Fin 2) ℂ) : conjJ (conjJ A) = A := by
    have hJ0H : sympJ0Cᴴ = -sympJ0C := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    have hnegJ0H : (-sympJ0C)ᴴ = sympJ0C := by simp [Matrix.conjTranspose_neg, hJ0H]
    have hnegJ2 : (-sympJ0C) * (-sympJ0C) = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    have hJ2 : sympJ0C * sympJ0C = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
    dsimp [conjJ]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ0H, hnegJ0H]; simp only [← mul_assoc, hnegJ2]; simp only [mul_assoc, hJ2]; simp
  have hc₁C : (c₁ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc₁_pos.ne'
  have hsc : (c₂ : ℂ) * (((q⁻¹ : ℚ) : ℂ) * ((c₁⁻¹ : ℚ) : ℂ)) = 1 := by rw [hc₂_eq]; push_cast; field_simp [Rat.cast_ne_zero.mpr hq_pos.ne', hc₁C]
  have h_prod_unit (invOp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) (hmul : ∀ A B, invOp (A * B) = invOp B * invOp A)
      (hinv : ∀ A, invOp (invOp A) = A) (hsm : ∀ (r₀ : ℚ) A, invOp ((r₀ : ℂ) • A) = (r₀ : ℂ) • invOp A)
      {A Ainv B C : Matrix (Fin 2) (Fin 2) ℂ} (hAA : Ainv * A = 1) (hA : A * invOp A = (c₁ : ℂ) • 1)
      (hB : B * invOp B = ((q⁻¹ : ℚ) : ℂ) • 1) (hC : C * invOp C = (c₂ : ℂ) • 1) : (Ainv * B * C) * invOp (Ainv * B * C) = 1 := by
    have hAinv_eq : Ainv = ((c₁⁻¹ : ℚ) : ℂ) • invOp A := by
      have hm : A * (((c₁⁻¹ : ℚ) : ℂ) • invOp A) = 1 := by rw [mul_smul_comm, hA, smul_smul]; push_cast; rw [inv_mul_cancel₀ hc₁C, one_smul]
      calc Ainv = Ainv * (A * (((c₁⁻¹ : ℚ) : ℂ) • invOp A)) := by rw [hm, mul_one]
        _ = _ := by rw [← mul_assoc, hAA, one_mul]
    have hAinv_inv : Ainv * invOp Ainv = ((c₁⁻¹ : ℚ) : ℂ) • 1 := by rw [hAinv_eq, hsm c₁⁻¹, hinv, mul_smul_comm, ← hAinv_eq, hAA]
    calc (Ainv * B * C) * invOp (Ainv * B * C) = Ainv * B * (C * invOp C) * invOp B * invOp Ainv := by rw [hmul, hmul]; simp only [mul_assoc]
      _ = (c₂ : ℂ) • (Ainv * (B * invOp B) * invOp Ainv) := by rw [hC]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, mul_assoc]
      _ = (c₂ : ℂ) • (((q⁻¹ : ℚ) : ℂ) • (Ainv * invOp Ainv)) := by rw [hB]; simp only [mul_smul_comm, smul_mul_assoc, mul_one]
      _ = 1 := by rw [hAinv_inv, smul_smul, smul_smul, mul_assoc, hsc, one_smul]
  have hβ₁ : f₁.β.val = ⟨(c₁ : E), 0, 0, 0⟩ := by change (c₁ : E) • (1 : carayolAlg D E) = _; ext <;> simp [Algebra.smul_def]
  have hβ₂ : f₂.β.val = ⟨(c₂ : E), 0, 0, 0⟩ := by change (c₂ : E) • (1 : carayolAlg D E) = _; ext <;> simp [Algebra.smul_def]
  have hΓ_0_unit : Γ τ₀ * conjJ (Γ τ₀) = 1 := by
    rw [show Γ τ₀ = R₁inv τ₀ * splitQuatToMat F d e₀ γinv.val * R₂ τ₀ by simp [Γ, carayolRealEmb]]
    refine h_prod_unit conjJ hconjJ_mul hconjJ_conjJ (fun r₀ A ↦ by simp [conjJ, Matrix.conjTranspose_smul]) (hR_mul f₁ τ₀).2 ?_ ?_ ?_
    · simpa [R₁, carayolBetaRightMat, conjJ, hβ₁, hsplit_smul] using f₁.isPos.1.choose_spec.symm
    · dsimp [conjJ]; rw [← splitQuatToMat_star d e₀ γinv.val, ← (splitQuatToMat_hom_and_trace d e₀).2.2.1, hγinv_sq, hsplit_smul]
    · simpa [R₂, carayolBetaRightMat, conjJ, hβ₂, hsplit_smul] using f₂.isPos.1.choose_spec.symm
  have hΓ_τ_unit : ∀ τ, τ ≠ τ₀ → Γ τ * (Γ τ)ᴴ = 1 := fun τ hne ↦ by
    have hram := hindef.2 τ hne; rw [show Γ τ = R₁inv τ * ramQuatToMat F d τ γinv.val * R₂ τ by simp [Γ, hne, carayolRealEmb]]
    refine h_prod_unit Matrix.conjTranspose Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose (fun r₀ A ↦ by simp [Matrix.conjTranspose_smul]) (hR_mul f₁ τ).2 ?_ ?_ ?_
    · simpa [R₁, carayolBetaRightMat, hne, hβ₁, hram_smul] using (exists_gl2_mul_conjTranspose_eq (f₁.isPos.2 τ hne)).choose_spec
    · rw [← ramQuatToMat_star d hram γinv.val, ← (ramQuatToMat_hom_and_trace d hram).2.2.1, hγinv_sq, hram_smul]
    · simpa [R₂, carayolBetaRightMat, hne, hβ₂, hram_smul] using (exists_gl2_mul_conjTranspose_eq (f₂.isPos.2 τ hne)).choose_spec
  obtain ⟨u, gℝ, -, hdet_pos, hΓ₀⟩ := symp_unitary_decomp (Γ τ₀) hΓ_0_unit
  let z' : UpperHalfPlane := gℝ⁻¹ • z; let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htz := carayolTangentMap_intertwines τ₀ sgn hsgn z; have htz' := carayolTangentMap_intertwines τ₀ sgn hsgn z'
  let toFun : carayolTangentSpace F → carayolTangentSpace F := fun v τ i j ↦
    carayolTangentMap τ₀ sgn z' (fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
  let invFun : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn z (fun τ' ↦ carayolTangentInvMap τ₀ sgn z' (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ') τ i j
  have hinv_toFun (v : carayolTangentSpace F) : carayolTangentInvMap τ₀ sgn z' (fun τ ↦ Matrix.of (toFun v τ)) = fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ' := htz'.1 _
  have hinv_invFun (w : carayolTangentSpace F) : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (invFun w τ)) = fun τ' ↦ carayolTangentInvMap τ₀ sgn z' (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ' := htz.1 _
  have hJ_conj (X : carayolComplexMatrix F) : (fun τ' ↦ (carayolJ τ₀ sgn z X) τ' * Γ τ') = carayolJ τ₀ sgn z' (fun τ' ↦ X τ' * Γ τ') := by
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ
      have hconj : gℝ.val * uhpComplexMatrix z' = uhpComplexMatrix z * gℝ.val := by
        simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, show gℝ • z' = z by simp [z']] using congrArg (· * gℝ.val) (uhpComplexMatrix_conj_eq gℝ hdet_pos z')
      have hconjC : Γ τ * (uhpComplexMatrix z').map (algebraMap ℝ ℂ) = (uhpComplexMatrix z).map (algebraMap ℝ ℂ) * Γ τ := by
        rw [hΓ₀, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm, smul_mul_assoc, mul_assoc, hconjC]
    · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]
  have hinv_eq {X : carayolComplexMatrix F} {w : carayolTangentSpace F} (h : carayolTangentMap τ₀ sgn z X = fun τ'' ↦ Matrix.of (w τ'')) :
      carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (w τ'')) = X := by rw [← h, htz.1]
  have hadd (v₁ v₂ : carayolTangentSpace F) : toFun (v₁ + v₂) = toFun v₁ + toFun v₂ := by
    let Rv₁ := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v₁ τ'')); let Rv₂ := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v₂ τ''))
    have hi := hinv_eq (by rw [htz.2.2.1, htz.2.1, htz.2.1]; rfl : carayolTangentMap τ₀ sgn z (Rv₁ + Rv₂) = fun τ'' ↦ Matrix.of ((v₁ + v₂) τ''))
    have hm : (fun τ' ↦ (Rv₁ + Rv₂) τ' * Γ τ') = (fun τ' ↦ Rv₁ τ' * Γ τ') + (fun τ' ↦ Rv₂ τ' * Γ τ') := by funext τ'; simp [add_mul]
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.1]; rfl
  have hsmul_real (r₀ : ℝ) (v : carayolTangentSpace F) : toFun (r₀ • v) = r₀ • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.1, htz.2.1]; rfl : carayolTangentMap τ₀ sgn z (r₀ • Rv) = fun τ'' ↦ Matrix.of ((r₀ • v) τ''))
    have hm : (fun τ' ↦ (r₀ • Rv) τ' * Γ τ') = r₀ • (fun τ' ↦ Rv τ' * Γ τ') := by funext τ'; simp
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.2.1]; rfl
  have hsmul_I (v : carayolTangentSpace F) : toFun (Complex.I • v) = Complex.I • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.2, htz.2.1]; rfl : carayolTangentMap τ₀ sgn z (carayolJ τ₀ sgn z Rv) = fun τ'' ↦ Matrix.of ((Complex.I • v) τ''))
    ext τ i j; simp only [toFun, hi, hJ_conj, htz'.2.2.2.2]; rfl
  have hsmul_C (c : ℂ) (v : carayolTangentSpace F) : toFun (c • v) = c • toFun v := by
    have hdec (x : carayolTangentSpace F) : c • x = c.re • x + c.im • (Complex.I • x) := by
      ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]; linear_combination (congrArg (· * x τ i j) (Complex.re_add_im c)).symm
    rw [hdec v, hadd, hsmul_real, hsmul_real, hsmul_I, ← hdec (toFun v)]
  let ΦLin : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := toFun, invFun := invFun, map_add' := hadd, map_smul' := hsmul_C
      left_inv v := by ext τ i j; simp only [invFun, hinv_toFun, mul_assoc, hΓ_mul, mul_one]; exact congrFun (congrFun (congrFun (htz.2.1 _) τ) i) j
      right_inv w := by ext τ i j; simp only [toFun, hinv_invFun, mul_assoc, hΓ_inv_mul, mul_one]; exact congrFun (congrFun (congrFun (htz'.2.1 _) τ) i) j }
  let Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F := { toLinearEquiv := ΦLin, continuous_toFun := ΦLin.toLinearMap.continuous_of_finiteDimensional, continuous_invFun := ΦLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hΦ_map (y : carayolAlg D E) : Φ (carayolBetaPeriodMap f₁ z y) = carayolBetaPeriodMap f₂ z' (y * γinv.val) := by
    ext τ i j; change toFun (carayolBetaPeriodMap f₁ z y) τ i j = _
    have hinv : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ z y τ'')) = fun τ' ↦ carayolRealEmb F d e₀ y τ' * R₁ τ' := htz.1 _
    have hmul (τ' : InfinitePlace F) : (carayolRealEmb F d e₀ y τ' * R₁ τ') * Γ τ' = carayolRealEmb F d e₀ (y * γinv.val) τ' * R₂ τ' := by
      dsimp [Γ]; simp only [mul_assoc]; rw [← mul_assoc (R₁ τ'), (hR_mul f₁ τ').1, one_mul, ← mul_assoc, ← hreal_mul]
    simp only [toFun, hinv, hmul]; rfl
  have hℳ_stab := (carayolCongruenceSimil_open_and_stab 𝒪 d P.α Q b Nat.one_pos).2.1
  have hk_order : k.val.val ∈ adelicCarayolOrder 𝒪 d ∧ (k.val⁻¹ : _).val ∈ adelicCarayolOrder 𝒪 d := by
    obtain ⟨yk, hyk, heq⟩ := hk.2.1; obtain ⟨yk', hyk', heq'⟩ := hk.2.2
    exact ⟨heq ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem (zsmul_mem hyk (M : ℤ)), heq' ▸ (adelicCarayolOrder 𝒪 d).add_mem (adelicCarayolOrder 𝒪 d).one_mem (zsmul_mem hyk' (M : ℤ))⟩
  have hfx₂ : f₂.x.val = carayolDiagEmbE D E γ.val * f₁.x.val * k.val.val := by change (1 * (γ_ad * g * k).val).val = _; simp [f₁, carayolSignedFrameMulSimil, carayolSignedFrameOne, mul_assoc]; rfl
  have hfx_rel (y : carayolAlg D E) : carayolDiagEmbE D E (y * γinv.val) * f₂.x.val = (carayolDiagEmbE D E y * f₁.x.val) * k.val.val := by
    rw [map_mul, hfx₂]; simp only [mul_assoc]; rw [← mul_assoc (carayolDiagEmbE D E γinv.val), ← map_mul, hγ_mul, map_one, one_mul]
  have hlat_iff (y : carayolAlg D E) : y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x ↔ y * γinv.val ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x := by
    change carayolDiagEmbE D E y * f₁.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b ↔ carayolDiagEmbE D E (y * γinv.val) * f₂.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b
    rw [hfx_rel]; exact ⟨fun h ↦ hℳ_stab _ h _ hk_order.1, fun h ↦ by simpa [mul_assoc, ← Units.val_mul] using hℳ_stab _ h _ hk_order.2⟩
  have hArch_Γ (X Y : carayolComplexMatrix F) : carayolArchRiemann d e₀ P.α.val (fun τ ↦ X τ * Γ τ) (fun τ ↦ Y τ * Γ τ) = carayolArchRiemann d e₀ P.α.val X Y := by
    have h0_term : (X τ₀ * Γ τ₀) * ((-sympJ0C) * (Y τ₀ * Γ τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val = X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val := by
      change (X τ₀ * Γ τ₀) * conjJ (Y τ₀ * Γ τ₀) * splitQuatToMat F d e₀ P.α.val = _
      rw [hconjJ_mul, mul_assoc (X τ₀) (Γ τ₀), ← mul_assoc (Γ τ₀), hΓ_0_unit, one_mul]
    have hτ_term : ∀ τ ∈ Finset.univ.erase τ₀, (X τ * Γ τ) * (Y τ * Γ τ)ᴴ * ramQuatToMat F d τ P.α.val = X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val := fun τ hmem ↦ by
      rw [Matrix.conjTranspose_mul, mul_assoc (X τ) (Γ τ), ← mul_assoc (Γ τ), hΓ_τ_unit τ (Finset.mem_erase.mp hmem).1, one_mul]
    simp only [carayolArchRiemann, h0_term]; rw [Finset.sum_congr rfl fun τ hmem ↦ by rw [hτ_term τ hmem]]
  refine ⟨z', Φ, fun u ↦ ?_, fun u v ↦ ?_, fun c u ↦ ?_, fun a ha y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · let ΦZ : carayolTangentSpace F ≃ₗ[ℤ] carayolTangentSpace F := Φ.toLinearEquiv.restrictScalars ℤ
    have him : ⇑ΦZ '' (carayolBetaPeriodMap f₁ z '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x : Set _)) =
        carayolBetaPeriodMap f₂ z' '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x : Set _) := by
      ext w; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y * γinv.val, (hlat_iff y).mp hy, (hΦ_map y).symm⟩
      · rintro ⟨y, hy, rfl⟩; refine ⟨carayolBetaPeriodMap f₁ z (y * γ.val), ⟨y * γ.val, (hlat_iff _).mpr (by simpa [γinv, mul_assoc] using hy), rfl⟩, ?_⟩
        change Φ (carayolBetaPeriodMap f₁ z (y * γ.val)) = _; rw [hΦ_map]; simp [γinv, mul_assoc]
    have hmap : Submodule.map ΦZ.toLinearMap (carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ z) = carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ z' := by simp only [carayolBetaPeriodLattice, Submodule.map_span, LinearEquiv.coe_coe, him]
    rw [← hmap]; exact ⟨fun hu ↦ Submodule.mem_map_of_mem hu, fun hu ↦ by obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp hu; rwa [ΦZ.injective hwu] at hw⟩
  · change carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z' (toFun u) (toFun v) = carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ z u v
    simp only [carayolHermitianPair]; dsimp only [sgn] at hinv_toFun hJ_conj; rw [hinv_toFun u, hinv_toFun v, ← hJ_conj, hArch_Γ, hArch_Γ]
  · let Xu := carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ''))
    have hinv_cm : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (carayolCMActionFun τ₀ sgn d z c u τ'')) = fun τ' ↦ cmEmbAt F d τ' (c : E) • Xu τ' := htz.1 _
    have hinv_Φ : carayolTangentInvMap τ₀ sgn z' (fun τ'' ↦ Matrix.of (Φ u τ'')) = fun τ' ↦ Xu τ' * Γ τ' := hinv_toFun u
    ext τ i j; change toFun (carayolCMActionFun τ₀ sgn d z c u) τ i j = carayolCMActionFun τ₀ sgn d z' c (Φ u) τ i j
    simp only [toFun, hinv_cm, carayolCMActionFun, hinv_Φ, smul_mul_assoc]
  · rw [hΦ_map]
    have hsub : carayolBetaPeriodMap f₂ z' (y₁ * γinv.val) - carayolBetaPeriodMap f₂ z' y₂ = carayolBetaPeriodMap f₂ z' (y₁ * γinv.val - y₂) := by
      have hsub_mat : (fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val - y₂) τ' * R₂ τ') + (fun τ' ↦ carayolRealEmb F d e₀ y₂ τ' * R₂ τ') = fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val) τ' * R₂ τ' := by
        funext τ'; simp only [Pi.add_apply]; by_cases hτ : τ' = τ₀
        · subst hτ; simp only [carayolRealEmb, ↓reduceIte, ← add_mul, ← (splitQuatToMat_hom_and_trace d e₀).2.1, sub_add_cancel]
        · simp only [carayolRealEmb, hτ, ↓reduceIte, ← add_mul, ← (ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.1, sub_add_cancel]
      ext τ i j; have hneg := congrFun (congrFun (congrFun (htz'.2.2.1 (fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val - y₂) τ' * R₂ τ') (fun τ' ↦ carayolRealEmb F d e₀ y₂ τ' * R₂ τ')) τ) i) j
      rw [hsub_mat] at hneg; exact (eq_sub_of_add_eq hneg.symm).symm
    rw [hsub]; refine Submodule.subset_span ⟨y₁ * γinv.val - y₂, ?_, rfl⟩
    change carayolDiagEmbE D E (y₁ * γinv.val - y₂) * f₂.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b
    have hk_a : carayolDiagEmbE D E a * k.val.val - carayolDiagEmbE D E a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b := by
      by_cases hM0 : M = 0
      · subst hM0; obtain ⟨_, -, heq⟩ := hk.2.1; rw [show k.val.val = 1 by simpa using heq, mul_one, sub_self]; exact zero_mem _
      · have hstab := (carayolCongruenceSimil_open_and_stab 𝒪 d P.α Q b (Nat.pos_of_ne_zero hM0)).2.2 k hk 1; refine hstab.2 (carayolDiagEmbE D E a) ?_
        have haM := hM_kill a ha; change carayolDiagEmbE D E ((M : ℤ) • a) * 1 ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b at haM; rwa [mul_one, map_zsmul] at haM
    have heq : carayolDiagEmbE D E (y₁ * γinv.val - y₂) * f₂.x.val = (carayolDiagEmbE D E y₁ * f₁.x.val - carayolDiagEmbE D E a) * k.val.val + (carayolDiagEmbE D E a * k.val.val - carayolDiagEmbE D E a) - (carayolDiagEmbE D E y₂ * f₂.x.val - carayolDiagEmbE D E a) := by rw [map_sub, sub_mul, hfx_rel y₁, sub_mul]; abel
    rw [heq]; exact sub_mem (add_mem (hℳ_stab _ hy₁ _ hk_order.1) hk_a) hy₂
end Lib.HilbertGalois.Carayol
