module

public import Lib.HilbertGalois.Carayol.CarayolComplexBFibre
public import Lib.HilbertGalois.Carayol.CarayolHeckeIsogeny
public import Lib.HilbertGalois.Carayol.CarayolSimilTorusIso
public import Lib.HilbertGalois.Carayol.CarayolSpanningCoordsAux
import Lib.HilbertGalois.Carayol.CarayolHolomorphicImmersion
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.PadicComparison.Descent.TestCategory
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma

/-!
# Isogeny lifting and complex torus orbit extraction

Proves:
1. `carayol_torus_iso_uhp_and_eq`: from a `ℂ`-linear equivalence `Φ` matching `carayolBetaPeriodMap`
   up to right multiplication by `γinv` (`γ_pos.1 * γinv = 1`), deduces `carayolSimilActUHP γ_pos z₁ = z₂`
   and `Φ = carayolSimilTorusIso g₁ g₂ γ_pos z₁`.
2. `carayol_isog_lift_complex`: lift of an `𝒪`-linear polarized isogeny `ψ : x₀ ⟶ x₁` over `Spec ℂ`
   between `CarayolTorusModel`s to a `ℂ`-linear equivalence `Ψ` scaling the Riemann form by `μ` and
   intertwining the `𝒪`- and `𝓞 E`-actions.
3. `carayol_arc_isog_extract_simil`: extracts `γ ∈ carayolSimilRatPos D d` identifying two arc-classified
   closed points joined by a polarized isogeny `χ : y₀ ⟶ y₁`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane IsLocalRing
open MonoidalCategory CartesianMonoidalCategory
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section TorusIsoUHP

/-- Given `Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F` mapping
`carayolBetaPeriodMap f₁ w₁ y ↦ carayolBetaPeriodMap f₂ w₂ (y * γinv)` (`γ_pos.1 * γinv = 1`),
deduces `carayolSimilActUHP τ₀ hindef.1 γ_pos z₁ = z₂` and `Φ = carayolSimilTorusIso g₁ g₂ γ_pos z₁`. -/
theorem carayol_torus_iso_uhp_and_eq {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ)
    [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) (Q : Finset ℕ) (b : ℕ → ℤ)
    (g₁ g₂ : carayolSimilAdelic D d) (z₁ z₂ : UpperHalfPlane)
    (γ_pos : carayolSimilRatPos D d) (γinv : (carayolAlg D (cmCompositum F d))ˣ)
    (hγ_mul : γ_pos.1 * γinv = 1)
    (Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F) :
    let e₀ := Classical.choice hindef.1
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
    let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ z₂
    (∀ y : carayolAlg D (cmCompositum F d),
      Φ (carayolBetaPeriodMap f₁ w₁ y) = carayolBetaPeriodMap f₂ w₂ (y * γinv.val)) →
    carayolSimilActUHP τ₀ hindef.1 γ_pos z₁ = z₂ ∧
      ∀ u : carayolTangentSpace F, Φ u = carayolSimilTorusIso hindef hindef.1 d g₁ g₂ γ_pos z₁ u := by
  intro e₀ f₁ f₂ w₁ w₂ hΦ_map
  let E := cmCompositum F d; let B := carayolAlg D E; let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hγ_mul_val : γ_pos.1.val * γinv.val = 1 := congrArg Units.val hγ_mul
  have hc₁_pos : 0 < carayolSimilScaleVal g₁ := carayolSimilScaleVal_pos g₁
  have hc₂_pos : 0 < carayolSimilScaleVal g₂ := carayolSimilScaleVal_pos g₂
  obtain ⟨d₀, e, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ_pos.2
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w₁
  have htz' := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w₂
  let R₁ := fun τ' ↦ (carayolBetaRightMat f₁ τ').val
  let R₁inv := fun τ' ↦ ((carayolBetaRightMat f₁ τ')⁻¹ : GL (Fin 2) ℂ).val
  let R₂ := fun τ' ↦ (carayolBetaRightMat f₂ τ').val
  let Γ : carayolComplexMatrix F := fun τ' ↦ R₁inv τ' * carayolRealEmb F d e₀ γinv.val τ' * R₂ τ'
  have hinv_add (v₁ v₂ : carayolTangentSpace F) :
      carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((v₁ + v₂) τ'')) =
        carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₁ τ'')) +
        carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₂ τ'')) := by
    rw [← htz.1 (carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₁ τ'')) +
      carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₂ τ''))), htz.2.2.1, htz.2.1, htz.2.1]; rfl
  have hinv_smul (r : ℝ) (v : carayolTangentSpace F) :
      carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((r • v) τ'')) =
        r • carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) := by
    rw [← htz.1 (r • carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ''))), htz.2.2.2.1, htz.2.1]; rfl
  let toFunL : carayolTangentSpace F →ₗ[ℝ] carayolTangentSpace F :=
    { toFun := fun v τ i j ↦
        carayolTangentMap τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
      map_add' := fun v₁ v₂ ↦ by
        ext τ i j
        have hm : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((v₁ + v₂) τ'')) τ' * Γ τ') =
            (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₁ τ'')) τ' * Γ τ') +
            (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₂ τ'')) τ' * Γ τ') := by
          funext τ'; rw [hinv_add]; simp [add_mul]
        rw [hm, htz'.2.2.1]; rfl
      map_smul' := fun r v ↦ by
        ext τ i j
        have hsm : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((r • v) τ'')) τ' * Γ τ') =
            r • (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') := by
          funext τ'; rw [hinv_smul]; simp
        rw [hsm, htz'.2.2.2.1]; rfl }
  have hagree_L₁ : ∀ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁, toFunL u = Φ u := fun u hu ↦ by
    refine Submodule.span_induction (fun _ ⟨y, _, hy⟩ ↦ ?_) (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun n _ _ ha ↦ by rw [map_zsmul, map_zsmul, ha]) hu
    subst hy
    have hm : (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) τ' * Γ τ') =
        fun τ' ↦ carayolRealEmb F d e₀ (y * γinv.val) τ' * R₂ τ' := funext fun τ' ↦ by
      have hR1 : R₁ τ' * R₁inv τ' = 1 := by simp [R₁, R₁inv]
      have hre : carayolRealEmb F d e₀ y τ' * carayolRealEmb F d e₀ γinv.val τ' = carayolRealEmb F d e₀ (y * γinv.val) τ' := by
        by_cases hτ : τ' = τ₀
        · subst hτ; simp [carayolRealEmb, (splitQuatToMat_hom_and_trace d e₀).2.2.1]
        · simp [carayolRealEmb, hτ, (ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.2.1]
      have hb_eq : (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) =
          carayolTangentMap τ₀ sgn w₁ (fun τ'' ↦ carayolRealEmb F d e₀ y τ'' * R₁ τ'') := rfl
      rw [hb_eq, htz.1, show Γ τ' = R₁inv τ' * carayolRealEmb F d e₀ γinv.val τ' * R₂ τ' from rfl]
      simp only [← mul_assoc]; rw [mul_assoc _ (R₁ τ'), hR1, mul_one, hre]
    rw [hΦ_map y]; ext τ i j; dsimp only [toFunL, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hm]; rfl
  have htoFun_eq : toFunL = Φ.toLinearMap.restrictScalars ℝ := by
    have _ := carayolBetaPeriodLattice_isFullRank hindef 𝒪 d P.α Q b f₁ w₁
    exact LinearMap.ext_on (IsZLattice.span_top (L := carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁)) hagree_L₁
  let X₀ : carayolComplexMatrix F := fun _ ↦ 1
  let v₀ : carayolTangentSpace F := fun τ i j ↦ carayolTangentMap τ₀ sgn w₁ X₀ τ i j
  have hI_lin : toFunL (Complex.I • v₀) = Complex.I • toFunL v₀ := by rw [htoFun_eq]; exact Φ.map_smul Complex.I v₀
  have hJ_comm_mat : (uhpComplexMatrix w₁).map (algebraMap ℝ ℂ) * Γ τ₀ = Γ τ₀ * (uhpComplexMatrix w₂).map (algebraMap ℝ ℂ) := by
    have hIv : (fun τ'' ↦ Matrix.of ((Complex.I • v₀) τ'')) = carayolTangentMap τ₀ sgn w₁ (carayolJ τ₀ sgn w₁ X₀) := by rw [htz.2.2.2.2]; rfl
    have hto : toFunL v₀ = fun τ i j ↦ carayolTangentMap τ₀ sgn w₂ (fun τ'' ↦ X₀ τ'' * Γ τ'') τ i j := by
      ext τ' a b; dsimp only [toFunL, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show (fun τ'' ↦ Matrix.of (v₀ τ'')) = carayolTangentMap τ₀ sgn w₁ X₀ from rfl, htz.1]
    have hI_rhs : (fun τ'' ↦ Matrix.of ((Complex.I • toFunL v₀) τ'')) =
        carayolTangentMap τ₀ sgn w₂ (carayolJ τ₀ sgn w₂ (fun τ' ↦ X₀ τ' * Γ τ')) := by
      rw [htz'.2.2.2.2]; ext τ i j; change Complex.I * toFunL v₀ τ i j = _; rw [hto]; rfl
    have hL_inv := congrArg (fun u ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (u τ'')) τ₀) hI_lin
    have hL_lhs : (fun τ'' ↦ Matrix.of (toFunL (Complex.I • v₀) τ'')) =
        carayolTangentMap τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of ((Complex.I • v₀) τ'')) τ' * Γ τ') := rfl
    change carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (toFunL (Complex.I • v₀) τ'')) τ₀ =
      carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of ((Complex.I • toFunL v₀) τ'')) τ₀ at hL_inv
    rw [hL_lhs, htz'.1, hIv, htz.1, hI_rhs, htz'.1] at hL_inv
    simpa [X₀, carayolJ, sgn] using hL_inv
  let fs₁ := carayolFrameShift hindef d (e₀ := e₀) g₁; let fs₂ := carayolFrameShift hindef d (e₀ := e₀) g₂
  obtain ⟨u₁, hu₁, hR₁_sp⟩ := fs₁.2.2; obtain ⟨u₂, hu₂, hR₂_sp⟩ := fs₂.2.2
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁
  have hs₁_ne : (Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₁_pos)).ne') hu₁_ne
  have hR₁inv_sp : R₁inv τ₀ = ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
    have hm : (R₁ τ₀) * (((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) = 1 := by
      rw [show R₁ τ₀ = _ from hR₁_sp, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul, ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
    calc R₁inv τ₀ = R₁inv τ₀ * 1 := (mul_one _).symm
      _ = (R₁inv τ₀ * R₁ τ₀) * _ := by rw [← hm, mul_assoc]
      _ = _ := by rw [show R₁inv τ₀ * R₁ τ₀ = 1 from by simp [R₁inv, R₁], one_mul]
  have hγinv_eq : γinv.val = (e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val := by
    have h1 : ((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ_pos.1.val = 1 := by
      rw [hγ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc γinv.val = (((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ_pos.1.val) * γinv.val := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, hγ_mul_val, mul_one]
  have hd₀_mat : splitQuatToMat F d e₀ (quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) =
      ((D.toGL2Real τ₀ hindef.1 d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
    have hmap (x : D.Carrier) : splitQuatToMat F d e₀ (quatMap (algebraMap F E) x) = (e₀ (quatMap (Lib.HilbertModularForms.realEmb τ₀) x)).map (algebraMap ℝ ℂ) := by
      rcases x with ⟨x₀, x₁, x₂, x₃⟩
      have hqr : quatMap (Lib.HilbertModularForms.realEmb τ₀) ⟨x₀, x₁, x₂, x₃⟩ = Lib.HilbertModularForms.realEmb τ₀ x₀ • (1 : D.atInfPlace τ₀) +
          Lib.HilbertModularForms.realEmb τ₀ x₁ • ⟨0, 1, 0, 0⟩ + Lib.HilbertModularForms.realEmb τ₀ x₂ • ⟨0, 0, 1, 0⟩ + Lib.HilbertModularForms.realEmb τ₀ x₃ • ⟨0, 0, 0, 1⟩ := by ext <;> simp [quatMap]
      have hc (r : F) : cmEmbAt F d τ₀ (algebraMap F E r) = (Lib.HilbertModularForms.realEmb τ₀ r : ℂ) := (cmEmbAt_spec d τ₀).1 r
      rw [hqr, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      ext i j; simp [splitQuatToMat, quatMap, hc]; fin_cases i <;> fin_cases j <;> simp
    rw [← map_inv (D.toGL2Real τ₀ hindef.1)]; simpa [QuatAlg.toGL2Real, e₀] using hmap (d₀⁻¹ : D.Carrierˣ).val
  have hsplit_γinv : splitQuatToMat F d e₀ γinv.val = cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val • (((D.toGL2Real τ₀ hindef.1 d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) := by
    have hsc_sp (c : E) (x : B) : splitQuatToMat F d e₀ (c • x) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ x := by
      rcases x with ⟨x₀, x₁, x₂, x₃⟩; change splitQuatToMat F d e₀ ⟨c * x₀, c * x₁, c * x₂, c * x₃⟩ = _; simp only [splitQuatToMat, map_mul, smul_add, smul_smul]
    rw [hγinv_eq, hsc_sp, hd₀_mat]
  let A : GL (Fin 2) ℝ := fs₁.1⁻¹ * (D.toGL2Real τ₀ hindef.1 d₀)⁻¹ * fs₂.1
  let lam0 : ℂ := ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ * cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val *
    ((Real.sqrt (carayolSimilScaleVal g₂) : ℂ) * u₂)
  have hlam0_ne : lam0 ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hs₁_ne) ((map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr (e⁻¹).ne_zero))
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₂_pos)).ne') (fun h ↦ by simp [h] at hu₂))
  have hΓ_sp : Γ τ₀ = lam0 • A.val.map (algebraMap ℝ ℂ) := by
    rw [show Γ τ₀ = R₁inv τ₀ * splitQuatToMat F d e₀ γinv.val * R₂ τ₀ by simp [Γ, carayolRealEmb], hR₁inv_sp, hsplit_γinv, show R₂ τ₀ = _ from hR₂_sp]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, A, Units.val_mul, Matrix.map_mul, mul_assoc]; congr 1; ring
  have hJ_real : uhpComplexMatrix w₁ * A.val = A.val * uhpComplexMatrix w₂ := by
    rw [hΓ_sp, mul_smul_comm, smul_mul_assoc] at hJ_comm_mat
    have hℂ := smul_right_injective (M := Matrix (Fin 2) (Fin 2) ℂ) (r := lam0) hlam0_ne hJ_comm_mat
    ext i j; apply Complex.ofReal_injective; simpa [Matrix.mul_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hℂ
  have hA_det : 0 < (A⁻¹ : GL (Fin 2) ℝ).det.val := by
    simp only [A, map_inv, map_mul, Units.val_inv_eq_inv_val, Units.val_mul, inv_pos]
    exact mul_pos (mul_pos (inv_pos.mpr fs₁.2.1) (inv_pos.mpr (carayol_toGL2Real_det_pos D τ₀ hindef.1 hd₀_pos))) fs₂.2.1
  have hJw₂ : uhpComplexMatrix (A⁻¹ • w₁) = uhpComplexMatrix w₂ := by
    rw [← uhpComplexMatrix_conj_eq A⁻¹ hA_det w₁]
    change (A⁻¹ : GL (Fin 2) ℝ).val * uhpComplexMatrix w₁ * A.val = uhpComplexMatrix w₂
    rw [mul_assoc, hJ_real, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hw_eq : A⁻¹ • w₁ = w₂ := uhpComplexMatrix_injective_on_uhp (A⁻¹ • w₁) w₂ hJw₂
  have hAinv : A⁻¹ = (fs₂.1⁻¹ * D.toGL2Real τ₀ hindef.1 d₀) * fs₁.1 := by simp only [A, _root_.mul_inv_rev, inv_inv, mul_assoc]
  rw [hAinv, mul_smul (fs₂.1⁻¹ * D.toGL2Real τ₀ hindef.1 d₀) fs₁.1] at hw_eq
  have hz_eq : carayolSimilActUHP τ₀ hindef.1 γ_pos z₁ = z₂ := by
    rw [carayolSimilActUHP_eq τ₀ hindef.1 γ_pos hγ_eq z₁]
    exact MulAction.injective fs₂.1⁻¹ (by simpa [w₁, w₂, carayolCanonZ, fs₁, fs₂, ← mul_smul] using hw_eq)
  have hγinv_eq_inv : γinv = γ_pos.1⁻¹ := inv_eq_of_mul_eq_one_right hγ_mul |>.symm
  refine ⟨hz_eq, fun u ↦ ?_⟩
  have h1 := LinearMap.congr_fun htoFun_eq u
  change toFunL u = Φ u at h1
  rw [← h1]
  ext τ i j
  dsimp only [toFunL, LinearMap.coe_mk, AddHom.coe_mk, Γ]
  have hΓ_eq (τ' : InfinitePlace F) : R₁inv τ' * carayolRealEmb F d e₀ γinv.val τ' * R₂ τ' =
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ_pos τ' := by
    rw [hγinv_eq_inv]; rfl
  simp_rw [hΓ_eq]
  have hw₂_eq : w₂ = carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hindef.1 γ_pos z₁) := by
    rw [hz_eq]
  rw [hw₂_eq]; rfl

end TorusIsoUHP

section OpaqueIsogLift

/-- Opaque-`X` lift of an `𝒪`-linear polarized isogeny `ψ : x₀.groupScheme ⟶ x₁.groupScheme` over
`Spec ℂ` between two `CarayolTorusModel`s: yields `Ψ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F`
with `m₀.expMap u ≫ ψ = m₁.expMap (Ψ u)`, `m₁.B.riemannForm (Ψ u) (Ψ v) = μ * m₀.B.riemannForm u v`,
and compatibility with `𝒪` and `𝓞 E`. -/
theorem carayol_isog_lift_complex {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {x₀ x₁ : CarayolThetaObject X (Spec (CommRingCat.of ℂ))}
    (m₀ : CarayolTorusModel (X := X) x₀) (m₁ : CarayolTorusModel (X := X) x₁)
    (ψ : x₀.groupScheme ⟶ x₁.groupScheme) [New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ]
    {μ : ℕ} (hμ_pos : 0 < μ) (hψ_cls : x₁.lineBundle.picClass.pull ψ.left = μ • x₀.lineBundle.picClass) :
    ∃ Ψ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F,
      (∀ u, m₀.uniformisation.expMap u ≫ ψ = m₁.uniformisation.expMap (Ψ u)) ∧
      (∀ u v, m₁.B.riemannForm (Ψ u) (Ψ v) = (μ : ℝ) * m₀.B.riemannForm u v) := by
  let _ := ‹NumberField.IsTotallyReal F›
  let e_comp : carayolTangentSpace F →+ (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ x₁.groupScheme) :=
    (AddMonoidHom.mk' (· ≫ ψ) fun _ _ ↦ AddMonObj.add_comp _ _ _).comp m₀.uniformisation.expMap
  have he_hol : New.HolomorphicAt (New.atGeneric e_comp) 0 := by
    have h_eq : New.atGeneric e_comp = fun w ↦ New.atGeneric m₀.uniformisation.expMap w ≫ ψ.left :=
      funext fun w ↦ rfl
    rw [h_eq]; exact (m₀.uniformisation.immersive 0).1.comp_hom ψ.left
  obtain ⟨Ψ_lin, hΨ_exp⟩ := m₁.uniformisation.universal e_comp he_hol
  have hΨ_lat : ∀ l ∈ m₀.uniformisation.lattice, Ψ_lin l ∈ m₁.uniformisation.lattice := fun l hl ↦ by
    rw [m₁.uniformisation.eq_zero_iff, hΨ_exp l]
    change m₀.uniformisation.expMap l ≫ ψ = 0
    rw [(m₀.uniformisation.eq_zero_iff l).mp hl, AddMonObj.zero_comp]
  have h_pull : New.HasThetaCoords m₀.uniformisation.lattice (New.atGeneric m₀.uniformisation.expMap)
      (x₁.lineBundle.pull ψ.left) (m₁.B.pullForm Ψ_lin) (m₁.χ ∘ Ψ_lin) (m₁.θ ∘ Ψ_lin) :=
    m₁.hasThetaCoords.pull Ψ_lin (f := ψ.left) (e' := New.atGeneric m₀.uniformisation.expMap)
      (fun z ↦ by rw [New.atGeneric_eq, New.atGeneric_eq, ← Over.comp_left]; exact congrArg CommaMorphism.left (hΨ_exp z))
      hΨ_lat
  have h_pow := m₀.hasThetaCoords.pow μ
  have h_cls_eq : (x₁.lineBundle.pull ψ.left).picClass = (x₀.lineBundle.pow μ).picClass := by
    simp [← New.Pic.pull_picClass, hψ_cls]
  obtain ⟨w, h_frame⟩ := New.LineBundle.picClass_eq_iff.mp h_cls_eq
  obtain ⟨h_riem, -, -⟩ := h_pull.riemannForm_eq_of_isFrame h_pow h_frame
    (fun z ↦ (m₀.uniformisation.immersive z).1)
    (fun l hl ↦ New.atGeneric_add_of_map_eq_zero m₀.uniformisation.expMap ((m₀.uniformisation.eq_zero_iff l).mp hl))
  have hriem_eq : ∀ u v, m₁.B.riemannForm (Ψ_lin u) (Ψ_lin v) = (μ : ℝ) * m₀.B.riemannForm u v := fun u v ↦ by
    have h1 := LinearMap.congr_fun (LinearMap.congr_fun h_riem u) v
    have hL : New.riemannForm (New.pullForm Ψ_lin m₁.B) u v = m₁.B.riemannForm (Ψ_lin u) (Ψ_lin v) := rfl
    have hR : New.riemannForm (μ • m₀.B) u v = (μ : ℝ) * m₀.B.riemannForm u v := by
      rw [map_nsmul]; simp [nsmul_eq_mul]
    rwa [hL, hR] at h1
  have hΨ_inj : Function.Injective Ψ_lin := by
    intro u₁ u₂ h
    apply sub_eq_zero.mp
    have hzero : ∀ v, m₀.B.riemannForm (u₁ - u₂) v = 0 := fun v ↦ by
      have h1 := hriem_eq (u₁ - u₂) v
      rw [map_sub, h, sub_self, map_zero, LinearMap.zero_apply] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left (Nat.cast_ne_zero.mpr hμ_pos.ne')
    by_contra h_ne
    exact (m₀.isPosRiemann.riemannForm_pos (u₁ - u₂) h_ne).ne' (hzero _)
  let Ψ_le : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    LinearEquiv.ofBijective Ψ_lin.toLinearMap ⟨hΨ_inj, LinearMap.injective_iff_surjective.mp hΨ_inj⟩
  exact ⟨Ψ_le.toContinuousLinearEquiv, fun u ↦ (hΨ_exp u).symm, hriem_eq⟩

omit [NumberField.IsTotallyReal F] in
/-- Opaque-`X` base-change of a morphism `χ : y₀.groupScheme ⟶ y₁.groupScheme` along `f : T₀ ⟶ T`. -/
lemma carayol_pullback_isog_complex {D : QuatAlg F} {𝒪 : D.QuatOrder} {d : ℕ}
    [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {H : Type} [AddCommGroup H] [Finite H] {Lg : AddSubgroup H}
    {Lev : Type} [AddCommGroup Lev] [Module (𝓞 (cmCompositum F d)) Lev] {inclH : H →+ Lev}
    {S : Scheme} {τ : S ⟶ Spec (CommRingCat.of (𝓞 (cmCompositum F d)))}
    {X : CarayolThetaFamily (F := F) 𝒪 d H Lg Lev inclH S τ}
    {V : ValuationSubring ℂ} (φ : ResidueField V →+* ℂ)
    {y₀ y₁ : CarayolThetaObject X (Spec (CommRingCat.of V))}
    (χ : CarayolPolarizedIsogeny (X := X) y₀ y₁)
    (hχ_quat : ∀ q : 𝒪.carrier, y₀.quatAct q ≫ χ.hom = χ.hom ≫ y₁.quatAct q) :
    let x₀ : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y₀
    let x₁ : CarayolThetaObject X (Spec (CommRingCat.of ℂ)) := New.specMap (φ.comp (residue V)) ≫ y₁
    let hbc₀ := carayol_isGroupBaseChange_pullbackMap (X := X) (x := y₀) (x₀ := x₀) rfl
    let hbc₁ := carayol_isGroupBaseChange_pullbackMap (X := X) (x := y₁) (x₀ := x₁) rfl
    ∃ ψ : x₀.groupScheme ⟶ x₁.groupScheme,
      New.IsLinear (R := 𝓞 (cmCompositum F d)) ψ ∧
      x₁.lineBundle.picClass.pull ψ.left = χ.mult • x₀.lineBundle.picClass ∧
      (∀ s, hbc₀.pullSection s ≫ ψ = hbc₁.pullSection (s ≫ χ.hom)) ∧
      (∀ q : 𝒪.carrier, x₀.quatAct q ≫ ψ = ψ ≫ x₁.quatAct q) ∧
      (∀ (T' : Over (Spec (CommRingCat.of ℂ))) (s : T' ⟶ x₀.groupScheme),
        hbc₁.pointEquiv (s ≫ ψ) = hbc₀.pointEquiv s ≫ χ.hom) := by
  intro x₀ x₁ hbc₀ hbc₁
  let _ := χ.isLinear
  obtain ⟨ψ, hψ_pt, hψ_lin, hψ_sec⟩ := hbc₀.exists_hom_baseChange hbc₁ (𝟙 _) χ.hom
  have hψ_left : ψ.left ≫ (y₁.pullbackMap (x₀ := x₁) rfl).left =
      (y₀.pullbackMap (x₀ := x₀) rfl).left ≫ χ.hom.left := by
    have h1 := congrArg CommaMorphism.left (hψ_pt (𝟙 x₀.groupScheme))
    simpa [New.IsGroupBaseChange.pointEquiv_apply] using h1
  have hlb (y : CarayolThetaObject X (Spec (CommRingCat.of V))) :
      CarayolThetaObject.lineBundle (X := X) (New.specMap (φ.comp (residue V)) ≫ y) =
        y.lineBundle.pull (y.pullbackMap rfl).left := by
    have h1 : (CarayolThetaObject.toFamily (X := X) (New.specMap (φ.comp (residue V)) ≫ y)).left =
        (y.pullbackMap rfl).left ≫ y.toFamily.left :=
      (y.isGroupBaseChange.isPullback.lift_fst _ _ _).symm
    change X.lineBundle.pull _ = (X.lineBundle.pull y.toFamily.left).pull _
    rw [h1, New.LineBundle.pull_comp]
  have hψ_cls : x₁.lineBundle.picClass.pull ψ.left = χ.mult • x₀.lineBundle.picClass := by
    rw [hlb y₀, hlb y₁, ← New.Pic.pull_picClass, ← New.Pic.pull_picClass, ← New.Pic.pull_comp,
      hψ_left, New.Pic.pull_comp, χ.pull_picClass, map_nsmul]
  have hψ_quat (q : 𝒪.carrier) : x₀.quatAct q ≫ ψ = ψ ≫ x₁.quatAct q := by
    apply hbc₁.pointEquiv.injective
    have hq₀ : hbc₀.pointEquiv (x₀.quatAct q) = hbc₀.pointEquiv (𝟙 _) ≫ y₀.quatAct q := by
      apply y₀.isGroupBaseChange.pointEquiv.injective
      rw [CarayolThetaObject.pointEquiv_quatAct]
      apply Over.OverMorphism.ext
      have hfam : (y₀.pullbackMap (x₀ := x₀) rfl).left ≫ y₀.toFamily.left = x₀.toFamily.left :=
        y₀.isGroupBaseChange.isPullback.lift_fst _ _ _
      have h1 := congrArg CommaMorphism.left (x₀.pointEquiv_quatAct q (𝟙 _))
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Category.id_comp,
        Over.map_map_left] at h1 ⊢
      rw [Category.assoc, hfam, h1, ← hfam]; simp only [Category.assoc]
    have hL : hbc₁.pointEquiv (x₀.quatAct q ≫ ψ) = hbc₀.pointEquiv (x₀.quatAct q) ≫ χ.hom :=
      (hψ_pt (x₀.quatAct q)).trans (Category.id_comp _)
    have hR : hbc₁.pointEquiv (ψ ≫ x₁.quatAct q) = hbc₁.pointEquiv ψ ≫ y₁.quatAct q := by
      apply y₁.isGroupBaseChange.pointEquiv.injective
      rw [CarayolThetaObject.pointEquiv_quatAct]
      apply Over.OverMorphism.ext
      have hfam : (y₁.pullbackMap (x₀ := x₁) rfl).left ≫ y₁.toFamily.left = x₁.toFamily.left :=
        y₁.isGroupBaseChange.isPullback.lift_fst _ _ _
      have h1 := congrArg CommaMorphism.left (x₁.pointEquiv_quatAct q ψ)
      simp only [New.IsGroupBaseChange.pointEquiv_apply, Over.comp_left, Over.map_map_left] at h1 ⊢
      rw [Category.assoc, hfam, h1, ← hfam]; simp only [Category.assoc]
    rw [hL, hR, hq₀, Category.assoc, hχ_quat q, ← Category.assoc]
    have hψ1 : hbc₁.pointEquiv ψ = hbc₀.pointEquiv (𝟙 _) ≫ χ.hom := by
      rw [← Category.id_comp ψ]; exact (hψ_pt (𝟙 _)).trans (Category.id_comp _)
    rw [hψ1]
  exact ⟨ψ, hψ_lin, hψ_cls, hψ_sec, hψ_quat, fun _ s ↦ (hψ_pt s).trans (Category.id_comp _)⟩

end OpaqueIsogLift

end Lib.HilbertGalois.Carayol
