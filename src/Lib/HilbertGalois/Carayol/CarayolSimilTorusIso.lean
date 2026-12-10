module

public import Lib.HilbertGalois.Carayol.CarayolAnalyticTheta
public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.HilbertGalois.Carayol.CarayolSimilCurveRigidityAux
import Mathlib.Tactic.Lemma

/-!
# Explicit Functorial Torus Isomorphisms `carayolSimilTorusIso`

Constructs the canonical `ℂ`-linear isomorphisms between Carayol complex tori indexed by
`(g, z) ∈ G'(𝔸_f) × ℍ`:
* `carayolSimilTorusIso`: for arbitrary `g₁, g₂ ∈ G'(𝔸_f)`, `γ ∈ G'(ℚ)⁺`, and `z₁ ∈ ℍ`
  (with `z₂ = γ • z₁`, `wᵢ = carayolCanonZ gᵢ zᵢ`), right multiplication by
  `Γ τ := R₁⁻¹ τ * carayolRealEmb γ⁻¹ τ * R₂ τ` gives a functorial `ℂ`-linear equivalence
  `carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F` satisfying:
  - `Φ_{g₁, g₂, γ} (betaMap f₁ w₁ y) = betaMap f₂ w₂ (y * γ⁻¹)` for ALL `y : carayolAlg D E_d`,
  - `Φ_{g₂, g₃, γ₂} ∘ Φ_{g₁, g₂, γ₁} = Φ_{g₁, g₃, γ₂ * γ₁}`,
  - exact intertwining with `carayolQuatActionFun` and `carayolCMActionFun`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section ScaleAndConj

lemma carayolRealEmb_mul {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (x y : carayolAlg D (cmCompositum F d)) (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ (x * y) τ = carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ := by
  classical
  by_cases hτ : τ = τ₀
  · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y
  · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y

lemma carayolRealEmb_one {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ 1 τ = 1 := by
  classical
  by_cases hτ : τ = τ₀
  · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace (F := F) d e₀).1
  · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)).1

/-- Positive rational scale `q > 0` of `γ ∈ carayolSimilRatPos D d` (`γ * star γ = q`). -/
def carayolSimilRatScale {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (γ : carayolSimilRatPos D d) : ℚ :=
  γ.2.choose

lemma carayolSimilRatScale_pos {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (γ : carayolSimilRatPos D d) :
    0 < carayolSimilRatScale γ :=
  γ.2.choose_spec.1

lemma carayolSimilRatScale_spec {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (γ : carayolSimilRatPos D d) :
    γ.1.val * carayolStar γ.1.val = ⟨(carayolSimilRatScale γ : cmCompositum F d), 0, 0, 0⟩ :=
  γ.2.choose_spec.2

lemma carayolSimilScaleVal_diagEmb {D : QuatAlg F} {d : ℕ} [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (γ : carayolSimilRatPos D d) :
    carayolSimilScaleVal (carayolSimilDiagEmb γ) = carayolSimilRatScale γ := by
  let E := cmCompositum F d
  let q := carayolSimilRatScale γ
  have h₁ := (carayolSimilDiagEmb γ).property.choose_spec.choose_spec.2
  have h₂ : (carayolSimilDiagEmb γ).val.val * carayolStarAdelic (carayolSimilDiagEmb γ).val.val =
      carayolCMInclAdelic D E
        (New.finAdeleIncl ℚ E ((q : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
    change carayolDiagEmbE D E γ.1.val * carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = _
    rw [carayolStarAdelic_diagEmbE, ← map_mul, carayolSimilRatScale_spec γ]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap, q]
  exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) (carayolSimilRatScale_pos γ)
    (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))

/-- Complex matrix family `Γ(g₁, g₂, γ) τ := R₁⁻¹ τ * carayolRealEmb γ⁻¹ τ * R₂ τ`. -/
def carayolTorusIsoMat {D : QuatAlg F} {τ₀ : InfinitePlace F} (hindef : D.IsIndefiniteCurveQuat τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    {e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) : carayolComplexMatrix F :=
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
  fun τ ↦ ((carayolBetaRightMat f₁ τ)⁻¹ : GL (Fin 2) ℂ).val *
    carayolRealEmb F d e₀ (γ.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val τ *
    (carayolBetaRightMat f₂ τ).val

lemma carayolTorusIsoMat_at_tau0 {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) :
    let e₀ := Classical.choice hsplit
    ∃ (lam : ℂ) (gℝ : GL (Fin 2) ℝ), lam ≠ 0 ∧ 0 < gℝ.det.val ∧
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ) ∧
      ∀ z₁ : UpperHalfPlane,
        gℝ⁻¹ • carayolCanonZ hindef d (e₀ := e₀) g₁ z₁ =
          carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁) := by
  intro e₀
  classical
  let fs₁ := carayolFrameShift hindef d (e₀ := e₀) g₁
  let fs₂ := carayolFrameShift hindef d (e₀ := e₀) g₂
  let E := cmCompositum F d
  let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
  let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
  obtain ⟨d₀, e_cm, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 γ.2
  have hγinv_eq : (γ.1⁻¹ : (carayolAlg D E)ˣ).val =
      (e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val := by
    have h1 : ((e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val = 1 := by
      rw [hγ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
    calc (γ.1⁻¹ : (carayolAlg D E)ˣ).val
        = (((e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val) *
            (γ.1⁻¹ : (carayolAlg D E)ˣ).val := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hd₀_mat : splitQuatToMat F d e₀ (quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) =
      ((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
    have hmap (x : D.Carrier) : splitQuatToMat F d e₀ (quatMap (algebraMap F E) x) =
        (e₀ (quatMap (Lib.HilbertModularForms.realEmb τ₀) x)).map (algebraMap ℝ ℂ) := by
      rcases x with ⟨x₀, x₁, x₂, x₃⟩
      have hqr : quatMap (Lib.HilbertModularForms.realEmb τ₀) ⟨x₀, x₁, x₂, x₃⟩ =
          Lib.HilbertModularForms.realEmb τ₀ x₀ • (1 : D.atInfPlace τ₀) +
          Lib.HilbertModularForms.realEmb τ₀ x₁ • ⟨0, 1, 0, 0⟩ +
          Lib.HilbertModularForms.realEmb τ₀ x₂ • ⟨0, 0, 1, 0⟩ +
          Lib.HilbertModularForms.realEmb τ₀ x₃ • ⟨0, 0, 0, 1⟩ := by ext <;> simp [quatMap]
      have hc (r : F) : cmEmbAt F d τ₀ (algebraMap F E r) =
          (Lib.HilbertModularForms.realEmb τ₀ r : ℂ) := (cmEmbAt_spec d τ₀).1 r
      rw [hqr, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      ext i j; simp [splitQuatToMat, quatMap, hc]; fin_cases i <;> fin_cases j <;> simp
    rw [← map_inv (D.toGL2Real τ₀ hsplit)]; simpa [QuatAlg.toGL2Real, e₀] using hmap (d₀⁻¹ : D.Carrierˣ).val
  have hsplit_γinv : splitQuatToMat F d e₀ (γ.1⁻¹ : (carayolAlg D E)ˣ).val =
      cmEmbAt F d τ₀ (e_cm⁻¹ : Eˣ).val •
        (((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) := by
    have hsc (c : E) (x : carayolAlg D E) :
        splitQuatToMat F d e₀ (c • x) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ x := by
      rcases x with ⟨x₀, x₁, x₂, x₃⟩
      change splitQuatToMat F d e₀ ⟨c * x₀, c * x₁, c * x₂, c * x₃⟩ = _
      simp only [splitQuatToMat, map_mul, smul_add, smul_smul]
    rw [hγinv_eq, hsc, hd₀_mat]
  obtain ⟨u₁, hu₁, hR₁_sp⟩ := fs₁.2.2
  obtain ⟨u₂, hu₂, hR₂_sp⟩ := fs₂.2.2
  have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁
  have hu₂_ne : u₂ ≠ 0 := fun h ↦ by simp [h] at hu₂
  have hs₁_ne : (Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Rat.cast_pos.mpr (carayolSimilScaleVal_pos g₁))).ne') hu₁_ne
  have hs₂_ne : (Real.sqrt (carayolSimilScaleVal g₂) : ℂ) * u₂ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      (Rat.cast_pos.mpr (carayolSimilScaleVal_pos g₂))).ne') hu₂_ne
  let r₁ : GL (Fin 2) ℝ := fs₁.1
  let r₂ : GL (Fin 2) ℝ := fs₂.1
  have hR₁_eq : (carayolBetaRightMat f₁ τ₀).val =
      ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁) • r₁.val.map (algebraMap ℝ ℂ) := hR₁_sp
  have hR₂_eq : (carayolBetaRightMat f₂ τ₀).val =
      ((Real.sqrt (carayolSimilScaleVal g₂) : ℂ) * u₂) • r₂.val.map (algebraMap ℝ ℂ) := hR₂_sp
  have hR₁inv_sp : ((carayolBetaRightMat f₁ τ₀)⁻¹ : GL (Fin 2) ℂ).val =
      ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (r₁⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
    have hm : (carayolBetaRightMat f₁ τ₀).val *
        (((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ • (r₁⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) = 1 := by
      rw [hR₁_eq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul,
        ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    calc ((carayolBetaRightMat f₁ τ₀)⁻¹ : GL (Fin 2) ℂ).val
        = ((carayolBetaRightMat f₁ τ₀)⁻¹ : GL (Fin 2) ℂ).val *
            ((carayolBetaRightMat f₁ τ₀).val * (((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ •
              (r₁⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ))) := by rw [hm, mul_one]
      _ = _ := by rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  let gℝ : GL (Fin 2) ℝ := r₁⁻¹ * (D.toGL2Real τ₀ hsplit d₀)⁻¹ * r₂
  let lam : ℂ := ((Real.sqrt (carayolSimilScaleVal g₁) : ℂ) * u₁)⁻¹ *
    cmEmbAt F d τ₀ (e_cm⁻¹ : Eˣ).val * ((Real.sqrt (carayolSimilScaleVal g₂) : ℂ) * u₂)
  have hlam_ne : lam ≠ 0 :=
    mul_ne_zero (mul_ne_zero (inv_ne_zero hs₁_ne)
      ((map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr (e_cm⁻¹).ne_zero)) hs₂_ne
  have hgℝ_det : 0 < gℝ.det.val := by
    simp only [gℝ, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    exact mul_pos (mul_pos (inv_pos.mpr fs₁.2.1)
      (inv_pos.mpr (carayol_toGL2Real_det_pos D τ₀ hsplit hd₀_pos))) fs₂.2.1
  refine ⟨lam, gℝ, hlam_ne, hgℝ_det, ?_, fun z₁ ↦ ?_⟩
  · change ((carayolBetaRightMat f₁ τ₀)⁻¹ : GL (Fin 2) ℂ).val *
      carayolRealEmb F d e₀ (γ.1⁻¹ : (carayolAlg D E)ˣ).val τ₀ * (carayolBetaRightMat f₂ τ₀).val = _
    have hre : carayolRealEmb F d e₀ (γ.1⁻¹ : (carayolAlg D E)ˣ).val τ₀ =
        splitQuatToMat F d e₀ (γ.1⁻¹ : (carayolAlg D E)ˣ).val := by
      dsimp [carayolRealEmb]; rw [ite_eq_left rfl]
    rw [hre, hR₁inv_sp, hsplit_γinv, hR₂_eq]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, gℝ, Units.val_mul, Matrix.map_mul, mul_assoc]
    congr 1; ring
  · have hact : carayolSimilActUHP τ₀ hsplit γ z₁ = D.toGL2Real τ₀ hsplit d₀ • z₁ :=
      carayolSimilActUHP_eq τ₀ hsplit γ hγ_eq z₁
    have hgℝ_inv : gℝ⁻¹ = (r₂⁻¹ * D.toGL2Real τ₀ hsplit d₀) * r₁ := by
      simp only [gℝ, _root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [hact, hgℝ_inv, mul_smul (r₂⁻¹ * D.toGL2Real τ₀ hsplit d₀) r₁]
    change (r₂⁻¹ * D.toGL2Real τ₀ hsplit d₀) • (r₁ • (r₁⁻¹ • z₁)) =
      r₂⁻¹ • (D.toGL2Real τ₀ hsplit d₀ • z₁)
    rw [← mul_smul r₁, mul_inv_cancel, one_smul, mul_smul]

end ScaleAndConj

section ExplicitTorusIso

/-- Explicit functorial `ℂ`-linear isomorphism `Φ_{g₁, g₂, γ} : V_ℂ ≃L[ℂ] V_ℂ` taking
`w₁ = carayolCanonZ g₁ z₁` to `w₂ = carayolCanonZ g₂ (γ • z₁)` via right multiplication by
`carayolTorusIsoMat hindef d g₁ g₂ γ`. -/
def carayolSimilTorusIso {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane) :
    carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F := by
  classical
  let e₀ := Classical.choice hsplit
  let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
  let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁)
  let Γ := carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ
  let Γinv := carayolTorusIsoMat hindef d (e₀ := e₀) g₂ g₁ γ⁻¹
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htz := carayolTangentMap_intertwines τ₀ sgn hsgn w₁
  have htz' := carayolTangentMap_intertwines τ₀ sgn hsgn w₂
  have hΓ_mul (τ : InfinitePlace F) : Γ τ * Γinv τ = 1 := by
    dsimp [Γ, Γinv, carayolTorusIsoMat]; simp only [mul_assoc]
    rw [← mul_assoc ((carayolBetaRightMat _ τ).val), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, ← mul_assoc (carayolRealEmb _ _ _ _ τ), ← carayolRealEmb_mul hindef d]
    have h1 : (γ.1⁻¹ : (carayolAlg D _ )ˣ).val * ((γ⁻¹ : carayolSimilRatPos D d).1⁻¹).val = 1 := by
      change (γ.1⁻¹ : _).val * (γ.1⁻¹⁻¹ : _).val = 1
      rw [inv_inv, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [show (γ.1⁻¹ : (carayolAlg D _ )ˣ).val * (γ.1⁻¹⁻¹ : (carayolAlg D _ )ˣ).val = 1 from h1,
      carayolRealEmb_one hindef d, one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hΓ_inv_mul (τ : InfinitePlace F) : Γinv τ * Γ τ = 1 := by
    dsimp [Γ, Γinv, carayolTorusIsoMat]; simp only [mul_assoc]
    rw [← mul_assoc ((carayolBetaRightMat _ τ).val), ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, ← mul_assoc (carayolRealEmb _ _ _ _ τ), ← carayolRealEmb_mul hindef d]
    have h1 : ((γ⁻¹ : carayolSimilRatPos D d).1⁻¹).val * (γ.1⁻¹ : (carayolAlg D _ )ˣ).val = 1 := by
      change (γ.1⁻¹⁻¹ : _).val * (γ.1⁻¹ : _).val = 1
      rw [inv_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [show (γ.1⁻¹⁻¹ : (carayolAlg D _ )ˣ).val * (γ.1⁻¹ : (carayolAlg D _ )ˣ).val = 1 from h1,
      carayolRealEmb_one hindef d, one_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  let toFun : carayolTangentSpace F → carayolTangentSpace F := fun v τ i j ↦
    carayolTangentMap τ₀ sgn w₂
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
  let invFun : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn w₁
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ') τ i j
  have hJ_conj (X : carayolComplexMatrix F) :
      (fun τ' ↦ (carayolJ τ₀ sgn w₁ X) τ' * Γ τ') = carayolJ τ₀ sgn w₂ (fun τ' ↦ X τ' * Γ τ') := by
    obtain ⟨lam, gℝ, -, hdet_pos, hΓ₀, hgℝ_w⟩ := carayolTorusIsoMat_at_tau0 hindef hsplit d g₁ g₂ γ
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ
      have hconj : gℝ.val * uhpComplexMatrix w₂ = uhpComplexMatrix w₁ * gℝ.val := by
        have hw : gℝ • w₂ = w₁ := by dsimp [w₁, w₂]; rw [← hgℝ_w z₁, smul_inv_smul]
        simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hw] using
          congrArg (· * gℝ.val) (uhpComplexMatrix_conj_eq gℝ hdet_pos w₂)
      have hconjC : Γ τ * (uhpComplexMatrix w₂).map (algebraMap ℝ ℂ) =
          (uhpComplexMatrix w₁).map (algebraMap ℝ ℂ) * Γ τ := by
        dsimp only [Γ]
        rw [hΓ₀, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm,
        smul_mul_assoc, mul_assoc, hconjC]
    · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]
  have hinv_eq {X : carayolComplexMatrix F} {w : carayolTangentSpace F}
      (h : carayolTangentMap τ₀ sgn w₁ X = fun τ'' ↦ Matrix.of (w τ'')) :
      carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (w τ'')) = X := by rw [← h, htz.1]
  have hadd (v₁ v₂ : carayolTangentSpace F) : toFun (v₁ + v₂) = toFun v₁ + toFun v₂ := by
    let Rv₁ := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₁ τ''))
    let Rv₂ := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₂ τ''))
    have hi := hinv_eq (by rw [htz.2.2.1, htz.2.1, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn w₁ (Rv₁ + Rv₂) = fun τ'' ↦ Matrix.of ((v₁ + v₂) τ''))
    have hm : (fun τ' ↦ (Rv₁ + Rv₂) τ' * Γ τ') = (fun τ' ↦ Rv₁ τ' * Γ τ') + (fun τ' ↦ Rv₂ τ' * Γ τ') := by
      funext τ'; simp [add_mul]
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.1]; rfl
  have hsmul_real (r₀ : ℝ) (v : carayolTangentSpace F) : toFun (r₀ • v) = r₀ • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.1, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn w₁ (r₀ • Rv) = fun τ'' ↦ Matrix.of ((r₀ • v) τ''))
    have hm : (fun τ' ↦ (r₀ • Rv) τ' * Γ τ') = r₀ • (fun τ' ↦ Rv τ' * Γ τ') := by funext τ'; simp
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.2.1]; rfl
  have hsmul_I (v : carayolTangentSpace F) : toFun (Complex.I • v) = Complex.I • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.2, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn w₁ (carayolJ τ₀ sgn w₁ Rv) = fun τ'' ↦ Matrix.of ((Complex.I • v) τ''))
    ext τ i j; simp only [toFun, hi, hJ_conj, htz'.2.2.2.2]; rfl
  have hsmul_C (c : ℂ) (v : carayolTangentSpace F) : toFun (c • v) = c • toFun v := by
    have hdec (x : carayolTangentSpace F) : c • x = c.re • x + c.im • (Complex.I • x) := by
      ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination (congrArg (· * x τ i j) (Complex.re_add_im c)).symm
    rw [hdec v, hadd, hsmul_real, hsmul_real, hsmul_I, ← hdec (toFun v)]
  let ΦLin : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := toFun, invFun := invFun, map_add' := hadd, map_smul' := hsmul_C
      left_inv v := by
        ext τ i j
        have hi : carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (toFun v τ'')) =
            fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ' := htz'.1 _
        simp only [invFun, hi, mul_assoc, hΓ_mul, mul_one]
        exact congrFun (congrFun (congrFun (htz.2.1 _) τ) i) j
      right_inv w := by
        ext τ i j
        have hi : carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (invFun w τ'')) =
            fun τ' ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ' := htz.1 _
        simp only [toFun, hi, mul_assoc, hΓ_inv_mul, mul_one]
        exact congrFun (congrFun (congrFun (htz'.2.1 _) τ) i) j }
  exact { toLinearEquiv := ΦLin
          continuous_toFun := ΦLin.toLinearMap.continuous_of_finiteDimensional
          continuous_invFun := ΦLin.symm.toLinearMap.continuous_of_finiteDimensional }

theorem carayolSimilTorusIso_betaPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (y : carayolAlg D (cmCompositum F d)) :
    let e₀ := Classical.choice hsplit
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁
      (carayolBetaPeriodMap f₁ (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) y) =
      carayolBetaPeriodMap f₂ (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁))
        (y * (γ.1⁻¹ : (carayolAlg D (cmCompositum F d))ˣ).val) := by
  intro e₀ f₁ f₂
  let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) w₁
  have hinv : carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) =
      fun τ' ↦ carayolRealEmb F d e₀ y τ' * (carayolBetaRightMat f₁ τ').val := htz.1 _
  have hmul (τ' : InfinitePlace F) :
      (carayolRealEmb F d e₀ y τ' * (carayolBetaRightMat f₁ τ').val) *
        carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ' =
      carayolRealEmb F d e₀ (y * (γ.1⁻¹ : _).val) τ' * (carayolBetaRightMat f₂ τ').val := by
    dsimp [carayolTorusIsoMat]; simp only [mul_assoc]
    rw [← mul_assoc (carayolBetaRightMat f₁ τ').val, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, ← mul_assoc, ← carayolRealEmb_mul hindef d]
  ext τ i j
  change carayolTangentMap τ₀ sgn _ (fun τ' ↦
    carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) τ' *
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ') τ i j = _
  simp only [hinv, hmul]; rfl

theorem carayolSimilTorusIso_quat {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (q₀ : carayolAlg D (cmCompositum F d)) (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hsplit
    carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁
      (carayolQuatActionFun d e₀ (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) q₀ u) =
      carayolQuatActionFun d e₀ (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁))
        q₀ (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u) := by
  intro e₀
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
  have htz' := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl)
    (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁))
  ext τ i j
  change carayolTangentMap τ₀ sgn _ (fun τ' ↦
    carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolQuatActionFun d e₀ _ q₀ u τ'')) τ' *
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ') τ i j =
    carayolTangentMap τ₀ sgn _ (fun τ' ↦ carayolRealEmb F d e₀ q₀ τ' *
      carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u τ'')) τ') τ i j
  have h1 : carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolQuatActionFun d e₀ _ q₀ u τ'')) =
      fun τ' ↦ carayolRealEmb F d e₀ q₀ τ' * carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (u τ'')) τ' := htz.1 _
  have h2 : carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u τ'')) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (u τ'')) τ' *
        carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ' := htz'.1 _
  rw [h1, h2]; simp only [mul_assoc]

theorem carayolSimilTorusIso_cm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hsplit
    carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁
      (carayolCMActionFun τ₀ (fun _ ↦ -1) d (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁) c u) =
      carayolCMActionFun τ₀ (fun _ ↦ -1) d
        (carayolCanonZ hindef d (e₀ := e₀) g₂ (carayolSimilActUHP τ₀ hsplit γ z₁)) c
        (carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁ u) := by
  intro e₀
  rw [← carayolQuatActionFun_cmScalar d e₀ _ c u, ← carayolQuatActionFun_cmScalar d e₀ _ c]
  exact carayolSimilTorusIso_quat hindef hsplit d g₁ g₂ γ z₁ _ u

end ExplicitTorusIso

end Lib.HilbertGalois.Carayol
