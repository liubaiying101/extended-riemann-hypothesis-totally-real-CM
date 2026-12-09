module

public import Lib.HilbertGalois.Carayol.CarayolSimilTorusIso
import Lib.HilbertGalois.Carayol.CarayolSimilCurveConverseAux
import Lib.Shimura.Uniformisation.HolomorphicFamilies
import Mathlib.Tactic.Lemma

/-!
# Canonical Frame Normalization `carayolCanonTorusIso`

Constructs `carayolRightMatCLE`, `carayolCanonTorusIso`, `carayolCanonRightMul`,
`carayolCanonPeriodMap`, and `carayolCanonPeriodLattice`, stripping off
`carayolBetaRightMat (fOf g)` so that `K_Y` acts trivially on marked vectors and
`γ ∈ G'(ℚ)⁺` acts by exact right multiplication `carayolRealEmb γ⁻¹`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion Classical

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section CanonTorusIso

/-- Generic `ℂ`-linear equivalence `carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F` induced by
right multiplication `X ↦ X * Γ` on `carayolComplexMatrix F` intertwining `(z₁, z₂)`. -/
def carayolRightMatCLE {τ₀ : InfinitePlace F} {z₁ z₂ : UpperHalfPlane}
    (Γ Γinv : carayolComplexMatrix F)
    (hΓ_mul : ∀ τ, Γ τ * Γinv τ = 1) (hΓ_inv_mul : ∀ τ, Γinv τ * Γ τ = 1)
    (hτ₀ : ∃ (lam : ℂ) (gℝ : GL (Fin 2) ℝ), 0 < gℝ.det.val ∧
      Γ τ₀ = lam • gℝ.val.map (algebraMap ℝ ℂ) ∧ gℝ • z₂ = z₁) :
    carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F := by
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z₁
  have htz' := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z₂
  let toFun : carayolTangentSpace F → carayolTangentSpace F := fun v τ i j ↦
    carayolTangentMap τ₀ sgn z₂
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
  let invFun : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn z₁
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn z₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ') τ i j
  have hJ_conj (X : carayolComplexMatrix F) :
      (fun τ ↦ (carayolJ τ₀ sgn z₁ X) τ * Γ τ) = carayolJ τ₀ sgn z₂ (fun τ ↦ X τ * Γ τ) := by
    obtain ⟨lam, gℝ, hdet_pos, hΓ₀, hgℝ⟩ := hτ₀
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ
      have hconj : gℝ.val * uhpComplexMatrix z₂ = uhpComplexMatrix z₁ * gℝ.val := by
        simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, hgℝ] using
          congrArg (· * gℝ.val) (uhpComplexMatrix_conj_eq gℝ hdet_pos z₂)
      have hconjC : Γ τ * (uhpComplexMatrix z₂).map (algebraMap ℝ ℂ) =
          (uhpComplexMatrix z₁).map (algebraMap ℝ ℂ) * Γ τ := by
        rw [hΓ₀, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm,
        smul_mul_assoc, mul_assoc, hconjC]
    · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]
  have hinv_eq {X : carayolComplexMatrix F} {w : carayolTangentSpace F}
      (h : carayolTangentMap τ₀ sgn z₁ X = fun τ'' ↦ Matrix.of (w τ'')) :
      carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (w τ'')) = X := by rw [← h, htz.1]
  have hadd (v₁ v₂ : carayolTangentSpace F) : toFun (v₁ + v₂) = toFun v₁ + toFun v₂ := by
    let Rv₁ := carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v₁ τ''))
    let Rv₂ := carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v₂ τ''))
    have hi := hinv_eq (by rw [htz.2.2.1, htz.2.1, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn z₁ (Rv₁ + Rv₂) = fun τ'' ↦ Matrix.of ((v₁ + v₂) τ''))
    have hm : (fun τ' ↦ (Rv₁ + Rv₂) τ' * Γ τ') = (fun τ' ↦ Rv₁ τ' * Γ τ') + (fun τ' ↦ Rv₂ τ' * Γ τ') := by
      funext τ'; simp [add_mul]
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.1]; rfl
  have hsmul_real (r₀ : ℝ) (v : carayolTangentSpace F) : toFun (r₀ • v) = r₀ • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.1, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn z₁ (r₀ • Rv) = fun τ'' ↦ Matrix.of ((r₀ • v) τ''))
    have hm : (fun τ' ↦ (r₀ • Rv) τ' * Γ τ') = r₀ • (fun τ' ↦ Rv τ' * Γ τ') := by funext τ'; simp
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.2.1]; rfl
  have hsmul_I (v : carayolTangentSpace F) : toFun (Complex.I • v) = Complex.I • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.2, htz.2.1]; rfl :
      carayolTangentMap τ₀ sgn z₁ (carayolJ τ₀ sgn z₁ Rv) = fun τ'' ↦ Matrix.of ((Complex.I • v) τ''))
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
        have hi : carayolTangentInvMap τ₀ sgn z₂ (fun τ'' ↦ Matrix.of (toFun v τ'')) =
            fun τ' ↦ carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ' := htz'.1 _
        simp only [invFun, hi, mul_assoc, hΓ_mul, mul_one]
        exact congrFun (congrFun (congrFun (htz.2.1 _) τ) i) j
      right_inv w := by
        ext τ i j
        have hi : carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (invFun w τ'')) =
            fun τ' ↦ carayolTangentInvMap τ₀ sgn z₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ' := htz.1 _
        simp only [toFun, hi, mul_assoc, hΓ_inv_mul, mul_one]
        exact congrFun (congrFun (congrFun (htz'.2.1 _) τ) i) j }
  exact { toLinearEquiv := ΦLin
          continuous_toFun := ΦLin.toLinearMap.continuous_of_finiteDimensional
          continuous_invFun := ΦLin.symm.toLinearMap.continuous_of_finiteDimensional }

/-- Canonical frame normalization `Ψ_{g, z} : V_ℂ(z) ≃L[ℂ] V_ℂ(carayolCanonZ g z)` given by right
multiplication by `carayolBetaRightMat (fOf g)`. -/
def carayolCanonTorusIso {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g : carayolSimilAdelic D d) (z : UpperHalfPlane) :
    carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F :=
  let e₀ := Classical.choice hsplit
  let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  let fs := carayolFrameShift hindef d (e₀ := e₀) g
  carayolRightMatCLE (τ₀ := τ₀) (z₁ := z) (z₂ := carayolCanonZ hindef d (e₀ := e₀) g z)
    (fun τ ↦ (carayolBetaRightMat f τ).val)
    (fun τ ↦ ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val)
    (fun τ ↦ by rw [← Units.val_mul, mul_inv_cancel, Units.val_one])
    (fun τ ↦ by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
    (by
      obtain ⟨u, -, hu_eq⟩ := fs.2.2
      exact ⟨(Real.sqrt (carayolSimilScaleVal g) : ℂ) * u, fs.1, fs.2.1, hu_eq,
        by simp [carayolCanonZ, fs]⟩)

/-- Canonical right multiplication by `γ⁻¹` from `V_ℂ(z)` to `V_ℂ(γ • z)`. -/
def carayolCanonRightMul {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (γ : carayolSimilRatPos D d) (z : UpperHalfPlane) :
    carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F :=
  let e₀ := Classical.choice hsplit
  carayolRightMatCLE (τ₀ := τ₀) (z₁ := z) (z₂ := carayolSimilActUHP τ₀ hsplit γ z)
    (fun τ ↦ carayolRealEmb F d e₀ (γ.1⁻¹ : _).val τ)
    (fun τ ↦ carayolRealEmb F d e₀ γ.1.val τ)
    (fun τ ↦ by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      carayolRealEmb_one hindef d])
    (fun τ ↦ by rw [← carayolRealEmb_mul hindef d, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      carayolRealEmb_one hindef d])
    (by
      obtain ⟨d₀, e_cm, hd₀_pos, hγ_eq⟩ := carayolSimilRatPos_hilbert90 γ.2
      let E := cmCompositum F d
      have hγinv_eq : (γ.1⁻¹ : (carayolAlg D E)ˣ).val =
          (e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val := by
        have h1 : ((e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val = 1 := by
          rw [hγ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel,
            Units.val_one, one_smul, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
        calc (γ.1⁻¹ : _).val = (((e_cm⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val) *
              (γ.1⁻¹ : _).val := by rw [h1, one_mul]
          _ = _ := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      let g₀ : GL (Fin 2) ℝ := D.toGL2Real τ₀ hsplit d₀
      have hg₀_pos : 0 < g₀.det.val := carayol_toGL2Real_det_pos D τ₀ hsplit hd₀_pos
      have hg₀_inv_pos : 0 < (g₀⁻¹ : GL (Fin 2) ℝ).det.val := by
        simpa [map_inv] using inv_pos.mpr hg₀_pos
      have hd₀_mat : splitQuatToMat F d e₀ (quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) =
          (g₀⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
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
        rw [← map_inv (D.toGL2Real τ₀ hsplit)]; simpa [g₀, QuatAlg.toGL2Real, e₀] using hmap (d₀⁻¹ : D.Carrierˣ).val
      have hsc (c : E) (x : carayolAlg D E) :
          splitQuatToMat F d e₀ (c • x) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ x := by
        ext i j; simp [splitQuatToMat, smul_eq_mul]; ring
      refine ⟨cmEmbAt F d τ₀ (e_cm⁻¹ : Eˣ).val, g₀⁻¹, hg₀_inv_pos, ?_, ?_⟩
      · simp only [carayolRealEmb, ↓reduceIte, hγinv_eq, hsc, hd₀_mat]
      · rw [carayolSimilActUHP_eq τ₀ hsplit γ hγ_eq z, inv_smul_smul])

theorem carayolSimilTorusIso_comp_canonTorusIso {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g₁ g₂ : carayolSimilAdelic D d) (γ : carayolSimilRatPos D d) (z₁ : UpperHalfPlane)
    (u : carayolTangentSpace F) :
    carayolSimilTorusIso hindef hsplit d g₁ g₂ γ z₁
      (carayolCanonTorusIso hindef hsplit d g₁ z₁ u) =
      carayolCanonTorusIso hindef hsplit d g₂ (carayolSimilActUHP τ₀ hsplit γ z₁)
        (carayolCanonRightMul hindef hsplit d γ z₁ u) := by
  let e₀ := Classical.choice hsplit
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz₁ := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl)
    (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
  have htz₂ := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl)
    (carayolSimilActUHP τ₀ hsplit γ z₁)
  have hinvL : carayolTangentInvMap τ₀ sgn (carayolCanonZ hindef d (e₀ := e₀) g₁ z₁)
      (fun τ'' ↦ Matrix.of (carayolCanonTorusIso hindef hsplit d g₁ z₁ u τ'')) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (u τ'')) τ' *
        (carayolBetaRightMat (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁) τ').val :=
    htz₁.1 _
  have hinvR : carayolTangentInvMap τ₀ sgn (carayolSimilActUHP τ₀ hsplit γ z₁)
      (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hsplit d γ z₁ u τ'')) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn z₁ (fun τ'' ↦ Matrix.of (u τ'')) τ' *
        carayolRealEmb F d e₀ (γ.1⁻¹ : _).val τ' :=
    htz₂.1 _
  ext τ i j
  change carayolTangentMap τ₀ sgn _ (fun τ' ↦
    carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolCanonTorusIso hindef hsplit d g₁ z₁ u τ'')) τ' *
      carayolTorusIsoMat hindef d (e₀ := e₀) g₁ g₂ γ τ') τ i j =
    carayolTangentMap τ₀ sgn _ (fun τ' ↦
      carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolCanonRightMul hindef hsplit d γ z₁ u τ'')) τ' *
        (carayolBetaRightMat (carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂) τ').val) τ i j
  rw [hinvL, hinvR]
  congr 3; funext τ'
  dsimp [carayolTorusIsoMat]; simp only [mul_assoc]
  rw [← mul_assoc (carayolBetaRightMat _ τ').val, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

lemma carayolCanonRightMul_one {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (z : UpperHalfPlane) (u : carayolTangentSpace F) :
    carayolCanonRightMul hindef hsplit d 1 z u = u := by
  let e₀ := Classical.choice hsplit
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  have hact1 : carayolSimilActUHP τ₀ hsplit (1 : carayolSimilRatPos D d) z = z :=
    carayolSimilActUHP_one τ₀ hsplit d z
  ext τ i j
  change carayolTangentMap τ₀ sgn (carayolSimilActUHP τ₀ hsplit 1 z)
    (fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ' *
      carayolRealEmb F d e₀ ((1 : carayolSimilRatPos D d).1⁻¹ : _).val τ') τ i j = u τ i j
  rw [hact1]
  have h1 (τ' : InfinitePlace F) : carayolRealEmb F d e₀ ((1 : carayolSimilRatPos D d).1⁻¹ : _).val τ' = 1 := by
    simpa using carayolRealEmb_one hindef d (e₀ := e₀) τ'
  simp only [h1, mul_one]
  exact congrFun (congrFun (congrFun (htz.2.1 _) τ) i) j

theorem carayolCanonTorusIso_cm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [Fact (d % 4 = 3)] [IsCMField (cmCompositum F d)]
    (g : carayolSimilAdelic D d) (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d))
    (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hsplit
    carayolCanonTorusIso hindef hsplit d g z (carayolCMActionFun τ₀ (fun _ ↦ -1) d z c u) =
      carayolCMActionFun τ₀ (fun _ ↦ -1) d (carayolCanonZ hindef d (e₀ := e₀) g z) c
        (carayolCanonTorusIso hindef hsplit d g z u) := by
  intro e₀
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have htz := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl) z
  have htz' := carayolTangentMap_intertwines τ₀ sgn (fun _ ↦ Or.inr rfl)
    (carayolCanonZ hindef d (e₀ := e₀) g z)
  ext τ i j
  change carayolTangentMap τ₀ sgn _ (fun τ' ↦
    carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (carayolCMActionFun τ₀ sgn d z c u τ'')) τ' *
      (carayolBetaRightMat _ τ').val) τ i j =
    carayolTangentMap τ₀ sgn _ (fun τ' ↦ cmEmbAt F d τ' (c : cmCompositum F d) •
      carayolTangentInvMap τ₀ sgn _ (fun τ'' ↦ Matrix.of (carayolCanonTorusIso hindef hsplit d g z u τ'')) τ') τ i j
  have h1 : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (carayolCMActionFun τ₀ sgn d z c u τ'')) =
      fun τ' ↦ cmEmbAt F d τ' (c : cmCompositum F d) • carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ' :=
    htz.1 _
  have h2 : carayolTangentInvMap τ₀ sgn (carayolCanonZ hindef d (e₀ := e₀) g z)
      (fun τ'' ↦ Matrix.of (carayolCanonTorusIso hindef hsplit d g z u τ'')) =
      fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')) τ' *
        (carayolBetaRightMat _ τ').val := htz'.1 _
  rw [h1, h2]; simp only [smul_mul_assoc]

/-- Canonical period map `y ↦ carayolTangentMap z (carayolRealEmb y)` (independent of `R_g`). -/
def carayolCanonPeriodMap {D : QuatAlg F} {τ₀ : InfinitePlace F} (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (z : UpperHalfPlane)
    (y : carayolAlg D (cmCompositum F d)) : carayolTangentSpace F :=
  fun τ i j ↦ carayolTangentMap τ₀ (fun _ ↦ -1) z (carayolRealEmb F d e₀ y) τ i j

/-- Canonical period lattice `Λ^{can}_{g, z} = carayolCanonPeriodMap z '' (ℳ * x_g⁻¹)`. -/
def carayolCanonPeriodLattice {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (g : carayolSimilAdelic D d) (z : UpperHalfPlane) :
    Submodule ℤ (carayolTangentSpace F) :=
  let e₀ := Classical.choice hindef.1
  let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
  Submodule.span ℤ (carayolCanonPeriodMap d e₀ z '' (carayolSelfDualFrameLat 𝒪 d α Q b f.x : Set _))

theorem carayolCanonTorusIso_mem_lattice {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [IsCMField (cmCompositum F d)] (α : (carayolAlg D (cmCompositum F d))ˣ)
    (Q : Finset ℕ) (b : ℕ → ℤ) (g : carayolSimilAdelic D d) (z : UpperHalfPlane)
    (u : carayolTangentSpace F) :
    let e₀ := Classical.choice hindef.1
    let f := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g
    carayolCanonTorusIso hindef hindef.1 d g z u ∈
        carayolBetaPeriodLattice 𝒪 d α Q b f (carayolCanonZ hindef d (e₀ := e₀) g z) ↔
      u ∈ carayolCanonPeriodLattice hindef 𝒪 d α Q b g z := by
  intro e₀ f
  let Ψ := (carayolCanonTorusIso hindef hindef.1 d g z).toLinearEquiv.restrictScalars ℤ
  have hmap (y : carayolAlg D (cmCompositum F d)) :
      Ψ (carayolCanonPeriodMap d e₀ z y) =
        carayolBetaPeriodMap f (carayolCanonZ hindef d (e₀ := e₀) g z) y := by
    have htz := carayolTangentMap_intertwines τ₀ (fun _ ↦ -1) (fun _ ↦ Or.inr rfl) z
    have hinv : carayolTangentInvMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ Matrix.of (carayolCanonPeriodMap d e₀ z y τ'')) = carayolRealEmb F d e₀ y := htz.1 _
    ext τ i j
    change carayolTangentMap τ₀ (fun _ ↦ -1) _
      (fun τ' ↦ carayolTangentInvMap τ₀ (fun _ ↦ -1) z
        (fun τ'' ↦ Matrix.of (carayolCanonPeriodMap d e₀ z y τ'')) τ' *
        (carayolBetaRightMat f τ').val) τ i j = _
    rw [hinv]; rfl
  have hlat : carayolBetaPeriodLattice 𝒪 d α Q b f (carayolCanonZ hindef d (e₀ := e₀) g z) =
      Submodule.map Ψ.toLinearMap (carayolCanonPeriodLattice hindef 𝒪 d α Q b g z) := by
    rw [carayolBetaPeriodLattice, carayolCanonPeriodLattice, Submodule.map_span, ← Set.image_comp]
    congr 1; ext v
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ Iff.of_eq (congrArg (· = v) (hmap x)).symm
  rw [hlat]
  exact ⟨fun ⟨v, hv, heq⟩ ↦ Ψ.injective heq ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩

end CanonTorusIso

end Lib.HilbertGalois.Carayol
