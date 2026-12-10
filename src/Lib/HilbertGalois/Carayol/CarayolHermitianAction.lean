module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
public import Lib.Shimura.GoodReduction.GaussSums
import Mathlib.Tactic.Lemma

/-!
# `New.ThetaTori.IsHermitianAction` on `4g`-dim Carayol complex tori

Proves `exists_carayol_hermitianAction`, constructing `New.ThetaTori.IsHermitianAction` for
`(carayolPeriodLattice 𝒪 d e₀ sgn z g, B_z, F_z, carayolHalfInt F d)`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section HermitianAction

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolTangentInvMap_linear_and_J (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1) (z : UpperHalfPlane) :
    (∀ X Y, carayolTangentInvMap τ₀ sgn z (X + Y) =
      carayolTangentInvMap τ₀ sgn z X + carayolTangentInvMap τ₀ sgn z Y) ∧
    (∀ (r : ℝ) X, carayolTangentInvMap τ₀ sgn z (r • X) =
      r • carayolTangentInvMap τ₀ sgn z X) ∧
    (∀ X, carayolTangentInvMap τ₀ sgn z (Complex.I • X) =
      carayolJ τ₀ sgn z (carayolTangentInvMap τ₀ sgn z X)) := by
  have h := carayolTangentMap_intertwines τ₀ sgn hsgn z
  refine ⟨fun X Y ↦ ?_, fun r X ↦ ?_, fun X ↦ ?_⟩
  · rw [← h.1 (carayolTangentInvMap τ₀ sgn z X + carayolTangentInvMap τ₀ sgn z Y),
      h.2.2.1, h.2.1, h.2.1]
  · rw [← h.1 (r • carayolTangentInvMap τ₀ sgn z X), h.2.2.2.1, h.2.1]
  · rw [← h.1 (carayolJ τ₀ sgn z (carayolTangentInvMap τ₀ sgn z X)), h.2.2.2.2, h.2.1]

private lemma carayolArchRiemann_neg_right {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (X Y : carayolComplexMatrix F) :
    carayolArchRiemann d e₀ α X (-Y) = -carayolArchRiemann d e₀ α X Y := by
  simp only [carayolArchRiemann, Pi.neg_apply, conjTranspose_neg, mul_neg, neg_mul,
    Matrix.trace_neg, Complex.neg_re, Finset.sum_neg_distrib]
  ring

private lemma carayolArchRiemann_J_symm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ α).PosDef)
    (z : UpperHalfPlane) (X Y : carayolComplexMatrix F) :
    carayolArchRiemann d e₀ α Y (carayolJ τ₀ sgn z X) =
      carayolArchRiemann d e₀ α X (carayolJ τ₀ sgn z Y) := by
  have hArch := carayolArchRiemann_pos_and_J_inv d e₀ α sgn hsgn h0 hram z
  calc carayolArchRiemann d e₀ α Y (carayolJ τ₀ sgn z X)
      = carayolArchRiemann d e₀ α (carayolJ τ₀ sgn z Y)
          (carayolJ τ₀ sgn z (carayolJ τ₀ sgn z X)) := (hArch.2.1 _ _).symm
    _ = carayolArchRiemann d e₀ α (carayolJ τ₀ sgn z Y) (-X) := by
          rw [(carayolJ_sq_and_left_mul τ₀ sgn hsgn z X 0).1]
    _ = -carayolArchRiemann d e₀ α (carayolJ τ₀ sgn z Y) X := carayolArchRiemann_neg_right _ _ _ _ _
    _ = carayolArchRiemann d e₀ α X (carayolJ τ₀ sgn z Y) := by rw [hArch.1, neg_neg]

private lemma carayolArchRiemann_bilinear {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ α).PosDef)
    (z : UpperHalfPlane) :
    (∀ X Y Z, carayolArchRiemann d e₀ α (X + Y) Z =
      carayolArchRiemann d e₀ α X Z + carayolArchRiemann d e₀ α Y Z) ∧
    (∀ (r : ℝ) X Y, carayolArchRiemann d e₀ α (r • X) Y = r * carayolArchRiemann d e₀ α X Y) ∧
    (∀ X Y Z, carayolArchRiemann d e₀ α X (Y + Z) =
      carayolArchRiemann d e₀ α X Y + carayolArchRiemann d e₀ α X Z) ∧
    (∀ (r : ℝ) X Y, carayolArchRiemann d e₀ α X (r • Y) = r * carayolArchRiemann d e₀ α X Y) := by
  have halt := (carayolArchRiemann_pos_and_J_inv d e₀ α sgn hsgn h0 hram z).1
  have haddL : ∀ X Y Z, carayolArchRiemann d e₀ α (X + Y) Z =
      carayolArchRiemann d e₀ α X Z + carayolArchRiemann d e₀ α Y Z := fun X Y Z ↦ by
    simp only [carayolArchRiemann, Pi.add_apply, add_mul, Matrix.trace_add, mul_add,
      Complex.add_re, Finset.sum_add_distrib]
    ring
  have hsmulL : ∀ (r : ℝ) X Y, carayolArchRiemann d e₀ α (r • X) Y =
      r * carayolArchRiemann d e₀ α X Y := fun r X Y ↦ by
    have hsmul (M : Matrix (Fin 2) (Fin 2) ℂ) : r • M = (r : ℂ) • M := by
      ext i j; simp [Complex.real_smul]
    simp only [carayolArchRiemann, Pi.smul_apply, hsmul, smul_mul_assoc, Matrix.trace_smul,
      smul_eq_mul, mul_left_comm (Complex.I * (Real.sqrt d : ℂ)) (r : ℂ), Complex.re_ofReal_mul,
      ← Finset.mul_sum]
    ring
  refine ⟨haddL, hsmulL, fun X Y Z ↦ ?_, fun r X Y ↦ ?_⟩
  · rw [← neg_neg (carayolArchRiemann d e₀ α X (Y + Z)), ← halt, haddL, halt Y X, halt Z X]; ring
  · rw [← neg_neg (carayolArchRiemann d e₀ α X (r • Y)), ← halt, hsmulL, halt Y X]; ring

private def carayolHermitianForm {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ α)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ α).PosDef)
    (N₀ : ℕ) (z : UpperHalfPlane) (L : Submodule ℤ (carayolTangentSpace F)) :
    New.ThetaTori.LatticeForm L :=
  let hInv := carayolTangentInvMap_linear_and_J τ₀ sgn hsgn z
  let hBil := carayolArchRiemann_bilinear d e₀ α sgn hsgn h0 hram z
  let add_v (u v₁ v₂ : carayolTangentSpace F) :
      carayolHermitianPair d e₀ α sgn N₀ z u (v₁ + v₂) =
        carayolHermitianPair d e₀ α sgn N₀ z u v₁ +
        carayolHermitianPair d e₀ α sgn N₀ z u v₂ := by
    simp only [carayolHermitianPair]
    have hadd : (fun τ ↦ Matrix.of ((v₁ + v₂) τ)) =
        (fun τ ↦ Matrix.of (v₁ τ)) + (fun τ ↦ Matrix.of (v₂ τ)) := rfl
    rw [hadd, hInv.1, map_add, hBil.2.2.1, hBil.2.2.1]
    push_cast; ring
  let smul_real_v (u : carayolTangentSpace F) (r : ℝ) (v : carayolTangentSpace F) :
      carayolHermitianPair d e₀ α sgn N₀ z u (r • v) =
        (r : ℂ) * carayolHermitianPair d e₀ α sgn N₀ z u v := by
    simp only [carayolHermitianPair]
    have hr : (fun τ ↦ Matrix.of ((r • v) τ)) = r • (fun τ ↦ Matrix.of (v τ)) := rfl
    rw [hr, hInv.2.1, map_smul, hBil.2.2.2, hBil.2.2.2]
    push_cast; ring
  let pairV (u : carayolTangentSpace F) : carayolTangentSpace F →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := carayolHermitianPair d e₀ α sgn N₀ z u
        map_add' := add_v u
        map_smul' := fun c v ↦ by
          have hdecomp : c • v = c.re • v + c.im • (Complex.I • v) := by
            ext τ i j; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.real_smul]
            nth_rw 1 [← Complex.re_add_im c]; ring
          have hI : carayolHermitianPair d e₀ α sgn N₀ z u (Complex.I • v) =
              Complex.I * carayolHermitianPair d e₀ α sgn N₀ z u v := by
            simp only [carayolHermitianPair]
            have hIv : (fun τ ↦ Matrix.of ((Complex.I • v) τ)) =
                Complex.I • (fun τ ↦ Matrix.of (v τ)) := rfl
            rw [hIv, hInv.2.2, (carayolJ_sq_and_left_mul τ₀ sgn hsgn z _ 0).1,
              carayolArchRiemann_neg_right]
            apply Complex.ext <;> simp
          rw [hdecomp, add_v, smul_real_v, smul_real_v, hI, RingHom.id_apply, smul_eq_mul,
            ← mul_assoc (c.im : ℂ), ← add_mul, Complex.re_add_im] }
  LinearMap.toContinuousLinearMap
    { toFun := pairV
      map_add' := fun u₁ u₂ ↦ by
        ext v
        simp only [add_apply, LinearMap.coe_toContinuousLinearMap',
          LinearMap.coe_mk, AddHom.coe_mk, pairV, carayolHermitianPair]
        have hadd : (fun τ ↦ Matrix.of ((u₁ + u₂) τ)) =
            (fun τ ↦ Matrix.of (u₁ τ)) + (fun τ ↦ Matrix.of (u₂ τ)) := rfl
        rw [hadd, hInv.1, hBil.1, hBil.1]
        push_cast; ring
      map_smul' := fun r u ↦ by
        ext v
        have hru : (fun τ ↦ Matrix.of (r • u τ)) = r • (fun τ ↦ Matrix.of (u τ)) := rfl
        simp only [FunLike.coe_smul, Pi.smul_apply, RingHom.id_apply,
          LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          pairV, carayolHermitianPair]
        rw [hru, hInv.2.1, hBil.2.1, hBil.2.1, Complex.real_smul]
        push_cast; ring }

private def cmDiagWeight (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (d : ℕ) [Fact (d % 4 = 3)] (c : cmCompositum F d) (τ : InfinitePlace F) (j : Fin 2) : ℂ :=
  open scoped Classical in
  if τ = τ₀ then
    if j = 0 then (if 0 < sgn τ₀ then star (cmEmbAt F d τ₀ c) else cmEmbAt F d τ₀ c)
    else (if 0 < sgn τ₀ then cmEmbAt F d τ₀ c else star (cmEmbAt F d τ₀ c))
  else (if 0 < sgn τ then cmEmbAt F d τ c else star (cmEmbAt F d τ c))

private lemma carayolCMActionFun_eq_mul (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : 𝓞 (cmCompositum F d)) (u : carayolTangentSpace F)
    (τ : InfinitePlace F) (i j : Fin 2) :
    carayolCMActionFun τ₀ sgn d z c u τ i j =
      cmDiagWeight τ₀ sgn d (c : cmCompositum F d) τ j * u τ i j := by
  have hsig := carayolTangentMap_cm_signature τ₀ sgn d z (c : cmCompositum F d)
    (carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (u τ'')))
  have hinv := (carayolTangentMap_intertwines τ₀ sgn hsgn z).2.1 (fun τ'' ↦ Matrix.of (u τ''))
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    fin_cases j
    · simpa [carayolCMActionFun, cmDiagWeight, hinv] using hsig.1 i
    · simpa [carayolCMActionFun, cmDiagWeight, hinv] using hsig.2.1 i
  · simpa [carayolCMActionFun, cmDiagWeight, hτ, hinv] using hsig.2.2 τ hτ i j

private def carayolCMActionHom (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) :
    𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F) where
  toFun c :=
    LinearMap.toContinuousLinearMap
      { toFun := carayolCMActionFun τ₀ sgn d z c
        map_add' := fun u v ↦ by
          ext τ i j
          simp only [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z c, Pi.add_apply, mul_add]
        map_smul' := fun r u ↦ by
          ext τ i j
          simp only [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z c, Pi.smul_apply, smul_eq_mul,
            RingHom.id_apply]
          ring }
  map_one' := by
    ext u τ i j
    have hone : cmDiagWeight τ₀ sgn d ((1 : 𝓞 (cmCompositum F d)) : cmCompositum F d) τ j = 1 := by
      open scoped Classical in
      by_cases hτ : τ = τ₀ <;> fin_cases j <;> simp [cmDiagWeight, hτ]
    change carayolCMActionFun τ₀ sgn d z 1 u τ i j = u τ i j
    rw [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, hone, one_mul]
  map_mul' a b := by
    ext u τ i j
    have hmul : cmDiagWeight τ₀ sgn d ((a * b : 𝓞 (cmCompositum F d)) : cmCompositum F d) τ j =
        cmDiagWeight τ₀ sgn d (a : cmCompositum F d) τ j *
          cmDiagWeight τ₀ sgn d (b : cmCompositum F d) τ j := by
      open scoped Classical in
      by_cases hτ : τ = τ₀ <;> fin_cases j <;>
        simp [cmDiagWeight, hτ, map_mul, star_mul] <;> split_ifs <;> simp [mul_comm]
    change carayolCMActionFun τ₀ sgn d z (a * b) u τ i j =
      carayolCMActionFun τ₀ sgn d z a (carayolCMActionFun τ₀ sgn d z b u) τ i j
    rw [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, carayolCMActionFun_eq_mul τ₀ sgn hsgn d z,
      carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, hmul, mul_assoc]
  map_zero' := by
    ext u τ i j
    have hzero : cmDiagWeight τ₀ sgn d ((0 : 𝓞 (cmCompositum F d)) : cmCompositum F d) τ j = 0 := by
      open scoped Classical in
      by_cases hτ : τ = τ₀ <;> fin_cases j <;> simp [cmDiagWeight, hτ]
    change carayolCMActionFun τ₀ sgn d z 0 u τ i j = 0
    rw [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, hzero, zero_mul]
  map_add' a b := by
    ext u τ i j
    have hadd : cmDiagWeight τ₀ sgn d ((a + b : 𝓞 (cmCompositum F d)) : cmCompositum F d) τ j =
        cmDiagWeight τ₀ sgn d (a : cmCompositum F d) τ j +
          cmDiagWeight τ₀ sgn d (b : cmCompositum F d) τ j := by
      open scoped Classical in
      by_cases hτ : τ = τ₀ <;> fin_cases j <;>
        simp [cmDiagWeight, hτ, map_add, star_add] <;> split_ifs <;> simp
    change carayolCMActionFun τ₀ sgn d z (a + b) u τ i j =
      carayolCMActionFun τ₀ sgn d z a u τ i j + carayolCMActionFun τ₀ sgn d z b u τ i j
    rw [carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, carayolCMActionFun_eq_mul τ₀ sgn hsgn d z,
      carayolCMActionFun_eq_mul τ₀ sgn hsgn d z, hadd, add_mul]

private lemma carayolRealEmb_smul {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (c : cmCompositum F d) (x : carayolAlg D (cmCompositum F d)) :
    carayolRealEmb F d e₀ (c • x) = fun τ ↦ cmEmbAt F d τ c • carayolRealEmb F d e₀ x τ := by
  ext τ i j
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    simp only [carayolRealEmb, ↓reduceIte, splitQuatToMat, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      smul_eq_mul, map_mul, Matrix.add_apply, Matrix.smul_apply]
    ring
  · simp only [carayolRealEmb, hτ, ↓reduceIte, ramQuatToMat, QuaternionAlgebra.re_smul,
      QuaternionAlgebra.imI_smul, QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul,
      smul_eq_mul, map_mul, Matrix.smul_apply]
    fin_cases i <;> fin_cases j <;> simp <;> ring

omit [NumberField.IsTotallyReal F] in
private lemma carayolJ_cm_smul (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1) (d : ℕ) [Fact (d % 4 = 3)]
    (z : UpperHalfPlane) (c : cmCompositum F d) (Y : carayolComplexMatrix F) :
    carayolJ τ₀ sgn z (fun τ ↦ cmEmbAt F d τ c • Y τ) =
      fun τ ↦ cmEmbAt F d τ c • carayolJ τ₀ sgn z Y τ := by
  have h := (carayolJ_sq_and_left_mul τ₀ sgn hsgn z Y (fun τ ↦ cmEmbAt F d τ c • 1)).2
  simpa [smul_mul_assoc, one_mul] using h

/-- **Main Wave 3C-1 Hermitian action theorem**: for any `(z, g)` and denominator-clearing scale
`N₀ > 0`, `carayolHermitianPair` and `carayolCMActionFun` assemble into a continuous
`LatticeForm` `B_z` and ring homomorphism `F_z : 𝓞 E_d →+* (V →L[ℂ] V)` satisfying
`New.ThetaTori.IsHermitianAction (carayolPeriodLattice 𝒪 d e₀ sgn z g) B_z F_z (carayolHalfInt F d)`,
hence yielding an ample `CarayolComplexTorus F`. -/
theorem exists_carayol_hermitianAction {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (P : CarayolPELDatum F D τ₀ (cmCompositum F d))
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (h0 : (((sgn τ₀ : ℂ) * Complex.I) • (sympJ0C * splitQuatToMat F d e₀ P.α.val)).PosDef)
    (hram : ∀ τ, τ ≠ τ₀ → ((sgn τ : ℂ) • ramQuatToMat F d τ P.α.val).PosDef)
    (g : D.QuatAdelic) (N₀ : ℕ) (hN₀ : 0 < N₀)
    (hint : ∀ x ∈ carayolRatLattice 𝒪 d g, ∀ y ∈ carayolRatLattice 𝒪 d g,
      ∃ m : ℤ, (N₀ : ℚ) * carayolForm P.α (carayolTwistSkew F D d P.α) x y = m)
    (z : UpperHalfPlane) :
    ∃ (B : New.ThetaTori.LatticeForm (carayolPeriodLattice 𝒪 d e₀ sgn z g))
      (Fcm : 𝓞 (cmCompositum F d) →+* (carayolTangentSpace F →L[ℂ] carayolTangentSpace F)),
      (∀ u v, B u v = carayolHermitianPair d e₀ P.α.val sgn N₀ z u v) ∧
      (∀ c u, Fcm c u = carayolCMActionFun τ₀ sgn d z c u) ∧
      Nonempty (New.ThetaTori.IsHermitianAction
        (carayolPeriodLattice 𝒪 d e₀ sgn z g) B Fcm (carayolHalfInt F d)) := by
  let L := carayolPeriodLattice 𝒪 d e₀ sgn z g
  let B := carayolHermitianForm d e₀ P.α.val sgn hsgn h0 hram N₀ z L
  let Fcm := carayolCMActionHom τ₀ sgn hsgn d z
  have hB : ∀ u v, B u v = carayolHermitianPair d e₀ P.α.val sgn N₀ z u v := fun _ _ ↦ rfl
  have hFcm : ∀ c u, Fcm c u = carayolCMActionFun τ₀ sgn d z c u := fun _ _ ↦ rfl
  have hArch := carayolArchRiemann_pos_and_J_inv d e₀ P.α.val sgn hsgn h0 hram z
  have hInv := carayolTangentMap_intertwines τ₀ sgn hsgn z
  refine ⟨B, Fcm, hB, hFcm, ⟨{
    map_mem := fun a l hl ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_add]; exact L.add_mem hx hy)
        (fun k x _ hx ↦ by rw [map_zsmul]; exact Submodule.smul_mem L k hx) hl
      rintro _ ⟨x, hx, rfl⟩
      refine Submodule.subset_span ⟨(a : cmCompositum F d) • x,
        (carayolRatLattice_left_stable 𝒪 d g).1 a x hx, ?_⟩
      ext τ i j
      change carayolPeriodMap d e₀ sgn z ((a : cmCompositum F d) • x) τ i j =
        carayolCMActionFun τ₀ sgn d z a (carayolPeriodMap d e₀ sgn z x) τ i j
      have h_id : (fun τ'' ↦ Matrix.of (carayolPeriodMap d e₀ sgn z x τ'')) =
          carayolTangentMap τ₀ sgn z (carayolRealEmb F d e₀ x) := rfl
      simp only [carayolCMActionFun, h_id, hInv.1, carayolPeriodMap, carayolRealEmb_smul]
    conj_symm := fun u v ↦ by
      rw [hB u v, hB v u]
      dsimp only [carayolHermitianPair]
      rw [carayolArchRiemann_J_symm d e₀ P.α.val sgn hsgn h0 hram z,
        hArch.1 (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ)))
          (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ)))]
      simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    pos := fun u hu ↦ by
      rw [hB u u]
      set X := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ))
      have hX : X ≠ 0 := fun hX0 ↦ hu <| by
        have hW := hInv.2.1 (fun τ ↦ Matrix.of (u τ))
        change carayolTangentMap τ₀ sgn z X = fun τ ↦ Matrix.of (u τ) at hW
        rw [hX0, show carayolTangentMap τ₀ sgn z 0 = 0 by simpa using hInv.2.2.2.1 0 0] at hW
        ext τ i j; exact congrFun (congrFun (congrFun hW.symm τ) i) j
      have hpos := hArch.2.2 X hX
      have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
      have hN : (0 : ℝ) < N₀ := Nat.cast_pos.mpr hN₀
      dsimp only [carayolHermitianPair]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.I_re,
        Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
      exact mul_pos (mul_pos hpi hN) hpos
    adjoint := fun a u v ↦ by
      rw [hB (Fcm a u) v, hB u (Fcm (star a) v)]
      set X := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ))
      set Y := carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ))
      have hX : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of ((Fcm a u) τ)) =
          fun τ ↦ cmEmbAt F d τ (a : cmCompositum F d) • X τ := hInv.1 _
      have hY : carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of ((Fcm (star a) v) τ)) =
          fun τ ↦ cmEmbAt F d τ (star (a : cmCompositum F d)) • Y τ := by
        change carayolTangentInvMap τ₀ sgn z (carayolTangentMap τ₀ sgn z (fun τ' ↦
          cmEmbAt F d τ' ((star a : 𝓞 (cmCompositum F d)) : cmCompositum F d) • Y τ')) = _
        rw [hInv.1, New.coe_star_ringOfIntegers]
      dsimp only [carayolHermitianPair]
      rw [hX, hY, carayolJ_cm_smul τ₀ sgn hsgn d z (star (a : cmCompositum F d)) Y,
        carayolArchRiemann_cm_adjoint d e₀ P.α.val (a : cmCompositum F d) X Y,
        carayolArchRiemann_cm_adjoint d e₀ P.α.val (a : cmCompositum F d) X (carayolJ τ₀ sgn z Y)]
    riemannForm_integral := fun l hl m hm ↦ by
      have hriem (u v : carayolTangentSpace F) : B.riemannForm u v = (N₀ : ℝ) *
          carayolArchRiemann d e₀ P.α.val (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ)))
            (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ))) := by
        rw [New.riemannForm_def, hB u v, hB v u]
        dsimp only [carayolHermitianPair]
        rw [carayolArchRiemann_J_symm d e₀ P.α.val sgn hsgn h0 hram z,
          hArch.1 (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (u τ)))
            (carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (v τ)))]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.add_im, Complex.I_im, Complex.I_re, zero_mul, add_zero, zero_add]
        field_simp [hpi]; ring
      have h_id (w : carayolAlg D (cmCompositum F d)) :
          (fun τ ↦ Matrix.of (carayolPeriodMap d e₀ sgn z w τ)) =
            carayolTangentMap τ₀ sgn z (carayolRealEmb F d e₀ w) := rfl
      induction hl using Submodule.span_induction with
      | mem l hl_mem =>
        rcases hl_mem with ⟨x, hx, rfl⟩
        induction hm using Submodule.span_induction with
        | mem m hm_mem =>
          rcases hm_mem with ⟨y, hy, rfl⟩
          rw [hriem, h_id x, h_id y, hInv.1, hInv.1,
            carayolArchRiemann_eq_carayolForm hindef d e₀ P.α x y]
          obtain ⟨k, hk⟩ := hint x hx y hy
          exact ⟨k, by simpa using congrArg (algebraMap ℚ ℝ) hk⟩
        | zero => exact ⟨0, by simp⟩
        | add _ _ _ _ hm₁ hm₂ =>
          rcases hm₁ with ⟨k₁, hk₁⟩; rcases hm₂ with ⟨k₂, hk₂⟩
          exact ⟨k₁ + k₂, by rw [map_add, hk₁, hk₂]; push_cast; ring⟩
        | smul k _ _ hm₁ =>
          rcases hm₁ with ⟨n, hn⟩
          exact ⟨k * n, by rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, smul_eq_mul, hn]; push_cast; ring⟩
      | zero => exact ⟨0, by simp⟩
      | add _ _ _ _ hl₁ hl₂ =>
        rcases hl₁ with ⟨k₁, hk₁⟩; rcases hl₂ with ⟨k₂, hk₂⟩
        exact ⟨k₁ + k₂, by rw [map_add, LinearMap.add_apply, hk₁, hk₂]; push_cast; ring⟩
      | smul k _ _ hl₁ =>
        rcases hl₁ with ⟨n, hn⟩
        exact ⟨k * n, by rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul, hn]; push_cast; ring⟩
    star_eq_one_sub := carayolHalfInt_star d }⟩⟩

end HermitianAction

end Lib.HilbertGalois.Carayol
