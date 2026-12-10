module

public import Lib.HilbertGalois.Carayol.CarayolArchRiemann
import Lib.Shimura.ComplexTheta.AppellHumbertData
import Mathlib.Tactic.Lemma

/-!
# Norm-one `Dˣ`-isomorphisms of `4g`-dimensional polarized Carayol tori

Re-exports `CarayolArchRiemann`, `CarayolHermitianScale`, and `CarayolHermitianAction`, and proves
`exists_carayol_norm_one_iso`: right multiplication by `γ ∈ Dˣ` (`D.nrd γ = 1`) induces a
`ℂ`-linear polarized isomorphism sending `Λ_{γ•z, γ g}` onto `Λ_{z, g}`.
-/

@[expose] public section

noncomputable section

open NumberField Complex Matrix Submodule Lib.HilbertModularForms
open scoped Real Quaternion Matrix NumberField ComplexOrder

namespace Lib.HilbertGalois.Carayol

section NormOneIso

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

private lemma algEquiv_det_eq_quatNrd {a b : ℝ}
    (φ : QuaternionAlgebra ℝ a 0 b ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x : QuaternionAlgebra ℝ a 0 b) :
    (φ x).det = quatNrd x := by
  have hx : x ^ 2 - quatTrd x • x + quatNrd x • 1 = 0 := by
    rcases x with ⟨r, i, j, k⟩
    ext <;> simp [quatTrd, quatNrd, pow_two] <;> ring
  have hM : (φ x) ^ 2 - quatTrd x • φ x + quatNrd x • 1 = 0 := by
    simpa [map_sub, map_add, map_pow, map_smul, map_one] using congrArg φ hx
  have hCH : (φ x) ^ 2 - (φ x).trace • φ x + (φ x).det • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, Matrix.det_fin_two] <;> ring
  have hlin : ((φ x).trace - quatTrd x) • φ x = ((φ x).det - quatNrd x) • 1 := by
    have := congrArg₂ (· - ·) hM hCH
    simp only [sub_zero] at this
    rw [sub_smul, sub_smul]
    calc (φ x).trace • φ x - quatTrd x • φ x
        = (φ x ^ 2 - quatTrd x • φ x + quatNrd x • 1) -
          (φ x ^ 2 - (φ x).trace • φ x + (φ x).det • 1) +
          ((φ x).det • 1 - quatNrd x • 1) := by abel
      _ = (φ x).det • 1 - quatNrd x • 1 := by rw [this, zero_add]
  by_cases h : (φ x).trace - quatTrd x = 0
  · rw [h, zero_smul] at hlin
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hlin
    simp only [Matrix.zero_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    linarith
  · set r : ℝ := ((φ x).det - quatNrd x) / ((φ x).trace - quatTrd x)
    have hMr : φ x = r • 1 := by
      have := congrArg (((φ x).trace - quatTrd x)⁻¹ • ·) hlin
      simpa [smul_smul, h, r, div_eq_inv_mul] using this
    have hxr : x = r • (1 : QuaternionAlgebra ℝ a 0 b) :=
      φ.injective (by simpa [map_smul, map_one] using hMr)
    rw [hMr, hxr]
    simp [quatNrd, pow_two]

private lemma splitQuatToMat_quatMap {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (d : ℕ) [Fact (d % 4 = 3)] [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (q : D.Carrier) :
    splitQuatToMat F d e₀ (quatMap (algebraMap F (cmCompositum F d)) q) =
      (e₀ (quatMap (realEmb τ₀) q)).map (algebraMap ℝ ℂ) := by
  let q' : D.atInfPlace τ₀ := quatMap (realEmb τ₀) q
  have hdecomp : q' = q'.re • (1 : D.atInfPlace τ₀) + q'.imI • ⟨0, 1, 0, 0⟩ +
      q'.imJ • ⟨0, 0, 1, 0⟩ + q'.imK • ⟨0, 0, 0, 1⟩ := by
    rcases q' with ⟨_, _, _, _⟩; ext <;> simp
  have he : e₀ q' = q'.re • e₀ 1 + q'.imI • e₀ ⟨0, 1, 0, 0⟩ +
      q'.imJ • e₀ ⟨0, 0, 1, 0⟩ + q'.imK • e₀ ⟨0, 0, 0, 1⟩ := by
    conv_lhs => rw [hdecomp]
    simp only [map_add, map_smul]
  have hspec := (cmEmbAt_spec (F := F) d τ₀).1
  have hmap : (e₀ q').map (algebraMap ℝ ℂ) =
      (q'.re : ℂ) • (e₀ 1).map (algebraMap ℝ ℂ) +
      (q'.imI : ℂ) • (e₀ ⟨0, 1, 0, 0⟩).map (algebraMap ℝ ℂ) +
      (q'.imJ : ℂ) • (e₀ ⟨0, 0, 1, 0⟩).map (algebraMap ℝ ℂ) +
      (q'.imK : ℂ) • (e₀ ⟨0, 0, 0, 1⟩).map (algebraMap ℝ ℂ) := by
    rw [he]
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hmap]
  simp [splitQuatToMat, quatMap, hspec, q']

private lemma carayolRealEmb_mul {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (x y : carayolAlg D (cmCompositum F d)) (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ (x * y) τ =
      carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ := by
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y
  · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y

private lemma carayolRealEmb_one {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) (τ : InfinitePlace F) :
    carayolRealEmb F d e₀ 1 τ = 1 := by
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace (F := F) d e₀).1
  · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)).1

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolTangentInvMap_I_smul (τ₀ : InfinitePlace F)
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (w : UpperHalfPlane) (W : carayolComplexMatrix F) :
    carayolTangentInvMap τ₀ sgn w (Complex.I • W) =
      carayolJ τ₀ sgn w (carayolTangentInvMap τ₀ sgn w W) := by
  have htw := carayolTangentMap_intertwines τ₀ sgn hsgn w
  have h1 : carayolTangentMap τ₀ sgn w (carayolJ τ₀ sgn w (carayolTangentInvMap τ₀ sgn w W)) =
      Complex.I • W := by rw [htw.2.2.2.2, htw.2.1]
  have h2 := congrArg (carayolTangentInvMap τ₀ sgn w) h1
  rw [htw.1] at h2; exact h2.symm

omit [NumberField.IsTotallyReal F] [Algebra F New.Ω] in
private lemma carayolJ_right_mul_conj (τ₀ : InfinitePlace F) (sgn : InfinitePlace F → ℝ)
    (z : UpperHalfPlane) (gℝ : GL (Fin 2) ℝ) (hg : 0 < gℝ.det.val)
    (Γ : carayolComplexMatrix F) (hΓ₀ : Γ τ₀ = gℝ.val.map (algebraMap ℝ ℂ))
    (X : carayolComplexMatrix F) :
    (fun τ ↦ (carayolJ τ₀ sgn (gℝ • z) X) τ * Γ τ) =
      carayolJ τ₀ sgn z (fun τ ↦ X τ * Γ τ) := by
  funext τ
  open scoped Classical in
  by_cases hτ : τ = τ₀
  · subst hτ
    have hconj : gℝ.val * uhpComplexMatrix z = uhpComplexMatrix (gℝ • z) * gℝ.val := by
      rw [← uhpComplexMatrix_conj_eq gℝ hg z, mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, mul_one]
    have hconjC : Γ τ * (uhpComplexMatrix z).map (algebraMap ℝ ℂ) =
        (uhpComplexMatrix (gℝ • z)).map (algebraMap ℝ ℂ) * Γ τ := by
      rw [hΓ₀, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
    simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm, smul_mul_assoc,
      mul_assoc, hconjC]
  · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]

private lemma carayolArchRiemann_right_mul_norm_one {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : carayolAlg D (cmCompositum F d)) (γ : D.Carrierˣ) (hnrd : D.nrd γ.val = 1)
    (X Y : carayolComplexMatrix F) :
    let Γ := carayolRealEmb F d e₀ (quatMap (algebraMap F (cmCompositum F d)) γ.val)
    carayolArchRiemann d e₀ α (fun τ ↦ X τ * Γ τ) (fun τ ↦ Y τ * Γ τ) =
      carayolArchRiemann d e₀ α X Y := by
  intro Γ
  let E := cmCompositum F d
  let γE : carayolAlg D E := quatMap (algebraMap F E) γ.val
  have hstar_γE : carayolStar γE = quatMap (algebraMap F E) (star γ.val) := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [γE, E, quatMap, carayolStar, cmCompositum_star_algebraMap]
  have hmul_star_all (q : D.Carrier) : q * star q = ⟨D.nrd q, 0, 0, 0⟩ := by
    rcases q with ⟨_, _, _, _⟩
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [QuatAlg.nrd, quatNrd] <;> ring
  have hmul_star : γ.val * star γ.val = 1 := by
    rw [hmul_star_all, hnrd]; rfl
  have hγE_star : γE * carayolStar γE = 1 := by
    rw [hstar_γE, ← map_mul, hmul_star, map_one]
  have hJ0 : sympJ0C * (-sympJ0C) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sympJ0C]
  have hs0 := splitQuatToMat_hom_and_trace (F := F) d e₀
  have hΓ₀ : Γ τ₀ = splitQuatToMat F d e₀ γE := by
    open scoped Classical in simp [Γ, γE, E, carayolRealEmb]
  have h0_id : Γ τ₀ * ((-sympJ0C) * (Γ τ₀)ᴴ * sympJ0C) = 1 := by
    rw [hΓ₀, ← splitQuatToMat_star d e₀ γE, ← hs0.2.2.1, hγE_star, hs0.1]
  have h0_term : (X τ₀ * Γ τ₀) * ((-sympJ0C) * (Y τ₀ * Γ τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α =
      X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ α := by
    rw [Matrix.conjTranspose_mul]
    have hmid : (-sympJ0C) * ((Γ τ₀)ᴴ * (Y τ₀)ᴴ) * sympJ0C =
        ((-sympJ0C) * (Γ τ₀)ᴴ * sympJ0C) * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) := by
      calc (-sympJ0C) * ((Γ τ₀)ᴴ * (Y τ₀)ᴴ) * sympJ0C
          = (-sympJ0C) * (Γ τ₀)ᴴ * (sympJ0C * (-sympJ0C)) * (Y τ₀)ᴴ * sympJ0C := by
              rw [hJ0]; simp [mul_assoc]
        _ = ((-sympJ0C) * (Γ τ₀)ᴴ * sympJ0C) * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) := by
              simp only [mul_assoc]
    rw [hmid, mul_assoc (X τ₀) (Γ τ₀), ← mul_assoc (Γ τ₀), h0_id, one_mul]
  have hτ_term : ∀ τ ∈ Finset.univ.erase τ₀,
      (X τ * Γ τ) * (Y τ * Γ τ)ᴴ * ramQuatToMat F d τ α =
        X τ * (Y τ)ᴴ * ramQuatToMat F d τ α := fun τ hmem ↦ by
    have hne : τ ≠ τ₀ := (Finset.mem_erase.mp hmem).1
    have hram := hindef.2 τ hne
    have hsr := ramQuatToMat_hom_and_trace (F := F) d hram
    have hΓτ : Γ τ = ramQuatToMat F d τ γE := by
      open scoped Classical in simp [Γ, γE, E, carayolRealEmb, hne]
    have hunit : Γ τ * (Γ τ)ᴴ = 1 := by
      rw [hΓτ, ← ramQuatToMat_star d hram γE, ← hsr.2.2.1, hγE_star, hsr.1]
    rw [Matrix.conjTranspose_mul, mul_assoc (X τ) (Γ τ), ← mul_assoc (Γ τ), hunit, one_mul]
  simp only [carayolArchRiemann, h0_term]
  rw [Finset.sum_congr rfl fun τ hmem ↦ by rw [hτ_term τ hmem]]

/-- For `γ ∈ Dˣ` with `D.nrd γ = 1` (in particular `γ ∈ D.plusGroup τ₀`), right multiplication by
`γ` induces a `ℂ`-linear isomorphism `φ : V ≃L[ℂ] V` sending `Λ_{γ•z, γ g}` onto `Λ_{z, g}` and
preserving `carayolHermitianPair` and `carayolCMActionFun`. -/
theorem exists_carayol_norm_one_iso {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (𝒪 : D.QuatOrder) (d : ℕ) [Fact (d % 4 = 3)]
    [NumberField.IsCMField (cmCompositum F d)]
    (e₀ : D.atInfPlace τ₀ ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ)
    (α : (carayolAlg D (cmCompositum F d))ˣ)
    (sgn : InfinitePlace F → ℝ) (hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1)
    (N₀ : ℕ) (z : UpperHalfPlane) (g : D.QuatAdelic) (γ : D.Carrierˣ)
    (hnrd : D.nrd γ.val = 1) :
    let gℝ : GL (Fin 2) ℝ := Units.map e₀.toMonoidHom (Units.map (quatMap (realEmb τ₀)).toMonoidHom γ)
    ∃ φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F,
      (∀ u, u ∈ carayolPeriodLattice 𝒪 d e₀ sgn (gℝ • z) (D.diagEmb γ * g) ↔
        φ u ∈ carayolPeriodLattice 𝒪 d e₀ sgn z g) ∧
      (∀ u v, carayolHermitianPair d e₀ α.val sgn N₀ z (φ u) (φ v) =
        carayolHermitianPair d e₀ α.val sgn N₀ (gℝ • z) u v) ∧
      (∀ c u, φ (carayolCMActionFun τ₀ sgn d (gℝ • z) c u) =
        carayolCMActionFun τ₀ sgn d z c (φ u)) := by
  intro gℝ
  let E := cmCompositum F d
  let ι := algebraMap F E
  let γE : carayolAlg D E := quatMap ι γ.val
  let γEinv : carayolAlg D E := quatMap ι (γ⁻¹ : D.Carrierˣ).val
  let Γ : carayolComplexMatrix F := carayolRealEmb F d e₀ γE
  let Γinv : carayolComplexMatrix F := carayolRealEmb F d e₀ γEinv
  have hγ_mul : γE * γEinv = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hγ_inv_mul : γEinv * γE = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hΓ_mul : ∀ τ, Γ τ * Γinv τ = 1 := fun τ ↦ by
    rw [← carayolRealEmb_mul hindef d e₀, hγ_mul, carayolRealEmb_one hindef d e₀]
  have hΓ_inv_mul : ∀ τ, Γinv τ * Γ τ = 1 := fun τ ↦ by
    rw [← carayolRealEmb_mul hindef d e₀, hγ_inv_mul, carayolRealEmb_one hindef d e₀]
  have hdet_pos : 0 < gℝ.det.val := by
    have hdet : gℝ.det.val = (e₀ (quatMap (realEmb τ₀) γ.val)).det := rfl
    rw [hdet, algEquiv_det_eq_quatNrd]
    have hq : quatNrd (quatMap (realEmb τ₀) γ.val) = realEmb τ₀ (D.nrd γ.val) := by
      simp [QuatAlg.nrd, quatNrd, quatMap]
    rw [hq, hnrd, map_one]
    exact zero_lt_one
  have hΓ₀ : Γ τ₀ = gℝ.val.map (algebraMap ℝ ℂ) := by
    have h1 : Γ τ₀ = splitQuatToMat F d e₀ γE := by
      open scoped Classical in simp [Γ, carayolRealEmb]
    rw [h1, splitQuatToMat_quatMap]
    rfl
  have htz := carayolTangentMap_intertwines τ₀ sgn hsgn z
  have htgz := carayolTangentMap_intertwines τ₀ sgn hsgn (gℝ • z)
  let toFun : carayolTangentSpace F → carayolTangentSpace F := fun u τ i j ↦
    carayolTangentMap τ₀ sgn z
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ'')) τ' * Γ τ') τ i j
  let invFun : carayolTangentSpace F → carayolTangentSpace F := fun v τ i j ↦
    carayolTangentMap τ₀ sgn (gℝ • z)
      (fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γinv τ') τ i j
  have hinv_toFun (u : carayolTangentSpace F) :
      carayolTangentInvMap τ₀ sgn z (fun τ ↦ Matrix.of (toFun u τ)) =
        fun τ' ↦ carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ'')) τ' * Γ τ' := by
    change carayolTangentInvMap τ₀ sgn z (carayolTangentMap τ₀ sgn z _) = _
    exact htz.1 _
  have hleft : ∀ u, invFun (toFun u) = u := fun u ↦ by
    ext τ i j
    simp only [invFun, hinv_toFun, mul_assoc, hΓ_mul, mul_one]
    change carayolTangentMap τ₀ sgn (gℝ • z)
      (carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))) τ i j = u τ i j
    rw [htgz.2.1]
    rfl
  have hright : ∀ v, toFun (invFun v) = v := fun v ↦ by
    have hinv_invFun : carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ ↦ Matrix.of (invFun v τ)) =
        fun τ' ↦ carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γinv τ' := by
      change carayolTangentInvMap τ₀ sgn (gℝ • z) (carayolTangentMap τ₀ sgn (gℝ • z) _) = _
      exact htgz.1 _
    ext τ i j
    simp only [toFun, hinv_invFun, mul_assoc, hΓ_inv_mul, mul_one]
    change carayolTangentMap τ₀ sgn z
      (carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (v τ''))) τ i j = v τ i j
    rw [htz.2.1]
    rfl
  have hadd : ∀ u v, toFun (u + v) = toFun u + toFun v := fun u v ↦ by
    let Ru : carayolComplexMatrix F := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    let Rv : carayolComplexMatrix F := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (v τ''))
    have hinv_add : carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of ((u + v) τ'')) = Ru + Rv := by
      apply htgz.1 |> fun _ ↦ ?_
      have hmap : carayolTangentMap τ₀ sgn (gℝ • z) (Ru + Rv) = fun τ'' ↦ Matrix.of ((u + v) τ'') := by
        rw [htgz.2.2.1, htgz.2.1, htgz.2.1]; rfl
      rw [← hmap, htgz.1]
    ext τ i j
    have hmul_add : (fun τ' ↦ (Ru + Rv) τ' * Γ τ') = (fun τ' ↦ Ru τ' * Γ τ') + (fun τ' ↦ Rv τ' * Γ τ') := by
      funext τ'; simp [add_mul]
    simp only [toFun, hinv_add, hmul_add, htz.2.2.1]; rfl
  have hsmul_real : ∀ (r : ℝ) u, toFun (r • u) = r • toFun u := fun r u ↦ by
    let Ru : carayolComplexMatrix F := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    have hinv_smul : carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of ((r • u) τ'')) = r • Ru := by
      have hmap : carayolTangentMap τ₀ sgn (gℝ • z) (r • Ru) = fun τ'' ↦ Matrix.of ((r • u) τ'') := by
        rw [htgz.2.2.2.1, htgz.2.1]; rfl
      rw [← hmap, htgz.1]
    ext τ i j
    have hmul_smul : (fun τ' ↦ (r • Ru) τ' * Γ τ') = r • (fun τ' ↦ Ru τ' * Γ τ') := by
      funext τ'; simp
    simp only [toFun, hinv_smul, hmul_smul, htz.2.2.2.1]; rfl
  have hsmul_I : ∀ u, toFun (Complex.I • u) = Complex.I • toFun u := fun u ↦ by
    let Ru : carayolComplexMatrix F := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    have hinv_I : carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of ((Complex.I • u) τ'')) =
        carayolJ τ₀ sgn (gℝ • z) Ru :=
      carayolTangentInvMap_I_smul τ₀ sgn hsgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    have hJ : (fun τ' ↦ (carayolJ τ₀ sgn (gℝ • z) Ru) τ' * Γ τ') =
        carayolJ τ₀ sgn z (fun τ' ↦ Ru τ' * Γ τ') :=
      carayolJ_right_mul_conj τ₀ sgn z gℝ hdet_pos Γ hΓ₀ Ru
    ext τ i j
    simp only [toFun, hinv_I, hJ, htz.2.2.2.2]; rfl
  have hsmul_complex : ∀ (c : ℂ) u, toFun (c • u) = c • toFun u := fun c u ↦ by
    have hc : c • u = c.re • u + c.im • (Complex.I • u) := by
      ext τ i j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      calc c * u τ i j = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * u τ i j := by
              rw [Complex.re_add_im]
        _ = _ := by ring
    have hc' : c • toFun u = c.re • toFun u + c.im • (Complex.I • toFun u) := by
      ext τ i j
      simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      calc c * toFun u τ i j = ((c.re : ℂ) + (c.im : ℂ) * Complex.I) * toFun u τ i j := by
              rw [Complex.re_add_im]
        _ = _ := by ring
    rw [hc, hadd, hsmul_real, hsmul_real, hsmul_I, ← hc']
  let φLin : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := toFun
      invFun := invFun
      left_inv := hleft
      right_inv := hright
      map_add' := hadd
      map_smul' := hsmul_complex }
  let φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F :=
    { toLinearEquiv := φLin
      continuous_toFun := φLin.toLinearMap.continuous_of_finiteDimensional
      continuous_invFun := φLin.symm.toLinearMap.continuous_of_finiteDimensional }
  refine ⟨φ, fun u ↦ ?_, fun u v ↦ ?_, fun c u ↦ ?_⟩
  · have hφ_period (x : carayolAlg D E) :
        φ (carayolPeriodMap d e₀ sgn (gℝ • z) x) = carayolPeriodMap d e₀ sgn z (x * γE) := by
      ext τ i j
      change toFun (carayolPeriodMap d e₀ sgn (gℝ • z) x) τ i j = _
      have hinv : carayolTangentInvMap τ₀ sgn (gℝ • z)
          (fun τ'' ↦ Matrix.of (carayolPeriodMap d e₀ sgn (gℝ • z) x τ'')) =
          carayolRealEmb F d e₀ x := by
        change carayolTangentInvMap τ₀ sgn (gℝ • z)
          (carayolTangentMap τ₀ sgn (gℝ • z) (carayolRealEmb F d e₀ x)) = _
        exact htgz.1 _
      have hmul : (fun τ' ↦ carayolRealEmb F d e₀ x τ' * Γ τ') = carayolRealEmb F d e₀ (x * γE) := by
        funext τ'; exact (carayolRealEmb_mul hindef d e₀ x γE τ').symm
      simp only [toFun, hinv, hmul, carayolPeriodMap]
    let φZ : carayolTangentSpace F ≃ₗ[ℤ] carayolTangentSpace F := φ.toLinearEquiv.restrictScalars ℤ
    have him : ⇑φZ '' (carayolPeriodMap d e₀ sgn (gℝ • z) '' (carayolRatLattice 𝒪 d (D.diagEmb γ * g) : Set _)) =
        carayolPeriodMap d e₀ sgn z '' (carayolRatLattice 𝒪 d g : Set _) := by
      ext w
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x * γE, (carayolRatLattice_left_quat_iff 𝒪 d g γ x).mp hx, (hφ_period x).symm⟩
      · rintro ⟨y, hy, rfl⟩
        refine ⟨carayolPeriodMap d e₀ sgn (gℝ • z) (y * γEinv),
          ⟨y * γEinv, (carayolRatLattice_left_quat_iff 𝒪 d g γ (y * γEinv)).mpr ?_, rfl⟩, ?_⟩
        · rwa [mul_assoc, hγ_inv_mul, mul_one]
        · change φ (carayolPeriodMap d e₀ sgn (gℝ • z) (y * γEinv)) = _
          rw [hφ_period, mul_assoc, hγ_inv_mul, mul_one]
    have hmap : Submodule.map φZ.toLinearMap (carayolPeriodLattice 𝒪 d e₀ sgn (gℝ • z) (D.diagEmb γ * g)) =
        carayolPeriodLattice 𝒪 d e₀ sgn z g := by
      simp only [carayolPeriodLattice, Submodule.map_span, LinearEquiv.coe_coe, him]
    rw [← hmap]
    exact ⟨fun hu ↦ Submodule.mem_map_of_mem hu, fun hu ↦ by
      obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp hu
      rwa [φZ.injective hwu] at hw⟩
  · let Xu := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    let Xv := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (v τ''))
    have hinv_u : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (φ u τ'')) = fun τ' ↦ Xu τ' * Γ τ' :=
      hinv_toFun u
    have hinv_v : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (φ v τ'')) = fun τ' ↦ Xv τ' * Γ τ' :=
      hinv_toFun v
    have hJ : carayolJ τ₀ sgn z (fun τ' ↦ Xv τ' * Γ τ') =
        fun τ' ↦ (carayolJ τ₀ sgn (gℝ • z) Xv) τ' * Γ τ' :=
      (carayolJ_right_mul_conj τ₀ sgn z gℝ hdet_pos Γ hΓ₀ Xv).symm
    simp only [carayolHermitianPair, hinv_u, hinv_v, hJ]
    rw [carayolArchRiemann_right_mul_norm_one hindef d e₀ α.val γ hnrd,
      carayolArchRiemann_right_mul_norm_one hindef d e₀ α.val γ hnrd]
  · let Xu := carayolTangentInvMap τ₀ sgn (gℝ • z) (fun τ'' ↦ Matrix.of (u τ''))
    have hinv_cm : carayolTangentInvMap τ₀ sgn (gℝ • z)
        (fun τ'' ↦ Matrix.of (carayolCMActionFun τ₀ sgn d (gℝ • z) c u τ'')) =
        fun τ' ↦ cmEmbAt F d τ' (c : E) • Xu τ' := by
      change carayolTangentInvMap τ₀ sgn (gℝ • z) (carayolTangentMap τ₀ sgn (gℝ • z) _) = _
      exact htgz.1 _
    have hinv_φ : carayolTangentInvMap τ₀ sgn z (fun τ'' ↦ Matrix.of (φ u τ'')) =
        fun τ' ↦ Xu τ' * Γ τ' :=
      hinv_toFun u
    ext τ i j
    change toFun (carayolCMActionFun τ₀ sgn d (gℝ • z) c u) τ i j =
      carayolCMActionFun τ₀ sgn d z c (φ u) τ i j
    simp only [toFun, hinv_cm, carayolCMActionFun, hinv_φ, smul_mul_assoc]

end NormOneIso

end Lib.HilbertGalois.Carayol
