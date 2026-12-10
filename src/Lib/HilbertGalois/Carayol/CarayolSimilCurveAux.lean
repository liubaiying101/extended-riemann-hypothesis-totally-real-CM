module

public import Lib.HilbertGalois.Carayol.CarayolSimilFrameShift
public import Lib.HilbertGalois.Carayol.CarayolSimilLevelStab
import Lib.HilbertGalois.Carayol.CarayolSelfDualLocalDuality
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Lemma

/-!
# Auxiliary Equivalence & Rigidity Lemmas for `CarayolSimilCurve`

Proves forward orbit invariance (`carayolFrameShift_simil_conj`) between
`CarayolSimilCurve D τ₀ hsplit d K'` (with `K' = carayolLevelStab ...`) and `B`-linear
polarized level-preserving complex torus isomorphisms, together with
`carayol_lineBundle_pull_eq_of_isHomogeneousCoords`.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Complex Matrix Submodule UpperHalfPlane
open scoped Matrix NumberField ComplexOrder Quaternion

namespace Lib.HilbertGalois.Carayol

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

section Helpers

/-- Over a field `K`, two pullbacks of a linear system `L` along `Spec K ⟶ X` sharing a
homogeneous coordinate vector are equal. -/
lemma carayol_lineBundle_pull_eq_of_isHomogeneousCoords {K : Type} [Field K]
    {X : Scheme} {ι : Type} {L : New.LineBundle X ι} (hL : L.IsLinearSystem)
    {f₁ f₂ : Spec (CommRingCat.of K) ⟶ X} {v : ι → K}
    (hf₁ : L.IsHomogeneousCoords f₁ v) (hf₂ : L.IsHomogeneousCoords f₂ v) :
    L.pull f₁ = L.pull f₂ := by
  obtain ⟨i₀, hi₀_lands⟩ := L.exists_landsIn f₁
  have hi₀ : IsUnit (v i₀) := (hf₁.landsIn_iff_isUnit i₀).mp hi₀_lands
  symm; refine (hL.pull f₁).ext_of_transition_eq_mul (hL.pull f₂) fun i j k A t hi hj ↦ ?_
  let φ : CommRingCat.of K ⟶ A := Spec.preimage t
  have ht : Spec.map φ = t := Spec.map_preimage t
  have h1 : L.IsHomogeneousCoords (t ≫ f₁) (φ ∘ v) := ht ▸ hf₁.map hL hi₀ φ
  have h2 : L.IsHomogeneousCoords (t ≫ f₂) (φ ∘ v) := ht ▸ hf₂.map hL hi₀ φ
  have hvi : IsUnit (φ (v i)) := (h1.landsIn_iff_isUnit i).mp hi
  have hvj : IsUnit (φ (v j)) := (h2.landsIn_iff_isUnit j).mp hj
  change L.transition j k A (t ≫ f₂) = L.transition j i A (t ≫ f₂) * L.transition i k A (t ≫ f₁)
  rw [h2.transition_eq_mul_inverse hvj k, h2.transition_eq_mul_inverse hvj i,
    h1.transition_eq_mul_inverse hvi k]
  calc φ (v k) * Ring.inverse (φ (v j))
      = φ (v k) * (φ (v i) * Ring.inverse (φ (v i))) * Ring.inverse (φ (v j)) := by
        rw [Ring.mul_inverse_cancel _ hvi, mul_one]
    _ = (φ (v i) * Ring.inverse (φ (v j))) * (φ (v k) * Ring.inverse (φ (v i))) := by ring

end Helpers

section ForwardConj

/-- Orbit invariance of complex `B`-PEL torus + level datum under `carayolSimilCurveSetoid`. -/
lemma carayolFrameShift_simil_conj {D : QuatAlg F} {τ₀ : InfinitePlace F}
    (hindef : D.IsIndefiniteCurveQuat τ₀) (hsplit : D.IsSplitAtInfPlace τ₀)
    (d : ℕ) [New.PrimeSevenModEight d] [IsCMField (cmCompositum F d)]
    {𝒪 : D.QuatOrder} (P : CarayolPELDatum F D τ₀ (cmCompositum F d)) {Q : Finset ℕ}
    {b : ℕ → ℤ} {N₁ m : ℕ} (z₁ z₂ : UpperHalfPlane) (g₁ g₂ : carayolSimilAdelic D d)
    (hsim : carayolSimilCurveSetoid D τ₀ hsplit d (carayolLevelStab 𝒪 d P.α Q b N₁ m) (z₁, g₁) (z₂, g₂)) :
    let e₀ := Classical.choice hsplit
    let f₁ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₁
    let f₂ := carayolSignedFrameMulSimil (carayolSignedFrameOne hindef d e₀) g₂
    let w₁ := carayolCanonZ hindef d (e₀ := e₀) g₁ z₁
    let w₂ := carayolCanonZ hindef d (e₀ := e₀) g₂ z₂
    ∃ Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F,
      (∀ u, u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁ ↔
        Φ u ∈ carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) ∧
      (∀ q u, Φ (carayolQuatActionFun d e₀ w₁ q u) = carayolQuatActionFun d e₀ w₂ q (Φ u)) ∧
      (∀ u v, carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₂ (Φ u) (Φ v) =
        carayolHermitianPair d e₀ P.α.val (fun _ ↦ -1) N₁ w₁ u v) ∧
      (∀ a ∈ carayolBaseDualLat 𝒪 d P.α Q b (m * N₁), ∀ y₁ y₂ : carayolAlg D (cmCompositum F d),
        carayolDiagEmbE D _ y₁ * f₁.x.val - carayolDiagEmbE D _ a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
        carayolDiagEmbE D _ y₂ * f₂.x.val - carayolDiagEmbE D _ a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b →
        Φ (carayolBetaPeriodMap f₁ w₁ y₁) - carayolBetaPeriodMap f₂ w₂ y₂ ∈
          carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂) := by
  intro e₀ f₁ f₂ w₁ w₂; classical
  let E := cmCompositum F d
  obtain ⟨γ, k, hz, hg⟩ := hsim; dsimp only at hz hg
  obtain ⟨q, hq_pos, hq⟩ := γ.2
  have hγ_scale : carayolSimilScaleVal (carayolSimilDiagEmb γ) = q := by
    have h₁ := (carayolSimilDiagEmb γ).property.choose_spec.choose_spec.2
    have h₂ : (carayolSimilDiagEmb γ).val.val * carayolStarAdelic (carayolSimilDiagEmb γ).val.val =
        carayolCMInclAdelic D E (New.finAdeleIncl ℚ E ((q : New.𝔸f ℚ) * ((1 : (New.Ô ℚ)ˣ).val : New.𝔸f ℚ))) := by
      change carayolDiagEmbE D E γ.1.val * carayolStarAdelic (carayolDiagEmbE D E γ.1.val) = _
      rw [carayolStarAdelic_diagEmbE, ← map_mul, hq]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [carayolDiagEmbE, quatMap, carayolCMInclAdelic, New.adeleMap_algebraMap]
    exact rat_pos_mul_unit_Ô_inj (carayolSimilScaleVal_pos _) hq_pos
      (New.adeleMap_injective (algebraMap ℚ E) (congrArg QuaternionAlgebra.re (h₁.symm.trans h₂)))
  let c₁ : ℚ := carayolSimilScaleVal g₁; let c₂ : ℚ := carayolSimilScaleVal g₂
  have hc₁_pos : 0 < c₁ := carayolSimilScaleVal_pos g₁; have hc₂_pos : 0 < c₂ := carayolSimilScaleVal_pos g₂
  have hc₂_eq : c₂ = q * c₁ := by
    dsimp only [c₂]; rw [← hg, carayolSimilScaleVal_mul, carayolSimilScaleVal_mul, hγ_scale, k.2.1, mul_one]
  let R₁ (τ : InfinitePlace F) := (carayolBetaRightMat f₁ τ).val; let R₂ (τ : InfinitePlace F) := (carayolBetaRightMat f₂ τ).val
  let R₁inv (τ : InfinitePlace F) := ((carayolBetaRightMat f₁ τ)⁻¹ : GL (Fin 2) ℂ).val
  let R₂inv (τ : InfinitePlace F) := ((carayolBetaRightMat f₂ τ)⁻¹ : GL (Fin 2) ℂ).val
  let γinv : (carayolAlg D E)ˣ := γ.1⁻¹
  let Γ : carayolComplexMatrix F := fun τ ↦ R₁inv τ * carayolRealEmb F d e₀ γinv.val τ * R₂ τ
  let Γinv : carayolComplexMatrix F := fun τ ↦ R₂inv τ * carayolRealEmb F d e₀ γ.1.val τ * R₁ τ
  have hreal_mul (x y : carayolAlg D E) (τ : InfinitePlace F) :
      carayolRealEmb F d e₀ (x * y) τ = carayolRealEmb F d e₀ x τ * carayolRealEmb F d e₀ y τ := by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace d e₀).2.2.1 x y
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace d (hindef.2 τ hτ)).2.2.1 x y
  have hreal_one (τ : InfinitePlace F) : carayolRealEmb F d e₀ 1 τ = 1 := by
    by_cases hτ : τ = τ₀
    · subst hτ; simpa [carayolRealEmb] using (splitQuatToMat_hom_and_trace (F := F) d e₀).1
    · simpa [carayolRealEmb, hτ] using (ramQuatToMat_hom_and_trace (F := F) d (hindef.2 τ hτ)).1
  have hR_mul (f : CarayolSignedFrame d e₀) (τ : InfinitePlace F) :
      (carayolBetaRightMat f τ).val * ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val = 1 ∧
      ((carayolBetaRightMat f τ)⁻¹ : GL (Fin 2) ℂ).val * (carayolBetaRightMat f τ).val = 1 := ⟨by simp, by simp⟩
  have hγ_mul : γinv.val * γ.1.val = 1 := by simp [γinv]
  have hΓ_mul (τ : InfinitePlace F) : Γ τ * Γinv τ = 1 := by
    dsimp [Γ, Γinv]; simp only [mul_assoc]
    rw [← mul_assoc (R₂ τ), (hR_mul f₂ τ).1, one_mul, ← mul_assoc (carayolRealEmb F d e₀ γinv.val τ), ← hreal_mul, hγ_mul, hreal_one, one_mul, (hR_mul f₁ τ).2]
  have hΓ_inv_mul (τ : InfinitePlace F) : Γinv τ * Γ τ = 1 := by
    dsimp [Γ, Γinv]; simp only [mul_assoc]
    rw [← mul_assoc (R₁ τ), (hR_mul f₁ τ).1, one_mul, ← mul_assoc (carayolRealEmb F d e₀ γ.1.val τ), ← hreal_mul,
      show γ.1.val * γinv.val = 1 by simp [γinv], hreal_one, one_mul, (hR_mul f₂ τ).2]
  have hγinv_sq : γinv.val * carayolStar γinv.val = ⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ := by
    have ha := cmCompositum_star_algebraMap F d D.a; have hb := cmCompositum_star_algebraMap F d D.b
    have hcomm (x : carayolAlg D E) : x * ⟨(q : E), 0, 0, 0⟩ = ⟨(q : E), 0, 0, 0⟩ * x := by rcases x with ⟨_, _, _, _⟩; ext <;> simp <;> ring
    have hmul : (γinv.val * γ.1.val) * (carayolStar γ.1.val * carayolStar γinv.val) = ⟨(q : E), 0, 0, 0⟩ * (γinv.val * carayolStar γinv.val) := by
      calc _ = γinv.val * (γ.1.val * carayolStar γ.1.val) * carayolStar γinv.val := by simp only [mul_assoc]
        _ = γinv.val * ⟨(q : E), 0, 0, 0⟩ * carayolStar γinv.val := by rw [hq]
        _ = _ := by rw [hcomm, mul_assoc]
    have h1 : carayolStar γ.1.val * carayolStar γinv.val = 1 := by rw [← carayolStar_mul ha hb, hγ_mul]; ext <;> simp [carayolStar]
    rw [hγ_mul, h1, one_mul] at hmul; have hqinv := congrArg (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ * ·) hmul
    rw [← mul_assoc, show (⟨((q⁻¹ : ℚ) : E), 0, 0, 0⟩ : carayolAlg D E) * ⟨(q : E), 0, 0, 0⟩ = 1 from by ext <;> simp [hq_pos.ne'], one_mul, mul_one] at hqinv; exact hqinv.symm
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
    dsimp [conjJ]; rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ0H, Matrix.conjTranspose_neg, hJ0H]
    simp only [← mul_assoc, hnegJ2]; rw [neg_mul, one_mul, mul_assoc, neg_neg, hJ2]; simp
  have hc₁C : (c₁ : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hc₁_pos.ne'
  have hsc : (c₂ : ℂ) * (((q⁻¹ : ℚ) : ℂ) * ((c₁⁻¹ : ℚ) : ℂ)) = 1 := by rw [hc₂_eq]; push_cast; field_simp [Rat.cast_ne_zero.mpr hq_pos.ne', hc₁C]
  have h_prod_unit (invOp : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (hmul : ∀ A B, invOp (A * B) = invOp B * invOp A) (hinv : ∀ A, invOp (invOp A) = A)
      (hsm : ∀ (r₀ : ℚ) A, invOp ((r₀ : ℂ) • A) = (r₀ : ℂ) • invOp A)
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
  have hsplit_smul (r₀ : ℚ) : splitQuatToMat F d e₀ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by simp [splitQuatToMat]
  have hram_smul (τ : InfinitePlace F) (r₀ : ℚ) : ramQuatToMat F (D := D) d τ (⟨(r₀ : E), 0, 0, 0⟩ : carayolAlg D E) = (r₀ : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ramQuatToMat]
  have hΓ_0_unit : Γ τ₀ * conjJ (Γ τ₀) = 1 := by
    rw [show Γ τ₀ = R₁inv τ₀ * splitQuatToMat F d e₀ γinv.val * R₂ τ₀ by simp [Γ, carayolRealEmb]]
    refine h_prod_unit conjJ hconjJ_mul hconjJ_conjJ (fun r₀ A ↦ by simp [conjJ, Matrix.conjTranspose_smul]) (hR_mul f₁ τ₀).2 ?_ ?_ ?_
    · simpa [R₁, carayolBetaRightMat, conjJ, hβ₁, hsplit_smul] using f₁.isPos.1.choose_spec.symm
    · dsimp [conjJ]; rw [← splitQuatToMat_star d e₀ γinv.val, ← (splitQuatToMat_hom_and_trace d e₀).2.2.1, hγinv_sq, hsplit_smul]
    · simpa [R₂, carayolBetaRightMat, conjJ, hβ₂, hsplit_smul] using f₂.isPos.1.choose_spec.symm
  have hΓ_τ_unit : ∀ τ, τ ≠ τ₀ → Γ τ * (Γ τ)ᴴ = 1 := fun τ hne ↦ by
    have hram := hindef.2 τ hne; rw [show Γ τ = R₁inv τ * ramQuatToMat F d τ γinv.val * R₂ τ by simp [Γ, hne, carayolRealEmb]]
    refine h_prod_unit Matrix.conjTranspose Matrix.conjTranspose_mul Matrix.conjTranspose_conjTranspose
      (fun r₀ A ↦ by simp [Matrix.conjTranspose_smul]) (hR_mul f₁ τ).2 ?_ ?_ ?_
    · simpa [R₁, carayolBetaRightMat, hne, hβ₁, hram_smul] using (exists_gl2_mul_conjTranspose_eq (f₁.isPos.2 τ hne)).choose_spec
    · rw [← ramQuatToMat_star d hram γinv.val, ← (ramQuatToMat_hom_and_trace d hram).2.2.1, hγinv_sq, hram_smul]
    · simpa [R₂, carayolBetaRightMat, hne, hβ₂, hram_smul] using (exists_gl2_mul_conjTranspose_eq (f₂.isPos.2 τ hne)).choose_spec
  obtain ⟨u, gℝ, hu_unit, hdet_pos, hΓ₀⟩ := carayol_symp_unitary_decomp (Γ τ₀) hΓ_0_unit
  have hgℝ_inv_w : gℝ⁻¹ • w₁ = w₂ := by
    obtain ⟨d₀, e, _, hγ_eq⟩ := carayolSimilRatPos_hilbert90 (D := D) (τ₀ := τ₀) γ.2
    have hz_d₀ : D.toGL2Real τ₀ hsplit d₀ • z₁ = z₂ := (carayolSimilActUHP_eq τ₀ hsplit γ hγ_eq z₁).symm.trans hz
    let fs₁ := carayolFrameShift hindef d (e₀ := e₀) g₁; let fs₂ := carayolFrameShift hindef d (e₀ := e₀) g₂
    obtain ⟨u₁, hu₁, hR₁_sp⟩ := fs₁.2.2; obtain ⟨u₂, hu₂, hR₂_sp⟩ := fs₂.2.2
    have hu₁_ne : u₁ ≠ 0 := fun h ↦ by simp [h] at hu₁
    have hs₁_ne : ((Real.sqrt c₁ : ℂ) * u₁) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₁_pos)).ne') hu₁_ne
    have hR₁inv_sp : R₁inv τ₀ = ((Real.sqrt c₁ : ℂ) * u₁)⁻¹ • ((fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) := by
      have hm : R₁ τ₀ * (((Real.sqrt c₁ : ℂ) * u₁)⁻¹ • ((fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ))) = 1 := by
        rw [show R₁ τ₀ = _ from hR₁_sp, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hs₁_ne, one_smul,
          ← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; simp
      calc R₁inv τ₀ = R₁inv τ₀ * (R₁ τ₀ * (((Real.sqrt c₁ : ℂ) * u₁)⁻¹ • ((fs₁.1⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)))) := by rw [hm, mul_one]
        _ = _ := by rw [← mul_assoc, (hR_mul f₁ τ₀).2, one_mul]
    have hγinv_eq : γinv.val = (e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val := by
      have h1 : ((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val = 1 := by
        rw [hγ_eq, smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul,
          ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      calc γinv.val = (((e⁻¹ : Eˣ).val • quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) * γ.1.val) * γinv.val := by rw [h1, one_mul]
        _ = _ := by rw [mul_assoc, show γ.1.val * γinv.val = 1 by simp [γinv], mul_one]
    have hd₀_mat : splitQuatToMat F d e₀ (quatMap (algebraMap F E) (d₀⁻¹ : D.Carrierˣ).val) =
        ((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ) := by
      have hmap (x : D.Carrier) : splitQuatToMat F d e₀ (quatMap (algebraMap F E) x) =
          (e₀ (quatMap (Lib.HilbertModularForms.realEmb τ₀) x)).map (algebraMap ℝ ℂ) := by
        rcases x with ⟨x₀, x₁, x₂, x₃⟩
        have hqr : quatMap (Lib.HilbertModularForms.realEmb τ₀) ⟨x₀, x₁, x₂, x₃⟩ =
            Lib.HilbertModularForms.realEmb τ₀ x₀ • (1 : D.atInfPlace τ₀) +
            Lib.HilbertModularForms.realEmb τ₀ x₁ • (⟨0, 1, 0, 0⟩ : D.atInfPlace τ₀) +
            Lib.HilbertModularForms.realEmb τ₀ x₂ • (⟨0, 0, 1, 0⟩ : D.atInfPlace τ₀) +
            Lib.HilbertModularForms.realEmb τ₀ x₃ • (⟨0, 0, 0, 1⟩ : D.atInfPlace τ₀) := by ext <;> simp [quatMap]
        have hc (r : F) : cmEmbAt F d τ₀ (algebraMap F E r) = (Lib.HilbertModularForms.realEmb τ₀ r : ℂ) :=
          (cmEmbAt_spec d τ₀).1 r
        rw [hqr, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
        ext i j; simp [splitQuatToMat, quatMap, hc]; fin_cases i <;> fin_cases j <;> simp
      rw [← map_inv (D.toGL2Real τ₀ hsplit)]; simpa [QuatAlg.toGL2Real, e₀] using hmap (d₀⁻¹ : D.Carrierˣ).val
    have hsplit_γinv : splitQuatToMat F d e₀ γinv.val =
        cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val • (((D.toGL2Real τ₀ hsplit d₀)⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ)) := by
      have hsc_sp (c : E) (x : carayolAlg D E) : splitQuatToMat F d e₀ (c • x) = cmEmbAt F d τ₀ c • splitQuatToMat F d e₀ x := by
        rcases x with ⟨_, _, _, _⟩; simp [splitQuatToMat, smul_add, smul_smul, map_mul]
      rw [hγinv_eq, hsc_sp, hd₀_mat]
    let A : GL (Fin 2) ℝ := fs₁.1⁻¹ * (D.toGL2Real τ₀ hsplit d₀)⁻¹ * fs₂.1
    let lam0 : ℂ := ((Real.sqrt c₁ : ℂ) * u₁)⁻¹ * cmEmbAt F d τ₀ (e⁻¹ : Eˣ).val * ((Real.sqrt c₂ : ℂ) * u₂)
    have hlam0_ne : lam0 ≠ 0 := mul_ne_zero (mul_ne_zero (inv_ne_zero hs₁_ne) ((map_ne_zero_iff _ (cmEmbAt F d τ₀).injective).mpr (e⁻¹).ne_zero))
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Rat.cast_pos.mpr hc₂_pos)).ne') (fun h ↦ by simp [h] at hu₂))
    have hΓ_sp : Γ τ₀ = lam0 • A.val.map (algebraMap ℝ ℂ) := by
      rw [show Γ τ₀ = R₁inv τ₀ * splitQuatToMat F d e₀ γinv.val * R₂ τ₀ by simp [Γ, carayolRealEmb], hR₁inv_sp, hsplit_γinv, show R₂ τ₀ = _ from hR₂_sp]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, A, Units.val_mul, Matrix.map_mul, mul_assoc]; congr 1; ring
    have h1_map : (1 : Matrix (Fin 2) (Fin 2) ℝ).map (algebraMap ℝ ℂ) = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
    have hdiff : (A * gℝ⁻¹).val.map (algebraMap ℝ ℂ) = (u * lam0⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      have h2 := congrArg (fun M ↦ lam0⁻¹ • (M * (gℝ⁻¹ : GL (Fin 2) ℝ).val.map (algebraMap ℝ ℂ))) (hΓ_sp.symm.trans hΓ₀)
      simp only [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hlam0_ne, one_smul, ← Matrix.map_mul, ← Units.val_mul,
        mul_inv_cancel, Units.val_one] at h2
      rw [h1_map, mul_comm lam0⁻¹ u] at h2; simpa only [← Units.val_mul, Matrix.map_mul] using h2
    let s : ℝ := (A * gℝ⁻¹).val 0 0
    have hs_ℂ : (s : ℂ) = u * lam0⁻¹ := by simpa [s] using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hdiff
    have hs_ne : s ≠ 0 := fun hs0 ↦ by
      rw [hs0, Complex.ofReal_zero] at hs_ℂ; exact (mul_ne_zero (fun h ↦ by simp [h] at hu_unit) (inv_ne_zero hlam0_ne)) hs_ℂ.symm
    have hAg : (A * gℝ⁻¹).val = s • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; apply Complex.ofReal_injective
      have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M i j) hdiff
      change (algebraMap ℝ ℂ) ((A * gℝ⁻¹).val i j) = (u * lam0⁻¹) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j at hij
      rw [← hs_ℂ] at hij
      change (algebraMap ℝ ℂ) ((A * gℝ⁻¹).val i j) = (algebraMap ℝ ℂ) ((s • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)
      rw [hij]; fin_cases i <;> fin_cases j <;> simp
    have hAg_triv (z : UpperHalfPlane) : (A * gℝ⁻¹) • z = z := by
      have hdet : 0 < (A * gℝ⁻¹).det.val := by rw [Matrix.GeneralLinearGroup.val_det_apply, hAg, Matrix.det_smul, Matrix.det_one]; simp [sq_pos_iff.mpr hs_ne]
      apply UpperHalfPlane.ext; rw [UpperHalfPlane.coe_smul_of_det_pos hdet]; simp [UpperHalfPlane.num, UpperHalfPlane.denom, hAg]; field_simp [Complex.ofReal_ne_zero.mpr hs_ne]
    have hgℝ_eq_A : gℝ⁻¹ • w₁ = A⁻¹ • w₁ := by
      have htr : (A * gℝ⁻¹)⁻¹ • w₁ = w₁ := by
        rw [inv_smul_eq_iff]; exact (hAg_triv w₁).symm
      calc gℝ⁻¹ • w₁ = gℝ⁻¹ • ((A * gℝ⁻¹)⁻¹ • w₁) := by rw [htr]
        _ = (gℝ⁻¹ * (A * gℝ⁻¹)⁻¹) • w₁ := (mul_smul _ _ _).symm
        _ = A⁻¹ • w₁ := by rw [_root_.mul_inv_rev, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [hgℝ_eq_A]
    have hAinv : A⁻¹ = (fs₂.1⁻¹ * D.toGL2Real τ₀ hsplit d₀) * fs₁.1 := by
      simp only [A, _root_.mul_inv_rev, inv_inv, mul_assoc]
    rw [hAinv, mul_smul (fs₂.1⁻¹ * D.toGL2Real τ₀ hsplit d₀) fs₁.1]
    change (fs₂.1⁻¹ * D.toGL2Real τ₀ hsplit d₀) • (fs₁.1 • (fs₁.1⁻¹ • z₁)) = fs₂.1⁻¹ • z₂
    rw [← mul_smul fs₁.1, mul_inv_cancel, one_smul, mul_smul, hz_d₀]
  let sgn : InfinitePlace F → ℝ := fun _ ↦ -1
  have hsgn : ∀ τ, sgn τ = 1 ∨ sgn τ = -1 := fun _ ↦ Or.inr rfl
  have htz := carayolTangentMap_intertwines τ₀ sgn hsgn w₁; have htz' := carayolTangentMap_intertwines τ₀ sgn hsgn w₂
  let toFun : carayolTangentSpace F → carayolTangentSpace F := fun v τ i j ↦
    carayolTangentMap τ₀ sgn w₂ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ') τ i j
  let invFun : carayolTangentSpace F → carayolTangentSpace F := fun w τ i j ↦
    carayolTangentMap τ₀ sgn w₁ (fun τ' ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ') τ i j
  have hinv_toFun (v) : carayolTangentInvMap τ₀ sgn w₂ (fun τ ↦ Matrix.of (toFun v τ)) = fun τ' ↦ carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ'')) τ' * Γ τ' := htz'.1 _
  have hinv_invFun (w) : carayolTangentInvMap τ₀ sgn w₁ (fun τ ↦ Matrix.of (invFun w τ)) = fun τ' ↦ carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (w τ'')) τ' * Γinv τ' := htz.1 _
  have hJ_conj (X : carayolComplexMatrix F) : (fun τ' ↦ (carayolJ τ₀ sgn w₁ X) τ' * Γ τ') = carayolJ τ₀ sgn w₂ (fun τ' ↦ X τ' * Γ τ') := by
    funext τ; by_cases hτ : τ = τ₀
    · subst hτ
      have hconj : gℝ.val * uhpComplexMatrix w₂ = uhpComplexMatrix w₁ * gℝ.val := by
        simpa only [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, show gℝ • w₂ = w₁ by simp [← hgℝ_inv_w]] using
          congrArg (· * gℝ.val) (uhpComplexMatrix_conj_eq gℝ hdet_pos w₂)
      have hconjC : Γ τ * (uhpComplexMatrix w₂).map (algebraMap ℝ ℂ) = (uhpComplexMatrix w₁).map (algebraMap ℝ ℂ) * Γ τ := by
        rw [hΓ₀, smul_mul_assoc, mul_smul_comm, ← Matrix.map_mul, ← Matrix.map_mul, hconj]
      simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_smul_comm, smul_mul_assoc, mul_assoc, hconjC]
    · simp only [carayolJ, LinearMap.coe_mk, AddHom.coe_mk, hτ, ↓reduceIte, smul_mul_assoc]
  have hinv_eq {X : carayolComplexMatrix F} {w : carayolTangentSpace F} (h : carayolTangentMap τ₀ sgn w₁ X = fun τ'' ↦ Matrix.of (w τ'')) :
      carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (w τ'')) = X := by rw [← h, htz.1]
  have hadd (v₁ v₂ : carayolTangentSpace F) : toFun (v₁ + v₂) = toFun v₁ + toFun v₂ := by
    let Rv₁ := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₁ τ'')); let Rv₂ := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v₂ τ''))
    have hi := hinv_eq (by rw [htz.2.2.1, htz.2.1, htz.2.1]; rfl : carayolTangentMap τ₀ sgn w₁ (Rv₁ + Rv₂) = fun τ'' ↦ Matrix.of ((v₁ + v₂) τ''))
    have hm : (fun τ' ↦ (Rv₁ + Rv₂) τ' * Γ τ') = (fun τ' ↦ Rv₁ τ' * Γ τ') + (fun τ' ↦ Rv₂ τ' * Γ τ') := by funext τ'; simp [add_mul]
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.1]; rfl
  have hsmul_real (r₀ : ℝ) (v : carayolTangentSpace F) : toFun (r₀ • v) = r₀ • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.1, htz.2.1]; rfl : carayolTangentMap τ₀ sgn w₁ (r₀ • Rv) = fun τ'' ↦ Matrix.of ((r₀ • v) τ''))
    have hm : (fun τ' ↦ (r₀ • Rv) τ' * Γ τ') = r₀ • (fun τ' ↦ Rv τ' * Γ τ') := by funext τ'; simp
    ext τ i j; simp only [toFun, hi, hm, htz'.2.2.2.1]; rfl
  have hsmul_I (v : carayolTangentSpace F) : toFun (Complex.I • v) = Complex.I • toFun v := by
    let Rv := carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (v τ''))
    have hi := hinv_eq (by rw [htz.2.2.2.2, htz.2.1]; rfl : carayolTangentMap τ₀ sgn w₁ (carayolJ τ₀ sgn w₁ Rv) = fun τ'' ↦ Matrix.of ((Complex.I • v) τ''))
    ext τ i j; simp only [toFun, hi, hJ_conj, htz'.2.2.2.2]; rfl
  have hsmul_C (c : ℂ) (v : carayolTangentSpace F) : toFun (c • v) = c • toFun v := by
    have hdec (x : carayolTangentSpace F) : c • x = c.re • x + c.im • (Complex.I • x) := by
      ext τ i j; simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]; linear_combination (congrArg (· * x τ i j) (Complex.re_add_im c)).symm
    rw [hdec v, hadd, hsmul_real, hsmul_real, hsmul_I, ← hdec (toFun v)]
  let ΦLin : carayolTangentSpace F ≃ₗ[ℂ] carayolTangentSpace F :=
    { toFun := toFun, invFun := invFun, map_add' := hadd, map_smul' := hsmul_C
      left_inv v := by ext τ i j; simp only [invFun, hinv_toFun, mul_assoc, hΓ_mul, mul_one]; exact congrFun (congrFun (congrFun (htz.2.1 _) τ) i) j
      right_inv w := by ext τ i j; simp only [toFun, hinv_invFun, mul_assoc, hΓ_inv_mul, mul_one]; exact congrFun (congrFun (congrFun (htz'.2.1 _) τ) i) j }
  let Φ : carayolTangentSpace F ≃L[ℂ] carayolTangentSpace F :=
    { toLinearEquiv := ΦLin, continuous_toFun := ΦLin.toLinearMap.continuous_of_finiteDimensional, continuous_invFun := ΦLin.symm.toLinearMap.continuous_of_finiteDimensional }
  have hΦ_map (y : carayolAlg D E) : Φ (carayolBetaPeriodMap f₁ w₁ y) = carayolBetaPeriodMap f₂ w₂ (y * γinv.val) := by
    ext τ i j; change toFun (carayolBetaPeriodMap f₁ w₁ y) τ i j = _
    have hinv : carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolBetaPeriodMap f₁ w₁ y τ'')) = fun τ' ↦ carayolRealEmb F d e₀ y τ' * R₁ τ' := htz.1 _
    have hmul (τ' : InfinitePlace F) : (carayolRealEmb F d e₀ y τ' * R₁ τ') * Γ τ' = carayolRealEmb F d e₀ (y * γinv.val) τ' * R₂ τ' := by
      dsimp [Γ]; simp only [mul_assoc]; rw [← mul_assoc (R₁ τ'), (hR_mul f₁ τ').1, one_mul, ← mul_assoc, ← hreal_mul]
    simp only [toFun, hinv, hmul]; rfl
  have hfx₂ : f₂.x.val = carayolDiagEmbE D E γ.1.val * f₁.x.val * k.1.val.val := by
    change (1 * g₂.val).val = _; rw [← hg]; simp [f₁, carayolSignedFrameMulSimil, carayolSignedFrameOne, mul_assoc]; rfl
  have hfx_rel (y : carayolAlg D E) : carayolDiagEmbE D E (y * γinv.val) * f₂.x.val = (carayolDiagEmbE D E y * f₁.x.val) * k.1.val.val := by
    rw [map_mul, hfx₂]; simp only [mul_assoc]; rw [← mul_assoc (carayolDiagEmbE D E γinv.val), ← map_mul, hγ_mul, map_one, one_mul]
  have hlat_iff (y : carayolAlg D E) : y ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x ↔ y * γinv.val ∈ carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x := by
    change carayolDiagEmbE D E y * f₁.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b ↔ carayolDiagEmbE D E (y * γinv.val) * f₂.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b
    rw [hfx_rel]; exact ⟨fun h ↦ (k.2.2.1 _ h).1, fun h ↦ by simpa [mul_assoc, ← Units.val_mul] using (k.2.2.1 _ h).2⟩
  have hArch_Γ (X Y : carayolComplexMatrix F) : carayolArchRiemann d e₀ P.α.val (fun τ ↦ X τ * Γ τ) (fun τ ↦ Y τ * Γ τ) = carayolArchRiemann d e₀ P.α.val X Y := by
    have h0_term : (X τ₀ * Γ τ₀) * ((-sympJ0C) * (Y τ₀ * Γ τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val =
        X τ₀ * ((-sympJ0C) * (Y τ₀)ᴴ * sympJ0C) * splitQuatToMat F d e₀ P.α.val := by
      change (X τ₀ * Γ τ₀) * conjJ (Y τ₀ * Γ τ₀) * splitQuatToMat F d e₀ P.α.val = _
      rw [hconjJ_mul, mul_assoc (X τ₀) (Γ τ₀), ← mul_assoc (Γ τ₀), hΓ_0_unit, one_mul]
    have hτ_term : ∀ τ ∈ Finset.univ.erase τ₀, (X τ * Γ τ) * (Y τ * Γ τ)ᴴ * ramQuatToMat F d τ P.α.val = X τ * (Y τ)ᴴ * ramQuatToMat F d τ P.α.val :=
      fun τ hmem ↦ by rw [Matrix.conjTranspose_mul, mul_assoc (X τ) (Γ τ), ← mul_assoc (Γ τ), hΓ_τ_unit τ (Finset.mem_erase.mp hmem).1, one_mul]
    simp only [carayolArchRiemann, h0_term]; rw [Finset.sum_congr rfl fun τ hmem ↦ by rw [hτ_term τ hmem]]
  refine ⟨Φ, fun u ↦ ?_, fun q₀ u ↦ ?_, fun u v ↦ ?_, fun a ha y₁ y₂ hy₁ hy₂ ↦ ?_⟩
  · let ΦZ : carayolTangentSpace F ≃ₗ[ℤ] carayolTangentSpace F := Φ.toLinearEquiv.restrictScalars ℤ
    have him : ⇑ΦZ '' (carayolBetaPeriodMap f₁ w₁ '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f₁.x : Set _)) =
        carayolBetaPeriodMap f₂ w₂ '' (carayolSelfDualFrameLat 𝒪 d P.α Q b f₂.x : Set _) := by
      ext w; constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y * γinv.val, (hlat_iff y).mp hy, (hΦ_map y).symm⟩
      · rintro ⟨y, hy, rfl⟩; refine ⟨carayolBetaPeriodMap f₁ w₁ (y * γ.1.val), ⟨y * γ.1.val, (hlat_iff _).mpr (by simpa [γinv, mul_assoc] using hy), rfl⟩, ?_⟩
        change Φ (carayolBetaPeriodMap f₁ w₁ (y * γ.1.val)) = _; rw [hΦ_map]; simp [γinv, mul_assoc]
    have hmap : Submodule.map ΦZ.toLinearMap (carayolBetaPeriodLattice 𝒪 d P.α Q b f₁ w₁) = carayolBetaPeriodLattice 𝒪 d P.α Q b f₂ w₂ := by
      simp only [carayolBetaPeriodLattice, Submodule.map_span, LinearEquiv.coe_coe, him]
    rw [← hmap]; exact ⟨fun hu ↦ Submodule.mem_map_of_mem hu, fun hu ↦ by obtain ⟨w, hw, hwu⟩ := Submodule.mem_map.mp hu; rwa [ΦZ.injective hwu] at hw⟩
  · ext τ i j; change toFun (carayolQuatActionFun d e₀ w₁ q₀ u) τ i j = carayolQuatActionFun d e₀ w₂ q₀ (Φ u) τ i j
    have hinv_q : carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (carayolQuatActionFun d e₀ w₁ q₀ u τ'')) =
        fun τ' ↦ carayolRealEmb F d e₀ q₀ τ' * carayolTangentInvMap τ₀ sgn w₁ (fun τ'' ↦ Matrix.of (u τ'')) τ' := htz.1 _
    change carayolTangentMap τ₀ sgn w₂ _ τ i j = carayolTangentMap τ₀ sgn w₂
      (fun τ' ↦ carayolRealEmb F d e₀ q₀ τ' * carayolTangentInvMap τ₀ sgn w₂ (fun τ'' ↦ Matrix.of (toFun u τ'')) τ') τ i j
    rw [hinv_q, hinv_toFun u]; simp_rw [mul_assoc]
  · change carayolHermitianPair d e₀ P.α.val sgn N₁ w₂ (toFun u) (toFun v) = carayolHermitianPair d e₀ P.α.val sgn N₁ w₁ u v
    simp only [carayolHermitianPair]; rw [hinv_toFun u, hinv_toFun v, ← hJ_conj, hArch_Γ, hArch_Γ]
  · rw [hΦ_map]
    have hsub : carayolBetaPeriodMap f₂ w₂ (y₁ * γinv.val) - carayolBetaPeriodMap f₂ w₂ y₂ = carayolBetaPeriodMap f₂ w₂ (y₁ * γinv.val - y₂) := by
      have hsub_mat : (fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val - y₂) τ' * R₂ τ') + (fun τ' ↦ carayolRealEmb F d e₀ y₂ τ' * R₂ τ') =
          fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val) τ' * R₂ τ' := by
        funext τ'; simp only [Pi.add_apply]; by_cases hτ : τ' = τ₀
        · subst hτ; simp only [carayolRealEmb, ↓reduceIte, ← add_mul, ← (splitQuatToMat_hom_and_trace d e₀).2.1, sub_add_cancel]
        · simp only [carayolRealEmb, hτ, ↓reduceIte, ← add_mul, ← (ramQuatToMat_hom_and_trace d (hindef.2 τ' hτ)).2.1, sub_add_cancel]
      ext τ i j
      have hneg := congrFun (congrFun (congrFun (htz'.2.2.1 (fun τ' ↦ carayolRealEmb F d e₀ (y₁ * γinv.val - y₂) τ' * R₂ τ')
        (fun τ' ↦ carayolRealEmb F d e₀ y₂ τ' * R₂ τ')) τ) i) j
      rw [hsub_mat] at hneg; exact (eq_sub_of_add_eq hneg.symm).symm
    rw [hsub]; refine Submodule.subset_span ⟨y₁ * γinv.val - y₂, ?_, rfl⟩
    change carayolDiagEmbE D E (y₁ * γinv.val - y₂) * f₂.x.val ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b
    have hk_a : carayolDiagEmbE D E a * k.1.val.val - carayolDiagEmbE D E a ∈ carayolSelfDualAdelicLat 𝒪 d P.α Q b := by
      refine k.2.2.2 _ fun u hu ↦ ?_
      have hdom : Continuous (QuaternionAlgebra.equivTuple (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.a) 0
          (((algebraMap E (New.𝔸f E)).comp (algebraMap F E)) D.b) : carayolAdelicAlg D E → Fin 4 → New.𝔸f E) := continuous_induced_dom
      by_contra hne
      let v := N₁ • ((m : ℤ) • (carayolDiagEmbE D E a * (1 : carayolAdelicUnits D E).val))
      let c := carayolDiagEmbE D E (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D E P.α.val
      have heq : (fun u' ↦ quatTrd (u' * carayolDiagEmbE D E (carayolSkewElem F D d) * carayolStarAdelic v * carayolDiagEmbE D E P.α.val)) =
          fun u' ↦ 2 * (u' * c).re := funext fun u' ↦ by simp [quatTrd, c, mul_assoc]
      have hpc : Continuous (fun u' ↦ carayolAdelicPairing P.α u' v) := continuous_ψf'.comp (by
        rw [heq]; exact continuous_const.mul (((continuous_apply 0).comp hdom).comp (continuous_carayolAdelicAlg_mul_right' c)))
      have hℳ_open := (isOpen_and_commensurable_carayolSelfDual 𝒪 d P.α Q b 1).1
      obtain ⟨x, hxM, hxne⟩ := (denseRange_carayolDiagEmbE_mul' (F := F) (D := D) (E := E) 1).exists_mem_open
        (hℳ_open.inter ((isClosed_singleton (x := (1 : Circle))).isOpen_compl.preimage hpc)) ⟨u, hu, by simpa [v] using hne⟩
      exact hxne (by
        have hma : ∃ k' : ℤ, (N₁ : ℚ) * carayolBetaForm P.α (carayolSignedFrameOne hindef d e₀).β.val x ((m : ℤ) • a) = k' := by
          obtain ⟨k', hk'⟩ := ha x hxM
          have hst_a : carayolStar ((m : ℤ) • a) = (m : ℤ) • carayolStar a := by rcases a with ⟨_, _, _, _⟩; ext <;> simp [carayolStar, zsmul_eq_mul]
          have hP_1 : P.α.val * (P.α⁻¹ : _).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          have hbf : carayolBetaForm P.α 1 x ((m : ℤ) • a) = (m : ℚ) * carayolForm P.α (carayolTwistSkew F D d P.α) x a := by
            rw [carayolBetaForm, hst_a, mul_one, mul_smul_comm, smul_mul_assoc, map_zsmul, map_zsmul, zsmul_eq_mul]
            congr 1; simp only [carayolForm, carayolTwistSkew, carayolInv, mul_assoc]
            rw [← mul_assoc P.α.val, hP_1, one_mul]
          refine ⟨k', ?_⟩; change (N₁ : ℚ) * carayolBetaForm P.α 1 x ((m : ℤ) • a) = k'
          rw [hbf, ← mul_assoc, mul_comm (N₁ : ℚ) (m : ℚ)]; simpa [Nat.cast_mul] using hk'
        have h := (carayolAdelicPairing_frame_iff' P.α (carayolSignedFrameOne hindef d e₀).isFrame N₁ x ((m : ℤ) • a)).mpr hma
        have h1x : (carayolSignedFrameOne hindef d e₀).x.val = 1 := rfl
        simpa [v, map_zsmul, smul_mul_assoc, h1x] using h)
    have heq : carayolDiagEmbE D E (y₁ * γinv.val - y₂) * f₂.x.val =
        (carayolDiagEmbE D E y₁ * f₁.x.val - carayolDiagEmbE D E a) * k.1.val.val +
          (carayolDiagEmbE D E a * k.1.val.val - carayolDiagEmbE D E a) -
          (carayolDiagEmbE D E y₂ * f₂.x.val - carayolDiagEmbE D E a) := by rw [map_sub, sub_mul, hfx_rel y₁, sub_mul]; abel
    rw [heq]; exact sub_mem (add_mem (k.2.2.1 _ hy₁).1 hk_a) hy₂

end ForwardConj

end Lib.HilbertGalois.Carayol
