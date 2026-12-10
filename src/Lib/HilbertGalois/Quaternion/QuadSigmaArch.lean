module

public import Lib.HilbertGalois.Quaternion.BergmanBase
public import Lib.HilbertGalois.Quaternion.QuadTwistedActionBase
import Mathlib.Tactic.TypeStar

/-!
# The Galois involution on archimedean data of `F₀ = F(√d)`

Equivariance of the Möbius action, the automorphy factor, the Bergman kernel and `prodIm` under
`σ` acting on `GL₂(F₀)` (`quadSigmaGL2`) and on `ℍ^{F₀}` (`quadSigmaHalfSpace`):

* `quadSigmaHalfSpace_smul`: `σ(γ • z) = σ(γ) • σ(z)`.
* `automorphyFactor_quadSigma`: `j_k(σ γ, σ z) = j_k(γ, z)`.
* `bergmanKernel_quadSigma`, `prodIm_quadSigmaHalfSpace`: `σ`-invariance.

Also public forms of the cocycle relation for `automorphyFactor`.
-/

@[expose] public section
noncomputable section

open NumberField Lib.HilbertModularForms
open scoped Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section Cocycle

variable {F : Type*} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

theorem automorphyFactor_one_eq (k : ℤ) (z : HilbertHalfSpace F) :
    automorphyFactor k (1 : GL (Fin 2) F) z = 1 := by
  simpa [slash] using congrFun (slash_one k (fun _ : HilbertHalfSpace F ↦ (1 : ℂ))) z

theorem automorphyFactor_mul_of_mem (k : ℤ) {γ₁ γ₂ : GL (Fin 2) F}
    (hγ₁ : γ₁ ∈ GL2Plus F) (hγ₂ : γ₂ ∈ GL2Plus F) (w : HilbertHalfSpace F) :
    automorphyFactor k (γ₁ * γ₂) w =
      automorphyFactor k γ₁ (γ₂ • w) * automorphyFactor k γ₂ w := by
  simpa [slash, mul_comm] using congrFun (slash_mul k hγ₁ hγ₂ (fun _ ↦ (1 : ℂ))) w

theorem automorphyFactor_inv_smul_mul (k : ℤ) {γ : GL (Fin 2) F} (hγ : γ ∈ GL2Plus F)
    (w : HilbertHalfSpace F) :
    automorphyFactor k γ⁻¹ (γ • w) * automorphyFactor k γ w = 1 := by
  rw [← automorphyFactor_mul_of_mem k (inv_mem hγ) hγ, inv_mul_cancel, automorphyFactor_one_eq]

end Cocycle

variable (F : Type) [Field F] [NumberField F] [Algebra F New.Ω]
variable {d : ℕ} [NumberField.IsTotallyReal (quadExtField F d)]

omit [NumberField F] in
theorem realEmb_quadSigmaInfPlace (w : InfinitePlace (quadExtField F d)) :
    realEmb (quadSigmaInfPlace F d w) = (realEmb w).comp (quadExtGalAut F d).toRingHom := by
  have hreal : (quadSigmaInfPlace F d w).embedding =
      w.embedding.comp (quadExtGalAut F d).toRingHom := by
    rcases InfinitePlace.mk_eq_iff.mp
      (InfinitePlace.mk_embedding (quadSigmaInfPlace F d w)) with h | h
    · exact h
    · have hconj : ComplexEmbedding.conjugate (quadSigmaInfPlace F d w).embedding =
          (quadSigmaInfPlace F d w).embedding :=
        InfinitePlace.isReal_iff.mp (IsTotallyReal.isReal (quadSigmaInfPlace F d w))
      rwa [hconj] at h
  refine RingHom.ext fun x ↦ Complex.ofReal_injective ?_
  simp [realEmb, InfinitePlace.embedding_of_isReal_apply, hreal]

omit [NumberField F] in
theorem toGLReal_quadSigmaInfPlace (w : InfinitePlace (quadExtField F d))
    (γ : GL (Fin 2) (quadExtField F d)) :
    toGLReal (quadSigmaInfPlace F d w) γ = toGLReal w (quadSigmaGL2 F d γ) := by
  ext i j
  simp [toGLReal, quadSigmaGL2, realEmb_quadSigmaInfPlace F w]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
theorem quadSigmaGL2_mem_GL2Plus {γ : GL (Fin 2) (quadExtField F d)}
    (hγ : γ ∈ GL2Plus (quadExtField F d)) :
    quadSigmaGL2 F d γ ∈ GL2Plus (quadExtField F d) := by
  rw [mem_GL2Plus_iff] at hγ ⊢
  have hdet : ((quadSigmaGL2 F d γ).det : quadExtField F d) =
      quadExtGalAut F d (γ.det : quadExtField F d) := by
    change ((quadExtGalAut F d).toRingHom.mapMatrix
      (γ : Matrix (Fin 2) (Fin 2) (quadExtField F d))).det = _
    rw [← RingHom.map_det]; rfl
  rw [hdet]
  exact hγ.map (quadExtGalAut F d).toRingHom

/-- `σ(γ • z) = σ(γ) • σ(z)`. -/
theorem quadSigmaHalfSpace_smul (γ : GL (Fin 2) (quadExtField F d))
    (z : HilbertHalfSpace (quadExtField F d)) :
    quadSigmaHalfSpace F d (γ • z) = quadSigmaGL2 F d γ • quadSigmaHalfSpace F d z := by
  ext w
  change ((γ • z) (quadSigmaInfPlace F d w) : ℂ) =
    ((quadSigmaGL2 F d γ • quadSigmaHalfSpace F d z) w : ℂ)
  simp [HilbertModularForms.smul_apply, quadSigmaHalfSpace, toGLReal_quadSigmaInfPlace F w]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
theorem quadSigmaHalfSpace_involutive
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (z : HilbertHalfSpace (quadExtField F d)) :
    quadSigmaHalfSpace F d (quadSigmaHalfSpace F d z) = z := by
  funext w
  change z (quadSigmaInfPlace F d (quadSigmaInfPlace F d w)) = z w
  rw [quadSigmaInfPlace_involutive F hσ]

omit [NumberField F] [NumberField.IsTotallyReal (quadExtField F d)] in
theorem quadSigmaInfPlace_bijective
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) :
    Function.Bijective (quadSigmaInfPlace F d) :=
  ⟨fun w₁ w₂ h ↦ by
    simpa [quadSigmaInfPlace_involutive F hσ] using congrArg (quadSigmaInfPlace F d) h,
   fun w ↦ ⟨quadSigmaInfPlace F d w, quadSigmaInfPlace_involutive F hσ w⟩⟩

/-- `j_k(σ γ, σ z) = j_k(γ, z)`. -/
theorem automorphyFactor_quadSigma
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (k : ℤ)
    (γ : GL (Fin 2) (quadExtField F d)) (z : HilbertHalfSpace (quadExtField F d)) :
    automorphyFactor k (quadSigmaGL2 F d γ) (quadSigmaHalfSpace F d z) =
      automorphyFactor k γ z := by
  simp only [automorphyFactor, detNormFactor]
  have hnorm : Algebra.norm ℚ ((quadSigmaGL2 F d γ).det : quadExtField F d) =
      Algebra.norm ℚ (γ.det : quadExtField F d) := by
    have hdet : ((quadSigmaGL2 F d γ).det : quadExtField F d) =
        quadExtGalAut F d (γ.det : quadExtField F d) := by
      change ((quadExtGalAut F d).toRingHom.mapMatrix
        (γ : Matrix (Fin 2) (Fin 2) (quadExtField F d))).det = _
      rw [← RingHom.map_det]; rfl
    rw [hdet]
    exact Algebra.norm_eq_of_algEquiv ((quadExtGalAut F d).restrictScalars ℚ) _
  rw [hnorm]
  congr 1
  refine Fintype.prod_bijective (quadSigmaInfPlace F d) (quadSigmaInfPlace_bijective F hσ)
    _ _ fun w ↦ ?_
  simp [toGLReal_quadSigmaInfPlace F w, quadSigmaHalfSpace]

omit [NumberField.IsTotallyReal (quadExtField F d)] in
theorem prodIm_quadSigmaHalfSpace
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d)
    (z : HilbertHalfSpace (quadExtField F d)) :
    prodIm (quadSigmaHalfSpace F d z) = prodIm z :=
  Fintype.prod_bijective (quadSigmaInfPlace F d) (quadSigmaInfPlace_bijective F hσ) _ _
    fun _ ↦ rfl

omit [NumberField.IsTotallyReal (quadExtField F d)] in
theorem bergmanKernel_quadSigma
    (hσ : quadExtGalAut F d (quadExtSqrtMem F d) = -quadExtSqrtMem F d) (k : ℕ)
    (z w : HilbertHalfSpace (quadExtField F d)) :
    bergmanKernel (quadExtField F d) k (quadSigmaHalfSpace F d z) (quadSigmaHalfSpace F d w) =
      bergmanKernel (quadExtField F d) k z w := by
  simp only [bergmanKernel]
  congr 1
  exact Fintype.prod_bijective (quadSigmaInfPlace F d) (quadSigmaInfPlace_bijective F hσ) _ _
    fun _ ↦ rfl

end Lib.HilbertGalois
