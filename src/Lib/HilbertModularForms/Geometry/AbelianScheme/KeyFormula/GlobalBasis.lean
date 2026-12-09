module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
import Mathlib.Tactic.Lemma

/-!
# Link 1: Global Transversal Basis Trivializes `π_* ℳ` and Determinant Shift

Backward-compatible wrappers taking `h2 : IsUnit (2 : Γ(S, ⊤))`, delegating to the
characteristic-free proofs in `GlobalBasisAnyChar`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- `π_* (M^{⊗ 1}) ≅ π_* M` via the right unitor `M ⊗ 𝒪_A ≅ M`. -/
def pushforwardTensorPowOneIso {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) :
    (pushforwardTensorPow _h2 A M hpar hproj Nat.one_pos).obj ≅
      (Scheme.Modules.pushforward A.toOver.hom).obj M.obj :=
  pushforwardTensorPowOneIso_anyChar A M hpar hproj

/-- **Link 1**: if global sections `s : Fin d → Γ(M, ⊤)` pull back to `κ(x)`-linearly independent
elements of the `d`-dimensional space `H⁰(A_x, M_x)` at every `x : S`, then
`free S (Fin d) ≅ π_* (M^{⊗ 1})`. -/
theorem pushforward_iso_free_of_fiber_linearIndependent {S : Scheme.{0}}
    [IsReduced S] [IsLocallyNoetherian S] (_h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (s : Fin d → Γ(M.obj, ⊤))
    (hdim : ∀ x : S,
      letI : (A.baseChange (S.fromSpecResidueField x)).toScheme.Over
          (Spec (.of (S.residueField x))) :=
        ⟨(A.baseChange (S.fromSpecResidueField x)).toOver.hom⟩
      let p₁ : (A.baseChange (S.fromSpecResidueField x)).toScheme ⟶ A.toScheme :=
        pullback.fst A.toOver.hom (S.fromSpecResidueField x)
      Module.finrank (S.residueField x)
        (Scheme.Modules.Cohomology ((Scheme.Modules.pullback p₁).obj M.obj) 0) = d)
    (hlin : ∀ x : S,
      letI : (A.baseChange (S.fromSpecResidueField x)).toScheme.Over
          (Spec (.of (S.residueField x))) :=
        ⟨(A.baseChange (S.fromSpecResidueField x)).toOver.hom⟩
      let p₁ : (A.baseChange (S.fromSpecResidueField x)).toScheme ⟶ A.toScheme :=
        pullback.fst A.toOver.hom (S.fromSpecResidueField x)
      LinearIndependent (S.residueField x) (fun i : Fin d ↦
        (Scheme.Modules.cohomologyZeroEquiv _).symm (p₁.pullbackSections M.obj ⊤ (s i)))) :
    Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow _h2 A M hpar hproj Nat.one_pos) :=
  pushforward_iso_free_of_fiber_linearIndependent_anyChar A M hpar hproj s hdim hlin

/-- Iso `(π_* M₀^{⊗ m}) ≅ (π_* M^{⊗ m}) ⊗ (L^{⊗ m})⁻¹` from the projection formula. -/
lemma nonempty_pushforward_normalized_iso {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) :
    Nonempty ((Scheme.Modules.pushforward A.toOver.hom).obj
        (TauCeti.tensorPow (normalizedSheaf A M) m).obj ≅
      ((pushforwardTensorPow _h2 A M hpar hproj hm) ⊗
        (InvertibleSheaf.toFiniteLocallyFree S).obj
          (InvertibleSheaf.dual (TauCeti.tensorPow (rigidificationLine A M) m))).obj) :=
  nonempty_pushforward_normalized_iso_anyChar A M hpar hproj hm

/-- Pushforward `π_* (M₀^{⊗ m})` as a `FiniteLocallyFreeSheaf S`. -/
def pushforwardTensorPowNormalized {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) : FiniteLocallyFreeSheaf S :=
  pushforwardTensorPowNormalized_anyChar A M hpar hproj hm

lemma rank_pushforwardTensorPowNormalized {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m : ℕ} (hm : 0 < m) (x : S) :
    (pushforwardTensorPowNormalized _h2 A M hpar hproj hm).rank x =
      (pushforwardTensorPow _h2 A M hpar hproj hm).rank x :=
  rank_pushforwardTensorPowNormalized_anyChar A M hpar hproj hm x

/-- **Determinant shift**: `det(π_* M^{⊗ m}) = det(π_* M₀^{⊗ m}) * L^{r * m}` in
`LineBundleClass S` whenever `π_* M^{⊗ m}` has constant rank `r`. -/
theorem det_pushforwardTensorPow_eq_normalized {S : Scheme.{0}} [IsReduced S] [IsLocallyNoetherian S]
    (_h2 : IsUnit (2 : Γ(S, ⊤))) (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {m r : ℕ} (hm : 0 < m)
    (hr : ∀ x : S, (pushforwardTensorPow _h2 A M hpar hproj hm).rank x = r) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det (pushforwardTensorPow _h2 A M hpar hproj hm)) =
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized _h2 A M hpar hproj hm)) *
        (LineBundleClass.mk (rigidificationLine A M)) ^ (r * m) :=
  det_pushforwardTensorPow_eq_normalized_anyChar A M hpar hproj hm hr

/-- Under a global basis `free S (Fin d) ≅ π_* M`, `det(π_* M) = 1` and
`det(π_* M₀) = L^{-d}` in `LineBundleClass S`. -/
theorem det_pushforwardTensorPowNormalized_one_eq {S : Scheme.{0}}
    [IsReduced S] [IsLocallyNoetherian S] (_h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ}
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow _h2 A M hpar hproj Nat.one_pos)) :
    LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPow _h2 A M hpar hproj Nat.one_pos)) = 1 ∧
      LineBundleClass.mk (FiniteLocallyFreeSheaf.det
        (pushforwardTensorPowNormalized _h2 A M hpar hproj Nat.one_pos)) =
        (LineBundleClass.mk (rigidificationLine A M)) ^ (-(d : ℤ)) :=
  det_pushforwardTensorPowNormalized_one_eq_anyChar A M hpar hproj hfree

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
