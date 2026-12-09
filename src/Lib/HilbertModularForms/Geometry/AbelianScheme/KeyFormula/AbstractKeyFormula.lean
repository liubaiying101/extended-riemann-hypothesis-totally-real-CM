module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldFiberDualityInput
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.GlobalBasisAnyChar
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupGlobal
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.IterCupGlobalIntegral
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ParallelogramPow
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberBridge
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.PolFiberInjective
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancel
public import Lib.HilbertModularForms.Geometry.Engine.HodgeBundleDescent
public import Mathlib.Order.CompletePartialOrder
public import TauCeti.AlgebraicGeometry.AbelianScheme.BaseChange

/-!
# Abstract Moret-Bailly Key Formula

Combines `ValuationCancel.link6_topDirectImage_picRat`,
`IterCupGlobal.nonempty_det_firstDirectImageUnit_iso_topDirectImageUnit`, and
`PolFiberBridge.nonempty_det_firstDirectImageUnit_iso_globalHodgeLine_dual` to deduce
`ω_{A/S}^{⊗ N} ≅ (e^* M)^{⊗ 2N}` for some `N > 0`, parameterized on
`FieldFiberDualityInput A g M s` and `PolFiberInjective A M`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry Lib.HilbertModularForms.Geometry.Engine
open scoped MonObj

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Abstract Moret-Bailly Key Formula:** under the hypotheses of `link6_topDirectImage_picRat`
and `PolFiberInjective A M`, there exists `N > 0` with `ω_{A/S}^{⊗ N} ≅ (e^* M)^{⊗ 2N}`. -/
theorem abstractKeyFormula
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S] [IsNormalScheme S]
    (h2 : IsUnit (2 : Γ(S, ⊤)))
    (A : AbelianScheme S) [IsCommMonObj A.toOver] {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow h2 A M hpar hproj Nat.one_pos))
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (2 ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (hF : FieldFiberDualityInput A g M s) (hpol : PolFiberInjective A M) :
    ∃ N : ℕ, 0 < N ∧ Nonempty ((TauCeti.tensorPow (globalHodgeLine S A g) N).obj ≅
      (TauCeti.tensorPow (rigidificationLine A M) (2 * N)).obj) := by
  have hL6 := link6_topDirectImage_picRat h2 A M hpar hproj hg hd s hcov hfree hker hF
  obtain ⟨e1⟩ := nonempty_det_firstDirectImageUnit_iso_topDirectImageUnit h2 A hF
  obtain ⟨e2⟩ := nonempty_det_firstDirectImageUnit_iso_globalHodgeLine_dual A hg M hpol
  have hTop_eq : LineBundleClass.mk (topDirectImageUnit A hF) =
      (LineBundleClass.mk (globalHodgeLine S A g))⁻¹ := by
    rw [LineBundleClass.inv_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e1.symm ≪≫ e2⟩
  have hInv : PicRatEq (LineBundleClass.mk (globalHodgeLine S A g))
      (LineBundleClass.mk (rigidificationLine A M) ^ 2) := by
    have h1 := hL6.inv
    rw [hTop_eq, inv_inv, ← zpow_neg, neg_neg] at h1
    simpa only [zpow_ofNat] using h1
  obtain ⟨N, hN, heq⟩ := hInv
  refine ⟨N, hN, LineBundleClass.mk_eq_mk_iff.mp ?_⟩
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, pow_mul]
  exact heq

/-- **Abstract Moret-Bailly Key Formula (auxiliary prime `ℓ`, valid at `p = 2`):**
over a locally Noetherian integral normal scheme `S` with `(2 : Γ(S, ⊤)) ≠ 0` and an invertible
auxiliary prime `ℓ`, given `ℓ^t`-torsion kernel injectivity `hker`, `FieldFiberDualityInput`, and
`PolFiberInjective`, there exists `N > 0` with `ω_{A/S}^{⊗ N} ≅ (e^* M)^{⊗ 2N}`. -/
theorem abstractKeyFormula_prime
    {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S] [IsNormalScheme S]
    (ℓ : ℕ) (hℓ : Nat.Prime ℓ) (hℓu : IsUnit (ℓ : Γ(S, ⊤))) (h2_ne : (2 : Γ(S, ⊤)) ≠ 0)
    (A : AbelianScheme S) [IsCommMonObj A.toOver] {g : ℕ}
    [SmoothOfRelativeDimension g A.toOver.hom] (M : InvertibleSheaf A.toScheme)
    (hpar : @LineBundleClass.ParallelogramLaw _ A.toOver A.grpObj (LineBundleClass.mk M))
    (hproj : RelProjEmbedding A M) {d : ℕ} (hg : 1 ≤ g) (hd : g + 2 ≤ d)
    (s : Fin d → Γ(M.obj, ⊤)) (hcov : ⨆ i : Fin d, M.obj.nonvanishingLocus (s i) = ⊤)
    (hfree : Nonempty (FiniteLocallyFreeSheaf.free S (Fin d) ≅
      pushforwardTensorPow_anyChar A M hpar hproj Nat.one_pos))
    (hker : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ S) (t : ℕ)
      (a : 𝟙_ (Over (Spec (.of Ω))) ⟶ (A.baseChange x).toOver),
      a ^ (ℓ ^ t) = 1 →
      LineBundleClass.pullback (translateOver (A.baseChange x) a).left
        (LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M)) =
      LineBundleClass.pullback (pullback.fst A.toOver.hom x) (LineBundleClass.mk M) →
      a = 1)
    (hF : FieldFiberDualityInput A g M s) (hpol : PolFiberInjective A M) :
    ∃ N : ℕ, 0 < N ∧ Nonempty ((TauCeti.tensorPow (globalHodgeLine S A g) N).obj ≅
      (TauCeti.tensorPow (rigidificationLine A M) (2 * N)).obj) := by
  have hL6 := link6_topDirectImage_picRat_prime hℓ hℓu A M hpar hproj hg hd s hcov hfree hker hF
  obtain ⟨e1⟩ := nonempty_det_firstDirectImageUnit_iso_topDirectImageUnit_integral h2_ne A hF
  obtain ⟨e2⟩ := nonempty_det_firstDirectImageUnit_iso_globalHodgeLine_dual A hg M hpol
  have hTop_eq : LineBundleClass.mk (topDirectImageUnit A hF) =
      (LineBundleClass.mk (globalHodgeLine S A g))⁻¹ := by
    rw [LineBundleClass.inv_mk]
    exact LineBundleClass.mk_eq_mk_iff.mpr ⟨e1.symm ≪≫ e2⟩
  have hInv : PicRatEq (LineBundleClass.mk (globalHodgeLine S A g))
      (LineBundleClass.mk (rigidificationLine A M) ^ 2) := by
    have h1 := hL6.inv
    rw [hTop_eq, inv_inv, ← zpow_neg, neg_neg] at h1
    simpa only [zpow_ofNat] using h1
  obtain ⟨N, hN, heq⟩ := hInv
  refine ⟨N, hN, LineBundleClass.mk_eq_mk_iff.mp ?_⟩
  rw [LineBundleClass.mk_tensorPow, LineBundleClass.mk_tensorPow, pow_mul]
  exact heq

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
