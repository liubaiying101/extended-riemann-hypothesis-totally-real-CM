module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelLocal
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.NormalLineBundleTriv
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelDvr
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelGen
import Mathlib.Tactic.HaveI
import TauCeti.AlgebraicGeometry.LineBundle.Power

/-!
# General Two-Complex Torsion Valuation Cancellation in the Picard Group (Link 6)

Proves `two_complex_valuation_cancel`: on a locally Noetherian integral normal scheme `S`, for
two bounded complexes `C₁, C₂` of finite locally free sheaves of constant ranks whose cohomology
satisfies `H^k(C₁) ≅ H^k(C₂)^{⊕ d}` (`k < g`), `H^k(C₁) = 0` (`g ≤ k < N`), `H^g(C₂) ≅ L_top`,
and `H^k(C₂) = 0` (`g < k < N`), the codimension-one torsion valuations cancel identically,
yielding in `LineBundleClass S`:
`(∏_{k<N} det(C₁^k)^{(-1)^k}) * (∏_{k<N} det(C₂^k)^{(-1)^k})^{-d} = L_top^{(-1)^(g+1) * d}`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- **Two-complex torsion valuation cancellation in `Pic(S)`:** on a locally Noetherian integral
normal scheme `S`, two bounded complexes of finite locally free sheaves whose cohomology agrees
up to a `d`-fold direct sum below degree `g` and differs by an invertible sheaf `L_top` in
degree `g` satisfy `det(C₁) * det(C₂)^{-d} = L_top^{(-1)^{g+1} * d}` in `LineBundleClass S`. -/
theorem two_complex_valuation_cancel {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] {N d g : ℕ} (hg : g < N)
    (C₁ C₂ : CochainComplex S.Modules ℕ)
    (h0₁ : ∀ k, N ≤ k → IsZero (C₁.X k))
    (h0₂ : ∀ k, N ≤ k → IsZero (C₂.X k))
    (E₁ E₂ : ℕ → FiniteLocallyFreeSheaf S) (r₁ r₂ : ℕ → ℕ)
    (hr₁ : ∀ k x, (E₁ k).rank x = r₁ k) (hr₂ : ∀ k x, (E₂ k).rank x = r₂ k)
    (eX₁ : ∀ k, C₁.X k ≅ (E₁ k).obj) (eX₂ : ∀ k, C₂.X k ≅ (E₂ k).obj)
    (L_top : InvertibleSheaf S)
    (eH_lt : ∀ k, k < g →
      ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₁ ≅
        Limits.biproduct (fun _ : Fin d ↦ (HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₂)))
    (hH1_ge : ∀ k, g ≤ k → k < N →
      IsZero ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₁))
    (eH2_g : (HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) g).obj C₂ ≅ L_top.obj)
    (hH2_gt : ∀ k, g < k → k < N →
      IsZero ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₂)) :
    (∏ k ∈ Finset.range N, (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E₁ k))) ^ ((-1 : ℤ) ^ k)) *
      (∏ k ∈ Finset.range N, (LineBundleClass.mk (FiniteLocallyFreeSheaf.det (E₂ k))) ^ ((-1 : ℤ) ^ k)) ^
        (-(d : ℤ)) =
      (LineBundleClass.mk L_top) ^ ((-1 : ℤ) ^ (g + 1) * (d : ℤ)) := by
  let K := S.functionField
  let detE₁ (k : ℕ) : InvertibleSheaf S := FiniteLocallyFreeSheaf.det (E₁ k)
  let detE₂ (k : ℕ) : InvertibleSheaf S := FiniteLocallyFreeSheaf.det (E₂ k)
  let Ev₁ := sheafEvenTensor detE₁ N; let Od₁ := sheafOddTensor detE₁ N
  let Ev₂ := sheafEvenTensor detE₂ N; let Od₂ := sheafOddTensor detE₂ N
  let Ev₂d := TauCeti.tensorPow Ev₂ d; let Od₂d := TauCeti.tensorPow Od₂ d
  let Ld := TauCeti.tensorPow L_top d
  have : ∀ k, Module.Finite K ((stalkComplex C₁ N h0₁ (genericPoint S)).obj k) :=
    fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₁ k) (genericPoint S)).symm
  have : ∀ k, Module.Finite K ((stalkComplex C₂ N h0₂ (genericPoint S)).obj k) :=
    fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₂ k) (genericPoint S)).symm
  let SC₁η := stalkComplex C₁ N h0₁ (genericPoint S)
  let SC₂η := stalkComplex C₂ N h0₂ (genericPoint S)
  let eEv₁ := (sheafEvenTensorStalkEquiv detE₁ (genericPoint S) N).trans
    (evenTensorEquiv (fun k ↦ detXStalkEquiv C₁ h0₁ k (E₁ k) (hr₁ k) (eX₁ k)) N)
  let eOd₁ := (sheafOddTensorStalkEquiv detE₁ (genericPoint S) N).trans
    (oddTensorEquiv (fun k ↦ detXStalkEquiv C₁ h0₁ k (E₁ k) (hr₁ k) (eX₁ k)) N)
  let eEv₂ := (sheafEvenTensorStalkEquiv detE₂ (genericPoint S) N).trans
    (evenTensorEquiv (fun k ↦ detXStalkEquiv C₂ h0₂ k (E₂ k) (hr₂ k) (eX₂ k)) N)
  let eOd₂ := (sheafOddTensorStalkEquiv detE₂ (genericPoint S) N).trans
    (oddTensorEquiv (fun k ↦ detXStalkEquiv C₂ h0₂ k (E₂ k) (hr₂ k) (eX₂ k)) N)
  let eEv₂d := (invTensorPowStalkEquiv Ev₂ (genericPoint S) d).trans (modTensorPowCongr eEv₂ d)
  let eOd₂d := (invTensorPowStalkEquiv Od₂ (genericPoint S) d).trans (modTensorPowCongr eOd₂ d)
  let eLd := invTensorPowStalkEquiv L_top (genericPoint S) d
  let hIsoLt (k : ℕ) (hk : k < g) : SC₁η.H k ≃ₗ[K] (Fin d → SC₂η.H k) :=
    (stalkComplexHomologyEquiv C₁ N h0₁ (genericPoint S) k).trans <|
      (isoStalkEquiv (eH_lt k hk) (genericPoint S)).trans <|
        (biproductStalkEquiv _ d (genericPoint S)).trans
          (LinearEquiv.piCongrRight fun _ ↦
            (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).symm)
  let hIsoG : SC₂η.H g ≃ₗ[K] L_top.obj.presheaf.stalk (genericPoint S) :=
    (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) g).trans
      (isoStalkEquiv eH2_g (genericPoint S))
  have hfinL : Module.finrank K (L_top.obj.presheaf.stalk (genericPoint S)) = 1 := by
    let Lf := (InvertibleSheaf.toFiniteLocallyFree S).obj L_top
    have := Lf.finrank_stalk (genericPoint S)
    rwa [InvertibleSheaf.rank_toFiniteLocallyFree_apply] at this
  let detHLt_all (k : ℕ) : detH SC₁η k ≃ₗ[K] modTensorPow K (detH SC₂η k) d :=
    if hk : k < g then (detLineEquiv (hIsoLt k hk)).trans (detLinePiEquiv d)
    else
      have h1 : Module.finrank K (detH SC₁η k) = 1 := finrank_detLine_eq_one _
      have h2 : Module.finrank K (modTensorPow K (detH SC₂η k) d) = 1 :=
        finrank_modTensorPow_eq_one (finrank_detLine_eq_one _) d
      haveI : Module.Finite K (detH SC₁η k) := Module.finite_of_finrank_pos (by omega)
      haveI : Module.Finite K (modTensorPow K (detH SC₂η k) d) := Module.finite_of_finrank_pos (by omega)
      (Module.finBasisOfFinrankEq K _ h1).equivFun.trans
        (Module.finBasisOfFinrankEq K _ h2).equivFun.symm
  let hSub1 (k : ℕ) (h1 : g ≤ k) (h2 : k < N) : Subsingleton (SC₁η.H k) := by
    have := subsingleton_stalk_of_isZero (hH1_ge k h1 h2) (genericPoint S)
    exact (stalkComplexHomologyEquiv C₁ N h0₁ (genericPoint S) k).injective.subsingleton
  let hSub2 (k : ℕ) (h1 : g < k) (h2 : k < N) : Subsingleton (SC₂η.H k) := by
    have := subsingleton_stalk_of_isZero (hH2_gt k h1 h2) (genericPoint S)
    exact (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).injective.subsingleton
  let eH₁Ev : evenTensor K (detH SC₁η) N ≃ₗ[K] modTensorPow K (evenTensor K (detH SC₂η) g) d :=
    (evenTensorTruncEquiv hg.le (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub1 k h1 h2))).trans <|
      (evenTensorEquiv detHLt_all g).trans (evenTensorModPowEquiv d g)
  let eH₁Od : oddTensor K (detH SC₁η) N ≃ₗ[K] modTensorPow K (oddTensor K (detH SC₂η) g) d :=
    (oddTensorTruncEquiv hg.le (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub1 k h1 h2))).trans <|
      (oddTensorEquiv detHLt_all g).trans (oddTensorModPowEquiv d g)
  let φ₁ : evenTensor K (detC SC₁η) N ⊗[K] modTensorPow K (oddTensor K (detH SC₂η) g) d ≃ₗ[K]
      oddTensor K (detC SC₁η) N ⊗[K] modTensorPow K (evenTensor K (detH SC₂η) g) d :=
    (TensorProduct.congr (LinearEquiv.refl K _) eH₁Od.symm).trans <|
      (complexDetIso SC₁η).trans (TensorProduct.congr (LinearEquiv.refl K _) eH₁Ev)
  have hEvH_rk : Module.finrank K (modTensorPow K (evenTensor K (detH SC₂η) g) d) = 1 :=
    finrank_modTensorPow_eq_one (finrank_evenTensor_eq_one (detH SC₂η) (fun k ↦ finrank_detLine_eq_one _) g) d
  have hOdH_rk : Module.finrank K (modTensorPow K (oddTensor K (detH SC₂η) g) d) = 1 :=
    finrank_modTensorPow_eq_one (finrank_oddTensor_eq_one (detH SC₂η) (fun k ↦ finrank_detLine_eq_one _) g) d
  have hLocal (y : CodimensionOnePoint S) :
      let V := S.presheaf.stalk (y : S)
      haveI : IsDiscreteValuationRing V := IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
      ∃ (gEv₁ : Ev₁.obj.presheaf.stalk (y : S)) (gOd₁ : Od₁.obj.presheaf.stalk (y : S))
        (gEv₂d : Ev₂d.obj.presheaf.stalk (y : S)) (gOd₂d : Od₂d.obj.presheaf.stalk (y : S))
        (gLd : Ld.obj.presheaf.stalk (y : S))
        (trivEv₁ : Ev₁.obj.presheaf.stalk (y : S) ≃ₗ[V] V) (trivOd₁ : Od₁.obj.presheaf.stalk (y : S) ≃ₗ[V] V)
        (trivEv₂d : Ev₂d.obj.presheaf.stalk (y : S) ≃ₗ[V] V) (trivOd₂d : Od₂d.obj.presheaf.stalk (y : S) ≃ₗ[V] V)
        (trivLd : Ld.obj.presheaf.stalk (y : S) ≃ₗ[V] V)
        (vC₂ : ∀ k, detC SC₂η k) (vH₂ : ∀ k, detH SC₂η k)
        (vL : L_top.obj.presheaf.stalk (genericPoint S)) (c₁ c₂ : K),
        trivEv₁ gEv₁ = 1 ∧ trivOd₁ gOd₁ = 1 ∧ trivEv₂d gEv₂d = 1 ∧ trivOd₂d gOd₂d = 1 ∧
        trivLd gLd = 1 ∧ c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ (∀ k, vH₂ k ≠ 0) ∧
        eEv₂d (stalkToGeneric Ev₂d.obj (y : S) gEv₂d) = modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N) ∧
        eOd₂d (stalkToGeneric Od₂d.obj (y : S) gOd₂d) = modTensorPowDiag (K := K) d (oddTensorVec K vC₂ N) ∧
        eLd (stalkToGeneric Ld.obj (y : S) gLd) = modTensorPowDiag (K := K) d vL ∧
        detLineOneEquiv hfinL (detLineEquiv hIsoG (vH₂ g)) = vL ∧
        (∀ k (h1 : g < k) (h2 : k < N), @detLineSubsingletonEquiv K _ _ _ _ (hSub2 k h1 h2) (vH₂ k) = 1) ∧
        φ₁ (eEv₁ (stalkToGeneric Ev₁.obj (y : S) gEv₁) ⊗ₜ[K] modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g)) =
          c₁ • (eOd₁ (stalkToGeneric Od₁.obj (y : S) gOd₁) ⊗ₜ[K] modTensorPowDiag (K := K) d (evenTensorVec K vH₂ g)) ∧
        complexDetIso SC₂η (evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ N) =
          c₂ • (oddTensorVec K vC₂ N ⊗ₜ[K] evenTensorVec K vH₂ N) ∧
        Ring.ordFrac V (c₁ * (c₂ ^ d)⁻¹) = 1 := by
    let V := S.presheaf.stalk (y : S)
    have : IsDiscreteValuationRing V := IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
    obtain ⟨bE₁, bE₂, bL, vH₁, vH₂, c₁, c₂, hc₁, hc₂, hvH₂_ne, hlt, hge1, hlg, hgt2,
      hdet₁, hdet₂, hord_eq⟩ :=
      two_complex_local_data C₁ C₂ h0₁ h0₂ E₁ E₂ r₁ r₂ hr₁ hr₂ eX₁ eX₂ L_top eH_lt hH1_ge
        eH2_g hH2_gt y
    let gEv₁ := sheafEvenDetGen E₁ r₁ hr₁ N (y : S) bE₁; let gOd₁ := sheafOddDetGen E₁ r₁ hr₁ N (y : S) bE₁
    let gEv₂ := sheafEvenDetGen E₂ r₂ hr₂ N (y : S) bE₂; let gOd₂ := sheafOddDetGen E₂ r₂ hr₂ N (y : S) bE₂
    let gEv₂d := (invTensorPowStalkEquiv Ev₂ (y : S) d).symm (modTensorPowDiag (K := V) d gEv₂)
    let gOd₂d := (invTensorPowStalkEquiv Od₂ (y : S) d).symm (modTensorPowDiag (K := V) d gOd₂)
    let gLd := (invTensorPowStalkEquiv L_top (y : S) d).symm (modTensorPowDiag (K := V) d (bL 0))
    obtain ⟨trivEv₁, htrivEv₁⟩ := exists_equiv_sheafEvenDetGen E₁ r₁ hr₁ N (y : S) bE₁
    obtain ⟨trivOd₁, htrivOd₁⟩ := exists_equiv_sheafOddDetGen E₁ r₁ hr₁ N (y : S) bE₁
    obtain ⟨trivEv₂, htrivEv₂⟩ := exists_equiv_sheafEvenDetGen E₂ r₂ hr₂ N (y : S) bE₂
    obtain ⟨trivOd₂, htrivOd₂⟩ := exists_equiv_sheafOddDetGen E₂ r₂ hr₂ N (y : S) bE₂
    obtain ⟨trivEv₂d, htrivEv₂d⟩ := exists_equiv_invTensorPow_gen Ev₂ trivEv₂ htrivEv₂ d
    obtain ⟨trivOd₂d, htrivOd₂d⟩ := exists_equiv_invTensorPow_gen Od₂ trivOd₂ htrivOd₂ d
    let trivL : L_top.obj.presheaf.stalk (y : S) ≃ₗ[V] V := bL.equivFun.trans (LinearEquiv.funUnique (Fin 1) V V)
    obtain ⟨trivLd, htrivLd⟩ := exists_equiv_invTensorPow_gen L_top (g := bL 0) trivL (by simp [trivL]) d
    let vC₂ : ∀ k, detC SC₂η k := fun k ↦
      detXStalkEquiv C₂ h0₂ k (E₂ k) (hr₂ k) (eX₂ k)
        (stalkToGeneric (detE₂ k).obj (y : S) ((detStalkEquiv (E₂ k) (hr₂ k) (y : S)).symm
          (exteriorPower.ιMulti V (r₂ k) (bE₂ k))))
    refine ⟨gEv₁, gOd₁, gEv₂d, gOd₂d, gLd, trivEv₁, trivOd₁, trivEv₂d, trivOd₂d, trivLd,
      vC₂, vH₂, stalkToGeneric L_top.obj (y : S) (bL 0), c₁, c₂,
      htrivEv₁, htrivOd₁, htrivEv₂d, htrivOd₂d, htrivLd, hc₁, hc₂, hvH₂_ne, ?_, ?_, ?_, hlg, hgt2,
      ?_, hdet₂, hord_eq⟩
    · dsimp only [eEv₂d, gEv₂d, gEv₂, sheafEvenDetGen, LinearEquiv.trans_apply]
      rw [invTensorPowStalkEquiv_stalkToGeneric, modTensorPowCongr_diag]
      dsimp only [eEv₂, LinearEquiv.trans_apply]
      rw [sheafEvenTensorStalkEquiv_stalkToGeneric, evenTensorEquiv_vec]
    · dsimp only [eOd₂d, gOd₂d, gOd₂, sheafOddDetGen, LinearEquiv.trans_apply]
      rw [invTensorPowStalkEquiv_stalkToGeneric, modTensorPowCongr_diag]
      dsimp only [eOd₂, LinearEquiv.trans_apply]
      rw [sheafOddTensorStalkEquiv_stalkToGeneric, oddTensorEquiv_vec]
    · exact invTensorPowStalkEquiv_stalkToGeneric L_top (y : S) d (bL 0)
    · have hev : eH₁Ev (evenTensorVec K vH₁ N) = modTensorPowDiag (K := K) d (evenTensorVec K vH₂ g) := by
        dsimp only [eH₁Ev, LinearEquiv.trans_apply]
        rw [evenTensorTruncEquiv_vec hg.le _ vH₁ hge1, evenTensorEquiv_vec,
          evenTensorVec_congr (w := fun k ↦ modTensorPowDiag (K := K) d (vH₂ k)) fun k hk ↦ by
            dsimp only [detHLt_all]; rw [dite_eq_left_of_eq_true (eq_true hk)]; exact hlt k hk]
        exact evenTensorModPowEquiv_vec d vH₂ g
      have hod : eH₁Od (oddTensorVec K vH₁ N) = modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g) := by
        dsimp only [eH₁Od, LinearEquiv.trans_apply]
        rw [oddTensorTruncEquiv_vec hg.le _ vH₁ hge1, oddTensorEquiv_vec,
          oddTensorVec_congr (w := fun k ↦ modTensorPowDiag (K := K) d (vH₂ k)) fun k hk ↦ by
            dsimp only [detHLt_all]; rw [dite_eq_left_of_eq_true (eq_true hk)]; exact hlt k hk]
        exact oddTensorModPowEquiv_vec d vH₂ g
      have hE1 : eEv₁ (stalkToGeneric Ev₁.obj (y : S) gEv₁) =
          evenTensorVec K (fun k ↦ detXStalkEquiv C₁ h0₁ k (E₁ k) (hr₁ k) (eX₁ k)
            (stalkToGeneric (detE₁ k).obj (y : S) ((detStalkEquiv (E₁ k) (hr₁ k) (y : S)).symm
              (exteriorPower.ιMulti V (r₁ k) (bE₁ k))))) N := by
        dsimp only [eEv₁, gEv₁, sheafEvenDetGen, LinearEquiv.trans_apply]
        rw [sheafEvenTensorStalkEquiv_stalkToGeneric, evenTensorEquiv_vec]
      have hO1 : eOd₁ (stalkToGeneric Od₁.obj (y : S) gOd₁) =
          oddTensorVec K (fun k ↦ detXStalkEquiv C₁ h0₁ k (E₁ k) (hr₁ k) (eX₁ k)
            (stalkToGeneric (detE₁ k).obj (y : S) ((detStalkEquiv (E₁ k) (hr₁ k) (y : S)).symm
              (exteriorPower.ιMulti V (r₁ k) (bE₁ k))))) N := by
        dsimp only [eOd₁, gOd₁, sheafOddDetGen, LinearEquiv.trans_apply]
        rw [sheafOddTensorStalkEquiv_stalkToGeneric, oddTensorEquiv_vec]
      rw [hE1, hO1, ← hod]
      dsimp only [φ₁, LinearEquiv.trans_apply]
      rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, hdet₁,
        _root_.map_smul, TensorProduct.congr_tmul, LinearEquiv.refl_apply, hev]
  by_cases hEg : Even g
  · let eH₂Ev : evenTensor K (detH SC₂η) N ≃ₗ[K]
        (evenTensor K (detH SC₂η) g ⊗[K] L_top.obj.presheaf.stalk (genericPoint S)) :=
      (evenTensorSplitAtEven hg hEg (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub2 k h1 h2))).trans
        (TensorProduct.congr (LinearEquiv.refl K _) ((detLineEquiv hIsoG).trans (detLineOneEquiv hfinL)))
    let eH₂Od : oddTensor K (detH SC₂η) N ≃ₗ[K] oddTensor K (detH SC₂η) g :=
      oddTensorSplitAtEven hg hEg (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub2 k h1 h2))
    let φ₂_one : evenTensor K (detC SC₂η) N ⊗[K] oddTensor K (detH SC₂η) g ≃ₗ[K]
        (oddTensor K (detC SC₂η) N ⊗[K] evenTensor K (detH SC₂η) g) ⊗[K]
          L_top.obj.presheaf.stalk (genericPoint S) :=
      (TensorProduct.congr (LinearEquiv.refl K _) eH₂Od.symm).trans <|
        (complexDetIso SC₂η).trans <|
          (TensorProduct.congr (LinearEquiv.refl K _) eH₂Ev).trans (TensorProduct.assoc K _ _ _).symm
    let φ₂ : modTensorPow K (evenTensor K (detC SC₂η) N) d ⊗[K]
          modTensorPow K (oddTensor K (detH SC₂η) g) d ≃ₗ[K]
        (modTensorPow K (oddTensor K (detC SC₂η) N) d ⊗[K]
          modTensorPow K (evenTensor K (detH SC₂η) g) d) ⊗[K]
            modTensorPow K (L_top.obj.presheaf.stalk (genericPoint S)) d :=
      (modTensorPowTensorEquiv d).symm.trans <| (modTensorPowCongr φ₂_one d).trans <|
        (modTensorPowTensorEquiv d).trans (TensorProduct.congr (modTensorPowTensorEquiv d) (LinearEquiv.refl K _))
    let P : InvertibleSheaf S := (Ev₁ ⊗ Od₂d) ⊗ Ld
    let Q : InvertibleSheaf S := Od₁ ⊗ Ev₂d
    let ePη := (tensorStalkEquiv (Ev₁ ⊗ Od₂d).obj Ld.obj (genericPoint S)).trans
      (TensorProduct.congr ((tensorStalkEquiv Ev₁.obj Od₂d.obj (genericPoint S)).trans
        (TensorProduct.congr eEv₁ eOd₂d)) eLd)
    let eQη := (tensorStalkEquiv Od₁.obj Ev₂d.obj (genericPoint S)).trans (TensorProduct.congr eOd₁ eEv₂d)
    let Ψ := ePη.trans <| (combineDetIsosEven hEvH_rk hOdH_rk φ₁ φ₂).trans eQη.symm
    have hPQ : Nonempty (P.obj ≅ Q.obj) := by
      refine nonempty_iso_of_genericEquiv_ord_zero P Q Ψ fun y eP eQ ↦ ?_
      obtain ⟨gEv₁, gOd₁, gEv₂d, gOd₂d, gLd, trivEv₁, trivOd₁, trivEv₂d, trivOd₂d, trivLd,
        vC₂, vH₂, vL, c₁, c₂, h1, h2, h3, h4, h5, hc₁, hc₂, hvH₂_ne, hE2d, hO2d, hLdη,
        hlg, hgt2, hφ₁, hdet₂, hord_eq⟩ := hLocal y
      let gP := tensor3Gen Ev₁ Od₂d Ld (y : S) gEv₁ gOd₂d gLd
      let gQ := tensor2Gen Od₁ Ev₂d (y : S) gOd₁ gEv₂d
      refine ord_zero_from_gen_ratio P Q Ψ y eP eQ (gP := gP) (gQ := gQ)
        (tensor3Triv trivEv₁ trivOd₂d trivLd) (tensor2Triv trivOd₁ trivEv₂d)
        (tensor3Triv_gen trivEv₁ trivOd₂d trivLd h1 h4 h5) (tensor2Triv_gen trivOd₁ trivEv₂d h2 h3)
        (mul_ne_zero hc₁ (inv_ne_zero (pow_ne_zero d hc₂))) ?_ hord_eq
      apply eQη.injective; rw [_root_.map_smul]
      have hφ₂_eval : φ₂ (eEv₂d (stalkToGeneric Ev₂d.obj (y : S) gEv₂d) ⊗ₜ[K]
            modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g)) =
          c₂ ^ d • ((eOd₂d (stalkToGeneric Od₂d.obj (y : S) gOd₂d) ⊗ₜ[K]
            modTensorPowDiag (K := K) d (evenTensorVec K vH₂ g)) ⊗ₜ[K] eLd (stalkToGeneric Ld.obj (y : S) gLd)) := by
        rw [hE2d, hO2d, hLdη]
        have hinv : (modTensorPowTensorEquiv (K := K) d).symm
            (modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N) ⊗ₜ[K] modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g)) =
            modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) :=
          (modTensorPowTensorEquiv (K := K) d).injective (by simp)
        dsimp only [φ₂, LinearEquiv.trans_apply]; rw [hinv, modTensorPowCongr_diag]
        have h1' : φ₂_one (evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) =
            c₂ • ((oddTensorVec K vC₂ N ⊗ₜ[K] evenTensorVec K vH₂ g) ⊗ₜ[K] vL) := by
          have hod2 : eH₂Od (oddTensorVec K vH₂ N) = oddTensorVec K vH₂ g :=
            oddTensorSplitAtEven_vec hg hEg _ vH₂ hgt2
          have hev2 : eH₂Ev (evenTensorVec K vH₂ N) = evenTensorVec K vH₂ g ⊗ₜ[K] vL := by
            dsimp only [eH₂Ev, LinearEquiv.trans_apply]
            rw [evenTensorSplitAtEven_vec hg hEg _ vH₂ hgt2, TensorProduct.congr_tmul,
              LinearEquiv.refl_apply, LinearEquiv.trans_apply, hlg]
          rw [← hod2]; dsimp only [φ₂_one, LinearEquiv.trans_apply]
          rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply,
            hdet₂, _root_.map_smul, _root_.map_smul, TensorProduct.congr_tmul,
            LinearEquiv.refl_apply, hev2, TensorProduct.assoc_symm_tmul]
        rw [h1', modTensorPowDiag_smul, _root_.map_smul, _root_.map_smul,
          modTensorPowTensorEquiv_diag, TensorProduct.congr_tmul, modTensorPowTensorEquiv_diag,
          LinearEquiv.refl_apply]
      dsimp only [Ψ, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply]
      rw [show ePη (stalkToGeneric P.obj (y : S) gP) =
          (eEv₁ (stalkToGeneric Ev₁.obj (y : S) gEv₁) ⊗ₜ[K] eOd₂d (stalkToGeneric Od₂d.obj (y : S) gOd₂d)) ⊗ₜ[K]
            eLd (stalkToGeneric Ld.obj (y : S) gLd) from
          tensor3Gen_stalkToGeneric Ev₁ Od₂d Ld (y : S) eEv₁ eOd₂d eLd gEv₁ gOd₂d gLd]
      rw [show eQη (stalkToGeneric Q.obj (y : S) gQ) =
          eOd₁ (stalkToGeneric Od₁.obj (y : S) gOd₁) ⊗ₜ[K] eEv₂d (stalkToGeneric Ev₂d.obj (y : S) gEv₂d) by
          dsimp only [eQη, gQ, LinearEquiv.trans_apply]
          rw [tensor2Gen_stalkToGeneric, TensorProduct.congr_tmul]]
      exact combineDetIsosEven_apply hEvH_rk hOdH_rk φ₁ φ₂
        (modTensorPowDiag_ne_zero (evenTensorVec_ne_zero hvH₂_ne g) d)
        (modTensorPowDiag_ne_zero (oddTensorVec_ne_zero hvH₂_ne g) d) (pow_ne_zero d hc₂) hφ₁ hφ₂_eval
    have hcls : LineBundleClass.mk P = LineBundleClass.mk Q := LineBundleClass.mk_eq_mk_iff.mpr hPQ
    simp only [P, Q, Ev₂d, Od₂d, Ld, LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow] at hcls
    rw [← mk_sheafEvenTensor_mul_inv_sheafOddTensor detE₁ N,
      ← mk_sheafEvenTensor_mul_inv_sheafOddTensor detE₂ N]
    rw [hEg.add_one.neg_one_pow, neg_one_mul, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
      mul_pow, inv_pow, mul_inv, inv_inv]
    have h1 := congrArg (· * (LineBundleClass.mk Od₁)⁻¹ * ((LineBundleClass.mk Ev₂) ^ d)⁻¹ *
      ((LineBundleClass.mk L_top) ^ d)⁻¹) hcls
    simp only [mul_assoc, mul_left_comm, mul_comm, mul_inv_cancel, mul_inv_cancel_left, one_mul] at h1 ⊢
    exact h1
  · have hOg : Odd g := Nat.not_even_iff_odd.mp hEg
    let eH₂Ev : evenTensor K (detH SC₂η) N ≃ₗ[K] evenTensor K (detH SC₂η) g :=
      evenTensorSplitAtOdd hg hOg (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub2 k h1 h2))
    let eH₂Od : oddTensor K (detH SC₂η) N ≃ₗ[K]
        (oddTensor K (detH SC₂η) g ⊗[K] L_top.obj.presheaf.stalk (genericPoint S)) :=
      (oddTensorSplitAtOdd hg hOg (fun k h1 h2 ↦ @detLineSubsingletonEquiv K _ _ _ _ (hSub2 k h1 h2))).trans
        (TensorProduct.congr (LinearEquiv.refl K _) ((detLineEquiv hIsoG).trans (detLineOneEquiv hfinL)))
    let φ₂_one : (evenTensor K (detC SC₂η) N ⊗[K] oddTensor K (detH SC₂η) g) ⊗[K]
          L_top.obj.presheaf.stalk (genericPoint S) ≃ₗ[K]
        oddTensor K (detC SC₂η) N ⊗[K] evenTensor K (detH SC₂η) g :=
      (TensorProduct.assoc K _ _ _).trans <|
        (TensorProduct.congr (LinearEquiv.refl K _) eH₂Od.symm).trans <|
          (complexDetIso SC₂η).trans (TensorProduct.congr (LinearEquiv.refl K _) eH₂Ev)
    let φ₂ : (modTensorPow K (evenTensor K (detC SC₂η) N) d ⊗[K]
          modTensorPow K (oddTensor K (detH SC₂η) g) d) ⊗[K]
            modTensorPow K (L_top.obj.presheaf.stalk (genericPoint S)) d ≃ₗ[K]
        modTensorPow K (oddTensor K (detC SC₂η) N) d ⊗[K]
          modTensorPow K (evenTensor K (detH SC₂η) g) d :=
      (TensorProduct.congr (modTensorPowTensorEquiv d).symm (LinearEquiv.refl K _)).trans <|
        (modTensorPowTensorEquiv d).symm.trans <|
          (modTensorPowCongr φ₂_one d).trans (modTensorPowTensorEquiv d)
    let P : InvertibleSheaf S := Ev₁ ⊗ Od₂d
    let Q : InvertibleSheaf S := (Od₁ ⊗ Ev₂d) ⊗ Ld
    let ePη := (tensorStalkEquiv Ev₁.obj Od₂d.obj (genericPoint S)).trans (TensorProduct.congr eEv₁ eOd₂d)
    let eQη := (tensorStalkEquiv (Od₁ ⊗ Ev₂d).obj Ld.obj (genericPoint S)).trans
      (TensorProduct.congr ((tensorStalkEquiv Od₁.obj Ev₂d.obj (genericPoint S)).trans
        (TensorProduct.congr eOd₁ eEv₂d)) eLd)
    let Ψ := ePη.trans <| (combineDetIsosOdd hEvH_rk hOdH_rk φ₁ φ₂).trans eQη.symm
    have hPQ : Nonempty (P.obj ≅ Q.obj) := by
      refine nonempty_iso_of_genericEquiv_ord_zero P Q Ψ fun y eP eQ ↦ ?_
      obtain ⟨gEv₁, gOd₁, gEv₂d, gOd₂d, gLd, trivEv₁, trivOd₁, trivEv₂d, trivOd₂d, trivLd,
        vC₂, vH₂, vL, c₁, c₂, h1, h2, h3, h4, h5, hc₁, hc₂, hvH₂_ne, hE2d, hO2d, hLdη,
        hlg, hgt2, hφ₁, hdet₂, hord_eq⟩ := hLocal y
      let gP := tensor2Gen Ev₁ Od₂d (y : S) gEv₁ gOd₂d
      let gQ := tensor3Gen Od₁ Ev₂d Ld (y : S) gOd₁ gEv₂d gLd
      refine ord_zero_from_gen_ratio P Q Ψ y eP eQ (gP := gP) (gQ := gQ)
        (tensor2Triv trivEv₁ trivOd₂d) (tensor3Triv trivOd₁ trivEv₂d trivLd)
        (tensor2Triv_gen trivEv₁ trivOd₂d h1 h4) (tensor3Triv_gen trivOd₁ trivEv₂d trivLd h2 h3 h5)
        (mul_ne_zero hc₁ (inv_ne_zero (pow_ne_zero d hc₂))) ?_ hord_eq
      apply eQη.injective; rw [_root_.map_smul]
      have hφ₂_eval : φ₂ ((eEv₂d (stalkToGeneric Ev₂d.obj (y : S) gEv₂d) ⊗ₜ[K]
            modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g)) ⊗ₜ[K] eLd (stalkToGeneric Ld.obj (y : S) gLd)) =
          c₂ ^ d • (eOd₂d (stalkToGeneric Od₂d.obj (y : S) gOd₂d) ⊗ₜ[K]
            modTensorPowDiag (K := K) d (evenTensorVec K vH₂ g)) := by
        rw [hE2d, hO2d, hLdη]
        have hinv1 : (modTensorPowTensorEquiv (K := K) d).symm
            (modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N) ⊗ₜ[K] modTensorPowDiag (K := K) d (oddTensorVec K vH₂ g)) =
            modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) :=
          (modTensorPowTensorEquiv (K := K) d).injective (by simp)
        have hinv2 : (modTensorPowTensorEquiv (K := K) d).symm
            (modTensorPowDiag (K := K) d (evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) ⊗ₜ[K]
              modTensorPowDiag (K := K) d vL) =
            modTensorPowDiag (K := K) d ((evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) ⊗ₜ[K] vL) :=
          (modTensorPowTensorEquiv (K := K) d).injective (by simp)
        dsimp only [φ₂, LinearEquiv.trans_apply]
        rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, hinv1, hinv2, modTensorPowCongr_diag]
        have h1' : φ₂_one ((evenTensorVec K vC₂ N ⊗ₜ[K] oddTensorVec K vH₂ g) ⊗ₜ[K] vL) =
            c₂ • (oddTensorVec K vC₂ N ⊗ₜ[K] evenTensorVec K vH₂ g) := by
          have hev2 : eH₂Ev (evenTensorVec K vH₂ N) = evenTensorVec K vH₂ g :=
            evenTensorSplitAtOdd_vec hg hOg _ vH₂ hgt2
          have hod2 : eH₂Od (oddTensorVec K vH₂ N) = oddTensorVec K vH₂ g ⊗ₜ[K] vL := by
            dsimp only [eH₂Od, LinearEquiv.trans_apply]
            rw [oddTensorSplitAtOdd_vec hg hOg _ vH₂ hgt2, TensorProduct.congr_tmul,
              LinearEquiv.refl_apply, LinearEquiv.trans_apply, hlg]
          dsimp only [φ₂_one, LinearEquiv.trans_apply]
          rw [TensorProduct.assoc_tmul, ← hod2, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
            LinearEquiv.symm_apply_apply, hdet₂, _root_.map_smul, TensorProduct.congr_tmul,
            LinearEquiv.refl_apply, hev2]
        rw [h1', modTensorPowDiag_smul, _root_.map_smul, modTensorPowTensorEquiv_diag]
      dsimp only [Ψ, LinearEquiv.trans_apply]; rw [LinearEquiv.apply_symm_apply]
      rw [show ePη (stalkToGeneric P.obj (y : S) gP) =
          eEv₁ (stalkToGeneric Ev₁.obj (y : S) gEv₁) ⊗ₜ[K] eOd₂d (stalkToGeneric Od₂d.obj (y : S) gOd₂d) by
          dsimp only [ePη, gP, LinearEquiv.trans_apply]
          rw [tensor2Gen_stalkToGeneric, TensorProduct.congr_tmul]]
      rw [show eQη (stalkToGeneric Q.obj (y : S) gQ) =
          (eOd₁ (stalkToGeneric Od₁.obj (y : S) gOd₁) ⊗ₜ[K] eEv₂d (stalkToGeneric Ev₂d.obj (y : S) gEv₂d)) ⊗ₜ[K]
            eLd (stalkToGeneric Ld.obj (y : S) gLd) from
          tensor3Gen_stalkToGeneric Od₁ Ev₂d Ld (y : S) eOd₁ eEv₂d eLd gOd₁ gEv₂d gLd]
      exact combineDetIsosOdd_apply hEvH_rk hOdH_rk φ₁ φ₂
        (modTensorPowDiag_ne_zero (evenTensorVec_ne_zero hvH₂_ne g) d)
        (modTensorPowDiag_ne_zero (oddTensorVec_ne_zero hvH₂_ne g) d) (pow_ne_zero d hc₂) hφ₁ hφ₂_eval
    have hcls : LineBundleClass.mk P = LineBundleClass.mk Q := LineBundleClass.mk_eq_mk_iff.mpr hPQ
    simp only [P, Q, Ev₂d, Od₂d, Ld, LineBundleClass.mk_tensorObj, LineBundleClass.mk_tensorPow] at hcls
    rw [← mk_sheafEvenTensor_mul_inv_sheafOddTensor detE₁ N,
      ← mk_sheafEvenTensor_mul_inv_sheafOddTensor detE₂ N]
    rw [hOg.add_one.neg_one_pow, one_mul, zpow_neg, zpow_natCast, zpow_natCast,
      mul_pow, inv_pow, mul_inv, inv_inv]
    have h1 := congrArg (· * (LineBundleClass.mk Od₁)⁻¹ * ((LineBundleClass.mk Ev₂) ^ d)⁻¹) hcls
    simp only [mul_assoc, mul_left_comm, mul_comm, mul_inv_cancel, one_mul] at h1 ⊢
    exact h1

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
