module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrHFreeLoc
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAlg
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelGen
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelStalk
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelDvr
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring

/-!
# Codimension-One Local Basis and Valuation-Cancellation Data (Link 6)

Given two bounded complexes `C₁, C₂` of finite locally free sheaves on a locally Noetherian
integral normal scheme `S` satisfying the Koszul cohomology pattern (`H^k C₁ ≃ (H^k C₂)^{⊕ d}`
for `k < g`, `H^k C₁ = 0` for `g ≤ k < N`, `H^g C₂ ≃ L_top`, `H^k C₂ = 0` for `g < k < N`),
constructs at each codimension-one point `y : CodimensionOnePoint S`:
- local `𝒪_{S,y}`-bases `bE₁`, `bE₂`, `bL`,
- compatible generic-stalk cohomology basis vectors `vH₁`, `vH₂`,
- nonzero scalars `c₁, c₂ ∈ K` realizing `complexDetIso` on `C₁, C₂` with `ordFrac(c₁ * (c₂^d)⁻¹) = 1`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-- Bundles all codimension-one stalk bases, generic-stalk homology basis vectors, and
cancelling DVR determinant scalars at a single `y : CodimensionOnePoint S`. -/
theorem two_complex_local_data {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] {N d g : ℕ}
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
      IsZero ((HomologicalComplex.homologyFunctor S.Modules (ComplexShape.up ℕ) k).obj C₂))
    (y : CodimensionOnePoint S) :
    letI : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
    letI : ∀ k, Module.Finite S.functionField ((stalkComplex C₁ N h0₁ (genericPoint S)).obj k) :=
      fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₁ k) (genericPoint S)).symm
    letI : ∀ k, Module.Finite S.functionField ((stalkComplex C₂ N h0₂ (genericPoint S)).obj k) :=
      fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₂ k) (genericPoint S)).symm
    let SC₁η := stalkComplex C₁ N h0₁ (genericPoint S)
    let SC₂η := stalkComplex C₂ N h0₂ (genericPoint S)
    let hIsoLt (k : ℕ) (hk : k < g) : SC₁η.H k ≃ₗ[S.functionField] (Fin d → SC₂η.H k) :=
      (stalkComplexHomologyEquiv C₁ N h0₁ (genericPoint S) k).trans <|
        (isoStalkEquiv (eH_lt k hk) (genericPoint S)).trans <|
          (biproductStalkEquiv _ d (genericPoint S)).trans
            (LinearEquiv.piCongrRight fun _ ↦
              (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).symm)
    let hIsoG : SC₂η.H g ≃ₗ[S.functionField] L_top.obj.presheaf.stalk (genericPoint S) :=
      (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) g).trans
        (isoStalkEquiv eH2_g (genericPoint S))
    let hfinL : Module.finrank S.functionField (L_top.obj.presheaf.stalk (genericPoint S)) = 1 := by
      let Lf := (InvertibleSheaf.toFiniteLocallyFree S).obj L_top
      have := Lf.finrank_stalk (genericPoint S)
      rwa [InvertibleSheaf.rank_toFiniteLocallyFree_apply] at this
    ∃ (bE₁ : ∀ k, Module.Basis (Fin (r₁ k)) (S.presheaf.stalk (y : S)) ((E₁ k).obj.presheaf.stalk (y : S)))
      (bE₂ : ∀ k, Module.Basis (Fin (r₂ k)) (S.presheaf.stalk (y : S)) ((E₂ k).obj.presheaf.stalk (y : S)))
      (bL : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (L_top.obj.presheaf.stalk (y : S)))
      (vH₁ : ∀ k, detH SC₁η k) (vH₂ : ∀ k, detH SC₂η k) (c₁ c₂ : S.functionField),
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
      (∀ k, vH₂ k ≠ 0) ∧
      (∀ k (hk : k < g), detLinePiEquiv d (detLineEquiv (hIsoLt k hk) (vH₁ k)) =
        modTensorPowDiag (K := S.functionField) d (vH₂ k)) ∧
      (∀ k (h1 : g ≤ k) (h2 : k < N),
        haveI : Subsingleton (SC₁η.H k) := by
          have := subsingleton_stalk_of_isZero (hH1_ge k h1 h2) (genericPoint S)
          exact (stalkComplexHomologyEquiv C₁ N h0₁ (genericPoint S) k).injective.subsingleton
        detLineSubsingletonEquiv (K := S.functionField) (vH₁ k) = 1) ∧
      detLineOneEquiv hfinL (detLineEquiv hIsoG (vH₂ g)) = stalkToGeneric L_top.obj (y : S) (bL 0) ∧
      (∀ k (h1 : g < k) (h2 : k < N),
        haveI : Subsingleton (SC₂η.H k) := by
          have := subsingleton_stalk_of_isZero (hH2_gt k h1 h2) (genericPoint S)
          exact (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).injective.subsingleton
        detLineSubsingletonEquiv (K := S.functionField) (vH₂ k) = 1) ∧
      let vC₁ : ∀ k, detC SC₁η k := fun k ↦
        detXStalkEquiv C₁ h0₁ k (E₁ k) (hr₁ k) (eX₁ k)
          (stalkToGeneric (FiniteLocallyFreeSheaf.det (E₁ k)).obj (y : S)
            ((detStalkEquiv (E₁ k) (hr₁ k) (y : S)).symm
              (exteriorPower.ιMulti (S.presheaf.stalk (y : S)) (r₁ k) (bE₁ k))))
      let vC₂ : ∀ k, detC SC₂η k := fun k ↦
        detXStalkEquiv C₂ h0₂ k (E₂ k) (hr₂ k) (eX₂ k)
          (stalkToGeneric (FiniteLocallyFreeSheaf.det (E₂ k)).obj (y : S)
            ((detStalkEquiv (E₂ k) (hr₂ k) (y : S)).symm
              (exteriorPower.ιMulti (S.presheaf.stalk (y : S)) (r₂ k) (bE₂ k))))
      complexDetIso SC₁η (evenTensorVec S.functionField vC₁ N ⊗ₜ[S.functionField]
          oddTensorVec S.functionField vH₁ N) =
        c₁ • (oddTensorVec S.functionField vC₁ N ⊗ₜ[S.functionField]
          evenTensorVec S.functionField vH₁ N) ∧
      complexDetIso SC₂η (evenTensorVec S.functionField vC₂ N ⊗ₜ[S.functionField]
          oddTensorVec S.functionField vH₂ N) =
        c₂ • (oddTensorVec S.functionField vC₂ N ⊗ₜ[S.functionField]
          evenTensorVec S.functionField vH₂ N) ∧
      Ring.ordFrac (S.presheaf.stalk (y : S)) (c₁ * (c₂ ^ d)⁻¹) = 1 := by
  have : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
  have : ∀ k, (C₁.X k).IsQuasicoherent := fun k ↦
    (SheafOfModules.isQuasicoherent _).prop_of_iso (eX₁ k).symm
      (((FiniteLocallyFreeSheaf.toQuasicoherent S).obj (E₁ k)).property)
  have : ∀ k, (C₂.X k).IsQuasicoherent := fun k ↦
    (SheafOfModules.isQuasicoherent _).prop_of_iso (eX₂ k).symm
      (((FiniteLocallyFreeSheaf.toQuasicoherent S).obj (E₂ k)).property)
  have : ∀ k, Module.Finite S.functionField ((stalkComplex C₁ N h0₁ (genericPoint S)).obj k) :=
    fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₁ k) (genericPoint S)).symm
  have : ∀ k, Module.Finite S.functionField ((stalkComplex C₂ N h0₂ (genericPoint S)).obj k) :=
    fun k ↦ Module.Finite.equiv (isoStalkEquiv (eX₂ k) (genericPoint S)).symm
  intro SC₁η SC₂η hIsoLt hIsoG hfinL
  let V := S.presheaf.stalk (y : S)
  let K := S.functionField
  let SC₁ := stalkComplex C₁ N h0₁ (y : S)
  let SC₂ := stalkComplex C₂ N h0₂ (y : S)
  let eBC₁ := baseChangeStalkComplexEquiv C₁ N h0₁ (y : S)
  let eBC₂ := baseChangeStalkComplexEquiv C₂ N h0₂ (y : S)
  let bE₁ (k : ℕ) : Module.Basis (Fin (r₁ k)) V ((E₁ k).obj.presheaf.stalk (y : S)) :=
    Module.finBasisOfFinrankEq V _ (by rw [(E₁ k).finrank_stalk, hr₁ k])
  let bE₂ (k : ℕ) : Module.Basis (Fin (r₂ k)) V ((E₂ k).obj.presheaf.stalk (y : S)) :=
    Module.finBasisOfFinrankEq V _ (by rw [(E₂ k).finrank_stalk, hr₂ k])
  let Lf := (InvertibleSheaf.toFiniteLocallyFree S).obj L_top
  let bL : Module.Basis (Fin 1) V (L_top.obj.presheaf.stalk (y : S)) :=
    Module.finBasisOfFinrankEq V (Lf.obj.presheaf.stalk (y : S))
      (by rw [Lf.finrank_stalk, InvertibleSheaf.rank_toFiniteLocallyFree_apply])
  let bC₁ (k : ℕ) : Module.Basis (Fin (r₁ k)) V (SC₁.obj k) :=
    (bE₁ k).map (isoStalkEquiv (eX₁ k) (y : S)).symm
  let bC₂ (k : ℕ) : Module.Basis (Fin (r₂ k)) V (SC₂.obj k) :=
    (bE₂ k).map (isoStalkEquiv (eX₂ k) (y : S)).symm
  let hIsoLt_y (k : ℕ) (hk : k < g) : SC₁.H k ≃ₗ[V] (Fin d → SC₂.H k) :=
    (stalkComplexHomologyEquiv C₁ N h0₁ (y : S) k).trans <|
      (isoStalkEquiv (eH_lt k hk) (y : S)).trans <|
        (biproductStalkEquiv _ d (y : S)).trans
          (LinearEquiv.piCongrRight fun _ ↦
            (stalkComplexHomologyEquiv C₂ N h0₂ (y : S) k).symm)
  let hIsoG_y : SC₂.H g ≃ₗ[V] L_top.obj.presheaf.stalk (y : S) :=
    (stalkComplexHomologyEquiv C₂ N h0₂ (y : S) g).trans (isoStalkEquiv eH2_g (y : S))
  have htorsG_bot : Submodule.torsion V (SC₂.H g) = ⊥ :=
    torsion_eq_bot_of_equiv_free bL hIsoG_y
  let eFreeG_y : SC₂.HFree (V := V) g ≃ₗ[V] L_top.obj.presheaf.stalk (y : S) :=
    (Submodule.quotEquivOfEqBot _ htorsG_bot).trans hIsoG_y
  have h2_ex (k : ℕ) := exists_hFree_basis_and_length_ne_top SC₂ bC₂ k
  let h₂ (k : ℕ) : ℕ :=
    if k < g then (h2_ex k).1.choose
    else if k = g then 1
    else 0
  let hFreeCast : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → SC₂.HFree (V := V) k₁ ≃ₗ[V] SC₂.HFree (V := V) k₂ :=
    fun h ↦ by subst h; exact LinearEquiv.refl V _
  let bH₂ (k : ℕ) : Module.Basis (Fin (h₂ k)) V (SC₂.HFree (V := V) k) :=
    if hlt : k < g then
      (h2_ex k).1.choose_spec.some.reindex (finCongr (show (h2_ex k).1.choose = h₂ k by dsimp only [h₂]; simp [hlt]))
    else if heq : k = g then
      (bL.map (eFreeG_y.symm.trans (hFreeCast heq.symm))).reindex
        (finCongr (show 1 = h₂ k by dsimp only [h₂]; simp [heq]))
    else
      haveI : Subsingleton (SC₂.HFree (V := V) k) := by
        by_cases hkN : k < N
        · have : Subsingleton (SC₂.H k) := by
            have := subsingleton_stalk_of_isZero (hH2_gt k (by omega) hkN) (y : S)
            exact (stalkComplexHomologyEquiv C₂ N h0₂ (y : S) k).injective.subsingleton
          exact (Submodule.Quotient.mk_surjective _).subsingleton
        · have : Subsingleton (SC₂.obj k) := SC₂.subsingleton_ge k (by omega)
          have : Subsingleton (SC₂.Z k) := Subtype.val_injective.subsingleton
          have : Subsingleton (SC₂.H k) := (Submodule.Quotient.mk_surjective _).subsingleton
          exact (Submodule.Quotient.mk_surjective _).subsingleton
      (Module.Basis.empty (ι := Fin 0) (SC₂.HFree (V := V) k)).reindex
        (finCongr (show 0 = h₂ k by dsimp only [h₂]; simp [hlt, heq]))
  let h₁ (k : ℕ) : ℕ := if k < g then d * h₂ k else 0
  let bH₁ (k : ℕ) : Module.Basis (Fin (h₁ k)) V (SC₁.HFree (V := V) k) :=
    if hlt : k < g then
      ((piBasis (bH₂ k) d).map (quotTorsionPiEquiv d (hIsoLt_y k hlt)).symm).reindex
        (finCongr (show d * h₂ k = h₁ k by dsimp only [h₁]; simp [hlt]))
    else
      haveI : Subsingleton (SC₁.HFree (V := V) k) := by
        by_cases hkN : k < N
        · have : Subsingleton (SC₁.H k) := by
            have := subsingleton_stalk_of_isZero (hH1_ge k (by omega) hkN) (y : S)
            exact (stalkComplexHomologyEquiv C₁ N h0₁ (y : S) k).injective.subsingleton
          exact (Submodule.Quotient.mk_surjective _).subsingleton
        · have : Subsingleton (SC₁.obj k) := SC₁.subsingleton_ge k (by omega)
          have : Subsingleton (SC₁.Z k) := Subtype.val_injective.subsingleton
          have : Subsingleton (SC₁.H k) := (Submodule.Quotient.mk_surjective _).subsingleton
          exact (Submodule.Quotient.mk_surjective _).subsingleton
      (Module.Basis.empty (ι := Fin 0) (SC₁.HFree (V := V) k)).reindex
        (finCongr (show 0 = h₁ k by dsimp only [h₁]; simp [hlt]))
  let bH₁K (k : ℕ) : Module.Basis (Fin (h₁ k)) K (SC₁η.H k) :=
    (hFreeLocBasis SC₁ bC₁ k (bH₁ k)).map (eBC₁.hEquiv k)
  let bH₂K (k : ℕ) : Module.Basis (Fin (h₂ k)) K (SC₂η.H k) :=
    (hFreeLocBasis SC₂ bC₂ k (bH₂ k)).map (eBC₂.hEquiv k)
  obtain ⟨c₁, hc₁, hdet₁, hord₁⟩ := dvr_stalkComplex_ord C₁ h0₁ E₁ r₁ hr₁ eX₁ y bE₁ h₁ bH₁
  obtain ⟨c₂, hc₂, hdet₂, hord₂⟩ := dvr_stalkComplex_ord C₂ h0₂ E₂ r₂ hr₂ eX₂ y bE₂ h₂ bH₂
  refine ⟨bE₁, bE₂, bL, fun k ↦ detBasisVec (bH₁K k), fun k ↦ detBasisVec (bH₂K k), c₁, c₂,
    hc₁, hc₂, fun k ↦ detBasisVec_ne_zero (bH₂K k), ?_, ?_, ?_, ?_, hdet₁, hdet₂, ?_⟩
  · intro k hk
    rw [detLineEquiv_detBasisVec]
    have hmap : (bH₁K k).map (hIsoLt k hk) =
        (piBasis (bH₂K k) d).reindex (finCongr (by dsimp only [h₁]; simp [hk])) := by
      ext j i
      simp only [Module.Basis.map_apply, Module.Basis.reindex_apply, bH₁K, hFreeLocBasis_apply]
      have hcomm (q : SC₁.HFree (V := V) k) :
          hIsoLt k hk (eBC₁.hEquiv k (SC₁.hFreeLoc (K := K) k q)) i =
            eBC₂.hEquiv k (SC₂.hFreeLoc (K := K) k (quotTorsionPiEquiv d (hIsoLt_y k hk) q i)) := by
        obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (Submodule.torsion V (SC₁.H k)) q
        change hIsoLt k hk (eBC₁.hEquiv k (SC₁.hLoc (K := K) k z)) i =
          eBC₂.hEquiv k (SC₂.hLoc (K := K) k (hIsoLt_y k hk z i))
        dsimp only [hIsoLt, hIsoLt_y, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
        rw [← stalkComplexHomologyEquiv_naturality C₁ N h0₁ (y : S) k z]
        change (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).symm
            (biproductStalkEquiv _ d (genericPoint S)
              ((eH_lt k hk).hom.stalkₗ (genericPoint S) (stalkToGeneric _ (y : S) _)) i) = _
        rw [← stalkToGeneric_naturality (eH_lt k hk).hom (y : S),
          biproductStalkEquiv_stalkToGeneric]
        have h2 := stalkComplexHomologyEquiv_naturality C₂ N h0₂ (y : S) k
          ((stalkComplexHomologyEquiv C₂ N h0₂ (y : S) k).symm
            (biproductStalkEquiv _ d (y : S)
              ((eH_lt k hk).hom.stalkₗ (y : S) (stalkComplexHomologyEquiv C₁ N h0₁ (y : S) k z)) i))
        rw [LinearEquiv.apply_symm_apply] at h2
        rw [h2, LinearEquiv.symm_apply_apply]; rfl
      rw [hcomm (bH₁ k j)]
      have hb1 : quotTorsionPiEquiv d (hIsoLt_y k hk) (bH₁ k j) =
          piBasis (bH₂ k) d (finCongr (by dsimp only [h₁]; simp [hk]) j) := by
        dsimp only [bH₁]; rw [dite_eq_left_of_eq_true (eq_true hk), Module.Basis.reindex_apply,
          Module.Basis.map_apply, LinearEquiv.apply_symm_apply]; rfl
      rw [hb1]
      exact piBasis_map_apply (bH₂ k) (bH₂K k)
        (fun x ↦ eBC₂.hEquiv k (SC₂.hFreeLoc (K := K) k x)) (by rw [map_zero, map_zero])
        (fun l ↦ by dsimp only [bH₂K]; rw [Module.Basis.map_apply, hFreeLocBasis_apply]) d _ i
    rw [hmap, detBasisVec_reindex, detLinePiEquiv_detBasisVec]
  · intro k h1 h2
    have hk0 : h₁ k = 0 := by dsimp only [h₁]; simp [Nat.not_lt.mpr h1]
    have : Subsingleton (SC₁η.H k) := by
      have := subsingleton_stalk_of_isZero (hH1_ge k h1 h2) (genericPoint S)
      exact (stalkComplexHomologyEquiv C₁ N h0₁ (genericPoint S) k).injective.subsingleton
    dsimp only; rw [← detBasisVec_reindex (bH₁K k) hk0]
    exact detLineSubsingletonEquiv_detBasisVec ((bH₁K k).reindex (finCongr hk0))
  · rw [detLineEquiv_detBasisVec]
    have hg1 : h₂ g = 1 := by dsimp only [h₂]; simp
    rw [← detBasisVec_reindex ((bH₂K g).map hIsoG) hg1, detLineOneEquiv_detBasisVec]
    simp only [Module.Basis.reindex_apply, Module.Basis.map_apply, bH₂K, hFreeLocBasis_apply]
    have hb2g : bH₂ g ((finCongr hg1).symm 0) = eFreeG_y.symm (bL 0) := by
      dsimp only [bH₂]; rw [dite_eq_right_of_eq_false (eq_false (lt_irrefl g)),
        dite_eq_left_of_eq_true (eq_true rfl), Module.Basis.reindex_apply, Module.Basis.map_apply]
      rfl
    rw [hb2g]
    have heq0 : eFreeG_y.symm (bL 0) = (Submodule.torsion V (SC₂.H g)).mkQ (hIsoG_y.symm (bL 0)) := rfl
    rw [heq0]
    change hIsoG (eBC₂.hEquiv g (SC₂.hLoc (K := K) g (hIsoG_y.symm (bL 0)))) =
      stalkToGeneric L_top.obj (y : S) (bL 0)
    dsimp only [hIsoG, hIsoG_y, LinearEquiv.trans_apply]
    rw [← stalkComplexHomologyEquiv_naturality C₂ N h0₂ (y : S) g]
    change eH2_g.hom.stalkₗ (genericPoint S) (stalkToGeneric _ (y : S)
      (stalkComplexHomologyEquiv C₂ N h0₂ (y : S) g
        ((stalkComplexHomologyEquiv C₂ N h0₂ (y : S) g).symm (eH2_g.inv.stalkₗ (y : S) (bL 0))))) = _
    rw [LinearEquiv.apply_symm_apply, ← stalkToGeneric_naturality eH2_g.hom (y : S)]
    congr 1
    rw [← LinearMap.comp_apply, ← Scheme.Modules.Hom.stalkₗ_comp, Iso.inv_hom_id,
      Scheme.Modules.Hom.stalkₗ_id, LinearMap.id_apply]
  · intro k h1 h2
    have hk0 : h₂ k = 0 := by dsimp only [h₂]; simp [Nat.not_lt.mpr h1.le, Nat.ne_of_gt h1]
    have : Subsingleton (SC₂η.H k) := by
      have := subsingleton_stalk_of_isZero (hH2_gt k h1 h2) (genericPoint S)
      exact (stalkComplexHomologyEquiv C₂ N h0₂ (genericPoint S) k).injective.subsingleton
    dsimp only; rw [← detBasisVec_reindex (bH₂K k) hk0]
    exact detLineSubsingletonEquiv_detBasisVec ((bH₂K k).reindex (finCongr hk0))
  · rw [map_mul, map_inv₀, map_pow, hord₁, hord₂, ← WithZero.coe_pow, ← WithZero.coe_inv,
      ← WithZero.coe_mul, ← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add]
    suffices hsum :
        (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (k + 1) *
            ((Module.length V (Submodule.torsion V (SC₁.H k))).toNat : ℤ)) +
          -(d • ∑ k ∈ Finset.range N, (-1 : ℤ) ^ (k + 1) *
            ((Module.length V (Submodule.torsion V (SC₂.H k))).toNat : ℤ)) = 0 by
      rw [hsum, ofAdd_zero, WithZero.coe_one]
    rw [nsmul_eq_mul, Finset.mul_sum, ← sub_eq_add_neg, sub_eq_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    by_cases hkg : k < g
    · have hlen := length_torsion_eq_mul_of_equiv_pi d (hIsoLt_y k hkg)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp (h2_ex k).2
      rw [hlen, ← hm, ← Nat.cast_mul, ENat.toNat_natCast, ENat.toNat_natCast, Nat.cast_mul]
      ring
    · have hlen1 : (Module.length V (Submodule.torsion V (SC₁.H k))).toNat = 0 := by
        have : Subsingleton (SC₁.H k) := by
          have := subsingleton_stalk_of_isZero (hH1_ge k (by omega) hkN) (y : S)
          exact (stalkComplexHomologyEquiv C₁ N h0₁ (y : S) k).injective.subsingleton
        have : Subsingleton (Submodule.torsion V (SC₁.H k)) := Subtype.val_injective.subsingleton
        rw [Module.length_eq_zero_iff.mpr this, ENat.toNat_zero]
      have hlen2 : (Module.length V (Submodule.torsion V (SC₂.H k))).toNat = 0 := by
        rcases eq_or_lt_of_le (Nat.not_lt.mp hkg) with rfl | hgt
        · have : Subsingleton (Submodule.torsion V (SC₂.H g)) := by
            rw [htorsG_bot]; infer_instance
          rw [Module.length_eq_zero_iff.mpr this, ENat.toNat_zero]
        · have : Subsingleton (SC₂.H k) := by
            have := subsingleton_stalk_of_isZero (hH2_gt k hgt hkN) (y : S)
            exact (stalkComplexHomologyEquiv C₂ N h0₂ (y : S) k).injective.subsingleton
          have : Subsingleton (Submodule.torsion V (SC₂.H k)) := Subtype.val_injective.subsingleton
          rw [Module.length_eq_zero_iff.mpr this, ENat.toNat_zero]
      rw [hlen1, hlen2]; simp

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
