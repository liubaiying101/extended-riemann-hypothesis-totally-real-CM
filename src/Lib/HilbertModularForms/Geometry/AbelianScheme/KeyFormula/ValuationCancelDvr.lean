module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrHFreeLoc
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelStalk
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
public import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNatStep
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.DvrComplexDet
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.LocalRing.Basic

/-!
# DVR Stalk-Complex Determinant Valuation and Basis-Vector Congruence Helpers (Link 6)

1. `evenTensorVec_congr` / `oddTensorVec_congr`: `evenTensorVec`/`oddTensorVec` up to `n` depend
   only on degrees `k < n`.
2. `evenTensorRingEquiv` / `oddTensorRingEquiv` & `exists_basis_fin1_eq_of_equiv`: produces
   `Fin 1`-bases of stalk tensor products from degreewise trivializations.
3. `detLineEquiv_detBasisVec` & `ord_eq_zero_of_ordFrac_eq_one`.
4. `dvr_stalkComplex_ord`: evaluates `complexDetIso (stalkComplex C η)` on local `V`-basis
   vectors at a codimension-one point `y` of a locally Noetherian integral normal scheme and
   records its `Ring.ordFrac`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Congruence, Trivialization, and `detLineEquiv` Basis Helpers -/

section Helpers

variable {R : Type} [CommRing R]

lemma evenTensorVec_congr {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    {v w : ∀ k, F k} {n : ℕ} (h : ∀ k < n, v k = w k) :
    evenTensorVec R v n = evenTensorVec R w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    by_cases hk : Even k
    · rw [evenTensorVec_succ_even v hk, evenTensorVec_succ_even w hk, ih', h k (Nat.lt_succ_self k)]
    · rw [evenTensorVec_succ_not_even v hk, evenTensorVec_succ_not_even w hk, ih']

lemma oddTensorVec_congr {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    {v w : ∀ k, F k} {n : ℕ} (h : ∀ k < n, v k = w k) :
    oddTensorVec R v n = oddTensorVec R w n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    by_cases hk : Odd k
    · rw [oddTensorVec_succ_odd v hk, oddTensorVec_succ_odd w hk, ih', h k (Nat.lt_succ_self k)]
    · rw [oddTensorVec_succ_not_odd v hk, oddTensorVec_succ_not_odd w hk, ih']

/-- Trivialization `evenTensor R F n ≃ₗ[R] R` from degreewise trivializations `F k ≃ₗ[R] R`. -/
def evenTensorRingEquiv {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    (e : ∀ k, F k ≃ₗ[R] R) : ∀ n, evenTensor R F n ≃ₗ[R] R
  | 0 => LinearEquiv.refl R R
  | k + 1 =>
    if hk : Even k then
      (castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm.trans <|
        (TensorProduct.congr (evenTensorRingEquiv e k) (e k)).trans (TensorProduct.rid R R)
    else
      (castModR (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)).trans
        (evenTensorRingEquiv e k)

/-- Trivialization `oddTensor R F n ≃ₗ[R] R` from degreewise trivializations `F k ≃ₗ[R] R`. -/
def oddTensorRingEquiv {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    (e : ∀ k, F k ≃ₗ[R] R) : ∀ n, oddTensor R F n ≃ₗ[R] R
  | 0 => LinearEquiv.refl R R
  | k + 1 =>
    if hk : Odd k then
      (castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hk h).symm)).symm.trans <|
        (TensorProduct.congr (oddTensorRingEquiv e k) (e k)).trans (TensorProduct.rid R R)
    else
      (castModR (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hk)).trans
        (oddTensorRingEquiv e k)

lemma evenTensorRingEquiv_vec {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    (e : ∀ k, F k ≃ₗ[R] R) (v : ∀ k, F k) (hv : ∀ k, e k (v k) = 1) (n : ℕ) :
    evenTensorRingEquiv e n (evenTensorVec R v n) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [evenTensorRingEquiv]
    by_cases hk : Even k
    · rw [dite_eq_left_of_eq_true (eq_true hk), evenTensorVec_succ_even v hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        ih, hv k, TensorProduct.rid_tmul, one_smul]
    · rw [dite_eq_right_of_eq_false (eq_false hk), evenTensorVec_succ_not_even v hk]
      simp only [LinearEquiv.trans_apply, castModR_trans_cancel, ih]

lemma oddTensorRingEquiv_vec {F : ℕ → Type} [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)]
    (e : ∀ k, F k ≃ₗ[R] R) (v : ∀ k, F k) (hv : ∀ k, e k (v k) = 1) (n : ℕ) :
    oddTensorRingEquiv e n (oddTensorVec R v n) = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp only [oddTensorRingEquiv]
    by_cases hk : Odd k
    · rw [dite_eq_left_of_eq_true (eq_true hk), oddTensorVec_succ_odd v hk]
      simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
        ih, hv k, TensorProduct.rid_tmul, one_smul]
    · rw [dite_eq_right_of_eq_false (eq_false hk), oddTensorVec_succ_not_odd v hk]
      simp only [LinearEquiv.trans_apply, castModR_trans_cancel, ih]

lemma exists_basis_fin1_eq_of_equiv {M : Type} [AddCommGroup M] [Module R M]
    (e : M ≃ₗ[R] R) {g : M} (hg : e g = 1) :
    ∃ b : Module.Basis (Fin 1) R M, b 0 = g := by
  let b : Module.Basis (Fin 1) R M :=
    Module.Basis.ofEquivFun (e.trans (LinearEquiv.funUnique (Fin 1) R R).symm)
  refine ⟨b, e.injective ?_⟩
  rw [hg]
  simp [b]

lemma detLineEquiv_detBasisVec {K M N : Type} [Field K]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N] {r : ℕ}
    (e : M ≃ₗ[K] N) (b : Module.Basis (Fin r) K M) :
    detLineEquiv e (detBasisVec b) = detBasisVec (b.map e) := by
  dsimp only [detBasisVec]
  have hr : r = Module.finrank K M := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have h1 : exteriorPowerCongr K M hr (exteriorPower.ιMulti K r b) =
      exteriorPower.ιMulti K (Module.finrank K M) (b ∘ finCongr hr.symm) :=
    exteriorPowerCongr_ιMulti hr b
  rw [h1, detLineEquiv_ιMulti, exteriorPowerCongr_ιMulti]
  rfl

lemma detLineSubsingletonEquiv_detBasisVec {K M : Type} [Field K]
    [AddCommGroup M] [Module K M] [Subsingleton M] (b : Module.Basis (Fin 0) K M) :
    detLineSubsingletonEquiv (K := K) (detBasisVec b) = 1 := by
  dsimp only [detBasisVec]
  rw [exteriorPowerCongr_ιMulti, detLineSubsingletonEquiv_ιMulti]

lemma ord_eq_zero_of_ordFrac_eq_one {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    (y : CodimensionOnePoint S) {c : S.functionField} (hc : c ≠ 0)
    (h1 : haveI : Ring.KrullDimLE 1 (S.presheaf.stalk (y : S)) := krullDimLE_of_coheight_le y.2.le
      Ring.ordFrac (S.presheaf.stalk (y : S)) c = 1) :
    S.ord c (y : S) = 0 := by
  rw [S.ord_eq_iff y.2 hc, ofAdd_zero, WithZero.coe_one]
  exact h1

end Helpers

/-! ### 2. DVR Determinant Valuation on the Generic Stalk of a Bounded Complex -/

theorem dvr_stalkComplex_ord {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] {N : ℕ}
    (C : CochainComplex S.Modules ℕ) (h0 : ∀ k, N ≤ k → IsZero (C.X k))
    (E : ℕ → FiniteLocallyFreeSheaf S) (r : ℕ → ℕ)
    (hr : ∀ k x, (E k).rank x = r k) (eX : ∀ k, C.X k ≅ (E k).obj)
    (y : CodimensionOnePoint S)
    (bE : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk (y : S)) ((E k).obj.presheaf.stalk (y : S)))
    (h : ℕ → ℕ)
    (bH : ∀ k, Module.Basis (Fin (h k)) (S.presheaf.stalk (y : S))
      ((stalkComplex C N h0 (y : S)).HFree (V := S.presheaf.stalk (y : S)) k)) :
    letI : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
      IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
    letI : ∀ k, (C.X k).IsQuasicoherent := fun k ↦
      (SheafOfModules.isQuasicoherent _).prop_of_iso (eX k).symm
        (((FiniteLocallyFreeSheaf.toQuasicoherent S).obj (E k)).property)
    let SC := stalkComplex C N h0 (y : S)
    let SCη := stalkComplex C N h0 (genericPoint S)
    let eBC := baseChangeStalkComplexEquiv C N h0 (y : S)
    let bC : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk (y : S)) (SC.obj k) :=
      fun k ↦ (bE k).map (isoStalkEquiv (eX k) (y : S)).symm
    let bHK : ∀ k, Module.Basis (Fin (h k)) S.functionField (SCη.H k) :=
      fun k ↦ (hFreeLocBasis SC bC k (bH k)).map (eBC.hEquiv k)
    letI : ∀ k, Module.Finite S.functionField (SCη.obj k) := fun k ↦
      Module.Finite.equiv (isoStalkEquiv (eX k) (genericPoint S)).symm
    let vCη : ∀ k, detC SCη k := fun k ↦
      detXStalkEquiv C h0 k (E k) (hr k) (eX k)
        (stalkToGeneric (FiniteLocallyFreeSheaf.det (E k)).obj (y : S)
          ((detStalkEquiv (E k) (hr k) (y : S)).symm
            (exteriorPower.ιMulti (S.presheaf.stalk (y : S)) (r k) (bE k))))
    let vHη : ∀ k, detH SCη k := fun k ↦ detBasisVec (bHK k)
    ∃ c : S.functionField, c ≠ 0 ∧
      complexDetIso SCη (evenTensorVec S.functionField vCη N ⊗ₜ[S.functionField]
        oddTensorVec S.functionField vHη N) =
        c • (oddTensorVec S.functionField vCη N ⊗ₜ[S.functionField]
          evenTensorVec S.functionField vHη N) ∧
      Ring.ordFrac (S.presheaf.stalk (y : S)) c = Multiplicative.ofAdd
        (∑ k ∈ Finset.range N, (-1 : ℤ) ^ (k + 1) *
          ((Module.length (S.presheaf.stalk (y : S))
            (Submodule.torsion (S.presheaf.stalk (y : S)) (SC.H k))).toNat : ℤ)) := by
  have : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
  have : ∀ k, (C.X k).IsQuasicoherent := fun k ↦
    (SheafOfModules.isQuasicoherent _).prop_of_iso (eX k).symm
      (((FiniteLocallyFreeSheaf.toQuasicoherent S).obj (E k)).property)
  intro SC SCη eBC bC bHK vCη vHη
  have : ∀ k, Module.Finite (S.presheaf.stalk (y : S)) (SC.obj k) :=
    fun k ↦ Module.Finite.of_basis (bC k)
  have : ∀ k, Module.Free (S.presheaf.stalk (y : S)) (SC.obj k) :=
    fun k ↦ Module.Free.of_basis (bC k)
  let CK := SC.baseChange S.functionField
  have : ∀ k, Module.Finite S.functionField (CK.obj k) :=
    fun k ↦ Module.Finite.base_change (S.presheaf.stalk (y : S)) S.functionField (SC.obj k)
  have : ∀ k, Module.Finite S.functionField (SCη.obj k) := fun k ↦
    Module.Finite.equiv (isoStalkEquiv (eX k) (genericPoint S)).symm
  obtain ⟨c, hc_ne, hdet, hord⟩ := dvr_complexDetIso_ordFrac (K := S.functionField) SC bC bH
    (fun k ↦ hFreeLocBasis SC bC k (bH k)) (fun k j ↦ hFreeLocBasis_apply SC bC k (bH k) j)
  refine ⟨c, hc_ne, ?_, hord⟩
  let vC_bc : ∀ k, detC (SC.baseChange S.functionField) k :=
    fun k ↦ detBasisVec ((bC k).baseChange S.functionField)
  let vH_bc : ∀ k, detH (SC.baseChange S.functionField) k :=
    fun k ↦ detBasisVec (hFreeLocBasis SC bC k (bH k))
  let F := TensorProduct.congr (oddTensorEquiv (fun k ↦ detLineEquiv (eBC.objEquiv k)) N)
    (evenTensorEquiv (fun k ↦ detLineEquiv (eBC.hEquiv k)) N)
  have hnat := complexDetIso_naturality eBC
    (evenTensorVec S.functionField vC_bc N ⊗ₜ[S.functionField] oddTensorVec S.functionField vH_bc N)
  have hL : F (complexDetIso (SC.baseChange S.functionField)
      (evenTensorVec S.functionField vC_bc N ⊗ₜ[S.functionField] oddTensorVec S.functionField vH_bc N)) =
      c • (oddTensorVec S.functionField vCη N ⊗ₜ[S.functionField] evenTensorVec S.functionField vHη N) := by
    have h1 := congrArg F hdet
    refine h1.trans ?_
    rw [_root_.map_smul, TensorProduct.congr_tmul, oddTensorEquiv_vec, evenTensorEquiv_vec]
    congr 1; congr 1
    · exact oddTensorVec_congr fun k _ ↦
        (detXStalkEquiv_stalkToGeneric C h0 k (E k) (hr k) (eX k) (y : S) (bE k)).symm
    · exact evenTensorVec_congr fun k _ ↦
        detLineEquiv_detBasisVec (eBC.hEquiv k) (hFreeLocBasis SC bC k (bH k))
  have hR : complexDetIso SCη
      (TensorProduct.congr (evenTensorEquiv (fun k ↦ detLineEquiv (eBC.objEquiv k)) N)
        (oddTensorEquiv (fun k ↦ detLineEquiv (eBC.hEquiv k)) N)
        (evenTensorVec S.functionField vC_bc N ⊗ₜ[S.functionField] oddTensorVec S.functionField vH_bc N)) =
      complexDetIso SCη
        (evenTensorVec S.functionField vCη N ⊗ₜ[S.functionField] oddTensorVec S.functionField vHη N) := by
    rw [TensorProduct.congr_tmul, evenTensorEquiv_vec, oddTensorEquiv_vec]
    congr 1; congr 1
    · exact evenTensorVec_congr fun k _ ↦
        (detXStalkEquiv_stalkToGeneric C h0 k (E k) (hr k) (eX k) (y : S) (bE k)).symm
    · exact oddTensorVec_congr fun k _ ↦
        detLineEquiv_detBasisVec (eBC.hEquiv k) (hFreeLocBasis SC bC k (bH k))
  exact hR.symm.trans (hnat.symm.trans hL)

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
