module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.SheafAltTensor
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAux
public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelDvr
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ValuationCancelAlg
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.RingTheory.OrderOfVanishing

/-!
# Stalk Generators, Tensor-Power Stalk Equivalences, and Order-Zero Ratio Helpers (Link 6)

1. `piBasis_map_apply` & `detBasisVec_reindex`: basis transport helpers.
2. `invTensorPowStalkEquiv` & `invTensorPowStalkEquiv_stalkToGeneric`: stalk equivalence for
   `(TauCeti.tensorPow L d).obj` compatible with `stalkToGeneric`.
3. `sheafEvenDetGen` / `sheafOddDetGen` and their stalk trivializations `exists_equiv_*`.
4. `ord_zero_from_gen_ratio`: reduces the arbitrary-basis codimension-one order condition of
   `nonempty_iso_of_genericEquiv_ord_zero` to a single pair of local basis generators `gP`, `gQ`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TopCat.Presheaf TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Basis Transport Helpers -/

lemma piBasis_map_apply {R₁ R₂ M₁ M₂ : Type} [CommRing R₁] [CommRing R₂]
    [AddCommGroup M₁] [Module R₁ M₁] [AddCommGroup M₂] [Module R₂ M₂]
    {h : ℕ} (b₁ : Module.Basis (Fin h) R₁ M₁) (b₂ : Module.Basis (Fin h) R₂ M₂)
    (f : M₁ → M₂) (hf0 : f 0 = 0) (hfb : ∀ i, f (b₁ i) = b₂ i) :
    ∀ (d : ℕ) (j : Fin (d * h)) (l : Fin d),
      f (piBasis b₁ d j l) = piBasis b₂ d j l
  | 0, _, l => l.elim0
  | n + 1, j, l => by
    have hmul : h + n * h = (n + 1) * h := by rw [Nat.succ_mul, add_comm]
    dsimp only [piBasis]
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
    generalize (finSumFinEquiv.trans (finCongr hmul)).symm j = s
    rcases s with i | j'
    · simp only [Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl]
      cases l using Fin.cases with
      | zero => exact hfb i
      | succ _ => exact hf0
    · simp only [Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr]
      cases l using Fin.cases with
      | zero => exact hf0
      | succ l' => exact piBasis_map_apply b₁ b₂ f hf0 hfb n j' l'

lemma detBasisVec_reindex {K M : Type} [Field K] [AddCommGroup M] [Module K M] {r s : ℕ}
    (b : Module.Basis (Fin r) K M) (h : r = s) :
    detBasisVec (b.reindex (finCongr h)) = detBasisVec b := by
  subst h
  dsimp only [detBasisVec]
  rw [exteriorPowerCongr_ιMulti, exteriorPowerCongr_ιMulti]
  congr 1; funext i; simp

/-! ### 2. Tensor-Power Stalk Equivalence for `InvertibleSheaf` -/

lemma invertibleSheaf_tensorPow_obj_eq {S : Scheme.{0}} (L : InvertibleSheaf S) :
    ∀ d : ℕ, (TauCeti.tensorPow L d).obj = TauCeti.tensorPow L.obj d
  | 0 => rfl
  | n + 1 => congrArg (L.obj ⊗ ·) (invertibleSheaf_tensorPow_obj_eq L n)

/-- Wrapper around `tensorPowStalkEquiv` with ring `S.presheaf.stalk x` syntactically. -/
def tensorPowStalkEquivS {S : Scheme.{0}} (M : S.Modules) (x : S) (d : ℕ) :
    (TauCeti.tensorPow M d).presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      modTensorPow (S.presheaf.stalk x) (M.presheaf.stalk x) d :=
  tensorPowStalkEquiv M x d

/-- Stalk equivalence `(TauCeti.tensorPow L d).obj_x ≃ₗ[𝒪_{S,x}] modTensorPow 𝒪_{S,x} L_x d`. -/
def invTensorPowStalkEquiv {S : Scheme.{0}} (L : InvertibleSheaf S) (x : S) (d : ℕ) :
    (TauCeti.tensorPow L d).obj.presheaf.stalk x ≃ₗ[S.presheaf.stalk x]
      modTensorPow (S.presheaf.stalk x) (L.obj.presheaf.stalk x) d :=
  (stalkCastEquiv x (invertibleSheaf_tensorPow_obj_eq L d)).trans
    (tensorPowStalkEquivS L.obj x d)

lemma invTensorPowStalkEquiv_stalkToGeneric {S : Scheme.{0}} [IsIntegral S]
    (L : InvertibleSheaf S) (y : S) (d : ℕ) (v : L.obj.presheaf.stalk y) :
    invTensorPowStalkEquiv L (genericPoint S) d
        (stalkToGeneric (TauCeti.tensorPow L d).obj y
          ((invTensorPowStalkEquiv L y d).symm (modTensorPowDiag (K := S.presheaf.stalk y) d v))) =
      modTensorPowDiag (K := S.functionField) d (stalkToGeneric L.obj y v) := by
  have hcast : ∀ {M₁ M₂ : S.Modules} (h : M₁ = M₂) (z : M₂.presheaf.stalk y),
      stalkCastEquiv (genericPoint S) h
        (stalkToGeneric M₁ y ((stalkCastEquiv y h).symm z)) =
      stalkToGeneric M₂ y z := by
    rintro M _ rfl z; rfl
  dsimp only [invTensorPowStalkEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply]
  rw [hcast (invertibleSheaf_tensorPow_obj_eq L d)]
  exact tensorPowStalkEquiv_stalkToGeneric L.obj y d (fun _ ↦ v)

lemma exists_equiv_invTensorPow_gen {S : Scheme.{0}} (L : InvertibleSheaf S) {y : S}
    {g : L.obj.presheaf.stalk y}
    (eL : L.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y) (hg : eL g = 1)
    (d : ℕ) :
    ∃ e : (TauCeti.tensorPow L d).obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y,
      e ((invTensorPowStalkEquiv L y d).symm (modTensorPowDiag (K := S.presheaf.stalk y) d g)) = 1 := by
  refine ⟨(invTensorPowStalkEquiv L y d).trans ((modTensorPowCongr eL d).trans
    (modTensorPowRingEquiv d)), ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, modTensorPowCongr_diag, hg,
    modTensorPowRingEquiv_diag]

/-! ### 3. Alternating-Determinant Stalk Generators and Trivializations -/

/-- Auxiliary `Fin 1`-basis generator for `sheafEvenTensor (det ∘ E) N` at `y`. -/
def sheafEvenDetGen {S : Scheme.{0}} (E : ℕ → FiniteLocallyFreeSheaf S) (r : ℕ → ℕ)
    (hr : ∀ k x, (E k).rank x = r k) (N : ℕ) (y : S)
    (bE : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk y) ((E k).obj.presheaf.stalk y)) :
    (sheafEvenTensor (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) N).obj.presheaf.stalk y :=
  (sheafEvenTensorStalkEquiv (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) y N).symm
    (evenTensorVec (S.presheaf.stalk y) (fun k ↦
      (detStalkEquiv (E k) (hr k) y).symm
        (exteriorPower.ιMulti (S.presheaf.stalk y) (r k) (bE k))) N)

/-- Auxiliary `Fin 1`-basis generator for `sheafOddTensor (det ∘ E) N` at `y`. -/
def sheafOddDetGen {S : Scheme.{0}} (E : ℕ → FiniteLocallyFreeSheaf S) (r : ℕ → ℕ)
    (hr : ∀ k x, (E k).rank x = r k) (N : ℕ) (y : S)
    (bE : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk y) ((E k).obj.presheaf.stalk y)) :
    (sheafOddTensor (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) N).obj.presheaf.stalk y :=
  (sheafOddTensorStalkEquiv (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) y N).symm
    (oddTensorVec (S.presheaf.stalk y) (fun k ↦
      (detStalkEquiv (E k) (hr k) y).symm
        (exteriorPower.ιMulti (S.presheaf.stalk y) (r k) (bE k))) N)

lemma exists_equiv_sheafEvenDetGen {S : Scheme.{0}} (E : ℕ → FiniteLocallyFreeSheaf S) (r : ℕ → ℕ)
    (hr : ∀ k x, (E k).rank x = r k) (N : ℕ) (y : S)
    (bE : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk y) ((E k).obj.presheaf.stalk y)) :
    ∃ e : (sheafEvenTensor (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) N).obj.presheaf.stalk y
        ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y,
      e (sheafEvenDetGen E r hr N y bE) = 1 := by
  let V := S.presheaf.stalk y
  let eDet (k : ℕ) : (FiniteLocallyFreeSheaf.det (E k)).obj.presheaf.stalk y ≃ₗ[V] V :=
    (detStalkEquiv (E k) (hr k) y).trans (bE k).exteriorPowerTopEquiv
  refine ⟨(sheafEvenTensorStalkEquiv (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) y N).trans
    (evenTensorRingEquiv eDet N), ?_⟩
  dsimp only [sheafEvenDetGen, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  refine evenTensorRingEquiv_vec eDet _ (fun k ↦ ?_) N
  dsimp only [eDet, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
    Module.Basis.det_self]

lemma exists_equiv_sheafOddDetGen {S : Scheme.{0}} (E : ℕ → FiniteLocallyFreeSheaf S) (r : ℕ → ℕ)
    (hr : ∀ k x, (E k).rank x = r k) (N : ℕ) (y : S)
    (bE : ∀ k, Module.Basis (Fin (r k)) (S.presheaf.stalk y) ((E k).obj.presheaf.stalk y)) :
    ∃ e : (sheafOddTensor (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) N).obj.presheaf.stalk y
        ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y,
      e (sheafOddDetGen E r hr N y bE) = 1 := by
  let V := S.presheaf.stalk y
  let eDet (k : ℕ) : (FiniteLocallyFreeSheaf.det (E k)).obj.presheaf.stalk y ≃ₗ[V] V :=
    (detStalkEquiv (E k) (hr k) y).trans (bE k).exteriorPowerTopEquiv
  refine ⟨(sheafOddTensorStalkEquiv (fun k ↦ FiniteLocallyFreeSheaf.det (E k)) y N).trans
    (oddTensorRingEquiv eDet N), ?_⟩
  dsimp only [sheafOddDetGen, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply]
  refine oddTensorRingEquiv_vec eDet _ (fun k ↦ ?_) N
  dsimp only [eDet, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
    Module.Basis.det_self]

/-! ### 4. Reduction of `ord = 0` to Local Basis Generators -/

lemma ord_zero_from_gen_ratio {S : Scheme.{0}} [IsLocallyNoetherian S] [IsIntegral S]
    [IsNormalScheme S] (P Q : InvertibleSheaf S)
    (Ψ : P.obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField]
      Q.obj.presheaf.stalk (genericPoint S))
    (y : CodimensionOnePoint S)
    (eP : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (P.obj.presheaf.stalk (y : S)))
    (eQ : Module.Basis (Fin 1) (S.presheaf.stalk (y : S)) (Q.obj.presheaf.stalk (y : S)))
    {gP : P.obj.presheaf.stalk (y : S)} {gQ : Q.obj.presheaf.stalk (y : S)}
    (trivP : P.obj.presheaf.stalk (y : S) ≃ₗ[S.presheaf.stalk (y : S)] S.presheaf.stalk (y : S))
    (trivQ : Q.obj.presheaf.stalk (y : S) ≃ₗ[S.presheaf.stalk (y : S)] S.presheaf.stalk (y : S))
    (hgP : trivP gP = 1) (hgQ : trivQ gQ = 1)
    {c₀ : S.functionField} (hc₀_ne : c₀ ≠ 0)
    (hΨ : Ψ (stalkToGeneric P.obj (y : S) gP) = c₀ • stalkToGeneric Q.obj (y : S) gQ)
    (hord0 : haveI : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
        IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
      Ring.ordFrac (S.presheaf.stalk (y : S)) c₀ = 1) :
    ∃ c : S.functionField, c ≠ 0 ∧
      Ψ (stalkToGeneric P.obj (y : S) (eP 0)) = c • stalkToGeneric Q.obj (y : S) (eQ 0) ∧
      S.ord c (y : S) = 0 := by
  have : IsDiscreteValuationRing (S.presheaf.stalk (y : S)) :=
    IsNormalScheme.isDiscreteValuationRing_stalk (y : S) y.2
  have : Ring.KrullDimLE 1 (S.presheaf.stalk (y : S)) := krullDimLE_of_coheight_le y.2.le
  obtain ⟨bP, hbP⟩ := exists_basis_fin1_eq_of_equiv trivP hgP
  obtain ⟨bQ, hbQ⟩ := exists_basis_fin1_eq_of_equiv trivQ hgQ
  obtain ⟨uP, huP⟩ := basis_fin1_unit_ratio eP bP
  obtain ⟨uQ, huQ⟩ := basis_fin1_unit_ratio bQ eQ
  rw [hbP] at huP; rw [hbQ] at huQ
  let V := S.presheaf.stalk (y : S)
  let K := S.functionField
  have huP_ne : algebraMap V K (uP : V) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr uP.ne_zero
  have huQ_ne : algebraMap V K (uQ : V) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr uQ.ne_zero
  let c : K := algebraMap V K (uP : V) * c₀ * algebraMap V K (uQ : V)
  have hc_ne : c ≠ 0 := mul_ne_zero (mul_ne_zero huP_ne hc₀_ne) huQ_ne
  refine ⟨c, hc_ne, ?_, ord_eq_zero_of_ordFrac_eq_one y hc_ne ?_⟩
  · have hP_smul : stalkToGeneric P.obj (y : S) (eP 0) =
        algebraMap V K (uP : V) • stalkToGeneric P.obj (y : S) gP := by
      let : Module V (P.obj.presheaf.stalk (genericPoint S)) :=
        Module.compHom _ (algebraMap V K)
      rw [huP, (stalkToGeneric P.obj (y : S)).map_smul]; rfl
    have hQ_smul : stalkToGeneric Q.obj (y : S) gQ =
        algebraMap V K (uQ : V) • stalkToGeneric Q.obj (y : S) (eQ 0) := by
      let : Module V (Q.obj.presheaf.stalk (genericPoint S)) :=
        Module.compHom _ (algebraMap V K)
      rw [huQ, (stalkToGeneric Q.obj (y : S)).map_smul]; rfl
    rw [hP_smul, _root_.map_smul, hΨ, hQ_smul, smul_smul, smul_smul]
  · rw [show c = algebraMap V K (uP : V) * c₀ * algebraMap V K (uQ : V) from rfl,
      map_mul, map_mul, TauCeti.Ring.isUnit_iff_ordFrac_one.mp uP.isUnit,
      TauCeti.Ring.isUnit_iff_ordFrac_one.mp uQ.isUnit, hord0, one_mul, mul_one]

/-- Generator in `(A ⊗ B)_y` from stalk generators `gA, gB`. -/
def tensor2Gen {S : Scheme.{0}} (A B : InvertibleSheaf S) (y : S)
    (gA : A.obj.presheaf.stalk y) (gB : B.obj.presheaf.stalk y) :
    (A ⊗ B).obj.presheaf.stalk y :=
  (tensorStalkEquiv A.obj B.obj y).symm (gA ⊗ₜ[S.presheaf.stalk y] gB)

/-- Stalk trivialization of `(A ⊗ B)_y` from trivializations of `A_y` and `B_y`. -/
def tensor2Triv {S : Scheme.{0}} {A B : InvertibleSheaf S} {y : S}
    (tA : A.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tB : B.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y) :
    (A ⊗ B).obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y :=
  (tensorStalkEquiv A.obj B.obj y).trans <|
    (TensorProduct.congr tA tB).trans (TensorProduct.rid _ _)

lemma tensor2Triv_gen {S : Scheme.{0}} {A B : InvertibleSheaf S} {y : S}
    {gA : A.obj.presheaf.stalk y} {gB : B.obj.presheaf.stalk y}
    (tA : A.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tB : B.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (hA : tA gA = 1) (hB : tB gB = 1) :
    tensor2Triv tA tB (tensor2Gen A B y gA gB) = 1 := by
  dsimp only [tensor2Triv, tensor2Gen, LinearEquiv.trans_apply]
  rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul, hA, hB,
    TensorProduct.rid_tmul, one_smul]

lemma tensor2Gen_stalkToGeneric {S : Scheme.{0}} [IsIntegral S]
    (A B : InvertibleSheaf S) (y : S)
    (gA : A.obj.presheaf.stalk y) (gB : B.obj.presheaf.stalk y) :
    tensorStalkEquiv A.obj B.obj (genericPoint S) (stalkToGeneric (A ⊗ B).obj y (tensor2Gen A B y gA gB)) =
      stalkToGeneric A.obj y gA ⊗ₜ[S.functionField] stalkToGeneric B.obj y gB :=
  tensorStalkEquivMonoidal_stalkToGeneric A.obj B.obj y gA gB

/-- Generator in `((A ⊗ B) ⊗ C)_y` from stalk generators `gA, gB, gC`. -/
def tensor3Gen {S : Scheme.{0}} (A B C : InvertibleSheaf S) (y : S)
    (gA : A.obj.presheaf.stalk y) (gB : B.obj.presheaf.stalk y) (gC : C.obj.presheaf.stalk y) :
    ((A ⊗ B) ⊗ C).obj.presheaf.stalk y :=
  tensor2Gen (A ⊗ B) C y (tensor2Gen A B y gA gB) gC

/-- Stalk trivialization of `((A ⊗ B) ⊗ C)_y`. -/
def tensor3Triv {S : Scheme.{0}} {A B C : InvertibleSheaf S} {y : S}
    (tA : A.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tB : B.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tC : C.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y) :
    ((A ⊗ B) ⊗ C).obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y :=
  tensor2Triv (tensor2Triv tA tB) tC

lemma tensor3Triv_gen {S : Scheme.{0}} {A B C : InvertibleSheaf S} {y : S}
    {gA : A.obj.presheaf.stalk y} {gB : B.obj.presheaf.stalk y} {gC : C.obj.presheaf.stalk y}
    (tA : A.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tB : B.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (tC : C.obj.presheaf.stalk y ≃ₗ[S.presheaf.stalk y] S.presheaf.stalk y)
    (hA : tA gA = 1) (hB : tB gB = 1) (hC : tC gC = 1) :
    tensor3Triv tA tB tC (tensor3Gen A B C y gA gB gC) = 1 :=
  tensor2Triv_gen (tensor2Triv tA tB) tC (tensor2Triv_gen tA tB hA hB) hC

lemma tensor3Gen_stalkToGeneric {S : Scheme.{0}} [IsIntegral S]
    (A B C : InvertibleSheaf S) (y : S)
    {M₁ M₂ M₃ : Type} [AddCommGroup M₁] [Module S.functionField M₁]
    [AddCommGroup M₂] [Module S.functionField M₂] [AddCommGroup M₃] [Module S.functionField M₃]
    (eA : A.obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField] M₁)
    (eB : B.obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField] M₂)
    (eC : C.obj.presheaf.stalk (genericPoint S) ≃ₗ[S.functionField] M₃)
    (gA : A.obj.presheaf.stalk y) (gB : B.obj.presheaf.stalk y) (gC : C.obj.presheaf.stalk y) :
    ((tensorStalkEquiv (A ⊗ B).obj C.obj (genericPoint S)).trans
      (TensorProduct.congr ((tensorStalkEquiv A.obj B.obj (genericPoint S)).trans
        (TensorProduct.congr eA eB)) eC))
      (stalkToGeneric ((A ⊗ B) ⊗ C).obj y (tensor3Gen A B C y gA gB gC)) =
      (eA (stalkToGeneric A.obj y gA) ⊗ₜ[S.functionField] eB (stalkToGeneric B.obj y gB)) ⊗ₜ[S.functionField]
        eC (stalkToGeneric C.obj y gC) := by
  dsimp only [tensor3Gen, LinearEquiv.trans_apply]
  rw [tensor2Gen_stalkToGeneric, TensorProduct.congr_tmul, LinearEquiv.trans_apply,
    tensor2Gen_stalkToGeneric, TensorProduct.congr_tmul]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
