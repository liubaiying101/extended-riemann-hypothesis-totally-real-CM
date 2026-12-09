module

public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Algebra.Determinantal.BuchsbaumRimDistinct
public import Lib.General.Algebra.Determinantal.GradedKoszulUCT
public import Lib.General.Algebra.Determinantal.Main
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper3
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Algebraic Construction of the Complexes `C• ⟶ D•` over `R_poly`

Constructs the Type-I/II Koszul factor `koszulFactorC ⟶ koszulFactorD`, the Type-L bar-expanded
Buchsbaum–Rim factors `brFactorC v ⟶ brFactorD v` (`m_v ≥ 2`) from
`Lib.General.Algebra.Determinantal.Main` (`koszulComplexSeq`, `barBRComplex`,
`barBRDistinctSubcomplex`, `barBRComplexToDistinct`), and their total tensor product
`complexC sh ⟶ complexD sh` over `R_poly`, with `H₀(C•) = R_poly / J'` and `H₀(D•) = R_poly / J`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet

section TensorComplex

variable (R : Type) [CommRing R]

/-- Objects of the total tensor product of two `ℕ`-indexed chain complexes over `R`. -/
def tensorChainObj (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) : ModuleCat.{0} R :=
  ModuleCat.of R (∀ p : Fin (n + 1), P.X p.1 ⊗[R] Q.X (n - p.1))

/-- Differentials of the total tensor product `P ⊗_R Q` (`d_P ⊗ id + (-1)^p id ⊗ d_Q`). -/
def tensorChainDiff (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    tensorChainObj R P Q (n + 1) ⟶ tensorChainObj R P Q n :=
  ModuleCat.ofHom <| LinearMap.pi fun p : Fin (n + 1) ↦
    let term1 : (P.X (p.1 + 1) ⊗[R] Q.X (n - p.1)) →ₗ[R] (P.X p.1 ⊗[R] Q.X (n - p.1)) :=
      TensorProduct.map (P.d (p.1 + 1) p.1).hom LinearMap.id
    let pSucc : Fin (n + 2) := ⟨p.1 + 1, by omega⟩
    let eq1 : n + 1 - pSucc.1 = n - p.1 := by dsimp [pSucc]; omega
    let cast1 : P.X pSucc.1 ⊗[R] Q.X (n + 1 - pSucc.1) →ₗ[R] P.X (p.1 + 1) ⊗[R] Q.X (n - p.1) :=
      TensorProduct.map LinearMap.id (eq1 ▸ LinearMap.id)
    let pCast : Fin (n + 2) := ⟨p.1, by omega⟩
    let eq2 : n + 1 - pCast.1 = (n - p.1) + 1 := by dsimp [pCast]; omega
    let cast2 : P.X pCast.1 ⊗[R] Q.X (n + 1 - pCast.1) →ₗ[R]
        P.X p.1 ⊗[R] Q.X ((n - p.1) + 1) :=
      TensorProduct.map LinearMap.id (eq2 ▸ LinearMap.id)
    let term2 : (P.X p.1 ⊗[R] Q.X ((n - p.1) + 1)) →ₗ[R] (P.X p.1 ⊗[R] Q.X (n - p.1)) :=
      ((-1 : R) ^ p.1) • TensorProduct.map LinearMap.id (Q.d ((n - p.1) + 1) (n - p.1)).hom
    (term1.comp cast1).comp (LinearMap.proj pSucc) +
      (term2.comp cast2).comp (LinearMap.proj pCast)

theorem tensorChainDiff_comp (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) :
    tensorChainDiff R P Q (n + 1) ≫ tensorChainDiff R P Q n = 0 :=
  ComplexConstructionHelper.tensorChainDiff_comp R P Q n

/-- Total tensor product `P ⊗_R Q` and functoriality on chain maps. -/
def tensorChainComplex (P Q : ChainComplex (ModuleCat.{0} R) ℕ) : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (tensorChainObj R P Q) (tensorChainDiff R P Q) (tensorChainDiff_comp R P Q)
theorem tensorChainMap_comm {P₁ P₂ Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ} (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) (n : ℕ) :
    let m : ∀ k, tensorChainObj R P₁ Q₁ k ⟶ tensorChainObj R P₂ Q₂ k := fun k ↦
      ModuleCat.ofHom <| LinearMap.pi fun p : Fin (k + 1) ↦
        (TensorProduct.map (f.f p.1).hom (g.f (k - p.1)).hom).comp (LinearMap.proj p)
    tensorChainDiff R P₁ Q₁ n ≫ m n = m (n + 1) ≫ tensorChainDiff R P₂ Q₂ n :=
  ComplexConstructionHelper.tensorChainMap_comm R f g n
def tensorChainComplexMap {P₁ P₂ Q₁ Q₂ : ChainComplex (ModuleCat.{0} R) ℕ} (f : P₁ ⟶ P₂) (g : Q₁ ⟶ Q₂) :
    tensorChainComplex R P₁ Q₁ ⟶ tensorChainComplex R P₂ Q₂ :=
  ChainComplex.ofHom
    (fun k ↦ ModuleCat.ofHom <| LinearMap.pi fun p : Fin (k + 1) ↦
      (TensorProduct.map (f.f p.1).hom (g.f (k - p.1)).hom).comp (LinearMap.proj p))
    (fun n ↦ by simpa [tensorChainComplex] using (tensorChainMap_comm R f g n).symm)
def unitChainComplex : ChainComplex (ModuleCat.{0} R) ℕ :=
  ChainComplex.of (fun | 0 => ModuleCat.of R R | _ + 1 => ModuleCat.of R PUnit) (fun _ ↦ 0) (fun _ ↦ by simp)

end TensorComplex

section Factors

variable (sh : MatrixShape)

/-- Type-I/II Koszul complex `R(f) = K(L₁, ..., L_{k+s}; R_poly)` (`BS2` L741). -/
abbrev koszulFactorC : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.koszulComplexSeq (LForm sh)

/-- Extended Type-I/II linear map `f̃ : (Fin (k+s) → M₂(R_poly)) → R_poly` (`BS2` L741). -/
def fTildeKoszul :
    (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) →ₗ[RPoly sh] RPoly sh where
  toFun v := ∑ u : Fin (sh.k + sh.s), ∑ a : Fin 2, ∑ b : Fin 2,
    v u (a, b) * relMatForm sh u a b
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_add, mul_assoc]

/-- Distinct-index Koszul objects `⋀^q_{dist} (Fin (k+s) → M₂(R_poly))` (`BS2` L741). -/
abbrev koszulFactorDObj (q : ℕ) : ModuleCat.{0} (RPoly sh) :=
  ModuleCat.of (RPoly sh)
    (Lib.General.Algebra.Determinantal.exteriorPowerDistinct
      (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) q)

/-- Distinct-index Koszul differentials for `R(f̃)'`. -/
def koszulFactorDDiff (q : ℕ) : koszulFactorDObj sh (q + 1) ⟶ koszulFactorDObj sh q :=
  ModuleCat.ofHom <|
    (TauCeti.koszulDifferential (fTildeKoszul sh) q).restrict
      (fun _ hx ↦ Lib.General.Algebra.Determinantal.contractLeft1_mem_distinct
        (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (fTildeKoszul sh) q hx)

theorem koszulFactorDDiff_comp (q : ℕ) :
    koszulFactorDDiff sh (q + 1) ≫ koszulFactorDDiff sh q = 0 :=
  ComplexConstructionHelper.koszulFactorDDiff_comp sh q

/-- Distinct-index Koszul subcomplex `R(f̃)'` (`BS2` L741). -/
def koszulFactorD : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  ChainComplex.of (koszulFactorDObj sh) (koszulFactorDDiff sh) (koszulFactorDDiff_comp sh)

/-- Embedding `R_poly → M₂(R_poly)` into the `(0, 1)` entry. -/
def jKoszul : RPoly sh →ₗ[RPoly sh] (Fin 2 × Fin 2 → RPoly sh) :=
  LinearMap.single (R := RPoly sh) (φ := fun _ : Fin 2 × Fin 2 ↦ RPoly sh) (0, 1)

theorem koszulFactorMap_comm (q : ℕ) :
    let g : (Fin (sh.k + sh.s) → RPoly sh) →ₗ[RPoly sh]
        (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) :=
      LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u)
    let m : ∀ n, (koszulFactorC sh).X n ⟶ (koszulFactorD sh).X n := fun n ↦
      ModuleCat.ofHom <| (exteriorPower.map n g).codRestrict _
        (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct
          (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (jKoszul sh) n)
    (koszulFactorC sh).d (q + 1) q ≫ m q = m (q + 1) ≫ (koszulFactorD sh).d (q + 1) q :=
  ComplexConstructionHelper.koszulFactorMap_comm sh q

/-- Chain map `R(f) ⟶ R(f̃)'` (`BS2` L741). -/
def koszulFactorMap : koszulFactorC sh ⟶ koszulFactorD sh :=
  let g : (Fin (sh.k + sh.s) → RPoly sh) →ₗ[RPoly sh]
      (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) :=
    LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u)
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom <| (exteriorPower.map n g).codRestrict _
      (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct
        (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (jKoszul sh) n))
    (fun q ↦ (koszulFactorMap_comm sh q).symm)

/-- Type-L `2 × m_v` map `f_v : R_poly^{m_v} → R_poly²` (`BS2` L743). -/
def fBR (v : Fin sh.s) : (Fin (sh.m v) → RPoly sh) →ₗ[RPoly sh] (Fin 2 → RPoly sh) :=
  Matrix.toLin' (Matrix.of fun (r : Fin 2) (σ : Fin (sh.m v)) ↦
    match r with | 0 => fB sh (sh.colL ⟨v, σ⟩) | 1 => fB' sh ⟨v, σ⟩)

/-- Extended Type-L map `f̃_v : (R_poly²)^{m_v} → R_poly²` (`BS2` L744). -/
def fTildeBR (v : Fin sh.s) :
    (Fin (sh.m v) → (Fin 2 → RPoly sh)) →ₗ[RPoly sh] (Fin 2 → RPoly sh) where
  toFun w r := ∑ σ : Fin (sh.m v),
    match r with
    | 0 => w σ 0 * (fX sh ⟨v, σ⟩ - fD sh (sh.colL ⟨v, σ⟩)) + w σ 1 * fB sh (sh.colL ⟨v, σ⟩)
    | 1 => w σ 0 * fC sh (sh.colL ⟨v, σ⟩) + w σ 1 * fB' sh ⟨v, σ⟩
  map_add' x y := funext fun r ↦ by
    fin_cases r <;> simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib] <;> ring
  map_smul' c x := funext fun r ↦ by
    fin_cases r <;> simp [Finset.mul_sum, mul_add, mul_assoc]

/-- Inclusion `j_BR : R_poly → R_poly²`, `r ↦ (0, r)` (`r • B` in `𝒱`, `BS2` L744, L757). -/
def jBR : RPoly sh →ₗ[RPoly sh] (Fin 2 → RPoly sh) :=
  LinearMap.single (R := RPoly sh) (φ := fun _ : Fin 2 ↦ RPoly sh) 1

theorem fTildeBR_comp_jBR (v : Fin sh.s) :
    (fTildeBR sh v).comp (LinearMap.pi fun σ ↦ (jBR sh).comp (LinearMap.proj σ)) = fBR sh v :=
  ComplexConstructionHelper.fTildeBR_comp_jBR sh v

/-- Type-L bar-expanded Buchsbaum–Rim complex `R(det f_v)`, distinct subcomplex `R(det f̃_v)'`,
and chain map `R(det f_v) ⟶ R(det f̃_v)'` (`BS2` L745–757). -/
abbrev brFactorC (v : Fin sh.s) : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.barBRComplex (fBR sh v)
abbrev brFactorD (v : Fin sh.s) : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.barBRDistinctSubcomplex (fTildeBR sh v)
abbrev brFactorMap (v : Fin sh.s) : brFactorC sh v ⟶ brFactorD sh v :=
  Lib.General.Algebra.Determinantal.barBRComplexToDistinct
    (fTildeBR sh v) (fBR sh v) (jBR sh) (fTildeBR_comp_jBR sh v)

/-- Places `v : Fin sh.s` with `m_v ≥ 2` and folded tensor products (`BS2` L742, L763). -/
def activeBlocks : List (Fin sh.s) := (List.finRange sh.s).filter fun v ↦ decide (2 ≤ sh.m v)
def brTensorListC : List (Fin sh.s) → ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ
  | [] => unitChainComplex (RPoly sh)
  | v :: vs => tensorChainComplex (RPoly sh) (brFactorC sh v) (brTensorListC vs)
def brTensorListD : List (Fin sh.s) → ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ
  | [] => unitChainComplex (RPoly sh)
  | v :: vs => tensorChainComplex (RPoly sh) (brFactorD sh v) (brTensorListD vs)
def brTensorListMap : ∀ l : List (Fin sh.s), brTensorListC sh l ⟶ brTensorListD sh l
  | [] => 𝟙 _
  | v :: vs => tensorChainComplexMap (RPoly sh) (brFactorMap sh v) (brTensorListMap vs)
abbrev brTensorComplexC : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  brTensorListC sh (activeBlocks sh)

/-- Total complexes `C•, D•` and chain map `C• ⟶ D•` over `R_poly` (`BS2` L763). -/
abbrev complexC : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  tensorChainComplex (RPoly sh) (koszulFactorC sh) (brTensorComplexC sh)
abbrev complexD : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  tensorChainComplex (RPoly sh) (koszulFactorD sh) (brTensorListD sh (activeBlocks sh))
abbrev chainMapCD : complexC sh ⟶ complexD sh :=
  tensorChainComplexMap (RPoly sh) (koszulFactorMap sh) (brTensorListMap sh (activeBlocks sh))

private lemma brTensorList_eq_helper (l : List (Fin sh.s)) :
    ComplexConstructionHelper.brTensorListC sh l = brTensorListC sh l ∧
    ComplexConstructionHelper.brTensorListD sh l = brTensorListD sh l ∧
    HEq (ComplexConstructionHelper.brTensorListMap sh l) (brTensorListMap sh l) := by
  induction l with
  | nil => exact ⟨rfl, rfl, HEq.rfl⟩
  | cons v vs ih =>
    rcases ih with ⟨hC, hD, hM⟩
    refine ⟨?_, ?_, ?_⟩
    · change tensorChainComplex (RPoly sh) (brFactorC sh v)
        (ComplexConstructionHelper.brTensorListC sh vs) = _
      rw [hC]; rfl
    · change tensorChainComplex (RPoly sh) (brFactorD sh v)
        (ComplexConstructionHelper.brTensorListD sh vs) = _
      rw [hD]; rfl
    · have hstep : ∀ (C₁ D₁ : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ) (f₁ : C₁ ⟶ D₁),
          C₁ = brTensorListC sh vs → D₁ = brTensorListD sh vs →
          HEq f₁ (brTensorListMap sh vs) →
          HEq (tensorChainComplexMap (RPoly sh) (brFactorMap sh v) f₁)
            (tensorChainComplexMap (RPoly sh) (brFactorMap sh v) (brTensorListMap sh vs)) := by
        intro C₁ D₁ f₁ hC' hD' hM'
        subst hC' hD'
        cases eq_of_heq hM'
        exact HEq.rfl
      exact hstep _ _ _ hC hD hM

/-- `C•` is bounded above (all sufficiently high degrees are subsingleton). -/
theorem complexC_vanish_of_gt :
    ∃ N : ℕ, ∀ q : ℕ, N < q → Subsingleton ((complexC sh).X q) := by
  have hC : ComplexConstructionHelper.complexC sh = complexC sh := by
    change tensorChainComplex (RPoly sh) (koszulFactorC sh)
      (ComplexConstructionHelper.brTensorListC sh (activeBlocks sh)) = _
    rw [(brTensorList_eq_helper sh (activeBlocks sh)).1]
  rw [← hC]
  exact ComplexConstructionHelper.complexC_vanish_of_gt sh

/-- Degree `0` identification `(complexC sh).X 0 ≃ₗ[RPoly sh] RPoly sh` with `im(d₁) = J'`,
matching `(complexD sh).X 0 ≃ₗ[RPoly sh] RPoly sh` with `im(d₁) = J` (`BS2` L764). -/
theorem complexCD_deg0_range :
    ∃ (eC : (complexC sh).X 0 ≃ₗ[RPoly sh] RPoly sh)
      (eD : (complexD sh).X 0 ≃ₗ[RPoly sh] RPoly sh),
      (∀ x, eD (((chainMapCD sh).f 0).hom x) = eC x) ∧
      LinearMap.range (eC.toLinearMap.comp ((complexC sh).d 1 0).hom) = idealJ' sh ∧
      LinearMap.range (eD.toLinearMap.comp ((complexD sh).d 1 0).hom) = idealJ sh := by
  rcases brTensorList_eq_helper sh (activeBlocks sh) with ⟨hC, hD, hM⟩
  have hstep : ∀ (C₁ D₁ : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ) (f₁ : C₁ ⟶ D₁),
      C₁ = brTensorListC sh (activeBlocks sh) → D₁ = brTensorListD sh (activeBlocks sh) →
      HEq f₁ (brTensorListMap sh (activeBlocks sh)) →
      (∃ (eC : (tensorChainComplex (RPoly sh) (koszulFactorC sh) C₁).X 0 ≃ₗ[RPoly sh] RPoly sh)
        (eD : (tensorChainComplex (RPoly sh) (koszulFactorD sh) D₁).X 0 ≃ₗ[RPoly sh] RPoly sh),
        (∀ x, eD (((tensorChainComplexMap (RPoly sh) (koszulFactorMap sh) f₁).f 0).hom x) = eC x) ∧
        LinearMap.range (eC.toLinearMap.comp
          ((tensorChainComplex (RPoly sh) (koszulFactorC sh) C₁).d 1 0).hom) = idealJ' sh ∧
        LinearMap.range (eD.toLinearMap.comp
          ((tensorChainComplex (RPoly sh) (koszulFactorD sh) D₁).d 1 0).hom) = idealJ sh) →
      ∃ (eC : (complexC sh).X 0 ≃ₗ[RPoly sh] RPoly sh)
        (eD : (complexD sh).X 0 ≃ₗ[RPoly sh] RPoly sh),
        (∀ x, eD (((chainMapCD sh).f 0).hom x) = eC x) ∧
        LinearMap.range (eC.toLinearMap.comp ((complexC sh).d 1 0).hom) = idealJ' sh ∧
        LinearMap.range (eD.toLinearMap.comp ((complexD sh).d 1 0).hom) = idealJ sh := by
    intro C₁ D₁ f₁ hC' hD' hM' hres
    subst hC' hD'
    cases eq_of_heq hM'
    exact hres
  exact hstep _ _ _ hC hD hM (ComplexConstructionHelper.complexCD_deg0_range sh)

end Factors

end Lib.BrumerStark.DyadicRibet
