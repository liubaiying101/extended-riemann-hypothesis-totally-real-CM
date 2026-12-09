module

public import Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper1
public import Lib.BrumerStark.DyadicRibet.FormalMatrices
public import Lib.General.Algebra.Determinantal.BuchsbaumRimDistinct
public import Lib.General.Algebra.Determinantal.GradedKoszulUCT
public import Lib.General.Algebra.Determinantal.Main
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import TauCeti.LinearAlgebra.ExteriorPower.Basis
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

/-!
# Helper 2 for `ComplexConstruction`

Defines the Koszul and Buchsbaum–Rim factor complexes and proves `koszulFactorDDiff_comp`,
`koszulFactorMap_comm`, `fTildeBR_comp_jBR`, `complexC_vanish_of_gt`, and `brFactorC_deg0_range`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper

section Factors

variable (sh : MatrixShape)

abbrev koszulFactorC : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.koszulComplexSeq (LForm sh)

def fTildeKoszul :
    (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) →ₗ[RPoly sh] RPoly sh where
  toFun v := ∑ u : Fin (sh.k + sh.s), ∑ a : Fin 2, ∑ b : Fin 2,
    v u (a, b) * relMatForm sh u a b
  map_add' x y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.mul_sum, mul_add, mul_assoc]

abbrev koszulFactorDObj (q : ℕ) : ModuleCat.{0} (RPoly sh) :=
  ModuleCat.of (RPoly sh)
    (Lib.General.Algebra.Determinantal.exteriorPowerDistinct
      (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) q)

def koszulFactorDDiff (q : ℕ) : koszulFactorDObj sh (q + 1) ⟶ koszulFactorDObj sh q :=
  ModuleCat.ofHom <|
    (TauCeti.koszulDifferential (fTildeKoszul sh) q).restrict
      (fun _ hx ↦ Lib.General.Algebra.Determinantal.contractLeft1_mem_distinct
        (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (fTildeKoszul sh) q hx)

theorem koszulFactorDDiff_comp (q : ℕ) :
    koszulFactorDDiff sh (q + 1) ≫ koszulFactorDDiff sh q = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  exact TauCeti.koszulDifferential_koszulDifferential (fTildeKoszul sh) q x.1

def koszulFactorD : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  ChainComplex.of (koszulFactorDObj sh) (koszulFactorDDiff sh) (koszulFactorDDiff_comp sh)

def jKoszul : RPoly sh →ₗ[RPoly sh] (Fin 2 × Fin 2 → RPoly sh) :=
  LinearMap.single (R := RPoly sh) (φ := fun _ : Fin 2 × Fin 2 ↦ RPoly sh) (0, 1)

lemma fTildeKoszul_comp_jKoszul :
    (fTildeKoszul sh).comp
      (LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u)) =
      Fintype.linearCombination (RPoly sh) (LForm sh) := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, fTildeKoszul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.pi_apply, LinearMap.proj_apply, jKoszul, LinearMap.single_apply,
    Fintype.linearCombination_apply, LForm, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [Fin.sum_univ_two, mul_comm]

theorem koszulFactorMap_comm (q : ℕ) :
    let g : (Fin (sh.k + sh.s) → RPoly sh) →ₗ[RPoly sh]
        (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) :=
      LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u)
    let m : ∀ n, (koszulFactorC sh).X n ⟶ (koszulFactorD sh).X n := fun n ↦
      ModuleCat.ofHom <| (exteriorPower.map n g).codRestrict _
        (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct
          (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (jKoszul sh) n)
    (koszulFactorC sh).d (q + 1) q ≫ m q = m (q + 1) ≫ (koszulFactorD sh).d (q + 1) q := by
  intro g m
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  let x' : ⋀[RPoly sh]^(q + 1) (Fin (sh.k + sh.s) → RPoly sh) := x
  have h1 : (((koszulFactorC sh).d (q + 1) q ≫ m q).hom x).1 =
      exteriorPower.map q g
        (TauCeti.koszulDifferential (Fintype.linearCombination (RPoly sh) (LForm sh)) q x') := by
    erw [ModuleCat.hom_comp, LinearMap.comp_apply, TauCeti.koszulComplex_d_apply]
    rfl
  have h2 : ((m (q + 1) ≫ (koszulFactorD sh).d (q + 1) q).hom x).1 =
      TauCeti.koszulDifferential (fTildeKoszul sh) q (exteriorPower.map (q + 1) g x') := by
    rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    simp only [koszulFactorD, ChainComplex.of_d]
    rfl
  rw [h1, h2, ← fTildeKoszul_comp_jKoszul sh]
  exact (TauCeti.koszulDifferential_map (fTildeKoszul sh) g q x').symm

def koszulFactorMap : koszulFactorC sh ⟶ koszulFactorD sh :=
  let g : (Fin (sh.k + sh.s) → RPoly sh) →ₗ[RPoly sh]
      (Fin (sh.k + sh.s) → (Fin 2 × Fin 2 → RPoly sh)) :=
    LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u)
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom <| (exteriorPower.map n g).codRestrict _
      (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct
        (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2 → RPoly sh) (jKoszul sh) n))
    (fun q ↦ (koszulFactorMap_comm sh q).symm)

def fBR (v : Fin sh.s) : (Fin (sh.m v) → RPoly sh) →ₗ[RPoly sh] (Fin 2 → RPoly sh) :=
  Matrix.toLin' (Matrix.of fun (r : Fin 2) (σ : Fin (sh.m v)) ↦
    match r with | 0 => fB sh (sh.colL ⟨v, σ⟩) | 1 => fB' sh ⟨v, σ⟩)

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

def jBR : RPoly sh →ₗ[RPoly sh] (Fin 2 → RPoly sh) :=
  LinearMap.single (R := RPoly sh) (φ := fun _ : Fin 2 ↦ RPoly sh) 1

theorem fTildeBR_comp_jBR (v : Fin sh.s) :
    (fTildeBR sh v).comp (LinearMap.pi fun σ ↦ (jBR sh).comp (LinearMap.proj σ)) = fBR sh v := by
  refine LinearMap.ext fun w ↦ funext fun r ↦ ?_
  fin_cases r <;> simp [fTildeBR, fBR, jBR, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, mul_comm]

abbrev brFactorC (v : Fin sh.s) : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.barBRComplex (fBR sh v)
abbrev brFactorD (v : Fin sh.s) : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  Lib.General.Algebra.Determinantal.barBRDistinctSubcomplex (fTildeBR sh v)
abbrev brFactorMap (v : Fin sh.s) : brFactorC sh v ⟶ brFactorD sh v :=
  Lib.General.Algebra.Determinantal.barBRComplexToDistinct
    (fTildeBR sh v) (fBR sh v) (jBR sh) (fTildeBR_comp_jBR sh v)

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

abbrev complexC : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  tensorChainComplex (RPoly sh) (koszulFactorC sh) (brTensorComplexC sh)
abbrev complexD : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ :=
  tensorChainComplex (RPoly sh) (koszulFactorD sh) (brTensorListD sh (activeBlocks sh))
abbrev chainMapCD : complexC sh ⟶ complexD sh :=
  tensorChainComplexMap (RPoly sh) (koszulFactorMap sh) (brTensorListMap sh (activeBlocks sh))

lemma brTensorListC_vanish_of_gt :
    ∀ l : List (Fin sh.s), ∃ N : ℕ, ∀ q : ℕ, N < q → Subsingleton ((brTensorListC sh l).X q)
  | [] => ⟨0, fun q hq ↦ by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hq
      change Subsingleton PUnit; infer_instance⟩
  | v :: vs => by
      obtain ⟨N, hN⟩ := brTensorListC_vanish_of_gt vs
      refine ⟨sh.m v + N, tensorChainComplex_vanish_of_gt (fun q hq ↦ ?_) hN⟩
      exact Lib.General.Algebra.Determinantal.barBRComplex_X_subsingleton (fBR sh v)
        (le_trans (sh.hm v) hq.le) hq.le

theorem complexC_vanish_of_gt :
    ∃ N : ℕ, ∀ q : ℕ, N < q → Subsingleton ((complexC sh).X q) := by
  obtain ⟨N, hN⟩ := brTensorListC_vanish_of_gt sh (activeBlocks sh)
  refine ⟨sh.k + sh.s + N, tensorChainComplex_vanish_of_gt (fun q hq ↦ ?_) hN⟩
  have hempty : IsEmpty (Set.powersetCard (Fin (sh.k + sh.s)) q) := ⟨fun p ↦ by
    have hle := Finset.card_le_univ p.1; rw [p.2, Fintype.card_fin] at hle; omega⟩
  exact ⟨fun x y ↦ ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q).repr.injective
    (Finsupp.ext fun i ↦ (hempty.false i).elim)⟩

lemma exteriorPowerDistinct_zero_eq_top (R : Type) [CommRing R]
    (ι : Type) [DecidableEq ι] (W : Type) [AddCommGroup W] [Module R W] :
    Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι W 0 = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  refine Submodule.span_induction (p := fun y _ ↦
      y ∈ Lib.General.Algebra.Determinantal.exteriorPowerDistinct R ι W 0)
    ?_ (zero_mem _) (fun _ _ _ _ h₁ h₂ ↦ add_mem h₁ h₂)
    (fun c _ _ h ↦ Submodule.smul_mem _ c h) (exteriorPower.mem_span_ιMulti x)
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨Function.Embedding.ofIsEmpty, Fin.elim0,
    congrArg (exteriorPower.ιMulti R 0) (funext fun p ↦ Fin.elim0 p)⟩

lemma fTildeBR_single (v : Fin sh.s) (σ : Fin (sh.m v)) (w : Fin 2 → RPoly sh) :
    fTildeBR sh v (Pi.single σ w) 0 =
      w 0 * (fX sh ⟨v, σ⟩ - fD sh (sh.colL ⟨v, σ⟩)) + w 1 * fB sh (sh.colL ⟨v, σ⟩) ∧
    fTildeBR sh v (Pi.single σ w) 1 =
      w 0 * fC sh (sh.colL ⟨v, σ⟩) + w 1 * fB' sh ⟨v, σ⟩ := by
  refine ⟨?_, ?_⟩ <;>
  · dsimp only [fTildeBR, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single σ (fun τ _ hτ ↦ by simp [Pi.single_eq_of_ne hτ])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [Pi.single_eq_same]

lemma e2_fTildeBR_ιMulti (v : Fin sh.s) (σ τ : Fin (sh.m v))
    (w₁ w₂ : Fin 2 → RPoly sh) :
    (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
      (exteriorPower.map 2 (fTildeBR sh v)
        (exteriorPower.ιMulti (RPoly sh) 2 ![Pi.single σ w₁, Pi.single τ w₂])) =
      -(w₁ 0 * w₂ 0 * MForm sh v σ τ 1 0 + w₁ 0 * w₂ 1 * MForm sh v σ τ 1 1) +
        (w₁ 1 * w₂ 0 * MForm sh v σ τ 0 0 + w₁ 1 * w₂ 1 * MForm sh v σ τ 0 1) := by
  have hcomp : fTildeBR sh v ∘ ![Pi.single σ w₁, Pi.single τ w₂] =
      ![fTildeBR sh v (Pi.single σ w₁), fTildeBR sh v (Pi.single τ w₂)] :=
    funext fun i ↦ by fin_cases i <;> rfl
  rw [exteriorPower.map_apply_ιMulti, hcomp, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
    Pi.basisFun_det_apply, Matrix.det_fin_two]
  have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
  have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    (fTildeBR_single sh v σ w₁).1, (fTildeBR_single sh v σ w₁).2,
    (fTildeBR_single sh v τ w₂).1, (fTildeBR_single sh v τ w₂).2,
    MForm, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, fRho, Matrix.map_apply,
    RationalGL2.coordMat, RationalGL2.matA, RationalGL2.matB, RationalGL2.matC,
    RationalGL2.matD, fA, fB, fC, fD, fB', smul_eq_mul, h10, h01, ite_true, ite_false]
  ring

lemma brFactorC_deg0_range (v : Fin sh.s) :
    LinearMap.range (((Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv).toLinearMap.comp
      ((brFactorC sh v).d 1 0).hom) = idealJ'v sh v := by
  let e2 := (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
  have hdet (u w : Fin (sh.m v) → RPoly sh) :
      e2 (exteriorPower.map 2 (fBR sh v) (exteriorPower.ιMulti (RPoly sh) 2 ![u, w])) =
        ∑ σ : Fin (sh.m v), ∑ τ : Fin (sh.m v), u σ * w τ * BForm sh v σ τ := by
    have hcomp : fBR sh v ∘ ![u, w] = ![fBR sh v u, fBR sh v w] :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [exteriorPower.map_apply_ιMulti, hcomp, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
      Pi.basisFun_det_apply, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, fBR,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, BForm, Finset.sum_mul, Finset.mul_sum]
    conv_lhs =>
      lhs
      rw [Finset.sum_comm]
    conv_lhs =>
      rhs
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      ring
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    let z : ⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh) :=
      TensorProduct.lid (RPoly sh) (⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh)) (x Fin.elim0)
    have hx : (e2.toLinearMap.comp ((brFactorC sh v).d 1 0).hom) x =
        e2 (exteriorPower.map 2 (fBR sh v) z) := rfl
    rw [hx]
    suffices ∀ y : ⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh),
        e2 (exteriorPower.map 2 (fBR sh v) y) ∈ idealJ'v sh v from this z
    intro y
    induction exteriorPower.mem_span_ιMulti y using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w, rfl⟩ := h
      rw [show w = ![w 0, w 1] from funext fun i ↦ by fin_cases i <;> rfl, hdet]
      refine Ideal.sum_mem _ fun σ _ ↦ Ideal.sum_mem _ fun τ _ ↦ Ideal.mul_mem_left _ _ ?_
      by_cases hστ : σ = τ
      · subst hστ; simp [BForm]
      · exact Ideal.subset_span ⟨σ, τ, hστ, rfl⟩
    | zero => rw [LinearMap.map_zero, LinearEquiv.map_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
    | smul c _ _ hx => rw [map_smul, map_smul]; exact Ideal.mul_mem_left _ c hx
  · rw [idealJ'v, Ideal.span_le]
    rintro _ ⟨σ, τ, _, rfl⟩
    refine ⟨fun _ ↦ (1 : RPoly sh) ⊗ₜ[RPoly sh]
        exteriorPower.ιMulti (RPoly sh) 2 ![Pi.single σ 1, Pi.single τ 1], ?_⟩
    change e2 (exteriorPower.map 2 (fBR sh v)
        (TensorProduct.lid (RPoly sh) (⋀[RPoly sh]^2 (Fin (sh.m v) → RPoly sh))
          ((1 : RPoly sh) ⊗ₜ[RPoly sh] _))) = _
    simp only [TensorProduct.lid_tmul, one_smul, hdet]
    simp [Pi.single_apply]

end Factors

end Lib.BrumerStark.DyadicRibet.ComplexConstructionHelper
