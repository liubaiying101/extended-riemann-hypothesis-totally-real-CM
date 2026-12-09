module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper13
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper13b
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section VmatAndDet2

def charModuleBasisR (R : Type) [CommRing R] (a b : ℤ) :
    Module.Basis PUnit.{1} R (RationalGL2.charModule R a b) :=
  Module.Basis.singleton PUnit.{1} R

lemma charModuleBasisR_apply (R : Type) [CommRing R] (a b : ℤ) (u : PUnit.{1}) :
    charModuleBasisR R a b u = ((1 : R) : ↥(RationalGL2.charModule R a b)) :=
  Module.Basis.singleton_apply PUnit.{1} R u

abbrev Vmat : RationalGL2.BMod ℤ :=
  RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ))
    (RationalGL2.charModule ℤ 1 0)

abbrev VmatDual : RationalGL2.BMod ℤ :=
  RationalGL2.tensorB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ))
    (RationalGL2.charModule ℤ (-1) 0)

def bVmat : Module.Basis (Fin 2) ℤ Vmat :=
  (tensorBBasis (bStdDualBMod ℤ) (charModuleBasisR ℤ 1 0)).reindex (Equiv.prodPUnit (Fin 2))

def bVmatDual : Module.Basis (Fin 2) ℤ VmatDual :=
  (tensorBBasis (bStdBMod ℤ) (charModuleBasisR ℤ (-1) 0)).reindex (Equiv.prodPUnit (Fin 2))

lemma bVmat_apply (a : Fin 2) :
    bVmat a = ((bStdDual a : ↥((RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ))) ⊗ₜ[ℤ]
      ((1 : ℤ) : ↥(RationalGL2.charModule ℤ 1 0)) : Vmat) := by
  rw [bVmat, Module.Basis.reindex_apply, Equiv.prodPUnit_symm_apply, tensorBBasis_apply]
  change (bStdDualBMod ℤ) a ⊗ₜ[ℤ] (charModuleBasisR ℤ 1 0) PUnit.unit = _
  rw [charModuleBasisR_apply]
  rfl

lemma bVmatDual_apply (a : Fin 2) :
    bVmatDual a = ((bStd a : ↥((RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ))) ⊗ₜ[ℤ]
      ((1 : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 0)) : VmatDual) := by
  rw [bVmatDual, Module.Basis.reindex_apply, Equiv.prodPUnit_symm_apply, tensorBBasis_apply]
  change (bStdBMod ℤ) a ⊗ₜ[ℤ] (charModuleBasisR ℤ (-1) 0) PUnit.unit = _
  rw [charModuleBasisR_apply]
  rfl

def cVmatR (R : Type) [CommRing R] (a b : Fin 2) : RationalGL2.OB R :=
  (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R a b)) *
    (RationalGL2.weightChar R 1 0 : RationalGL2.OB R)

abbrev cVmat (a b : Fin 2) : RationalGL2.OB ℤ := cVmatR ℤ a b

def cVmatDualR (R : Type) [CommRing R] (a b : Fin 2) : RationalGL2.OB R :=
  RationalGL2.borelEntry R b a * (RationalGL2.weightChar R (-1) 0 : RationalGL2.OB R)

abbrev cVmatDual (a b : Fin 2) : RationalGL2.OB ℤ := cVmatDualR ℤ a b

lemma coactB_Vmat (a : Fin 2) :
    coactB Vmat (bVmat a) = ∑ b : Fin 2, bTmul (bVmat b) (cVmat a b) := by
  rw [bVmat_apply]
  have h := coactB_tensorB_tmul_sum_single (M := (RationalGL2.resB ℤ).obj (RationalGL2.stdDualObj ℤ))
    (N := RationalGL2.charModule ℤ 1 0)
    (bStdDual a) Finset.univ (fun b : Fin 2 ↦ (bStdDual b : _))
    (fun b : Fin 2 ↦ (RationalGL2.gl2ToB ℤ).hom (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ a b)))
    ((1 : ℤ) : ↥(RationalGL2.charModule ℤ 1 0)) ((1 : ℤ) : ↥(RationalGL2.charModule ℤ 1 0))
    (RationalGL2.weightChar ℤ 1 0 : RationalGL2.OB ℤ)
    (coactB_resB_stdDual a) (coactB_charModule 1 0 1)
  refine h.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [bVmat_apply]; rfl

lemma coactB_VmatDual (a : Fin 2) :
    coactB VmatDual (bVmatDual a) = ∑ b : Fin 2, bTmul (bVmatDual b) (cVmatDual a b) := by
  rw [bVmatDual_apply]
  have h := coactB_tensorB_tmul_sum_single (M := (RationalGL2.resB ℤ).obj (RationalGL2.stdObj ℤ))
    (N := RationalGL2.charModule ℤ (-1) 0)
    (bStd a) Finset.univ (fun b : Fin 2 ↦ (bStd b : _))
    (fun b : Fin 2 ↦ RationalGL2.borelEntry ℤ b a)
    ((1 : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 0)) ((1 : ℤ) : ↥(RationalGL2.charModule ℤ (-1) 0))
    (RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ)
    (coactB_resB_std a) (coactB_charModule (-1) 0 1)
  refine h.trans (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [bVmatDual_apply]; rfl

lemma weightChar_mulR (R : Type) [CommRing R] (a₁ b₁ a₂ b₂ : ℤ) :
    (RationalGL2.weightChar R a₁ b₁ : RationalGL2.OB R) *
      (RationalGL2.weightChar R a₂ b₂ : RationalGL2.OB R) =
    (RationalGL2.weightChar R (a₁ + a₂) (b₁ + b₂) : RationalGL2.OB R) := by
  rw [← GroupLike.val_mul, ← RationalGL2.weightChar_add]

lemma weightChar_mul (a₁ b₁ a₂ b₂ : ℤ) :
    (RationalGL2.weightChar ℤ a₁ b₁ : RationalGL2.OB ℤ) *
      (RationalGL2.weightChar ℤ a₂ b₂ : RationalGL2.OB ℤ) =
    (RationalGL2.weightChar ℤ (a₁ + a₂) (b₁ + b₂) : RationalGL2.OB ℤ) :=
  weightChar_mulR ℤ a₁ b₁ a₂ b₂

lemma weightChar_zeroR (R : Type) [CommRing R] :
    (RationalGL2.weightChar R 0 0 : RationalGL2.OB R) = 1 := by
  have h : RationalGL2.weightChar R 0 0 = 1 := by simp [RationalGL2.weightChar]
  rw [h]; exact GroupLike.val_one

lemma cVmatDual_mul_cVmat (a p b q : Fin 2) :
    cVmatDual a p * cVmat b q = cAd (a, b) (p, q) := by
  dsimp only [cVmatDual, cVmatDualR, cVmat, cVmatR, cAd, cAdR]
  calc RationalGL2.borelEntry ℤ p a * (RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ) *
        ((RationalGL2.gl2ToB ℤ).hom (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ b q)) *
          (RationalGL2.weightChar ℤ 1 0 : RationalGL2.OB ℤ))
      = RationalGL2.borelEntry ℤ p a *
        (RationalGL2.gl2ToB ℤ).hom (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ b q)) *
        ((RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ) *
          (RationalGL2.weightChar ℤ 1 0 : RationalGL2.OB ℤ)) := by ring
    _ = _ := by
        rw [weightChar_mul]
        have h0 : (RationalGL2.weightChar ℤ (-1 + 1) (0 + 0) : RationalGL2.OB ℤ) = 1 := by
          norm_num; exact weightChar_zeroR ℤ
        rw [h0, mul_one]

lemma weightChar_one_zero_eqR (R : Type) [CommRing R] :
    (RationalGL2.weightChar R 1 0 : RationalGL2.OB R) = RationalGL2.borelEntry R 0 0 := by
  have h : RationalGL2.weightChar R 1 0 = RationalGL2.borelDiagGroupLike R 0 := by
    simp [RationalGL2.weightChar]
  rw [h]; rfl

lemma cVmat_one (q : Fin 2) :
    cVmat 1 q = if q = 1 then (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) else 0 := by
  have h10 : RationalGL2.borelEntry ℤ 1 0 = 0 := RationalGL2.borelEntry_one_zero ℤ
  have hS10 : (RationalGL2.gl2ToB ℤ).hom
      (HopfAlgebra.antipode ℤ (RationalGL2.matEntry ℤ 1 0)) = 0 := by
    rw [antipode_matEntry_eq]
    have ha : (Matrix.of fun r s ↦ RationalGL2.borelEntry ℤ r s).adjugate 1 0 = 0 := by
      simp [Matrix.adjugate_fin_two, h10]
    rw [ha, mul_zero]
  fin_cases q
  · simp [cVmat, cVmatR, hS10]
  · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, cVmat, cVmatR]
    have h01 := cAd_zero_one (0, 1)
    simp only [↓reduceIte, cAd, cAdR] at h01
    rw [weightChar_one_zero_eqR ℤ, mul_comm, h01]

lemma borelEntry_det_eqR (R : Type) [CommRing R] :
    RationalGL2.borelEntry R 0 0 * RationalGL2.borelEntry R 1 1 -
      RationalGL2.borelEntry R 1 0 * RationalGL2.borelEntry R 0 1 =
      (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) := by
  rw [RationalGL2.borelEntry_one_zero, zero_mul, sub_zero]
  change (RationalGL2.borelDiagGroupLike R 0 : RationalGL2.OB R) *
    (RationalGL2.borelDiagGroupLike R 1 : RationalGL2.OB R) = _
  rw [← GroupLike.val_mul]
  congr 1; simp [RationalGL2.weightChar]

lemma borelEntry_det_eq :
    RationalGL2.borelEntry ℤ 0 0 * RationalGL2.borelEntry ℤ 1 1 -
      RationalGL2.borelEntry ℤ 1 0 * RationalGL2.borelEntry ℤ 0 1 =
      (RationalGL2.weightChar ℤ 1 1 : RationalGL2.OB ℤ) :=
  borelEntry_det_eqR ℤ

lemma cVmatDual_wedge (a b : Fin 2) :
    cVmatDual a 0 * cVmatDual b 1 - cVmatDual a 1 * cVmatDual b 0 =
      (if a = 0 ∧ b = 1 then (1 : ℤ) else if a = 1 ∧ b = 0 then (-1 : ℤ) else 0) •
        (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
  have hdet : (RationalGL2.borelEntry ℤ 0 0 * RationalGL2.borelEntry ℤ 1 1 -
      RationalGL2.borelEntry ℤ 1 0 * RationalGL2.borelEntry ℤ 0 1) *
      ((RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ) *
        (RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ)) =
      (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
    rw [borelEntry_det_eq, weightChar_mul, weightChar_mul]
    congr 2
  fin_cases a <;> fin_cases b
  · simp [cVmatDual, cVmatDualR]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, and_self, ↓reduceIte, one_zsmul,
      cVmatDual, cVmatDualR]
    calc _ = (RationalGL2.borelEntry ℤ 0 0 * RationalGL2.borelEntry ℤ 1 1 -
          RationalGL2.borelEntry ℤ 1 0 * RationalGL2.borelEntry ℤ 0 1) *
          ((RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ) *
            (RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ)) := by ring
      _ = _ := hdet
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte,
      neg_smul, one_zsmul, cVmatDual, cVmatDualR]
    calc _ = -((RationalGL2.borelEntry ℤ 0 0 * RationalGL2.borelEntry ℤ 1 1 -
          RationalGL2.borelEntry ℤ 1 0 * RationalGL2.borelEntry ℤ 0 1) *
          ((RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ) *
            (RationalGL2.weightChar ℤ (-1) 0 : RationalGL2.OB ℤ))) := by ring
      _ = _ := congrArg Neg.neg hdet
  · simp [cVmatDual, cVmatDualR]; ring

lemma det2_tensor_expand {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (m₁ m₂ : Fin 2 → Fin 2 → A) (b : Fin 2 → Fin 2 → B)
    (s₁ s₂ : Fin 2 → B) (w : B) (hw : b 0 0 * b 1 1 - b 1 0 * b 0 1 = w) :
    (∑ p₁ : Fin 2, ∑ q₁ : Fin 2, m₁ p₁ q₁ ⊗ₜ[R] (b p₁ 0 * s₁ q₁)) *
      (∑ p₂ : Fin 2, ∑ q₂ : Fin 2, m₂ p₂ q₂ ⊗ₜ[R] (b p₂ 1 * s₂ q₂)) -
    (∑ p₁ : Fin 2, ∑ q₁ : Fin 2, m₁ p₁ q₁ ⊗ₜ[R] (b p₁ 1 * s₁ q₁)) *
      (∑ p₂ : Fin 2, ∑ q₂ : Fin 2, m₂ p₂ q₂ ⊗ₜ[R] (b p₂ 0 * s₂ q₂)) =
    ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
      (m₁ 0 q₁ * m₂ 1 q₂ - m₁ 1 q₁ * m₂ 0 q₂) ⊗ₜ[R] (w * s₁ q₁ * s₂ q₂) := by
  have h1 : ∀ (a₀ a₁ : Fin 2),
      (∑ p₁ : Fin 2, ∑ q₁ : Fin 2, m₁ p₁ q₁ ⊗ₜ[R] (b p₁ a₀ * s₁ q₁)) *
        (∑ p₂ : Fin 2, ∑ q₂ : Fin 2, m₂ p₂ q₂ ⊗ₜ[R] (b p₂ a₁ * s₂ q₂)) =
      ∑ q₁ : Fin 2, ∑ q₂ : Fin 2, ∑ p₁ : Fin 2, ∑ p₂ : Fin 2,
        (m₁ p₁ q₁ * m₂ p₂ q₂) ⊗ₜ[R] (b p₁ a₀ * b p₂ a₁ * (s₁ q₁ * s₂ q₂)) := fun a₀ a₁ ↦ by
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    trans (∑ p₁ : Fin 2, ∑ q₂ : Fin 2, ∑ p₂ : Fin 2,
      (m₁ p₁ q₁ * m₂ p₂ q₂) ⊗ₜ[R] (b p₁ a₀ * b p₂ a₁ * (s₁ q₁ * s₂ q₂)))
    · refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q₂ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      congr 1; ring
    · rw [Finset.sum_comm]
  rw [h1 0 1, h1 1 0, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
  simp only [Fin.sum_univ_two, Fin.isValue]
  have h00 : b 0 0 * b 0 1 * (s₁ q₁ * s₂ q₂) = b 0 1 * b 0 0 * (s₁ q₁ * s₂ q₂) := by ring
  have h11 : b 1 0 * b 1 1 * (s₁ q₁ * s₂ q₂) = b 1 1 * b 1 0 * (s₁ q₁ * s₂ q₂) := by ring
  have h01 : b 0 0 * b 1 1 * (s₁ q₁ * s₂ q₂) - b 0 1 * b 1 0 * (s₁ q₁ * s₂ q₂) =
      w * s₁ q₁ * s₂ q₂ := by linear_combination -(s₁ q₁ * s₂ q₂) * hw.symm
  have h10a : b 1 0 * b 0 1 * (s₁ q₁ * s₂ q₂) = b 0 1 * b 1 0 * (s₁ q₁ * s₂ q₂) := by ring
  have h10b : b 1 1 * b 0 0 * (s₁ q₁ * s₂ q₂) = b 0 0 * b 1 1 * (s₁ q₁ * s₂ q₂) := by ring
  rw [TensorProduct.sub_tmul, ← h01, TensorProduct.tmul_sub, TensorProduct.tmul_sub,
    h00, h11, h10a, h10b]
  abel

lemma coactB_det2_of_isAdMatR (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r))
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) (RationalGL2.rPolyRing R₀ r B₀)}
    (h₁ : IsAdMat R R₀ r B₀ M₁) (h₂ : IsAdMat R R₀ r B₀ M₂) (b₁ b₂ : Fin 2) :
    coactB (RationalGL2.rPolyBMod R R₀ r B₀) (M₁ 0 b₁ * M₂ 1 b₂ - M₁ 1 b₁ * M₂ 0 b₂) =
      ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        bTmul (M := RationalGL2.rPolyBMod R R₀ r B₀)
          (M₁ 0 q₁ * M₂ 1 q₂ - M₁ 1 q₁ * M₂ 0 q₂)
          ((RationalGL2.weightChar R (-1) 1 : RationalGL2.OB R) *
            cVmatR R b₁ q₁ * cVmatR R b₂ q₂) := by
  rw [coactB, ← rPolyCoactAlgHom_apply, map_sub, map_mul, map_mul,
    h₁ 0 b₁, h₂ 1 b₂, h₁ 1 b₁, h₂ 0 b₂]
  have hdet := det2_tensor_expand (R := R) (fun i j ↦ M₁ i j) (fun i j ↦ M₂ i j)
    (fun i j ↦ RationalGL2.borelEntry R i j)
    (fun q ↦ (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b₁ q)))
    (fun q ↦ (RationalGL2.gl2ToB R).hom (HopfAlgebra.antipode R (RationalGL2.matEntry R b₂ q)))
    (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) (borelEntry_det_eqR R)
  refine hdet.trans (Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_)
  congr 1
  have hwt : (RationalGL2.weightChar R 1 1 : RationalGL2.OB R) =
      (RationalGL2.weightChar R (-1) 1 : RationalGL2.OB R) *
        (RationalGL2.weightChar R 1 0 : RationalGL2.OB R) *
        (RationalGL2.weightChar R 1 0 : RationalGL2.OB R) := by
    rw [weightChar_mulR, weightChar_mulR]; congr 2
  dsimp only [cVmatR]
  rw [hwt]; ring

lemma coactB_det2_of_isAdMat (sh : MatrixShape)
    {M₁ M₂ : Matrix (Fin 2) (Fin 2) (RPoly sh)}
    (h₁ : IsAdMat ℤ (R0Ring sh) sh.r sh.B0 M₁)
    (h₂ : IsAdMat ℤ (R0Ring sh) sh.r sh.B0 M₂) (b₁ b₂ : Fin 2) :
    coactB (RPolyBMod sh) ((M₁ 0 b₁ * M₂ 1 b₂ - M₁ 1 b₁ * M₂ 0 b₂ : RPoly sh) : ↥(RPolyBMod sh)) =
      ∑ q₁ : Fin 2, ∑ q₂ : Fin 2,
        bTmul (M := RPolyBMod sh)
          ((M₁ 0 q₁ * M₂ 1 q₂ - M₁ 1 q₁ * M₂ 0 q₂ : RPoly sh) : ↥(RPolyBMod sh))
          ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) * cVmat b₁ q₁ * cVmat b₂ q₂) :=
  coactB_det2_of_isAdMatR ℤ (R0Ring sh) sh.r sh.B0 h₁ h₂ b₁ b₂

end VmatAndDet2

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
