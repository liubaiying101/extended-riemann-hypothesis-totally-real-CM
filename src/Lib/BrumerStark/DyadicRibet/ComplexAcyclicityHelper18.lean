module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper17
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper17b
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import TauCeti.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BRCRPolyBChainPart1

lemma fBR_single_apply (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) (a : Fin 2) :
    fBR sh v (Pi.single σ (1 : RPoly sh)) a = fBRMatEntry sh v σ a 1 := by
  have h := fTildeBR_comp_jBR sh v
  have h1 := LinearMap.congr_fun h (Pi.single σ (1 : RPoly sh))
  have h2 := congrFun h1 a
  rw [← h2]
  have harg : (LinearMap.pi fun τ ↦ (jBR sh).comp (LinearMap.proj τ)) (Pi.single σ (1 : RPoly sh)) =
      Pi.single σ (Pi.single 1 (1 : RPoly sh)) := by
    ext τ r
    simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, jBR,
      LinearMap.single_apply, Pi.single_apply]
    by_cases hτ : τ = σ
    · subst hτ; simp [Pi.single_apply]
    · simp [hτ]
  change fTildeBR sh v ((LinearMap.pi fun τ ↦ (jBR sh).comp (LinearMap.proj τ)) (Pi.single σ 1)) a = _
  rw [harg]
  exact fTildeBR_single_apply sh v σ a 1

lemma coactB_fBRMat_col1 (sh : MatrixShape) (v : Fin sh.s) (σ : Fin (sh.m v)) (a : Fin 2) :
    coactB (RPolyBMod sh) ((fBRMatEntry sh v σ a 1 : RPoly sh) : ↥(RPolyBMod sh)) =
      ∑ p : Fin 2, bTmul (M := RPolyBMod sh)
        ((fBRMatEntry sh v σ p 1 : RPoly sh) : ↥(RPolyBMod sh))
        (cVmatDual a p * (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ)) := by
  rw [coactB_fBRMatEntry]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single (1 : Fin 2)]
  · rw [← cVmatDual_mul_cVmat, cVmat_one]; simp
  · intro q _ hq
    rw [← cVmatDual_mul_cVmat, cVmat_one]
    simp only [hq, ↓reduceIte, mul_zero]
    exact bTmul_zero_right (M := RPolyBMod sh) _
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma coactB_det2_col1 (sh : MatrixShape) (v : Fin sh.s) (σ₁ σ₂ : Fin (sh.m v)) :
    coactB (RPolyBMod sh) ((fBRDet2Entry sh v σ₁ σ₂ 1 1 : RPoly sh) : ↥(RPolyBMod sh)) =
      bTmul (M := RPolyBMod sh) ((fBRDet2Entry sh v σ₁ σ₂ 1 1 : RPoly sh) : ↥(RPolyBMod sh))
        (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) := by
  rw [coactB_fBRDet2Entry, Finset.sum_eq_single (1 : Fin 2)]
  · rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp only [cVmat_one, ↓reduceIte]
      congr 1
      change (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
          (RationalGL2.weightChar ℤ 1 (-1) : RationalGL2.OB ℤ) *
          (RationalGL2.weightChar ℤ 1 (-1) : RationalGL2.OB ℤ) =
        (RationalGL2.weightChar ℤ 1 (-1) : RationalGL2.OB ℤ)
      rw [weightChar_mul, weightChar_mul]; congr 2
    · intro q₂ _ hq₂
      simp only [cVmat_one, hq₂, ↓reduceIte, mul_zero]
      exact bTmul_zero_right (M := RPolyBMod sh) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q₁ _ hq₁
    exact Finset.sum_eq_zero fun q₂ _ ↦ by
      simp only [cVmat_one, hq₁, ↓reduceIte, mul_zero, zero_mul]
      exact bTmul_zero_right (M := RPolyBMod sh) _
  · intro h; exact (h (Finset.mem_univ _)).elim

abbrev brCMBase (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) : RationalGL2.BMod ℤ :=
  piBMod ℤ (fun _ : Set.powersetCard (Fin (sh.m v)) k ↦
    RationalGL2.charModule ℤ (k : ℤ) (-(k : ℤ)))

def brCMEquiv (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    RPolyTensor sh (brCMBase sh v k) ≃ₗ[RPoly sh] ⋀[RPoly sh]^k (Fin (sh.m v) → RPoly sh) :=
  rPolyTensorBasisEquiv sh (brCMBase sh v k)
    (piBModCharBasis (k : ℤ) (-(k : ℤ)))
    ((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower k)

lemma brC_hd1 (sh : MatrixShape) (v : Fin sh.s) :
    IsBEquivRPoly sh
      (RationalGL2.tensorB ℤ (brCMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
      (RationalGL2.trivialB ℤ)
      ((barBREquiv sh (fun k ↦ ModuleCat.of (RPoly sh) (⋀[RPoly sh]^k (Fin (sh.m v) → RPoly sh)))
        (brCMBase sh v) (brCMEquiv sh v) 0).symm.toLinearMap.comp
        ((exteriorPower.map 2 (fBR sh v)).comp
          ((brCMEquiv sh v 2).toLinearMap.comp
            (rPolyTensorCharEquiv sh (brCMBase sh v 2) (-1) 1).toLinearMap))) := by
  let bM := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) 2)
    ((2 : ℕ) : ℤ) (-((2 : ℕ) : ℤ))
  let bIn := (tensorBBasis bM (charModuleBasisR ℤ (-1) 1)).reindex (Equiv.prodPUnit _)
  have hbIn : ∀ U : Set.powersetCard (Fin (sh.m v)) 2,
      bIn U = (bM U ⊗ₜ[ℤ] charModuleBasisR ℤ (-1) 1 PUnit.unit :
        RationalGL2.tensorB ℤ (brCMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1)) := fun U ↦ by
    rw [Module.Basis.reindex_apply, Equiv.prodPUnit_symm_apply, tensorBBasis_apply]
  let F := (barBREquiv sh (fun k ↦ ModuleCat.of (RPoly sh) (⋀[RPoly sh]^k (Fin (sh.m v) → RPoly sh)))
      (brCMBase sh v) (brCMEquiv sh v) 0).symm.toLinearMap.comp
      ((exteriorPower.map 2 (fBR sh v)).comp
        ((brCMEquiv sh v 2).toLinearMap.comp
          (rPolyTensorCharEquiv sh (brCMBase sh v 2) (-1) 1).toLinearMap))
  have hF_val : ∀ U : Set.powersetCard (Fin (sh.m v)) 2,
      F (rPolyTensorTmul 1 (bIn U)) =
        rPolyTensorTmul
          (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
            (Set.powersetCard.ofFinEmbEquiv.symm U 1) 1 1)
          (trivialBBasis PUnit.unit) := by
    intro U
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn U, rPolyTensorCharEquiv_tmul, brCMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    have hmap : exteriorPower.map 2 (fBR sh v)
        (((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower 2) U) =
        fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
            (Set.powersetCard.ofFinEmbEquiv.symm U 1) 1 1 •
          ext2Fin2Basis (RPoly sh) PUnit.unit := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      let eTop := (Pi.basisFun (RPoly sh) (Fin 2)).exteriorPowerTopEquiv
      apply eTop.injective
      rw [map_smul, ext2Fin2Basis_apply, Module.Basis.exteriorPowerTopEquiv_apply_ιMulti,
        Module.Basis.exteriorPowerTopEquiv_apply_ιMulti, Pi.basisFun_det_apply,
        Pi.basisFun_det_apply, Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Function.comp_apply, Pi.basisFun_apply,
        Set.powersetCard.ofFinEmbEquiv_symm_apply, fBR_single_apply, Pi.single_apply,
        Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, sub_zero, smul_eq_mul,
        fBRDet2Entry]
    rw [hmap, map_smul, barBREquiv, rPolyTensorBasisEquiv_symm_basis, rPolyTensor_smul_tmul, mul_one]
  refine isBEquivRPoly_of_basis bIn F fun U ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (brCMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
      (bIn U) =
      bTmul (M := RationalGL2.tensorB ℤ (brCMBase sh v 2) (RationalGL2.charModule ℤ (-1) 1))
        (bIn U)
        ((RationalGL2.weightChar ℤ 2 (-2) : RationalGL2.OB ℤ) *
          (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)) := by
    rw [hbIn U]
    have hch1 : coactB (RationalGL2.charModule ℤ (-1) 1) (charModuleBasisR ℤ (-1) 1 PUnit.unit) =
        bTmul (charModuleBasisR ℤ (-1) 1 PUnit.unit)
          (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
      rw [charModuleBasisR_apply]; exact coactB_charModule (-1) 1 1
    exact coactB_tensorB_tmul_single (M := brCMBase sh v 2) (N := RationalGL2.charModule ℤ (-1) 1)
      (bM U) (bM U) _ (charModuleBasisR ℤ (-1) 1 PUnit.unit)
      (charModuleBasisR ℤ (-1) 1 PUnit.unit) _
      (coactB_piBModCharBasis (2 : ℤ) (-2 : ℤ) U) hch1
  rw [coactB_rPolyTensorTmul_one_single (bIn U) (bIn U) _ hcoIn,
    mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val U]
  have htriv1 : coactB (RationalGL2.trivialB ℤ) (trivialBBasis PUnit.unit) =
      bTmul (trivialBBasis PUnit.unit) (1 : RationalGL2.OB ℤ) := by
    rw [trivialBBasis_apply]; exact coactB_trivialB_oneR ℤ
  have hR := coactB_rPolyTensorTmul_single (sh := sh) (M := RationalGL2.trivialB ℤ)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
      (Set.powersetCard.ofFinEmbEquiv.symm U 1) 1 1)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U 0)
      (Set.powersetCard.ofFinEmbEquiv.symm U 1) 1 1)
    (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ)
    (trivialBBasis PUnit.unit) (trivialBBasis PUnit.unit)
    (1 : RationalGL2.OB ℤ)
    (coactB_det2_col1 sh v _ _) htriv1
  rw [hR, mul_one]
  congr 1
  rw [weightChar_mul]
  change (RationalGL2.weightChar ℤ (2 + -1) (-2 + 1) : RationalGL2.OB ℤ) =
    (RationalGL2.weightChar ℤ 1 (-1) : RationalGL2.OB ℤ)
  congr 2

lemma brC_hact_zero (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ (barBRStepB 0) (brCMBase sh v (k + 1))) (brCMBase sh v k)
      ((brCMEquiv sh v k).symm.toLinearMap.comp
        ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 0 k)).comp
          ((TensorProduct.congr (barBRStepEquiv sh 0) (brCMEquiv sh v (k + 1))).toLinearMap.comp
            (rPolyTensorTensorEquiv sh (barBRStepB 0) (brCMBase sh v (k + 1))).toLinearMap))) := by
  let b1 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) (k + 1))
    ((k + 1 : ℕ) : ℤ) (-((k + 1 : ℕ) : ℤ))
  let b0 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) k) (k : ℤ) (-(k : ℤ))
  let bIn : Module.Basis (Fin 2 × Set.powersetCard (Fin (sh.m v)) (k + 1)) ℤ
      (RationalGL2.tensorB ℤ (barBRStepB 0) (brCMBase sh v (k + 1))) :=
    tensorBBasis bVmatDual b1
  have hbIn : ∀ (a : Fin 2) (U : Set.powersetCard (Fin (sh.m v)) (k + 1)),
      bIn (a, U) = (bVmatDual a ⊗ₜ[ℤ] b1 U :
        RationalGL2.tensorB ℤ VmatDual (brCMBase sh v (k + 1))) := fun a U ↦
    tensorBBasis_apply bVmatDual b1 (a, U)
  let F := (brCMEquiv sh v k).symm.toLinearMap.comp
    ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 0 k)).comp
      ((TensorProduct.congr (barBRStepEquiv sh 0) (brCMEquiv sh v (k + 1))).toLinearMap.comp
        (rPolyTensorTensorEquiv sh (barBRStepB 0) (brCMBase sh v (k + 1))).toLinearMap))
  have hF_val : ∀ (a : Fin 2) (U : Set.powersetCard (Fin (sh.m v)) (k + 1)),
      F (rPolyTensorTmul 1 (bIn (a, U))) =
        ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
          rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a 1)
            (b0 (eraseCard U i)) := by
    intro a U
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn a U]
    change (brCMEquiv sh v k).symm
      (TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 0 k)
        (TensorProduct.congr (barBRStepEquiv sh 0) (brCMEquiv sh v (k + 1))
          (rPolyTensorTensorEquiv sh VmatDual (brCMBase sh v (k + 1))
            (rPolyTensorTmul 1 (bVmatDual a ⊗ₜ[ℤ] b1 U))))) = _
    have hstep0 : barBRStepEquiv sh 0 (rPolyTensorTmul 1 (bVmatDual a)) =
        ext1DualFin2Basis (RPoly sh) a := by
      change rPolyTensorBasisEquiv sh VmatDual bVmatDual (ext1DualFin2Basis (RPoly sh))
        (rPolyTensorTmul 1 (bVmatDual a)) = _
      rw [rPolyTensorBasisEquiv_tmul, one_smul]
    have hbr1 : brCMEquiv sh v (k + 1) (rPolyTensorTmul 1 (b1 U)) =
        ((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower (k + 1)) U := by
      rw [brCMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul, TensorProduct.lift.tmul,
      hstep0, hbr1]
    change (brCMEquiv sh v k).symm.toLinearMap
      (TauCeti.koszulDifferential ((fBR sh v).dualMap
        (exteriorPower.oneEquiv (RPoly sh) _ (ext1DualFin2Basis (RPoly sh) a))) k
        (((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower (k + 1)) U)) = _
    rw [ext1DualFin2Basis_oneEquiv, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      TauCeti.koszulDifferential_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev : (fBR sh v).dualMap (bFin2Dual (RPoly sh) a)
        (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i)) =
        fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a 1 := by
      have hb : bFin2Dual (RPoly sh) a
          (fBR sh v (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i))) =
          fBR sh v (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i)) a := by
        simp [bFin2Dual]
      exact hb.trans (by simpa [Pi.basisFun_apply] using fBR_single_apply sh v _ a)
    have hvec : exteriorPower.ιMulti (RPoly sh) k
        (i.removeNth (Pi.basisFun (RPoly sh) (Fin (sh.m v)) ∘
          Set.powersetCard.ofFinEmbEquiv.symm U)) =
        ((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower k) (eraseCard U i) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      congr 1; funext j
      simp only [Fin.removeNth, Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
        orderEmbOfFin_eraseCard]
    change (brCMEquiv sh v k).symm _ = _
    simp only [Function.comp_apply]
    rw [hev, hvec, map_smul, brCMEquiv, rPolyTensorBasisEquiv_symm_basis, mul_smul,
      rPolyTensor_smul_tmul, mul_one, ← Int.cast_smul_eq_zsmul (RPoly sh)]
    simp [b0]
  refine isBEquivRPoly_of_basis bIn F fun ⟨a, U⟩ ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (barBRStepB 0) (brCMBase sh v (k + 1))) (bIn (a, U)) =
      ∑ p : Fin 2, bTmul (M := RationalGL2.tensorB ℤ (barBRStepB 0) (brCMBase sh v (k + 1)))
        (bIn (p, U))
        (cVmatDual a p *
          (RationalGL2.weightChar ℤ ((k + 1 : ℕ) : ℤ) (-((k + 1 : ℕ) : ℤ)) : RationalGL2.OB ℤ)) := by
    rw [hbIn a U]
    have h := coactB_tensorB_tmul_sum_single (M := VmatDual) (N := brCMBase sh v (k + 1))
      (bVmatDual a) Finset.univ bVmatDual (cVmatDual a) (b1 U) (b1 U) _
      (coactB_VmatDual a) (coactB_piBModCharBasis _ _ U)
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [← hbIn p U]
  rw [coactB_rPolyTensorTmul_one (bIn (a, U)) Finset.univ _ _ hcoIn, map_sum]
  have hstep : ∀ p : Fin 2,
      mapCoactB (toIntLinearMapOfRPoly F)
        (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh)
          (RationalGL2.tensorB ℤ (barBRStepB 0) (brCMBase sh v (k + 1))))
          (rPolyTensorTmul 1 (bIn (p, U))).val
          (cVmatDual a p *
            (RationalGL2.weightChar ℤ ((k + 1 : ℕ) : ℤ) (-((k + 1 : ℕ) : ℤ)) : RationalGL2.OB ℤ))) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
        bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brCMBase sh v k))
          (rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p 1)
            (b0 (eraseCard U i))).val
          (cVmatDual a p *
            (RationalGL2.weightChar ℤ ((k + 1 : ℕ) : ℤ) (-((k + 1 : ℕ) : ℤ)) : RationalGL2.OB ℤ)) :=
    fun p ↦ by
      rw [mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val p U, rPolyTensor_sum_val, bTmul_sum_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
        ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, bTmul_zsmul_left]
  simp_rw [hstep]
  rw [Finset.sum_comm, hF_val a U, rPolyTensor_sum_val, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
    ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, map_zsmul]
  congr 1
  have hR := coactB_rPolyTensorTmul_sum_single (sh := sh) (M := brCMBase sh v k)
    (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a 1)
    Finset.univ
    (fun p : Fin 2 ↦ fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p 1)
    (fun p : Fin 2 ↦ cVmatDual a p * (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ))
    (b0 (eraseCard U i)) (b0 (eraseCard U i))
    (RationalGL2.weightChar ℤ (k : ℤ) (-(k : ℤ)) : RationalGL2.OB ℤ)
    (coactB_fBRMat_col1 sh v _ a) (coactB_piBModCharBasis _ _ _)
  rw [hR]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  rw [mul_assoc, weightChar_twist_mul]

end BRCRPolyBChainPart1

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
