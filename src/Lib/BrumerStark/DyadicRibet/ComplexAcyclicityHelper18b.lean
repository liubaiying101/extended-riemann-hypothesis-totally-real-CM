module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16c
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper17b
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper18
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BRCRPolyBChainPart2

lemma brC_hact_one (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ (barBRStepB 1) (brCMBase sh v (k + 2))) (brCMBase sh v k)
      ((brCMEquiv sh v k).symm.toLinearMap.comp
        ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 1 k)).comp
          ((TensorProduct.congr (barBRStepEquiv sh 1) (brCMEquiv sh v (k + 2))).toLinearMap.comp
            (rPolyTensorTensorEquiv sh (barBRStepB 1) (brCMBase sh v (k + 2))).toLinearMap))) := by
  let b2 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) (k + 2))
    ((k + 2 : ℕ) : ℤ) (-((k + 2 : ℕ) : ℤ))
  let b0 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) k) (k : ℤ) (-(k : ℤ))
  let bIn : Module.Basis (Set.powersetCard (Fin (sh.m v)) (k + 2)) ℤ
      (RationalGL2.tensorB ℤ (barBRStepB 1) (brCMBase sh v (k + 2))) :=
    (tensorBBasis (charModuleBasisR ℤ (-1) 1) b2).reindex (Equiv.punitProd _)
  have hbIn : ∀ U : Set.powersetCard (Fin (sh.m v)) (k + 2),
      bIn U = (charModuleBasisR ℤ (-1) 1 PUnit.unit ⊗ₜ[ℤ] b2 U :
        RationalGL2.tensorB ℤ (RationalGL2.charModule ℤ (-1) 1) (brCMBase sh v (k + 2))) := fun U ↦ by
    rw [Module.Basis.reindex_apply, Equiv.punitProd_symm_apply, tensorBBasis_apply]
  let F := (brCMEquiv sh v k).symm.toLinearMap.comp
    ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 1 k)).comp
      ((TensorProduct.congr (barBRStepEquiv sh 1) (brCMEquiv sh v (k + 2))).toLinearMap.comp
        (rPolyTensorTensorEquiv sh (barBRStepB 1) (brCMBase sh v (k + 2))).toLinearMap))
  have hF_val : ∀ U : Set.powersetCard (Fin (sh.m v)) (k + 2),
      F (rPolyTensorTmul 1 (bIn U)) =
        ∑ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          ((-1 : ℤ) ^ (p.1.1.val + p.1.2.val)) •
            rPolyTensorTmul
              (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U p.1.1)
                (Set.powersetCard.ofFinEmbEquiv.symm U p.1.2) 1 1)
              (b0 (eraseCard2 U p.1.1 p.1.2 p.2)) := by
    intro U
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn U]
    change (brCMEquiv sh v k).symm
      (TensorProduct.lift (Lib.General.Algebra.Determinantal.extAct (fBR sh v) 1 k)
        (TensorProduct.congr (barBRStepEquiv sh 1) (brCMEquiv sh v (k + 2))
          (rPolyTensorTensorEquiv sh (RationalGL2.charModule ℤ (-1) 1) (brCMBase sh v (k + 2))
            (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit ⊗ₜ[ℤ] b2 U))))) = _
    have hstep1 : barBRStepEquiv sh 1 (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit)) =
        ext2DualFin2Basis (RPoly sh) PUnit.unit := by
      change rPolyTensorBasisEquiv sh (RationalGL2.charModule ℤ (-1) 1)
        (charModuleBasisR ℤ (-1) 1) (ext2DualFin2Basis (RPoly sh))
        (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit)) = _
      rw [rPolyTensorBasisEquiv_tmul, one_smul]
    have hbr2 : brCMEquiv sh v (k + 2) (rPolyTensorTmul 1 (b2 U)) =
        ((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower (k + 2)) U := by
      rw [brCMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul, TensorProduct.lift.tmul,
      hstep1, hbr2]
    change (brCMEquiv sh v k).symm.toLinearMap
      (Lib.General.Algebra.Determinantal.contractLeft2 (R := RPoly sh)
        (F := Fin (sh.m v) → RPoly sh) k
        (exteriorPower.map 2 (fBR sh v).dualMap (ext2DualFin2Basis (RPoly sh) PUnit.unit))
        (((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower (k + 2)) U)) = _
    rw [ext2DualFin2Basis_apply, exteriorPower.map_apply_ιMulti_two,
      Lib.General.Algebra.Determinantal.contractLeft2_ιMulti,
      LinearMap.comp_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      doubleKoszul_ιMulti, map_sum]
    refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
    have hev : ∀ (r : Fin 2) (i : Fin (k + 2)),
        (fBR sh v).dualMap (bFin2Dual (RPoly sh) r)
          (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i)) =
          fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) r 1 := fun r i ↦ by
      have hb : bFin2Dual (RPoly sh) r
          (fBR sh v (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i))) =
          fBR sh v (Pi.basisFun (RPoly sh) (Fin (sh.m v)) (Set.powersetCard.ofFinEmbEquiv.symm U i)) r := by
        simp [bFin2Dual]
      exact hb.trans (by simpa [Pi.basisFun_apply] using fBR_single_apply sh v _ r)
    have hvec : exteriorPower.ιMulti (RPoly sh) k
        ((Pi.basisFun (RPoly sh) (Fin (sh.m v)) ∘ Set.powersetCard.ofFinEmbEquiv.symm U) ∘
          erase2Emb a b hab) =
        ((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower k) (eraseCard2 U a b hab) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      congr 1; funext x
      simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
        orderEmbOfFin_eraseCard2]
    change (brCMEquiv sh v k).symm _ = _
    rw [hvec]
    simp only [Function.comp_apply]
    rw [hev 0 a, hev 1 b, hev 1 a, hev 0 b, map_smul, brCMEquiv,
      rPolyTensorBasisEquiv_symm_basis, mul_smul, rPolyTensor_smul_tmul, mul_one,
      ← Int.cast_smul_eq_zsmul (RPoly sh)]
    simp [fBRDet2Entry, b0]
  refine isBEquivRPoly_of_basis bIn F fun U ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (barBRStepB 1) (brCMBase sh v (k + 2))) (bIn U) =
      bTmul (M := RationalGL2.tensorB ℤ (barBRStepB 1) (brCMBase sh v (k + 2)))
        (bIn U)
        ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
          (RationalGL2.weightChar ℤ ((k + 2 : ℕ) : ℤ) (-((k + 2 : ℕ) : ℤ)) : RationalGL2.OB ℤ)) := by
    rw [hbIn U]
    have hch1 : coactB (RationalGL2.charModule ℤ (-1) 1) (charModuleBasisR ℤ (-1) 1 PUnit.unit) =
        bTmul (charModuleBasisR ℤ (-1) 1 PUnit.unit)
          (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
      rw [charModuleBasisR_apply]; exact coactB_charModule (-1) 1 1
    exact coactB_tensorB_tmul_single (M := RationalGL2.charModule ℤ (-1) 1)
      (N := brCMBase sh v (k + 2))
      (charModuleBasisR ℤ (-1) 1 PUnit.unit) (charModuleBasisR ℤ (-1) 1 PUnit.unit)
      _ (b2 U) (b2 U) _ hch1 (coactB_piBModCharBasis _ _ U)
  rw [coactB_rPolyTensorTmul_one_single (bIn U) (bIn U) _ hcoIn,
    mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val U, rPolyTensor_sum_val, bTmul_sum_left, map_sum]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
  rw [show ((((-1 : ℤ) ^ (a.val + b.val)) • rPolyTensorTmul _ _).val) =
    ((-1 : ℤ) ^ (a.val + b.val)) • (rPolyTensorTmul _ _).val from rfl, bTmul_zsmul_left, map_zsmul]
  congr 1
  have hR := coactB_rPolyTensorTmul_single (sh := sh) (M := brCMBase sh v k)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U a)
      (Set.powersetCard.ofFinEmbEquiv.symm U b) 1 1)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U a)
      (Set.powersetCard.ofFinEmbEquiv.symm U b) 1 1)
    (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ)
    (b0 (eraseCard2 U a b hab)) (b0 (eraseCard2 U a b hab))
    (RationalGL2.weightChar ℤ (k : ℤ) (-(k : ℤ)) : RationalGL2.OB ℤ)
    (coactB_det2_col1 sh v _ _) (coactB_piBModCharBasis _ _ _)
  rw [hR, weightChar_twist_mul, weightChar_mul]
  congr 1
  have h1 : (-1 : ℤ) + ((k + 2 : ℕ) : ℤ) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (1 : ℤ) + -((k + 2 : ℕ) : ℤ) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2]

def brCRPolyBChain (sh : MatrixShape) (v : Fin sh.s) : RPolyBChain sh :=
  mkBarBRRPolyBChain sh
    (fun k ↦ ModuleCat.of (RPoly sh) (⋀[RPoly sh]^k (Fin (sh.m v) → RPoly sh)))
    (Lib.General.Algebra.Determinantal.extAct (fBR sh v))
    (exteriorPower.map 2 (fBR sh v))
    (Lib.General.Algebra.Determinantal.barBRDiff_comp (fBR sh v))
    (brCMBase sh v) (brCMEquiv sh v) (brC_hd1 sh v)
    (fun c k ↦ by fin_cases c; exact brC_hact_zero sh v k; exact brC_hact_one sh v k)

def brRPolyBChainMap (sh : MatrixShape) (v : Fin sh.s) :
    RPolyBChainMap (brCRPolyBChain sh v) (brDRPolyBChain sh v) :=
  mkBarBRRPolyBChainMap sh
    (fun k ↦ (exteriorPower.map k (LinearMap.pi fun i ↦ (jBR sh).comp (LinearMap.proj i))).codRestrict
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) k)
      (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct (RPoly sh)
        (Fin (sh.m v)) (Fin 2 → RPoly sh) (jBR sh) k))
    (brFactorMap sh v) rfl (fun _ _ _ ↦ rfl) fun k ↦ by
      let bC := piBModCharBasis (ι := Set.powersetCard (Fin (sh.m v)) k) (k : ℤ) (-(k : ℤ))
      let bD := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) k)
        (tensorPowB ℤ Vmat k) (tensorPowBBasis bVmat k)
      let m := (brDMEquiv sh v k).symm.toLinearMap.comp
        (((exteriorPower.map k (LinearMap.pi fun i ↦ (jBR sh).comp (LinearMap.proj i))).codRestrict
          (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
            (Fin 2 → RPoly sh) k)
          (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct (RPoly sh)
            (Fin (sh.m v)) (Fin 2 → RPoly sh) (jBR sh) k)).comp (brCMEquiv sh v k).toLinearMap)
      have hm_val : ∀ U : Set.powersetCard (Fin (sh.m v)) k,
          m (rPolyTensorTmul 1 (bC U)) = rPolyTensorTmul 1 (bD (U, fun _ ↦ 1)) := by
        intro U
        dsimp only [m, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [brCMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
        have hmap : ((exteriorPower.map k (LinearMap.pi fun i ↦ (jBR sh).comp (LinearMap.proj i))).codRestrict
            (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
              (Fin 2 → RPoly sh) k)
            (Lib.General.Algebra.Determinantal.exteriorPower_map_pi_mem_distinct (RPoly sh)
              (Fin (sh.m v)) (Fin 2 → RPoly sh) (jBR sh) k))
            (((Pi.basisFun (RPoly sh) (Fin (sh.m v))).exteriorPower k) U) =
            exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) k (U, fun _ ↦ 1) := by
          apply Subtype.ext
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
            exteriorPowerDistinctBasis_apply]
          change exteriorPower.map k (LinearMap.pi fun i ↦ (jBR sh).comp (LinearMap.proj i))
            (exteriorPower.ιMulti (RPoly sh) k _) = _
          rw [exteriorPower.map_apply_ιMulti]
          congr 1; funext i; ext τ r
          simp only [Function.comp_apply, LinearMap.pi_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
            jBR, LinearMap.single_apply, Pi.single_apply]
          by_cases hτ : τ = U.1.orderEmbOfFin U.2 i
          · subst hτ; simp [Pi.single_apply]
          · simp [hτ]
        rw [hmap, brDMEquiv, rPolyTensorBasisEquiv_symm_basis]
      refine isBEquivRPoly_of_basis bC m fun U ↦ ?_
      rw [coactB_rPolyTensorTmul_one_single (bC U) (bC U) _ (coactB_piBModCharBasis _ _ U),
        mapCoactB_toIntLinearMapOfRPoly_bTmul, hm_val U]
      rw [coactB_rPolyTensorTmul_one (bD (U, fun _ ↦ 1)) Finset.univ _ _
        (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat k) _)]
      rw [Finset.sum_eq_single (fun _ : Fin k ↦ (1 : Fin 2))]
      · congr 1
        have hpow : ∏ _j : Fin k, cVmat 1 1 =
            (RationalGL2.weightChar ℤ (k : ℤ) (-(k : ℤ)) : RationalGL2.OB ℤ) := by
          simp only [cVmat_one, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          have hpow_nat : ∀ n : ℕ, (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) ^ n =
              (RationalGL2.weightChar ℤ (n : ℤ) (-(n : ℤ)) : RationalGL2.OB ℤ) := by
            intro n
            induction n with
            | zero => simp [weightChar_zeroR]
            | succ n ih => rw [pow_succ', ih, weightChar_twist_mul]
          exact hpow_nat k
        exact hpow.symm
      · intro h _ hne
        have hex : ∃ j : Fin k, h j ≠ 1 := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        obtain ⟨j, hj⟩ := hex
        have h0 : ∏ i : Fin k, cVmat 1 (h i) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cVmat_one, hj])
        rw [h0, bTmul_zero_right]
      · intro h; exact (h (Finset.mem_univ _)).elim

end BRCRPolyBChainPart2

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
