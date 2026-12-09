module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16b
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper17
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section BRDRPolyBChain

lemma brD_hact_zero (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ (barBRStepB 0) (brDMBase sh v (k + 1))) (brDMBase sh v k)
      ((brDMEquiv sh v k).symm.toLinearMap.comp
        ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 0 k)).comp
          ((TensorProduct.congr (barBRStepEquiv sh 0) (brDMEquiv sh v (k + 1))).toLinearMap.comp
            (rPolyTensorTensorEquiv sh (barBRStepB 0) (brDMBase sh v (k + 1))).toLinearMap))) := by
  let b1 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) (k + 1))
    (tensorPowB ℤ Vmat (k + 1)) (tensorPowBBasis bVmat (k + 1))
  let b0 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) k)
    (tensorPowB ℤ Vmat k) (tensorPowBBasis bVmat k)
  let bIn : Module.Basis (Fin 2 × (Set.powersetCard (Fin (sh.m v)) (k + 1) × (Fin (k + 1) → Fin 2)))
      ℤ (RationalGL2.tensorB ℤ (barBRStepB 0) (brDMBase sh v (k + 1))) :=
    tensorBBasis bVmatDual b1
  have hbIn : ∀ (a : Fin 2) (U : Set.powersetCard (Fin (sh.m v)) (k + 1)) (g : Fin (k + 1) → Fin 2),
      bIn (a, U, g) = (bVmatDual a ⊗ₜ[ℤ] b1 (U, g) :
        RationalGL2.tensorB ℤ VmatDual (brDMBase sh v (k + 1))) := fun a U g ↦
    tensorBBasis_apply bVmatDual b1 (a, U, g)
  let F := (brDMEquiv sh v k).symm.toLinearMap.comp
    ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 0 k)).comp
      ((TensorProduct.congr (barBRStepEquiv sh 0) (brDMEquiv sh v (k + 1))).toLinearMap.comp
        (rPolyTensorTensorEquiv sh (barBRStepB 0) (brDMBase sh v (k + 1))).toLinearMap))
  have hF_val : ∀ (a : Fin 2) (U : Set.powersetCard (Fin (sh.m v)) (k + 1)) (g : Fin (k + 1) → Fin 2),
      F (rPolyTensorTmul 1 (bIn (a, U, g))) =
        ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
          rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a (g i))
            (b0 (eraseCard U i, g ∘ i.succAbove)) := by
    intro a U g
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn a U g]
    change (brDMEquiv sh v k).symm
      (TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 0 k)
        (TensorProduct.congr (barBRStepEquiv sh 0) (brDMEquiv sh v (k + 1))
          (rPolyTensorTensorEquiv sh VmatDual (brDMBase sh v (k + 1))
            (rPolyTensorTmul 1 (bVmatDual a ⊗ₜ[ℤ] b1 (U, g)))))) = _
    have hstep0 : barBRStepEquiv sh 0 (rPolyTensorTmul 1 (bVmatDual a)) =
        ext1DualFin2Basis (RPoly sh) a := by
      change rPolyTensorBasisEquiv sh VmatDual bVmatDual (ext1DualFin2Basis (RPoly sh))
        (rPolyTensorTmul 1 (bVmatDual a)) = _
      rw [rPolyTensorBasisEquiv_tmul, one_smul]
    have hbr1 : brDMEquiv sh v (k + 1) (rPolyTensorTmul 1 (b1 (U, g))) =
        exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 1) (U, g) := by
      rw [brDMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul, TensorProduct.lift.tmul,
      hstep0, hbr1]
    have hact : Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 0 k
        (ext1DualFin2Basis (RPoly sh) a)
        (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 1) (U, g)) =
        ∑ i : Fin (k + 1),
          ((-1 : RPoly sh) ^ i.1 *
            fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a (g i)) •
          exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) k
            (eraseCard U i, g ∘ i.succAbove) := by
      apply Subtype.ext
      change TauCeti.koszulDifferential ((fTildeBR sh v).dualMap
          (exteriorPower.oneEquiv (RPoly sh) _ (ext1DualFin2Basis (RPoly sh) a))) k
        (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 1) (U, g)).1 = _
      rw [ext1DualFin2Basis_oneEquiv, exteriorPowerDistinctBasis_apply,
        TauCeti.koszulDifferential_ιMulti, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hev : (fTildeBR sh v).dualMap (bFin2Dual (RPoly sh) a)
          (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh))) =
          fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a (g i) := by
        have hb : bFin2Dual (RPoly sh) a
            (fTildeBR sh v (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh)))) =
            fTildeBR sh v (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh))) a := by
          simp [bFin2Dual]
        exact hb.trans (fTildeBR_single_apply sh v _ a (g i))
      rw [hev, Submodule.coe_smul, exteriorPowerDistinctBasis_apply]
      congr 2; funext j; rw [orderEmbOfFin_eraseCard]; rfl
    change (brDMEquiv sh v k).symm.toLinearMap
      (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 0 k
        (ext1DualFin2Basis (RPoly sh) a) _) = _
    rw [hact, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (brDMEquiv sh v k).symm _ = _
    rw [map_smul, brDMEquiv, rPolyTensorBasisEquiv_symm_basis, mul_smul, rPolyTensor_smul_tmul,
      mul_one, ← Int.cast_smul_eq_zsmul (RPoly sh)]
    simp [b0]
  refine isBEquivRPoly_of_basis bIn F fun ⟨a, U, g⟩ ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (barBRStepB 0) (brDMBase sh v (k + 1))) (bIn (a, U, g)) =
      ∑ ph : Fin 2 × (Fin (k + 1) → Fin 2),
        bTmul (M := RationalGL2.tensorB ℤ (barBRStepB 0) (brDMBase sh v (k + 1)))
          (bIn (ph.1, U, ph.2))
          (cVmatDual a ph.1 * ∏ j : Fin (k + 1), cVmat (g j) (ph.2 j)) := by
    rw [hbIn a U g]
    have h := coactB_tensorB_tmul_sum (M := VmatDual) (N := brDMBase sh v (k + 1))
      (bVmatDual a) (b1 (U, g)) Finset.univ Finset.univ
      bVmatDual (cVmatDual a) (fun h : Fin (k + 1) → Fin 2 ↦ b1 (U, h))
      (fun h : Fin (k + 1) → Fin 2 ↦ ∏ j : Fin (k + 1), cVmat (g j) (h j))
      (coactB_VmatDual a)
      (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat (k + 1)) (U, g))
    refine h.trans ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← hbIn p U h]
  rw [coactB_rPolyTensorTmul_one (bIn (a, U, g)) Finset.univ _ _ hcoIn, map_sum,
    Fintype.sum_prod_type]
  have hstep : ∀ (p : Fin 2) (h : Fin (k + 1) → Fin 2),
      mapCoactB (toIntLinearMapOfRPoly F)
        (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh)
          (RationalGL2.tensorB ℤ (barBRStepB 0) (brDMBase sh v (k + 1))))
          (rPolyTensorTmul 1 (bIn (p, U, h))).val
          (cVmatDual a p * ∏ j : Fin (k + 1), cVmat (g j) (h j))) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
        bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
          (rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p (h i))
            (b0 (eraseCard U i, h ∘ i.succAbove))).val
          (cVmatDual a p * ∏ j : Fin (k + 1), cVmat (g j) (h j)) := fun p h ↦ by
    rw [mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val p U h, rPolyTensor_sum_val, bTmul_sum_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
      ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, bTmul_zsmul_left]
  simp_rw [hstep]
  have hLHS : ∑ p : Fin 2, ∑ h : Fin (k + 1) → Fin 2, ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
        (rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p (h i))
          (b0 (eraseCard U i, h ∘ i.succAbove))).val
        (cVmatDual a p * ∏ j : Fin (k + 1), cVmat (g j) (h j)) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ i.1) •
        ∑ p : Fin 2, ∑ h : Fin (k + 1) → Fin 2,
          bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
            (rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p (h i))
              (b0 (eraseCard U i, h ∘ i.succAbove))).val
            (cVmatDual a p * ∏ j : Fin (k + 1), cVmat (g j) (h j)) := by
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext h; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ (Finset.smul_sum).symm
  rw [hLHS, hF_val a U g, rPolyTensor_sum_val, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
    ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, map_zsmul]
  congr 1
  have hR := coactB_rPolyTensorTmul_sum (sh := sh) (M := brDMBase sh v k)
    (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) a (g i))
    (b0 (eraseCard U i, g ∘ i.succAbove)) Finset.univ Finset.univ
    (fun pq : Fin 2 × Fin 2 ↦ fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) pq.1 pq.2)
    (fun pq : Fin 2 × Fin 2 ↦ cAd (a, g i) pq)
    (fun h' : Fin k → Fin 2 ↦ b0 (eraseCard U i, h'))
    (fun h' : Fin k → Fin 2 ↦ ∏ j : Fin k, cVmat ((g ∘ i.succAbove) j) (h' j))
    (by rw [coactB_fBRMatEntry, Fintype.sum_prod_type])
    (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat k) _)
  rw [hR, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ Fin 2) i).symm _
    (fun qh : Fin 2 × (Fin k → Fin 2) ↦
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
        (rPolyTensorTmul (fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) p qh.1)
          (b0 (eraseCard U i, qh.2))).val
        (cAd (a, g i) (p, qh.1) * ∏ j : Fin k, cVmat ((g ∘ i.succAbove) j) (qh.2 j)))
    fun h ↦ ?_).trans (Fintype.sum_prod_type _)
  have h0 : ((Fin.insertNthEquiv (fun _ ↦ Fin 2) i).symm h).1 = h i := rfl
  have h1 : ((Fin.insertNthEquiv (fun _ ↦ Fin 2) i).symm h).2 = h ∘ i.succAbove := rfl
  rw [h0, h1]
  congr 1
  rw [Fin.prod_univ_succAbove (fun j ↦ cVmat (g j) (h j)) i, ← mul_assoc, cVmatDual_mul_cVmat]
  rfl

lemma brD_hact_one (sh : MatrixShape) (v : Fin sh.s) (k : ℕ) :
    IsBEquivRPoly sh (RationalGL2.tensorB ℤ (barBRStepB 1) (brDMBase sh v (k + 2))) (brDMBase sh v k)
      ((brDMEquiv sh v k).symm.toLinearMap.comp
        ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 1 k)).comp
          ((TensorProduct.congr (barBRStepEquiv sh 1) (brDMEquiv sh v (k + 2))).toLinearMap.comp
            (rPolyTensorTensorEquiv sh (barBRStepB 1) (brDMBase sh v (k + 2))).toLinearMap))) := by
  let b2 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) (k + 2))
    (tensorPowB ℤ Vmat (k + 2)) (tensorPowBBasis bVmat (k + 2))
  let b0 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.m v)) k)
    (tensorPowB ℤ Vmat k) (tensorPowBBasis bVmat k)
  let bIn : Module.Basis (Set.powersetCard (Fin (sh.m v)) (k + 2) × (Fin (k + 2) → Fin 2))
      ℤ (RationalGL2.tensorB ℤ (barBRStepB 1) (brDMBase sh v (k + 2))) :=
    (tensorBBasis (charModuleBasisR ℤ (-1) 1) b2).reindex (Equiv.punitProd _)
  have hbIn : ∀ (U : Set.powersetCard (Fin (sh.m v)) (k + 2)) (g : Fin (k + 2) → Fin 2),
      bIn (U, g) = (charModuleBasisR ℤ (-1) 1 PUnit.unit ⊗ₜ[ℤ] b2 (U, g) :
        RationalGL2.tensorB ℤ (RationalGL2.charModule ℤ (-1) 1) (brDMBase sh v (k + 2))) := fun U g ↦ by
    rw [Module.Basis.reindex_apply, Equiv.punitProd_symm_apply, tensorBBasis_apply]
  let F := (brDMEquiv sh v k).symm.toLinearMap.comp
    ((TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 1 k)).comp
      ((TensorProduct.congr (barBRStepEquiv sh 1) (brDMEquiv sh v (k + 2))).toLinearMap.comp
        (rPolyTensorTensorEquiv sh (barBRStepB 1) (brDMBase sh v (k + 2))).toLinearMap))
  have hF_val : ∀ (U : Set.powersetCard (Fin (sh.m v)) (k + 2)) (g : Fin (k + 2) → Fin 2),
      F (rPolyTensorTmul 1 (bIn (U, g))) =
        ∑ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          ((-1 : ℤ) ^ (p.1.1.val + p.1.2.val)) •
            rPolyTensorTmul
              (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U p.1.1)
                (Set.powersetCard.ofFinEmbEquiv.symm U p.1.2) (g p.1.1) (g p.1.2))
              (b0 (eraseCard2 U p.1.1 p.1.2 p.2, g ∘ erase2Emb p.1.1 p.1.2 p.2)) := by
    intro U g
    dsimp only [F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hbIn U g]
    change (brDMEquiv sh v k).symm
      (TensorProduct.lift (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 1 k)
        (TensorProduct.congr (barBRStepEquiv sh 1) (brDMEquiv sh v (k + 2))
          (rPolyTensorTensorEquiv sh (RationalGL2.charModule ℤ (-1) 1) (brDMBase sh v (k + 2))
            (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit ⊗ₜ[ℤ] b2 (U, g)))))) = _
    have hstep1 : barBRStepEquiv sh 1 (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit)) =
        ext2DualFin2Basis (RPoly sh) PUnit.unit := by
      change rPolyTensorBasisEquiv sh (RationalGL2.charModule ℤ (-1) 1)
        (charModuleBasisR ℤ (-1) 1) (ext2DualFin2Basis (RPoly sh))
        (rPolyTensorTmul 1 (charModuleBasisR ℤ (-1) 1 PUnit.unit)) = _
      rw [rPolyTensorBasisEquiv_tmul, one_smul]
    have hbr2 : brDMEquiv sh v (k + 2) (rPolyTensorTmul 1 (b2 (U, g))) =
        exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 2) (U, g) := by
      rw [brDMEquiv, rPolyTensorBasisEquiv_tmul, one_smul]
    rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul, TensorProduct.lift.tmul,
      hstep1, hbr2]
    have hact : Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 1 k
        (ext2DualFin2Basis (RPoly sh) PUnit.unit)
        (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 2) (U, g)) =
        ∑ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
          ((-1 : RPoly sh) ^ (p.1.1.val + p.1.2.val) *
            fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U p.1.1)
              (Set.powersetCard.ofFinEmbEquiv.symm U p.1.2) (g p.1.1) (g p.1.2)) •
          exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) k
            (eraseCard2 U p.1.1 p.1.2 p.2, g ∘ erase2Emb p.1.1 p.1.2 p.2) := by
      apply Subtype.ext
      change Lib.General.Algebra.Determinantal.contractLeft2 (R := RPoly sh)
          (F := Fin (sh.m v) → Fin 2 → RPoly sh) k
          (exteriorPower.map 2 (fTildeBR sh v).dualMap (ext2DualFin2Basis (RPoly sh) PUnit.unit))
          (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.m v)) (Fin 2) (k + 2) (U, g)).1 = _
      rw [ext2DualFin2Basis_apply, exteriorPower.map_apply_ιMulti_two,
        Lib.General.Algebra.Determinantal.contractLeft2_ιMulti,
        LinearMap.comp_apply, exteriorPowerDistinctBasis_apply, doubleKoszul_ιMulti,
        Submodule.coe_sum]
      refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
      have hev : ∀ (r : Fin 2) (i : Fin (k + 2)),
          (fTildeBR sh v).dualMap (bFin2Dual (RPoly sh) r)
            (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh))) =
            fBRMatEntry sh v (Set.powersetCard.ofFinEmbEquiv.symm U i) r (g i) := fun r i ↦ by
        have hb : bFin2Dual (RPoly sh) r
            (fTildeBR sh v (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh)))) =
            fTildeBR sh v (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh))) r := by
          simp [bFin2Dual]
        exact hb.trans (fTildeBR_single_apply sh v _ r (g i))
      rw [hev 0 a, hev 1 b, hev 1 a, hev 0 b, Submodule.coe_smul, exteriorPowerDistinctBasis_apply]
      congr 2; funext x; rw [orderEmbOfFin_eraseCard2]; rfl
    change (brDMEquiv sh v k).symm.toLinearMap
      (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v) 1 k
        (ext2DualFin2Basis (RPoly sh) PUnit.unit) _) = _
    rw [hact, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    change (brDMEquiv sh v k).symm _ = _
    rw [map_smul, brDMEquiv, rPolyTensorBasisEquiv_symm_basis, mul_smul, rPolyTensor_smul_tmul,
      mul_one, ← Int.cast_smul_eq_zsmul (RPoly sh)]
    simp [b0]
  refine isBEquivRPoly_of_basis bIn F fun ⟨U, g⟩ ↦ ?_
  have hcoIn : coactB (RationalGL2.tensorB ℤ (barBRStepB 1) (brDMBase sh v (k + 2))) (bIn (U, g)) =
      ∑ h : Fin (k + 2) → Fin 2,
        bTmul (M := RationalGL2.tensorB ℤ (barBRStepB 1) (brDMBase sh v (k + 2)))
          (bIn (U, h))
          ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
            ∏ j : Fin (k + 2), cVmat (g j) (h j)) := by
    rw [hbIn U g]
    have hch1 : coactB (RationalGL2.charModule ℤ (-1) 1) (charModuleBasisR ℤ (-1) 1 PUnit.unit) =
        bTmul (charModuleBasisR ℤ (-1) 1 PUnit.unit)
          (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) := by
      rw [charModuleBasisR_apply]; exact coactB_charModule (-1) 1 1
    have h := coactB_tensorB_tmul_single_sum (M := RationalGL2.charModule ℤ (-1) 1)
      (N := brDMBase sh v (k + 2))
      (charModuleBasisR ℤ (-1) 1 PUnit.unit) (charModuleBasisR ℤ (-1) 1 PUnit.unit)
      (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ)
      (b2 (U, g)) Finset.univ (fun h : Fin (k + 2) → Fin 2 ↦ b2 (U, h))
      (fun h : Fin (k + 2) → Fin 2 ↦ ∏ j : Fin (k + 2), cVmat (g j) (h j))
      hch1
      (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat (k + 2)) (U, g))
    refine h.trans (Finset.sum_congr rfl fun h _ ↦ ?_)
    rw [← hbIn U h]
  rw [coactB_rPolyTensorTmul_one (bIn (U, g)) Finset.univ _ _ hcoIn, map_sum]
  have hstep : ∀ h : Fin (k + 2) → Fin 2,
      mapCoactB (toIntLinearMapOfRPoly F)
        (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh)
          (RationalGL2.tensorB ℤ (barBRStepB 1) (brDMBase sh v (k + 2))))
          (rPolyTensorTmul 1 (bIn (U, h))).val
          ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) * ∏ j : Fin (k + 2), cVmat (g j) (h j))) =
      ∑ p : { p : Fin (k + 2) × Fin (k + 2) // p.1 < p.2 },
        ((-1 : ℤ) ^ (p.1.1.val + p.1.2.val)) •
          bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
            (rPolyTensorTmul
              (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U p.1.1)
                (Set.powersetCard.ofFinEmbEquiv.symm U p.1.2) (h p.1.1) (h p.1.2))
              (b0 (eraseCard2 U p.1.1 p.1.2 p.2, h ∘ erase2Emb p.1.1 p.1.2 p.2))).val
            ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
              ∏ j : Fin (k + 2), cVmat (g j) (h j)) := fun h ↦ by
    rw [mapCoactB_toIntLinearMapOfRPoly_bTmul, hF_val U h, rPolyTensor_sum_val, bTmul_sum_left]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [show ((((-1 : ℤ) ^ (p.1.1.val + p.1.2.val)) • rPolyTensorTmul _ _).val) =
      ((-1 : ℤ) ^ (p.1.1.val + p.1.2.val)) • (rPolyTensorTmul _ _).val from rfl, bTmul_zsmul_left]
  simp_rw [hstep]
  rw [Finset.sum_comm, hF_val U g, rPolyTensor_sum_val, map_sum]
  refine Finset.sum_congr rfl fun ⟨⟨a, b⟩, hab⟩ _ ↦ ?_
  rw [← Finset.smul_sum, show ((((-1 : ℤ) ^ (a.val + b.val)) • rPolyTensorTmul _ _).val) =
    ((-1 : ℤ) ^ (a.val + b.val)) • (rPolyTensorTmul _ _).val from rfl, map_zsmul]
  congr 1
  have hR := coactB_rPolyTensorTmul_sum (sh := sh) (M := brDMBase sh v k)
    (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U a)
      (Set.powersetCard.ofFinEmbEquiv.symm U b) (g a) (g b))
    (b0 (eraseCard2 U a b hab, g ∘ erase2Emb a b hab)) Finset.univ Finset.univ
    (fun q : Fin 2 × Fin 2 ↦ fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U a)
      (Set.powersetCard.ofFinEmbEquiv.symm U b) q.1 q.2)
    (fun q : Fin 2 × Fin 2 ↦ (RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
      cVmat (g a) q.1 * cVmat (g b) q.2)
    (fun h' : Fin k → Fin 2 ↦ b0 (eraseCard2 U a b hab, h'))
    (fun h' : Fin k → Fin 2 ↦ ∏ j : Fin k, cVmat ((g ∘ erase2Emb a b hab) j) (h' j))
    (by rw [coactB_fBRDet2Entry, Fintype.sum_prod_type])
    (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis bVmat cVmat coactB_Vmat k) _)
  rw [hR]
  refine (Fintype.sum_equiv (split2Equiv a b hab) _
    (fun qh : (Fin 2 × Fin 2) × (Fin k → Fin 2) ↦
      bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (brDMBase sh v k))
        (rPolyTensorTmul
          (fBRDet2Entry sh v (Set.powersetCard.ofFinEmbEquiv.symm U a)
            (Set.powersetCard.ofFinEmbEquiv.symm U b) qh.1.1 qh.1.2)
          (b0 (eraseCard2 U a b hab, qh.2))).val
        ((RationalGL2.weightChar ℤ (-1) 1 : RationalGL2.OB ℤ) *
          cVmat (g a) qh.1.1 * cVmat (g b) qh.1.2 *
          ∏ j : Fin k, cVmat ((g ∘ erase2Emb a b hab) j) (qh.2 j)))
    fun h ↦ ?_).trans (Fintype.sum_prod_type _)
  have h1 : (split2Equiv a b hab h).1.1 = h a := rfl
  have h2 : (split2Equiv a b hab h).1.2 = h b := by
    change h (a.succAbove (⟨b.val - 1, by omega⟩ : Fin (k + 1))) = h b
    congr 1; ext; simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    have hnot : ¬ (b.val - 1 < a.val) := by have : a.val < b.val := hab; omega
    simp [hnot]; have : a.val < b.val := hab; omega
  have h3 : (split2Equiv a b hab h).2 = h ∘ erase2Emb a b hab := rfl
  rw [h1, h2, h3]
  congr 1
  rw [prod_split2 (fun j ↦ cVmat (g j) (h j)) a b hab]
  simp only [Function.comp_apply]
  ring

def brDRPolyBChain (sh : MatrixShape) (v : Fin sh.s) : RPolyBChain sh :=
  mkBarBRRPolyBChain sh
    (fun k ↦ ModuleCat.of (RPoly sh)
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) k))
    (Lib.General.Algebra.Determinantal.extActDistinct (fTildeBR sh v))
    ((exteriorPower.map 2 (fTildeBR sh v)).comp
      (Lib.General.Algebra.Determinantal.exteriorPowerDistinct (RPoly sh) (Fin (sh.m v))
        (Fin 2 → RPoly sh) 2).subtype)
    (Lib.General.Algebra.Determinantal.barBRDistinctDiff_comp (fTildeBR sh v))
    (brDMBase sh v) (brDMEquiv sh v) (brD_hd1 sh v)
    (fun c k ↦ by fin_cases c; exact brD_hact_zero sh v k; exact brD_hact_one sh v k)

lemma hasAdPiBase_brD (sh : MatrixShape) (v : Fin sh.s) :
    HasAdPiBase sh (brDRPolyBChain sh v) := by
  intro q
  cases q with
  | zero =>
    refine ⟨PUnit.{1}, inferInstance, inferInstance,
      fun _ ↦ (RationalGL2.resB ℤ).obj (adTensorPow ℤ 0), ⟨?_⟩, fun _ ↦ ⟨0, ⟨Iso.refl _⟩⟩⟩
    exact (resBTrivialIso ℤ).symm.trans (piBModPUnitIso ℤ _).symm
  | succ n =>
    let ι := Σ s : Fin n → Fin 2, Set.powersetCard (Fin (sh.m v))
      (Lib.General.Algebra.Determinantal.barWeight2 s)
    let B : ι → RationalGL2.BMod ℤ := fun ⟨s, _⟩ ↦
      RationalGL2.tensorB ℤ
        (RationalGL2.tensorB ℤ (barWordBase n s)
          (tensorPowB ℤ Vmat (Lib.General.Algebra.Determinantal.barWeight2 s)))
        (RationalGL2.charModule ℤ (-1) 1)
    refine ⟨ι, inferInstance, inferInstance, B, ⟨?_⟩, fun ⟨s, _⟩ ↦ ⟨n + 1, ⟨brSummandIso n s⟩⟩⟩
    have hstep : ∀ s : Fin n → Fin 2,
        barBRSummandB (brDMBase sh v) n s ≅
          piBMod ℤ (fun _ : Set.powersetCard (Fin (sh.m v))
              (Lib.General.Algebra.Determinantal.barWeight2 s) ↦
            RationalGL2.tensorB ℤ
              (RationalGL2.tensorB ℤ (barWordBase n s)
                (tensorPowB ℤ Vmat (Lib.General.Algebra.Determinantal.barWeight2 s)))
              (RationalGL2.charModule ℤ (-1) 1)) := fun s ↦
      (tensorBMapIso ℤ (tensorBPiRightIso ℤ (barWordBase n s) _) (Iso.refl _)).trans
        ((tensorBComm ℤ _ _).trans
          ((tensorBPiRightIso ℤ (RationalGL2.charModule ℤ (-1) 1) _).trans
            (piBModCongr ℤ fun _ ↦ tensorBComm ℤ _ _)))
    exact (piBModCongr ℤ hstep).trans (piBModSigmaIso ℤ _)

end BRDRPolyBChain

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
