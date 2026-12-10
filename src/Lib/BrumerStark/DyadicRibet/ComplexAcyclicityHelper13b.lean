module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper12b
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper13
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section KoszulRPolyBChains

abbrev koszulCBase (sh : MatrixShape) (q : ℕ) : RationalGL2.BMod ℤ :=
  piBMod ℤ (fun _ : Set.powersetCard (Fin (sh.k + sh.s)) q ↦
    RationalGL2.charModule ℤ (q : ℤ) (-(q : ℤ)))

def koszulCEquiv (sh : MatrixShape) (q : ℕ) :
    RPolyTensor sh (koszulCBase sh q) ≃ₗ[RPoly sh] ((koszulFactorC sh).X q : Type) :=
  rPolyTensorBasisEquiv sh (koszulCBase sh q)
    (piBModCharBasis (q : ℤ) (-(q : ℤ)))
    ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q)

lemma koszulCEquiv_tmul (sh : MatrixShape) (q : ℕ) (p : RPoly sh)
    (U : Set.powersetCard (Fin (sh.k + sh.s)) q) :
    koszulCEquiv sh q (rPolyTensorTmul p (piBModCharBasis (q : ℤ) (-(q : ℤ)) U)) =
      p • ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) U :=
  rPolyTensorBasisEquiv_tmul sh (koszulCBase sh q) (piBModCharBasis (q : ℤ) (-(q : ℤ)))
    ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) p U

lemma koszulCEquiv_symm_basis (sh : MatrixShape) (q : ℕ)
    (U : Set.powersetCard (Fin (sh.k + sh.s)) q) :
    (koszulCEquiv sh q).symm (((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) U) =
      rPolyTensorTmul 1 (piBModCharBasis (q : ℤ) (-(q : ℤ)) U) :=
  rPolyTensorBasisEquiv_symm_basis sh (koszulCBase sh q) (piBModCharBasis (q : ℤ) (-(q : ℤ)))
    ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) U

def koszulCRPolyBChain (sh : MatrixShape) : RPolyBChain sh where
  base := koszulCBase sh
  C := koszulFactorC sh
  equiv := koszulCEquiv sh
  diffEquiv q := by
    let b1 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) (q + 1))
      ((q + 1 : ℕ) : ℤ) (-((q + 1 : ℕ) : ℤ))
    let b0 := piBModCharBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) q) (q : ℤ) (-(q : ℤ))
    let f := (koszulCEquiv sh q).symm.toLinearMap.comp
      (((koszulFactorC sh).d (q + 1) q).hom.comp (koszulCEquiv sh (q + 1)).toLinearMap)
    have hf_val : ∀ U : Set.powersetCard (Fin (sh.k + sh.s)) (q + 1),
        f (rPolyTensorTmul 1 (b1 U)) =
          ∑ i : Fin (q + 1), ((-1 : ℤ) ^ i.1) •
            rPolyTensorTmul (LForm sh (U.1.orderEmbOfFin U.2 i)) (b0 (eraseCard U i)) := by
      intro U
      dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [koszulCEquiv_tmul, one_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      erw [TauCeti.koszulComplex_d_apply]
      change (koszulCEquiv sh q).symm
        (TauCeti.koszulDifferential
          (Fintype.linearCombination (RPoly sh) (LForm sh)) q
          (exteriorPower.ιMulti (RPoly sh) (q + 1)
            (Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s)) ∘
              Set.powersetCard.ofFinEmbEquiv.symm U))) = _
      rw [TauCeti.koszulDifferential_ιMulti]
      refine (map_sum (koszulCEquiv sh q).symm _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have harg : Fintype.linearCombination (RPoly sh) (LForm sh)
          (Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))
            (Set.powersetCard.ofFinEmbEquiv.symm U i)) =
          LForm sh (U.1.orderEmbOfFin U.2 i) := by
        simp [Fintype.linearCombination_apply, Pi.basisFun_apply, Pi.single_apply,
          Set.powersetCard.ofFinEmbEquiv_symm_apply]
      have hvec : exteriorPower.ιMulti (RPoly sh) q
          (fun j ↦ Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))
            (Set.powersetCard.ofFinEmbEquiv.symm U (i.succAbove j))) =
          ((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) (eraseCard U i) := by
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        congr 1; funext j
        simp only [Function.comp_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
          orderEmbOfFin_eraseCard]
      have hsmul : (koszulCEquiv sh q).symm
          (((-1 : RPoly sh) ^ i.1 * LForm sh (U.1.orderEmbOfFin U.2 i)) •
            (((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) (eraseCard U i))) =
          ((-1 : RPoly sh) ^ i.1 * LForm sh (U.1.orderEmbOfFin U.2 i)) •
            (koszulCEquiv sh q).symm
              (((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) (eraseCard U i)) :=
        map_smul (koszulCEquiv sh q).symm _ _
      change (koszulCEquiv sh q).symm
        (((-1 : RPoly sh) ^ i.1 * Fintype.linearCombination (RPoly sh) (LForm sh)
          (Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s)) (Set.powersetCard.ofFinEmbEquiv.symm U i))) •
          exteriorPower.ιMulti (RPoly sh) q
            (fun j ↦ Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))
              (Set.powersetCard.ofFinEmbEquiv.symm U (i.succAbove j)))) = _
      rw [harg, hvec, hsmul, koszulCEquiv_symm_basis, mul_smul, rPolyTensor_smul_tmul, mul_one,
        ← Int.cast_smul_eq_zsmul (RPoly sh)]
      simp [b0]
    refine isBEquivRPoly_of_basis b1 f fun U ↦ ?_
    rw [coactB_rPolyTensorTmul_one_single (b1 U) (b1 U) _ (coactB_piBModCharBasis _ _ U),
      mapCoactB_bTmul]
    change bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulCBase sh q))
      (f (rPolyTensorTmul 1 (b1 U))).val _ = _
    rw [hf_val U, rPolyTensor_sum_val, bTmul_sum_left, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul (LForm sh (U.1.orderEmbOfFin U.2 i))
        (b0 (eraseCard U i))).val) = ((-1 : ℤ) ^ i.1) •
        (rPolyTensorTmul (LForm sh (U.1.orderEmbOfFin U.2 i)) (b0 (eraseCard U i))).val from rfl,
      bTmul_zsmul_left, map_zsmul]
    congr 1
    rw [coactB_rPolyTensorTmul_single _ _ _ _ _ _ (coactB_rPoly_LForm sh _)
      (coactB_piBModCharBasis _ _ _), weightChar_twist_mul]

abbrev koszulDBase (sh : MatrixShape) (q : ℕ) : RationalGL2.BMod ℤ :=
  piBMod ℤ (fun _ : Set.powersetCard (Fin (sh.k + sh.s)) q ↦
    tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) q)

def koszulDEquiv (sh : MatrixShape) (q : ℕ) :
    RPolyTensor sh (koszulDBase sh q) ≃ₗ[RPoly sh] ((koszulFactorD sh).X q : Type) :=
  rPolyTensorBasisEquiv sh (koszulDBase sh q)
    (piBModProdBasis _ (tensorPowBBasis adBasis q))
    (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q)

lemma koszulDEquiv_tmul (sh : MatrixShape) (q : ℕ) (p : RPoly sh)
    (idx : Set.powersetCard (Fin (sh.k + sh.s)) q × (Fin q → Fin 2 × Fin 2)) :
    koszulDEquiv sh q (rPolyTensorTmul p (piBModProdBasis _ (tensorPowBBasis adBasis q) idx)) =
      p • exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q idx :=
  rPolyTensorBasisEquiv_tmul sh (koszulDBase sh q)
    (piBModProdBasis _ (tensorPowBBasis adBasis q))
    (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q) p idx

lemma koszulDEquiv_symm_basis (sh : MatrixShape) (q : ℕ)
    (idx : Set.powersetCard (Fin (sh.k + sh.s)) q × (Fin q → Fin 2 × Fin 2)) :
    (koszulDEquiv sh q).symm
        (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q idx) =
      rPolyTensorTmul 1 (piBModProdBasis _ (tensorPowBBasis adBasis q) idx) :=
  rPolyTensorBasisEquiv_symm_basis sh (koszulDBase sh q)
    (piBModProdBasis _ (tensorPowBBasis adBasis q))
    (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q) idx

def relMatEntry (sh : MatrixShape) (u : Fin (sh.k + sh.s)) (ab : Fin 2 × Fin 2) : RPoly sh :=
  relMatForm sh u ab.1 ab.2

def koszulDRPolyBChain (sh : MatrixShape) : RPolyBChain sh where
  base := koszulDBase sh
  C := koszulFactorD sh
  equiv := koszulDEquiv sh
  diffEquiv q := by
    let b1 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) (q + 1))
      (tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) (q + 1))
      (tensorPowBBasis adBasis (q + 1))
    let b0 := piBModProdBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) q)
      (tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) q)
      (tensorPowBBasis adBasis q)
    let f := (koszulDEquiv sh q).symm.toLinearMap.comp
      (((koszulFactorD sh).d (q + 1) q).hom.comp (koszulDEquiv sh (q + 1)).toLinearMap)
    have hf_val : ∀ (U : Set.powersetCard (Fin (sh.k + sh.s)) (q + 1))
        (g : Fin (q + 1) → Fin 2 × Fin 2),
        f (rPolyTensorTmul 1 (b1 (U, g))) =
          ∑ i : Fin (q + 1), ((-1 : ℤ) ^ i.1) •
            rPolyTensorTmul (relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i))
              (b0 (eraseCard U i, g ∘ i.succAbove)) := by
      intro U g
      dsimp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [koszulDEquiv_tmul, one_smul]
      have hd : (((koszulFactorD sh).d (q + 1) q).hom
          (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) (q + 1) (U, g))) =
          ∑ i : Fin (q + 1), ((-1 : RPoly sh) ^ i.1 *
            relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i)) •
            exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q
              (eraseCard U i, g ∘ i.succAbove) := by
        apply Subtype.ext
        have hd_eq : ((koszulFactorD sh).d (q + 1) q) = koszulFactorDDiff sh q := by
          simp [koszulFactorD]
        rw [hd_eq]
        change TauCeti.koszulDifferential (fTildeKoszul sh) q
            (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) (q + 1) (U, g)).1 = _
        rw [exteriorPowerDistinctBasis_apply, TauCeti.koszulDifferential_ιMulti, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hft : fTildeKoszul sh
            (Pi.single (U.1.orderEmbOfFin U.2 i) (Pi.single (g i) (1 : RPoly sh))) =
            relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i) := by
          simp only [fTildeKoszul, relMatEntry, LinearMap.coe_mk, AddHom.coe_mk,
            Set.powersetCard.ofFinEmbEquiv_symm_apply]
          rw [Finset.sum_eq_single (U.1.orderEmbOfFin U.2 i)]
          · simp only [Pi.single_eq_same]
            rw [Finset.sum_eq_single (g i).1]
            · rw [Finset.sum_eq_single (g i).2]
              · simp
              · intro b _ hb; simp [show ((g i).1, b) ≠ g i from fun h ↦ hb (congrArg Prod.snd h)]
              · intro h; exact (h (Finset.mem_univ _)).elim
            · intro a _ ha
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              simp [show (a, b) ≠ g i from fun h ↦ ha (congrArg Prod.fst h)]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · intro u _ hu; simp [hu]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hft, Submodule.coe_smul, exteriorPowerDistinctBasis_apply]
        congr 2; funext j
        change Pi.single (U.1.orderEmbOfFin U.2 (i.succAbove j)) _ = _
        rw [orderEmbOfFin_eraseCard]; rfl
      rw [hd]
      refine (map_sum (koszulDEquiv sh q).symm _ _).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
      have hsmul : (koszulDEquiv sh q).symm
          (((-1 : RPoly sh) ^ i.1 *
            relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i)) •
            exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q
              (eraseCard U i, g ∘ i.succAbove)) =
          ((-1 : RPoly sh) ^ i.1 *
            relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i)) •
            (koszulDEquiv sh q).symm
              (exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q
                (eraseCard U i, g ∘ i.succAbove)) :=
        map_smul (koszulDEquiv sh q).symm _ _
      rw [hsmul, koszulDEquiv_symm_basis, mul_smul, rPolyTensor_smul_tmul,
        mul_one, ← Int.cast_smul_eq_zsmul (RPoly sh)]
      simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
      rfl
    refine isBEquivRPoly_of_basis b1 f fun ⟨U, g⟩ ↦ ?_
    rw [coactB_rPolyTensorTmul_one (b1 (U, g)) _ _ _
        (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis adBasis cAd coactB_resB_ad_cAd (q + 1)) (U, g)),
      map_sum]
    have hLHS : ∑ h : Fin (q + 1) → Fin 2 × Fin 2,
        mapCoactB (toIntLinearMapOfRPoly f)
          (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh (q + 1)))
            (rPolyTensorTmul (sh := sh) 1 (b1 (U, h))).val (∏ j : Fin (q + 1), cAd (g j) (h j))) =
        ∑ i : Fin (q + 1), ((-1 : ℤ) ^ i.1) •
          ∑ h : Fin (q + 1) → Fin 2 × Fin 2,
            bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh q))
              (rPolyTensorTmul (relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (h i))
                (b0 (eraseCard U i, h ∘ i.succAbove))).val
              (∏ j : Fin (q + 1), cAd (g j) (h j)) := by
      have hstep : ∀ h : Fin (q + 1) → Fin 2 × Fin 2,
          mapCoactB (toIntLinearMapOfRPoly f)
            (bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh (q + 1)))
              (rPolyTensorTmul (sh := sh) 1 (b1 (U, h))).val (∏ j : Fin (q + 1), cAd (g j) (h j))) =
          ∑ i : Fin (q + 1), ((-1 : ℤ) ^ i.1) •
            bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh q))
              (rPolyTensorTmul (relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (h i))
                (b0 (eraseCard U i, h ∘ i.succAbove))).val
              (∏ j : Fin (q + 1), cAd (g j) (h j)) := fun h ↦ by
        rw [mapCoactB_bTmul]
        change bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh q))
          (f (rPolyTensorTmul 1 (b1 (U, h)))).val _ = _
        rw [hf_val U h, rPolyTensor_sum_val, bTmul_sum_left]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
          ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, bTmul_zsmul_left]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
    rw [hLHS, hf_val U g, rPolyTensor_sum_val, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((((-1 : ℤ) ^ i.1) • rPolyTensorTmul _ _).val) =
      ((-1 : ℤ) ^ i.1) • (rPolyTensorTmul _ _).val from rfl, map_zsmul]
    congr 1
    have hMat : coactB (RPolyBMod sh)
        ((relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i) : RPoly sh) :
          ↥(RPolyBMod sh)) =
        ∑ ab : Fin 2 × Fin 2,
          bTmul (M := RPolyBMod sh)
            ((relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) ab : RPoly sh) :
              ↥(RPolyBMod sh))
            (cAd (g i) ab) := by
      rw [relMatEntry,
        coactB_rPoly_isAdMatR ℤ (R0Ring sh) sh.r sh.B0 (isAdMat_relMatForm sh _) (g i).1 (g i).2,
        Fintype.sum_prod_type]
      rfl
    have hR := coactB_rPolyTensorTmul_sum (sh := sh) (M := koszulDBase sh q)
      (relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) (g i))
      (b0 (eraseCard U i, g ∘ i.succAbove)) Finset.univ Finset.univ
      (fun ab : Fin 2 × Fin 2 ↦ relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) ab)
      (fun ab : Fin 2 × Fin 2 ↦ cAd (g i) ab)
      (fun h' : Fin q → Fin 2 × Fin 2 ↦ b0 (eraseCard U i, h'))
      (fun h' : Fin q → Fin 2 × Fin 2 ↦ ∏ j : Fin q, cAd ((g ∘ i.succAbove) j) (h' j))
      hMat (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis adBasis cAd coactB_resB_ad_cAd q) _)
    rw [hR]
    refine (Fintype.sum_equiv (Fin.insertNthEquiv (fun _ ↦ Fin 2 × Fin 2) i).symm _
      (fun p : (Fin 2 × Fin 2) × (Fin q → Fin 2 × Fin 2) ↦
        bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh q))
          (rPolyTensorTmul (relMatEntry sh (Set.powersetCard.ofFinEmbEquiv.symm U i) p.1)
            (b0 (eraseCard U i, p.2))).val
          (cAd (g i) p.1 * ∏ j : Fin q, cAd ((g ∘ i.succAbove) j) (p.2 j)))
      fun h ↦ ?_).trans (Fintype.sum_prod_type _)
    have h0 : ((Fin.insertNthEquiv (fun _ ↦ Fin 2 × Fin 2) i).symm h).1 = h i := rfl
    have h1 : ((Fin.insertNthEquiv (fun _ ↦ Fin 2 × Fin 2) i).symm h).2 = h ∘ i.succAbove := rfl
    rw [h0, h1]
    congr 1
    exact Fin.prod_univ_succAbove (fun j ↦ cAd (g j) (h j)) i

def koszulRPolyBChainMap (sh : MatrixShape) :
    RPolyBChainMap (koszulCRPolyBChain sh) (koszulDRPolyBChain sh) where
  f := koszulFactorMap sh
  equiv q := by
    let bC := piBModCharBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) q) (q : ℤ) (-(q : ℤ))
    let bD := piBModProdBasis (ι := Set.powersetCard (Fin (sh.k + sh.s)) q)
      (tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) q)
      (tensorPowBBasis adBasis q)
    let m := (koszulDEquiv sh q).symm.toLinearMap.comp
      (((koszulFactorMap sh).f q).hom.comp (koszulCEquiv sh q).toLinearMap)
    have hm_val : ∀ U : Set.powersetCard (Fin (sh.k + sh.s)) q,
        m (rPolyTensorTmul 1 (bC U)) = rPolyTensorTmul 1 (bD (U, fun _ ↦ (0, 1))) := by
      intro U
      dsimp only [m, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [koszulCEquiv_tmul, one_smul]
      have hmap : ((koszulFactorMap sh).f q).hom
          (((Pi.basisFun (RPoly sh) (Fin (sh.k + sh.s))).exteriorPower q) U) =
          exteriorPowerDistinctBasis (RPoly sh) (Fin (sh.k + sh.s)) (Fin 2 × Fin 2) q
            (U, fun _ ↦ (0, 1)) := by
        apply Subtype.ext
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPowerDistinctBasis_apply]
        change exteriorPower.map q
            (LinearMap.pi fun u ↦ (jKoszul sh).comp (LinearMap.proj u))
            (exteriorPower.ιMulti (RPoly sh) q _) = _
        rw [exteriorPower.map_apply_ιMulti]
        congr 1; funext i; ext u ab
        simp only [Function.comp_apply, LinearMap.pi_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.basisFun_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply,
          jKoszul, LinearMap.single_apply, Pi.single_apply]
        by_cases hu : u = U.1.orderEmbOfFin U.2 i
        · subst hu; simp [Pi.single_apply]
        · simp [hu]
      rw [hmap, koszulDEquiv_symm_basis]
    refine isBEquivRPoly_of_basis bC m fun U ↦ ?_
    rw [coactB_rPolyTensorTmul_one_single (bC U) (bC U) _ (coactB_piBModCharBasis _ _ U),
      mapCoactB_bTmul]
    change bTmul (M := RationalGL2.tensorB ℤ (RPolyBMod sh) (koszulDBase sh q))
      (m (rPolyTensorTmul 1 (bC U))).val _ = _
    rw [hm_val U, coactB_rPolyTensorTmul_one (bD (U, fun _ ↦ (0, 1))) _ _ _
      (coactB_piBModProdBasis _ _ _ (coactB_tensorPowBBasis adBasis cAd coactB_resB_ad_cAd q) _)]
    rw [Finset.sum_eq_single (fun _ : Fin q ↦ ((0 : Fin 2), (1 : Fin 2)))]
    · congr 1
      have hpow_nat : ∀ n : ℕ, (RationalGL2.twistChar ℤ 1 : RationalGL2.OB ℤ) ^ n =
          (RationalGL2.weightChar ℤ (n : ℤ) (-(n : ℤ)) : RationalGL2.OB ℤ) := by
        intro n
        induction n with
        | zero => simp [RationalGL2.weightChar]
        | succ k ih => rw [pow_succ', ih, weightChar_twist_mul]
      have hpow : ∏ _j : Fin q, cAd (0, 1) (0, 1) =
          (RationalGL2.weightChar ℤ (q : ℤ) (-(q : ℤ)) : RationalGL2.OB ℤ) := by
        simp only [cAd_zero_one, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact hpow_nat q
      exact hpow.symm
    · intro h _ hne
      have hex : ∃ j : Fin q, h j ≠ (0, 1) := by
        by_contra hall; push Not at hall; exact hne (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : ∏ i : Fin q, cAd (0, 1) (h i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [cAd_zero_one, hj])
      rw [h0, bTmul_zero_right]
    · intro h; exact (h (Finset.mem_univ _)).elim

lemma hasAdPiBase_koszulD (sh : MatrixShape) : HasAdPiBase sh (koszulDRPolyBChain sh) := by
  intro q
  refine ⟨Set.powersetCard (Fin (sh.k + sh.s)) q, inferInstance, inferInstance,
    fun _ ↦ tensorPowB ℤ ((RationalGL2.resB ℤ).obj (RationalGL2.adObj ℤ)) q,
    ⟨Iso.refl _⟩, fun _ ↦ ⟨q, ⟨tensorPowBAdIso q⟩⟩⟩

end KoszulRPolyBChains

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
