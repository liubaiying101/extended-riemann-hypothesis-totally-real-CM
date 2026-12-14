module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper9
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

def tensorRPolyBChain {sh : MatrixShape} (P Q : RPolyBChain sh) : RPolyBChain sh :=
  let base : ℕ → RationalGL2.BMod ℤ := fun n ↦
    piBMod ℤ (fun p : Fin (n + 1) ↦ RationalGL2.tensorB ℤ (P.base p.1) (Q.base (n - p.1)))
  let cEquiv (n : ℕ) (p : Fin (n + 1)) :
      RPolyTensor sh (RationalGL2.tensorB ℤ (P.base p.1) (Q.base (n - p.1))) ≃ₗ[RPoly sh]
        (↥(P.C.X p.1) ⊗[RPoly sh] ↥(Q.C.X (n - p.1))) :=
    (rPolyTensorTensorEquiv sh (P.base p.1) (Q.base (n - p.1))).trans
      (TensorProduct.congr (P.equiv p.1) (Q.equiv (n - p.1)))
  let equiv : ∀ n : ℕ, RPolyTensor sh (base n) ≃ₗ[RPoly sh]
      ↥((tensorChainComplex (RPoly sh) P.C Q.C).X n) := fun n ↦
    (rPolyTensorPiEquiv sh _).trans (LinearEquiv.piCongrRight (cEquiv n))
  { base := base
    C := tensorChainComplex (RPoly sh) P.C Q.C
    equiv := equiv
    diffEquiv := fun n ↦ by
      let qL (j : Fin (n + 1)) :
          RationalGL2.tensorB ℤ (P.base j.1) (Q.base (n + 1 - (j.1 + 1))) ⟶
            RationalGL2.tensorB ℤ (P.base j.1) (Q.base (n - j.1)) :=
        TauCeti.Comodule.Hom.tensorMap (𝟙 (P.base j.1)) (eqToHom (congrArg Q.base (by omega)))
      let termL (j : Fin (n + 1)) :
          RPolyTensor sh (base (n + 1)) →ₗ[RPoly sh] RPolyTensor sh (base n) :=
        (rPolyTensorMap sh (piBSingle ℤ _ j)).comp
          ((rPolyTensorMap sh (qL j)).comp
            (((rPolyTensorTensorEquiv sh _ _).symm.toLinearMap.comp
              ((TensorProduct.map
                ((P.equiv j.1).symm.toLinearMap.comp
                  ((P.C.d (j.1 + 1) j.1).hom.comp (P.equiv (j.1 + 1)).toLinearMap))
                LinearMap.id).comp
                (rPolyTensorTensorEquiv sh _ _).toLinearMap)).comp
              (rPolyTensorMap sh (piBProj ℤ _ j.succ))))
      let qR1 (j : Fin (n + 1)) :
          RationalGL2.tensorB ℤ (P.base j.1) (Q.base (n + 1 - j.1)) ⟶
            RationalGL2.tensorB ℤ (P.base j.1) (Q.base (n - j.1 + 1)) :=
        TauCeti.Comodule.Hom.tensorMap (𝟙 (P.base j.1)) (eqToHom (congrArg Q.base (by omega)))
      let termR (j : Fin (n + 1)) :
          RPolyTensor sh (base (n + 1)) →ₗ[RPoly sh] RPolyTensor sh (base n) :=
        ((-1 : ℤ) ^ j.1) •
          ((rPolyTensorMap sh (piBSingle ℤ _ j)).comp
            (((rPolyTensorTensorEquiv sh _ _).symm.toLinearMap.comp
              ((TensorProduct.map LinearMap.id
                ((Q.equiv (n - j.1)).symm.toLinearMap.comp
                  ((Q.C.d (n - j.1 + 1) (n - j.1)).hom.comp (Q.equiv (n - j.1 + 1)).toLinearMap))).comp
                (rPolyTensorTensorEquiv sh _ _).toLinearMap)).comp
              ((rPolyTensorMap sh (qR1 j)).comp
                (rPolyTensorMap sh (piBProj ℤ _ j.castSucc)))))
      have hsum :
          ((equiv n).symm.toLinearMap.comp
              (((tensorChainComplex (RPoly sh) P.C Q.C).d (n + 1) n).hom.comp
                (equiv (n + 1)).toLinearMap)) =
            ∑ j : Fin (n + 1), (termL j + termR j) := by
        have heq_apply : ∀ (k : ℕ) (z : RPolyTensor sh (base k)) (p : Fin (k + 1)),
            equiv k z p = cEquiv k p (rPolyTensorPiEquiv sh _ z p) := fun _ _ _ ↦ rfl
        have hproj_apply : ∀ (k : ℕ) (z : RPolyTensor sh (base k)) (p : Fin (k + 1)),
            rPolyTensorPiEquiv sh _ z p = rPolyTensorMap sh (piBProj ℤ _ p) z :=
          fun _ z p ↦ rPolyTensorPiEquiv_apply sh _ z p
        refine LinearMap.ext fun x ↦ ?_
        apply (equiv n).injective
        rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
          LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply, map_sum]
        refine funext fun j ↦ ?_
        erw [Finset.sum_apply]
        have hdiff := tensorChainComplex_d_apply (RPoly sh) P.C Q.C n (equiv (n + 1) x) j
        change (((tensorChainComplex (RPoly sh) P.C Q.C).d (n + 1) n).hom (equiv (n + 1) x)) j = _
        rw [hdiff]
        have hkill : ∀ i : Fin (n + 1), i ≠ j →
            (equiv n (termL i x + termR i x)) j = 0 := fun i hij ↦ by
          rw [map_add]
          erw [Pi.add_apply]
          have hL : (equiv n (termL i x)) j = 0 := by
            rw [heq_apply]
            dsimp only [termL]
            rw [LinearMap.comp_apply, rPolyTensorPiEquiv_apply_single_ne sh _ hij, map_zero]
          have hR : (equiv n (termR i x)) j = 0 := by
            rw [heq_apply]
            dsimp only [termR]
            rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, LinearMap.comp_apply,
              rPolyTensorPiEquiv_apply_single_ne sh _ hij, smul_zero, map_zero]
          rw [hL, hR, zero_add]
        refine Eq.symm ((Finset.sum_eq_single j (fun i _ hij ↦ hkill i hij)
          (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_)
        rw [map_add]
        erw [Pi.add_apply]
        congr 1
        · rw [heq_apply]
          dsimp only [termL]
          rw [LinearMap.comp_apply, rPolyTensorPiEquiv_apply_single_same]
          dsimp only [cEquiv]
          rw [LinearEquiv.trans_apply, LinearMap.comp_apply, LinearMap.comp_apply,
            LinearMap.comp_apply]
          have hqL := LinearMap.congr_fun (rPolyTensorMap_tensorMap_equiv sh
            (𝟙 (P.base j.1)) (eqToHom (congrArg Q.base (by omega : n + 1 - (j.1 + 1) = n - j.1))))
            ((rPolyTensorTensorEquiv sh _ _).symm
              (TensorProduct.map
                ((P.equiv j.1).symm.toLinearMap.comp
                  ((P.C.d (j.1 + 1) j.1).hom.comp (P.equiv (j.1 + 1)).toLinearMap))
                LinearMap.id
                (rPolyTensorTensorEquiv sh _ _ (rPolyTensorMap sh (piBProj ℤ _ j.succ) x))))
          dsimp only [qL]
          rw [LinearMap.comp_apply, LinearMap.comp_apply] at hqL
          erw [hqL]
          rw [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          change (TensorProduct.map (P.equiv j.1).toLinearMap (Q.equiv (n - j.1)).toLinearMap) _ = _
          rw [← LinearMap.comp_apply (TensorProduct.map (P.equiv j.1).toLinearMap (Q.equiv (n - j.1)).toLinearMap),
            ← TensorProduct.map_comp, ← LinearMap.comp_apply (TensorProduct.map _ _),
            ← TensorProduct.map_comp]
          have hleft :
              ((P.equiv j.1).toLinearMap.comp (rPolyTensorMap sh (𝟙 (P.base j.1)))).comp
                  ((P.equiv j.1).symm.toLinearMap.comp
                    ((P.C.d (j.1 + 1) j.1).hom.comp (P.equiv (j.1 + 1)).toLinearMap)) =
              (P.C.d (j.1 + 1) j.1).hom.comp (P.equiv (j.1 + 1)).toLinearMap := by
            rw [rPolyTensorMap_id, LinearMap.comp_id, ← LinearMap.comp_assoc,
              LinearEquiv.comp_coe, LinearEquiv.symm_trans_self, LinearEquiv.refl_toLinearMap,
              LinearMap.id_comp]
          have hright :
              ((Q.equiv (n - j.1)).toLinearMap.comp
                (rPolyTensorMap sh (eqToHom (congrArg Q.base (by omega : n + 1 - (j.1 + 1) = n - j.1))))).comp
                  LinearMap.id =
              (qCastGen (RPoly sh) Q.C.X (by omega : n + 1 - (j.1 + 1) = n - j.1)).comp
                (Q.equiv (n + 1 - (j.1 + 1))).toLinearMap := by
            rw [LinearMap.comp_id]
            exact rPolyTensorMap_eqToHom_equiv Q _
          rw [hleft, hright, TensorProduct.map_comp, LinearMap.comp_apply, heq_apply, hproj_apply]
          rfl
        · rw [heq_apply]
          dsimp only [termR]
          rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, map_zsmul, LinearMap.comp_apply,
            rPolyTensorPiEquiv_apply_single_same]
          have hpow : ((-1 : ℤ) ^ j.1) •
              cEquiv n j
                ((rPolyTensorTensorEquiv sh _ _).symm
                  ((TensorProduct.map LinearMap.id
                    ((Q.equiv (n - j.1)).symm.toLinearMap.comp
                      ((Q.C.d (n - j.1 + 1) (n - j.1)).hom.comp
                        (Q.equiv (n - j.1 + 1)).toLinearMap)))
                    (rPolyTensorTensorEquiv sh _ _
                      (rPolyTensorMap sh (qR1 j)
                        (rPolyTensorMap sh (piBProj ℤ _ j.castSucc) x))))) =
              ((-1 : RPoly sh) ^ j.1) •
                TensorProduct.map LinearMap.id
                  ((Q.C.d (n - j.1 + 1) (n - j.1)).hom.comp
                    (qCastGen (RPoly sh) Q.C.X (by omega : n + 1 - j.1 = n - j.1 + 1)))
                  (equiv (n + 1) x j.castSucc) := by
            rw [← Int.cast_smul_eq_zsmul (RPoly sh), Int.cast_pow, Int.cast_neg, Int.cast_one]
            congr 1
            dsimp only [cEquiv]
            rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
            have hqR := LinearMap.congr_fun (rPolyTensorMap_tensorMap_equiv sh
              (𝟙 (P.base j.1)) (eqToHom (congrArg Q.base (by omega : n + 1 - j.1 = n - j.1 + 1))))
              (rPolyTensorMap sh (piBProj ℤ _ j.castSucc) x)
            dsimp only [qR1]
            rw [LinearMap.comp_apply, LinearMap.comp_apply] at hqR
            erw [hqR]
            change (TensorProduct.map (P.equiv j.1).toLinearMap (Q.equiv (n - j.1)).toLinearMap) _ = _
            rw [← LinearMap.comp_apply (TensorProduct.map (P.equiv j.1).toLinearMap (Q.equiv (n - j.1)).toLinearMap),
              ← TensorProduct.map_comp, ← LinearMap.comp_apply (TensorProduct.map _ _),
              ← TensorProduct.map_comp]
            have hleft :
                ((P.equiv j.1).toLinearMap.comp LinearMap.id).comp
                  (rPolyTensorMap sh (𝟙 (P.base j.1))) =
                LinearMap.id.comp (P.equiv j.1).toLinearMap := by
              rw [rPolyTensorMap_id, LinearMap.comp_id, LinearMap.comp_id, LinearMap.id_comp]
            have hright :
                ((Q.equiv (n - j.1)).toLinearMap.comp
                  ((Q.equiv (n - j.1)).symm.toLinearMap.comp
                    ((Q.C.d (n - j.1 + 1) (n - j.1)).hom.comp
                      (Q.equiv (n - j.1 + 1)).toLinearMap))).comp
                    (rPolyTensorMap sh (eqToHom (congrArg Q.base (by omega : n + 1 - j.1 = n - j.1 + 1)))) =
                ((Q.C.d (n - j.1 + 1) (n - j.1)).hom.comp
                  (qCastGen (RPoly sh) Q.C.X (by omega : n + 1 - j.1 = n - j.1 + 1))).comp
                  (Q.equiv (n + 1 - j.1)).toLinearMap := by
              rw [← LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
                LinearEquiv.refl_toLinearMap, LinearMap.id_comp, LinearMap.comp_assoc,
                rPolyTensorMap_eqToHom_equiv Q _, ← LinearMap.comp_assoc]
            rw [hleft, hright, TensorProduct.map_comp, LinearMap.comp_apply, heq_apply,
              hproj_apply]
            rfl
          exact hpow
      refine isBEquivRPoly_congr hsum.symm (isBEquivRPoly_sum Finset.univ _ fun j _ ↦ ?_)
      refine isBEquivRPoly_add ?_ ?_
      · exact isBEquivRPoly_comp (isBEquivRPoly_of_map _)
          (isBEquivRPoly_comp (isBEquivRPoly_of_map _)
            (isBEquivRPoly_comp (isBEquivRPoly_tensor_left (P.diffEquiv j.1))
              (isBEquivRPoly_of_map _)))
      · exact isBEquivRPoly_zsmul _ (isBEquivRPoly_comp (isBEquivRPoly_of_map _)
          (isBEquivRPoly_comp (isBEquivRPoly_tensor_right (Q.diffEquiv (n - j.1)))
            (isBEquivRPoly_comp (isBEquivRPoly_of_map _) (isBEquivRPoly_of_map _)))) }

/-- The `p`-th component of the degree-`n` identification of `tensorRPolyBChain P Q`. -/
lemma tensorRPolyBChain_equiv_apply {sh : MatrixShape} (P Q : RPolyBChain sh) (n : ℕ)
    (x : RPolyTensor sh ((tensorRPolyBChain P Q).base n)) (p : Fin (n + 1)) :
    (tensorRPolyBChain P Q).equiv n x p =
      TensorProduct.map (P.equiv p.1).toLinearMap (Q.equiv (n - p.1)).toLinearMap
        (rPolyTensorTensorEquiv sh _ _ (rPolyTensorMap sh (piBProj ℤ _ p) x)) :=
  congrArg (fun y ↦ TensorProduct.map (P.equiv p.1).toLinearMap (Q.equiv (n - p.1)).toLinearMap
    (rPolyTensorTensorEquiv sh _ _ y)) (rPolyTensorPiEquiv_apply sh _ x p)

def tensorRPolyBChainMap {sh : MatrixShape} {P₁ P₂ Q₁ Q₂ : RPolyBChain sh}
    (f : RPolyBChainMap P₁ P₂) (g : RPolyBChainMap Q₁ Q₂) :
    RPolyBChainMap (tensorRPolyBChain P₁ Q₁) (tensorRPolyBChain P₂ Q₂) where
  f := tensorChainComplexMap (RPoly sh) f.f g.f
  equiv n := by
    let term (p : Fin (n + 1)) :
        RPolyTensor sh ((tensorRPolyBChain P₁ Q₁).base n) →ₗ[RPoly sh]
          RPolyTensor sh ((tensorRPolyBChain P₂ Q₂).base n) :=
      (rPolyTensorMap sh (piBSingle ℤ _ p)).comp
        (((rPolyTensorTensorEquiv sh (P₂.base p.1) (Q₂.base (n - p.1))).symm.toLinearMap.comp
          ((TensorProduct.map
            ((P₂.equiv p.1).symm.toLinearMap.comp ((f.f.f p.1).hom.comp (P₁.equiv p.1).toLinearMap))
            ((Q₂.equiv (n - p.1)).symm.toLinearMap.comp
              ((g.f.f (n - p.1)).hom.comp (Q₁.equiv (n - p.1)).toLinearMap))).comp
            (rPolyTensorTensorEquiv sh (P₁.base p.1) (Q₁.base (n - p.1))).toLinearMap)).comp
          (rPolyTensorMap sh (piBProj ℤ _ p)))
    have hsum :
        (((tensorRPolyBChain P₂ Q₂).equiv n).symm.toLinearMap.comp
            (((tensorChainComplexMap (RPoly sh) f.f g.f).f n).hom.comp
              ((tensorRPolyBChain P₁ Q₁).equiv n).toLinearMap)) =
          ∑ p : Fin (n + 1), term p := by
      refine LinearMap.ext fun x ↦ ?_
      apply ((tensorRPolyBChain P₂ Q₂).equiv n).injective
      have hLHS :
          ((tensorRPolyBChain P₂ Q₂).equiv n)
              ((((tensorRPolyBChain P₂ Q₂).equiv n).symm.toLinearMap.comp
                (((tensorChainComplexMap (RPoly sh) f.f g.f).f n).hom.comp
                  ((tensorRPolyBChain P₁ Q₁).equiv n).toLinearMap)) x) =
            ((tensorChainComplexMap (RPoly sh) f.f g.f).f n).hom
              ((tensorRPolyBChain P₁ Q₁).equiv n x) :=
        ((tensorRPolyBChain P₂ Q₂).equiv n).apply_symm_apply _
      rw [hLHS, LinearMap.sum_apply, map_sum]
      refine funext fun j ↦ ?_
      erw [Finset.sum_apply]
      have hterm_eval : ∀ p : Fin (n + 1),
          term p x = rPolyTensorMap sh (piBSingle ℤ _ p)
            ((rPolyTensorTensorEquiv sh (P₂.base p.1) (Q₂.base (n - p.1))).symm
              (TensorProduct.map
                ((P₂.equiv p.1).symm.toLinearMap.comp
                  ((f.f.f p.1).hom.comp (P₁.equiv p.1).toLinearMap))
                ((Q₂.equiv (n - p.1)).symm.toLinearMap.comp
                  ((g.f.f (n - p.1)).hom.comp (Q₁.equiv (n - p.1)).toLinearMap))
                (rPolyTensorTensorEquiv sh (P₁.base p.1) (Q₁.base (n - p.1))
                  (rPolyTensorMap sh (piBProj ℤ _ p) x)))) := fun _ ↦ rfl
      have hkill : ∀ p : Fin (n + 1), p ≠ j →
          ((tensorRPolyBChain P₂ Q₂).equiv n (term p x)) j = 0 := fun p hpj ↦ by
        change TensorProduct.congr (P₂.equiv j.1) (Q₂.equiv (n - j.1))
            (rPolyTensorTensorEquiv sh _ _ (rPolyTensorPiEquiv sh _ (term p x) j)) = 0
        rw [hterm_eval p, rPolyTensorPiEquiv_apply_single_ne sh _ hpj, map_zero, map_zero]
      refine Eq.symm ((Finset.sum_eq_single j (fun p _ hpj ↦ hkill p hpj)
        (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_)
      change (TensorProduct.map (P₂.equiv j.1).toLinearMap (Q₂.equiv (n - j.1)).toLinearMap)
          (rPolyTensorTensorEquiv sh _ _ (rPolyTensorPiEquiv sh _ (term j x) j)) =
        TensorProduct.map (f.f.f j.1).hom (g.f.f (n - j.1)).hom
          ((tensorRPolyBChain P₁ Q₁).equiv n x j)
      rw [hterm_eval j, rPolyTensorPiEquiv_apply_single_same, LinearEquiv.apply_symm_apply,
        ← LinearMap.comp_apply (TensorProduct.map (P₂.equiv j.1).toLinearMap (Q₂.equiv (n - j.1)).toLinearMap),
        ← TensorProduct.map_comp]
      have hL :
          (P₂.equiv j.1).toLinearMap.comp
            ((P₂.equiv j.1).symm.toLinearMap.comp
              ((f.f.f j.1).hom.comp (P₁.equiv j.1).toLinearMap)) =
            (f.f.f j.1).hom.comp (P₁.equiv j.1).toLinearMap := by
        rw [← LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
      have hR :
          (Q₂.equiv (n - j.1)).toLinearMap.comp
            ((Q₂.equiv (n - j.1)).symm.toLinearMap.comp
              ((g.f.f (n - j.1)).hom.comp (Q₁.equiv (n - j.1)).toLinearMap)) =
            (g.f.f (n - j.1)).hom.comp (Q₁.equiv (n - j.1)).toLinearMap := by
        rw [← LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
          LinearEquiv.refl_toLinearMap, LinearMap.id_comp]
      rw [hL, hR, TensorProduct.map_comp, LinearMap.comp_apply, tensorRPolyBChain_equiv_apply]
    refine isBEquivRPoly_congr hsum.symm (isBEquivRPoly_sum Finset.univ _ fun p _ ↦ ?_)
    refine isBEquivRPoly_comp (isBEquivRPoly_of_map _) (isBEquivRPoly_comp ?_ (isBEquivRPoly_of_map _))
    let emid := rPolyTensorTensorEquiv sh (P₂.base p.1) (Q₁.base (n - p.1))
    let mapR :
        (RPolyTensor sh (P₂.base p.1) ⊗[RPoly sh] RPolyTensor sh (Q₁.base (n - p.1))) →ₗ[RPoly sh]
          (RPolyTensor sh (P₂.base p.1) ⊗[RPoly sh] RPolyTensor sh (Q₂.base (n - p.1))) :=
      TensorProduct.map LinearMap.id
        ((Q₂.equiv (n - p.1)).symm.toLinearMap.comp
          ((g.f.f (n - p.1)).hom.comp (Q₁.equiv (n - p.1)).toLinearMap))
    let mapL :
        (RPolyTensor sh (P₁.base p.1) ⊗[RPoly sh] RPolyTensor sh (Q₁.base (n - p.1))) →ₗ[RPoly sh]
          (RPolyTensor sh (P₂.base p.1) ⊗[RPoly sh] RPolyTensor sh (Q₁.base (n - p.1))) :=
      TensorProduct.map
        ((P₂.equiv p.1).symm.toLinearMap.comp ((f.f.f p.1).hom.comp (P₁.equiv p.1).toLinearMap))
        LinearMap.id
    have hsplit :
        ((rPolyTensorTensorEquiv sh (P₂.base p.1) (Q₂.base (n - p.1))).symm.toLinearMap.comp
          ((TensorProduct.map
            ((P₂.equiv p.1).symm.toLinearMap.comp ((f.f.f p.1).hom.comp (P₁.equiv p.1).toLinearMap))
            ((Q₂.equiv (n - p.1)).symm.toLinearMap.comp
              ((g.f.f (n - p.1)).hom.comp (Q₁.equiv (n - p.1)).toLinearMap))).comp
            (rPolyTensorTensorEquiv sh (P₁.base p.1) (Q₁.base (n - p.1))).toLinearMap)) =
          ((rPolyTensorTensorEquiv sh (P₂.base p.1) (Q₂.base (n - p.1))).symm.toLinearMap.comp
            (mapR.comp emid.toLinearMap)).comp
          (emid.symm.toLinearMap.comp
            (mapL.comp (rPolyTensorTensorEquiv sh (P₁.base p.1) (Q₁.base (n - p.1))).toLinearMap)) := by
      refine LinearMap.ext fun y ↦ ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      congr 1
      have hmap : mapR.comp mapL =
          TensorProduct.map
            ((P₂.equiv p.1).symm.toLinearMap.comp ((f.f.f p.1).hom.comp (P₁.equiv p.1).toLinearMap))
            ((Q₂.equiv (n - p.1)).symm.toLinearMap.comp
              ((g.f.f (n - p.1)).hom.comp (Q₁.equiv (n - p.1)).toLinearMap)) := by
        dsimp only [mapR, mapL]
        rw [← TensorProduct.map_comp, LinearMap.id_comp, LinearMap.comp_id]
      exact (LinearMap.congr_fun hmap _).symm
    rw [hsplit]
    exact isBEquivRPoly_comp (isBEquivRPoly_tensor_right (g.equiv (n - p.1)))
      (isBEquivRPoly_tensor_left (f.equiv p.1))


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
