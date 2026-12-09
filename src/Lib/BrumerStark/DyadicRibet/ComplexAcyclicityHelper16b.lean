module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16a
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15b
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15c
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.SplitIfs

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section GenericBarBRChainMk

lemma barBRDiffGen_succ_succ_apply (sh : MatrixShape) (M : ℕ → ModuleCat.{0} (RPoly sh))
    (act : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M (k + (c.val + 1)) →ₗ[RPoly sh] M k))
    (d1 : M 2 →ₗ[RPoly sh] ⋀[RPoly sh]^2 (Fin 2 → RPoly sh))
    (n : ℕ) (x : Lib.General.Algebra.Determinantal.barBRObjGen (RPoly sh) (Fin 2 → RPoly sh) M (n + 3))
    (t : Fin (n + 1) → Fin 2) :
    ((Lib.General.Algebra.Determinantal.barBRDiffGen M act d1 (n + 2)).hom x) t =
      (∑ u : Fin (n + 2) → Fin 2,
        if hw : Lib.General.Algebra.Determinantal.barWeight2 u =
            Lib.General.Algebra.Determinantal.barWeight2 t then
          TensorProduct.map
            (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n u t)
            (hw ▸ LinearMap.id) (x u)
        else 0) +
      (∑ u : Fin (n + 2) → Fin 2,
        if hi : Fin.init u = t then
          (hi ▸ Lib.General.Algebra.Determinantal.barBRRightMapGen M act (n + 1) u) (x u)
        else 0) := by
  dsimp only [Lib.General.Algebra.Determinantal.barBRDiffGen, ModuleCat.hom_ofHom, LinearMap.pi_apply]
  rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun u _ ↦ ?_ <;> (split_ifs <;> rfl)

def mkBarBRRPolyBChain (sh : MatrixShape)
    (M : ℕ → ModuleCat.{0} (RPoly sh))
    (act : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M (k + (c.val + 1)) →ₗ[RPoly sh] M k))
    (d1 : M 2 →ₗ[RPoly sh] ⋀[RPoly sh]^2 (Fin 2 → RPoly sh))
    (hcomp : ∀ q : ℕ,
      Lib.General.Algebra.Determinantal.barBRDiffGen M act d1 (q + 1) ≫
        Lib.General.Algebra.Determinantal.barBRDiffGen M act d1 q = 0)
    (MBase : ℕ → RationalGL2.BMod ℤ)
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type))
    (hd1 : IsBEquivRPoly sh
      (RationalGL2.tensorB ℤ (MBase 2) (RationalGL2.charModule ℤ (-1) 1))
      (RationalGL2.trivialB ℤ)
      ((barBREquiv sh M MBase eM 0).symm.toLinearMap.comp
        (d1.comp ((eM 2).toLinearMap.comp (rPolyTensorCharEquiv sh (MBase 2) (-1) 1).toLinearMap))))
    (hact : ∀ (c : Fin 2) (k : ℕ),
      IsBEquivRPoly sh
        (RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1))))
        (MBase k)
        ((eM k).symm.toLinearMap.comp
          ((TensorProduct.lift (act c k)).comp
            ((TensorProduct.congr (barBRStepEquiv sh c) (eM (k + (c.val + 1)))).toLinearMap.comp
              (rPolyTensorTensorEquiv sh (barBRStepB c) (MBase (k + (c.val + 1)))).toLinearMap)))) :
    RPolyBChain sh where
  base := barBRBase MBase
  C := ChainComplex.of
    (Lib.General.Algebra.Determinantal.barBRObjGen (RPoly sh) (Fin 2 → RPoly sh) M)
    (Lib.General.Algebra.Determinantal.barBRDiffGen M act d1) hcomp
  equiv := barBREquiv sh M MBase eM
  diffEquiv q := by
    cases q with
    | zero =>
      let F0 : (Fin 0 → Fin 2) → RationalGL2.BMod ℤ := fun s ↦ barBRSummandB MBase 0 s
      let proj0 : barBRBase MBase 1 ⟶
          RationalGL2.tensorB ℤ (MBase 2) (RationalGL2.charModule ℤ (-1) 1) :=
        piBProj ℤ F0 (Fin.elim0 : Fin 0 → Fin 2) ≫
          tensorBMap ℤ ((tensorBComm ℤ _ _).hom ≫ (tensorBRid ℤ _).hom) (𝟙 _)
      refine isBEquivRPoly_congr ?_ (isBEquivRPoly_comp hd1 (isBEquivRPoly_of_map proj0))
      refine LinearMap.ext fun x ↦ ?_
      induction x using rPolyTensor_induction with
      | htmul p m =>
        have hproj : m = piBSingle ℤ F0 Fin.elim0 (piBProj ℤ F0 Fin.elim0 m) := by
          have := (piBMod_sum_single_proj F0 m).symm
          rw [Finset.sum_eq_single Fin.elim0
            (fun u _ hu ↦ (hu (Subsingleton.elim u Fin.elim0)).elim)
            (fun h ↦ (h (Finset.mem_univ _)).elim)] at this
          exact this
        rw [hproj]
        generalize piBProj ℤ F0 Fin.elim0 m = z
        let oneChar : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
        let oneTriv : ↥(barWordBase 0 Fin.elim0) := trivialBBasis PUnit.unit
        let S0 := F0 Fin.elim0
        have hsingle : ∀ a : ↥S0,
            rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 a) =
            rPolyTensorMap sh (piBSingle ℤ F0 Fin.elim0) (rPolyTensorTmul (M := S0) p a) :=
          fun a ↦ (rPolyTensorMap_tmul (sh := sh) (piBSingle ℤ F0 Fin.elim0) p a).symm
        induction z using TensorProduct.inductionOn with
        | tmul ab ch =>
          let ch' : ℤ := ch
          have hch : ch = ch' • oneChar := by
            dsimp only [oneChar]; rw [charModuleBasisR_apply]; change ch' = ch' • (1 : ℤ); simp
          let a1 : ↥S0 := ab ⊗ₜ[ℤ] ch
          let a2 : ↥S0 := ab ⊗ₜ[ℤ] oneChar
          have htm : rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 a1) =
              ch' • rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 a2) := by
            rw [hsingle a1, hsingle a2]
            change rPolyTensorMap sh (piBSingle ℤ F0 Fin.elim0)
                (rPolyTensorTmul (M := S0) p (ab ⊗ₜ[ℤ] ch)) = _
            rw [hch, rPolyTensorTmul_zsmul_right, map_zsmul]
          rw [show rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 (ab ⊗ₜ[ℤ] ch)) =
              rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 a1) from rfl,
            htm, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
          congr 1
          dsimp only [a2]
          clear htm a1 a2 hch ch' ch
          induction ab using TensorProduct.inductionOn with
          | tmul c0 mv =>
            let c0' : ℤ := c0
            have hc0 : c0 = c0' • oneTriv := by
              dsimp only [oneTriv]; rw [trivialBBasis_apply]; change c0' = c0' • (1 : ℤ); simp
            let x0 : ↥(RationalGL2.tensorB ℤ (barWordBase 0 Fin.elim0)
                (MBase (Lib.General.Algebra.Determinantal.barWeight2 Fin.elim0))) := c0 ⊗ₜ[ℤ] mv
            let x1 : ↥(RationalGL2.tensorB ℤ (barWordBase 0 Fin.elim0)
                (MBase (Lib.General.Algebra.Determinantal.barWeight2 Fin.elim0))) := oneTriv ⊗ₜ[ℤ] mv
            let b0 : ↥S0 := x0 ⊗ₜ[ℤ] oneChar
            let b1 : ↥S0 := x1 ⊗ₜ[ℤ] oneChar
            have htm2 : rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 b0) =
                c0' • rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 b1) := by
              have hx : x0 = c0' • x1 := by
                dsimp only [x0, x1]; rw [hc0]; exact (TensorProduct.smul_tmul' c0' oneTriv mv).symm
              have hsc : b0 = c0' • b1 := by
                dsimp only [b0, b1]; rw [hx]; exact (TensorProduct.smul_tmul' c0' x1 oneChar).symm
              rw [hsingle b0, hsingle b1, hsc, rPolyTensor_zsmul_tmul, map_zsmul]
            rw [show rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 ((c0 ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar)) =
                rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 b0) from rfl,
              htm2, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
            congr 1
            rw [hsingle b1]
            let mv' : ↥(MBase 2) := mv
            have hproj0 : proj0 (piBSingle ℤ F0 Fin.elim0 b1) =
                (mv' ⊗ₜ[ℤ] oneChar :
                  ↥(RationalGL2.tensorB ℤ (MBase 2) (RationalGL2.charModule ℤ (-1) 1))) := by
              dsimp only [proj0]
              rw [bHom_comp_apply, piBProj_apply, piBSingle_apply, Pi.single_eq_same]
              dsimp only [b1]
              rw [tensorBMap_tmul, bHom_id_apply]
              congr 1
              dsimp only [x1, oneTriv, mv']
              rw [trivialBBasis_apply]
              change (TensorProduct.rid ℤ ↥(MBase 2)) (mv' ⊗ₜ[ℤ] (1 : ℤ)) = mv'
              exact (TensorProduct.rid_tmul (R := ℤ) (M := ↥(MBase 2)) mv' (1 : ℤ)).trans (one_smul ℤ mv')
            have hL : (((barBREquiv sh M MBase eM 0).symm.toLinearMap.comp
                  (d1.comp ((eM 2).toLinearMap.comp (rPolyTensorCharEquiv sh (MBase 2) (-1) 1).toLinearMap))).comp
                  (rPolyTensorMap sh proj0))
                  (rPolyTensorMap sh (piBSingle ℤ F0 Fin.elim0) (rPolyTensorTmul (M := S0) p b1)) =
                (barBREquiv sh M MBase eM 0).symm (d1 (eM 2 (rPolyTensorTmul p mv'))) := by
              rw [LinearMap.comp_apply, rPolyTensorMap_tmul, rPolyTensorMap_tmul, hproj0]
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, oneChar]
              rw [rPolyTensorCharEquiv_tmul]
            have hR : ((barBREquiv sh M MBase eM 0).symm.toLinearMap.comp
                  (((ChainComplex.of _ (Lib.General.Algebra.Determinantal.barBRDiffGen M act d1) hcomp).d 1 0).hom.comp
                    (barBREquiv sh M MBase eM 1).toLinearMap))
                  (rPolyTensorMap sh (piBSingle ℤ F0 Fin.elim0) (rPolyTensorTmul (M := S0) p b1)) =
                (barBREquiv sh M MBase eM 0).symm (d1 (eM 2 (rPolyTensorTmul p mv'))) := by
              simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
              congr 1
              change d1 (TensorProduct.lid (RPoly sh) (M 2)
                (barBRSummandEquiv sh M MBase eM 0 Fin.elim0
                  (rPolyTensorPiEquiv sh F0
                    (rPolyTensorMap sh (piBSingle ℤ F0 Fin.elim0)
                      (rPolyTensorTmul (M := S0) p b1)) Fin.elim0))) = _
              rw [rPolyTensorPiEquiv_apply_single_same]
              dsimp only [b1]
              simp only [barBRSummandEquiv, LinearEquiv.trans_apply, oneChar, S0, F0]
              rw [rPolyTensorCharEquiv_tmul]
              dsimp only [x1]
              rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul]
              have hbw0 : barWordEquiv sh 0 Fin.elim0 (rPolyTensorTmul p oneTriv) = p :=
                (rPolyTensorBasisEquiv_tmul sh (barWordBase 0 Fin.elim0) (barWordBaseBasis 0 Fin.elim0)
                  (barWordModBasis (RPoly sh) 0 Fin.elim0) p PUnit.unit).trans
                  ((congrArg (p • ·) (Module.Basis.singleton_apply PUnit.{1} (RPoly sh) PUnit.unit)).trans
                    (mul_one p))
              rw [hbw0]
              congr 1
              exact (TensorProduct.lid_tmul (R := RPoly sh) (M := ↥(M 2))
                (eM 2 (rPolyTensorTmul 1 mv')) p).trans
                (by rw [← map_smul, rPolyTensor_smul_tmul, mul_one])
            exact hL.trans hR.symm
          | add u v hu hv =>
            let u' : ↥(RationalGL2.tensorB ℤ (barWordBase 0 Fin.elim0)
                (MBase (Lib.General.Algebra.Determinantal.barWeight2 Fin.elim0))) := u
            let v' : ↥(RationalGL2.tensorB ℤ (barWordBase 0 Fin.elim0)
                (MBase (Lib.General.Algebra.Determinantal.barWeight2 Fin.elim0))) := v
            let y1 : ↥S0 := u' ⊗ₜ[ℤ] oneChar
            let y2 : ↥S0 := v' ⊗ₜ[ℤ] oneChar
            let y12 : ↥S0 := (u' + v') ⊗ₜ[ℤ] oneChar
            have h1 : rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 y12) =
                rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 y1) +
                rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 y2) := by
              rw [hsingle y12, hsingle y1, hsingle y2]
              dsimp only [y12, y1, y2, S0, F0]
              rw [rPolyTensorTmul_add_left, map_add]
            rw [show rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 ((u + v) ⊗ₜ[ℤ] oneChar)) =
                rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 y12) from rfl,
              h1, map_add, map_add, hu, hv]
        | add u v hu hv =>
          let u' : ↥S0 := u
          let v' : ↥S0 := v
          have h1 : rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 (u' + v')) =
              rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 u') +
              rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 v') := by
            rw [hsingle (u' + v'), hsingle u', hsingle v',
              show rPolyTensorTmul (M := S0) p (u' + v') =
                rPolyTensorTmul (M := S0) p u' + rPolyTensorTmul (M := S0) p v' from by
                apply rPolyTensor_ext; exact TensorProduct.tmul_add _ _ _, map_add]
          rw [show rPolyTensorTmul (sh := sh) p (piBSingle ℤ F0 Fin.elim0 (u + v)) =
              rPolyTensorTmul p (piBSingle ℤ F0 Fin.elim0 (u' + v')) from rfl,
            h1, map_add, map_add, hu, hv]
      | hadd u v hu hv => rw [map_add, map_add, hu, hv]
    | succ q =>
      cases q with
      | zero =>
        refine isBEquivRPoly_pi _ _ _ fun s t ↦ ?_
        have hs : Fin.init s = t := Subsingleton.elim _ _
        subst hs
        refine isBEquivRPoly_congr ?_ (barBRRightMap_isBEquivRPoly sh M act MBase eM hact 0 s)
        refine LinearMap.ext fun y ↦ ?_
        apply (barBRSummandEquiv sh M MBase eM 0 (Fin.init s)).injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
        rw [barBREquiv_proj sh M MBase eM 0 (Fin.init s), LinearEquiv.apply_symm_apply]
        have hd : (((ChainComplex.of _ (Lib.General.Algebra.Determinantal.barBRDiffGen M act d1) hcomp).d 2 1).hom
              (barBREquiv sh M MBase eM 2 (rPolyTensorMap sh (piBSingle ℤ _ s) y))) (Fin.init s) =
            ∑ u : Fin 1 → Fin 2,
              (Subsingleton.elim (Fin.init u) (Fin.init s) ▸
                Lib.General.Algebra.Determinantal.barBRRightMapGen M act 0 u)
                (barBRSummandEquiv sh M MBase eM 1 u
                  (rPolyTensorPiEquiv sh (fun u : Fin 1 → Fin 2 ↦ barBRSummandB MBase 1 u)
                    (rPolyTensorMap sh (piBSingle ℤ _ s) y) u)) := by
          change (∑ u : Fin 1 → Fin 2,
            ((Subsingleton.elim (Fin.init u) (Fin.init s) ▸
              Lib.General.Algebra.Determinantal.barBRRightMapGen M act 0 u).comp
              (LinearMap.proj u)))
            (barBREquiv sh M MBase eM 2 (rPolyTensorMap sh (piBSingle ℤ _ s) y)) = _
          simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, barBREquiv,
            LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply]
        rw [hd, Finset.sum_eq_single s]
        · rw [rPolyTensorPiEquiv_apply_single_same]
        · intro u _ hus
          rw [rPolyTensorPiEquiv_apply_single_ne sh _ hus.symm, map_zero, map_zero]
        · intro h; exact (h (Finset.mem_univ s)).elim
      | succ n =>
        refine isBEquivRPoly_pi _ _ _ fun s t ↦ ?_
        have hbar : IsBEquivRPoly sh (barBRSummandB MBase (n + 2) s) (barBRSummandB MBase (n + 1) t)
            (if hw : Lib.General.Algebra.Determinantal.barWeight2 s =
                Lib.General.Algebra.Determinantal.barWeight2 t then
              rPolyTensorMap sh (tensorBMap ℤ (tensorBMap ℤ (barWordDiffB n s t)
                (eqToHom (congrArg MBase hw))) (𝟙 _))
            else 0) := by
          split_ifs with hw
          · exact isBEquivRPoly_of_map _
          · exact isBEquivRPoly_zero sh _ _
        have hrt : IsBEquivRPoly sh (barBRSummandB MBase (n + 2) s) (barBRSummandB MBase (n + 1) t)
            (if hi : Fin.init s = t then
              (rPolyTensorMap sh (eqToHom (congrArg (barBRSummandB MBase (n + 1)) hi))).comp
                ((barBRSummandEquiv sh M MBase eM (n + 1) (Fin.init s)).symm.toLinearMap.comp
                  ((Lib.General.Algebra.Determinantal.barBRRightMapGen M act (n + 1) s).comp
                    (barBRSummandEquiv sh M MBase eM (n + 2) s).toLinearMap))
            else 0) := by
          split_ifs with hi
          · exact isBEquivRPoly_comp (isBEquivRPoly_of_map _)
              (barBRRightMap_isBEquivRPoly sh M act MBase eM hact (n + 1) s)
          · exact isBEquivRPoly_zero sh _ _
        refine isBEquivRPoly_congr ?_ (isBEquivRPoly_add hbar hrt)
        refine LinearMap.ext fun y ↦ ?_
        apply (barBRSummandEquiv sh M MBase eM (n + 1) t).injective
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.add_apply, map_add]
        rw [barBREquiv_proj sh M MBase eM (n + 1) t, LinearEquiv.apply_symm_apply]
        have hd : (((ChainComplex.of _ (Lib.General.Algebra.Determinantal.barBRDiffGen M act d1) hcomp).d
              (n + 3) (n + 2)).hom
              (barBREquiv sh M MBase eM (n + 3) (rPolyTensorMap sh (piBSingle ℤ _ s) y))) t =
            (∑ u : Fin (n + 2) → Fin 2,
              if hw : Lib.General.Algebra.Determinantal.barWeight2 u =
                  Lib.General.Algebra.Determinantal.barWeight2 t then
                TensorProduct.map
                  (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n u t)
                  (hw ▸ LinearMap.id)
                  (barBRSummandEquiv sh M MBase eM (n + 2) u
                    (rPolyTensorPiEquiv sh (fun u : Fin (n + 2) → Fin 2 ↦ barBRSummandB MBase (n + 2) u)
                      (rPolyTensorMap sh (piBSingle ℤ _ s) y) u))
              else 0) +
            (∑ u : Fin (n + 2) → Fin 2,
              if hi : Fin.init u = t then
                (hi ▸ Lib.General.Algebra.Determinantal.barBRRightMapGen M act (n + 1) u)
                  (barBRSummandEquiv sh M MBase eM (n + 2) u
                    (rPolyTensorPiEquiv sh (fun u : Fin (n + 2) → Fin 2 ↦ barBRSummandB MBase (n + 2) u)
                      (rPolyTensorMap sh (piBSingle ℤ _ s) y) u))
              else 0) := by
          rw [show (ChainComplex.of _ (Lib.General.Algebra.Determinantal.barBRDiffGen M act d1) hcomp).d
              (n + 3) (n + 2) = Lib.General.Algebra.Determinantal.barBRDiffGen M act d1 (n + 2) from
            ChainComplex.of_d _ _ (n + 2)]
          exact barBRDiffGen_succ_succ_apply sh M act d1 n _ t
        rw [hd, Finset.sum_eq_single s
          (fun u _ hus ↦ by
            rw [rPolyTensorPiEquiv_apply_single_ne sh _ hus.symm, map_zero]
            split_ifs <;> simp only [map_zero])
          (fun h ↦ (h (Finset.mem_univ s)).elim),
          Finset.sum_eq_single s
          (fun u _ hus ↦ by
            rw [rPolyTensorPiEquiv_apply_single_ne sh _ hus.symm, map_zero]
            split_ifs <;> simp only [map_zero])
          (fun h ↦ (h (Finset.mem_univ s)).elim),
          rPolyTensorPiEquiv_apply_single_same]
        congr 1
        · by_cases hw : Lib.General.Algebra.Determinantal.barWeight2 s =
              Lib.General.Algebra.Determinantal.barWeight2 t
          · rw [dite_eq_left hw, dite_eq_left hw]
            refine rPolyTensor_induction (motive := fun y ↦
              barBRSummandEquiv sh M MBase eM (n + 1) t
                (rPolyTensorMap sh (tensorBMap ℤ (tensorBMap ℤ (barWordDiffB n s t)
                  (eqToHom (congrArg MBase hw))) (𝟙 _)) y) =
              TensorProduct.map
                (Lib.General.Algebra.Determinantal.barWordDiffComp (RPoly sh) (Fin 2 → RPoly sh) n s t)
                (hw ▸ LinearMap.id) (barBRSummandEquiv sh M MBase eM (n + 2) s y)) (fun p m ↦ ?_)
              (fun u v hu hv ↦ by rw [map_add, map_add, map_add, map_add, hu, hv]) y
            let M0 := barBRSummandB MBase (n + 2) s
            let oneChar : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
            induction m using TensorProduct.inductionOn with
            | tmul ab ch =>
              let ch' : ℤ := ch
              have hch : ch = ch' • oneChar := by
                dsimp only [oneChar]; rw [charModuleBasisR_apply]; change ch' = ch' • (1 : ℤ); simp
              have htm : rPolyTensorTmul (sh := sh) (M := M0) p (ab ⊗ₜ[ℤ] ch) =
                  ch' • rPolyTensorTmul (M := M0) p (ab ⊗ₜ[ℤ] oneChar) := by
                rw [hch, rPolyTensorTmul_zsmul_right]
              rw [htm, map_zsmul, map_zsmul, map_zsmul, map_zsmul]; congr 1
              clear htm hch ch' ch
              induction ab using TensorProduct.inductionOn with
              | tmul wv mv =>
                let ab' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 2) s)
                    (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := wv ⊗ₜ[ℤ] mv
                let arg : ↥(barBRSummandB MBase (n + 2) s) := ab' ⊗ₜ[ℤ] oneChar
                rw [show rPolyTensorTmul (sh := sh) (M := M0) p ((wv ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar) =
                  rPolyTensorTmul (M := barBRSummandB MBase (n + 2) s) p arg from rfl]
                rw [rPolyTensorMap_tmul]
                dsimp only [arg]
                rw [tensorBMap_tmul, bHom_id_apply]
                conv_lhs => dsimp only [ab']; rw [tensorBMap_tmul]
                simp only [barBRSummandEquiv, LinearEquiv.trans_apply, oneChar]
                let lhsPair : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) t)
                    (MBase (Lib.General.Algebra.Determinantal.barWeight2 t))) :=
                  barWordDiffB n s t wv ⊗ₜ[ℤ] eqToHom (congrArg MBase hw) mv
                rw [show rPolyTensorTmul (sh := sh) (M := barBRSummandB MBase (n + 1) t) p
                    ((barWordDiffB n s t wv ⊗ₜ[ℤ] eqToHom (congrArg MBase hw) mv) ⊗ₜ[ℤ]
                      charModuleBasisR ℤ (-1) 1 PUnit.unit) =
                    rPolyTensorTmul (M := barBRSummandB MBase (n + 1) t) p
                      (lhsPair ⊗ₜ[ℤ] charModuleBasisR ℤ (-1) 1 PUnit.unit) from rfl]
                rw [rPolyTensorCharEquiv_tmul, rPolyTensorCharEquiv_tmul]
                dsimp only [lhsPair, ab']
                rw [rPolyTensorTensorEquiv_apply_tmul, rPolyTensorTensorEquiv_apply_tmul,
                  TensorProduct.congr_tmul, TensorProduct.congr_tmul, TensorProduct.map_tmul]
                have h1 := LinearMap.congr_fun (barWordDiffComp_compat sh n s t) (rPolyTensorTmul p wv)
                have h1' := congrArg (barWordEquiv sh (n + 1) t) h1
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
                  LinearEquiv.apply_symm_apply, rPolyTensorMap_tmul] at h1'
                have h2 := LinearMap.congr_fun (barBRSummandEquiv_cast eM hw) (rPolyTensorTmul 1 mv)
                have h2' := congrArg (eM (Lib.General.Algebra.Determinantal.barWeight2 t)) h2
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
                  LinearEquiv.apply_symm_apply, rPolyTensorMap_tmul] at h2'
                rw [h1', h2']
              | add u v hu hv =>
                let u' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 2) s)
                    (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := u
                let v' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 2) s)
                    (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := v
                rw [show rPolyTensorTmul (sh := sh) (M := M0) p ((u + v) ⊗ₜ[ℤ] oneChar) =
                  rPolyTensorTmul (M := M0) p ((u' + v') ⊗ₜ[ℤ] oneChar) from rfl,
                  rPolyTensorTmul_add_left, map_add, map_add, map_add, map_add, hu, hv]
            | add u v hu hv =>
              have h1 : rPolyTensorTmul (sh := sh) (M := M0) p (u + v) =
                  rPolyTensorTmul (M := M0) p u + rPolyTensorTmul (M := M0) p v := by
                apply rPolyTensor_ext; exact TensorProduct.tmul_add _ u v
              rw [h1, map_add, map_add, map_add, map_add, hu, hv]
          · rw [dite_eq_right hw, dite_eq_right hw, LinearMap.zero_apply, map_zero]
        · by_cases hi : Fin.init s = t
          · subst hi
            simp only [↓reduceDIte, eqToHom_refl, rPolyTensorMap_id, LinearMap.id_comp,
              LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
          · rw [dite_eq_right hi, dite_eq_right hi, LinearMap.zero_apply, map_zero]

end GenericBarBRChainMk

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
