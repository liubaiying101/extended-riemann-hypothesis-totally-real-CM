module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper15b
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section GenericBarBRChainRight

lemma barBRRightMapGen_tmul (sh : MatrixShape) (M : ℕ → ModuleCat.{0} (RPoly sh))
    (act : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M (k + (c.val + 1)) →ₗ[RPoly sh] M k))
    (n : ℕ) (s : Fin (n + 1) → Fin 2)
    (w : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) n (Fin.init s))
    (v : ⋀[RPoly sh]^((s (Fin.last n)).val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)))
    (m : M (Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s) + ((s (Fin.last n)).val + 1))) :
    Lib.General.Algebra.Determinantal.barBRRightMapGen M act n s
      ((w ⊗ₜ[RPoly sh] v : Lib.General.Algebra.Determinantal.barWordMod (RPoly sh) (Fin 2 → RPoly sh) (n + 1) s) ⊗ₜ[RPoly sh] m) =
      ((-1 : ℤ) ^ (n + 1)) • (w ⊗ₜ[RPoly sh] act (s (Fin.last n))
        (Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s)) v m) := by
  change ((-1 : RPoly sh) ^ (n + 1)) •
    ((TensorProduct.map LinearMap.id
      (TensorProduct.lift (act (s (Fin.last n)) (Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s))))).comp
      (TensorProduct.assoc (RPoly sh) _ _ _).toLinearMap) ((w ⊗ₜ[RPoly sh] v) ⊗ₜ[RPoly sh] m) = _
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
    LinearMap.id_apply, TensorProduct.lift.tmul,
    show (-1 : RPoly sh) ^ (n + 1) = (((-1 : ℤ) ^ (n + 1) : ℤ) : RPoly sh) by push_cast; rfl,
    Int.cast_smul_eq_zsmul (RPoly sh)]

lemma barBRRightMap_isBEquivRPoly (sh : MatrixShape)
    (M : ℕ → ModuleCat.{0} (RPoly sh))
    (act : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M (k + (c.val + 1)) →ₗ[RPoly sh] M k))
    (MBase : ℕ → RationalGL2.BMod ℤ)
    (eM : ∀ k, RPolyTensor sh (MBase k) ≃ₗ[RPoly sh] (M k : Type))
    (hact : ∀ (c : Fin 2) (k : ℕ),
      IsBEquivRPoly sh
        (RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1))))
        (MBase k)
        ((eM k).symm.toLinearMap.comp
          ((TensorProduct.lift (act c k)).comp
            ((TensorProduct.congr (barBRStepEquiv sh c) (eM (k + (c.val + 1)))).toLinearMap.comp
              (rPolyTensorTensorEquiv sh (barBRStepB c) (MBase (k + (c.val + 1)))).toLinearMap))))
    (n : ℕ) (s : Fin (n + 1) → Fin 2) :
    IsBEquivRPoly sh (barBRSummandB MBase (n + 1) s) (barBRSummandB MBase n (Fin.init s))
      ((barBRSummandEquiv sh M MBase eM n (Fin.init s)).symm.toLinearMap.comp
        ((Lib.General.Algebra.Determinantal.barBRRightMapGen M act n s).comp
          (barBRSummandEquiv sh M MBase eM (n + 1) s).toLinearMap)) := by
  let c := s (Fin.last n)
  let k := Lib.General.Algebra.Determinantal.barWeight2 (Fin.init s)
  let gCore : RPolyTensor sh
        (RationalGL2.tensorB ℤ (barWordBase n (Fin.init s))
          (RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1))))) →ₗ[RPoly sh]
        RPolyTensor sh (RationalGL2.tensorB ℤ (barWordBase n (Fin.init s)) (MBase k)) :=
    (rPolyTensorTensorEquiv sh (barWordBase n (Fin.init s)) (MBase k)).symm.toLinearMap.comp
      ((TensorProduct.map LinearMap.id
        ((eM k).symm.toLinearMap.comp
          ((TensorProduct.lift (act c k)).comp
            ((TensorProduct.congr (barBRStepEquiv sh c) (eM (k + (c.val + 1)))).toLinearMap.comp
              (rPolyTensorTensorEquiv sh (barBRStepB c) (MBase (k + (c.val + 1)))).toLinearMap)))).comp
        (rPolyTensorTensorEquiv sh (barWordBase n (Fin.init s))
          (RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1))))).toLinearMap)
  have hgCore : IsBEquivRPoly sh _ _ gCore := isBEquivRPoly_tensor_right (hact c k)
  have hassoc : IsBEquivRPoly sh _ _
      (rPolyTensorMap sh (tensorBAssoc ℤ (barWordBase n (Fin.init s))
        (barBRStepB c) (MBase (k + (c.val + 1)))).hom) := isBEquivRPoly_of_map _
  have hinner : IsBEquivRPoly sh _ _
      (((-1 : ℤ) ^ (n + 1)) • (gCore.comp
        (rPolyTensorMap sh (tensorBAssoc ℤ (barWordBase n (Fin.init s))
          (barBRStepB c) (MBase (k + (c.val + 1)))).hom))) :=
    isBEquivRPoly_zsmul _ (isBEquivRPoly_comp hgCore hassoc)
  refine isBEquivRPoly_congr ?_ (isBEquivRPoly_charEquiv (-1) 1 hinner)
  refine LinearMap.ext fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul p m =>
    let M0 : RationalGL2.BMod ℤ := barBRSummandB MBase (n + 1) s
    let oneChar : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
    induction m using TensorProduct.inductionOn with
    | tmul ab ch =>
      let ch' : ℤ := ch
      have hch : ch = ch' • oneChar := by
        dsimp only [oneChar]; rw [charModuleBasisR_apply]; change ch' = ch' • (1 : ℤ); simp
      have htm : rPolyTensorTmul (sh := sh) (M := M0) p (ab ⊗ₜ[ℤ] ch) =
          ch' • rPolyTensorTmul (M := M0) p (ab ⊗ₜ[ℤ] oneChar) := by
        rw [hch, rPolyTensorTmul_zsmul_right]
      rw [htm, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower]
      congr 1
      clear htm hch ch' ch
      induction ab using TensorProduct.inductionOn with
      | tmul wv mv =>
        induction wv using TensorProduct.inductionOn with
        | tmul wv0 sv =>
          let wv' : ↥(barWordBase (n + 1) s) := wv0 ⊗ₜ[ℤ] sv
          let ab' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
              (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := wv' ⊗ₜ[ℤ] mv
          have harg : rPolyTensorTmul (sh := sh) (M := M0) p
                (((wv0 ⊗ₜ[ℤ] sv) ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar) =
              rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar) := rfl
          rw [harg]
          have hR : (barBRSummandEquiv sh M MBase eM n (Fin.init s))
                (((barBRSummandEquiv sh M MBase eM n (Fin.init s)).symm.toLinearMap.comp
                  ((Lib.General.Algebra.Determinantal.barBRRightMapGen M act n s).comp
                    (barBRSummandEquiv sh M MBase eM (n + 1) s).toLinearMap))
                  (rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar))) =
              ((-1 : ℤ) ^ (n + 1)) •
                (barWordEquiv sh n (Fin.init s) (rPolyTensorTmul p wv0) ⊗ₜ[RPoly sh]
                  act c k (barBRStepEquiv sh c (rPolyTensorTmul 1 sv))
                    (eM (k + (c.val + 1)) (rPolyTensorTmul 1 mv))) := by
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
              barBRSummandEquiv, LinearEquiv.trans_apply, oneChar, M0]
            rw [rPolyTensorCharEquiv_tmul]
            dsimp only [ab']
            rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul]
            have hwv : barWordEquiv sh (n + 1) s (rPolyTensorTmul p wv') =
                barWordEquiv sh n (Fin.init s) (rPolyTensorTmul p wv0) ⊗ₜ[RPoly sh]
                  barBRStepEquiv sh c (rPolyTensorTmul 1 sv) :=
              barWordEquiv_tmul_succ sh n s p wv0 sv
            rw [hwv]
            exact barBRRightMapGen_tmul sh M act n s
              (barWordEquiv sh n (Fin.init s) (rPolyTensorTmul p wv0))
              (barBRStepEquiv sh c (rPolyTensorTmul 1 sv))
              (eM (k + (c.val + 1)) (rPolyTensorTmul 1 mv))
          have hL : (barBRSummandEquiv sh M MBase eM n (Fin.init s))
                (((rPolyTensorCharEquiv sh _ (-1) 1).symm.toLinearMap.comp
                  ((((-1 : ℤ) ^ (n + 1)) • (gCore.comp
                    (rPolyTensorMap sh (tensorBAssoc ℤ (barWordBase n (Fin.init s))
                      (barBRStepB c) (MBase (k + (c.val + 1)))).hom))).comp
                    (rPolyTensorCharEquiv sh _ (-1) 1).toLinearMap))
                  (rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar))) =
              ((-1 : ℤ) ^ (n + 1)) •
                (barWordEquiv sh n (Fin.init s) (rPolyTensorTmul p wv0) ⊗ₜ[RPoly sh]
                  act c k (barBRStepEquiv sh c (rPolyTensorTmul 1 sv))
                    (eM (k + (c.val + 1)) (rPolyTensorTmul 1 mv))) := by
            let A0 : RationalGL2.BMod ℤ :=
              RationalGL2.tensorB ℤ (RationalGL2.tensorB ℤ (barWordBase n (Fin.init s)) (barBRStepB c))
                (MBase (k + (c.val + 1)))
            let ab0 : ↥A0 := ab'
            have hchar : rPolyTensorCharEquiv sh A0 (-1) 1
                  (rPolyTensorTmul (M := RationalGL2.tensorB ℤ A0 (RationalGL2.charModule ℤ (-1) 1))
                    p (ab0 ⊗ₜ[ℤ] oneChar)) =
                rPolyTensorTmul (M := A0) p ab0 := rPolyTensorCharEquiv_tmul sh A0 (-1) 1 p ab0
            let sm : ↥(RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1)))) :=
              sv ⊗ₜ[ℤ] mv
            have hass : rPolyTensorMap sh (tensorBAssoc ℤ (barWordBase n (Fin.init s))
                  (barBRStepB c) (MBase (k + (c.val + 1)))).hom
                  (rPolyTensorTmul (M := A0) p ab0) =
                rPolyTensorTmul
                  (M := RationalGL2.tensorB ℤ (barWordBase n (Fin.init s))
                    (RationalGL2.tensorB ℤ (barBRStepB c) (MBase (k + (c.val + 1)))))
                  p (wv0 ⊗ₜ[ℤ] sm) :=
              (rPolyTensorMap_tmul (sh := sh) (tensorBAssoc ℤ (barWordBase n (Fin.init s))
                (barBRStepB c) (MBase (k + (c.val + 1)))).hom p ab0).trans
                (congrArg (rPolyTensorTmul p) (tensorBAssoc_hom_tmul wv0 sv mv))
            simp only [barBRSummandEquiv, LinearEquiv.trans_apply]
            change TensorProduct.congr (barWordEquiv sh n (Fin.init s)) (eM k)
              (rPolyTensorTensorEquiv sh (barWordBase n (Fin.init s)) (MBase k)
                (rPolyTensorCharEquiv sh _ (-1) 1
                  ((rPolyTensorCharEquiv sh _ (-1) 1).symm
                    (((-1 : ℤ) ^ (n + 1)) • gCore (rPolyTensorMap sh
                      (tensorBAssoc ℤ (barWordBase n (Fin.init s)) (barBRStepB c)
                        (MBase (k + (c.val + 1)))).hom
                      (rPolyTensorCharEquiv sh A0 (-1) 1
                        (rPolyTensorTmul (M := RationalGL2.tensorB ℤ A0 (RationalGL2.charModule ℤ (-1) 1))
                          p (ab0 ⊗ₜ[ℤ] oneChar)))))))) = _
            rw [LinearEquiv.apply_symm_apply, hchar, hass, map_zsmul, map_zsmul]
            congr 1
            dsimp only [gCore]
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
            rw [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
            have hsm : rPolyTensorTensorEquiv sh (barBRStepB c) (MBase (k + (c.val + 1)))
                  (rPolyTensorTmul 1 sm) =
                rPolyTensorTmul (M := barBRStepB c) 1 sv ⊗ₜ[RPoly sh]
                  rPolyTensorTmul (M := MBase (k + (c.val + 1))) 1 mv :=
              rPolyTensorTensorEquiv_apply_tmul (barBRStepB c) (MBase (k + (c.val + 1))) 1 sv mv
            simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.congr_tmul,
              LinearEquiv.apply_symm_apply]
            rw [hsm, TensorProduct.congr_tmul, TensorProduct.lift.tmul]
          exact (barBRSummandEquiv sh M MBase eM n (Fin.init s)).injective (hL.trans hR.symm)
        | add u v hu hv =>
          let u' : ↥(barWordBase (n + 1) s) := u
          let v' : ↥(barWordBase (n + 1) s) := v
          let x1 : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
              (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := u' ⊗ₜ[ℤ] mv
          let x2 : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
              (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := v' ⊗ₜ[ℤ] mv
          have hadd : ((u' + v') ⊗ₜ[ℤ] mv : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
              (MBase (Lib.General.Algebra.Determinantal.barWeight2 s)))) = x1 + x2 :=
            TensorProduct.add_tmul u' v' mv
          have h1 : rPolyTensorTmul (sh := sh) (M := M0) p (((u + v) ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar) =
              rPolyTensorTmul (M := M0) p (x1 ⊗ₜ[ℤ] oneChar) +
              rPolyTensorTmul (M := M0) p (x2 ⊗ₜ[ℤ] oneChar) := by
            have h0 : rPolyTensorTmul (sh := sh) (M := M0) p (((u + v) ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar) =
                rPolyTensorTmul (M := M0) p ((x1 + x2) ⊗ₜ[ℤ] oneChar) :=
              congrArg (fun a ↦ rPolyTensorTmul (M := M0) p (a ⊗ₜ[ℤ] oneChar)) hadd
            exact h0.trans (rPolyTensorTmul_add_left p x1 x2 oneChar)
          rw [h1, map_add, map_add, hu, hv]
      | add u v hu hv =>
        let u' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
            (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := u
        let v' : ↥(RationalGL2.tensorB ℤ (barWordBase (n + 1) s)
            (MBase (Lib.General.Algebra.Determinantal.barWeight2 s))) := v
        rw [show rPolyTensorTmul (sh := sh) (M := M0) p ((u + v) ⊗ₜ[ℤ] oneChar) =
          rPolyTensorTmul (M := M0) p ((u' + v') ⊗ₜ[ℤ] oneChar) from rfl,
          rPolyTensorTmul_add_left, map_add, map_add, hu, hv]
    | add u v hu hv =>
      have h1 : rPolyTensorTmul (sh := sh) (M := M0) p (u + v) =
          rPolyTensorTmul (M := M0) p u + rPolyTensorTmul (M := M0) p v := by
        apply rPolyTensor_ext; exact TensorProduct.tmul_add _ u v
      rw [h1, map_add, map_add, hu, hv]
  | hadd u v hu hv =>
    rw [map_add, map_add, hu, hv]

end GenericBarBRChainRight

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
