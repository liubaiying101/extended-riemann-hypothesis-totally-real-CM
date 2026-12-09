module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper16b
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper8

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section GenericBarBRChainMap

def mkBarBRRPolyBChainMap (sh : MatrixShape)
    {M₁ M₂ : ℕ → ModuleCat.{0} (RPoly sh)}
    {act₁ : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M₁ (k + (c.val + 1)) →ₗ[RPoly sh] M₁ k)}
    {act₂ : ∀ (c : Fin 2) (k : ℕ),
      ⋀[RPoly sh]^(c.val + 1) (Module.Dual (RPoly sh) (Fin 2 → RPoly sh)) →ₗ[RPoly sh]
        (M₂ (k + (c.val + 1)) →ₗ[RPoly sh] M₂ k)}
    {d1₁ : M₁ 2 →ₗ[RPoly sh] ⋀[RPoly sh]^2 (Fin 2 → RPoly sh)}
    {d1₂ : M₂ 2 →ₗ[RPoly sh] ⋀[RPoly sh]^2 (Fin 2 → RPoly sh)}
    {hcomp₁ hcomp₂}
    {MBase₁ MBase₂ : ℕ → RationalGL2.BMod ℤ}
    {eM₁ : ∀ k, RPolyTensor sh (MBase₁ k) ≃ₗ[RPoly sh] (M₁ k : Type)}
    {eM₂ : ∀ k, RPolyTensor sh (MBase₂ k) ≃ₗ[RPoly sh] (M₂ k : Type)}
    {hd1₁ hd1₂ hact₁ hact₂}
    (g : ∀ k : ℕ, M₁ k →ₗ[RPoly sh] M₂ k)
    (φ : (mkBarBRRPolyBChain sh M₁ act₁ d1₁ hcomp₁ MBase₁ eM₁ hd1₁ hact₁).C ⟶
      (mkBarBRRPolyBChain sh M₂ act₂ d1₂ hcomp₂ MBase₂ eM₂ hd1₂ hact₂).C)
    (hφ0 : (φ.f 0).hom = LinearMap.id)
    (hφs : ∀ (n : ℕ) (s : Fin n → Fin 2) (x : _),
      ((φ.f (n + 1)).hom x) s =
        TensorProduct.map LinearMap.id (g (Lib.General.Algebra.Determinantal.barWeight2 s)) (x s))
    (hg : ∀ k : ℕ, IsBEquivRPoly sh (MBase₁ k) (MBase₂ k)
      ((eM₂ k).symm.toLinearMap.comp ((g k).comp (eM₁ k).toLinearMap))) :
    RPolyBChainMap
      (mkBarBRRPolyBChain sh M₁ act₁ d1₁ hcomp₁ MBase₁ eM₁ hd1₁ hact₁)
      (mkBarBRRPolyBChain sh M₂ act₂ d1₂ hcomp₂ MBase₂ eM₂ hd1₂ hact₂) where
  f := φ
  equiv q := by
    cases q with
    | zero =>
      refine isBEquivRPoly_congr ?_ (isBEquivRPoly_of_map (𝟙 (RationalGL2.trivialB ℤ)))
      refine LinearMap.ext fun x ↦ ?_
      change rPolyTensorMap sh (𝟙 (RationalGL2.trivialB ℤ)) x =
        (barBREquiv sh M₂ MBase₂ eM₂ 0).symm ((φ.f 0).hom (barBREquiv sh M₁ MBase₁ eM₁ 0 x))
      rw [rPolyTensorMap_id, LinearMap.id_apply, hφ0]
      change x = (barBREquiv sh M₁ MBase₁ eM₁ 0).symm (barBREquiv sh M₁ MBase₁ eM₁ 0 x)
      exact (LinearEquiv.symm_apply_apply (barBREquiv sh M₁ MBase₁ eM₁ 0) x).symm
    | succ n =>
      refine isBEquivRPoly_pi _ _ _ fun s t ↦ ?_
      by_cases hst : s = t
      · subst hst
        refine isBEquivRPoly_congr ?_
          (isBEquivRPoly_charEquiv (-1) 1
            (isBEquivRPoly_tensor_right (hg (Lib.General.Algebra.Determinantal.barWeight2 s))))
        refine LinearMap.ext fun y ↦ ?_
        apply (barBRSummandEquiv sh M₂ MBase₂ eM₂ n s).injective
        induction y using rPolyTensor_induction with
        | htmul p m =>
          let M0 := barBRSummandB MBase₁ n s
          let oneChar : ↥(RationalGL2.charModule ℤ (-1) 1) := charModuleBasisR ℤ (-1) 1 PUnit.unit
          induction m using TensorProduct.inductionOn with
          | tmul ab ch =>
            let ch' : ℤ := ch
            have hch : ch = ch' • oneChar := by
              dsimp only [oneChar]; rw [charModuleBasisR_apply]; change ch' = ch' • (1 : ℤ); simp
            have htm : rPolyTensorTmul (sh := sh) (M := M0) p (ab ⊗ₜ[ℤ] ch) =
                ch' • rPolyTensorTmul (M := M0) p (ab ⊗ₜ[ℤ] oneChar) := by
              rw [hch, rPolyTensorTmul_zsmul_right]
            rw [htm, LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, map_zsmul, map_zsmul]
            congr 1
            clear htm hch ch' ch
            induction ab using TensorProduct.inductionOn with
            | tmul wv mv =>
              let ab' : ↥(RationalGL2.tensorB ℤ (barWordBase n s)
                  (MBase₁ (Lib.General.Algebra.Determinantal.barWeight2 s))) := wv ⊗ₜ[ℤ] mv
              rw [show rPolyTensorTmul (sh := sh) (M := M0) p ((wv ⊗ₜ[ℤ] mv) ⊗ₜ[ℤ] oneChar) =
                rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar) from rfl]
              have hR : barBRSummandEquiv sh M₂ MBase₂ eM₂ n s
                    ((rPolyTensorMap sh (piBProj ℤ (fun s : Fin n → Fin 2 ↦ barBRSummandB MBase₂ n s) s) ∘ₗ
                      (((mkBarBRRPolyBChain sh M₂ act₂ d1₂ hcomp₂ MBase₂ eM₂ hd1₂ hact₂).equiv (n + 1)).symm.toLinearMap ∘ₗ
                        (φ.f (n + 1)).hom ∘ₗ
                        ((mkBarBRRPolyBChain sh M₁ act₁ d1₁ hcomp₁ MBase₁ eM₁ hd1₁ hact₁).equiv (n + 1)).toLinearMap) ∘ₗ
                      rPolyTensorMap sh (piBSingle ℤ (fun s : Fin n → Fin 2 ↦ barBRSummandB MBase₁ n s) s))
                      (rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar))) =
                  barWordEquiv sh n s (rPolyTensorTmul p wv) ⊗ₜ[RPoly sh]
                    g (Lib.General.Algebra.Determinantal.barWeight2 s) (eM₁ _ (rPolyTensorTmul 1 mv)) := by
                let x1 : ↑((mkBarBRRPolyBChain sh M₁ act₁ d1₁ hcomp₁ MBase₁ eM₁ hd1₁ hact₁).C.X (n + 1)) :=
                  barBREquiv sh M₁ MBase₁ eM₁ (n + 1)
                    (rPolyTensorMap sh (piBSingle ℤ _ s)
                      (rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar)))
                let y2 : ↑(Lib.General.Algebra.Determinantal.barBRObjGen (RPoly sh) (Fin 2 → RPoly sh) M₂ (n + 1)) :=
                  (φ.f (n + 1)).hom x1
                change barBRSummandEquiv sh M₂ MBase₂ eM₂ n s
                  (rPolyTensorMap sh (piBProj ℤ _ s)
                    ((barBREquiv sh M₂ MBase₂ eM₂ (n + 1)).symm y2)) = _
                rw [barBREquiv_proj sh M₂ MBase₂ eM₂ n s, LinearEquiv.apply_symm_apply]
                change ((φ.f (n + 1)).hom x1) s = _
                rw [hφs]
                dsimp only [x1]
                simp only [barBREquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
                  rPolyTensorPiEquiv_apply_single_same, barBRSummandEquiv, oneChar, M0]
                rw [rPolyTensorCharEquiv_tmul]
                dsimp only [ab']
                simp only [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.congr_tmul,
                  TensorProduct.map_tmul, LinearMap.id_apply]
              have hL : barBRSummandEquiv sh M₂ MBase₂ eM₂ n s
                    (((rPolyTensorCharEquiv sh _ (-1) 1).symm.toLinearMap ∘ₗ
                      ((rPolyTensorTensorEquiv sh _ _).symm.toLinearMap ∘ₗ
                        (TensorProduct.map LinearMap.id
                          ((eM₂ (Lib.General.Algebra.Determinantal.barWeight2 s)).symm.toLinearMap ∘ₗ
                            g (Lib.General.Algebra.Determinantal.barWeight2 s) ∘ₗ
                            (eM₁ (Lib.General.Algebra.Determinantal.barWeight2 s)).toLinearMap) ∘ₗ
                          (rPolyTensorTensorEquiv sh _ _).toLinearMap)) ∘ₗ
                      (rPolyTensorCharEquiv sh _ (-1) 1).toLinearMap)
                      (rPolyTensorTmul (M := M0) p (ab' ⊗ₜ[ℤ] oneChar))) =
                  barWordEquiv sh n s (rPolyTensorTmul p wv) ⊗ₜ[RPoly sh]
                    g (Lib.General.Algebra.Determinantal.barWeight2 s) (eM₁ _ (rPolyTensorTmul 1 mv)) := by
                simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, barBRSummandEquiv,
                  LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, oneChar, M0]
                rw [rPolyTensorCharEquiv_tmul]
                dsimp only [ab']
                simp only [rPolyTensorTensorEquiv_apply_tmul, TensorProduct.map_tmul,
                  LinearMap.id_apply, TensorProduct.congr_tmul, LinearMap.comp_apply,
                  LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
              exact hL.trans hR.symm
            | add u v hu hv =>
              let u' : ↥(RationalGL2.tensorB ℤ (barWordBase n s)
                  (MBase₁ (Lib.General.Algebra.Determinantal.barWeight2 s))) := u
              let v' : ↥(RationalGL2.tensorB ℤ (barWordBase n s)
                  (MBase₁ (Lib.General.Algebra.Determinantal.barWeight2 s))) := v
              rw [show rPolyTensorTmul (sh := sh) (M := M0) p ((u + v) ⊗ₜ[ℤ] oneChar) =
                rPolyTensorTmul (M := M0) p ((u' + v') ⊗ₜ[ℤ] oneChar) from rfl,
                rPolyTensorTmul_add_left]
              simp only [map_add]; rw [hu, hv]
          | add u v hu hv =>
            have h1 : rPolyTensorTmul (sh := sh) (M := M0) p (u + v) =
                rPolyTensorTmul (M := M0) p u + rPolyTensorTmul (M := M0) p v := by
              apply rPolyTensor_ext; exact TensorProduct.tmul_add _ u v
            rw [h1]; simp only [map_add]; rw [hu, hv]
        | hadd u v hu hv => simp only [map_add]; rw [hu, hv]
      · refine isBEquivRPoly_congr ?_ (isBEquivRPoly_zero sh _ _)
        refine LinearMap.ext fun y ↦ ?_
        apply (barBRSummandEquiv sh M₂ MBase₂ eM₂ n t).injective
        let x1 : ↑((mkBarBRRPolyBChain sh M₁ act₁ d1₁ hcomp₁ MBase₁ eM₁ hd1₁ hact₁).C.X (n + 1)) :=
          barBREquiv sh M₁ MBase₁ eM₁ (n + 1) (rPolyTensorMap sh (piBSingle ℤ _ s) y)
        let y2 : ↑(Lib.General.Algebra.Determinantal.barBRObjGen (RPoly sh) (Fin 2 → RPoly sh) M₂ (n + 1)) :=
          (φ.f (n + 1)).hom x1
        change 0 = barBRSummandEquiv sh M₂ MBase₂ eM₂ n t
          (rPolyTensorMap sh (piBProj ℤ _ t)
            ((barBREquiv sh M₂ MBase₂ eM₂ (n + 1)).symm y2))
        rw [barBREquiv_proj sh M₂ MBase₂ eM₂ n t, LinearEquiv.apply_symm_apply]
        change 0 = ((φ.f (n + 1)).hom x1) t
        rw [hφs]
        dsimp only [x1]
        simp only [barBREquiv, LinearEquiv.trans_apply, LinearEquiv.piCongrRight_apply,
          rPolyTensorPiEquiv_apply_single_ne sh _ hst, map_zero]

end GenericBarBRChainMap

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
