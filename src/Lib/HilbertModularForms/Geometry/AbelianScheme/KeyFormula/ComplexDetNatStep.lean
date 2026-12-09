module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.FieldComplexDetEval
import Mathlib.Tactic.Lemma

/-!
# Naturality of `stepDetIso` and `complexDetIso` (Link 6)

Proves `complexDetIso_naturality`: for any isomorphism `e : BoundedComplexEquiv C₁ C₂` of
bounded complexes of finite-dimensional `K`-vector spaces, `complexDetIso` commutes with the
induced equivalences `evenTensorEquiv` and `oddTensorEquiv` on `detC` and `detH`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

lemma detLineSubsingletonEquiv_naturality {K M₁ M₂ : Type} [Field K]
    [AddCommGroup M₁] [Module K M₁] [Subsingleton M₁]
    [AddCommGroup M₂] [Module K M₂] [Subsingleton M₂]
    (e : M₁ ≃ₗ[K] M₂) (x : detLine K M₁) :
    detLineSubsingletonEquiv (K := K) (detLineEquiv e x) =
      detLineSubsingletonEquiv (K := K) x := by
  let L₁ : detLine K M₁ →ₗ[K] K :=
    (detLineSubsingletonEquiv (K := K)).toLinearMap.comp (detLineEquiv e).toLinearMap
  let L₂ : detLine K M₁ →ₗ[K] K := (detLineSubsingletonEquiv (K := K)).toLinearMap
  change L₁ x = L₂ x
  refine LinearMap.congr_fun (LinearMap.ext_on_range (exteriorPower.ιMulti_span K _ M₁) fun v ↦ ?_) x
  change detLineSubsingletonEquiv (K := K) (detLineEquiv e (exteriorPower.ιMulti K _ v)) =
    detLineSubsingletonEquiv (K := K) (exteriorPower.ιMulti K _ v)
  rw [detLineEquiv_ιMulti, detLineSubsingletonEquiv_ιMulti, detLineSubsingletonEquiv_ιMulti]

lemma stepDetIso_naturality {K : Type} [Field K] {N : ℕ} {C₁ C₂ : BoundedComplex K N}
    [∀ k, Module.Finite K (C₁.obj k)] [∀ k, Module.Finite K (C₂.obj k)]
    (e : BoundedComplexEquiv C₁ C₂) :
    ∀ m : ℕ,
      let eEvC := evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) m
      let eOdC := oddTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) m
      let eEvH := evenTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) m
      let eOdH := oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) m
      let eBm := detLineEquiv (e.bEquiv m)
      if hm : Even m then
        ∀ x : (evenTensor K (detC C₁) m ⊗[K] oddTensor K (detH C₁) m) ⊗[K] detB C₁ m,
          TensorProduct.congr eOdC eEvH (stepDetIsoEven C₁ hm x) =
            stepDetIsoEven C₂ hm (TensorProduct.congr (TensorProduct.congr eEvC eOdH) eBm x)
      else
        ∀ x : evenTensor K (detC C₁) m ⊗[K] oddTensor K (detH C₁) m,
          TensorProduct.congr (TensorProduct.congr eOdC eEvH) eBm (stepDetIsoOdd C₁ hm x) =
            stepDetIsoOdd C₂ hm (TensorProduct.congr eEvC eOdH x) := by
  intro m
  induction m with
  | zero =>
    have h0e : Even (0 : ℕ) := Nat.even_iff.mpr rfl
    rw [dite_eq_left_of_eq_true (eq_true h0e)]
    have : Subsingleton (C₁.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    have : Subsingleton (C₂.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul ab b0 =>
      let ab' : K ⊗[K] K := ab
      change TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K)
          (stepDetIsoEven C₁ h0e (ab ⊗ₜ b0)) =
        stepDetIsoEven C₂ h0e (TensorProduct.congr
          (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K))
          (detLineEquiv (e.bEquiv 0)) (ab ⊗ₜ b0))
      have hL1 := congrArg (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K))
        (stepDetIsoEven_zero C₁ (ab ⊗ₜ b0))
      have hR1 := congrArg (stepDetIsoEven C₂ h0e) (TensorProduct.congr_tmul
        (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K))
        (detLineEquiv (e.bEquiv 0)) ab' b0)
      have hR2 := stepDetIsoEven_zero C₂
        (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K) ab' ⊗ₜ
          detLineEquiv (e.bEquiv 0) b0)
      refine hL1.trans (Eq.trans ?_ (hR1.trans hR2).symm)
      have hL2 := (TensorProduct.congr_tmul (LinearEquiv.refl K (K ⊗[K] K))
        (detLineSubsingletonEquiv (K := K)) ab' b0).trans (by rw [LinearEquiv.refl_apply])
      have hR3 := (TensorProduct.congr_tmul (LinearEquiv.refl K (K ⊗[K] K))
        (detLineSubsingletonEquiv (K := K))
        (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K) ab')
        (detLineEquiv (e.bEquiv 0) b0)).trans
        (by rw [LinearEquiv.refl_apply, detLineSubsingletonEquiv_naturality])
      have hMid : TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K)
            (TensorProduct.rid K (K ⊗[K] K) (ab' ⊗ₜ[K] detLineSubsingletonEquiv (K := K) b0)) =
          TensorProduct.rid K (K ⊗[K] K)
            (TensorProduct.congr (LinearEquiv.refl K K) (LinearEquiv.refl K K) ab' ⊗ₜ[K]
              detLineSubsingletonEquiv (K := K) b0) := by
        rw [TensorProduct.rid_tmul, TensorProduct.rid_tmul, LinearEquiv.map_smul]
      exact (congrArg _ (congrArg _ hL2)).trans (hMid.trans (congrArg _ hR3.symm))
    | add x₁ x₂ h₁ h₂ =>
      rw [LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add, h₁, h₂]
  | succ m ih =>
    by_cases hm : Even m
    · have hmO : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
      have hm1E : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
      rw [dite_eq_left_of_eq_true (eq_true hm)] at ih
      rw [dite_eq_right_of_eq_false (eq_false hm1E)]
      have hdeg_inv : ∀ c : detC C₁ m,
          TensorProduct.congr
            (TensorProduct.congr (detLineEquiv (e.bEquiv m)) (detLineEquiv (e.hEquiv m)))
            (detLineEquiv (e.bEquiv (m + 1))) ((degreeDetIso C₁ m).symm c) =
          (degreeDetIso C₂ m).symm (detLineEquiv (e.objEquiv m) c) := by
        intro c
        apply (degreeDetIso C₂ m).injective
        rw [LinearEquiv.apply_symm_apply, ← degreeDetIso_naturality e m,
          LinearEquiv.apply_symm_apply]
      intro x
      let eEvC1 := castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm :
        ModuleCat.of K (evenTensor K (detC C₁) m ⊗[K] detC C₁ m) = evenTensor K (detC C₁) (m + 1))
      let eOdH1 := castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm :
        oddTensor K (detH C₁) m = oddTensor K (detH C₁) (m + 1))
      rw [← (TensorProduct.congr eEvC1 eOdH1).apply_symm_apply x]
      generalize (TensorProduct.congr eEvC1 eOdH1).symm x = y
      induction y using TensorProduct.inductionOn with
      | tmul ac oh =>
        induction ac using TensorProduct.inductionOn with
        | tmul ec cm =>
          rw [TensorProduct.congr_tmul, stepDetIsoOdd_succ C₁ hm, TensorProduct.congr_tmul]
          have hEvC : evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) (m + 1) (eEvC1 (ec ⊗ₜ cm)) =
              castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm)
                (evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) m ec ⊗ₜ detLineEquiv (e.objEquiv m) cm) := by
            dsimp only [evenTensorEquiv, eEvC1]; rw [dite_eq_left_of_eq_true (eq_true hm)]
            simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul]
          have hOdH : oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) (m + 1) (eOdH1 oh) =
              castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm)
                (oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) m oh) := by
            dsimp only [oddTensorEquiv, eOdH1]; rw [dite_eq_right_of_eq_false (eq_false hmO)]
            simp only [LinearEquiv.trans_apply, castModR_trans_cancel]
          rw [hEvC, hOdH, stepDetIsoOdd_succ C₂ hm]
          generalize hinv : (degreeDetIso C₁ m).symm cm = u
          have hu : (degreeDetIso C₂ m).symm (detLineEquiv (e.objEquiv m) cm) =
              TensorProduct.congr
                (TensorProduct.congr (detLineEquiv (e.bEquiv m)) (detLineEquiv (e.hEquiv m)))
                (detLineEquiv (e.bEquiv (m + 1))) u := by rw [← hinv, hdeg_inv]
          rw [hu]
          clear hinv hu
          induction u using TensorProduct.inductionOn with
          | tmul bh b1 =>
            induction bh using TensorProduct.inductionOn with
            | tmul bm hm' =>
              simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
                TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul,
                LinearEquiv.trans_apply]
              have hih := ih ((ec ⊗ₜ oh) ⊗ₜ bm)
              simp only [TensorProduct.congr_tmul] at hih
              rw [← hih]
              generalize stepDetIsoEven C₁ hm ((ec ⊗ₜ oh) ⊗ₜ bm) = w
              induction w using TensorProduct.inductionOn with
              | tmul oc eh =>
                simp only [TensorProduct.congr_tmul, TensorProduct.assoc_tmul]
                dsimp only [oddTensorEquiv, evenTensorEquiv]
                rw [dite_eq_right_of_eq_false (eq_false hmO), dite_eq_left_of_eq_true (eq_true hm)]
                simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
                  castModR_trans_cancel, TensorProduct.congr_tmul]
              | add w₁ w₂ hw₁ hw₂ =>
                simp only [TensorProduct.add_tmul, LinearEquiv.map_add, hw₁, hw₂]
            | add u₁ u₂ h₁ h₂ =>
              simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, LinearEquiv.map_add]
              exact congrArg₂ (· + ·) h₁ h₂
          | add u₁ u₂ h₁ h₂ =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, LinearEquiv.map_add]
            exact congrArg₂ (· + ·) h₁ h₂
        | add a₁ a₂ h₁ h₂ =>
          simp only [TensorProduct.add_tmul, LinearEquiv.map_add, h₁, h₂]
      | add y₁ y₂ h₁ h₂ => simp only [LinearEquiv.map_add, h₁, h₂]
    · have hmO : Odd m := Nat.not_even_iff_odd.mp hm
      have hm1E : Even (m + 1) := hmO.add_one
      rw [dite_eq_right_of_eq_false (eq_false hm)] at ih
      rw [dite_eq_left_of_eq_true (eq_true hm1E)]
      intro x
      let eEvC1 := castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm :
        evenTensor K (detC C₁) m = evenTensor K (detC C₁) (m + 1))
      let eOdH1 := castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
        ModuleCat.of K (oddTensor K (detH C₁) m ⊗[K] detH C₁ m) = oddTensor K (detH C₁) (m + 1))
      rw [← (TensorProduct.congr (TensorProduct.congr eEvC1 eOdH1) (LinearEquiv.refl K _)).apply_symm_apply x]
      generalize (TensorProduct.congr (TensorProduct.congr eEvC1 eOdH1) (LinearEquiv.refl K _)).symm x = y
      induction y using TensorProduct.inductionOn with
      | tmul ah b1 =>
        induction ah using TensorProduct.inductionOn with
        | tmul ec ohh =>
          induction ohh using TensorProduct.inductionOn with
          | tmul oh hm' =>
            rw [TensorProduct.congr_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
              stepDetIsoEven_succ C₁ hm, TensorProduct.congr_tmul, TensorProduct.congr_tmul,
              TensorProduct.congr_tmul]
            have hEvC : evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) (m + 1) (eEvC1 ec) =
                castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm)
                  (evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) m ec) := by
              dsimp only [evenTensorEquiv, eEvC1]; rw [dite_eq_right_of_eq_false (eq_false hm)]
              simp only [LinearEquiv.trans_apply, castModR_trans_cancel]
            have hOdH : oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) (m + 1) (eOdH1 (oh ⊗ₜ hm')) =
                castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm)
                  (oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) m oh ⊗ₜ detLineEquiv (e.hEquiv m) hm') := by
              dsimp only [oddTensorEquiv, eOdH1]; rw [dite_eq_left_of_eq_true (eq_true hmO)]
              simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul]
            rw [hEvC, hOdH, stepDetIsoEven_succ C₂ hm]
            have hih := ih (ec ⊗ₜ oh)
            simp only [TensorProduct.congr_tmul] at hih
            rw [← hih]
            generalize stepDetIsoOdd C₁ hm (ec ⊗ₜ oh) = z
            induction z using TensorProduct.inductionOn with
            | tmul ce bm =>
              induction ce using TensorProduct.inductionOn with
              | tmul oc eh =>
                simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
                  TensorProduct.assoc_tmul, TensorProduct.comm_tmul, TensorProduct.assoc_symm_tmul]
                dsimp only [oddTensorEquiv, evenTensorEquiv]
                rw [dite_eq_left_of_eq_true (eq_true hmO), dite_eq_right_of_eq_false (eq_false hm)]
                simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
                  castModR_trans_cancel, TensorProduct.congr_tmul]
                have hd := degreeDetIso_naturality e m ((bm ⊗ₜ hm') ⊗ₜ b1)
                simp only [TensorProduct.congr_tmul] at hd
                rw [hd]
              | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, LinearEquiv.map_add, h₁, h₂]
            | add z₁ z₂ h₁ h₂ => simp only [TensorProduct.add_tmul, LinearEquiv.map_add, h₁, h₂]
          | add h₁ h₂ ih₁ ih₂ =>
            simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, LinearEquiv.map_add, ih₁, ih₂]
        | add a₁ a₂ h₁ h₂ => simp only [TensorProduct.add_tmul, LinearEquiv.map_add, h₁, h₂]
      | add y₁ y₂ h₁ h₂ => simp only [LinearEquiv.map_add, h₁, h₂]

/-- **Naturality of `complexDetIso`:** any isomorphism `e : BoundedComplexEquiv C₁ C₂` commutes
with `complexDetIso`. -/
theorem complexDetIso_naturality {K : Type} [Field K] {N : ℕ} {C₁ C₂ : BoundedComplex K N}
    [∀ k, Module.Finite K (C₁.obj k)] [∀ k, Module.Finite K (C₂.obj k)]
    (e : BoundedComplexEquiv C₁ C₂)
    (z : evenTensor K (detC C₁) N ⊗[K] oddTensor K (detH C₁) N) :
    TensorProduct.congr
        (oddTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) N)
        (evenTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) N)
        (complexDetIso C₁ z) =
      complexDetIso C₂
        (TensorProduct.congr
          (evenTensorEquiv (fun k ↦ detLineEquiv (e.objEquiv k)) N)
          (oddTensorEquiv (fun k ↦ detLineEquiv (e.hEquiv k)) N) z) := by
  have : Subsingleton (C₁.obj N) := C₁.subsingleton_ge N le_rfl
  have : Subsingleton (C₁.B N) := Subtype.val_injective.subsingleton
  have : Subsingleton (C₂.obj N) := C₂.subsingleton_ge N le_rfl
  have : Subsingleton (C₂.B N) := Subtype.val_injective.subsingleton
  have hstep := stepDetIso_naturality e N
  by_cases hN : Even N
  · rw [dite_eq_left_of_eq_true (eq_true hN)] at hstep
    have hBN : detLineEquiv (e.bEquiv N) ((detLineSubsingletonEquiv (K := K)).symm 1) =
        (detLineSubsingletonEquiv (K := K)).symm 1 := by
      apply (detLineSubsingletonEquiv (K := K)).injective
      rw [detLineSubsingletonEquiv_naturality, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    rw [complexDetIso_even C₁ hN, complexDetIso_even C₂ hN]
    have hs := hstep (z ⊗ₜ (detLineSubsingletonEquiv (K := K)).symm 1)
    rw [TensorProduct.congr_tmul, hBN] at hs
    exact hs
  · rw [dite_eq_right_of_eq_false (eq_false hN)] at hstep
    rw [complexDetIso_odd C₁ hN, complexDetIso_odd C₂ hN, ← hstep z]
    generalize stepDetIsoOdd C₁ hN z = w
    induction w using TensorProduct.inductionOn with
    | tmul ce bN =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        TensorProduct.rid_tmul, detLineSubsingletonEquiv_naturality, LinearEquiv.map_smul]
    | add w₁ w₂ h₁ h₂ => simp only [LinearEquiv.map_add, h₁, h₂]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
