module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.ComplexDetNaturality
import Mathlib.Tactic.Lemma

/-!
# Evaluation Lemmas for `stepDetIso` and `complexDetIso` (Link 6)

Packages the `stepLhs`/`stepRhs` casts into `stepDetIsoEven` and `stepDetIsoOdd` and proves
clean one-step evaluation formulas so `ComplexDetNatStep` and `DvrComplexDetStep` never need
to unfold `stepDetIso` or manipulate `ModuleCat.of` casts directly.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

variable {K : Type} [Field K] {N : ℕ} (C : BoundedComplex K N) [∀ k, Module.Finite K (C.obj k)]

/-- Unwrapped `stepDetIso C m` for even `m`. -/
def stepDetIsoEven {m : ℕ} (hm : Even m) :
    ((evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ⊗[K] detB C m) ≃ₗ[K]
      (oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) :=
  (castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd hm h :
      stepLhs C m = ModuleCat.of K _).symm).trans <|
    (stepDetIso C m).trans
      (castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hm) :
        stepRhs C m = ModuleCat.of K _).symm).symm

/-- Unwrapped `stepDetIso C m` for non-even (odd) `m`. -/
def stepDetIsoOdd {m : ℕ} (hm : ¬ Even m) :
    (evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ≃ₗ[K]
      ((oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) ⊗[K] detB C m) :=
  (castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h hm :
      stepLhs C m = ModuleCat.of K _).symm).trans <|
    (stepDetIso C m).trans
      (castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.not_even_iff_odd.mp hm) h :
        stepRhs C m = ModuleCat.of K _).symm).symm

private lemma castMod_castFromOf_eq {M : Type} [AddCommGroup M] [Module K M]
    {X : ModuleCat.{0} K} (h : X = ModuleCat.of K M) (x : M) :
    castMod h (castFromOf h.symm x) = x := by
  subst h; rfl

private lemma castFromOf_symm_castMod_eq {M : Type} [AddCommGroup M] [Module K M]
    {X : ModuleCat.{0} K} (h : X = ModuleCat.of K M) (x : M) :
    (castFromOf h.symm).symm (castMod h.symm x) = x := by
  subst h; rfl

private lemma trans_castMod_eq_trans_castFromOf {A B : Type} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {X Y : ModuleCat.{0} K}
    (hX : X = ModuleCat.of K A) (hY : Y = ModuleCat.of K B) (e : X ≃ₗ[K] Y) (x : A) :
    (((castMod hX.symm).trans (e.trans (castMod hY)) : A ≃ₗ[K] B)) x =
      ((castFromOf hX.symm).trans (e.trans (castFromOf hY.symm).symm)) x := by
  subst hX; subst hY; rfl

lemma stepDetIsoEven_zero
    (x : (evenTensor K (detC C) 0 ⊗[K] oddTensor K (detH C) 0) ⊗[K] detB C 0) :
    have : Subsingleton (C.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    stepDetIsoEven C (m := 0) (Nat.even_iff.mpr rfl) x =
      (TensorProduct.rid K (K ⊗[K] K))
        ((TensorProduct.congr (LinearEquiv.refl K (K ⊗[K] K)) (detLineSubsingletonEquiv (K := K))) x) := by
  have : Subsingleton (C.B 0) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  dsimp only [stepDetIsoEven, stepDetIso]
  have h0e : Even (0 : ℕ) := Nat.even_iff.mpr rfl
  have h0o : ¬ Odd (0 : ℕ) := Nat.not_odd_iff_even.mpr h0e
  change (castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h h0o : stepRhs C 0 = ModuleCat.of K (K ⊗[K] K)).symm).symm
      (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h h0o : stepRhs C 0 = ModuleCat.of K (K ⊗[K] K)).symm
        ((TensorProduct.rid K (K ⊗[K] K))
          ((TensorProduct.congr (LinearEquiv.refl K (K ⊗[K] K)) (detLineSubsingletonEquiv (K := K)))
            (castMod (ite_eq_left_iff.mpr fun h ↦ absurd h0e h : stepLhs C 0 = ModuleCat.of K ((K ⊗[K] K) ⊗[K] detB C 0))
              (castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd h0e h : stepLhs C 0 = ModuleCat.of K ((K ⊗[K] K) ⊗[K] detB C 0)).symm x))))) = _
  have hL := castMod_castFromOf_eq
    (ite_eq_left_iff.mpr fun h ↦ absurd h0e h :
      stepLhs C 0 = ModuleCat.of K ((K ⊗[K] K) ⊗[K] detB C 0)) x
  exact (castFromOf_symm_castMod_eq
    (ite_eq_right_iff.mpr fun h ↦ absurd h h0o :
      stepRhs C 0 = ModuleCat.of K (K ⊗[K] K)) _).trans (congrArg _ (congrArg _ hL))

lemma stepDetIsoOdd_succ {m : ℕ} (hm : Even m)
    (ec : evenTensor K (detC C) m) (cm : detC C m) (oh : oddTensor K (detH C) m) :
    have hmO : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
    have hm1E : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
    let eEvC := castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm :
      ModuleCat.of K (evenTensor K (detC C) m ⊗[K] detC C m) = evenTensor K (detC C) (m + 1))
    let eOdH := castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm :
      oddTensor K (detH C) m = oddTensor K (detH C) (m + 1))
    let eOdC := castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm :
      oddTensor K (detC C) m = oddTensor K (detC C) (m + 1))
    let eEvH := castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm :
      ModuleCat.of K (evenTensor K (detH C) m ⊗[K] detH C m) = evenTensor K (detH C) (m + 1))
    stepDetIsoOdd C hm1E (eEvC (ec ⊗ₜ[K] cm) ⊗ₜ[K] eOdH oh) =
      TensorProduct.congr (TensorProduct.congr eOdC eEvH) (LinearEquiv.refl K (detB C (m + 1)))
        ((TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _))
          ((TensorProduct.congr
            ((TensorProduct.assoc K _ _ _).symm.trans
              (TensorProduct.congr (stepDetIsoEven C hm) (LinearEquiv.refl K _)))
            (LinearEquiv.refl K _))
            ((TensorProduct.assoc K _ _ _).symm
              ((TensorProduct.assoc K _ _ _).symm
                ((TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _))
                  ((TensorProduct.assoc K _ _ _)
                    ((ec ⊗ₜ[K] (degreeDetIso C m).symm cm) ⊗ₜ[K] oh))))))) := by
  have hmO : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
  have hm1O : Odd (m + 1) := hm.add_one
  have hm1E : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm1O
  have hStep : ((castMod (ite_eq_left_iff.mpr fun h ↦ absurd hm h : stepLhs C m = ModuleCat.of K _).symm).trans
        ((stepDetIso C m).trans
          (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hmO : stepRhs C m = ModuleCat.of K _))) :
        ((evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ⊗[K] detB C m) ≃ₗ[K]
          (oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m)) =
      stepDetIsoEven C hm :=
    LinearEquiv.ext fun z ↦
      trans_castMod_eq_trans_castFromOf
        (ite_eq_left_iff.mpr fun h ↦ absurd hm h : stepLhs C m = ModuleCat.of K _)
        (ite_eq_right_iff.mpr fun h ↦ absurd h hmO : stepRhs C m = ModuleCat.of K _)
        (stepDetIso C m) z
  have hEvC : (castFromOf (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm :
        ModuleCat.of K (evenTensor K (detC C) m ⊗[K] detC C m) = evenTensor K (detC C) (m + 1))).symm
      (castFromOfR (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm :
        ModuleCat.of K (evenTensor K (detC C) m ⊗[K] detC C m) = evenTensor K (detC C) (m + 1))
        (ec ⊗ₜ[K] cm)) = ec ⊗ₜ[K] cm :=
    LinearEquiv.symm_apply_apply _ _
  have hOdH : castMod (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hmO :
        oddTensor K (detH C) (m + 1) = oddTensor K (detH C) m)
      (castModR (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm :
        oddTensor K (detH C) m = oddTensor K (detH C) (m + 1)) oh) = oh :=
    castModR_trans_cancel _ oh
  dsimp only [stepDetIsoOdd, stepDetIso]
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  change (castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd hm1O h : stepRhs C (m + 1) = ModuleCat.of K _).symm).symm
      ((castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd hm1O h : stepRhs C (m + 1) = ModuleCat.of K _).symm)
        (TensorProduct.congr (TensorProduct.congr _ _) (LinearEquiv.refl K _)
          ((TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _))
            ((TensorProduct.congr
              ((TensorProduct.assoc K _ _ _).symm.trans
                (TensorProduct.congr _ (LinearEquiv.refl K _)))
              (LinearEquiv.refl K _))
              ((TensorProduct.assoc K _ _ _).symm
                ((TensorProduct.assoc K _ _ _).symm
                  ((TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _))
                    ((TensorProduct.assoc K _ _ _)
                      ((TensorProduct.congr (TensorProduct.congr (LinearEquiv.refl K _) (degreeDetIso C m).symm)
                        (LinearEquiv.refl K _))
                        ((TensorProduct.congr _ _)
                          ((castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h hm1E :
                              stepLhs C (m + 1) = ModuleCat.of K _).symm).symm
                            ((castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h hm1E :
                              stepLhs C (m + 1) = ModuleCat.of K _).symm) _)))))))))))) = _
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, TensorProduct.congr_tmul,
    hEvC, hOdH, TensorProduct.congr_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.refl_apply, hStep]
  rfl

lemma stepDetIsoEven_succ {m : ℕ} (hm : ¬ Even m)
    (ec : evenTensor K (detC C) m) (oh : oddTensor K (detH C) m) (hm' : detH C m) (b1 : detB C (m + 1)) :
    have hmO : Odd m := Nat.not_even_iff_odd.mp hm
    have hm1E : Even (m + 1) := hmO.add_one
    let eEvC := castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm :
      evenTensor K (detC C) m = evenTensor K (detC C) (m + 1))
    let eOdH := castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
      ModuleCat.of K (oddTensor K (detH C) m ⊗[K] detH C m) = oddTensor K (detH C) (m + 1))
    let eOdC := castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
      ModuleCat.of K (oddTensor K (detC C) m ⊗[K] detC C m) = oddTensor K (detC C) (m + 1))
    let eEvH := castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm :
      evenTensor K (detH C) m = evenTensor K (detH C) (m + 1))
    stepDetIsoEven C hm1E ((eEvC ec ⊗ₜ[K] eOdH (oh ⊗ₜ[K] hm')) ⊗ₜ[K] b1) =
      TensorProduct.congr eOdC eEvH
        ((TensorProduct.assoc K _ _ _).symm
          ((TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _))
            ((TensorProduct.assoc K _ _ _)
              ((TensorProduct.congr (LinearEquiv.refl K _) (degreeDetIso C m))
                ((TensorProduct.assoc K _ _ _)
                  ((TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _))
                    ((stepDetIsoOdd C hm (ec ⊗ₜ[K] oh) ⊗ₜ[K] hm') ⊗ₜ[K] b1))))))) := by
  have hmO : Odd m := Nat.not_even_iff_odd.mp hm
  have hm1E : Even (m + 1) := hmO.add_one
  have hm1O : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr hm1E
  have hStep : ((castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hm : stepLhs C m = ModuleCat.of K _).symm).trans
        ((stepDetIso C m).trans
          (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hmO h : stepRhs C m = ModuleCat.of K _))) :
        (evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ≃ₗ[K]
          ((oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) ⊗[K] detB C m)) =
      stepDetIsoOdd C hm :=
    LinearEquiv.ext fun z ↦
      trans_castMod_eq_trans_castFromOf
        (ite_eq_right_iff.mpr fun h ↦ absurd h hm : stepLhs C m = ModuleCat.of K _)
        (ite_eq_left_iff.mpr fun h ↦ absurd hmO h : stepRhs C m = ModuleCat.of K _)
        (stepDetIso C m) z
  have hEvC : castMod (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm :
        evenTensor K (detC C) (m + 1) = evenTensor K (detC C) m)
      (castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm :
        evenTensor K (detC C) m = evenTensor K (detC C) (m + 1)) ec) = ec :=
    castModR_trans_cancel _ ec
  have hOdH : (castFromOf (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
        ModuleCat.of K (oddTensor K (detH C) m ⊗[K] detH C m) = oddTensor K (detH C) (m + 1))).symm
      (castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
        ModuleCat.of K (oddTensor K (detH C) m ⊗[K] detH C m) = oddTensor K (detH C) (m + 1))
        (oh ⊗ₜ[K] hm')) = oh ⊗ₜ[K] hm' :=
    LinearEquiv.symm_apply_apply _ _
  dsimp only [stepDetIsoEven, stepDetIso]
  rw [dite_eq_right_of_eq_false (eq_false hm)]
  change (castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h hm1O : stepRhs C (m + 1) = ModuleCat.of K _).symm).symm
      ((castFromOf (ite_eq_right_iff.mpr fun h ↦ absurd h hm1O : stepRhs C (m + 1) = ModuleCat.of K _).symm)
        (TensorProduct.congr _ _
          ((TensorProduct.assoc K _ _ _).symm
            ((TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _))
              ((TensorProduct.assoc K _ _ _)
                ((TensorProduct.congr (LinearEquiv.refl K _) (degreeDetIso C m))
                  ((TensorProduct.assoc K _ _ _)
                    ((TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _))
                      ((TensorProduct.congr
                        ((TensorProduct.assoc K _ _ _).symm.trans
                          (TensorProduct.congr
                            ((castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hm :
                                stepLhs C m = ModuleCat.of K _).symm).trans
                              ((stepDetIso C m).trans
                                (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hmO h :
                                  stepRhs C m = ModuleCat.of K _))))
                            (LinearEquiv.refl K _)))
                        (LinearEquiv.refl K _))
                        ((TensorProduct.congr (TensorProduct.congr _ _) (LinearEquiv.refl K _))
                          ((castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd hm1E h :
                              stepLhs C (m + 1) = ModuleCat.of K _).symm).symm
                            ((castFromOf (ite_eq_left_iff.mpr fun h ↦ absurd hm1E h :
                              stepLhs C (m + 1) = ModuleCat.of K _).symm) _)))))))))))) = _
  refine (LinearEquiv.symm_apply_apply _ _).trans ?_
  refine congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ (congrArg _ ?_))))))
  refine (congrArg _ (congrArg _ (LinearEquiv.symm_apply_apply _ _))).trans ?_
  have h2 := (TensorProduct.congr_tmul
    (TensorProduct.congr
      (castMod (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm :
        evenTensor K (detC C) (m + 1) = evenTensor K (detC C) m))
      (castFromOf (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
        ModuleCat.of K (oddTensor K (detH C) m ⊗[K] detH C m) = oddTensor K (detH C) (m + 1))).symm)
    (LinearEquiv.refl K (detB C (m + 1)))
    (castModR (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm :
      evenTensor K (detC C) m = evenTensor K (detC C) (m + 1)) ec ⊗ₜ[K]
      castFromOfR (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm :
        ModuleCat.of K (oddTensor K (detH C) m ⊗[K] detH C m) = oddTensor K (detH C) (m + 1)) (oh ⊗ₜ[K] hm')) b1).trans
    (by rw [LinearEquiv.refl_apply, TensorProduct.congr_tmul, hEvC, hOdH])
  refine (congrArg _ h2).trans ?_
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  exact congrArg (· ⊗ₜ[K] b1) (congrArg (· ⊗ₜ[K] hm')
    (trans_castMod_eq_trans_castFromOf
      (ite_eq_right_iff.mpr fun h ↦ absurd h hm : stepLhs C m = ModuleCat.of K _)
      (ite_eq_left_iff.mpr fun h ↦ absurd hmO h : stepRhs C m = ModuleCat.of K _)
      (stepDetIso C m) (ec ⊗ₜ[K] oh)))

lemma complexDetIso_even (hN : Even N)
    (z : evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N) :
    have : Subsingleton (C.B N) := by
      have := C.subsingleton_ge N le_rfl; exact Subtype.val_injective.subsingleton
    complexDetIso C z =
      stepDetIsoEven C hN (z ⊗ₜ[K] (detLineSubsingletonEquiv (K := K)).symm 1) := by
  have : Subsingleton (C.B N) := by
    have := C.subsingleton_ge N le_rfl; exact Subtype.val_injective.subsingleton
  dsimp only [complexDetIso]
  rw [dite_eq_left_of_eq_true (eq_true hN)]
  simp only [LinearEquiv.trans_apply, TensorProduct.rid_symm_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply]
  exact trans_castMod_eq_trans_castFromOf
    (ite_eq_left_iff.mpr fun h ↦ absurd hN h : stepLhs C N = ModuleCat.of K _)
    (ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hN) : stepRhs C N = ModuleCat.of K _)
    (stepDetIso C N) _

lemma complexDetIso_odd (hN : ¬ Even N)
    (z : evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N) :
    have : Subsingleton (C.B N) := by
      have := C.subsingleton_ge N le_rfl; exact Subtype.val_injective.subsingleton
    complexDetIso C z =
      (TensorProduct.rid K _)
        ((TensorProduct.congr (LinearEquiv.refl K _) (detLineSubsingletonEquiv (K := K)))
          (stepDetIsoOdd C hN z)) := by
  have : Subsingleton (C.B N) := by
    have := C.subsingleton_ge N le_rfl; exact Subtype.val_injective.subsingleton
  dsimp only [complexDetIso]
  rw [dite_eq_right_of_eq_false (eq_false hN)]
  simp only [LinearEquiv.trans_apply]
  congr 2

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
