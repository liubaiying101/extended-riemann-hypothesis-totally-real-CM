module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2MonoidalDuality
public import Lib.General.Groups.RationalGL2.NablaSLProperties
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Duality isomorphisms (`Ad∨ ≅ Ad`, `∇₀(2k)∨ ≅ Δ₀(2k)`) and base-change compatibility helpers
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section DualityIsos

variable (R : Type u) [CommRing R]

instance instFinite_adObj : Module.Finite R (adObj R) := by
  change Module.Finite R (Std R ⊗[R] StdDual R)
  infer_instance

instance instProjective_adObj : Module.Projective R (adObj R) := by
  change Module.Projective R (Std R ⊗[R] StdDual R)
  infer_instance

noncomputable def dualTensorIso (A B : GL2Mod R) [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R B] [Module.Projective R B] :
    letI : Module.Finite R (tensorGL2 R A B) := inferInstanceAs (Module.Finite R (A ⊗[R] B))
    letI : Module.Projective R (tensorGL2 R A B) := inferInstanceAs (Module.Projective R (A ⊗[R] B))
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R A) := TauCeti.Comodule.dual R (OGL2 R) A
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R B) := TauCeti.Comodule.dual R (OGL2 R) B
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R (tensorGL2 R A B)) :=
      TauCeti.Comodule.dual R (OGL2 R) (tensorGL2 R A B)
    tensorGL2 R (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R A))
        (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R B)) ≅
      TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (tensorGL2 R A B)) := by
  letI : Module.Finite R (tensorGL2 R A B) := inferInstanceAs (Module.Finite R (A ⊗[R] B))
  letI : Module.Projective R (tensorGL2 R A B) := inferInstanceAs (Module.Projective R (A ⊗[R] B))
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R A) := TauCeti.Comodule.dual R (OGL2 R) A
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R B) := TauCeti.Comodule.dual R (OGL2 R) B
  letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R (tensorGL2 R A B)) :=
    TauCeti.Comodule.dual R (OGL2 R) (tensorGL2 R A B)
  let A' := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R A)
  let B' := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R B)
  let stepB : tensorGL2 R B' (tensorGL2 R A B) ⟶ A :=
    tensorMapGL2 R (𝟙 B') (tensorCommIso R A B).hom ≫
      (tensorAssocIso R B' B A).inv ≫
      tensorMapGL2 R (dualEval R B) (𝟙 A) ≫ (tensorLidIso R A).hom
  let p : tensorGL2 R (tensorGL2 R A' B') (tensorGL2 R A B) ⟶ trivialGL2 R :=
    (tensorAssocIso R A' B' (tensorGL2 R A B)).hom ≫
      tensorMapGL2 R (𝟙 A') stepB ≫ dualEval R A
  let φ := dualOfPairing R p
  have hlin : (φ.toLinearMap : (Module.Dual R A ⊗[R] Module.Dual R B) →ₗ[R]
        Module.Dual R (A ⊗[R] B)) = TensorProduct.dualDistrib R A B := by
    refine TensorProduct.ext' fun f g ↦ TensorProduct.ext' fun a b ↦ ?_
    have h1 : (φ.toLinearMap : (Module.Dual R A ⊗[R] Module.Dual R B) →ₗ[R]
          Module.Dual R (A ⊗[R] B)) (f ⊗ₜ[R] g) (a ⊗ₜ[R] b) =
        p ((f ⊗ₜ[R] g) ⊗ₜ[R] (a ⊗ₜ[R] b)) :=
      dualOfPairing_apply R p (f ⊗ₜ[R] g) (a ⊗ₜ[R] b)
    have hp : (p ((f ⊗ₜ[R] g) ⊗ₜ[R] (a ⊗ₜ[R] b)) : R) = f a * g b := by
      change f ((g b) • a) = f a * g b
      rw [map_smul, smul_eq_mul, mul_comm]
    exact h1.trans hp
  exact isoOfBijectiveHom R φ (by
    change Function.Bijective (φ.toLinearMap : (Module.Dual R A ⊗[R] Module.Dual R B) →ₗ[R]
      Module.Dual R (A ⊗[R] B))
    rw [hlin, ← TensorProduct.toLinearMap_dualDistribEquiv]
    exact (TensorProduct.dualDistribEquiv R A B).bijective)

/-- Self-duality of the adjoint module `Ad = std ⊗ std∨`: `Ad∨ ≅ Ad`. -/
theorem adObj_dual_iso_self :
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R (adObj R)) :=
      TauCeti.Comodule.dual R (OGL2 R) (adObj R)
    Nonempty (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (adObj R)) ≅ adObj R) := by
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (adObj R)) := TauCeti.Comodule.dual R (OGL2 R) (adObj R)
  have _ : Module.Finite R (stdObj R) := inferInstanceAs (Module.Finite R (Std R))
  have _ : Module.Projective R (stdObj R) := inferInstanceAs (Module.Projective R (Std R))
  have _ : Module.Finite R (stdDualObj R) := inferInstanceAs (Module.Finite R (StdDual R))
  have _ : Module.Projective R (stdDualObj R) := inferInstanceAs (Module.Projective R (StdDual R))
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (stdObj R)) := TauCeti.Comodule.dual R (OGL2 R) (stdObj R)
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (stdDualObj R)) := TauCeti.Comodule.dual R (OGL2 R) (stdDualObj R)
  let eSD : TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (stdObj R)) ≅ stdDualObj R := Iso.refl _
  let p := (tensorCommIso R (stdObj R) (stdDualObj R)).hom ≫
    (tensorMapIso R eSD.symm (Iso.refl _)).hom ≫ dualEval R (stdObj R)
  let φ := dualOfPairing R p
  have hlin : φ.toLinearMap = Module.Dual.eval R (stdObj R) := LinearMap.ext fun a ↦ LinearMap.ext fun ψ ↦ by
    have h1 : φ a ψ = p (a ⊗ₜ[R] ψ) := dualOfPairing_apply R p a ψ
    exact h1
  let eDD := isoOfBijectiveHom R φ (by
    change Function.Bijective φ.toLinearMap; rw [hlin]; exact Module.bijective_dual_eval R (stdObj R))
  exact ⟨(dualTensorIso R (stdObj R) (stdDualObj R)).symm.trans
    ((tensorMapIso R eSD eDD.symm).trans (tensorCommIso R (stdDualObj R) (stdObj R)))⟩

/-- Identification `∇₀(2k)∨ ≅ Δ₀(2k)` (`weylSL R k`) over every commutative ring `R`. -/
theorem nablaSL_dual_iso_weylSL (k : ℕ) :
    haveI : Module.Finite R (nablaSL R k) := (nablaSL_finite_flat R k).1
    haveI : Module.Projective R (nablaSL R k) := nablaSL_projective R k
    letI : TauCeti.Comodule R (OGL2 R) (Module.Dual R (nablaSL R k)) :=
      TauCeti.Comodule.dual R (OGL2 R) (nablaSL R k)
    Nonempty (TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (nablaSL R k)) ≅ weylSL R k) := by
  have _ : Module.Finite R (nablaSL R k) := (nablaSL_finite_flat R k).1
  have _ : Module.Projective R (nablaSL R k) := nablaSL_projective R k
  have _ : Module.Finite R (detPowModule R (-(k : ℤ))) := inferInstanceAs (Module.Finite R R)
  have _ : Module.Projective R (detPowModule R (-(k : ℤ))) := inferInstanceAs (Module.Projective R R)
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (nablaSL R k)) := TauCeti.Comodule.dual R (OGL2 R) (nablaSL R k)
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (symPowStd R (2 * k))) := TauCeti.Comodule.dual R (OGL2 R) (symPowStd R (2 * k))
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (detPowModule R (-(k : ℤ)))) := TauCeti.Comodule.dual R (OGL2 R) (detPowModule R (-(k : ℤ)))
  obtain ⟨e₁⟩ := nablaWeight_iso_symPow_det R (2 * k) (-(k : ℤ))
  have hk : (-(k : ℤ) + ((2 * k : ℕ) : ℤ)) = (k : ℤ) := by push_cast; omega
  let e₂ : nablaSL R k ≅ tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ))) :=
    (eqToIso (by simp only [nablaSL, hk])).trans e₁
  have _ : Module.Finite R (tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ)))) :=
    inferInstanceAs (Module.Finite R (symPowStd R (2 * k) ⊗[R] detPowModule R (-(k : ℤ))))
  have _ : Module.Projective R (tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ)))) :=
    inferInstanceAs (Module.Projective R (symPowStd R (2 * k) ⊗[R] detPowModule R (-(k : ℤ))))
  let _ : TauCeti.Comodule R (OGL2 R) (Module.Dual R (tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ))))) :=
    TauCeti.Comodule.dual R (OGL2 R) (tensorGL2 R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ))))
  let D := TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (nablaSL R k))
  let pDual := tensorMapGL2 R (𝟙 D) e₂.inv ≫ dualEval R (nablaSL R k)
  let φDual := dualOfPairing R pDual
  have hlinD : φDual.toLinearMap = (TauCeti.ComoduleCat.isoToLinearEquiv R (OGL2 R) e₂.symm).dualMap.toLinearMap :=
    LinearMap.ext fun ψ ↦ LinearMap.ext fun x ↦ dualOfPairing_apply R pDual ψ x
  let eDual := isoOfBijectiveHom R φDual (by
    change Function.Bijective φDual.toLinearMap
    rw [hlinD]
    exact (TauCeti.ComoduleCat.isoToLinearEquiv R (OGL2 R) e₂.symm).dualMap.bijective)
  let eDet : TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (detPowModule R (-(k : ℤ)))) ≅ detPowModule R (k : ℤ) := by
    let e : TauCeti.ComoduleCat.of R (OGL2 R) (Module.Dual R (detPowModule R (-(k : ℤ)))) ≃ₗ[R] detPowModule R (k : ℤ) :=
      LinearMap.ringLmapEquivSelf R R R
    refine TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) e (LinearMap.ext fun ψ ↦ ?_)
    have hdual : TauCeti.Comodule.dualCoact (R := R) (H := OGL2 R) (M := detPowModule R (-(k : ℤ))) ψ =
        ψ ⊗ₜ[R] ((detGroupLike R ^ (k : ℤ) : GroupLike R (OGL2 R)) : OGL2 R) := by
      apply (dualTensorHomEquiv R (detPowModule R (-(k : ℤ))) (OGL2 R)).injective
      apply LinearMap.ext; intro r
      let r' : R := r
      let oneD : detPowModule R (-(k : ℤ)) := (1 : R)
      have hr : r = r' • oneD := ((smul_eq_mul r' (1 : R)).trans (mul_one r')).symm
      rw [hr, map_smul, map_smul]; congr 1
      simp only [dualTensorHomEquiv, LinearEquiv.ofBijective_apply]
      rw [TauCeti.Comodule.dualTensorHom_dualCoact_apply, TauCeti.Comodule.matrixCoefficient_def]
      have h1 : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := detPowModule R (-(k : ℤ))) oneD =
          oneD ⊗ₜ[R] ((detGroupLike R ^ (-(k : ℤ)) : GroupLike R (OGL2 R)) : OGL2 R) :=
        TauCeti.Comodule.groupLike_coact_apply _ (1 : R)
      rw [h1, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul,
        map_smul, ← GroupLike.val_inv, zpow_neg, inv_inv]
      simp [dualTensorHom_apply]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ComoduleCat.of_coact,
      TauCeti.Comodule.dual_coact, hdual, TensorProduct.map_tmul, LinearMap.id_apply]
    exact (TauCeti.Comodule.groupLike_coact_apply (detGroupLike R ^ (k : ℤ)) (e ψ)).symm
  exact ⟨eDual.trans ((dualTensorIso R (symPowStd R (2 * k)) (detPowModule R (-(k : ℤ)))).symm.trans
    (tensorMapIso R (Iso.refl _) eDet))⟩

end DualityIsos

lemma subsingleton_of_tensor_field {F K : Type*} [Field F] [Field K] [Algebra F K]
    {A : Type*} [AddCommGroup A] [Module F A] (h : Subsingleton (K ⊗[F] A)) : Subsingleton A := by
  let _ := Module.Free.of_divisionRing F K
  let b := Module.Free.chooseBasis F K
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp (fun hz ↦ one_ne_zero (b.repr.injective (hz.trans (map_zero _).symm)))
  let φ : K →ₗ[F] F := (b.repr 1 i)⁻¹ • b.coord i
  have hφ : φ 1 = 1 := by simp [φ, inv_mul_cancel₀ hi]
  refine ⟨fun a₁ a₂ ↦ ?_⟩
  simpa [hφ] using congrArg (fun z : K ⊗[F] A ↦ TensorProduct.lid F A (φ.rTensor A z))
    (Subsingleton.elim ((1 : K) ⊗ₜ[F] a₁) ((1 : K) ⊗ₜ[F] a₂))

noncomputable def gl2BaseChangeTowerIsoGeneral {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T] (V : GL2Mod R) :
    gl2BaseChange T (gl2BaseChange S V) ≅ gl2BaseChange T V := by
  dsimp only [gl2BaseChange]
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange R S T T V
  refine TauCeti.ComoduleCat.isoOfLinearEquiv T (OGL2 T) e (LinearMap.ext fun w ↦ ?_)
  induction w using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul c z => induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul s v =>
      have hOGL (x : OGL2 R) : (ogl2BaseChangeIso (R := S) T).hom.hom
            ((1 : T) ⊗ₜ[S] (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] x)) =
          (ogl2BaseChangeIso (R := R) T).hom.hom ((1 : T) ⊗ₜ[R] x) := by
        let _ : Algebra R (OGL2 S) := Algebra.compHom (OGL2 S) ((algebraMap S (OGL2 S)).comp (algebraMap R S))
        let _ : Algebra R (OGL2 T) := Algebra.compHom (OGL2 T) ((algebraMap T (OGL2 T)).comp (algebraMap R T))
        have _ : IsScalarTower R S (OGL2 S) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ : IsScalarTower R T (OGL2 T) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
        have _ : IsScalarTower R S (T ⊗[S] OGL2 S) := IsScalarTower.of_algebraMap_eq fun r ↦ by
          simp [Algebra.TensorProduct.algebraMap_apply, IsScalarTower.algebraMap_apply R S T]
        let φ₁ : OGL2 R →ₐ[R] OGL2 T :=
          ((ogl2BaseChangeIso (R := S) T).hom.hom.toAlgHom.restrictScalars R).comp
            (((Algebra.TensorProduct.includeRight (R := S) (A := T) (B := OGL2 S)).restrictScalars R).comp
              (((ogl2BaseChangeIso (R := R) S).hom.hom.toAlgHom.restrictScalars R).comp
                (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := OGL2 R))))
        let φ₂ : OGL2 R →ₐ[R] OGL2 T :=
          ((ogl2BaseChangeIso (R := R) T).hom.hom.toAlgHom.restrictScalars R).comp
            (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := OGL2 R))
        exact AlgHom.congr_fun
          (TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext R 2 (f := φ₁) (g := φ₂) fun i j ↦ by
            rw [← TauCeti.GeneralLinear.genericMatrix_apply]
            have hRS := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 i j
            have hST := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix S T 2 i j
            have hRT := TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R T 2 i j
            change (TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso S T 2).hom.hom
                ((1 : T) ⊗ₜ[S] (TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso R S 2).hom.hom
                  ((1 : S) ⊗ₜ[R] TauCeti.GeneralLinear.genericMatrix R 2 i j)) =
              (TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso R T 2).hom.hom
                ((1 : T) ⊗ₜ[R] TauCeti.GeneralLinear.genericMatrix R 2 i j)
            rw [hRS, hST, hRT]) x
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TauCeti.Comodule.corestrict_coact, TauCeti.Comodule.corestrictCoact_apply,
        TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul,
        e, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
      generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v = cv
      induction cv using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | tmul v' x =>
        simp only [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          TensorProduct.map_tmul, LinearMap.id_apply]
        rw [LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul]
        exact congrArg₂ (· ⊗ₜ[T] ·) rfl (hOGL x)

noncomputable def gl2BaseChangeTowerIso (p : ℕ) [Fact p.Prime] (V : GL2Mod ℤ)
    (k : Type) [Field k] [Algebra (ZMod p) k] :
    gl2BaseChange k (gl2BaseChange (ZMod p) V) ≅ gl2BaseChange k V :=
  gl2BaseChangeTowerIsoGeneral (R := ℤ) (S := ZMod p) (T := k) V

lemma hasGoodFiltration_of_iso {k : Type u} [Field k] {V W : GL2Mod k} (e : V ≅ W)
    (hW : HasGoodFiltration k W) : HasGoodFiltration k V := by
  induction hW with
  | zero h => exact .zero (h.of_iso e)
  | nabla a b hab f => exact .nabla a b hab (e.trans f)
  | ext hS _ _ f => exact .ext hS ‹_› ‹_› (e.trans f)

noncomputable def gl2BaseChangeTensorIso {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A B : GL2Mod R) :
    gl2BaseChange S (tensorGL2 R A B) ≅ tensorGL2 S (gl2BaseChange S A) (gl2BaseChange S B) := by
  dsimp only [gl2BaseChange, tensorGL2]
  letI : TauCeti.Comodule R (OGL2 R) (A ⊗[R] B) := TauCeti.Comodule.tensor R (OGL2 R) A B
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] A) := TauCeti.Comodule.baseChange S
  letI : TauCeti.Comodule S (S ⊗[R] OGL2 R) (S ⊗[R] B) := TauCeti.Comodule.baseChange S
  letI : TauCeti.Comodule S (OGL2 S) (S ⊗[R] A) :=
    TauCeti.Comodule.Corestrict (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
  letI : TauCeti.Comodule S (OGL2 S) (S ⊗[R] B) :=
    TauCeti.Comodule.Corestrict (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom
  letI : TauCeti.Comodule S (OGL2 S) ((S ⊗[R] A) ⊗[S] (S ⊗[R] B)) :=
    TauCeti.Comodule.tensor S (OGL2 S) (S ⊗[R] A) (S ⊗[R] B)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv S (OGL2 S)
    (TensorProduct.AlgebraTensorModule.distribBaseChange R S A B) (LinearMap.ext fun w ↦ ?_)
  induction w using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, map_add, h₁, h₂]
  | tmul s z => induction z using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [LinearMap.comp_apply, TensorProduct.tmul_add, map_add, h₁, h₂]
    | tmul a b =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        TauCeti.Comodule.corestrict_coact, TauCeti.Comodule.corestrictCoact_apply,
        TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul,
        TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
      rw [comodule_tensor_coact_tmul, comodule_tensor_coact_tmul]
      simp only [TauCeti.Comodule.corestrict_coact, TauCeti.Comodule.corestrictCoact_apply,
        TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]
      generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := A) a = ca
      generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := B) b = cb
      induction ca using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, h₁, h₂]
      | tmul a' g => induction cb using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
        | tmul b' h =>
          simp only [TauCeti.Comodule.tensorCombine_tmul_tmul,
            TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
            TensorProduct.map_tmul, LinearMap.id_apply]
          rw [LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
          congr 1
          have hmul : (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] (g * h)) =
              (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] g) *
                (ogl2BaseChangeIso (R := R) S).hom.hom ((1 : S) ⊗ₜ[R] h) := by
            rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
          exact hmul

end RationalGL2
