module

public import Lib.General.Groups.RationalGL2.ClebschGordan
public import Lib.General.Groups.RationalGL2.GL2Monoidal
public import Lib.General.Groups.RationalGL2.GoodFiltrationAny
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.MatrixCoordProps
public import Lib.General.Groups.RationalGL2.MatrixCoordRing
public import Lib.General.Groups.RationalGL2.NablaSymPow
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Helper part 1 for `MatrixGoodFiltration`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace MatrixGoodFiltrationHelper

universe u

section

variable (R : Type u) [CommRing R]

/-- The `n`-th symmetric power `Symⁿ(std∨)` as a rational `GL₂`-module. -/
noncomputable def symPowStdDual (n : ℕ) : GL2Mod R :=
  letI := stdDualComodule R
  letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  TauCeti.ComoduleCat.of R (OGL2 R)
    (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (StdDual R) n)

lemma symPowStdDual_hom_mem {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) {n : ℕ} {x : SymmetricAlgebra R M}
    (hx : x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R M n) :
    SymmetricAlgebra.mapEquiv R e x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R N n := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r
      (SetLike.one_mem_graded _ : (1 : SymmetricAlgebra R N) ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R N 0)
  | add x y _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | mem_mul m hm i x _ ih =>
    obtain ⟨v, rfl⟩ := hm
    rw [map_mul, SymmetricAlgebra.mapEquiv_ι, Nat.succ_eq_one_add,
      TauCeti.SymmetricAlgebra.homogeneousSubmodule_add]
    exact Submodule.mul_mem_mul (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule R N _) ih

/-- `Symⁿ(std∨) ≅ Symⁿ(std) ⊗ det⁻ⁿ` as `GL₂`-modules (from `stdDualObj_iso_std_tensor_detInv`). -/
theorem symPowStdDual_iso_symPowStd_detPow (n : ℕ) :
    Nonempty (symPowStdDual R n ≅ tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ)))) := by
  let _ := stdComodule R; let _ := stdDualComodule R
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (StdDual R)
  let eDual := Classical.choice (stdDualObj_iso_std_tensor_detInv R)
  let ψ : StdDual R ≃ₗ[R] Std R :=
    (TauCeti.ComoduleCat.isoToLinearEquiv R (OGL2 R) eDual).trans (TensorProduct.rid R (Std R))
  let dPow (z : ℤ) : OGL2 R := ((detGroupLike R ^ z : GroupLike R (OGL2 R)) : OGL2 R)
  have hψ : ∀ w : StdDual R,
      TensorProduct.map ψ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := StdDual R) w) =
        (LinearMap.mulLeft R (dPow (-1))).lTensor (Std R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := Std R) (ψ w)) := fun w ↦ by
    have hew : (eDual.hom : stdDualObj R → tensorGL2 R (stdObj R) (detPowModule R (-1))) w =
        (ψ w : stdObj R) ⊗ₜ[R] ((1 : R) : detPowModule R (-1)) :=
      ((TensorProduct.rid R (Std R)).symm_apply_apply (eDual.hom w)).symm
    have hco := eDual.hom.map_coact_apply (w : stdDualObj R)
    erw [hew, tensorGL2_coact_tmul, TauCeti.Comodule.groupLike_coact_apply] at hco
    have hrid := congrArg ((TensorProduct.rid R (Std R)).toLinearMap.rTensor (OGL2 R)) hco
    have hL : (TensorProduct.rid R (Std R)).toLinearMap.rTensor (OGL2 R)
        (TensorProduct.map eDual.hom.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := StdDual R) w)) =
        TensorProduct.map ψ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
          (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := StdDual R) w) := by
      rw [LinearMap.rTensor_def]; erw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp]; rfl
    have hR (z : Std R ⊗[R] OGL2 R) :
        (TensorProduct.rid R (Std R)).toLinearMap.rTensor (OGL2 R)
          (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (z ⊗ₜ[R] ((1 : R) ⊗ₜ[R] dPow (-1)))) =
          (LinearMap.mulLeft R (dPow (-1))).lTensor (Std R) z := by
      induction z using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
      | tmul v g => simp [TauCeti.Comodule.tensorCombine_tmul_tmul, mul_comm g (dPow (-1))]
    exact hL.symm.trans (hrid.trans (hR _))
  let Φ : SymmetricAlgebra R (StdDual R) ≃ₐ[R] SymmetricAlgebra R (Std R) := SymmetricAlgebra.mapEquiv R ψ
  let f₁ := TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R)
  let f₂ : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OGL2 R :=
    (Algebra.TensorProduct.map Φ.toAlgHom (AlgHom.id R (OGL2 R))).comp
      ((TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (StdDual R)).comp Φ.symm.toAlgHom)
  let c : SymmetricAlgebra R (Std R) ⊗[R] OGL2 R := (1 : SymmetricAlgebra R (Std R)) ⊗ₜ[R] dPow (-1)
  have hf₂_ι (v : Std R) : f₂ (SymmetricAlgebra.ι R (Std R) v) = c * f₁ (SymmetricAlgebra.ι R (Std R) v) := by
    have hsym : Φ.symm (SymmetricAlgebra.ι R (Std R) v) = SymmetricAlgebra.ι R (StdDual R) (ψ.symm v) := by simp [Φ]
    simp only [f₂, f₁, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hsym, TauCeti.Comodule.symmetricAlgebraCoact_ι]
    change TensorProduct.map Φ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
        ((SymmetricAlgebra.ι R (StdDual R)).rTensor (OGL2 R) _) = _
    have hl (u : StdDual R ⊗[R] OGL2 R) :
        TensorProduct.map Φ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R)
          ((SymmetricAlgebra.ι R (StdDual R)).rTensor (OGL2 R) u) =
        (SymmetricAlgebra.ι R (Std R)).rTensor (OGL2 R)
          (TensorProduct.map ψ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R) u) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, ha, hb]
      | tmul w g => simp [Φ]
    have hr (u : Std R ⊗[R] OGL2 R) :
        (SymmetricAlgebra.ι R (Std R)).rTensor (OGL2 R) ((LinearMap.mulLeft R (dPow (-1))).lTensor (Std R) u) =
          c * ((SymmetricAlgebra.ι R (Std R)).rTensor (OGL2 R) u) := by
      induction u using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, mul_add, ha, hb]
      | tmul w g => simp [c, Algebra.TensorProduct.tmul_mul_tmul]
    rw [hl, hψ (ψ.symm v), LinearEquiv.apply_symm_apply, hr]
  let eSub : symPowStdDual R n ≃ₗ[R] symPowStd R n :=
    { toFun := fun x ↦ ⟨Φ x.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr
        (symPowStdDual_hom_mem R ψ (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp x.2))⟩
      invFun := fun y ↦ ⟨Φ.symm y.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr
        (by simpa [Φ] using symPowStdDual_hom_mem R ψ.symm (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp y.2))⟩
      map_add' := fun x y ↦ Subtype.ext (map_add Φ x.1 y.1)
      map_smul' := fun r x ↦ Subtype.ext (map_smul Φ r x.1)
      left_inv := fun x ↦ Subtype.ext (Φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (Φ.apply_symm_apply y.1) }
  let e : symPowStdDual R n ≃ₗ[R] tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ))) :=
    eSub.trans (TensorProduct.rid R (symPowStd R n)).symm
  refine ⟨TauCeti.ComoduleCat.isoOfLinearEquiv R (OGL2 R) e (LinearMap.ext fun x ↦ ?_)⟩
  let _ : TauCeti.Comodule R (OGL2 R) (detPowModule R (-(n : ℤ))) := TauCeti.Comodule.groupLike ((detGroupLike R) ^ (-(n : ℤ)))
  let _ : TauCeti.Comodule R (OGL2 R) (symPowStd R n ⊗[R] detPowModule R (-(n : ℤ))) := TauCeti.Comodule.tensor R (OGL2 R) (symPowStd R n) (detPowModule R (-(n : ℤ)))
  let iS : symPowStd R n →ₗ[R] SymmetricAlgebra R (Std R) :=
    { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let iD : symPowStdDual R n →ₗ[R] SymmetricAlgebra R (StdDual R) :=
    { toFun := fun z ↦ z.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let inj : tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ))) →ₗ[R] SymmetricAlgebra R (Std R) :=
    { toFun := fun z ↦ iS ((TensorProduct.rid R (symPowStd R n)) z)
      map_add' := fun a b ↦ map_add (iS.comp (TensorProduct.rid R (symPowStd R n)).toLinearMap) a b
      map_smul' := fun r a ↦ map_smul (iS.comp (TensorProduct.rid R (symPowStd R n)).toLinearMap) r a }
  apply Module.Flat.rTensor_preserves_injective_linearMap inj
    (Subtype.val_injective.comp (TensorProduct.rid R (symPowStd R n)).injective)
  let oneD : detPowModule R (-(n : ℤ)) := (1 : R)
  have hrid (z : symPowStd R n ⊗[R] OGL2 R) :
      inj.rTensor (OGL2 R) (TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (z ⊗ₜ[R] (oneD ⊗ₜ[R] dPow (-(n : ℤ))))) =
        c ^ n * (iS.rTensor (OGL2 R) z) := by
    have hc : c ^ n = (1 : SymmetricAlgebra R (Std R)) ⊗ₜ[R] dPow (-(n : ℤ)) := by
      rw [Algebra.TensorProduct.tmul_pow, one_pow]; congr 1
      simp only [dPow, ← GroupLike.val_pow, ← zpow_natCast, ← zpow_mul, neg_one_mul]
    rw [hc]; induction z using TensorProduct.inductionOn with
    | add x₁ x₂ ha hb =>
      rw [TensorProduct.add_tmul, map_add]; erw [map_add]; rw [ha, hb, map_add, mul_add]
    | tmul a g =>
      erw [TauCeti.Comodule.tensorCombine_tmul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      change inj (a ⊗ₜ[R] (1 : R)) ⊗ₜ[R] (g * dPow (-↑n)) = _
      change iS ((TensorProduct.rid R (symPowStd R n)) (a ⊗ₜ[R] (1 : R))) ⊗ₜ[R] (g * dPow (-↑n)) = _
      rw [TensorProduct.rid_tmul, one_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm g]
  have heq : inj ∘ₗ e.toLinearMap = Φ.toLinearMap ∘ₗ iD :=
    LinearMap.ext fun z ↦ by
      change iS ((TensorProduct.rid R (symPowStd R n)) (eSub z ⊗ₜ[R] (1 : R))) = Φ z.1
      rw [TensorProduct.rid_tmul, one_smul]; rfl
  have hL1 : (inj.rTensor (OGL2 R))
      ((TensorProduct.map e.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStdDual R n) x)) =
      (TensorProduct.map Φ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
        (iD.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStdDual R n) x)) := by
    rw [LinearMap.rTensor_def, ← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, heq]
    conv_lhs => rw [← LinearMap.comp_id (LinearMap.id : OGL2 R →ₗ[R] OGL2 R), TensorProduct.map_comp]
    rfl
  have hsubD : iD.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStdDual R n) x) =
      TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := SymmetricAlgebra R (StdDual R)) x.1 := by
    erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]
  have hsubS : iS.rTensor (OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStd R n) (eSub x)) =
      TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := SymmetricAlgebra R (Std R)) (eSub x).1 := by
    erw [← LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]
  change (inj.rTensor (OGL2 R))
      ((TensorProduct.map e.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R))
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStdDual R n) x)) = _
  rw [hL1, hsubD]
  have hR1 : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ)))) (e x) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OGL2 R) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := symPowStd R n) (eSub x) ⊗ₜ[R] (oneD ⊗ₜ[R] dPow (-(n : ℤ)))) := by
    change TauCeti.Comodule.tensorCoact (R := R) (C := OGL2 R) (M := symPowStd R n) (N := detPowModule R (-(n : ℤ))) (eSub x ⊗ₜ[R] oneD) = _
    rw [TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply]
  change _ = (inj.rTensor (OGL2 R)) (TauCeti.Comodule.coact (R := R) (C := OGL2 R)
    (M := tensorGL2 R (symPowStd R n) (detPowModule R (-(n : ℤ)))) (e x))
  rw [hR1, hrid _, hsubS]
  have hxΦ : Φ x.1 ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) n :=
    symPowStdDual_hom_mem R ψ (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp x.2)
  have halg := AlgHom.apply_eq_pow_mul_of_forall_ι_eq f₁ f₂ c hf₂_ι hxΦ
  simp only [f₂, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] at halg
  have hmap : TensorProduct.map Φ.toLinearMap (LinearMap.id : OGL2 R →ₗ[R] OGL2 R) =
      (Algebra.TensorProduct.map (↑Φ : SymmetricAlgebra R (StdDual R) →ₐ[R] SymmetricAlgebra R (Std R))
        (AlgHom.id R (OGL2 R))).toLinearMap :=
    (Algebra.TensorProduct.toLinearMap_map (↑Φ : SymmetricAlgebra R (StdDual R) →ₐ[R] SymmetricAlgebra R (Std R))
      (AlgHom.id R (OGL2 R))).symm
  rw [TauCeti.Comodule.symmetricAlgebra_coact, TauCeti.Comodule.symmetricAlgebra_coact, hmap]
  exact halg

lemma matDet_zero_isHomogeneous : (matDet R (r := 1) 0).IsHomogeneous 2 := by
  rw [matDet, Matrix.det_fin_two]
  exact ((MvPolynomial.isHomogeneous_X R ((0 : Fin 1), (0 : Fin 2), (0 : Fin 2))).mul
    (MvPolynomial.isHomogeneous_X R (0, 1, 1))).sub
    ((MvPolynomial.isHomogeneous_X R (0, 0, 1)).mul (MvPolynomial.isHomogeneous_X R (0, 1, 0)))

noncomputable def mulMatDetDegOneHom (d : ℕ) :
    matrixCoordDegObj R 1 d ⟶ matrixCoordDegObj R 1 (d + 2) :=
  let toPoly {n : ℕ} (p : matrixCoordDegObj R 1 n) : matrixCoordRing R 1 := p.1
  let fLin : matrixCoordDegObj R 1 d →ₗ[R] matrixCoordDegObj R 1 (d + 2) :=
    { toFun := fun p ↦ ⟨toPoly p * matDet R 0, ((MvPolynomial.mem_homogeneousSubmodule d (toPoly p)).mp p.2).mul (matDet_zero_isHomogeneous R)⟩
      map_add' := fun a b ↦ Subtype.ext (add_mul (toPoly a) (toPoly b) (matDet R 0))
      map_smul' := fun c a ↦ Subtype.ext (Algebra.smul_mul_assoc c (toPoly a) (matDet R 0)) }
  { toLinearMap := fLin
    map_coact := LinearMap.ext fun p ↦ by
      apply Module.Flat.rTensor_preserves_injective_linearMap
        (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 (d + 2))) Subtype.val_injective
      have hsub (n : ℕ) (q : matrixCoordDegObj R 1 n) :
          (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 n)).rTensor (OGL2 R)
            (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 n) q) =
          matrixCoordCoactAlgHom R R 1 (toPoly q) := by erw [TauCeti.Subcomodule.subtype_rTensor_coact]; rfl
      have hL : (SMulMemClass.subtype (matrixCoordDegSubcomodule R R 1 (d + 2))).rTensor (OGL2 R)
          (TensorProduct.map fLin LinearMap.id (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 d) p)) =
          matrixCoordCoactAlgHom R R 1 (toPoly p) * (matDet R 0 ⊗ₜ[R] (1 : OGL2 R)) := by
        rw [← hsub d p]
        generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := matrixCoordDegObj R 1 d) p = z
        induction z using TensorProduct.inductionOn with
        | add a b ha hb => erw [map_add, map_add, map_add, ha, hb]; exact (add_mul _ _ (matDet R 0 ⊗ₜ[R] (1 : OGL2 R))).symm
        | tmul q g => erw [TensorProduct.map_tmul]; change (toPoly q * matDet R 0) ⊗ₜ[R] g = (toPoly q ⊗ₜ[R] g) * (matDet R 0 ⊗ₜ[R] (1 : OGL2 R)); rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      have hdet : matrixCoordCoactAlgHom R R 1 (matDet R 0) = matDet R 0 ⊗ₜ[R] (1 : OGL2 R) :=
        (TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordExtObj R R 1)).mp (mem_fixedSubcomodule_matDet R R 0)
      erw [LinearMap.comp_apply, LinearMap.comp_apply, hL, hsub (d + 2) (fLin p)]
      change matrixCoordCoactAlgHom R R 1 (toPoly p) * (matDet R 0 ⊗ₜ[R] (1 : OGL2 R)) = matrixCoordCoactAlgHom R R 1 (toPoly p * matDet R 0)
      rw [map_mul, hdet] }

lemma mulMatDetDegOneHom_inj (d : ℕ) : Function.Injective (mulMatDetDegOneHom R d) := by
  intro a b hab; apply Subtype.ext
  let val {k : ℕ} (q : matrixCoordDegObj R 1 k) : matrixCoordRing R 1 := q.1
  change val a = val b
  rw [← sub_eq_zero]
  set p : matrixCoordRing R 1 := val a - val b
  have hp0 : p * matDet R 0 = 0 := by
    have h : val a * matDet R 0 = val b * matDet R 0 :=
      congrArg (fun q : matrixCoordDegObj R 1 (d + 2) ↦ val q) hab
    dsimp only [p]; rw [sub_mul, h, sub_self]
  by_contra hp
  obtain ⟨m, hm, hm_max⟩ := Finset.exists_max_image p.support (fun s ↦ s ((0 : Fin 1), (0 : Fin 2), (0 : Fin 2)))
    (MvPolynomial.support_nonempty.mpr hp)
  let mA : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0, 0) 1 + Finsupp.single (0, 1, 1) 1
  let mB : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ := Finsupp.single (0, 0, 1) 1 + Finsupp.single (0, 1, 0) 1
  have hdet : matDet R (r := 1) 0 = MvPolynomial.monomial mA 1 - MvPolynomial.monomial mB 1 := by
    rw [matDet, Matrix.det_fin_two, coordMat]; simp [mA, mB, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hcoeff (e : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ) :
      (p * MvPolynomial.monomial e (1 : R)).coeff (m + mA) = ∑ s ∈ p.support, if s + e = m + mA then p.coeff s else 0 := by
    conv_lhs => rw [p.as_sum, Finset.sum_mul]
    simp [MvPolynomial.monomial_mul_monomial]
  have hA : (p * MvPolynomial.monomial mA (1 : R)).coeff (m + mA) = p.coeff m := by
    rw [hcoeff mA, Finset.sum_eq_single m] <;> [simp; (intro s _ hsm; simp [hsm]); (intro h; exact absurd hm h)]
  have hB : (p * MvPolynomial.monomial mB (1 : R)).coeff (m + mA) = 0 := by
    rw [hcoeff mB]; refine Finset.sum_eq_zero fun s hs ↦ ite_eq_right_iff.mpr fun heq ↦ ?_
    have h00 := congrArg (fun f : (Fin 1 × Fin 2 × Fin 2) →₀ ℕ ↦ f ((0 : Fin 1), (0 : Fin 2), (0 : Fin 2))) heq
    simp [mA, mB] at h00; have := hm_max s hs; omega
  have h0 := congrArg (fun f : matrixCoordRing R 1 ↦ f.coeff (m + mA)) hp0
  rw [hdet, mul_sub] at h0
  simp only [AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, hA, hB, sub_zero,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
  exact MvPolynomial.mem_support_iff.mp hm h0

noncomputable def projSym {M : Type u} [AddCommGroup M] [Module R M]
    (hM : TauCeti.Comodule R (OGL2 R) M) (b : Module.Basis (Fin 2) R M) (d : ℕ) :
    letI := hM; letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) M
    SymmetricAlgebra R M →ₗ[R] TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) M d :=
  letI := hM; letI := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) M
  let e := SymmetricAlgebra.equivMvPolynomial b
  { toFun := fun x ↦ ⟨e.symm (MvPolynomial.homogeneousComponent d (e x)),
      TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr (by
        have hq : MvPolynomial.homogeneousComponent d (e x) ∈
            Submodule.map e.toLinearMap (TauCeti.SymmetricAlgebra.homogeneousSubmodule R M d) := by
          rw [TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R M b d, MvPolynomial.mem_homogeneousSubmodule]
          exact MvPolynomial.homogeneousComponent_isHomogeneous d (e x)
        obtain ⟨y, hy, hyq⟩ := hq
        rw [← e.injective (hyq.trans (e.apply_symm_apply _).symm)]; exact hy)⟩
    map_add' := fun x y ↦ Subtype.ext (by simp)
    map_smul' := fun r x ↦ Subtype.ext (by simp) }

lemma projSym_mem {M : Type u} [AddCommGroup M] [Module R M]
    (hM : TauCeti.Comodule R (OGL2 R) M) (b : Module.Basis (Fin 2) R M) (d : ℕ)
    (x : TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) M d) :
    projSym R hM b d x.1 = x := by
  let _ := hM; let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) M
  apply Subtype.ext
  have hx : SymmetricAlgebra.equivMvPolynomial b x.1 ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R d := by
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R M b d]
    exact ⟨x.1, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp x.2, rfl⟩
  change (SymmetricAlgebra.equivMvPolynomial b).symm (MvPolynomial.homogeneousComponent d _) = x.1
  have hhom : MvPolynomial.homogeneousComponent d (SymmetricAlgebra.equivMvPolynomial b x.1) =
      SymmetricAlgebra.equivMvPolynomial b x.1 := by
    ext m; rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hm
    · rfl
    · by_contra hne
      exact hm (by
        rw [Finsupp.degree_eq_weight_one]
        exact (MvPolynomial.mem_homogeneousSubmodule d _).mp hx (Ne.symm hne))
  rw [hhom, AlgEquiv.symm_apply_apply]

noncomputable def segreAlg :
    matrixCoordRing R 1 →ₐ[R] (SymmetricAlgebra R (Std R) ⊗[R] SymmetricAlgebra R (StdDual R)) :=
  MvPolynomial.aeval fun ⟨_, a, b⟩ ↦
    SymmetricAlgebra.ι R (Std R) (Pi.basisFun R (Fin 2) a) ⊗ₜ[R]
      SymmetricAlgebra.ι R (StdDual R) ((Pi.basisFun R (Fin 2)).dualBasis b)

noncomputable def segreMv :
    matrixCoordRing R 1 →ₐ[R] MvPolynomial (Fin 2 ⊕ Fin 2) R :=
  MvPolynomial.aeval fun ⟨_, a, b⟩ ↦ MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b)

noncomputable def mvTensorEquivSum :
    MvPolynomial (Fin 2) R ⊗[R] MvPolynomial (Fin 2) R ≃ₐ[R] MvPolynomial (Fin 2 ⊕ Fin 2) R :=
  AlgEquiv.ofAlgHom
    (Algebra.TensorProduct.lift (MvPolynomial.rename Sum.inl) (MvPolynomial.rename Sum.inr) (fun _ _ ↦ Commute.all _ _))
    (MvPolynomial.aeval (Sum.elim (fun a ↦ MvPolynomial.X a ⊗ₜ[R] 1) (fun b ↦ 1 ⊗ₜ[R] MvPolynomial.X b)))
    (MvPolynomial.algHom_ext fun i ↦ by cases i <;> simp)
    (Algebra.TensorProduct.ext (MvPolynomial.algHom_ext fun a ↦ by simp) (MvPolynomial.algHom_ext fun b ↦ by simp))

lemma tensorCombine_mul {A B C : Type*} [CommRing A] [Algebra R A] [CommRing B] [Algebra R B]
    [CommRing C] [Algebra R C] (x₁ x₂ : A ⊗[R] C) (y₁ y₂ : B ⊗[R] C) :
    TauCeti.Comodule.tensorCombine (R := R) (C := C) ((x₁ * x₂) ⊗ₜ[R] (y₁ * y₂)) =
      TauCeti.Comodule.tensorCombine (R := R) (C := C) (x₁ ⊗ₜ[R] y₁) *
        TauCeti.Comodule.tensorCombine (R := R) (C := C) (x₂ ⊗ₜ[R] y₂) := by
  induction x₁ using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [add_mul, TensorProduct.add_tmul, map_add, ha, hb]
  | tmul a₁ c₁ => induction x₂ using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [mul_add, TensorProduct.add_tmul, map_add, ha, hb]
    | tmul a₂ c₂ => induction y₁ using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [add_mul, TensorProduct.tmul_add, map_add, ha, hb]
      | tmul b₁ d₁ => induction y₂ using TensorProduct.inductionOn with
        | add _ _ ha hb => simp only [mul_add, TensorProduct.tmul_add, map_add, ha, hb]
        | tmul b₂ d₂ =>
          simp only [Algebra.TensorProduct.tmul_mul_tmul, TauCeti.Comodule.tensorCombine_tmul_tmul]
          congr 1; ring

end

end MatrixGoodFiltrationHelper

end RationalGL2
