module

public import Lib.General.Groups.RationalGL2.BorelFiniteGenBase
public import Lib.General.Groups.RationalGL2.GL2MonoidalDuality
public import Lib.General.Groups.RationalGL2.TiltingFieldHelper1
import Lib.General.Groups.RationalGL2.GL2DualityIsos
import Lib.General.Groups.RationalGL2.NablaSymPow
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `Δ₀(2) ≅ ∇₀(2)` and torus weight spaces (helpers for `TiltingFieldHelpers`)

Split off from `TiltingFieldHelpers` to keep every file under 400 lines.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

namespace TiltingFieldHelper

section FieldLevelHelpers

noncomputable def weylSL_one_iso_nablaSL_one_iso (k : Type u) [Field k] (h2 : IsUnit (2 : k)) :
    weylSL k 1 ≅ nablaSL k 1 := by
  let P := tensorGL2 k (symPowStd k 2) (detPowModule k (-1))
  let oneD : detPowModule k (-1) := (1 : k)
  letI := finite_degree_eq 2
  haveI : Module.Finite k (symPowStd k 2) := Module.Finite.of_basis (symPowStdBasis k 2)
  haveI : Module.Finite k (detPowModule k (-1)) := show Module.Finite k k from inferInstance
  haveI : Module.Finite k P := show Module.Finite k (symPowStd k 2 ⊗[k] detPowModule k (-1)) from inferInstance
  haveI : Module.Projective k P := show Module.Projective k (symPowStd k 2 ⊗[k] detPowModule k (-1)) from inferInstance
  let φ := dualOfPairing k (symPow2DetInvPairing k)
  let B₀ := symPowStdBasis k 2
  let b (i : Fin 3) : symPowStd k 2 := B₀ (deg2List i)
  let c (x : symPowStd k 2) (i : Fin 3) : k := B₀.repr x (deg2List i)
  let mkP (x : symPowStd k 2) : P := (x ⊗ₜ[k] oneD : _)
  have hmkP_add (x y : symPowStd k 2) : mkP (x + y) = mkP x + mkP y := TensorProduct.add_tmul x y oneD
  have hmkP_smul (r : k) (x : symPowStd k 2) : mkP (r • x) = r • mkP x := TensorProduct.smul_tmul' r x oneD
  have hP_exp (z : P) : ∃ d : Fin 3 → k, z = (d 0 • mkP (b 0) + d 1 • mkP (b 1)) + d 2 • mkP (b 2) := by
    let z₀ : symPowStd k 2 ⊗[k] detPowModule k (-1) := z
    change ∃ d : Fin 3 → k, z₀ = _
    induction z₀ using TensorProduct.inductionOn with
    | add x y hx hy =>
      obtain ⟨dx, hdx⟩ := hx; obtain ⟨dy, hdy⟩ := hy
      refine ⟨dx + dy, ?_⟩
      rw [hdx, hdy]; simp only [Pi.add_apply, add_smul]; abel
    | tmul x r =>
      let r' : k := r
      have hxr : (x ⊗ₜ[k] r : symPowStd k 2 ⊗[k] detPowModule k (-1)) = mkP (r' • x) := by
        rw [show r = r' • oneD from ((smul_eq_mul r' (1 : k)).trans (mul_one r')).symm,
          TensorProduct.tmul_smul]; rfl
      refine ⟨fun i ↦ c (r' • x) i, ?_⟩
      rw [hxr]; conv_lhs => rw [symPow2_expand k (r' • x), Fin.sum_univ_three]
      rw [hmkP_add, hmkP_add, hmkP_smul, hmkP_smul, hmkP_smul]
  have hφ_b (i j : Fin 3) : (φ (mkP (b i))) (mkP (b j)) =
      ![![(0 : k), 0, 2], ![0, -1, 0], ![2, 0, 0]] i j := by
    dsimp only [φ]
    rw [dualOfPairing_apply]
    change (symPow2Form k (((symPowStdBasis k 2 (deg2List i) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) : P) ⊗ₜ[k]
      (symPowStdBasis k 2 (deg2List j) ⊗ₜ[k] ((1 : k) : detPowModule k (-1)) : P))) : k) = _
    exact symPow2Form_b_b k i j
  let u := h2.unit
  have hu2 : (u : k)⁻¹ * 2 = 1 := by simpa [u] using u.inv_mul
  let ψInv : Module.Dual k P →ₗ[k] P :=
    { toFun := fun f ↦ ((u : k)⁻¹ * f (mkP (b 2))) • mkP (b 0) +
        (-f (mkP (b 1))) • mkP (b 1) + ((u : k)⁻¹ * f (mkP (b 0))) • mkP (b 2)
      map_add' := fun f g ↦ by simp only [LinearMap.add_apply, mul_add, neg_add, add_smul]; abel
      map_smul' := fun r f ↦ by
        simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul]
        have hm (x : k) : (u : k)⁻¹ * (r * x) = r * ((u : k)⁻¹ * x) := by ring
        have hn (x : k) : -(r * x) = r * -x := by ring
        rw [hm, hn, hm] }
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.mpr ⟨ψInv, fun z ↦ ?_, fun f ↦ ?_⟩
    · obtain ⟨d, rfl⟩ := hP_exp z
      change ψInv (φ ((d 0 • mkP (b 0) + d 1 • mkP (b 1)) + d 2 • mkP (b 2))) = _
      simp only [map_add, map_smul]
      have h0 : ψInv (φ (mkP (b 0))) = mkP (b 0) := by
        dsimp only [ψInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hφ_b 0 2, hφ_b 0 1, hφ_b 0 0]; simp [hu2]
      have h1 : ψInv (φ (mkP (b 1))) = mkP (b 1) := by
        dsimp only [ψInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hφ_b 1 2, hφ_b 1 1, hφ_b 1 0]; simp
      have h2' : ψInv (φ (mkP (b 2))) = mkP (b 2) := by
        dsimp only [ψInv, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hφ_b 2 2, hφ_b 2 1, hφ_b 2 0]; simp [hu2]
      rw [h0, h1, h2']
    · ext y
      obtain ⟨d, rfl⟩ := hP_exp y
      change φ (ψInv f) ((d 0 • mkP (b 0) + d 1 • mkP (b 1)) + d 2 • mkP (b 2)) = _
      dsimp only [ψInv, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hφ_b 0 0, hφ_b 1 0, hφ_b 2 0, hφ_b 0 1, hφ_b 1 1, hφ_b 2 1, hφ_b 0 2, hφ_b 1 2, hφ_b 2 2]
      dsimp; norm_num
      calc _ = d 0 * (f (mkP (b 0)) * ((u : k)⁻¹ * 2)) + d 1 * f (mkP (b 1)) +
              d 2 * (f (mkP (b 2)) * ((u : k)⁻¹ * 2)) := by ring
        _ = _ := by rw [hu2]; ring
  have h12 : (-1 : ℤ) + ((2 : ℕ) : ℤ) = 1 := by omega
  let eNP : nablaSL k 1 ≅ P :=
    (eqToIso (congrArg (nablaWeight k (-1)) h12.symm)).trans
      (Classical.choice (nablaWeight_iso_symPow_det k 2 (-1)))
  have _ : Module.Finite k (nablaSL k 1) := (nablaSL_finite_flat k 1).1
  have _ : Module.Projective k (nablaSL k 1) := nablaSL_projective k 1
  letI : TauCeti.Comodule k (OGL2 k) (Module.Dual k (nablaSL k 1)) :=
    TauCeti.Comodule.dual k (OGL2 k) (nablaSL k 1)
  let N₁Dual := TauCeti.ComoduleCat.of k (OGL2 k) (Module.Dual k (nablaSL k 1))
  let ePPDual := isoOfBijectiveHom k φ hbij
  let ψDual := dualOfPairing k (tensorMapGL2 k (𝟙 N₁Dual) eNP.inv ≫ dualEval k (nablaSL k 1))
  have hbijD : Function.Bijective ψDual := by
    have heq : (ψDual : Module.Dual k (nablaSL k 1) → Module.Dual k P) =
        (TauCeti.ComoduleCat.isoToLinearEquiv k (OGL2 k) eNP.symm).dualMap := by
      ext (g : N₁Dual) x; exact dualOfPairing_apply k _ g x
    rw [heq]
    exact (TauCeti.ComoduleCat.isoToLinearEquiv k (OGL2 k) eNP.symm).dualMap.bijective
  let eDual := isoOfBijectiveHom k ψDual hbijD
  exact (Classical.choice (nablaSL_dual_iso_weylSL k 1)).symm.trans (eDual.trans (ePPDual.symm.trans eNP.symm))

lemma bToT_gl2ToB_matEntry (k : Type u) [Field k] (i j : Fin 2) :
    (bToT k).hom ((gl2ToB k).hom (matEntry k i j)) =
      if i = j then MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (ULift.up i) (1 : ℤ))) (1 : k) else 0 := by
  have hcomp := congrArg (fun h ↦ h.hom (matEntry k i j))
    (TauCeti.GeneralLinear.UpperTriangular.coordinateMap_comp_diagonalTorusCoordinateMap k 2)
  change (bToT k).hom ((gl2ToB k).hom (matEntry k i j)) = _ at hcomp
  rw [hcomp, matEntry, TauCeti.GeneralLinear.genericMatrix_apply]
  simpa using TauCeti.GeneralLinear.diagonalTorusCoordinateMap_X (R := k) (N := 2) i j

lemma symPowStdBasis_mem_tWeightSpace (k : Type u) [Field k] (n : ℕ)
    (d : {d : Fin 2 →₀ ℕ // d.degree = n}) :
    ((symPowStdBasis k n d : symPowStd k n) : (resB k).obj (symPowStd k n)) ∈
      tWeightSpace k (bResT k ((resB k).obj (symPowStd k n))) (d.1 0 : ℤ) (d.1 1 : ℤ) := by
  let _ := stdComodule k; let _ := TauCeti.Comodule.symmetricAlgebra k (OGL2 k) (Std k)
  let pB : (resB k).obj (symPowStd k n) := symPowStdBasis k n d
  change pB ∈ _; rw [mem_tWeightSpace]
  apply Module.Flat.rTensor_preserves_injective_linearMap
    (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n))
    Subtype.val_injective
  let fT : OGL2 k →ₐ[k] OT k := ((bToT k).hom.toAlgHom).comp ((gl2ToB k).hom.toAlgHom)
  let ρT : SymmetricAlgebra k (Std k) →ₐ[k] SymmetricAlgebra k (Std k) ⊗[k] OT k :=
    (Algebra.TensorProduct.map (AlgHom.id k _) fT).comp
      (TauCeti.Comodule.symmetricAlgebraCoact k (OGL2 k) (Std k))
  let p : TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n := symPowStdBasis k n d
  have hsub : (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n)).rTensor (OT k)
      (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (symPowStd k n)) pB) =
      ρT p.1 := by
    have h1 : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (symPowStd k n)) pB =
        LinearMap.lTensor (symPowStd k n) (bToT k).hom.toLinearMap
          (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (symPowStd k n)) pB) :=
      LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor
        (M := (resB k).obj (symPowStd k n)) (bToT k).hom.toCoalgHom) pB
    let pG : symPowStd k n := symPowStdBasis k n d
    have h2 : TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (symPowStd k n)) pB =
        LinearMap.lTensor (symPowStd k n) (gl2ToB k).hom.toLinearMap
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) pG) :=
      LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor
        (M := symPowStd k n) (gl2ToB k).hom.toCoalgHom) pG
    have hcomp_l : (LinearMap.lTensor (symPowStd k n) (bToT k).hom.toLinearMap)
        ((LinearMap.lTensor (symPowStd k n) (gl2ToB k).hom.toLinearMap)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) pG)) =
        (LinearMap.lTensor (symPowStd k n)
          ((bToT k).hom.toLinearMap ∘ₗ (gl2ToB k).hom.toLinearMap))
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) pG) := by
      rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have htop : (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n)).rTensor (OT k)
          (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (symPowStd k n)) pB) =
        ((SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n)).rTensor (OT k) ∘ₗ
          LinearMap.lTensor (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n)
            ((bToT k).hom.toLinearMap ∘ₗ (gl2ToB k).hom.toLinearMap))
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k)
            (M := TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n) p) := by
      rw [h1, h2, hcomp_l]; rfl
    rw [htop, LinearMap.rTensor_comp_lTensor, ← LinearMap.lTensor_comp_rTensor]
    have hsubG := TauCeti.Subcomodule.subtype_rTensor_coact
      (TauCeti.Comodule.symmetricPowerSubcomodule k (OGL2 k) (Std k) n) p
    rw [TauCeti.Comodule.symmetricAlgebra_coact] at hsubG
    rw [LinearMap.comp_apply, hsubG]; rfl
  let x₀ := SymmetricAlgebra.ι k (Std k) (Pi.single 0 (1 : k))
  let x₁ := SymmetricAlgebra.ι k (Std k) (Pi.single 1 (1 : k))
  have hx0 : ρT x₀ = x₀ ⊗ₜ[k] MonoidAlgebra.single (torusWeight.{u} 1 0) (1 : k) := by
    simp only [ρT, x₀, AlgHom.comp_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      ← TauCeti.GeneralLinear.genericMatrix_apply]
    change x₀ ⊗ₜ[k] (bToT k).hom ((gl2ToB k).hom (matEntry k 0 0)) +
      x₁ ⊗ₜ[k] (bToT k).hom ((gl2ToB k).hom (matEntry k 1 0)) = _
    rw [bToT_gl2ToB_matEntry k 0 0, bToT_gl2ToB_matEntry k 1 0]; simp [torusWeight]; rfl
  have hx1 : ρT x₁ = x₁ ⊗ₜ[k] MonoidAlgebra.single (torusWeight.{u} 0 1) (1 : k) := by
    simp only [ρT, x₁, AlgHom.comp_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι,
      TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun,
      Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      ← TauCeti.GeneralLinear.genericMatrix_apply]
    change x₀ ⊗ₜ[k] (bToT k).hom ((gl2ToB k).hom (matEntry k 0 1)) +
      x₁ ⊗ₜ[k] (bToT k).hom ((gl2ToB k).hom (matEntry k 1 1)) = _
    rw [bToT_gl2ToB_matEntry k 0 1, bToT_gl2ToB_matEntry k 1 1]; simp [torusWeight]; rfl
  have hpow (g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ)) (m : ℕ) :
      (MonoidAlgebra.single g (1 : k)) ^ m = MonoidAlgebra.single (g ^ m) (1 : k) := by
    induction m with
    | zero => simp [MonoidAlgebra.one_def]
    | succ m ih => rw [pow_succ, ih, MonoidAlgebra.single_mul_single, one_mul, pow_succ]
  have hw_eq : torusWeight.{u} 1 0 ^ d.1 0 * torusWeight.{u} 0 1 ^ d.1 1 =
      torusWeight.{u} (d.1 0 : ℤ) (d.1 1 : ℤ) := by
    apply Multiplicative.toAdd.injective; ext ⟨i⟩; fin_cases i <;> simp [torusWeight]
  change (SMulMemClass.subtype _).rTensor (OT k)
      (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (symPowStd k n)) pB) =
    p.1 ⊗ₜ[k] _
  rw [hsub, symPowStdBasis_val k n d, map_mul, map_pow, map_pow, hx0, hx1,
    Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, hpow, hpow, MonoidAlgebra.single_mul_single, one_mul, hw_eq]
  rw [← symPowStdBasis_val k n d]; rfl

lemma symPowStdDualBasis_mem_tWeightSpace (k : Type u) [Field k] (n : ℕ)
    (d : {d : Fin 2 →₀ ℕ // d.degree = n}) :
    let _ := finite_degree_eq n
    let _ : TauCeti.Comodule k (OGL2 k) (Module.Dual k (symPowStd k n)) :=
      TauCeti.Comodule.dual k (OGL2 k) (symPowStd k n)
    ((symPowStdBasis k n).dualBasis d : (resB k).obj (TauCeti.ComoduleCat.of k (OGL2 k)
        (Module.Dual k (symPowStd k n)))) ∈
      tWeightSpace k (bResT k ((resB k).obj (TauCeti.ComoduleCat.of k (OGL2 k)
        (Module.Dual k (symPowStd k n))))) (-(d.1 0 : ℤ)) (-(d.1 1 : ℤ)) := by
  let := finite_degree_eq n
  let : TauCeti.Comodule k (OGL2 k) (Module.Dual k (symPowStd k n)) :=
    TauCeti.Comodule.dual k (OGL2 k) (symPowStd k n)
  let db : (resB k).obj (TauCeti.ComoduleCat.of k (OGL2 k) (Module.Dual k (symPowStd k n))) :=
    (symPowStdBasis k n).dualBasis d
  change db ∈ _; rw [mem_tWeightSpace]
  apply (dualTensorHomEquiv k (symPowStd k n) (OT k)).injective
  refine (symPowStdBasis k n).ext fun d' ↦ ?_
  have hf : ∀ (z : Module.Dual k (symPowStd k n) ⊗[k] OGL2 k) (v : symPowStd k n),
      dualTensorHom k (symPowStd k n) (OT k)
        (((bToT k).hom.toLinearMap ∘ₗ (gl2ToB k).hom.toLinearMap).lTensor _ z) v =
        ((bToT k).hom ((gl2ToB k).hom (dualTensorHom k (symPowStd k n) (OGL2 k) z v))) := by
    intro z v
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul ψ h => simp [dualTensorHom_apply]; rfl
  let db₀ : Module.Dual k (symPowStd k n) := db
  have hcomp : (TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
      ((TensorProduct.map LinearMap.id (gl2ToB k).hom.toLinearMap)
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) db₀)) =
      ((bToT k).hom.toLinearMap ∘ₗ (gl2ToB k).hom.toLinearMap).lTensor _
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) db₀) := by
    rw [← LinearMap.lTensor_def, ← LinearMap.lTensor_def, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
  change dualTensorHom k (symPowStd k n) (OT k)
      ((TensorProduct.map LinearMap.id (bToT k).hom.toLinearMap)
        ((TensorProduct.map LinearMap.id (gl2ToB k).hom.toLinearMap)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) db₀))) (symPowStdBasis k n d') =
    dualTensorHom k (symPowStd k n) (OT k)
      (db₀ ⊗ₜ[k] MonoidAlgebra.single (torusWeight.{u} (-(d.1 0 : ℤ)) (-(d.1 1 : ℤ))) (1 : k))
      (symPowStdBasis k n d')
  rw [hcomp, TauCeti.Comodule.dual_coact, hf,
    TauCeti.Comodule.dualTensorHom_dualCoact_apply,
    BialgHomClass.map_antipode (gl2ToB k).hom, BialgHomClass.map_antipode (bToT k).hom,
    TauCeti.Comodule.matrixCoefficient_def]
  have hmc : (bToT k).hom ((gl2ToB k).hom (TensorProduct.lid k (OGL2 k)
      (TensorProduct.map ((symPowStdBasis k n).dualBasis d) LinearMap.id
        (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) (symPowStdBasis k n d'))))) =
      TensorProduct.lid k (OT k) (TensorProduct.map ((symPowStdBasis k n).dualBasis d) LinearMap.id
        (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom
          (M := (resB k).obj (symPowStd k n)) ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)))) := by
    have hcore : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom
          (M := (resB k).obj (symPowStd k n)) ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)) =
        ((bToT k).hom.toLinearMap ∘ₗ (gl2ToB k).hom.toLinearMap).lTensor (symPowStd k n)
          (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) (symPowStdBasis k n d')) := by
      have h1 : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom (M := (resB k).obj (symPowStd k n))
            ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)) =
          LinearMap.lTensor (symPowStd k n) (bToT k).hom.toLinearMap
            (TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (symPowStd k n))
              ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n))) :=
        LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor
          (M := (resB k).obj (symPowStd k n)) (bToT k).hom.toCoalgHom) _
      have h2 : TauCeti.Comodule.coact (R := k) (C := OB k) (M := (resB k).obj (symPowStd k n))
            ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)) =
          LinearMap.lTensor (symPowStd k n) (gl2ToB k).hom.toLinearMap
            (TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n) (symPowStdBasis k n d')) :=
        LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor
          (M := symPowStd k n) (gl2ToB k).hom.toCoalgHom) (symPowStdBasis k n d')
      rw [h1, h2, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    rw [hcore]
    generalize TauCeti.Comodule.coact (R := k) (C := OGL2 k) (M := symPowStd k n)
      (symPowStdBasis k n d') = z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul v h =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.lTensor_tmul,
        TensorProduct.lid_tmul, LinearMap.comp_apply, map_smul]; rfl
  have hwt := (mem_tWeightSpace k (bResT k ((resB k).obj (symPowStd k n)))).mp
    (symPowStdBasis_mem_tWeightSpace k n d')
  have hwt' : TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom
      (M := (resB k).obj (symPowStd k n))
      ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)) =
      ((symPowStdBasis k n d' : symPowStd k n) ⊗ₜ[k]
        MonoidAlgebra.single (torusWeight.{u} (d'.1 0 : ℤ) (d'.1 1 : ℤ)) (1 : k) :
        symPowStd k n ⊗[k] OT k) := hwt
  have hval_eval : TensorProduct.lid k (OT k) (TensorProduct.map ((symPowStdBasis k n).dualBasis d) LinearMap.id
      (TauCeti.Comodule.corestrictCoact (bToT k).hom.toCoalgHom
        (M := (resB k).obj (symPowStd k n)) ((symPowStdBasis k n d' : symPowStd k n) : (resB k).obj (symPowStd k n)))) =
      ((symPowStdBasis k n).dualBasis d (symPowStdBasis k n d')) •
        MonoidAlgebra.single (torusWeight.{u} (d'.1 0 : ℤ) (d'.1 1 : ℤ)) (1 : k) := by
    rw [hwt', TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.lid_tmul]
  rw [hmc, hval_eval, dualTensorHom_apply]
  by_cases hdd : d = d'
  · subst hdd
    have hdb1 : db₀ (symPowStdBasis k n d) = 1 := by
      change ((symPowStdBasis k n).dualBasis d) (symPowStdBasis k n d) = 1
      simp
    rw [show ((symPowStdBasis k n).dualBasis d) (symPowStdBasis k n d) = 1 from hdb1,
      one_smul, MonoidAlgebra.antipode_single, HopfAlgebra.antipode_one, one_smul]
    refine congrArg (fun g : Multiplicative (ULift.{u} (Fin 2) →₀ ℤ) ↦ MonoidAlgebra.single g (1 : k)) ?_
    apply Multiplicative.toAdd.injective; ext ⟨i⟩; fin_cases i <;> simp [torusWeight]
  · have hdb0 : db₀ (symPowStdBasis k n d') = 0 := by
      change ((symPowStdBasis k n).dualBasis d) (symPowStdBasis k n d') = 0
      simp [Ne.symm hdd]
    rw [show ((symPowStdBasis k n).dualBasis d) (symPowStdBasis k n d') = 0 from hdb0,
      zero_smul, map_zero, zero_smul]

end FieldLevelHelpers

end TiltingFieldHelper

end RationalGL2
