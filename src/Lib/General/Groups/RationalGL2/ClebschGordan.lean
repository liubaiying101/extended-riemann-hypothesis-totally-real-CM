module

public import Lib.General.Groups.RationalGL2.CohomologyBaseChange
public import Lib.General.Groups.RationalGL2.InductionCofree
public import Lib.General.Groups.RationalGL2.KempfVanishing
public import Lib.General.Groups.RationalGL2.RationalModules
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Lib.General.Groups.RationalGL2.InductionBasic
import Lib.General.Groups.RationalGL2.KempfVanishingCore
import Lib.General.Groups.RationalGL2.NablaSymPow
import Lib.General.Groups.RationalGL2.RightDerivedLES
import Lib.General.Groups.RationalGL2.TensorIdentity
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.Coalgebra.Comodule.EnoughInjectives
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison

/-!
# Clebsch–Gordan filtrations, good filtrations, and base-change compatibility

This module defines `HasGoodFiltration` (over fields), `IsGoodFiniteIntModule`, and
`IsGoodIntModule` (over `ℤ`), and proves the elementary `GL₂` Clebsch–Gordan / Mathieu–Donkin
tensor-closure statements over every commutative ring and field:

* One-step Borel filtration `0 → Symⁿ(std)|_B ⊗ χ(1, 0) → Sym^{n+1}(std)|_B → χ(0, n + 1) → 0`.
* Integral Clebsch–Gordan exact sequence `0 → det ⊗ ∇(n₁ - 1) ⊗ ∇(n₂ - 1) → ∇(n₁) ⊗ ∇(n₂) → ∇(n₁ + n₂) → 0`
  for `1 ≤ n₁ ≤ n₂`, specializing at `n₁ = n₂ = 1` (twisted by `det⁻¹`) to
  `0 → ∇₀(0) → adObj R → ∇₀(2) → 0`.
* Good-filtration closure under tensor products (`hasGoodFiltration_tensor`).
* Base-change compatibility of standard modules and `isGoodFiniteIntModule_basic`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

section GoodFiltrations

/-- Inductive predicate for a finite good filtration of a rational `GL₂`-module over a field `k`:
built from zero and costandard modules `∇(a, b)` (`a ≤ b`) by extensions. -/
inductive HasGoodFiltration (k : Type u) [Field k] : GL2Mod k → Prop
  | zero {V : GL2Mod k} (h : Limits.IsZero V) : HasGoodFiltration k V
  | nabla {V : GL2Mod k} (a b : ℤ) (hab : a ≤ b) (e : V ≅ nablaWeight k a b) :
      HasGoodFiltration k V
  | ext {V : GL2Mod k} {S : ShortComplex (GL2Mod k)} (hS : S.ShortExact)
      (h₁ : HasGoodFiltration k S.X₁) (h₃ : HasGoodFiltration k S.X₃) (e : V ≅ S.X₂) :
      HasGoodFiltration k V

/-- A finite-rank `ℤ`-flat `GL₂`-module whose base change to every algebraically closed field
has a good filtration (`BS2` L640). -/
def IsGoodFiniteIntModule (V : GL2Mod ℤ) : Prop :=
  Module.Flat ℤ V ∧ Module.Finite ℤ V ∧
    ∀ (k : Type) [Field k] [IsAlgClosed k], HasGoodFiltration k (gl2BaseChange k V)

/-- A `ℤ`-flat `GL₂`-module decomposing as a direct sum of finite-rank good `GL₂`-modules
(`BS2` L648). -/
def IsGoodIntModule (V : GL2Mod ℤ) : Prop :=
  Module.Flat ℤ V ∧
    ∃ (ι : Type) (_ : DecidableEq ι) (W : ι → GL2Mod ℤ) (incl : ∀ α, W α ⟶ V),
      (∀ α, Function.Injective (toGL2LinearMap ℤ (incl α))) ∧
        DirectSum.IsInternal (fun α ↦ LinearMap.range (toGL2LinearMap ℤ (incl α))) ∧
          ∀ α, IsGoodFiniteIntModule (W α)

end GoodFiltrations

section Helpers
variable {R H : Type u} [CommRing R] [CommRing H] [Bialgebra R H]

private noncomputable abbrev tensorObj (M N : TauCeti.ComoduleCat.{u, u, u} R H) : TauCeti.ComoduleCat.{u, u, u} R H := ⟨SemimoduleCat.of R (M ⊗[R] N), TauCeti.Comodule.tensor R H M N⟩
private noncomputable abbrev groupLikeObj (g : GroupLike R H) : TauCeti.ComoduleCat.{u, u, u} R H := ⟨SemimoduleCat.of R R, TauCeti.Comodule.groupLike g⟩
private noncomputable def tensorHom {M M' N N' : TauCeti.ComoduleCat.{u, u, u} R H} (f : M ⟶ M') (g : N ⟶ N') : tensorObj M N ⟶ tensorObj M' N' :=
  letI := (tensorObj M N).instComodule; letI := (tensorObj M' N').instComodule; TauCeti.Comodule.Hom.tensorMap f g
private lemma tensorHom_ext {M M' N N' : TauCeti.ComoduleCat.{u, u, u} R H} {f g : tensorObj M N ⟶ tensorObj M' N'} (h : ∀ m n, f (m ⊗ₜ[R] n) = g (m ⊗ₜ[R] n)) : f = g :=
  TauCeti.ComoduleCat.hom_ext R H (LinearMap.congr_fun (TensorProduct.ext' (M := M) (N := N) h : (⟨⟨f, map_add f⟩, map_smul f⟩ : (M ⊗[R] N) →ₗ[R] (M' ⊗[R] N')) = ⟨⟨g, map_add g⟩, map_smul g⟩))
private lemma tensorHom_comp {M M' M'' N N' N'' : TauCeti.ComoduleCat.{u, u, u} R H} (f₁ : M ⟶ M') (f₂ : M' ⟶ M'') (g₁ : N ⟶ N') (g₂ : N' ⟶ N'') : tensorHom f₁ g₁ ≫ tensorHom f₂ g₂ = tensorHom (f₁ ≫ f₂) (g₁ ≫ g₂) := tensorHom_ext fun _ _ ↦ rfl
private lemma tensorHom_zero_left {M M' N N' : TauCeti.ComoduleCat.{u, u, u} R H} (g : N ⟶ N') : tensorHom (0 : M ⟶ M') g = 0 := tensorHom_ext fun m n ↦ by change (0 : M ⟶ M') m ⊗ₜ[R] g n = 0; simp
private noncomputable def tensorIso {M M' N N' : TauCeti.ComoduleCat.{u, u, u} R H} (e₁ : M ≅ M') (e₂ : N ≅ N') : tensorObj M N ≅ tensorObj M' N' where
  hom := tensorHom e₁.hom e₂.hom; inv := tensorHom e₁.inv e₂.inv
  hom_inv_id := by rw [tensorHom_comp, e₁.hom_inv_id, e₂.hom_inv_id]; exact tensorHom_ext fun _ _ ↦ rfl
  inv_hom_id := by rw [tensorHom_comp, e₁.inv_hom_id, e₂.inv_hom_id]; exact tensorHom_ext fun _ _ ↦ rfl
private noncomputable def tensorComm (M N : TauCeti.ComoduleCat.{u, u, u} R H) : tensorObj M N ≅ tensorObj N M :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := H) (M := tensorObj M N) (N := tensorObj N M) (TensorProduct.comm R M N) (TensorProduct.ext' fun m n ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]; exact TauCeti.Comodule.tensorCombine_comm _ _)
private noncomputable def tensorAssoc (M N P : TauCeti.ComoduleCat.{u, u, u} R H) : tensorObj (tensorObj M N) P ≅ tensorObj M (tensorObj N P) :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := H) (M := tensorObj (tensorObj M N) P) (N := tensorObj M (tensorObj N P)) (TensorProduct.assoc R M N P) (TensorProduct.ext' fun x p ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul m n => simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]; exact TauCeti.Comodule.tensorCombine_assoc _ _ _)
private noncomputable def tensorRidTrivial (M : TauCeti.ComoduleCat.{u, u, u} R H) : tensorObj M (groupLikeObj (1 : GroupLike R H)) ≅ M :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := H) (M := tensorObj M (groupLikeObj (1 : GroupLike R H))) (N := M) (TensorProduct.rid R M) (TensorProduct.ext' fun m (r : R) ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply, GroupLike.val_one, map_smul]; exact TauCeti.Comodule.tensorCombine_rid _ r)
private noncomputable def tensorLidTrivial (M : TauCeti.ComoduleCat.{u, u, u} R H) : tensorObj (groupLikeObj (1 : GroupLike R H)) M ≅ M := (tensorComm _ M).trans (tensorRidTrivial M)
private noncomputable def tensorGroupLike (g₁ g₂ : GroupLike R H) : tensorObj (groupLikeObj g₁) (groupLikeObj g₂) ≅ groupLikeObj (g₁ * g₂) :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := H) (M := tensorObj (groupLikeObj g₁) (groupLikeObj g₂)) (N := groupLikeObj (g₁ * g₂)) (TensorProduct.rid R R) (TensorProduct.ext' fun (a b : R) ↦ by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply, TauCeti.Comodule.tensorCombine_tmul_tmul, GroupLike.val_mul, smul_eq_mul])
private lemma tensor_shortExact [Module.Flat R H] {S : ShortComplex (TauCeti.ComoduleCat.{u, u, u} R H)} (hS : S.ShortExact) (P : TauCeti.ComoduleCat.{u, u, u} R H) [Module.Flat R P] :
    (ShortComplex.mk (tensorHom S.f (𝟙 P)) (tensorHom S.g (𝟙 P)) (by rw [tensorHom_comp, S.zero, tensorHom_zero_left])).ShortExact :=
  TauCeti.ComoduleCat.shortComplex_shortExact _ (Module.Flat.rTensor_exact P (S.comoduleCat_exact_iff_function_exact.mp hS.exact)) (Module.Flat.rTensor_preserves_injective_linearMap _ hS.comoduleCat_injective_f) (LinearMap.rTensor_surjective P hS.comoduleCat_surjective_g)
private lemma isZero_tensor_right (M : TauCeti.ComoduleCat.{u, u, u} R H) {Z : TauCeti.ComoduleCat.{u, u, u} R H} (hZ : Limits.IsZero Z) : Limits.IsZero (tensorObj M Z) := by
  rw [Limits.IsZero.iff_id_eq_zero] at hZ ⊢; rw [← tensorHom_ext (f := tensorHom (𝟙 M) (𝟙 Z)) (g := 𝟙 (tensorObj M Z)) fun _ _ ↦ rfl, hZ]; exact tensorHom_ext fun m n ↦ by change (𝟙 M) m ⊗ₜ[R] (0 : Z ⟶ Z) n = 0; simp
end Helpers

private noncomputable def nablaIsoSymPowStd {R : Type u} [CommRing R] (n : ℕ) : nabla R n ≅ symPowStd R n :=
  (by simpa only [zero_add] using Classical.choice (nablaWeight_iso_symPow_det R n 0) : nabla R n ≅ tensorGL2 R (symPowStd R n) (detPowModule R 0)).trans (by change tensorObj (symPowStd R n) (groupLikeObj (detGroupLike R ^ (0 : ℤ))) ≅ _; rw [zpow_zero]; exact tensorRidTrivial _)
private lemma hasGoodFiltration_of_iso {k : Type u} [Field k] {V W : GL2Mod k} (e : V ≅ W) (hW : HasGoodFiltration k W) : HasGoodFiltration k V := by
  cases hW with
  | zero h => exact .zero (Limits.IsZero.of_iso h e)
  | nabla a b hab e' => exact .nabla a b hab (e.trans e')
  | ext hS h₁ h₃ e' => exact .ext hS h₁ h₃ (e.trans e')

section ClebschGordan
variable (R : Type u) [CommRing R]

/-- One-step Borel filtration of symmetric powers over any commutative ring `R`:
`0 → Symⁿ(std)|_B ⊗ χ(1, 0) → Sym^{n+1}(std)|_B → χ(0, n + 1) → 0`. -/
theorem exists_shortExact_symPowStd_borel (n : ℕ) :
    ∃ S : ShortComplex (BMod R), S.ShortExact ∧ Nonempty (S.X₁ ≅ tensorB R ((resB R).obj (symPowStd R n)) (charModule R 1 0)) ∧
        Nonempty (S.X₂ ≅ (resB R).obj (symPowStd R (n + 1))) ∧ Nonempty (S.X₃ ≅ charModule R 0 (n + 1 : ℕ)) := by
  let _ := stdComodule R; let _ := TauCeti.Comodule.symmetricAlgebra R (OGL2 R) (Std R)
  let eMv : SymmetricAlgebra R (Std R) ≃ₐ[R] MvPolynomial (Fin 2) R := SymmetricAlgebra.equivMvPolynomial (Pi.basisFun R (Fin 2))
  let x₀ : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 0 1); let x₁ : SymmetricAlgebra R (Std R) := SymmetricAlgebra.ι R (Std R) (Pi.single 1 1)
  have heMv_x₀ : eMv x₀ = MvPolynomial.X 0 := by simp [eMv, x₀]
  have hmem_deg : ∀ {y : SymmetricAlgebra R (Std R)} {m : ℕ}, eMv y ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R m → y ∈ TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m := fun {y m} hy ↦ by
    obtain ⟨z, hz, hzy⟩ := (TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) (Pi.basisFun R (Fin 2)) m).symm ▸ hy; rw [← eMv.injective hzy]; exact TauCeti.Comodule.mem_symmetricPowerSubcomodule.mpr hz
  have hdeg_mem : ∀ {y : SymmetricAlgebra R (Std R)} {m : ℕ}, y ∈ TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m → eMv y ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R m := fun {y m} hy ↦ by
    rw [← TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial R (Std R) (Pi.basisFun R (Fin 2)) m]; exact ⟨y, TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp hy, rfl⟩
  let mulX₀ : symPowStd R n →ₗ[R] symPowStd R (n + 1) :=
    { toFun := fun p ↦ ⟨x₀ * p.1, hmem_deg (by let p' : symPowStd R n := p; rw [map_mul, heMv_x₀, MvPolynomial.mem_homogeneousSubmodule]; convert (MvPolynomial.isHomogeneous_X R (0 : Fin 2)).mul ((MvPolynomial.mem_homogeneousSubmodule n _).mp (hdeg_mem p'.2)) using 1; rw [Nat.add_comm])⟩, map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _), map_smul' := fun _ _ ↦ Subtype.ext (Algebra.mul_smul_comm _ _ _) }
  let fLin : tensorB R ((resB R).obj (symPowStd R n)) (charModule R 1 0) →ₗ[R] (resB R).obj (symPowStd R (n + 1)) := mulX₀.comp (TensorProduct.rid R (symPowStd R n)).toLinearMap
  let ρB : SymmetricAlgebra R (Std R) →ₐ[R] SymmetricAlgebra R (Std R) ⊗[R] OB R := (Algebra.TensorProduct.map (AlgHom.id R _) (gl2ToB R).hom.toAlgHom).comp (TauCeti.Comodule.symmetricAlgebraCoact R (OGL2 R) (Std R))
  have hcoact_sub (m : ℕ) (p : (resB R).obj (symPowStd R m)) : (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m)).rTensor (OB R) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R m)) p) = ρB p.1 := by
    let p' : symPowStd R m := p; erw [LinearMap.congr_fun (TauCeti.Comodule.corestrictCoact_eq_lTensor (M := symPowStd R m) (gl2ToB R).hom.toCoalgHom) p']
    have hl : ((SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m)).rTensor (OB R)).comp ((gl2ToB R).hom.toCoalgHom.toLinearMap.lTensor (symPowStd R m)) = (TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap).comp ((SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) m)).rTensor (OGL2 R)) := TensorProduct.ext' fun _ _ ↦ rfl
    rw [LinearMap.comp_apply ((gl2ToB R).hom.toCoalgHom.toLinearMap.lTensor (symPowStd R m))]; erw [← LinearMap.comp_apply, hl, LinearMap.comp_apply, TauCeti.Subcomodule.subtype_rTensor_coact]; rw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.symmetricAlgebra_coact]; rfl
  have hρB_tmul (j : Fin 2) : ρB (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) = ∑ i : Fin 2, SymmetricAlgebra.ι R (Std R) (Pi.single i 1) ⊗ₜ[R] borelEntry R i j := by
    simp only [ρB, AlgHom.comp_apply, TauCeti.Comodule.symmetricAlgebraCoact_ι, TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun, Fin.sum_univ_two, map_add, LinearMap.rTensor_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
  have hρBx₀ : ρB x₀ = x₀ ⊗ₜ[R] (weightChar R 1 0 : OB R) := by rw [show x₀ = SymmetricAlgebra.ι R (Std R) (Pi.single 0 1) from rfl, hρB_tmul 0, Fin.sum_univ_two, borelEntry_one_zero R, TensorProduct.tmul_zero, add_zero]; simp [weightChar, borelDiagGroupLike]
  let f : tensorB R ((resB R).obj (symPowStd R n)) (charModule R 1 0) ⟶ (resB R).obj (symPowStd R (n + 1)) :=
    { toLinearMap := fLin
      map_coact := TensorProduct.ext' fun p r ↦ by
        apply Module.Flat.rTensor_preserves_injective_linearMap (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) (n + 1))) Subtype.val_injective
        let r₀ : R := r; erw [LinearMap.comp_apply, hcoact_sub (n + 1) (fLin (p ⊗ₜ[R] r))]
        have hf_val : (SMulMemClass.subtype _).rTensor (OB R) ((TensorProduct.map fLin LinearMap.id) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := tensorB R ((resB R).obj (symPowStd R n)) (charModule R 1 0)) (p ⊗ₜ[R] r))) = r₀ • (ρB x₀ * ρB p.1) := by
          unfold tensorB; rw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]; erw [TauCeti.Comodule.groupLike_coact_apply]; rw [hρBx₀, ← hcoact_sub n p]
          generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R n)) p = z
          induction z using TensorProduct.inductionOn with
          | add a b ha hb => rw [TensorProduct.add_tmul]; erw [map_add, map_add, map_add, map_add]; rw [ha, hb, mul_add, smul_add]
          | tmul q b =>
            rw [TauCeti.Comodule.tensorCombine_tmul_tmul]; let qr : tensorB R ((resB R).obj (symPowStd R n)) (charModule R 1 0) := q ⊗ₜ[R] r
            have hfq : (fLin qr).1 = r₀ • (x₀ * q.1) := by change x₀ * (r₀ • q.1) = _; exact Algebra.mul_smul_comm r₀ x₀ q.1
            change (fLin qr).1 ⊗ₜ[R] (b * (weightChar R 1 0 : OB R)) = _
            erw [LinearMap.rTensor_tmul, SMulMemClass.subtype_apply, hfq, ← TensorProduct.smul_tmul']; rw [mul_comm b _, Algebra.TensorProduct.tmul_mul_tmul]
        erw [LinearMap.comp_apply, hf_val]; exact (by change ρB (x₀ * (r₀ • p.1)) = _; rw [Algebra.mul_smul_comm, map_smul, map_mul] : ρB (fLin (p ⊗ₜ[R] r)).1 = r₀ • (ρB x₀ * ρB p.1)).symm }
  let φ : SymmetricAlgebra R (Std R) →ₐ[R] R := SymmetricAlgebra.lift (LinearMap.proj (R := R) (1 : Fin 2))
  let ψ : SymmetricAlgebra R (Std R) →ₐ[R] OB R := SymmetricAlgebra.lift ((weightChar R 0 1 : OB R) • ((Algebra.linearMap R (OB R)).comp (LinearMap.proj (R := R) (1 : Fin 2))))
  have hLψ : (Algebra.TensorProduct.lid R (OB R)).toAlgHom.comp ((Algebra.TensorProduct.map φ (AlgHom.id R (OB R))).comp ρB) = ψ := by
    apply SymmetricAlgebra.algHom_ext; refine LinearMap.ext fun v ↦ ?_; have hv : v = v 0 • (Pi.single 0 1 : Std R) + v 1 • (Pi.single 1 1 : Std R) := funext fun i ↦ by fin_cases i <;> simp
    have hpt (j : Fin 2) : ((Algebra.TensorProduct.lid R (OB R)).toAlgHom.comp ((Algebra.TensorProduct.map φ (AlgHom.id R (OB R))).comp ρB)) (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) = ψ (SymmetricAlgebra.ι R (Std R) (Pi.single j 1)) := by
      dsimp only [AlgHom.comp_apply]; rw [hρB_tmul j, Fin.sum_univ_two, map_add]; fin_cases j <;> simp [ψ, φ, borelEntry_one_zero, weightChar, borelDiagGroupLike]
    rw [hv]; simp only [LinearMap.comp_apply, map_add, map_smul]; erw [hpt 0, hpt 1]; rfl
  have hψ_hom : ∀ (m : ℕ) {x : SymmetricAlgebra R (Std R)}, x ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Std R) m → ψ x = φ x • (weightChar R 0 1 : OB R) ^ m := by
    intro m x hx; induction hx using Submodule.pow_induction_on_left' with
    | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
    | add x y m hx hy ihx ihy => simp [map_add, ihx, ihy, add_smul]
    | mem_mul y hy m x hx ihx => obtain ⟨v, rfl⟩ := hy; have hv : ψ (SymmetricAlgebra.ι R (Std R) v) = φ (SymmetricAlgebra.ι R (Std R) v) • (weightChar R 0 1 : OB R) := (by simp [ψ, φ, Algebra.smul_def, mul_comm]); rw [map_mul, map_mul, ihx, hv, smul_mul_smul_comm, pow_succ']
  let g : (resB R).obj (symPowStd R (n + 1)) ⟶ charModule R 0 (n + 1 : ℕ) :=
    { toLinearMap := φ.toLinearMap.comp (SMulMemClass.subtype _)
      map_coact := LinearMap.ext fun (p : (resB R).obj (symPowStd R (n + 1))) ↦ by
        dsimp only [LinearMap.comp_apply]
        have h1 : TensorProduct.map φ.toLinearMap LinearMap.id ((SMulMemClass.subtype _).rTensor (OB R) (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n + 1))) p)) = (TensorProduct.lid R (OB R)).symm (ψ p.1) := by
          erw [hcoact_sub (n + 1) p]; apply (TensorProduct.lid R (OB R)).injective; rw [LinearEquiv.apply_symm_apply, ← hLψ]; rfl
        have h2 : TensorProduct.map (φ.toLinearMap.comp (SMulMemClass.subtype (TauCeti.Comodule.symmetricPowerSubcomodule R (OGL2 R) (Std R) (n + 1)))) LinearMap.id = (TensorProduct.map φ.toLinearMap LinearMap.id).comp ((SMulMemClass.subtype _).rTensor (OB R)) := TensorProduct.ext' fun _ _ ↦ rfl
        erw [LinearMap.congr_fun h2 (TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj (symPowStd R (n + 1))) p), LinearMap.comp_apply, h1, hψ_hom (n + 1) (TauCeti.Comodule.mem_symmetricPowerSubcomodule.mp p.2)]
        have hw : (weightChar R 0 1 : OB R) ^ (n + 1) = (weightChar R 0 (n + 1 : ℕ) : OB R) := by
          simp only [weightChar, zpow_zero, one_mul, zpow_one]; clear h1 h2 p
          induction n with
          | zero => simp
          | succ k ih => rw [pow_succ, Nat.cast_add, Nat.cast_one, zpow_add_one, GroupLike.val_mul, ih]
        erw [hw, LinearMap.comp_apply, LinearMap.comp_apply, TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.groupLike_coact_apply]
        apply (TensorProduct.lid R (OB R)).injective; erw [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, SMulMemClass.subtype_apply]; rfl }
  have hfg : f ≫ g = 0 := TauCeti.ComoduleCat.hom_ext R (OB R) (LinearMap.congr_fun (TensorProduct.ext' (M := (resB R).obj (symPowStd R n)) (N := charModule R 1 0) fun p r ↦ by
    let r₀ : R := r; change φ (x₀ * (r₀ • p.1)) = 0; rw [Algebra.mul_smul_comm, map_smul, map_mul]; simp [φ, x₀] : (⟨⟨f ≫ g, map_add _⟩, map_smul _⟩ : tensorB R _ _ →ₗ[R] _) = 0))
  have heMv_eval : ∀ x, MvPolynomial.eval ![0, 1] (eMv x) = φ x := fun x ↦ by
    induction x using SymmetricAlgebra.induction with
    | algebraMap r => simp [eMv, φ]
    | ι v => rw [show v = v 0 • (Pi.single 0 1 : Std R) + v 1 • (Pi.single 1 1 : Std R) from funext fun i ↦ by fin_cases i <;> simp]; simp [eMv, φ]
    | mul a b ha hb => simp [map_mul, ha, hb]
    | add a b ha hb => simp [map_add, ha, hb]
  refine ⟨ShortComplex.mk f g hfg, TauCeti.ComoduleCat.shortComplex_shortExact _ ?_ ?_ ?_, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
  · intro p; refine ⟨fun hp ↦ ?_, fun ⟨x, hx⟩ ↦ hx ▸ congrArg (fun k : tensorB R _ _ ⟶ _ ↦ k x) hfg⟩
    let q : MvPolynomial (Fin 2) R := eMv p.1
    have hq_deg : ∀ d ∈ q.support, d 0 + d 1 = n + 1 := fun d hd ↦ by simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using (MvPolynomial.mem_homogeneousSubmodule (n + 1) q).mp (hdeg_mem p.2) (MvPolynomial.mem_support_iff.mp hd)
    have hq_coeff : q.coeff (Finsupp.single 1 (n + 1)) = 0 := by
      have hev : MvPolynomial.eval ![0, 1] q = 0 := by rw [heMv_eval]; exact hp
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 1 (n + 1))] at hev
      · simpa [Fin.prod_univ_two] using hev
      · intro d hd hne; by_cases h0 : d 0 = 0
        · exact absurd (Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by have := hq_deg d hd; simp; omega⟩)) hne
        · simp [Fin.prod_univ_two, h0]
      · intro hmem; rw [Finsupp.notMem_support_iff.mp hmem, zero_mul]
    have hd0 : ∀ d ∈ q.support, 1 ≤ d 0 := fun d hd ↦ by by_contra hlt; have h0 : d 0 = 0 := (by omega); exact (MvPolynomial.mem_support_iff.mp hd) ((Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp [h0], by have := hq_deg d hd; simp; omega⟩) : d = Finsupp.single 1 (n + 1)) ▸ hq_coeff)
    let q' : MvPolynomial (Fin 2) R := ∑ d ∈ q.support, MvPolynomial.monomial (d - Finsupp.single 0 1) (q.coeff d)
    have hq'_hom : q' ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R n := by
      rw [MvPolynomial.mem_homogeneousSubmodule]; refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun d hd ↦ MvPolynomial.isHomogeneous_monomial _ ?_
      have := hq_deg d hd; have := hd0 d hd; rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) (by simp), Fin.sum_univ_two]; simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), tsub_zero]; omega
    have hXq' : MvPolynomial.X 0 * q' = q := by
      rw [Finset.mul_sum]; conv_rhs => rw [q.as_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_; have := hd0 d hd; rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]; exact congrArg (fun d' ↦ MvPolynomial.monomial d' (q.coeff d)) (Finsupp.ext (Fin.forall_fin_two.mpr ⟨by simp; omega, by simp⟩))
    refine ⟨⟨eMv.symm q', hmem_deg (by simpa using hq'_hom)⟩ ⊗ₜ[R] ((1 : R) : charModule R 1 0), Subtype.ext (eMv.injective ?_)⟩; change eMv (x₀ * ((1 : R) • eMv.symm q')) = eMv p.1; rw [one_smul, map_mul, heMv_x₀, eMv.apply_symm_apply, hXq']
  · intro x y hxy; refine (TensorProduct.rid R (symPowStd R n)).injective (Subtype.ext (eMv.injective ?_))
    have h0 : MvPolynomial.X 0 * eMv ((TensorProduct.rid R (symPowStd R n)) x).1 = MvPolynomial.X 0 * eMv ((TensorProduct.rid R (symPowStd R n)) y).1 := by rw [← heMv_x₀, ← map_mul, ← map_mul]; exact congrArg (fun p : (resB R).obj (symPowStd R (n + 1)) ↦ eMv p.1) hxy
    ext d; have h1 := congrArg (fun p : MvPolynomial (Fin 2) R ↦ p.coeff (Finsupp.single 0 1 + d)) h0; rwa [MvPolynomial.coeff_X_mul, MvPolynomial.coeff_X_mul] at h1
  · intro (r : R); refine ⟨⟨r • x₁ ^ (n + 1), Submodule.smul_mem _ r (hmem_deg (by rw [map_pow, show eMv x₁ = MvPolynomial.X 1 by simp [eMv, x₁], MvPolynomial.X_pow_eq_monomial]; exact MvPolynomial.isHomogeneous_monomial 1 (by simp)))⟩, by change φ (r • x₁ ^ (n + 1)) = r; simp [φ, x₁]⟩

/-- Integral Clebsch–Gordan short exact sequence for `1 ≤ n₁ ≤ n₂`:
`0 → det ⊗ ∇(n₁ - 1) ⊗ ∇(n₂ - 1) → ∇(n₁) ⊗ ∇(n₂) → ∇(n₁ + n₂) → 0`. -/
theorem exists_shortExact_nabla_tensor {n₁ n₂ : ℕ} (h₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    ∃ S : ShortComplex (GL2Mod R), S.ShortExact ∧ Nonempty (S.X₁ ≅ tensorGL2 R (detPowModule R 1) (tensorGL2 R (nabla R (n₁ - 1)) (nabla R (n₂ - 1)))) ∧
        Nonempty (S.X₂ ≅ tensorGL2 R (nabla R n₁) (nabla R n₂)) ∧ Nonempty (S.X₃ ≅ nabla R (n₁ + n₂)) := by
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_symPowStd_borel R (n₁ - 1)
  have h1n : n₁ - 1 + 1 = n₁ := Nat.sub_add_cancel h₁; let P : BMod R := charModule R 0 (n₂ : ℤ); have : Module.Flat R P := inferInstanceAs (Module.Flat R R)
  let S' := ShortComplex.mk (tensorHom S.f (𝟙 P)) (tensorHom S.g (𝟙 P)) (by rw [tensorHom_comp, S.zero, tensorHom_zero_left])
  have hw1 : weightChar R 1 0 * weightChar R 0 (n₂ : ℤ) = weightChar R 1 (n₂ : ℤ) := by rw [← weightChar_add, add_zero, zero_add]
  have eX₁ : S'.X₁ ≅ tensorB R ((resB R).obj (symPowStd R (n₁ - 1))) (charModule R 1 (n₂ : ℤ)) := (tensorIso e₁ (Iso.refl P)).trans ((tensorAssoc _ (charModule R 1 0) P).trans (tensorIso (Iso.refl _) (by change tensorObj (groupLikeObj (weightChar R 1 0)) (groupLikeObj (weightChar R 0 (n₂ : ℤ))) ≅ groupLikeObj (weightChar R 1 (n₂ : ℤ)); rw [← hw1]; exact tensorGroupLike _ _)))
  have hzero : Limits.IsZero ((rightDerivedInd R 1).obj S'.X₁) := Limits.IsZero.of_iso (isZero_tensor_right _ (kempf_vanishing_weight R (Int.ofNat_le.mpr (le_trans h₁ hle)) Nat.zero_lt_one)) (((rightDerivedInd R 1).mapIso eX₁).trans ((rightDerivedInd_tensor_identity_natural R (charModule R 1 (n₂ : ℤ)) 1).choose _))
  have eInd₁ : (S'.map (indBToGL2 R)).X₁ ≅ tensorGL2 R (detPowModule R 1) (tensorGL2 R (nabla R (n₁ - 1)) (nabla R (n₂ - 1))) := by
    have ht1 := ((indBToGL2 R).mapIso eX₁).trans (Classical.choice (tensor_identity R (symPowStd R (n₁ - 1)) (charModule R 1 (n₂ : ℤ))))
    have hn : (1 : ℤ) + ((n₂ - 1 : ℕ) : ℤ) = (n₂ : ℤ) := by omega
    have hnb : nablaWeight R 1 (n₂ : ℤ) ≅ tensorGL2 R (symPowStd R (n₂ - 1)) (detPowModule R 1) := by rw [← hn]; exact Classical.choice (nablaWeight_iso_symPow_det R (n₂ - 1) 1)
    let A := nabla R (n₁ - 1); let B := nabla R (n₂ - 1); let D := detPowModule R 1; change (indBToGL2 R).obj S'.X₁ ≅ tensorObj D (tensorObj A B); exact ht1.trans ((tensorIso (nablaIsoSymPowStd (n₁ - 1)).symm (hnb.trans (tensorIso (nablaIsoSymPowStd (n₂ - 1)).symm (Iso.refl D)))).trans ((tensorAssoc A B D).symm.trans (tensorComm (tensorObj A B) D)))
  have eInd₂ : (S'.map (indBToGL2 R)).X₂ ≅ tensorGL2 R (nabla R n₁) (nabla R n₂) := (((indBToGL2 R).mapIso (tensorIso (h1n ▸ e₂) (Iso.refl P))).trans (Classical.choice (tensor_identity R (symPowStd R n₁) P))).trans (tensorIso (nablaIsoSymPowStd n₁).symm (Iso.refl _))
  have eInd₃ : (S'.map (indBToGL2 R)).X₃ ≅ nabla R (n₁ + n₂) := (indBToGL2 R).mapIso ((tensorIso e₃ (Iso.refl P)).trans (by have hw3 : weightChar R 0 ((n₁ - 1 + 1 : ℕ) : ℤ) * weightChar R 0 (n₂ : ℤ) = weightChar R 0 ((n₁ + n₂ : ℕ) : ℤ) := (by rw [← weightChar_add, zero_add]; congr 1; omega); change tensorObj (groupLikeObj (weightChar R 0 ((n₁ - 1 + 1 : ℕ) : ℤ))) (groupLikeObj (weightChar R 0 (n₂ : ℤ))) ≅ groupLikeObj (weightChar R 0 ((n₁ + n₂ : ℕ) : ℤ)); rw [← hw3]; exact tensorGroupLike _ _))
  exact ⟨S'.map (indBToGL2 R), map_shortExact_of_isZero_rightDerived_one (indBToGL2 R) (tensor_shortExact hS P) hzero, ⟨eInd₁⟩, ⟨eInd₂⟩, ⟨eInd₃⟩⟩

/-- Over every commutative ring `R`, the adjoint module `Ad = std ⊗ std∨` sits in the short exact
sequence `0 → ∇₀(0) → Ad → ∇₀(2) → 0`. -/
theorem exists_shortExact_ad :
    ∃ S : ShortComplex (GL2Mod R), S.ShortExact ∧ Nonempty (S.X₁ ≅ nablaSL R 0) ∧ Nonempty (S.X₂ ≅ adObj R) ∧ Nonempty (S.X₃ ≅ nablaSL R 1) := by
  obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_nabla_tensor R (n₁ := 1) (n₂ := 1) le_rfl le_rfl
  let D := detPowModule R (-1); have : Module.Flat R D := inferInstanceAs (Module.Flat R R); let S' := ShortComplex.mk (tensorHom S.f (𝟙 D)) (tensorHom S.g (𝟙 D)) (by rw [tensorHom_comp, S.zero, tensorHom_zero_left])
  have eDet0 : tensorGL2 R (detPowModule R 1) D ≅ groupLikeObj (1 : GroupLike R (OGL2 R)) := by change tensorObj (groupLikeObj (detGroupLike R ^ (1 : ℤ))) (groupLikeObj (detGroupLike R ^ (-1 : ℤ))) ≅ _; simpa [← zpow_add] using tensorGroupLike (detGroupLike R ^ (1 : ℤ)) (detGroupLike R ^ (-1 : ℤ))
  have e0 : nabla R 0 ≅ groupLikeObj (1 : GroupLike R (OGL2 R)) := Classical.choice (nabla_zero_iso_trivial R)
  refine ⟨S', tensor_shortExact hS D, ⟨((tensorIso e₁ (Iso.refl D)).trans ((tensorAssoc _ _ D).trans ((tensorIso (Iso.refl _) (tensorComm _ D)).trans (tensorAssoc _ _ _).symm))).trans ((tensorIso eDet0 (tensorIso e0 e0)).trans ((tensorLidTrivial _).trans ((tensorLidTrivial _).trans e0.symm)))⟩, ⟨(tensorIso (e₂.trans (tensorIso (Classical.choice (nabla_one_iso_std R)) (Classical.choice (nabla_one_iso_std R)))) (Iso.refl D)).trans ((tensorAssoc _ _ D).trans (tensorIso (Iso.refl _) (Classical.choice (stdDualObj_iso_std_tensor_detInv R)).symm))⟩, ⟨(tensorIso (e₃.trans (nablaIsoSymPowStd 2)) (Iso.refl D)).trans (by change tensorGL2 R (symPowStd R 2) (detPowModule R (-1)) ≅ nablaSL R 1; simpa [nablaSL] using (Classical.choice (nablaWeight_iso_symPow_det R 2 (-1))).symm)⟩⟩

private lemma hasGoodFiltration_tensor_det {k : Type u} [Field k] {V : GL2Mod k} (hV : HasGoodFiltration k V) (m : ℤ) : HasGoodFiltration k (tensorGL2 k V (detPowModule k m)) := by
  induction hV with
  | zero h => exact .zero (Limits.IsZero.of_iso (isZero_tensor_right _ h) (tensorComm _ _))
  | @nabla V a b hab e =>
    let n := (b - a).toNat; have hb : a + (n : ℤ) = b := (by omega); have hbm : (a + m) + (n : ℤ) = b + m := (by omega)
    have e₁ : nablaWeight k a b ≅ tensorGL2 k (symPowStd k n) (detPowModule k a) := by rw [← hb]; exact Classical.choice (nablaWeight_iso_symPow_det k n a)
    have e₂ : tensorGL2 k (detPowModule k a) (detPowModule k m) ≅ detPowModule k (a + m) := by change tensorObj (groupLikeObj (detGroupLike k ^ a)) (groupLikeObj (detGroupLike k ^ m)) ≅ groupLikeObj (detGroupLike k ^ (a + m)); simpa [← zpow_add] using tensorGroupLike (detGroupLike k ^ a) (detGroupLike k ^ m)
    have e₃ : tensorGL2 k (symPowStd k n) (detPowModule k (a + m)) ≅ nablaWeight k (a + m) (b + m) := by rw [← hbm]; exact (Classical.choice (nablaWeight_iso_symPow_det k n (a + m))).symm
    exact .nabla (a + m) (b + m) (Int.add_le_add_right hab m) ((tensorIso (e.trans e₁) (Iso.refl _)).trans ((tensorAssoc _ _ _).trans ((tensorIso (Iso.refl _) e₂).trans e₃)))
  | @ext V S hS _ _ e ih₁ ih₃ => exact .ext (tensor_shortExact hS (detPowModule k m)) ih₁ ih₃ (tensorIso e (Iso.refl _))

private lemma hasGoodFiltration_tensor_nabla {k : Type u} [Field k] : ∀ (s n₁ n₂ : ℕ), n₁ + n₂ ≤ s → HasGoodFiltration k (tensorGL2 k (nabla k n₁) (nabla k n₂))
  | _, 0, n₂, _ => .nabla 0 n₂ (Int.natCast_nonneg n₂) ((tensorIso (Classical.choice (nabla_zero_iso_trivial k)) (Iso.refl _)).trans (tensorLidTrivial _))
  | _, n₁, 0, _ => .nabla 0 n₁ (Int.natCast_nonneg n₁) ((tensorIso (Iso.refl _) (Classical.choice (nabla_zero_iso_trivial k))).trans (tensorRidTrivial _))
  | 0, _ + 1, _ + 1, hs => by omega
  | s + 1, n₁ + 1, n₂ + 1, hs => by
    rcases le_total (n₁ + 1) (n₂ + 1) with hle | hle
    · obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_nabla_tensor k (Nat.succ_pos n₁) hle
      exact .ext hS (hasGoodFiltration_of_iso (e₁.trans (tensorComm _ _)) (hasGoodFiltration_tensor_det (hasGoodFiltration_tensor_nabla s n₁ n₂ (by omega)) 1)) (.nabla 0 ((n₁ + 1 + (n₂ + 1) : ℕ) : ℤ) (Int.natCast_nonneg _) e₃) e₂.symm
    · obtain ⟨S, hS, ⟨e₁⟩, ⟨e₂⟩, ⟨e₃⟩⟩ := exists_shortExact_nabla_tensor k (Nat.succ_pos n₂) hle
      exact hasGoodFiltration_of_iso (tensorComm _ _) (.ext hS (hasGoodFiltration_of_iso (e₁.trans (tensorComm _ _)) (hasGoodFiltration_tensor_det (hasGoodFiltration_tensor_nabla s n₂ n₁ (by omega)) 1)) (.nabla 0 ((n₂ + 1 + (n₁ + 1) : ℕ) : ℤ) (Int.natCast_nonneg _) e₃) e₂.symm)

private lemma hasGoodFiltration_tensor_nablaWeight {k : Type u} [Field k] {a₁ b₁ a₂ b₂ : ℤ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) : HasGoodFiltration k (tensorGL2 k (nablaWeight k a₁ b₁) (nablaWeight k a₂ b₂)) := by
  let n₁ := (b₁ - a₁).toNat; let n₂ := (b₂ - a₂).toNat; have hb₁ : a₁ + (n₁ : ℤ) = b₁ := by omega
  have hb₂ : a₂ + (n₂ : ℤ) = b₂ := by omega
  have e₁ : nablaWeight k a₁ b₁ ≅ tensorGL2 k (nabla k n₁) (detPowModule k a₁) := by rw [← hb₁]; exact (Classical.choice (nablaWeight_iso_symPow_det k n₁ a₁)).trans (tensorIso (nablaIsoSymPowStd n₁).symm (Iso.refl _))
  have e₂ : nablaWeight k a₂ b₂ ≅ tensorGL2 k (nabla k n₂) (detPowModule k a₂) := by rw [← hb₂]; exact (Classical.choice (nablaWeight_iso_symPow_det k n₂ a₂)).trans (tensorIso (nablaIsoSymPowStd n₂).symm (Iso.refl _))
  have eDet : tensorGL2 k (detPowModule k a₁) (detPowModule k a₂) ≅ detPowModule k (a₁ + a₂) := by change tensorObj (groupLikeObj (detGroupLike k ^ a₁)) (groupLikeObj (detGroupLike k ^ a₂)) ≅ groupLikeObj (detGroupLike k ^ (a₁ + a₂)); simpa [← zpow_add] using tensorGroupLike (detGroupLike k ^ a₁) (detGroupLike k ^ a₂)
  exact hasGoodFiltration_of_iso ((tensorIso e₁ e₂).trans ((tensorAssoc _ _ _).trans ((tensorIso (Iso.refl _) ((tensorAssoc _ _ _).symm.trans ((tensorIso (tensorComm _ _) (Iso.refl _)).trans (tensorAssoc _ _ _)))).trans ((tensorAssoc _ _ _).symm.trans (tensorIso (Iso.refl _) eDet)))))
    (hasGoodFiltration_tensor_det (hasGoodFiltration_tensor_nabla (n₁ + n₂) n₁ n₂ le_rfl) (a₁ + a₂))

/-- Tensor products of good-filtration `GL₂`-modules over an algebraically closed field (in fact
over any field) have good filtrations (Mathieu / Donkin for `GL₂`, `BS2` L642). -/
theorem hasGoodFiltration_tensor (k : Type u) [Field k] [IsAlgClosed k] {V W : GL2Mod k} (hV : HasGoodFiltration k V) (hW : HasGoodFiltration k W) : HasGoodFiltration k (tensorGL2 k V W) := by
  induction hV generalizing W with
  | zero h => exact .zero (Limits.IsZero.of_iso (isZero_tensor_right W h) (tensorComm _ W))
  | @nabla V a₁ b₁ h₁ e₁ =>
    have hW_nw : ∀ U, HasGoodFiltration k U → HasGoodFiltration k (tensorGL2 k (nablaWeight k a₁ b₁) U) := by
      intro U hU; induction hU with
      | zero h => exact .zero (isZero_tensor_right _ h)
      | nabla a₂ b₂ h₂ e₂ => exact hasGoodFiltration_of_iso (tensorIso (Iso.refl _) e₂) (hasGoodFiltration_tensor_nablaWeight h₁ h₂)
      | @ext U S hS _ _ e₂ ih₁ ih₃ => change HasGoodFiltration k (tensorObj (nablaWeight k a₁ b₁) U); exact .ext (tensor_shortExact hS (nablaWeight k a₁ b₁)) (hasGoodFiltration_of_iso (tensorComm _ _) ih₁) (hasGoodFiltration_of_iso (tensorComm _ _) ih₃) ((tensorComm _ U).trans (tensorIso e₂ (Iso.refl _)))
    exact hasGoodFiltration_of_iso (tensorIso e₁ (Iso.refl W)) (hW_nw W hW)
  | @ext V S hS _ _ e ih₁ ih₃ => exact .ext (tensor_shortExact hS W) (ih₁ hW) (ih₃ hW) (tensorIso e (Iso.refl W))

end ClebschGordan

section BaseChangeCompatibility
variable {R : Type u} (S : Type u) [CommRing R] [CommRing S] [Algebra R S]

private lemma bc_ext {A B : Type u} [AddCommMonoid A] [Module R A] [AddCommMonoid B] [Module S B] {f g : (S ⊗[R] A) →ₗ[S] B} (h : ∀ (s : S) (a : A), f (s ⊗ₜ[R] a) = g (s ⊗ₜ[R] a)) : f = g := by
  let _ : Module R B := Module.compHom B (algebraMap R S); let _ : IsScalarTower R S B := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl; exact TensorProduct.AlgebraTensorModule.ext h
private lemma bc_groupLike_zpow {H H' : Type u} [CommRing H] [HopfAlgebra R H] [CommRing H'] [HopfAlgebra S H'] (φ : S ⊗[R] H →ₐc[S] H') (g : GroupLike R H) (g' : GroupLike S H') (hg : φ (1 ⊗ₜ[R] (g : H)) = (g' : H')) (n : ℤ) :
    φ (1 ⊗ₜ[R] ((g ^ n : GroupLike R H) : H)) = ((g' ^ n : GroupLike S H') : H') := by
  let f : H →* H' := φ.toAlgHom.toMonoidHom.comp (Algebra.TensorProduct.includeRight : H →ₐ[R] S ⊗[R] H).toMonoidHom
  have h1 : ((g ^ n : GroupLike R H) : H) = ((GroupLike.toUnits R g ^ n : Hˣ) : H) := congrArg Units.val (map_zpow (GroupLike.toUnits R) g n)
  have h2 : f ((GroupLike.toUnits R g ^ n : Hˣ) : H) = ((Units.map f (GroupLike.toUnits R g) ^ n : H'ˣ) : H') := by rw [← map_zpow (Units.map f)]; rfl
  have h3 : ((GroupLike.toUnits S g' ^ n : H'ˣ) : H') = ((g' ^ n : GroupLike S H') : H') := congrArg Units.val (map_zpow (GroupLike.toUnits S) g' n).symm
  rw [h1, show φ (1 ⊗ₜ[R] ((GroupLike.toUnits R g ^ n : Hˣ) : H)) = f _ from rfl, h2, (Units.ext hg : Units.map f (GroupLike.toUnits R g) = GroupLike.toUnits S g'), h3]
private noncomputable abbrev bcObj {H H' : Type u} [CommRing H] [Bialgebra R H] [CommRing H'] [Bialgebra S H'] (φ : S ⊗[R] H →ₐc[S] H') (M : TauCeti.ComoduleCat.{u, u, u} R H) : TauCeti.ComoduleCat.{u, u, u} S H' :=
  letI := TauCeti.Comodule.baseChange (R := R) (H := H) (M := M) S; ⟨SemimoduleCat.of S (S ⊗[R] M), TauCeti.Comodule.Corestrict (M := S ⊗[R] M) φ.toCoalgHom⟩
private noncomputable def bcObjTensor {H H' : Type u} [CommRing H] [Bialgebra R H] [CommRing H'] [Bialgebra S H'] (φ : S ⊗[R] H →ₐc[S] H') (M N : TauCeti.ComoduleCat.{u, u, u} R H) : bcObj S φ (tensorObj M N) ≅ tensorObj (bcObj S φ M) (bcObj S φ N) :=
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := S) (C := H') (M := bcObj S φ (tensorObj M N)) (N := tensorObj (bcObj S φ M) (bcObj S φ N)) (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N) (bc_ext S fun s x ↦ by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.tmul_add, map_add, map_add, ha, hb]
    | tmul m n =>
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TauCeti.Comodule.corestrict_coact_apply, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
      generalize TauCeti.Comodule.coact (R := R) (C := H) (M := M) m = zm; generalize TauCeti.Comodule.coact (R := R) (C := H) (M := N) n = zn
      induction zm using TensorProduct.inductionOn with
      | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, TensorProduct.tmul_add, ha, hb]
      | tmul m' h₁ => induction zn using TensorProduct.inductionOn with
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
        | tmul n' h₂ => simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_coe]; change _ = ((s ⊗ₜ[R] m') ⊗ₜ[S] ((1 : S) ⊗ₜ[R] n')) ⊗ₜ[S] (φ (1 ⊗ₜ[R] h₁) * φ (1 ⊗ₜ[R] h₂)); rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl)
private noncomputable def bcObjGroupLike {H H' : Type u} [CommRing H] [Bialgebra R H] [CommRing H'] [Bialgebra S H'] (φ : S ⊗[R] H →ₐc[S] H') (g : GroupLike R H) (g' : GroupLike S H') (hg : φ (1 ⊗ₜ[R] (g : H)) = (g' : H')) : bcObj S φ (groupLikeObj g) ≅ groupLikeObj g' :=
  let liftS := TensorProduct.AlgebraTensorModule.lift { toFun := fun s ↦ s • Algebra.linearMap R S, map_add' := fun _ _ ↦ by ext; simp [add_smul], map_smul' := fun _ _ ↦ by ext; simp [smul_smul] }
  let ridS : S ⊗[R] R ≃ₗ[S] S :=
    { toFun := liftS, map_add' := liftS.map_add, map_smul' := liftS.map_smul, invFun := fun s ↦ s ⊗ₜ[R] 1
      left_inv := fun x ↦ by induction x using TensorProduct.inductionOn with
        | tmul s r => dsimp only; rw [TensorProduct.AlgebraTensorModule.lift_tmul]; change (s • (algebraMap R S r)) ⊗ₜ[R] 1 = _; rw [smul_eq_mul, mul_comm, ← Algebra.smul_def, TensorProduct.smul_tmul]; simp
        | add a b ha hb => change liftS (a + b) ⊗ₜ[R] 1 = a + b; rw [map_add, TensorProduct.add_tmul]; exact congrArg₂ (· + ·) ha hb
      right_inv := fun s ↦ by simp [liftS] }
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := S) (C := H') (M := bcObj S φ (groupLikeObj g)) (N := groupLikeObj g') ridS (bc_ext S fun s r ↦ by simp only [LinearMap.comp_apply, TauCeti.Comodule.corestrict_coact_apply, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul, TauCeti.Comodule.groupLike_coact_apply, ridS, liftS, TensorProduct.AlgebraTensorModule.lift_tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Algebra.linearMap_apply, smul_eq_mul]; change (s * algebraMap R S r) ⊗ₜ[S] φ (1 ⊗ₜ[R] (g : H)) = _; rw [hg])
private lemma obBaseChangeIso_gl2ToB (x : OGL2 R) : (obBaseChangeIso (R := R) S).hom.hom (1 ⊗ₜ[R] (gl2ToB R).hom x) = (gl2ToB S).hom ((ogl2BaseChangeIso (R := R) S).hom.hom (1 ⊗ₜ[R] x)) := by
  have h := TauCeti.CommHopfAlgCat.baseChangeMap_comp_baseChangeIsoOfEqQuotient_hom (TauCeti.GeneralLinear.Borel.definingHopfIdeal R) (TauCeti.GeneralLinear.Borel.definingHopfIdeal S) rfl rfl (ogl2BaseChangeIso (R := R) S) (TauCeti.GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal R S) (gl2ToB R) (gl2ToB S) (by rw [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]; rfl) (by rw [gl2ToB, TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]; rfl)
  simpa [obBaseChangeIso] using congrArg (fun f : TauCeti.CommHopfAlgCat.baseChange (K := S) (OGL2 R) ⟶ OB S ↦ f.hom (1 ⊗ₜ[R] x)) h
private noncomputable def bcObjStd : bcObj S (ogl2BaseChangeIso (R := R) S).hom.hom (stdObj R) ≅ stdObj S :=
  let φ := (ogl2BaseChangeIso (R := R) S).hom.hom; let eLin : S ⊗[R] stdObj R ≃ₗ[S] stdObj S := TensorProduct.piScalarRight R S S (Fin 2)
  letI := (bcObj S φ (stdObj R)).instComodule; letI := (stdObj R).instComodule; letI := (stdObj S).instComodule; letI := TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := stdObj R) S
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := S) (C := OGL2 S) (M := bcObj S φ (stdObj R)) (N := stdObj S) eLin (bc_ext S fun s v ↦ by
    let v' : Std R := v; let e₀ : stdObj R := Pi.single 0 (1 : R); let e₁ : stdObj R := Pi.single 1 (1 : R)
    have hv : v = v' 0 • e₀ + v' 1 • e₁ := by change v' = v' 0 • (Pi.single 0 (1 : R) : Std R) + v' 1 • (Pi.single 1 (1 : R) : Std R); exact funext fun i ↦ by fin_cases i <;> simp
    have he_single (k : Fin 2) : eLin ((1 : S) ⊗ₜ[R] (Pi.single k (1 : R) : stdObj R)) = Pi.single k (1 : S) := by change (TensorProduct.piScalarRight R S S (Fin 2)) ((1 : S) ⊗ₜ[R] Pi.single k (1 : R)) = Pi.single k (1 : S); rw [← TensorProduct.piScalarRight_symm_single R S S (Fin 2) (1 : S) k, LinearEquiv.apply_symm_apply]
    have hsingle (j : Fin 2) : (TensorProduct.map eLin.toLinearMap LinearMap.id) (TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := bcObj S φ (stdObj R)) ((1 : S) ⊗ₜ[R] (Pi.single j (1 : R) : stdObj R))) = TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := stdObj S) (eLin ((1 : S) ⊗ₜ[R] (Pi.single j (1 : R) : stdObj R))) := by
      let ej : stdObj R := Pi.single j (1 : R)
      have hco : TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := stdObj R) ej = ∑ i : Fin 2, (Pi.single i (1 : R) : stdObj R) ⊗ₜ[R] TauCeti.GeneralLinear.genericMatrix R 2 i j := by change (TauCeti.GeneralLinear.standardComodule R 2).coact (Pi.single j 1) = _; rw [TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun]; simp only [← TauCeti.GeneralLinear.genericMatrix_apply]
      change (TensorProduct.map eLin.toLinearMap LinearMap.id) ((TauCeti.Comodule.Corestrict (M := S ⊗[R] stdObj R) φ.toCoalgHom).coact ((1 : S) ⊗ₜ[R] ej)) = _; rw [TauCeti.Comodule.corestrict_coact_apply, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul, hco]; erw [TensorProduct.tmul_sum]; rw [map_sum, map_sum, map_sum, he_single j]
      change _ = (TauCeti.GeneralLinear.standardComodule S 2).coact (Pi.single j (1 : S)); rw [TauCeti.GeneralLinear.standardComodule_coact, TauCeti.GeneralLinear.standardCoact_apply_basisFun]; refine Finset.sum_congr rfl fun i _ ↦ ?_; let ei : stdObj R := Pi.single i (1 : R)
      change (TensorProduct.map eLin.toLinearMap LinearMap.id) ((TensorProduct.map LinearMap.id φ.toLinearMap) ((TensorProduct.AlgebraTensorModule.distribBaseChange R S (stdObj R) (OGL2 R)) ((1 : S) ⊗ₜ[R] (ei ⊗ₜ[R] TauCeti.GeneralLinear.genericMatrix R 2 i j)))) = _
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul, LinearMap.id_apply]; change (eLin ((1 : S) ⊗ₜ[R] (Pi.single i (1 : R) : stdObj R))) ⊗ₜ[S] φ (1 ⊗ₜ[R] _) = _; rw [he_single i, TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 i j, ← TauCeti.GeneralLinear.genericMatrix_apply]; rfl
    have h01 : (TensorProduct.map eLin.toLinearMap LinearMap.id) (TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := bcObj S φ (stdObj R)) ((1 : S) ⊗ₜ[R] v)) = TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := stdObj S) (eLin ((1 : S) ⊗ₜ[R] v)) := by
      have hts (r : R) (w : stdObj R) : ((1 : S) ⊗ₜ[R] (r • w) : bcObj S φ (stdObj R)) = algebraMap R S r • ((1 : S) ⊗ₜ[R] w : bcObj S φ (stdObj R)) := by rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hv, TensorProduct.tmul_add, hts, hts, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add, LinearMap.map_smul, LinearMap.map_smul, map_add, map_smul, map_smul, map_add, LinearMap.map_smul, LinearMap.map_smul, hsingle 0, hsingle 1]
    have hsv : (s ⊗ₜ[R] v : bcObj S φ (stdObj R)) = s • ((1 : S) ⊗ₜ[R] v : bcObj S φ (stdObj R)) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    dsimp only [LinearMap.comp_apply]; rw [hsv, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, h01]; exact (LinearMap.map_smul (TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := stdObj S)) s (eLin ((1 : S) ⊗ₜ[R] v))).symm)

/-- Base change preserves `trivialGL2`, `stdObj`, `stdDualObj`, and `adObj`. -/
theorem gl2BaseChange_basic_isos :
    Nonempty (gl2BaseChange S (trivialGL2 R) ≅ trivialGL2 S) ∧ Nonempty (gl2BaseChange S (stdObj R) ≅ stdObj S) ∧ Nonempty (gl2BaseChange S (stdDualObj R) ≅ stdDualObj S) ∧ Nonempty (gl2BaseChange S (adObj R) ≅ adObj S) := by
  let φ := (ogl2BaseChangeIso (R := R) S).hom.hom; have eStd : gl2BaseChange S (stdObj R) ≅ stdObj S := bcObjStd S
  have eDet : gl2BaseChange S (detPowModule R (-1)) ≅ detPowModule S (-1) := bcObjGroupLike S φ (detGroupLike R ^ (-1 : ℤ)) (detGroupLike S ^ (-1 : ℤ)) (bc_groupLike_zpow S φ (detGroupLike R) (detGroupLike S) (TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_determinantGroupLike R S 2) (-1))
  have hDualIso := Classical.choice (stdDualObj_iso_std_tensor_detInv R)
  have hbm {M N : GL2Mod R} (f : M ⟶ N) (s : S) (m : M) : (ConcreteCategory.hom (gl2BaseChangeMap S f)) (s ⊗ₜ[R] m) = s ⊗ₜ[R] f m := by unfold gl2BaseChange gl2BaseChangeMap; erw [TauCeti.ComoduleCat.hom_ofHom]; simp only [TauCeti.Comodule.corestrictHom_apply, TauCeti.Comodule.Hom.baseChange_tmul]; rfl
  have eBC : gl2BaseChange S (stdDualObj R) ≅ gl2BaseChange S (tensorGL2 R (stdObj R) (detPowModule R (-1))) :=
    { hom := gl2BaseChangeMap S hDualIso.hom, inv := gl2BaseChangeMap S hDualIso.inv
      hom_inv_id := TauCeti.ComoduleCat.hom_ext S (OGL2 S) (LinearMap.congr_fun (bc_ext S fun s m ↦ by erw [TauCeti.ComoduleCat.comp_apply]; change _ = s ⊗ₜ[R] m; rw [hbm hDualIso.hom, hbm hDualIso.inv, ← TauCeti.ComoduleCat.comp_apply, hDualIso.hom_inv_id]; rfl))
      inv_hom_id := TauCeti.ComoduleCat.hom_ext S (OGL2 S) (LinearMap.congr_fun (bc_ext S fun s m ↦ by erw [TauCeti.ComoduleCat.comp_apply]; change _ = s ⊗ₜ[R] m; rw [hbm hDualIso.inv, hbm hDualIso.hom, ← TauCeti.ComoduleCat.comp_apply, hDualIso.inv_hom_id]; rfl)) }
  have eDual : gl2BaseChange S (stdDualObj R) ≅ stdDualObj S := eBC.trans ((bcObjTensor S φ (stdObj R) (detPowModule R (-1))).trans ((tensorIso eStd eDet).trans (Classical.choice (stdDualObj_iso_std_tensor_detInv S)).symm))
  exact ⟨⟨bcObjGroupLike S φ 1 1 (show φ (1 : _) = 1 from map_one φ)⟩, ⟨eStd⟩, ⟨eDual⟩, ⟨(bcObjTensor S φ (stdObj R) (stdDualObj R)).trans (tensorIso eStd eDual)⟩⟩

private noncomputable def bcObjRes (V : GL2Mod R) : borelBaseChange S ((resB R).obj V) ≅ (resB S).obj (gl2BaseChange S V) :=
  letI := TauCeti.Comodule.baseChange (R := R) (H := OB R) (M := (resB R).obj V) S; letI := TauCeti.Comodule.baseChange (R := R) (H := OGL2 R) (M := V) S; letI := V.instComodule; letI := (gl2BaseChange S V).instComodule
  TauCeti.ComoduleCat.isoOfLinearEquiv (R := S) (C := OB S) (M := borelBaseChange S ((resB R).obj V)) (N := (resB S).obj (gl2BaseChange S V)) (LinearEquiv.refl S (S ⊗[R] V)) (bc_ext S fun s v ↦ by
    let v₀ : V := v
    have hL1 : TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S ((resB R).obj V)) (s ⊗ₜ[R] v) = (TensorProduct.map (LinearMap.id : (S ⊗[R] V) →ₗ[S] (S ⊗[R] V)) (obBaseChangeIso (R := R) S).hom.hom.toLinearMap) ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OB R)) (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v)) := by unfold borelBaseChange; erw [TauCeti.ComoduleCat.of_coact, TauCeti.Comodule.corestrict_coact_apply, TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul]; rfl
    have hL2 : TauCeti.Comodule.coact (R := R) (C := OB R) (M := (resB R).obj V) v = (TensorProduct.map LinearMap.id (gl2ToB R).hom.toLinearMap) (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v₀) := by change (TauCeti.Comodule.Corestrict (M := V) (gl2ToB R).hom.toCoalgHom).coact v₀ = _; exact TauCeti.Comodule.corestrict_coact_apply (gl2ToB R).hom.toCoalgHom v₀
    have hR1 : TauCeti.Comodule.coact (R := S) (C := OB S) (M := (resB S).obj (gl2BaseChange S V)) (s ⊗ₜ[R] v) = (TensorProduct.map (LinearMap.id : (S ⊗[R] V) →ₗ[S] (S ⊗[R] V)) (gl2ToB S).hom.toLinearMap) (TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) (s ⊗ₜ[R] v₀)) := by change (TauCeti.Comodule.Corestrict (M := gl2BaseChange S V) (gl2ToB S).hom.toCoalgHom).coact (s ⊗ₜ[R] v₀) = _; exact TauCeti.Comodule.corestrict_coact_apply (M := gl2BaseChange S V) (gl2ToB S).hom.toCoalgHom (s ⊗ₜ[R] v₀)
    have hR2 : TauCeti.Comodule.coact (R := S) (C := OGL2 S) (M := gl2BaseChange S V) (s ⊗ₜ[R] v₀) = (TensorProduct.map (LinearMap.id : (S ⊗[R] V) →ₗ[S] (S ⊗[R] V)) (ogl2BaseChangeIso (R := R) S).hom.hom.toLinearMap) ((TensorProduct.AlgebraTensorModule.distribBaseChange R S V (OGL2 R)) (s ⊗ₜ[R] TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v₀)) := (TauCeti.Comodule.corestrict_coact_apply (M := S ⊗[R] V) (ogl2BaseChangeIso (R := R) S).hom.hom.toCoalgHom (s ⊗ₜ[R] v₀)).trans (by rw [TauCeti.Comodule.baseChange_coact, TauCeti.Comodule.baseChangeCoact_tmul])
    have hid (z : (S ⊗[R] V) ⊗[S] OB S) : TensorProduct.map (LinearEquiv.refl S (S ⊗[R] V)).toLinearMap (LinearMap.id (R := S) (M := OB S)) z = z := by rw [LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
    change (TensorProduct.map (LinearEquiv.refl S (S ⊗[R] V)).toLinearMap (LinearMap.id (R := S) (M := OB S))) (TauCeti.Comodule.coact (R := S) (C := OB S) (M := borelBaseChange S ((resB R).obj V)) (s ⊗ₜ[R] v)) = TauCeti.Comodule.coact (R := S) (C := OB S) (M := (resB S).obj (gl2BaseChange S V)) ((LinearEquiv.refl S (S ⊗[R] V)) (s ⊗ₜ[R] v))
    erw [hid]; rw [LinearEquiv.refl_apply, hL1, hL2, hR1, hR2]
    generalize TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := V) v₀ = z; induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add, TensorProduct.tmul_add, map_add, map_add, TensorProduct.tmul_add, map_add, map_add, map_add, ha, hb]
    | tmul v' h => simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]; change (s ⊗ₜ[R] v') ⊗ₜ[S] (obBaseChangeIso (R := R) S).hom.hom (1 ⊗ₜ[R] (gl2ToB R).hom h) = (s ⊗ₜ[R] v') ⊗ₜ[S] (gl2ToB S).hom ((ogl2BaseChangeIso (R := R) S).hom.hom (1 ⊗ₜ[R] h)); rw [obBaseChangeIso_gl2ToB S h])

/-- Base change commutes with twisting a `GL₂`-module by `χ(j, -j)`. -/
theorem borelBaseChange_twist_iso (V : GL2Mod R) (j : ℤ) : Nonempty (borelBaseChange S (twistBModule R V j) ≅ twistBModule S (gl2BaseChange S V) j) := by
  let φB := (obBaseChangeIso (R := R) S).hom.hom
  have hdiag (i : Fin 2) : φB (1 ⊗ₜ[R] (borelDiagGroupLike R i : OB R)) = (borelDiagGroupLike S i : OB S) := by change φB (1 ⊗ₜ[R] (gl2ToB R).hom (matEntry R i i)) = (gl2ToB S).hom (matEntry S i i); rw [obBaseChangeIso_gl2ToB]; congr 1; exact TauCeti.GeneralLinear.coordinateHopfAlgebraBaseChangeIso_hom_one_tmul_genericMatrix R S 2 i i
  have hwt : φB (1 ⊗ₜ[R] (weightChar R j (-j) : OB R)) = (weightChar S j (-j) : OB S) := by simp only [weightChar, GroupLike.val_mul]; rw [show ((1 : S) ⊗ₜ[R] (_ * _)) = ((1 : S) ⊗ₜ[R] _) * ((1 : S) ⊗ₜ[R] _) from by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul], map_mul, bc_groupLike_zpow S φB _ _ (hdiag 0) j, bc_groupLike_zpow S φB _ _ (hdiag 1) (-j)]
  exact ⟨(bcObjTensor S φB ((resB R).obj V) (charModule R j (-j))).trans (tensorIso (bcObjRes S V) (bcObjGroupLike S φB (weightChar R j (-j)) (weightChar S j (-j)) hwt))⟩

/-- Standard modules `ℤ`, `std`, `std∨`, and `Ad = std ⊗ std∨` are finite-rank good `ℤ`-modules. -/
theorem isGoodFiniteIntModule_basic : IsGoodFiniteIntModule (trivialGL2 ℤ) ∧ IsGoodFiniteIntModule (stdObj ℤ) ∧ IsGoodFiniteIntModule (stdDualObj ℤ) ∧ IsGoodFiniteIntModule (adObj ℤ) := by
  have htriv : ∀ (k : Type) [Field k] [IsAlgClosed k], HasGoodFiltration k (trivialGL2 k) := fun k _ _ ↦ .nabla 0 0 le_rfl (Classical.choice (nabla_zero_iso_trivial k)).symm
  have hstd : ∀ (k : Type) [Field k] [IsAlgClosed k], HasGoodFiltration k (stdObj k) := fun k _ _ ↦ .nabla 0 1 (by decide) (Classical.choice (nabla_one_iso_std k)).symm
  have hdual : ∀ (k : Type) [Field k] [IsAlgClosed k], HasGoodFiltration k (stdDualObj k) := fun k _ _ ↦ hasGoodFiltration_of_iso (Classical.choice (stdDualObj_iso_std_tensor_detInv k)) (hasGoodFiltration_tensor_det (hstd k) (-1))
  have had : ∀ (k : Type) [Field k] [IsAlgClosed k], HasGoodFiltration k (adObj k) := fun k _ _ ↦ hasGoodFiltration_tensor k (hstd k) (hdual k)
  let eAd : Std ℤ ⊗[ℤ] StdDual ℤ ≃ₗ[ℤ] (Fin 2 × Fin 2 → ℤ) := ((Pi.basisFun ℤ (Fin 2)).tensorProduct (Pi.basisFun ℤ (Fin 2)).dualBasis).equivFun
  have hFlatAd : Module.Flat ℤ (adObj ℤ) := by unfold adObj tensorGL2 stdObj stdDualObj; dsimp only; exact Module.Flat.of_linearEquiv eAd
  have hFinAd : Module.Finite ℤ (adObj ℤ) := by unfold adObj tensorGL2 stdObj stdDualObj; dsimp only; exact Module.Finite.equiv eAd.symm
  refine ⟨⟨inferInstanceAs (Module.Flat ℤ ℤ), inferInstanceAs (Module.Finite ℤ ℤ), fun k _ _ ↦ hasGoodFiltration_of_iso (Classical.choice (gl2BaseChange_basic_isos k).1) (htriv k)⟩, ⟨inferInstanceAs (Module.Flat ℤ (Std ℤ)), inferInstanceAs (Module.Finite ℤ (Std ℤ)), fun k _ _ ↦ hasGoodFiltration_of_iso (Classical.choice (gl2BaseChange_basic_isos k).2.1) (hstd k)⟩, ⟨inferInstanceAs (Module.Flat ℤ (StdDual ℤ)), inferInstanceAs (Module.Finite ℤ (StdDual ℤ)), fun k _ _ ↦ hasGoodFiltration_of_iso (Classical.choice (gl2BaseChange_basic_isos k).2.2.1) (hdual k)⟩, ⟨hFlatAd, hFinAd, fun k _ _ ↦ hasGoodFiltration_of_iso (Classical.choice (gl2BaseChange_basic_isos k).2.2.2) (had k)⟩⟩

end BaseChangeCompatibility
end RationalGL2
