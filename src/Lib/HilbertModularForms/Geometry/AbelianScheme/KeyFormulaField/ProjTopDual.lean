module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField.ProjTopDualTwist
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Tensor
import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Presentation

/-!
# Top-Degree Serre Duality on `ℙ^d_L` (`d ≥ 1`)

Over an infinite field `L` and `d = n + 1 ≥ 1`, extends `projTopDualMap_bijective_twistingSheaf`
from twisting sheaves to arbitrary coherent `𝒪_P`-modules `F` via Serre presentations:
`projTopDualMap_bijective_of_isQuasicoherent_of_isFiniteType`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory Limits MonoidalCategory
open Opposite TopologicalSpace TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.SymmetricAlgebra
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField

attribute [local instance] baseHomModule

private lemma projTopDualMap_bijective_of_iso {L : Type} [Field L] (n : ℕ)
    {F G : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules} (e : F ≅ G)
    (hG : Function.Bijective (projTopDualMap L n G)) :
    Function.Bijective (projTopDualMap L n F) := by
  let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
  let Lhom : (F ⟶ ω) ≃ₗ[L] (G ⟶ ω) :=
    { toFun φ := e.inv ≫ φ
      invFun ψ := e.hom ≫ ψ
      map_add' _ _ := Preadditive.comp_add _ _ _ _ _ _
      map_smul' r φ := by rw [RingHom.id_apply, baseHom_comp_left_smul]
      left_inv φ := by simp
      right_inv ψ := by simp }
  let Ldual : Module.Dual L (Cohomology G (n + 1)) ≃ₗ[L] Module.Dual L (Cohomology F (n + 1)) :=
    (cohomologyBaseLinearEquivOfIso L e (n + 1)).dualMap
  have hcomp : projTopDualMap L n F = Ldual.toLinearMap ∘ₗ projTopDualMap L n G ∘ₗ Lhom.toLinearMap := by
    ext φ x
    dsimp [Lhom, Ldual]
    conv_lhs => rw [show φ = e.hom ≫ (e.inv ≫ φ) by simp]
    rw [projTopDualMap_naturality]
    simp only [LinearMap.comp_apply, cohomologyBaseLinearEquivOfIso_apply]
  rw [hcomp]
  exact Ldual.bijective.comp (hG.comp Lhom.bijective)

private lemma projTopDualMap_bijective_free_tensor {L : Type} [Field L] [Infinite L]
    (n r : ℕ) (J : Type) [Finite J] :
    Function.Bijective (projTopDualMap L n
      ((SheafOfModules.free J : (Proj (homogeneousSubmodule L (Fin (n + 2) → L))).Modules) ⊗
        Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-(r : ℤ)))) := by
  let : Fintype J := Fintype.ofFinite J
  let P := Proj (homogeneousSubmodule L (Fin (n + 2) → L))
  let : SymmetricCategory P.Modules := AlgebraicGeometry.Scheme.Modules.instSymmetricCategory P
  let Or := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-(r : ℤ))
  let ω := Proj.twistingSheaf (homogeneousSubmodule L (Fin (n + 2) → L)) (-((n + 2 : ℕ) : ℤ))
  let f : J → P.Modules := fun _ ↦ Or
  let S := ⨁ f
  refine projTopDualMap_bijective_of_iso n
    ((Or.biproductConstIsoTensorFree J).trans (BraidedCategory.braiding Or (SheafOfModules.free J))).symm ?_
  let eHom : (S ⟶ ω) ≃ₗ[L] ∀ _ : J, (Or ⟶ ω) :=
    { toFun φ j := biproduct.ι f j ≫ φ
      invFun ψ := biproduct.desc ψ
      map_add' _ _ := by ext; simp [Preadditive.comp_add]
      map_smul' r φ := by ext; simp [baseHom_comp_left_smul]
      left_inv φ := by apply biproduct.hom_ext'; intro j; simp
      right_inv ψ := by ext j; simp }
  let eCoh := cohomologyBiproductLinearEquiv L f (n + 1)
  let eDual : Module.Dual L (Cohomology S (n + 1)) ≃ₗ[L]
      (∀ _ : J, Module.Dual L (Cohomology Or (n + 1))) :=
    { toFun α j := α.comp ((cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)))
      invFun β := (∑ j : J, (β j).comp (LinearMap.proj j)).comp eCoh.toLinearMap
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      left_inv α := by
        ext x; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply, LinearMap.proj_apply, ← map_sum]
        congr 1
        have hpt (j : J) : eCoh x j = cohomologyMapBaseLinear L P (biproduct.π f j) (n + 1) x :=
          cohomologyBiproductLinearEquiv_apply L f (n + 1) x j
        have hsum (j : J) : (cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)).comp
            (cohomologyMapBaseLinear L P (biproduct.π f j) (n + 1)) =
            cohomologyMapBaseLinear L P (biproduct.π f j ≫ biproduct.ι f j) (n + 1) :=
          (cohomologyMapBaseLinear_comp L P _ _ (n + 1)).symm
        calc ∑ j : J, (cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)) (eCoh x j)
            = (∑ j : J, cohomologyMapBaseLinear L P (biproduct.π f j ≫ biproduct.ι f j) (n + 1)) x := by
              simp_rw [hpt, ← LinearMap.comp_apply, hsum, LinearMap.sum_apply]
          _ = x := by rw [← cohomologyMapBaseLinear_sum, biproduct.total, cohomologyMapBaseLinear_id, LinearMap.id_apply]
      right_inv β := by
        ext j y; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.sum_apply, LinearMap.proj_apply]
        have hpt (k : J) : eCoh ((cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)) y) k =
            (cohomologyMapBaseLinear L P (biproduct.π f k) (n + 1))
              ((cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)) y) :=
          cohomologyBiproductLinearEquiv_apply L f (n + 1) _ k
        have hcomp (k : J) : (cohomologyMapBaseLinear L P (biproduct.π f k) (n + 1))
              ((cohomologyMapBaseLinear L P (biproduct.ι f j) (n + 1)) y) =
            (cohomologyMapBaseLinear L P (biproduct.ι f j ≫ biproduct.π f k) (n + 1)) y := by
          rw [← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp L P (biproduct.ι f j)
            (biproduct.π f k) (n + 1)]
        simp_rw [hpt, hcomp]
        rw [Finset.sum_eq_single j]
        · rw [biproduct.ι_π_self, cohomologyMapBaseLinear_id, LinearMap.id_apply]
        · intro k _ hkj; rw [biproduct.ι_π_ne f (Ne.symm hkj), cohomologyMapBaseLinear_zero, LinearMap.zero_apply, map_zero]
        · intro h; exact (h (Finset.mem_univ j)).elim }
  have hcomp : ∀ φ : S ⟶ ω, eDual (projTopDualMap L n S φ) =
      fun j ↦ projTopDualMap L n Or (eHom φ j) := fun φ ↦ by
    ext j y; dsimp [eDual, eHom]; rw [projTopDualMap_naturality]; rfl
  have hbij := fun _ : J ↦ projTopDualMap_bijective_twistingSheaf L n (-(r : ℤ))
  have hpi : Function.Bijective (fun φ : S ⟶ ω ↦ fun j ↦ projTopDualMap L n Or (eHom φ j)) :=
    ⟨fun _ _ h ↦ eHom.injective (funext fun j ↦ (hbij j).1 (congrFun h j)),
      fun g ↦ ⟨eHom.symm (fun j ↦ ((hbij j).2 (g j)).choose), funext fun j ↦ by
        dsimp only; rw [eHom.apply_symm_apply]; exact ((hbij j).2 (g j)).choose_spec⟩⟩
  have heq : (fun φ : S ⟶ ω ↦ fun j ↦ projTopDualMap L n Or (eHom φ j)) = eDual ∘ projTopDualMap L n S := (funext hcomp).symm
  rw [heq] at hpi
  exact (eDual.bijective.of_comp_iff' _).mp hpi

/-- On `ℙ^{n+1}_L`, `projTopDualMap L n F` is injective for every coherent `F`. -/
theorem projTopDualMap_injective_of_isQuasicoherent_of_isFiniteType (L : Type) [Field L]
    [Infinite L] (n : ℕ) (F : (projSpace L n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Function.Injective (projTopDualMap L n F) := by
  let 𝒜 := homogeneousSubmodule L (Fin (n + 2) → L)
  obtain ⟨r, J, _, π, hπ, _⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf_kernel
    (_root_.SymmetricAlgebra.ι L (Fin (n + 2) → L)) (ι_mem_homogeneousSubmodule L _)
    (iSup_basicOpen_ι_eq_top L _ id (by simp)) F).exists
  have : Epi π := hπ
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
  have h0 : projTopDualMap L n _ (π ≫ φ) = 0 := by rw [projTopDualMap_naturality, hφ, LinearMap.zero_comp]
  have hπφ : π ≫ φ = 0 := (projTopDualMap_bijective_free_tensor (L := L) n r J).1 (h0.trans (map_zero _).symm)
  exact (cancel_epi π).mp (hπφ.trans (Limits.comp_zero.symm))

/-- **Grothendieck-Serre top duality on `ℙ^{n+1}_L` (`n ≥ 0`, i.e. `dim ≥ 1`):**
For every coherent `𝒪_P`-module `F`, `projTopDualMap L n F` is an `L`-linear bijection. -/
theorem projTopDualMap_bijective_of_isQuasicoherent_of_isFiniteType (L : Type) [Field L]
    [Infinite L] (n : ℕ) (F : (projSpace L n).Modules) [F.IsQuasicoherent] [F.IsFiniteType] :
    Function.Bijective (projTopDualMap L n F) := by
  refine ⟨projTopDualMap_injective_of_isQuasicoherent_of_isFiniteType L n F, fun α ↦ ?_⟩
  let P := projSpace L n
  obtain ⟨r, J, _, π, hπ, hKfp⟩ := (Proj.eventually_exists_epi_free_tensor_twistingSheaf_kernel
    (_root_.SymmetricAlgebra.ι L (Fin (n + 2) → L)) (ι_mem_homogeneousSubmodule L _)
    (iSup_basicOpen_ι_eq_top L _ id (by simp)) F).exists
  have : Epi π := hπ; have : (kernel π).IsFinitePresentation := hKfp
  let hS := TauCeti.kernelSequence_shortExact π
  let β := α.comp (cohomologyMapBaseLinear L P π (n + 1))
  obtain ⟨ψ, hψ⟩ := (projTopDualMap_bijective_free_tensor (L := L) n r J).2 β
  have hker : kernel.ι π ≫ ψ = 0 := by
    apply (injective_iff_map_eq_zero _).mp (projTopDualMap_injective_of_isQuasicoherent_of_isFiniteType L n (kernel π))
    rw [projTopDualMap_naturality, hψ]
    ext x
    simp only [β, LinearMap.comp_apply, LinearMap.zero_apply]
    change α ((cohomologyMapBaseLinear L P π (n + 1) ∘ₗ
      cohomologyMapBaseLinear L P (kernel.ι π) (n + 1)) x) = 0
    rw [← cohomologyMapBaseLinear_comp, kernel.condition, cohomologyMapBaseLinear_zero,
      LinearMap.zero_apply, map_zero]
  obtain ⟨φ, hφ⟩ := CokernelCofork.IsColimit.desc' hS.gIsCokernel ψ hker
  refine ⟨φ, ?_⟩
  have hKvan : Subsingleton (Cohomology (kernel π) (n + 2)) :=
    (Pi.basisFun L (Fin (n + 2))).subsingleton_cohomology_proj_of_card_le (kernel π) (n + 2) (by rw [Fintype.card_fin])
  ext y; obtain ⟨z, rfl⟩ := cohomologyMap_surjective hS (n + 1) (n + 2) rfl hKvan y
  have h1 := congrArg (fun f ↦ f z) hψ
  have hφ' : π ≫ φ = ψ := hφ
  have h2 := congrArg (fun f ↦ f z) (congrArg (projTopDualMap L n _) hφ'.symm)
  rw [show projTopDualMap L n _ (π ≫ φ) = (projTopDualMap L n F φ).comp (cohomologyMapBaseLinear L P π (n + 1)) from
    projTopDualMap_naturality L n π φ] at h2
  have h3 := h2.symm.trans h1
  have hcz : cohomologyMap π (n + 1) z = cohomologyMapBaseLinear L P π (n + 1) z := by
    rw [cohomologyMapBaseLinear_apply L P π (n + 1) z, cohomologyFunctor_map]
    rfl
  change ((projTopDualMap L n F) φ) (cohomologyMap π (n + 1) z) = α (cohomologyMap π (n + 1) z)
  rw [hcz]
  exact (LinearMap.comp_apply _ _ z).symm.trans (h3.trans (LinearMap.comp_apply α _ z))

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormulaField
