module

public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ExtGalCancel
public import Lib.HilbertModularForms.Silliman.Rationality.Discharge.ThetaFactoring
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TypeStar

/-!
# Global Subspaces and Action Compatibility (`GlobalSubspaceBase`)

Defines `MFull`, `galLFull_K`, `autTensorAction`, `modSubspace`, `component_mem_pkg`, and
`compCancelLeft_autTensorAction`.
-/

@[expose] public section

noncomputable section

open Complex IsDedekindDomain NumberField TauCeti TensorProduct
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine Lib.HilbertModularForms.Geometry.RMModuli
  Lib.HilbertModularForms.Silliman.Rationality
open scoped Classical nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.Rationality.Discharge

section GlobalSubspaces

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global `K_glob`-vector space `K_glob ⊗[O_glob] LFull`. -/
abbrev MFull (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ) : Type :=
  K_glob P 𝔫 ⊗[O_glob P 𝔫] LFull P 𝔫 d_glob

/-- Semilinear `Gal(K_glob/ℚ)`-action on `MFull`. -/
def galLFull_K (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) (d_glob : ℕ)
    (σ : Gal(K_glob P 𝔫/ℚ)) : MFull P 𝔫 d_glob →+ MFull P 𝔫 d_glob :=
  tensorGalAct (galLFull P 𝔫 d_glob) (galLFull_smul P 𝔫 d_glob) σ

/-- `Aut(ℂ / K)` semilinear action `c ⊗ₜ m ↦ σ c ⊗ₜ m` on `ℂ ⊗[K] M`. -/
def autTensorAction {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M] [Module K M]
    (σ : ℂ ≃ₐ[K] ℂ) : (ℂ ⊗[K] M) →+ (ℂ ⊗[K] M) :=
  TensorProduct.liftAddHom
    { toFun := fun c ↦
        { toFun := fun m ↦ σ c ⊗ₜ[K] m
          map_zero' := TensorProduct.tmul_zero _ _
          map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _ }
      map_zero' := by ext m; simp
      map_add' := fun _ _ ↦ by ext m; simp [map_add, TensorProduct.add_tmul] }
    fun k c m ↦ by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Algebra.smul_def, map_mul, σ.commutes]
      rw [← Algebra.smul_def, TensorProduct.smul_tmul]

@[simp] lemma autTensorAction_tmul {K M : Type*} [Field K] [Algebra K ℂ] [AddCommGroup M]
    [Module K M] (σ : ℂ ≃ₐ[K] ℂ) (c : ℂ) (m : M) :
    autTensorAction σ (c ⊗ₜ[K] m) = σ c ⊗ₜ[K] m := rfl

/-- Preimage of `ModularForms (d_glob * W_tot) (K1 𝔫)` inside `ℂ ⊗[K_glob] MFull`. -/
def modSubspace (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    {d_glob : ℕ} (hd : 0 < d_glob) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    Submodule ℂ (ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob) :=
  letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  { carrier := {z | ∃ f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫),
      ∀ cl, (anFullEquiv hF P 𝔫 hd z cl).1 = component P cl f}
    zero_mem' := ⟨0, Submodule.zero_mem _, fun cl ↦ by simp⟩
    add_mem' := by
      rintro _ _ ⟨f₁, hf₁, h₁⟩ ⟨f₂, hf₂, h₂⟩
      refine ⟨f₁ + f₂, Submodule.add_mem _ hf₁ hf₂, fun cl ↦ ?_⟩
      simp only [map_add, Pi.add_apply, Submodule.coe_add, h₁, h₂]
    smul_mem' := by
      rintro c _ ⟨f, hf, h⟩
      refine ⟨c • f, Submodule.smul_mem _ c hf, fun cl ↦ ?_⟩
      simp only [map_smul, Pi.smul_apply, Submodule.coe_smul, h] }

theorem component_mem_pkg (hF : 2 ≤ Module.finrank ℚ F) (P : PolarizationData F)
    (𝔫 : (Ideal (𝓞 F))⁰) {d_glob : ℕ} (_hd : 0 < d_glob) {f : AdelicFn F}
    (hf : f ∈ ModularForms ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) (K1 𝔫))
    (cl : NarrowClassGroup F) :
    component P cl f ∈
      ClassicalSubgroupForms (pkg_fn hF P 𝔫 cl).Γ₀ ((d_glob * W_tot P 𝔫 : ℕ) : ℤ) := by
  rw [mem_classicalSubgroupForms_iff]
  refine ⟨fun γ hγ ↦ slash_even_of_mem_gamma0 hF P 𝔫 cl
      (Int.even_natCast _ |>.mpr ((even_W_tot P 𝔫).mul_left d_glob))
      (fun γ' hγ' ↦ component_slash_eq P hf hγ') hγ,
    component_isHolomorphic P cl hf, fun γ hγ ↦ ?_⟩
  have haut := mem_automorphicSubmodule_iff.mp hf.1.1.1 γ hγ (diagEmb γ⁻¹ * componentRep P cl)
  have harg : (fun w ↦ f w (diagEmb γ * (diagEmb γ⁻¹ * componentRep P cl))) = component P cl f := by
    funext w; rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]; rfl
  rw [harg] at haut
  rw [haut]
  exact hf.2 (diagEmb γ⁻¹ * componentRep P cl)

lemma aut_compat_ιK_glob (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰) :
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    ∀ σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ,
      σ.toRingEquiv.toRingHom.comp (ιK_glob P 𝔫) =
        (ιK_glob P 𝔫).comp (1 : Gal(K_glob P 𝔫 / ℚ)).toRingHom := by
  intro σ
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  refine RingHom.ext fun k ↦ ?_
  change σ (algebraMap (K_glob P 𝔫) ℂ k) = ιK_glob P 𝔫 ((1 : Gal(K_glob P 𝔫 / ℚ)) k)
  rw [AlgEquiv.one_apply]; exact σ.commutes k

lemma compCancelLeft_autTensorAction (P : PolarizationData F) (𝔫 : (Ideal (𝓞 F))⁰)
    (d_glob : ℕ) (cl : NarrowClassGroup F) :
    let ep := ep_fn P 𝔫 cl
    letI : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
    letI : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
    ∀ (σ : ℂ ≃ₐ[K_glob P 𝔫] ℂ) (z : ℂ ⊗[K_glob P 𝔫] MFull P 𝔫 d_glob),
      compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl (autTensorAction σ z)) =
        galCancelLeft ep (D_cl P 𝔫 d_glob cl) σ.toRingEquiv (resGal P 𝔫 cl 1)
          (σ_ℂ_ιO_ext (aut_compat_ιK_glob P 𝔫 σ))
          (compCancelLeft P 𝔫 d_glob cl (projCompExt P 𝔫 d_glob cl z)) := by
  intro ep σ z
  let : Algebra (K_glob P 𝔫) ℂ := (ιK_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) ℂ := (ιO_ext ep).toAlgebra
  let D := D_cl P 𝔫 d_glob cl
  let : Algebra (O_glob P 𝔫) ℂ := (ιO_glob P 𝔫).toAlgebra
  let : Algebra (O_ext ep) (O_glob P 𝔫) := (jO P 𝔫 cl).toAlgebra
  have : IsScalarTower (O_glob P 𝔫) (K_glob P 𝔫) ℂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower (O_ext ep) (O_glob P 𝔫) ℂ :=
    IsScalarTower.of_algebraMap_eq fun x ↦ (ιO_glob_comp_jO P 𝔫 cl |> RingHom.congr_fun <| x).symm
  induction z using TensorProduct.inductionOn with
  | tmul c m =>
    induction m using TensorProduct.inductionOn with
    | tmul k l =>
      rw [autTensorAction_tmul]
      let x : LComp P 𝔫 d_glob cl := l cl
      have hp (c' : ℂ) : projCompExt P 𝔫 d_glob cl (c' ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] l)) =
          c' ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] x) := rfl
      rw [hp (σ c), hp c]
      induction x using LComp.inductionOn with
      | tmul o s =>
        have hL (c' : ℂ) : compCancelLeft P 𝔫 d_glob cl
            (c' ⊗ₜ[K_glob P 𝔫] (k ⊗ₜ[O_glob P 𝔫] mkLComp P 𝔫 d_glob cl o s)) =
            (c' * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) ⊗ₜ[O_ext ep] s := by
          dsimp only [compCancelLeft, LinearEquiv.trans_apply]
          rw [AlgebraTensorModule.cancelBaseChange_tmul]
          change (AlgebraTensorModule.cancelBaseChange (O_ext ep) (O_glob P 𝔫) ℂ ℂ (LExtSec ep D))
            ((k • c') ⊗ₜ[O_glob P 𝔫] (o ⊗ₜ[O_ext ep] s)) = _
          rw [AlgebraTensorModule.cancelBaseChange_tmul]
          change (ιO_glob P 𝔫 o • (ιK_glob P 𝔫 k • c')) ⊗ₜ[O_ext ep] s = _
          rw [smul_eq_mul, smul_eq_mul]; congr 1; ring
        rw [hL, hL, galCancelLeft_tmul, map_one, galLExtSec_one]
        have h1 : σ (ιK_glob P 𝔫 k) = ιK_glob P 𝔫 k := σ.commutes k
        have h2 : σ (ιO_glob P 𝔫 o) = ιO_glob P 𝔫 o := σ.commutes (o : K_glob P 𝔫)
        have hsc : σ c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o =
            σ.toRingEquiv (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o) := by
          change σ c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o = σ (c * ιK_glob P 𝔫 k * ιO_glob P 𝔫 o)
          rw [map_mul, map_mul, h1, h2]
        exact congrArg₂ (· ⊗ₜ[O_ext ep] ·) hsc rfl
      | add u v hu hv =>
        simp only [TensorProduct.tmul_add, map_add] at hu hv ⊢; rw [hu, hv]
    | add y₁ y₂ hy₁ hy₂ => simp only [TensorProduct.tmul_add, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]
  | add z₁ z₂ hz₁ hz₂ => simp only [map_add] at hz₁ hz₂ ⊢; rw [hz₁, hz₂]

end GlobalSubspaces

end Lib.HilbertModularForms.Silliman.Rationality.Discharge
