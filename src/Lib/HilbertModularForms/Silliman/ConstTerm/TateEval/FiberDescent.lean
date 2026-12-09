module

public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.InvariantsDescent
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.RingFiberSplit
import Mathlib.RingTheory.Flat.Localization
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma

/-!
# Completed Stalk Fiber Splitting

`hodgeℳStalkSplitEquiv` and `hodgeℳStalkSplitEquiv_of_germ`: splits
`AdicCompletion 𝔪_y ((H.ℳ_O (2*r+1)).presheaf.stalk y)` over `z : ProjFiber L Q y` via
`ringFiberSplitEquiv` and `adicStalkEquivTensor`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules CategoryTheory IsLocalRing Limits
  NumberField Opposite TauCeti TauCeti.AlgebraicGeometry TauCeti.InvariantQuotient
open Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Compactification
  Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman
  Lib.HilbertModularForms.Silliman.ConstTerm
  Lib.HilbertModularForms.Silliman.ConstTerm.EtaleCover
open scoped nonZeroDivisors NumberField TensorProduct Classical

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section FiberDescent

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  {P : PolarizationData F} {p : ℕ} [Fact p.Prime] {𝔫 : (Ideal (𝓞 F))⁰}

/-- Bundled completed-stalk splitting of `H.ℳ_O (2 * r + 1)` over `ProjFiber L Q y` together
with its germ evaluation formula. -/
def hodgeℳStalkSplitPack {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m)
    {V : (quotient L.σY').Opens} (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V) :
    let π := projection L.σY' Q.hσ
    let W := π ⁻¹ᵁ V
    let R_y := (quotient L.σY').presheaf.stalk y
    let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
    let ℳ_Y' := (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
    letI : ∀ z : ProjFiber L Q y, Module Rhat_y
        (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (ℳ_Y'.presheaf.stalk z.1)) :=
      fun z ↦ Module.compHom _ (adicMapOfComap (maximalIdeal R_y)
        (maximalIdeal (L.Y'.presheaf.stalk z.1))
        (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
        (stalkMap_maximalIdeal_le Q z))
    { e : AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y) ≃ₗ[Rhat_y]
        ∀ z : ProjFiber L Q y,
          AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (ℳ_Y'.presheaf.stalk z.1) //
      ∀ (s : Γ(H.ℳ_O (2 * r.1 + 1), V)) (z : ProjFiber L Q y),
        e (AdicCompletion.of (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)
            ((H.ℳ_O (2 * r.1 + 1)).presheaf.germ V y hyV s)) z =
          AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) (ℳ_Y'.presheaf.stalk z.1)
            (ℳ_Y'.presheaf.germ W z.1 (projFiber_mem_preimage hyV z) s) } := by
  let π := projection L.σY' Q.hσ
  let W := π ⁻¹ᵁ V
  let hW : IsAffineOpen W := isAffineOpen_preimage_proj Q hV
  let A := Γ(quotient L.σY', V)
  let S := Γ(L.Y', W)
  letI : Algebra A S := (π.app V).hom.toAlgebra
  let R_y := (quotient L.σY').presheaf.stalk y
  letI : Algebra A R_y := (quotient L.σY').presheaf.algebra_section_stalk ⟨y, hyV⟩
  let 𝔭 := (hV.primeIdealOf ⟨y, hyV⟩).asIdeal
  letI : IsLocalization.AtPrime R_y 𝔭 := hV.isLocalization_stalk ⟨y, hyV⟩
  let Rhat_y := AdicCompletion (maximalIdeal R_y) R_y
  let ℳ_Y' : L.Y'.Modules :=
    (Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj
  have : IsLocallyNoetherian (quotient L.σY') := isLocallyNoetherian_quotient Q
  have : IsLocallyNoetherian L.Y' := isLocallyNoetherian_Y' Q
  have : IsNoetherianRing A := IsLocallyNoetherian.component_noetherian ⟨V, hV⟩
  have : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  have : IsNoetherianRing R_y := IsLocalization.isNoetherianRing 𝔭.primeCompl R_y inferInstance
  have hqc_ℳ := H.isQuasicoherent_and_isFiniteType_ℳ_O (2 * r.1 + 1)
  have : (H.ℳ_O (2 * r.1 + 1)).IsQuasicoherent := hqc_ℳ.1
  have : (H.ℳ_O (2 * r.1 + 1)).IsFiniteType := hqc_ℳ.2
  have : IsNormalScheme L.Y' := H.hNormalY'
  have hqc_Y' := isQuasicoherent_and_isFiniteType_pushforward_of_codimTwo_invertible_normal
    H.U' H.hU'_dense H.hU'_codim (TauCeti.tensorPow H.ω (2 * r.1 + 1))
  have : ℳ_Y'.IsQuasicoherent := hqc_Y'.1
  have : ℳ_Y'.IsFiniteType := hqc_Y'.2
  have : Finite (ProjFiber L Q y) := finite_projFiber L Q y
  have hnoeth_z : ∀ z : ProjFiber L Q y, IsNoetherianRing (L.Y'.presheaf.stalk z.1) := fun z ↦ by
    let : Algebra S (L.Y'.presheaf.stalk z.1) :=
      L.Y'.presheaf.algebra_section_stalk ⟨z.1, projFiber_mem_preimage hyV z⟩
    have := hW.isLocalization_stalk ⟨z.1, projFiber_mem_preimage hyV z⟩
    exact IsLocalization.isNoetherianRing
      (hW.primeIdealOf ⟨z.1, projFiber_mem_preimage hyV z⟩).asIdeal.primeCompl _ inferInstance
  let e1 : AdicCompletion (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y) ≃ₗ[Rhat_y]
      Rhat_y ⊗[A] Γ(H.ℳ_O (2 * r.1 + 1), V) :=
    adicStalkEquivTensor (H.ℳ_O (2 * r.1 + 1)) hV ⟨y, hyV⟩
  letI : Algebra S (Rhat_y ⊗[A] S) :=
    (Algebra.TensorProduct.includeRight : S →ₐ[A] Rhat_y ⊗[A] S).toRingHom.toAlgebra
  letI : SMulCommClass Rhat_y S (Rhat_y ⊗[A] S) := ⟨fun r₀ s t ↦ by
    change r₀ • (Algebra.TensorProduct.includeRight s * t) =
      Algebra.TensorProduct.includeRight s * (r₀ • t)
    rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]⟩
  letI : Module A Γ(ℳ_Y', W) := Module.compHom _ (π.app V).hom
  letI : IsScalarTower A S Γ(ℳ_Y', W) := .of_algebraMap_smul fun _ _ ↦ rfl
  let e_ℳ_V : Γ(H.ℳ_O (2 * r.1 + 1), V) ≃ₗ[A] Γ(ℳ_Y', W) :=
    { toFun := fun m ↦ m, invFun := fun m ↦ m
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ by dsimp only [S7HodgeSheafOData.ℳ_O]; rfl }
  let e15 : Rhat_y ⊗[A] Γ(H.ℳ_O (2 * r.1 + 1), V) ≃ₗ[Rhat_y] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    baseChangeLinearEquiv' e_ℳ_V
  let mkFwd (r₀ : Rhat_y) : Γ(ℳ_Y', W) →ₗ[A] (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) :=
    { toFun := fun m ↦ (r₀ ⊗ₜ[A] (1 : S)) ⊗ₜ[S] m
      map_add' := fun _ _ ↦ TensorProduct.tmul_add _ _ _
      map_smul' := fun a m ↦ by
        rw [← IsScalarTower.algebraMap_smul S a m, ← TensorProduct.smul_tmul, RingHom.id_apply]
        change (((1 : Rhat_y) ⊗ₜ[A] algebraMap A S a) * (r₀ ⊗ₜ[A] (1 : S))) ⊗ₜ[S] m =
          (a • (r₀ ⊗ₜ[A] (1 : S))) ⊗ₜ[S] m
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
          Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul'] }
  let e2_fwd0 : Rhat_y ⊗[A] Γ(ℳ_Y', W) →ₗ[A] (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) :=
    TensorProduct.lift
      { toFun := mkFwd
        map_add' := fun _ _ ↦ LinearMap.ext fun m ↦ by
          change ((_ + _) ⊗ₜ[A] (1 : S)) ⊗ₜ[S] m = _
          rw [TensorProduct.add_tmul, TensorProduct.add_tmul]; rfl
        map_smul' := fun a r₀ ↦ LinearMap.ext fun m ↦ by
          change ((a • r₀) ⊗ₜ[A] (1 : S)) ⊗ₜ[S] m =
            (RingHom.id A a) • ((r₀ ⊗ₜ[A] (1 : S)) ⊗ₜ[S] m)
          rw [RingHom.id_apply, ← TensorProduct.smul_tmul']
          change ((a • r₀) ⊗ₜ[A] (1 : S)) ⊗ₜ[S] m = (a • (r₀ ⊗ₜ[A] (1 : S))) ⊗ₜ[S] m
          rw [TensorProduct.smul_tmul'] }
  let e2_fwd : Rhat_y ⊗[A] Γ(ℳ_Y', W) →ₗ[Rhat_y] (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) :=
    { toFun := e2_fwd0
      map_add' := e2_fwd0.map_add
      map_smul' := fun r₀ x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul r₁ m =>
          change e2_fwd0 ((r₀ • r₁) ⊗ₜ[A] m) = r₀ • e2_fwd0 (r₁ ⊗ₜ[A] m)
          simp only [e2_fwd0, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]; rfl
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  letI : SMulCommClass S A Γ(ℳ_Y', W) := SMulCommClass.symm _ _ _
  letI : Module S (Γ(ℳ_Y', W) ⊗[A] Rhat_y) := TensorProduct.leftModule
  let e_comm : Rhat_y ⊗[A] Γ(ℳ_Y', W) ≃+ Γ(ℳ_Y', W) ⊗[A] Rhat_y :=
    (TensorProduct.comm A Rhat_y Γ(ℳ_Y', W)).toAddEquiv
  letI : SMul S (Rhat_y ⊗[A] Γ(ℳ_Y', W)) := ⟨fun s x ↦ e_comm.symm (s • e_comm x)⟩
  letI : Module S (Rhat_y ⊗[A] Γ(ℳ_Y', W)) := Function.Injective.module S e_comm.toAddMonoidHom
    e_comm.injective (fun s x ↦ by change e_comm (e_comm.symm (s • e_comm x)) = _; simp)
  let f_bwd_r (m : Γ(ℳ_Y', W)) (r₀ : Rhat_y) : S →ₗ[A] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    { toFun := fun s ↦ r₀ ⊗ₜ[A] (s • m : Γ(ℳ_Y', W))
      map_add' := fun _ _ ↦ by simp [add_smul, TensorProduct.tmul_add]
      map_smul' := fun a s ↦ by
        rw [RingHom.id_apply]
        change r₀ ⊗ₜ[A] ((algebraMap A S a * s) • m : Γ(ℳ_Y', W)) =
          a • (r₀ ⊗ₜ[A] (s • m : Γ(ℳ_Y', W)))
        rw [mul_smul, IsScalarTower.algebraMap_smul S a, TensorProduct.tmul_smul] }
  let f_bwd (m : Γ(ℳ_Y', W)) : Rhat_y ⊗[A] S →ₗ[A] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    TensorProduct.lift
      { toFun := f_bwd_r m
        map_add' := fun _ _ ↦ LinearMap.ext fun s ↦ TensorProduct.add_tmul _ _ _
        map_smul' := fun a r₀ ↦ LinearMap.ext fun s ↦ by
          rw [RingHom.id_apply]
          change (a • r₀) ⊗ₜ[A] (s • m : Γ(ℳ_Y', W)) = a • (r₀ ⊗ₜ[A] (s • m : Γ(ℳ_Y', W)))
          rw [TensorProduct.smul_tmul'] }
  let mkBwd (t : Rhat_y ⊗[A] S) : Γ(ℳ_Y', W) →ₗ[S] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    { toFun := fun m ↦ f_bwd m t
      map_add' := fun m₁ m₂ ↦ by
        induction t using TensorProduct.inductionOn with
        | tmul r₀ s =>
          change r₀ ⊗ₜ[A] (s • (m₁ + m₂) : Γ(ℳ_Y', W)) =
            r₀ ⊗ₜ[A] (s • m₁ : Γ(ℳ_Y', W)) + r₀ ⊗ₜ[A] (s • m₂ : Γ(ℳ_Y', W))
          rw [smul_add, TensorProduct.tmul_add]
        | add t₁ t₂ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂, add_add_add_comm]
      map_smul' := fun s m ↦ by
        rw [RingHom.id_apply]
        induction t using TensorProduct.inductionOn with
        | tmul r₀ s' =>
          change r₀ ⊗ₜ[A] (s' • s • m : Γ(ℳ_Y', W)) = s • (r₀ ⊗ₜ[A] (s' • m : Γ(ℳ_Y', W)))
          have hs : s • (r₀ ⊗ₜ[A] (s' • m : Γ(ℳ_Y', W))) = r₀ ⊗ₜ[A] ((s * s') • m : Γ(ℳ_Y', W)) := by
            change e_comm.symm (s • ((s' • m : Γ(ℳ_Y', W)) ⊗ₜ[A] r₀)) = _
            rw [TensorProduct.smul_tmul', mul_smul]; rfl
          rw [hs, ← mul_smul, mul_comm s' s]
        | add t₁ t₂ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂] }
  let e2_bwd0 : (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) →ₗ[S] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    TensorProduct.lift
      { toFun := mkBwd
        map_add' := fun t₁ t₂ ↦ LinearMap.ext fun m ↦ (f_bwd m).map_add t₁ t₂
        map_smul' := fun s t ↦ LinearMap.ext fun m ↦ by
          rw [RingHom.id_apply]
          induction t using TensorProduct.inductionOn with
          | tmul r₀ s' =>
            change mkBwd ((1 ⊗ₜ[A] s) * (r₀ ⊗ₜ[A] s')) m = s • mkBwd (r₀ ⊗ₜ[A] s') m
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
            change r₀ ⊗ₜ[A] ((s * s') • m : Γ(ℳ_Y', W)) =
              e_comm.symm (s • ((s' • m : Γ(ℳ_Y', W)) ⊗ₜ[A] r₀))
            rw [TensorProduct.smul_tmul', mul_smul]; rfl
          | add t₁ t₂ h₁ h₂ =>
            change (f_bwd m) (s • (t₁ + t₂)) = s • ((f_bwd m) (t₁ + t₂))
            rw [smul_add, map_add, map_add, smul_add]; exact congrArg₂ (· + ·) h₁ h₂ }
  let e2_bwd : (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) →ₗ[Rhat_y] Rhat_y ⊗[A] Γ(ℳ_Y', W) :=
    { toFun := e2_bwd0
      map_add' := e2_bwd0.map_add
      map_smul' := fun r₀ x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul t m =>
          induction t using TensorProduct.inductionOn with
          | tmul r₁ s =>
            change (r₀ * r₁) ⊗ₜ[A] (s • m : Γ(ℳ_Y', W)) = r₀ • (r₁ ⊗ₜ[A] (s • m : Γ(ℳ_Y', W)))
            rw [← smul_eq_mul, TensorProduct.smul_tmul']
          | add t₁ t₂ h₁ h₂ =>
            rw [TensorProduct.add_tmul, smul_add, map_add, h₁, h₂, ← smul_add, ← map_add]
        | add x y hx hy => simp only [smul_add, map_add, hx, hy] }
  let e2 : Rhat_y ⊗[A] Γ(ℳ_Y', W) ≃ₗ[Rhat_y] (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) :=
    LinearEquiv.ofLinearMap e2_fwd e2_bwd
      (LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul t m =>
          induction t using TensorProduct.inductionOn with
          | tmul r₀ s =>
            change (r₀ ⊗ₜ[A] (1 : S)) ⊗ₜ[S] (s • m) = (r₀ ⊗ₜ[A] s) ⊗ₜ[S] m
            rw [← TensorProduct.smul_tmul]
            congr 1
            change ((1 : Rhat_y) ⊗ₜ[A] s) * (r₀ ⊗ₜ[A] (1 : S)) = r₀ ⊗ₜ[A] s
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          | add t₁ t₂ h₁ h₂ =>
            simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.add_tmul, map_add] at h₁ h₂ ⊢
            rw [h₁, h₂]
        | add x y hx hy =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
          rw [hx, hy])
      (LinearMap.ext fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul r₀ m =>
          change r₀ ⊗ₜ[A] ((1 : S) • m : Γ(ℳ_Y', W)) = r₀ ⊗ₜ[A] m
          rw [one_smul]
        | add x y hx hy =>
          simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at hx hy ⊢
          rw [hx, hy])
  let e_split := ringFiberSplitEquiv Q hV hyV
  letI : ∀ z : ProjFiber L Q y, Algebra Rhat_y
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    fun z ↦ (adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
      (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
      (stalkMap_maximalIdeal_le Q z)).toAlgebra
  letI : ∀ z : ProjFiber L Q y, Algebra S (L.Y'.presheaf.stalk z.1) :=
    fun z ↦ L.Y'.presheaf.algebra_section_stalk ⟨z.1, projFiber_mem_preimage hyV z⟩
  letI : ∀ z : ProjFiber L Q y, Algebra S
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    fun z ↦ AdicCompletion.instAlgebra (maximalIdeal (L.Y'.presheaf.stalk z.1))
  letI : ∀ z : ProjFiber L Q y, SMulCommClass Rhat_y S
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    fun z ↦ ⟨fun r₀ s b ↦ by
      change algebraMap Rhat_y _ r₀ * (algebraMap S _ s * b) =
        algebraMap S _ s * (algebraMap Rhat_y _ r₀ * b)
      ring⟩
  letI : Module S (∀ z : ProjFiber L Q y,
      AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    Pi.module _ _ S
  letI : SMulCommClass Rhat_y S (∀ z : ProjFiber L Q y,
      AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) :=
    ⟨fun r₀ s f ↦ funext fun z ↦ smul_comm r₀ s (f z)⟩
  let e_split_S : (Rhat_y ⊗[A] S) ≃ₗ[S]
      ∀ z : ProjFiber L Q y, AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) :=
    { toFun := e_split, invFun := e_split.symm, left_inv := e_split.left_inv, right_inv := e_split.right_inv,
      map_add' := e_split.map_add,
      map_smul' := fun s t ↦ by
        change e_split (((1 : Rhat_y) ⊗ₜ[A] s) * t) = _
        rw [map_mul]; refine funext fun z ↦ ?_
        have h1 : e_split ((1 : Rhat_y) ⊗ₜ[A] s) z =
            AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1)) _
              (L.Y'.presheaf.germ W z.1 (projFiber_mem_preimage hyV z) s) := by
          rw [ringFiberSplitEquiv_tmul Q hV hyV 1 s z, map_one, one_mul]
        change e_split ((1 : Rhat_y) ⊗ₜ[A] s) z * e_split t z = algebraMap S _ s * e_split t z
        rw [h1]; rfl }
  let e3_S := e_split_S.rTensor Γ(ℳ_Y', W)
  let e3 : (Rhat_y ⊗[A] S) ⊗[S] Γ(ℳ_Y', W) ≃ₗ[Rhat_y]
      (∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) ⊗[S]
        Γ(ℳ_Y', W) :=
    { toFun := e3_S, invFun := e3_S.symm, left_inv := e3_S.left_inv, right_inv := e3_S.right_inv,
      map_add' := e3_S.map_add,
      map_smul' := fun r₀ x ↦ by
        rw [RingHom.id_apply]
        induction x using TensorProduct.inductionOn with
        | tmul t m =>
          change e_split (r₀ • t) ⊗ₜ[S] m = r₀ • (e_split t ⊗ₜ[S] m)
          rw [_root_.map_smul]; rfl
        | add x y hx hy => simp [smul_add, map_add, hx, hy] }
  let e4 : (∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) ⊗[S]
        Γ(ℳ_Y', W) ≃ₗ[Rhat_y]
      ∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) ⊗[S]
          Γ(ℳ_Y', W) := piTensorProductLeftEquiv Rhat_y _ Γ(ℳ_Y', W)
  letI : ∀ z : ProjFiber L Q y, Module Rhat_y
      (AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (ℳ_Y'.presheaf.stalk z.1)) :=
    fun z ↦ Module.compHom _ (adicMapOfComap (maximalIdeal R_y) (maximalIdeal (L.Y'.presheaf.stalk z.1))
      (eqToHom (congrArg (quotient L.σY').presheaf.stalk z.2.symm) ≫ π.stalkMap z.1).hom
      (stalkMap_maximalIdeal_le Q z))
  let e5z : ∀ z : ProjFiber L Q y,
      AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1) ⊗[S]
          Γ(ℳ_Y', W) ≃ₗ[Rhat_y]
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (ℳ_Y'.presheaf.stalk z.1) := fun z ↦
    let ez := (adicStalkEquivTensor ℳ_Y' hW ⟨z.1, projFiber_mem_preimage hyV z⟩).symm
    { toFun := ez, invFun := ez.symm, left_inv := ez.left_inv, right_inv := ez.right_inv,
      map_add' := ez.map_add,
      map_smul' := fun r₀ t ↦ by
        change ez ((algebraMap Rhat_y _ r₀) • t) = (algebraMap Rhat_y _ r₀) • ez t
        exact ez.map_smul _ t }
  let e5 := LinearEquiv.piCongrRight e5z
  refine ⟨e1.trans (e15.trans (e2.trans (e3.trans (e4.trans e5)))), fun s z ↦ ?_⟩
  have h1 : e1 (AdicCompletion.of (maximalIdeal R_y) ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)
      ((H.ℳ_O (2 * r.1 + 1)).presheaf.germ V y hyV s)) = (1 : Rhat_y) ⊗ₜ[A] s := by
    have hs0 := adicStalkEquivTensor_symm_tmul (H.ℳ_O (2 * r.1 + 1)) hV ⟨y, hyV⟩ 1 s
    rw [one_smul, Scheme.Modules.germₗ_apply] at hs0
    exact (e1.symm_apply_eq.mp hs0).symm
  have h15 : e15 ((1 : Rhat_y) ⊗ₜ[A] s) = (1 : Rhat_y) ⊗ₜ[A] (e_ℳ_V s) := rfl
  have h2 : e2 ((1 : Rhat_y) ⊗ₜ[A] (e_ℳ_V s)) = ((1 : Rhat_y) ⊗ₜ[A] (1 : S)) ⊗ₜ[S] (e_ℳ_V s) := rfl
  have h3 : e3 (((1 : Rhat_y) ⊗ₜ[A] (1 : S)) ⊗ₜ[S] (e_ℳ_V s)) =
      (1 : ∀ z : ProjFiber L Q y,
        AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) ⊗ₜ[S]
        (e_ℳ_V s) := by
    change e_split (1 : Rhat_y ⊗[A] S) ⊗ₜ[S] (e_ℳ_V s) = _; rw [map_one]
  have h4 : e4 ((1 : ∀ z : ProjFiber L Q y,
      AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1)) (L.Y'.presheaf.stalk z.1)) ⊗ₜ[S]
      (e_ℳ_V s)) z = (1 : AdicCompletion (maximalIdeal (L.Y'.presheaf.stalk z.1))
      (L.Y'.presheaf.stalk z.1)) ⊗ₜ[S] (e_ℳ_V s) := rfl
  change e5z z (e4 (e3 (e2 (e15 (e1 _)))) z) = _
  rw [h1, h15, h2, h3, h4]
  change (adicStalkEquivTensor ℳ_Y' hW ⟨z.1, projFiber_mem_preimage hyV z⟩).symm ((1 : _) ⊗ₜ[S] (e_ℳ_V s)) = _
  rw [adicStalkEquivTensor_symm_tmul ℳ_Y' hW ⟨z.1, projFiber_mem_preimage hyV z⟩ 1 (e_ℳ_V s),
    one_smul, Scheme.Modules.germₗ_apply]; rfl

def hodgeℳStalkSplitEquiv {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m)
    {V : (quotient L.σY').Opens} (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V) :=
  (hodgeℳStalkSplitPack H r hV hyV).1

lemma hodgeℳStalkSplitEquiv_of_germ {L : S7LevelCoverInput p F 𝔫} {Q : S7QuotientProjModel L}
    (H : S7HodgeSheafOData L Q) (r : Fin H.m)
    {V : (quotient L.σY').Opens} (hV : IsAffineOpen V)
    {y : quotient L.σY'} (hyV : y ∈ V)
    (s : Γ(H.ℳ_O (2 * r.1 + 1), V)) (z : ProjFiber L Q y) :
    hodgeℳStalkSplitEquiv H r hV hyV
        (AdicCompletion.of (maximalIdeal ((quotient L.σY').presheaf.stalk y))
          ((H.ℳ_O (2 * r.1 + 1)).presheaf.stalk y)
          ((H.ℳ_O (2 * r.1 + 1)).presheaf.germ V y hyV s)) z =
      AdicCompletion.of (maximalIdeal (L.Y'.presheaf.stalk z.1))
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj).presheaf.stalk z.1)
        (((Scheme.Modules.pushforward H.U'.ι).obj (TauCeti.tensorPow H.ω (2 * r.1 + 1)).obj).presheaf.germ
          (projection L.σY' Q.hσ ⁻¹ᵁ V) z.1 (projFiber_mem_preimage hyV z) s) :=
  (hodgeℳStalkSplitPack H r hV hyV).2 s z

end FiberDescent

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
