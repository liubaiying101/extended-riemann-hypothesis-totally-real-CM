module

public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1EtaleBase
public import Lib.HilbertModularForms.Geometry.RMModuli.CartierIsoDeg1Map

/-!
# Frobenius-Linear de Rham Complex and `H¹` Transport for Étale Descent

Provides the `FrobTwist`-linear de Rham differential `dFrobLinear`, middle-cohomology transport
`h1EquivOfComplexEquiv`, the identification `deRhamH1FrobEquivKerQuot`, and the `A^(p)`-linear
base-change equivalences `etaleFormsEquiv` on differential forms `A^(p) ⊗[P^(p)] Ωⁿ_{P/R} ≃ Ωⁿ_{A/R}`.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential TensorProduct TauCeti TauCeti.DeRham
open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.RMModuli

universe u

section EtaleH1Helpers

theorem relFrob_comm_etale {R P A : Type u} [CommRing R] [CommRing P] [CommRing A]
    [Algebra R P] [Algebra R A] [Algebra P A] [IsScalarTower R P A]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (x : FrobTwist R P p hR) :
    algebraMap P A (relFrobHom R P p hR x) = relFrobHom R A p hR (frobTwistAlgHom R P A p hR x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul c q =>
    rw [frobTwistAlgHom_tmul, relFrobHom_tmul, relFrobHom_tmul, map_mul, map_pow,
      ← IsScalarTower.algebraMap_apply R P A]

theorem d_relFrob_smul {R B : Type u} [CommRing R] [CommRing B] [Algebra R B]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (n : ℕ)
    (x : FrobTwist R B p hR) (ω : Forms R B n) :
    TauCeti.DeRham.d R B n (relFrobHom R B p hR x • ω) =
      relFrobHom R B p hR x • TauCeti.DeRham.d R B n ω := by
  rw [TauCeti.DeRham.d_smul, D_relFrobHom R B p hR x]
  have hw0 : TauCeti.ExteriorAlgebra.wedgeLeft (0 : Ω[B⁄R]) n ω = 0 := Subtype.ext (by simp)
  rw [hw0, zero_add]

/-- Degree-`n` de Rham differential as a `FrobTwist R B p hR`-linear map. -/
def dFrobLinear (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) (n : ℕ) :
    letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
    Forms R B n →ₗ[FrobTwist R B p hR] Forms R B (n + 1) :=
  letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
  { toFun := TauCeti.DeRham.d R B n
    map_add' := map_add (TauCeti.DeRham.d R B n)
    map_smul' := fun x ω ↦ by
      dsimp only [RingHom.id_apply]
      rw [← algebraMap_smul B x ω, ← algebraMap_smul B x (TauCeti.DeRham.d R B n ω)]
      exact d_relFrob_smul p hR n x ω }

/-- Transport `ker g₁ / im f₁ ≃ₗ[T] ker g₂ / im f₂` along a commutative isomorphism of 3-term
complexes of `T`-modules. -/
def h1EquivOfComplexEquiv {T : Type u} [CommRing T]
    {M₀ M₁ M₂ N₀ N₁ N₂ : Type u}
    [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module T M₀] [Module T M₁] [Module T M₂] [Module T N₀] [Module T N₁] [Module T N₂]
    {f₁ : M₀ →ₗ[T] M₁} {g₁ : M₁ →ₗ[T] M₂} {f₂ : N₀ →ₗ[T] N₁} {g₂ : N₁ →ₗ[T] N₂}
    (e₀ : M₀ ≃ₗ[T] N₀) (e₁ : M₁ ≃ₗ[T] N₁) (e₂ : M₂ ≃ₗ[T] N₂)
    (hf : ∀ x, e₁ (f₁ x) = f₂ (e₀ x)) (hg : ∀ x, e₂ (g₁ x) = g₂ (e₁ x)) :
    (LinearMap.ker g₁ ⧸ (LinearMap.range f₁).submoduleOf (LinearMap.ker g₁)) ≃ₗ[T]
      (LinearMap.ker g₂ ⧸ (LinearMap.range f₂).submoduleOf (LinearMap.ker g₂)) := by
  have hker_fwd (m : LinearMap.ker g₁) : e₁ m.1 ∈ LinearMap.ker g₂ := by
    rw [LinearMap.mem_ker, ← hg, LinearMap.mem_ker.mp m.2, map_zero]
  have hker_bwd (n : LinearMap.ker g₂) : e₁.symm n.1 ∈ LinearMap.ker g₁ := by
    rw [LinearMap.mem_ker]; apply e₂.injective
    rw [map_zero, hg, LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp n.2]
  let eZ : LinearMap.ker g₁ ≃ₗ[T] LinearMap.ker g₂ :=
    { toFun := fun m ↦ ⟨e₁ m.1, hker_fwd m⟩
      invFun := fun n ↦ ⟨e₁.symm n.1, hker_bwd n⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add e₁ _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul e₁ _ _)
      left_inv := fun _ ↦ Subtype.ext (e₁.symm_apply_apply _)
      right_inv := fun _ ↦ Subtype.ext (e₁.apply_symm_apply _) }
  have him_fwd : (LinearMap.range f₁).submoduleOf (LinearMap.ker g₁) ≤
      Submodule.comap eZ.toLinearMap ((LinearMap.range f₂).submoduleOf (LinearMap.ker g₂)) := by
    rintro ⟨m, hm⟩ ⟨x, hx⟩
    exact ⟨e₀ x, by change f₂ (e₀ x) = e₁ m; rw [← hf, hx]; rfl⟩
  have him_bwd : (LinearMap.range f₂).submoduleOf (LinearMap.ker g₂) ≤
      Submodule.comap eZ.symm.toLinearMap ((LinearMap.range f₁).submoduleOf (LinearMap.ker g₁)) := by
    rintro ⟨n, hn⟩ ⟨y, hy⟩
    refine ⟨e₀.symm y, ?_⟩
    change f₁ (e₀.symm y) = e₁.symm n
    apply e₁.injective
    rw [hf, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy]; rfl
  refine LinearEquiv.ofLinearMap (Submodule.mapQ _ _ eZ.toLinearMap him_fwd)
    (Submodule.mapQ _ _ eZ.symm.toLinearMap him_bwd) ?_ ?_
  · apply Submodule.linearMap_qext; apply LinearMap.ext; intro n
    change Submodule.Quotient.mk (eZ (eZ.symm n)) = Submodule.Quotient.mk n
    rw [LinearEquiv.apply_symm_apply]
  · apply Submodule.linearMap_qext; apply LinearMap.ext; intro m
    change Submodule.Quotient.mk (eZ.symm (eZ m)) = Submodule.Quotient.mk m
    rw [LinearEquiv.symm_apply_apply]

theorem h1EquivOfComplexEquiv_mk {T : Type u} [CommRing T]
    {M₀ M₁ M₂ N₀ N₁ N₂ : Type u}
    [AddCommGroup M₀] [AddCommGroup M₁] [AddCommGroup M₂]
    [AddCommGroup N₀] [AddCommGroup N₁] [AddCommGroup N₂]
    [Module T M₀] [Module T M₁] [Module T M₂] [Module T N₀] [Module T N₁] [Module T N₂]
    {f₁ : M₀ →ₗ[T] M₁} {g₁ : M₁ →ₗ[T] M₂} {f₂ : N₀ →ₗ[T] N₁} {g₂ : N₁ →ₗ[T] N₂}
    (e₀ : M₀ ≃ₗ[T] N₀) (e₁ : M₁ ≃ₗ[T] N₁) (e₂ : M₂ ≃ₗ[T] N₂)
    (hf : ∀ x, e₁ (f₁ x) = f₂ (e₀ x)) (hg : ∀ x, e₂ (g₁ x) = g₂ (e₁ x))
    (m : LinearMap.ker g₁) :
    h1EquivOfComplexEquiv e₀ e₁ e₂ hf hg (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk ⟨e₁ m.1, by
        rw [LinearMap.mem_ker, ← hg, LinearMap.mem_ker.mp m.2, map_zero]⟩ :=
  rfl

/-- Identification of `DeRhamH1Frob R B p hR` with the `FrobTwist`-module middle cohomology of
`dFrobLinear`. -/
def deRhamH1FrobEquivKerQuot (R B : Type u) [CommRing R] [CommRing B] [Algebra R B]
    (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0) :
    letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
    DeRhamH1Frob R B p hR ≃ₗ[FrobTwist R B p hR]
      LinearMap.ker (dFrobLinear R B p hR 1) ⧸
        (LinearMap.range (dFrobLinear R B p hR 0)).submoduleOf
          (LinearMap.ker (dFrobLinear R B p hR 1)) := by
  letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
  let bwdF : LinearMap.ker (dFrobLinear R B p hR 1) ⧸
        (LinearMap.range (dFrobLinear R B p hR 0)).submoduleOf
          (LinearMap.ker (dFrobLinear R B p hR 1)) →ₗ[FrobTwist R B p hR]
      DeRhamH1Frob R B p hR :=
    Submodule.liftQ _
      { toFun := fun ω ↦ ⟨deRhamH1Mk R B ⟨ω.1, ω.2⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun x ω ↦ by
          apply DeRhamH1Frob.equiv.injective
          change deRhamH1Mk R B ⟨x • ω.1, _⟩ =
            frobTwistH1SMul R B p hR x (deRhamH1Mk R B ⟨ω.1, ω.2⟩)
          rw [frobTwistH1SMul_mk]; congr 1 }
      (fun ω hω ↦ by
        rw [LinearMap.mem_ker]
        apply DeRhamH1Frob.equiv.injective
        change deRhamH1Mk R B ⟨ω.1, ω.2⟩ = 0
        exact (Submodule.Quotient.mk_eq_zero _).mpr hω)
  refine (LinearEquiv.ofBijective bwdF ?_).symm
  refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
  · induction a using Submodule.Quotient.induction_on with
    | _ ω₁ =>
      induction b using Submodule.Quotient.induction_on with
      | _ ω₂ =>
        have h0 : deRhamH1Mk R B ⟨ω₁.1 - ω₂.1, sub_mem ω₁.2 ω₂.2⟩ = 0 := by
          have := congrArg DeRhamH1Frob.val hab
          change deRhamH1Mk R B ⟨ω₁.1, ω₁.2⟩ = deRhamH1Mk R B ⟨ω₂.1, ω₂.2⟩ at this
          rw [← sub_eq_zero, ← map_sub] at this; exact this
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        exact (Submodule.Quotient.mk_eq_zero _).mp h0
  · obtain ⟨m⟩ := y
    induction m using Submodule.Quotient.induction_on with
    | _ ω => exact ⟨Submodule.Quotient.mk ⟨ω.1, ω.2⟩, rfl⟩

theorem deRhamH1FrobEquivKerQuot_symm_mk (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (ω : Forms R B 1) (hω : ω ∈ deRhamCycles1 R B) :
    letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
    (deRhamH1FrobEquivKerQuot R B p hR).symm (Submodule.Quotient.mk ⟨ω, hω⟩) =
      ⟨deRhamH1Mk R B ⟨ω, hω⟩⟩ :=
  rfl

theorem deRhamH1FrobEquivKerQuot_mk (R B : Type u) [CommRing R] [CommRing B]
    [Algebra R B] (p : ℕ) [Fact p.Prime] (hR : (p : R) = 0)
    (ω : deRhamCycles1 R B) :
    letI : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
    deRhamH1FrobEquivKerQuot R B p hR ⟨deRhamH1Mk R B ω⟩ =
      Submodule.Quotient.mk ⟨ω.1, ω.2⟩ := by
  let _ : Algebra (FrobTwist R B p hR) B := (relFrobHom R B p hR).toAlgebra
  exact ((deRhamH1FrobEquivKerQuot R B p hR).toEquiv.eq_symm_apply).mp rfl

end EtaleH1Helpers

end Lib.HilbertModularForms.Geometry.RMModuli
