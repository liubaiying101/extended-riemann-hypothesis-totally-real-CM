module

public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
public import Lib.HilbertModularForms.Silliman.ConstTerm.ProjectiveQuotientBaseChange
public import Lib.HilbertModularForms.Silliman.ConstTerm.TateEval.RingFiberSplit
import Mathlib.Tactic.Lemma

/-!
# Adic Stalk Tensor Equivalences and Semilinear Completion Maps

Provides:
- `isLocallyNoetherian_quotient` and `isLocallyNoetherian_Y'` from `S7QuotientProjModel`
- `moduleFinite_stalk_of_isFiniteType` for finite-type `Scheme.Modules`
- `adicStalkEquivTensor` and its germ formula `adicStalkEquivTensor_symm_tmul`
- `adicModuleMapOfComap` lifting semilinear stalk maps to `AdicCompletion`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory SheafOfModules
open Lib.HilbertModularForms.Silliman.ConstTerm

namespace Lib.HilbertModularForms.Silliman.ConstTerm.TateEval

section NoetherianAndFinite

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
variable {p : ℕ} [Fact (Nat.Prime p)]
variable {𝔫 : (nonZeroDivisors (Ideal (NumberField.RingOfIntegers F)))}
variable {L : S7LevelCoverInput p F 𝔫}

/-- `quotient L.σY'` is locally Noetherian via `Q.j_Ver ≫ Limits.prod.snd` over `Spec L.E.O'`. -/
lemma isLocallyNoetherian_quotient (Q : S7QuotientProjModel L) :
    IsLocallyNoetherian (TauCeti.InvariantQuotient.quotient L.σY') := by
  have : IsProper (Q.j_Ver ≫ Limits.prod.snd) := Q.hj_Ver_snd.symm ▸ Q.instProperBase
  have : IsLocallyNoetherian (Spec ↧L.E.O') := inferInstance
  exact LocallyOfFiniteType.isLocallyNoetherian (Q.j_Ver ≫ Limits.prod.snd)

/-- `L.Y'` is locally Noetherian since `projection L.σY' Q.hσ` is finite onto a locally Noetherian
quotient. -/
lemma isLocallyNoetherian_Y' (Q : S7QuotientProjModel L) : IsLocallyNoetherian L.Y' := by
  have := isLocallyNoetherian_quotient Q
  have := Q.instFiniteProj
  exact LocallyOfFiniteType.isLocallyNoetherian (TauCeti.InvariantQuotient.projection L.σY' Q.hσ)

/-- Stalks of a finite-type `X.Modules` are finite over `X.presheaf.stalk x`. -/
lemma moduleFinite_stalk_of_isFiniteType {X : Scheme} (M : X.Modules) [M.IsFiniteType]
    (x : ↥X) : Module.Finite (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
  obtain ⟨U, f, hf, hxU⟩ :=
    (Opens.mem_grothendieckTopology ↥X).mp (σ.coversTop ⊤) x (Set.mem_univ x)
  obtain ⟨i, ⟨g⟩⟩ := hf
  have hxi : x ∈ σ.X i := g.le hxU
  have hft : (σ.generators i).IsFiniteType := hσ.isFiniteType i
  have : Finite (σ.generators i).I := hft.finite
  have hspan := (σ.generators i).span_germ_eq_top (R := X.sheaf) (M := M) (U := σ.X i) hxi
  let gfun : (σ.generators i).I → M.presheaf.stalk x := fun k ↦
    (ConcreteCategory.hom (M.presheaf.germ (σ.X i) x hxi))
      (((σ.generators i).s k).1 (Opposite.op (Over.mk (𝟙 (σ.X i)))))
  rw [Module.finite_def]
  refine ⟨(Set.finite_range gfun).toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  exact hspan

end NoetherianAndFinite

section StalkTensor

/-- Completed stalk of a quasicoherent finite-type `X.Modules` at `x ∈ U` (for affine `U` and
Noetherian stalk) is isomorphic to the base change of `Γ(M, U)` to `AdicCompletion 𝔪_x O_x`. -/
noncomputable def adicStalkEquivTensor {X : Scheme} (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] {U : X.Opens} (hU : IsAffineOpen U)
    (x : ↥U) [IsNoetherianRing (X.presheaf.stalk ↑x)] :
    AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (M.presheaf.stalk ↑x) ≃ₗ[
        AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x)]
      TensorProduct Γ(X, U)
        (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x))
        Γ(M, U) := by
  have : Module.Finite (X.presheaf.stalk ↑x) (M.presheaf.stalk ↑x) :=
    moduleFinite_stalk_of_isFiniteType M ↑x
  have e₁ := (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian
    (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (M.presheaf.stalk ↑x)).symm
  have hbc : IsBaseChange (X.presheaf.stalk ↑x) (M.germₗ x) := Scheme.Modules.isBaseChange_germₗ M x hU
  have e₂ := TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl
      (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x))
      (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x)))
    hbc.equiv.symm
  have e₃ := TensorProduct.AlgebraTensorModule.cancelBaseChange
    Γ(X, U) (X.presheaf.stalk ↑x)
    (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x))
    (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x))
    Γ(M, U)
  exact e₁.trans (e₂.trans e₃)

lemma adicStalkEquivTensor_symm_tmul {X : Scheme} (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] {U : X.Opens} (hU : IsAffineOpen U)
    (x : ↥U) [IsNoetherianRing (X.presheaf.stalk ↑x)]
    (r : AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (X.presheaf.stalk ↑x))
    (s : Γ(M, U)) :
    (adicStalkEquivTensor M hU x).symm (r ⊗ₜ[Γ(X, U)] s) =
      r • AdicCompletion.of (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x))
        (M.presheaf.stalk ↑x) (M.germₗ x s) := by
  have : Module.Finite (X.presheaf.stalk ↑x) (M.presheaf.stalk ↑x) :=
    moduleFinite_stalk_of_isFiniteType M ↑x
  have hbc : IsBaseChange (X.presheaf.stalk ↑x) (M.germₗ x) := Scheme.Modules.isBaseChange_germₗ M x hU
  rw [LinearEquiv.symm_apply_eq, map_smul]
  dsimp [adicStalkEquivTensor]
  have h1 : (AdicCompletion.ofTensorProductEquivOfFiniteNoetherian
      (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x)) (M.presheaf.stalk ↑x)).symm
      (AdicCompletion.of (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x))
        (M.presheaf.stalk ↑x) (M.germₗ x s)) =
      (1 : AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x))
        (X.presheaf.stalk ↑x)) ⊗ₜ[X.presheaf.stalk ↑x] M.germₗ x s := by
    rw [LinearEquiv.symm_apply_eq]
    change AdicCompletion.of _ _ _ = AdicCompletion.ofTensorProduct _ _
      ((1 : AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk ↑x))
        (X.presheaf.stalk ↑x)) ⊗ₜ[X.presheaf.stalk ↑x] _)
    rw [AdicCompletion.ofTensorProduct_tmul, one_smul]
  rw [h1, TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    hbc.equiv_symm_apply, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    one_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end StalkTensor

section AdicModuleMap

noncomputable def adicModuleMapOfComapLevel {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {I : Ideal R} {J : Ideal S} {φ : R →+* S} (hφ : I ≤ Ideal.comap φ J)
    (f : M →ₛₗ[φ] N) (n : ℕ) :
    (M ⧸ (I ^ n • (⊤ : Submodule R M))) →+ (N ⧸ (J ^ n • (⊤ : Submodule S N))) :=
  ((I ^ n • (⊤ : Submodule R M)).liftQ ((J ^ n • (⊤ : Submodule S N)).mkQ.comp f) (by
    rw [Submodule.smul_le]
    intro r hr m _
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, map_smulₛₗ]
    have hin : I ^ n ≤ Ideal.comap φ (J ^ n) :=
      Ideal.map_le_iff_le_comap.mp (by
        rw [Ideal.map_pow]
        exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.mpr hφ) n)
    exact Submodule.smul_mem_smul (hin hr) Submodule.mem_top)).toAddMonoidHom

/-- Lift a `φ`-semilinear map `M →ₛₗ[φ] N` with `I ≤ φ⁻¹(J)` to `AdicCompletion I M →+ AdicCompletion J N`. -/
noncomputable def adicModuleMapOfComap {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {I : Ideal R} {J : Ideal S} {φ : R →+* S} (hφ : I ≤ Ideal.comap φ J)
    (f : M →ₛₗ[φ] N) :
    AdicCompletion I M →+ AdicCompletion J N where
  toFun x :=
    { val := fun n ↦ adicModuleMapOfComapLevel hφ f n (x.val n)
      property := by
        intro m n hmn
        obtain ⟨x_n, hx_n⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
        have hx := x.property hmn
        dsimp only
        rw [← hx_n] at hx ⊢
        rw [← hx]
        rfl }
  map_zero' := by ext n; exact map_zero _
  map_add' x y := by ext n; exact map_add _ _ _

lemma adicModuleMapOfComap_of {R S M N : Type} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {I : Ideal R} {J : Ideal S} {φ : R →+* S} (hφ : I ≤ Ideal.comap φ J)
    (f : M →ₛₗ[φ] N) (m : M) :
    adicModuleMapOfComap hφ f (AdicCompletion.of I M m) = AdicCompletion.of J N (f m) := by
  ext n; rfl

end AdicModuleMap

end Lib.HilbertModularForms.Silliman.ConstTerm.TateEval
