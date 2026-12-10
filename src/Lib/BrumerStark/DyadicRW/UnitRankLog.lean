module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.SimpleModule.Basic
import Lib.BrumerStark.Selmer.PlaceLatticeInjective
import Mathlib.Tactic.TypeStar

/-!
# Base change to `ℝ[G]` of `ℤ[G]`-modules

General algebra used by the equivariant Dirichlet `S`-unit theorem
(`Lib.BrumerStark.DyadicRW.baseChange_real_smoothSUnits_equiv_degreeZero_aux`). For a finite
abelian group `G`:

* `realGroupRing_baseChange_bijective`: a `ℤ[G]`-linear map whose kernel and cokernel are killed by
  nonzero integers becomes an isomorphism after `ℝ[G] ⊗_{ℤ[G]} -`.
* `realGroupRing_baseChange_exact`: `ℝ[G] ⊗_{ℤ[G]} -` is exact (`ℝ[G]` is flat over `ℤ[G]`).
* `nonempty_linearEquiv_of_exact`: over a semisimple ring, two short exact sequences with
  isomorphic outer terms have isomorphic middle terms.
* `nonempty_realGroupRing_tensor_equiv_of_isBaseChange`: an equivariant lattice `M` in a real
  representation `V` satisfies `ℝ[G] ⊗_{ℤ[G]} M ≃ V` as `ℝ[G]`-modules.
-/

@[expose] public section

noncomputable section

open scoped MonoidAlgebra AlgebraMonoidAlgebra TensorProduct

namespace Lib.BrumerStark.DyadicRW

section RealGroupRing

variable {G : Type} [CommGroup G]

/-- An element killed by a nonzero integer dies in `ℝ[G] ⊗_{ℤ[G]} M`. -/
theorem realGroupRing_tmul_eq_zero_of_zsmul_eq_zero {M : Type*} [AddCommGroup M]
    [Module (MonoidAlgebra ℤ G) M] {n : ℤ} (hn : n ≠ 0) {m : M} (hm : n • m = 0)
    (r : MonoidAlgebra ℝ G) : r ⊗ₜ[MonoidAlgebra ℤ G] m = 0 := by
  have hr : r = n • ((n : ℝ)⁻¹ • r) := by
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  rw [hr, TensorProduct.smul_tmul, hm, TensorProduct.tmul_zero]

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module (MonoidAlgebra ℤ G) M]
  [Module (MonoidAlgebra ℤ G) N]

/-- If `n • N ⊆ f(M)` for a nonzero integer `n`, then `ℝ[G] ⊗ f` is surjective. -/
theorem realGroupRing_baseChange_surjective (f : M →ₗ[MonoidAlgebra ℤ G] N) {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ y, ∃ x, f x = n • y) :
    Function.Surjective (f.baseChange (MonoidAlgebra ℝ G)) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul r y =>
    obtain ⟨x, hx⟩ := hf y
    refine ⟨((n : ℝ)⁻¹ • r) ⊗ₜ x, ?_⟩
    rw [LinearMap.baseChange_tmul, hx, ← TensorProduct.smul_tmul, ← Int.cast_smul_eq_zsmul ℝ,
      smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul]
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add _ _ _⟩

/-- `ℝ[G] ⊗_{ℤ[G]} -` is exact. -/
theorem realGroupRing_baseChange_exact {P : Type*} [AddCommGroup P] [Module (MonoidAlgebra ℤ G) P]
    {i : M →ₗ[MonoidAlgebra ℤ G] N} {p : N →ₗ[MonoidAlgebra ℤ G] P} (h : Function.Exact i p) :
    Function.Exact (i.baseChange (MonoidAlgebra ℝ G)) (p.baseChange (MonoidAlgebra ℝ G)) := by
  have := flat_monoidAlgebra_of_flat_int G ℝ
  rw [LinearMap.baseChange_eq_lTensor, LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_exact _ h

/-- `ℝ[G] ⊗_{ℤ[G]} -` preserves injectivity. -/
theorem realGroupRing_baseChange_injective_of_injective {f : M →ₗ[MonoidAlgebra ℤ G] N}
    (hf : Function.Injective f) : Function.Injective (f.baseChange (MonoidAlgebra ℝ G)) := by
  have := flat_monoidAlgebra_of_flat_int G ℝ
  rw [LinearMap.baseChange_eq_lTensor]
  exact Module.Flat.lTensor_preserves_injective_linearMap f hf

/-- If the kernel of `f` is killed by a nonzero integer, then `ℝ[G] ⊗ f` is injective. -/
theorem realGroupRing_baseChange_injective (f : M →ₗ[MonoidAlgebra ℤ G] N) {n : ℤ} (hn : n ≠ 0)
    (hf : ∀ x, f x = 0 → n • x = 0) :
    Function.Injective (f.baseChange (MonoidAlgebra ℝ G)) := by
  have hex := realGroupRing_baseChange_exact (G := G) (LinearMap.exact_subtype_ker_map f)
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨w, rfl⟩ := (hex z).1 hz
  have hw : ∀ w : MonoidAlgebra ℝ G ⊗[MonoidAlgebra ℤ G] LinearMap.ker f, w = 0 := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul r k =>
      exact realGroupRing_tmul_eq_zero_of_zsmul_eq_zero hn
        (Subtype.ext (by simpa using hf k.1 k.2)) r
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [hw w, map_zero]

/-- A `ℤ[G]`-linear map whose kernel and cokernel are killed by nonzero integers becomes bijective
after `ℝ[G] ⊗_{ℤ[G]} -`. -/
theorem realGroupRing_baseChange_bijective (f : M →ₗ[MonoidAlgebra ℤ G] N) {n m : ℤ} (hn : n ≠ 0)
    (hm : m ≠ 0) (hker : ∀ x, f x = 0 → n • x = 0) (hcoker : ∀ y, ∃ x, f x = m • y) :
    Function.Bijective (f.baseChange (MonoidAlgebra ℝ G)) :=
  ⟨realGroupRing_baseChange_injective f hn hker, realGroupRing_baseChange_surjective f hm hcoker⟩

end RealGroupRing

section Semisimple

variable {R : Type*} [Ring R] {A M C A' M' C' : Type*} [AddCommGroup A] [AddCommGroup M]
  [AddCommGroup C] [AddCommGroup A'] [AddCommGroup M'] [AddCommGroup C'] [Module R A] [Module R M]
  [Module R C] [Module R A'] [Module R M'] [Module R C']

/-- Over a semisimple module, a short exact sequence `0 → A → M → C → 0` splits. -/
theorem nonempty_linearEquiv_prod_of_exact [IsSemisimpleModule R M] (i : A →ₗ[R] M)
    (p : M →ₗ[R] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (h : Function.Exact i p) : Nonempty (M ≃ₗ[R] A × C) := by
  obtain ⟨q, hq⟩ := exists_isCompl (LinearMap.range i)
  let eA : LinearMap.range i ≃ₗ[R] A := (LinearEquiv.ofInjective i hi).symm
  let eC : q ≃ₗ[R] C := (Submodule.quotientEquivOfIsCompl _ q hq).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ h.linearMap_ker_eq.symm ≪≫ₗ p.quotKerEquivOfSurjective hp
  exact ⟨(Submodule.prodEquivOfIsCompl _ q hq).symm ≪≫ₗ eA.prodCongr eC⟩

/-- Over semisimple modules, two short exact sequences with isomorphic outer terms have isomorphic
middle terms. -/
theorem nonempty_linearEquiv_of_exact [IsSemisimpleModule R M] [IsSemisimpleModule R M']
    (i : A →ₗ[R] M) (p : M →ₗ[R] C) (hi : Function.Injective i) (hp : Function.Surjective p)
    (h : Function.Exact i p) (i' : A' →ₗ[R] M') (p' : M' →ₗ[R] C')
    (hi' : Function.Injective i') (hp' : Function.Surjective p') (h' : Function.Exact i' p')
    (eA : A ≃ₗ[R] A') (eC : C ≃ₗ[R] C') : Nonempty (M ≃ₗ[R] M') := by
  obtain ⟨e⟩ := nonempty_linearEquiv_prod_of_exact i p hi hp h
  obtain ⟨e'⟩ := nonempty_linearEquiv_prod_of_exact i' p' hi' hp' h'
  exact ⟨e ≪≫ₗ eA.prodCongr eC ≪≫ₗ e'.symm⟩

end Semisimple

section Lattice

variable {G : Type} [CommGroup G]

/-- An equivariant lattice `i : M → V` (`IsBaseChange ℝ i`) in a real representation `V` of `G`
gives `ℝ[G] ⊗_{ℤ[G]} M ≃ V` as `ℝ[G]`-modules. -/
theorem nonempty_realGroupRing_tensor_equiv_of_isBaseChange {M V : Type*} [AddCommGroup M]
    [AddCommGroup V] [Module ℝ V] (ρ : Representation ℤ G M) (σ : Representation ℝ G V)
    (i : M →ₗ[ℤ] V) (hi : IsBaseChange ℝ i) (hρ : ∀ g x, i (ρ g x) = σ g (i x)) :
    Nonempty ((MonoidAlgebra ℝ G ⊗[MonoidAlgebra ℤ G] ρ.asModule) ≃ₗ[MonoidAlgebra ℝ G]
      σ.asModule) := by
  let : Module (MonoidAlgebra ℤ G) σ.asModule :=
    Module.compHom _ (algebraMap (MonoidAlgebra ℤ G) (MonoidAlgebra ℝ G))
  have : IsScalarTower (MonoidAlgebra ℤ G) (MonoidAlgebra ℝ G) σ.asModule :=
    IsScalarTower.of_compHom _ _ _
  have hsingle (g : G) (c : ℝ) (v : V) :
      σ.asModuleEquiv ((MonoidAlgebra.single g c : MonoidAlgebra ℝ G) • σ.asModuleEquiv.symm v) =
        c • σ g v := by
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single]
    rfl
  let l0 : ρ.asModule →+ σ.asModule := σ.asModuleEquiv.symm.toAddMonoidHom.comp
    (i.toAddMonoidHom.comp ρ.asModuleEquiv.toAddMonoidHom)
  let l : ρ.asModule →ₗ[MonoidAlgebra ℤ G] σ.asModule :=
    { toFun := l0
      map_add' := l0.map_add
      map_smul' := fun a x ↦ by
        rw [RingHom.id_apply]
        induction a using MonoidAlgebra.induction_linear with
        | zero => simp only [zero_smul, map_zero]
        | add a b ha hb => simp only [add_smul, map_add, ha, hb]
        | single g c =>
          apply σ.asModuleEquiv.injective
          change σ.asModuleEquiv (σ.asModuleEquiv.symm (i (ρ.asModuleEquiv
              ((MonoidAlgebra.single g c : MonoidAlgebra ℤ G) • x)))) =
            σ.asModuleEquiv ((algebraMap (MonoidAlgebra ℤ G) (MonoidAlgebra ℝ G)
              (MonoidAlgebra.single g c)) • σ.asModuleEquiv.symm (i (ρ.asModuleEquiv x)))
          rw [MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, hsingle,
            Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single,
            LinearEquiv.apply_symm_apply, LinearMap.smul_apply, map_zsmul, hρ, algebraMap_int_eq,
            eq_intCast, Int.cast_smul_eq_zsmul] }
  let φ := LinearMap.liftBaseChange (MonoidAlgebra ℝ G) l
  let j : M →ₗ[ℤ] MonoidAlgebra ℝ G ⊗[MonoidAlgebra ℤ G] ρ.asModule :=
    ((TensorProduct.mk (MonoidAlgebra ℤ G) (MonoidAlgebra ℝ G) ρ.asModule 1).toAddMonoidHom.comp
      ρ.asModuleEquiv.symm.toAddMonoidHom).toIntLinearMap
  let ψ := hi.lift j
  have hψ (m : M) : ψ (i m) = 1 ⊗ₜ ρ.asModuleEquiv.symm m := hi.lift_eq j m
  have hleft (z : MonoidAlgebra ℝ G ⊗[MonoidAlgebra ℤ G] ρ.asModule) :
      ψ (σ.asModuleEquiv (φ z)) = z := by
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add φ, map_add σ.asModuleEquiv, map_add ψ, ha, hb]
    | tmul r x =>
      rw [LinearMap.liftBaseChange_tmul]
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp only [zero_smul, map_zero, TensorProduct.zero_tmul]
      | add a b ha hb =>
        rw [add_smul, map_add σ.asModuleEquiv, map_add ψ, ha, hb, TensorProduct.add_tmul]
      | single g c =>
        have hv : σ.asModuleEquiv ((MonoidAlgebra.single g c : MonoidAlgebra ℝ G) • l x) =
            c • i (ρ g (ρ.asModuleEquiv x)) := by
          change σ.asModuleEquiv (_ • σ.asModuleEquiv.symm (i (ρ.asModuleEquiv x))) = _
          rw [hsingle, hρ]
        rw [hv, map_smul, hψ]
        have h1 : ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv x)) =
            (MonoidAlgebra.single g 1 : MonoidAlgebra ℤ G) • x := by
          apply ρ.asModuleEquiv.injective
          rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single, one_smul]
          rfl
        rw [h1, ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
        congr 1
        rw [Algebra.smul_def (MonoidAlgebra.single g 1 : MonoidAlgebra ℤ G), mul_one,
          MonoidAlgebra.algebraMap_def, MonoidAlgebra.mapRingHom_single, map_one,
          MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hright (v : V) : φ (ψ v) = σ.asModuleEquiv.symm v := by
    induction v using hi.inductionOn with
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
    | tmul m =>
      rw [hψ, LinearMap.liftBaseChange_tmul, one_smul]
      rfl
    | smul c v hv =>
      rw [map_smul, ← algebraMap_smul (MonoidAlgebra ℝ G), map_smul, hv]
      apply σ.asModuleEquiv.injective
      rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply, AlgHom.commutes,
        Module.algebraMap_end_apply]
      rfl
  refine ⟨LinearEquiv.ofBijective φ ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩⟩
  · rw [← hleft a, ← hleft b, hab]
  · exact ⟨ψ (σ.asModuleEquiv v), by rw [hright, LinearEquiv.symm_apply_apply]⟩

end Lattice

section Equivariant

variable {G : Type} [CommGroup G] {V W P : Type*} [AddCommGroup V] [AddCommGroup W]
  [AddCommGroup P] {ρ : Representation ℤ G V} {σ : Representation ℤ G W}
  {τ : Representation ℤ G P}

/-- An equivariant `ℤ`-linear map, as a `ℤ[G]`-linear map of the associated modules. -/
def equivariantAsModuleHom (f : V →ₗ[ℤ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    ρ.asModule →ₗ[MonoidAlgebra ℤ G] σ.asModule where
  toFun x := σ.asModuleEquiv.symm (f (ρ.asModuleEquiv x))
  map_add' x y := by rw [map_add, map_add, map_add]
  map_smul' a x := by
    rw [RingHom.id_apply]
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, zero_smul, map_zero, map_zero, map_zero]
    | add a b ha hb => rw [add_smul, add_smul, map_add, map_add, map_add, ha, hb]
    | single g c =>
      apply σ.asModuleEquiv.injective
      rw [Representation.asModuleEquiv_map_smul, Representation.asModuleEquiv_map_smul,
        Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
        LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, map_zsmul, hf]

/-- Base change of an equivariant map with kernel and cokernel killed by nonzero integers is an
isomorphism. -/
theorem equivariant_baseChange_bijective (f : V →ₗ[ℤ] W) (hf : ∀ g x, f (ρ g x) = σ g (f x))
    {n m : ℤ} (hn : n ≠ 0) (hm : m ≠ 0) (hker : ∀ x, f x = 0 → n • x = 0)
    (hcoker : ∀ y, ∃ x, f x = m • y) :
    Function.Bijective ((equivariantAsModuleHom f hf).baseChange (MonoidAlgebra ℝ G)) :=
  realGroupRing_baseChange_bijective _ hn hm (fun x hx ↦ hker x hx) (fun y ↦ hcoker y)

/-- Base change of a sequence `V → W → P` of equivariant maps, exact at `W`, with `V → W`
injective and the cokernel of `W → P` killed by a nonzero integer. -/
theorem equivariant_baseChange_exact (i : V →ₗ[ℤ] W) (hi : ∀ g x, i (ρ g x) = σ g (i x))
    (p : W →ₗ[ℤ] P) (hp : ∀ g x, p (σ g x) = τ g (p x)) (hinj : Function.Injective i)
    (hex : Function.Exact i p) {m : ℤ} (hm : m ≠ 0) (hcoker : ∀ y, ∃ x, p x = m • y) :
    Function.Injective ((equivariantAsModuleHom i hi).baseChange (MonoidAlgebra ℝ G)) ∧
      Function.Surjective ((equivariantAsModuleHom p hp).baseChange (MonoidAlgebra ℝ G)) ∧
      Function.Exact ((equivariantAsModuleHom i hi).baseChange (MonoidAlgebra ℝ G))
        ((equivariantAsModuleHom p hp).baseChange (MonoidAlgebra ℝ G)) :=
  ⟨realGroupRing_baseChange_injective_of_injective hinj,
    realGroupRing_baseChange_surjective _ hm hcoker, realGroupRing_baseChange_exact hex⟩

end Equivariant

end Lib.BrumerStark.DyadicRW
