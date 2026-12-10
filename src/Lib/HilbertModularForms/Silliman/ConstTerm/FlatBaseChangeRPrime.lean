module

public import Lib.HilbertModularForms.Geometry.Engine.LeftExactCechBaseChange
public import Lib.HilbertModularForms.Silliman.IntegralConstTerm.TraceDescentBase
public import Lib.HilbertModularForms.Silliman.IsotypicAlgebra
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.TypeStar
import TauCeti.LinearAlgebra.End.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Flat Base Change `R' := R ⊗_{ℤ_[p]} O_unr` and Finite-Free Čech Exactness

For any unramified extension `E : UnramifiedPadicExt p` (constructed from
`UnramifiedCyclotomicExt p ℤ_[p] m` via `UnramifiedPadicExt.ofCyclotomic` with a single canonical
`Algebra ℤ_[p] O'` instance) and any finite flat `ℤ_[p]`-algebra `R`:
1. `extRing E R := R ⊗[ℤ_[p]] E.O'` with Galois action `extRingAct`, trace retraction
   `extRingTrace : extRing E R →ₗ[R] R`, injectivity of `R →+* extRing E R`, and `extRingTrace_eq_sum`.
2. `Module.Finite R (extRing E R)`, `Module.Free E.O' (extRing E R)`,
   `Module.Finite E.O' (extRing E R)`, `Module.Flat E.O' (extRing E R)`, and
   `IsNoetherianRing (extRing E R)`.
3. `cechSections_baseChange_equiv_of_basis`: finite-free base change commutes with `cechSections`.
4. `exists_lTensor_equivariant_split`: base change preserves `G`-equivariant splittings.
-/

@[expose] public section

noncomputable section

open LinearMap TensorProduct Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-- Diamond-free unramified extension of `ℤ_[p]` with a single `Algebra ℤ_[p] O'` instance and
Galois trace retraction `πO : O' →ₗ[ℤ_[p]] ℤ_[p]`. -/
structure UnramifiedPadicExt (p : ℕ) [Fact p.Prime] where
  O' : Type
  [commRing : CommRing O']
  [isDomain : IsDomain O']
  [isDVR : IsDiscreteValuationRing O']
  [algPadic : Algebra ℤ_[p] O']
  [finPadic : Module.Finite ℤ_[p] O']
  Gal : Type
  [fintypeGal : Fintype Gal]
  [groupGal : Group Gal]
  act : Gal → (O' ≃ₐ[ℤ_[p]] O')
  t : O'
  ht_trace : ∑ σ : Gal, act σ t = 1
  πO : O' →ₗ[ℤ_[p]] ℤ_[p]
  hπO_trace : ∀ a : O', algebraMap ℤ_[p] O' (πO a) = ∑ σ : Gal, act σ (t * a)
  hπO_one : πO 1 = 1

attribute [instance] UnramifiedPadicExt.commRing UnramifiedPadicExt.isDomain
  UnramifiedPadicExt.isDVR UnramifiedPadicExt.algPadic UnramifiedPadicExt.finPadic
  UnramifiedPadicExt.fintypeGal UnramifiedPadicExt.groupGal

/-- Extract `UnramifiedPadicExt p` from `UnramifiedCyclotomicExt p ℤ_[p] m`, selecting `E.algO`
consistently across all fields. -/
def UnramifiedPadicExt.ofCyclotomic {p m : ℕ} [Fact p.Prime]
    (E : UnramifiedCyclotomicExt p ℤ_[p] m) : UnramifiedPadicExt p where
  O' := E.O'
  commRing := E.commRing
  isDomain := E.isDomain
  isDVR := E.isDVR
  algPadic := E.algO
  finPadic := E.finO
  Gal := E.Gal
  fintypeGal := E.fintypeGal
  groupGal := E.groupGal
  act := E.act
  t := E.t
  ht_trace := E.ht_trace
  πO := E.πO
  hπO_trace := E.hπO_trace
  hπO_one := E.hπO_one

section ExtRingBaseChange

variable {p : ℕ} [Fact p.Prime] (E : UnramifiedPadicExt p)
variable (R : Type) [CommRing R] [Algebra ℤ_[p] R]

/-- Unramified base-change ring `R' := R ⊗_{ℤ_[p]} E.O'`. -/
abbrev extRing : Type := R ⊗[ℤ_[p]] E.O'

/-- Galois action of `E.Gal` on `extRing E R` acting on the `E.O'` factor. -/
def extRingAct (σ : E.Gal) : extRing E R ≃+* extRing E R :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[ℤ_[p]] R) (E.act σ)).toRingEquiv

/-- `extRingAct E R σ` fixes `algebraMap R (extRing E R) r`. -/
theorem extRingAct_commutes (σ : E.Gal) (r : R) :
    extRingAct E R σ (algebraMap R (extRing E R) r) = algebraMap R (extRing E R) r := by
  change (Algebra.TensorProduct.congr (AlgEquiv.refl : R ≃ₐ[ℤ_[p]] R) (E.act σ))
    (r ⊗ₜ[ℤ_[p]] (1 : E.O')) = r ⊗ₜ[ℤ_[p]] (1 : E.O')
  simp

/-- `R`-linear Galois trace retraction `extRing E R →ₗ[R] R` induced by `E.πO : E.O' →ₗ[ℤ_[p]] ℤ_[p]`. -/
def extRingTrace : extRing E R →ₗ[R] R where
  toFun := (TensorProduct.rid ℤ_[p] R).toLinearMap.comp (LinearMap.lTensor R E.πO)
  map_add' := map_add _
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul r' a =>
      simp only [RingHom.id_apply, Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, LinearMap.comp_apply,
        LinearMap.lTensor_tmul, LinearEquiv.coe_coe, TensorProduct.rid_tmul,
        one_mul, Algebra.algebraMap_self]
      ring
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

@[simp]
theorem extRingTrace_tmul (r : R) (a : E.O') :
    extRingTrace E R (r ⊗ₜ[ℤ_[p]] a) = E.πO a • r := rfl

theorem extRingTrace_algebraMap (r : R) :
    extRingTrace E R (algebraMap R (extRing E R) r) = r := by
  change extRingTrace E R (r ⊗ₜ[ℤ_[p]] (1 : E.O')) = r
  rw [extRingTrace_tmul, E.hπO_one, one_smul]

theorem algebraMap_extRing_injective : Function.Injective (algebraMap R (extRing E R)) :=
  Function.LeftInverse.injective (extRingTrace_algebraMap E R)

theorem extRingTrace_eq_sum (x : extRing E R) :
    algebraMap R (extRing E R) (extRingTrace E R x) =
      ∑ σ : E.Gal, extRingAct E R σ (((1 : R) ⊗ₜ[ℤ_[p]] E.t) * x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy]
  | tmul r a =>
    rw [extRingTrace_tmul, Algebra.TensorProduct.algebraMap_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, Algebra.algebraMap_self, RingHom.id_apply,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one, E.hπO_trace a, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ rfl

instance instModuleFinite_extRing : Module.Finite R (extRing E R) := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' ℤ_[p] E.O'
  let gen : Fin n → extRing E R := fun i ↦ (1 : R) ⊗ₜ[ℤ_[p]] f (Pi.single i 1)
  refine Module.Finite.of_surjective
    (LinearMap.lsum R (fun _ : Fin n ↦ R) (extRing E R) fun i ↦
      (LinearMap.lsmul R (extRing E R)).flip (gen i)) ?_
  intro x
  induction x using TensorProduct.inductionOn with
  | add a b ha hb =>
    obtain ⟨ca, hca⟩ := ha; obtain ⟨cb, hcb⟩ := hb
    exact ⟨ca + cb, by rw [map_add, hca, hcb]⟩
  | tmul r a =>
    obtain ⟨u, hu⟩ := hf a
    have ha_eq : a = ∑ i : Fin n, u i • f (Pi.single i (1 : ℤ_[p])) := by
      rw [← hu]
      conv_lhs => rw [show u = ∑ i : Fin n, u i • Pi.single i (1 : ℤ_[p]) from by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [_root_.map_smul]
    refine ⟨fun i ↦ u i • r, ?_⟩
    rw [ha_eq, TensorProduct.tmul_sum, LinearMap.lsum_apply]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      LinearMap.flip_apply, LinearMap.lsmul_apply, gen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← TensorProduct.smul_tmul,
      one_mul]

/-- Canonical `E.O'`-algebra structure on `extRing E R = R ⊗[ℤ_[p]] E.O'`. -/
@[instance_reducible]
def instAlgebra_O'_extRing : Algebra E.O' (extRing E R) :=
  (Algebra.TensorProduct.includeRight (R := ℤ_[p]) (A := R) (B := E.O')).toRingHom.toAlgebra

attribute [local instance] instAlgebra_O'_extRing

/-- Scalar tower `ℤ_[p] → E.O' → extRing E R`. -/
instance instIsScalarTower_padic_O'_extRing : IsScalarTower ℤ_[p] E.O' (extRing E R) :=
  IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply]
    change algebraMap ℤ_[p] R c ⊗ₜ[ℤ_[p]] (1 : E.O') =
      (1 : R) ⊗ₜ[ℤ_[p]] (algebraMap ℤ_[p] E.O' c)
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]

/-- `E.O'`-linear commutativity equivalence `E.O' ⊗[ℤ_[p]] R ≃ₗ[E.O'] extRing E R`. -/
def extRingCommEquiv : (E.O' ⊗[ℤ_[p]] R) ≃ₗ[E.O'] extRing E R where
  toFun := TensorProduct.comm ℤ_[p] E.O' R
  invFun := (TensorProduct.comm ℤ_[p] E.O' R).symm
  left_inv := (TensorProduct.comm ℤ_[p] E.O' R).left_inv
  right_inv := (TensorProduct.comm ℤ_[p] E.O' R).right_inv
  map_add' := map_add _
  map_smul' c x := by
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp [smul_add, map_add, ha, hb]
    | tmul a r =>
      simp only [RingHom.id_apply, TensorProduct.smul_tmul', TensorProduct.comm_tmul]
      change r ⊗ₜ[ℤ_[p]] (c * a) = Algebra.TensorProduct.includeRight c * (r ⊗ₜ[ℤ_[p]] a)
      simp [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul]

section FiniteFlat

variable [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]

instance instModuleFree_O'_extRing : Module.Free E.O' (extRing E R) := by
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] R
  exact Module.Free.of_basis ((b.baseChange E.O').map (extRingCommEquiv E R))

instance instModuleFinite_O'_extRing : Module.Finite E.O' (extRing E R) := by
  have : Module.Free ℤ_[p] R := Module.free_of_finite_type_torsion_free'
  let b := Module.Free.chooseBasis ℤ_[p] R
  have : Finite (Module.Free.ChooseBasisIndex ℤ_[p] R) := Module.Finite.finite_basis b
  exact Module.Finite.of_basis ((b.baseChange E.O').map (extRingCommEquiv E R))

instance instModuleFlat_O'_extRing : Module.Flat E.O' (extRing E R) := inferInstance

instance instIsNoetherianRing_extRing : IsNoetherianRing (extRing E R) :=
  Algebra.FiniteType.isNoetherianRing E.O' (extRing E R)

end FiniteFlat

end ExtRingBaseChange

section FiniteFreeCechAndSplit

/-- For ANY `FlatCechDatum O` and ANY finite free `O`-module `B` (e.g. `extRing E R` over `E.O'`),
`cechSections D B` commutes with tensoring: `B ⊗[O] cechSections D O ≃ₗ[O] cechSections D B`. -/
def cechSections_baseChange_equiv_of_basis {O : Type} [CommRing O] (D : FlatCechDatum O)
    {B : Type} [AddCommGroup B] [Module O B] {n : ℕ} (b : Module.Basis (Fin n) O B) :
    (B ⊗[O] cechSections D O) ≃ₗ[O] cechSections D B := by
  let toF : B ⊗[O] cechSections D O →ₗ[O] cechSections D B :=
    TensorProduct.lift
      { toFun := fun v ↦ cechMap D (LinearMap.toSpanSingleton O B v)
        map_add' := fun v₁ v₂ ↦ by
          apply LinearMap.ext; intro x; apply Subtype.ext; funext i
          change LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B (v₁ + v₂)) (x.1 i) =
            LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B v₁) (x.1 i) +
              LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B v₂) (x.1 i)
          induction x.1 i using TensorProduct.inductionOn with
          | tmul c m => simp [TensorProduct.add_tmul, smul_add]
          | add u₁ u₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; abel
        map_smul' := fun c v ↦ by
          apply LinearMap.ext; intro x; apply Subtype.ext; funext i
          change LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B (c • v)) (x.1 i) =
            c • LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B v) (x.1 i)
          induction x.1 i using TensorProduct.inductionOn with
          | tmul a m => simp [TensorProduct.smul_tmul', smul_comm c a v]
          | add u₁ u₂ ih₁ ih₂ => simp only [map_add, smul_add, ih₁, ih₂] }
  let invF : cechSections D B →ₗ[O] B ⊗[O] cechSections D O :=
    { toFun := fun x ↦ ∑ k : Fin n, b k ⊗ₜ[O] cechMap D (b.coord k) x
      map_add' := fun x y ↦ by simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp [map_smul, TensorProduct.tmul_smul, Finset.smul_sum] }
  refine LinearEquiv.ofLinearMap toF invF ?_ ?_
  · apply LinearMap.ext; intro x; apply Subtype.ext; funext i
    simp only [toF, invF, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk,
      AddHom.coe_mk, map_sum, TensorProduct.lift.tmul, Submodule.coe_sum, Finset.sum_apply]
    change (∑ k : Fin n, LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B (b k))
      (LinearMap.rTensor (D.M i) (b.coord k) (x.1 i))) = x.1 i
    induction x.1 i using TensorProduct.inductionOn with
    | tmul v m =>
      simp only [LinearMap.rTensor_tmul, LinearMap.toSpanSingleton_apply, Module.Basis.coord_apply,
        ← TensorProduct.sum_tmul, ← Module.Basis.equivFun_apply, b.sum_equivFun]
    | add u₁ u₂ ih₁ ih₂ =>
      simp only [map_add, Finset.sum_add_distrib, ih₁, ih₂]
  · apply TensorProduct.ext'; intro v x
    change ∑ k : Fin n, b k ⊗ₜ[O] cechMap D (b.coord k)
      (cechMap D (LinearMap.toSpanSingleton O B v) x) = v ⊗ₜ[O] x
    have hcomp (k : Fin n) :
        cechMap D (b.coord k) (cechMap D (LinearMap.toSpanSingleton O B v) x) =
          b.coord k v • x := by
      apply Subtype.ext; funext i
      change LinearMap.rTensor (D.M i) (b.coord k)
        (LinearMap.rTensor (D.M i) (LinearMap.toSpanSingleton O B v) (x.1 i)) =
        b.coord k v • x.1 i
      rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
      have h1 : (b.coord k).comp (LinearMap.toSpanSingleton O B v) =
          b.coord k v • (LinearMap.id : O →ₗ[O] O) := by
        ext; simp
      rw [h1, LinearMap.rTensor_smul, LinearMap.rTensor_id, LinearMap.smul_apply,
        LinearMap.id_apply]
    simp_rw [hcomp, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul,
      Module.Basis.coord_apply, ← Module.Basis.equivFun_apply, b.sum_equivFun]

/-- Base change along any `O`-algebra `R'` preserves `G`-equivariant splittings of linear maps. -/
theorem exists_lTensor_equivariant_split {O R' : Type*} [CommRing O] [CommRing R'] [Algebra O R']
    {G : Type*} [Monoid G] {M N : Type*} [AddCommGroup M] [Module O M]
    [AddCommGroup N] [Module O N]
    (ρM : G →* Module.End O M) (ρN : G →* Module.End O N)
    (f : M →ₗ[O] N) (s : N →ₗ[O] M)
    (hs : IsEquivariant ρN ρM s) (hfs : f ∘ₗ s = LinearMap.id) :
    let ρM' : G →* Module.End R' (R' ⊗[O] M) :=
      { toFun := fun g ↦ (ρM g).baseChange R'
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ ↦ by
          apply TensorProduct.AlgebraTensorModule.ext; intro r m; simp }
    let ρN' : G →* Module.End R' (R' ⊗[O] N) :=
      { toFun := fun g ↦ (ρN g).baseChange R'
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ ↦ by
          apply TensorProduct.AlgebraTensorModule.ext; intro r n; simp }
    IsEquivariant ρN' ρM' (s.baseChange R') ∧
      (f.baseChange R') ∘ₗ (s.baseChange R') = LinearMap.id := by
  refine ⟨fun g ↦ ?_, ?_⟩
  · apply TensorProduct.AlgebraTensorModule.ext; intro r n
    have hg := LinearMap.congr_fun (hs g) n
    simp only [LinearMap.comp_apply] at hg
    change (s.baseChange R') ((ρN g).baseChange R' (r ⊗ₜ[O] n)) =
      (ρM g).baseChange R' ((s.baseChange R') (r ⊗ₜ[O] n))
    simp only [LinearMap.baseChange_tmul, hg]
  · apply TensorProduct.AlgebraTensorModule.ext; intro r n
    have h1 := LinearMap.congr_fun hfs n
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.baseChange_tmul] at h1 ⊢
    rw [h1]

end FiniteFreeCechAndSplit

end Lib.HilbertModularForms.Silliman.ConstTerm
