module

public import Lib.BrumerStark.Interface.HilbertModularFormInterface
public import Lib.HilbertModularForms.Geometry.Engine.CuspBoundarySkyscraper
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.GAGACoverBridge
public import Lib.HilbertModularForms.Geometry.Engine.GAGA.Hub
public import Lib.HilbertModularForms.Silliman.ConstTerm.CuspPointwiseAct
public import Lib.HilbertModularForms.Silliman.ConstTerm.ExtRingReduced
public import Lib.HilbertModularForms.Silliman.ConstTerm.FlatBaseChangeRPrime
public import Lib.HilbertModularForms.Silliman.ConstTerm.GeomInput
import Lib.HilbertModularForms.Silliman.IntegralConstTerm.MemFormsOverChar
import Mathlib.Tactic.Ext
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
# Analytic GAGA Specialization, `formsOverChar` Membership, and Boundary Cusp Bridge

Connects `MemFormsOverChar`, `RouteCppGAGAPkg` / `AllCuspNormConstPkg`, `CuspBoundarySkyscraper`,
and `CuspPUnramBasis` to integral constant-term lifting:
1. `mem_formsOverChar_extRing_of_gaga`: derives `q ∈ formsOverChar P k 𝔫 (extRing E R) ψ'`
   directly from `hLat : IntegralLatticeFullProp` + complex specializations into `RouteCppGAGAPkg`
   (using `complex_separates_extRing` + `mem_formsOverChar_of_integral_classical`).
2. `constTermMap_eq_of_gaga`: matches `constTermMap P p k 𝔫 f = G.algConstMap s` via `qExp_injOn`
   whenever `qExp P k f = QExpansion.map φ' q = G.algQExp s`.
3. `cuspUnitMulEquiv`: builds the `NarrowRayClassGroup 𝔫`-equivariant `R'`-linear automorphism
   `uScale` on `C_pkSpace p k 𝔫 R'` from any `K1 𝔫`-, `BorelPlus`-, and `diamondCusp`-invariant
   unit function `u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ`.
4. `cuspBdryModule` & `cuspBdryDiamondAction`: equips `C_pkSpace p (2*r+1) 𝔫 R'` with an
   `A_bdry`-module structure, finiteness, and `NarrowRayClassGroup 𝔫`-equivariance directly from
   `CuspBoundarySkyscraper.smulBdryOfCusps` and `hpos`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
open Lib.HilbertModularForms.Geometry.Engine.GAGA
open Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

/-! ### 1. `formsOverChar` & `constTermMap` from `hLat` + `RouteCppGAGAPkg` -/

section GAGASpecializationBridge

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Given `hLat : IntegralLatticeFullProp`, any `q : QExpansion F (extRing E R)` whose every
complex specialization `QExpansion.map φ' q` matches `G.algQExp s` for a `φ' ∘ ψ'`-eigenform
`s ∈ G.charSubmodule (φ' ∘ ψ')` in a `RouteCppGAGAPkg` automatically lies in
`formsOverChar P k 𝔫 (extRing E R) ψ'`. -/
theorem mem_formsOverChar_extRing_of_gaga
    {p : ℕ} [Fact p.Prime] (E : UnramifiedPadicExt p)
    (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hLat : IntegralLatticeFullProp)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ' : NarrowRayClassGroup 𝔫 →* (extRing E R)ˣ)
    (q : QExpansion F (extRing E R))
    (hspec : ∀ φ' : extRing E R →+* ℂ,
      ∃ (Alg : Type) (_ : AddCommGroup Alg) (_ : Module ℂ Alg)
        (G : RouteCppGAGAPkg P p k 𝔫 Alg) (s : Alg),
        s ∈ G.charSubmodule ((Units.map φ'.toMonoidHom).comp ψ') ∧
        G.algQExp s = QExpansion.map φ' q) :
    q ∈ formsOverChar P k 𝔫 (extRing E R) ψ' := by
  refine mem_formsOverChar_of_integral_classical P hk 𝔫 hLat
    (complex_separates_extRing E R) ψ' q fun φ' ↦ ?_
  obtain ⟨Alg, _, _, G, s, hs, hq⟩ := hspec φ'
  rw [mem_qExpImage_iff _ _ ((ModularFormsChar_le k 𝔫 _).trans (ModularForms_le_holomorphic k (K1 𝔫)))]
  refine ⟨(G.equiv s).1, (G.charEquiv ((Units.map φ'.toMonoidHom).comp ψ') ⟨s, hs⟩).2, ?_⟩
  rw [G.equiv_qExp s, hq]

/-- Uniqueness of complex modular forms by `qExp_injOn`: if `f ∈ ModularFormsChar k 𝔫 ψℂ` has the
same `q`-expansion as `G.algQExp s` in a `RouteCppGAGAPkg`, then
`constTermMap P p k 𝔫 f = G.algConstMap s`. -/
theorem constTermMap_eq_of_gaga
    {p : ℕ} (P : PolarizationData F) {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰}
    {Alg : Type*} [AddCommGroup Alg] [Module ℂ Alg]
    (G : RouteCppGAGAPkg P p k 𝔫 Alg) {ψℂ : NarrowRayClassGroup 𝔫 →* ℂˣ}
    {f : AdelicFn F} (hf : f ∈ ModularFormsChar k 𝔫 ψℂ)
    {s : Alg} (hq : qExp P k f = G.algQExp s) :
    constTermMap P p k 𝔫 f = G.algConstMap s := by
  have hf_mod : f ∈ ModularForms k (K1 𝔫) := (Submodule.mem_inf.mp hf).1
  have hfeq : f = (G.equiv s).1 :=
    qExp_injOn P k 𝔫 hf_mod (G.equiv s).2 (hq.trans (G.equiv_qExp s).symm)
  rw [hfeq, G.equiv_constMap s]

/-- Convenience helper upgrading `RouteCppComponentGAGAInput` directly to `formsOverChar`
membership for `2 ≤ [F : ℚ]`. -/
theorem mem_formsOverChar_extRing_of_componentGAGA
    {p : ℕ} [Fact p.Prime] (hF : 2 ≤ Module.finrank ℚ F) (E : UnramifiedPadicExt p)
    (P : PolarizationData F) {k : ℤ} (hk : 2 ≤ k) (𝔫 : (Ideal (𝓞 F))⁰)
    (hLat : IntegralLatticeFullProp)
    (R : Type) [CommRing R] [IsReduced R] [Algebra ℤ_[p] R]
    [Module.Finite ℤ_[p] R] [Module.IsTorsionFree ℤ_[p] R]
    (ψ' : NarrowRayClassGroup 𝔫 →* (extRing E R)ˣ)
    (q : QExpansion F (extRing E R))
    (hspec : ∀ φ' : extRing E R →+* ℂ,
      ∃ (Alg : Type) (_ : AddCommGroup Alg) (_ : Module ℂ Alg)
        (I : RouteCppComponentGAGAInput P p k 𝔫 Alg) (s : Alg),
        (∀ 𝔞 : idealsPrimeTo (narrowRayModulus 𝔫),
          I.algDiamond 𝔞 s =
            (((Units.map φ'.toMonoidHom).comp ψ' (rayClassMk (narrowRayModulus 𝔫) 𝔞) : ℂˣ) : ℂ) • s) ∧
        I.algQExp s = QExpansion.map φ' q) :
    q ∈ formsOverChar P k 𝔫 (extRing E R) ψ' := by
  refine mem_formsOverChar_extRing_of_gaga E P hk 𝔫 hLat R ψ' q fun φ' ↦ ?_
  obtain ⟨Alg, _, _, I, s, hdia, hq⟩ := hspec φ'
  let G := routeCppGAGAPkg_of_componentInput hF I
  refine ⟨Alg, inferInstance, inferInstance, G, s, ?_, hq⟩
  rw [RouteCppGAGAPkg.charSubmodule, Submodule.mem_iInf]
  intro 𝔞
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  exact hdia 𝔞

end GAGASpecializationBridge

/-! ### 2. `G_dia`-Equivariant Cusp Unit Rescaling `cuspUnitMulEquiv` -/

section CuspUnitRescaling

variable {F : Type} [Field F] [NumberField F]

/-- Any `K1 𝔫`-, `BorelPlus`-, and `diamondCusp`-invariant unit function
`u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ` induces a `NarrowRayClassGroup 𝔫`-equivariant `R'`-linear
automorphism of `C_pkSpace p k 𝔫 R'` by pointwise multiplication. -/
def cuspUnitMulEquiv {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type*} [CommRing R']
    (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ)
    (hu_K1 : ∀ g w, w ∈ K1 𝔫 → u (g * w) = u g)
    (hu_borel : ∀ g b, b ∈ BorelPlus F → u (diagEmb b * g) = u g) :
    C_pkSpace p k 𝔫 R' ≃ₗ[R'] C_pkSpace p k 𝔫 R' where
  toFun φ :=
    ⟨fun g ↦ (u g : R') * φ.1 g,
      fun g hg ↦ by dsimp only; rw [φ.2.1 g hg, mul_zero],
      fun g w hw ↦ by dsimp only; rw [hu_K1 g w hw, φ.2.2.1 g w hw],
      fun g b hb ↦ by dsimp only; rw [hu_borel g b hb, φ.2.2.2 g b hb]; ring⟩
  invFun φ :=
    ⟨fun g ↦ ((u g)⁻¹ : R'ˣ) * φ.1 g,
      fun g hg ↦ by dsimp only; rw [φ.2.1 g hg, mul_zero],
      fun g w hw ↦ by dsimp only; rw [hu_K1 g w hw, φ.2.2.1 g w hw],
      fun g b hb ↦ by dsimp only; rw [hu_borel g b hb, φ.2.2.2 g b hb]; ring⟩
  left_inv φ := Subtype.ext <| funext fun g ↦ by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv φ := Subtype.ext <| funext fun g ↦ by
    dsimp only
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun g ↦ mul_add _ _ _
  map_smul' r φ := Subtype.ext <| funext fun g ↦ by
    change (u g : R') * (r * φ.1 g) = r * ((u g : R') * φ.1 g)
    ring

theorem cuspUnitMulEquiv_diamond {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type*} [CommRing R']
    (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ)
    (hu_K1 : ∀ g w, w ∈ K1 𝔫 → u (g * w) = u g)
    (hu_borel : ∀ g b, b ∈ BorelPlus F → u (diagEmb b * g) = u g)
    (hu_dia : ∀ (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) g,
      u (g * scalarGL (primeToIdele 𝔫 𝔞)) = u g)
    (g : NarrowRayClassGroup 𝔫) (φ : C_pkSpace p k 𝔫 R') :
    cuspUnitMulEquiv u hu_K1 hu_borel (diamondCuspAction p k 𝔫 R' g φ) =
      diamondCuspAction p k 𝔫 R' g (cuspUnitMulEquiv u hu_K1 hu_borel φ) := by
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
  apply Subtype.ext; funext x
  dsimp only [cuspUnitMulEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [diamondCuspAction_rayClassMk, diamondCuspAction_rayClassMk]
  change (u x : R') * φ.1 (x * scalarGL (primeToIdele 𝔫 𝔞)) =
    (u (x * scalarGL (primeToIdele 𝔫 𝔞)) : R') * φ.1 (x * scalarGL (primeToIdele 𝔫 𝔞))
  rw [hu_dia 𝔞 x]

theorem cuspUnitMulEquiv_pointwise {p : ℕ} {k : ℤ} {𝔫 : (Ideal (𝓞 F))⁰} {R' : Type*} [CommRing R']
    (u : GL (Fin 2) 𝔸ᶠ[𝓞 F, F] → R'ˣ)
    (hu_K1 : ∀ g w, w ∈ K1 𝔫 → u (g * w) = u g)
    (hu_borel : ∀ g b, b ∈ BorelPlus F → u (diagEmb b * g) = u g)
    (f : CuspPUnramFin p 𝔫 → R') (φ : C_pkSpace p k 𝔫 R') :
    cuspUnitMulEquiv u hu_K1 hu_borel (cuspPointwiseAct k f φ) =
      cuspPointwiseAct k f (cuspUnitMulEquiv u hu_K1 hu_borel φ) := by
  classical
  apply Subtype.ext; funext g
  change (u g : R') * (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨_, h⟩ * φ.1 g else 0) =
    if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then f ⟨_, h⟩ * ((u g : R') * φ.1 g) else 0
  split_ifs <;> ring

end CuspUnitRescaling

/-! ### 3. Boundary `A_bdry`-Module on `C_pkSpace` from `cuspPointwiseAct` -/

section BoundaryModuleFromCusps

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
/-- `IsAdmissibleWeight p k 𝔫 R'` holds for EVERY weight `k` whenever `hpos` holds (positive
norm for all units congruent to `1 mod pPartIdeal p 𝔫`). -/
theorem isAdmissibleWeight_of_norm_pos {p : ℕ} (k : ℕ) {𝔫 : (Ideal (𝓞 F))⁰}
    (R' : Type) [AddCommGroup R']
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 → 0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    IsAdmissibleWeight p k 𝔫 R' :=
  Or.inr (Or.inr hpos)

/-- Canonical `A_bdry`-module structure on `C_pkSpace p k 𝔫 R'` induced by
`σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R')` via `cuspPointwiseAct`. -/
@[instance_reducible]
def cuspBdryModule {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R' A_bdry : Type}
    [CommRing R'] [CommRing A_bdry] [Algebra R' A_bdry]
    (σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R')) :
    Module A_bdry (C_pkSpace p k 𝔫 R') :=
  Module.compHom _ ((cuspPointwiseAct k).comp σ_cusp).toRingHom

omit [NumberField.IsTotallyReal F] in
theorem cuspBdryModule_isScalarTower {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R' A_bdry : Type}
    [CommRing R'] [CommRing A_bdry] [Algebra R' A_bdry]
    (σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R')) :
    letI := cuspBdryModule k σ_cusp
    IsScalarTower R' A_bdry (C_pkSpace p k 𝔫 R') := by
  let := cuspBdryModule k σ_cusp
  exact IsScalarTower.of_algebraMap_smul fun c x ↦ by
    change ((cuspPointwiseAct k).comp σ_cusp) (algebraMap R' A_bdry c) x = c • x
    rw [AlgHom.commutes]
    rfl

theorem cuspBdryModule_finite {p : ℕ} (P : PolarizationData F) (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {R' A_bdry : Type} [CommRing R'] [IsNoetherianRing R'] [CommRing A_bdry] [Algebra R' A_bdry]
    (σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R')) :
    letI := cuspBdryModule k σ_cusp
    Module.Finite A_bdry (C_pkSpace p k 𝔫 R') := by
  let := cuspBdryModule k σ_cusp
  have := cuspBdryModule_isScalarTower k σ_cusp
  have : Module.Finite R' (C_pkSpace p k 𝔫 R') := moduleFinite_C_pkSpace P p k 𝔫 R'
  exact Module.Finite.of_restrictScalars_finite R' A_bdry _

/-- `A_bdry`-linear `NarrowRayClassGroup 𝔫`-action on `C_pkSpace p k 𝔫 R'` when `σ_cusp` is
`NarrowRayClassGroup 𝔫`-invariant on `CuspPUnramFin p 𝔫`. -/
def cuspBdryDiamondAction {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R' A_bdry : Type}
    [CommRing R'] [CommRing A_bdry] [Algebra R' A_bdry]
    (σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (hσ_dia : ∀ (a : A_bdry) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩) :
    letI := cuspBdryModule k σ_cusp
    NarrowRayClassGroup 𝔫 →* Module.End A_bdry (C_pkSpace p k 𝔫 R') :=
  letI := cuspBdryModule k σ_cusp
  { toFun := fun g ↦
      { toFun := diamondCuspAction p k 𝔫 R' g
        map_add' := map_add _
        map_smul' := fun a x ↦ (cuspPointwiseAct_diamond k (σ_cusp a) (hσ_dia a) g x).symm }
    map_one' := by ext x; simp
    map_mul' := fun g₁ g₂ ↦ by
      apply LinearMap.ext; intro x
      change diamondCuspAction p k 𝔫 R' (g₁ * g₂) x =
        diamondCuspAction p k 𝔫 R' g₁ (diamondCuspAction p k 𝔫 R' g₂ x)
      rw [map_mul]; rfl }

omit [NumberField.IsTotallyReal F] in
theorem cuspBdryDiamondAction_rayClassMk {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R' A_bdry : Type}
    [CommRing R'] [CommRing A_bdry] [Algebra R' A_bdry]
    (σ_cusp : A_bdry →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (hσ_dia : ∀ (a : A_bdry) (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫))
      (g : GL (Fin 2) 𝔸ᶠ[𝓞 F, F]) (hg : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫)
      (hg' : mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)) ∈ CuspPUnram p 𝔫),
      σ_cusp a ⟨mkAdelicCusp 𝔫 (g * scalarGL (primeToIdele 𝔫 𝔞)), hg'⟩ =
        σ_cusp a ⟨mkAdelicCusp 𝔫 g, hg⟩)
    (𝔞 : idealsPrimeTo (narrowRayModulus 𝔫)) (x : C_pkSpace p k 𝔫 R') :
    (cuspBdryDiamondAction k σ_cusp hσ_dia (rayClassMk (narrowRayModulus 𝔫) 𝔞) x).1 =
      diamondCusp 𝔫 𝔞 R' x.1 :=
  diamondCuspAction_rayClassMk 𝔞 x

end BoundaryModuleFromCusps

end Lib.HilbertModularForms.Silliman.ConstTerm
