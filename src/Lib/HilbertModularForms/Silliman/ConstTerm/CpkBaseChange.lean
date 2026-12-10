module

public import Lib.HilbertModularForms.Silliman.ConstTerm.AnalyticAndCuspBridge
public import Lib.HilbertModularForms.Silliman.ConstTerm.ClosedBoundary
public import Lib.HilbertModularForms.Silliman.ConstTerm.HodgeSheafO
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.SplitIfs

/-!
# Flat Base Change of `C_pkSpace` Boundary Modules

Establishes the `A_{R'}`-linear, `NarrowRayClassGroup 𝔫`-equivariant base-change isomorphism
`(ModuleCat.extendScalars includeLeft).obj (C_pkSpace p k 𝔫 O) ≅ C_pkSpace p k 𝔫 R'`
along `O →+* R'` under the odd-weight positive-unit-norm condition `hpos`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  NumberField TauCeti TauCeti.GlobalNumberFields
open Lib.BrumerStark Lib.HilbertModularForms Lib.HilbertModularForms.Geometry.Engine
  Lib.HilbertModularForms.Silliman Lib.HilbertModularForms.Silliman.IntegralConstTerm
open scoped nonZeroDivisors NumberField TensorProduct

namespace Lib.HilbertModularForms.Silliman.ConstTerm

attribute [local instance] instAlgebra_R'_bdryExtRing

section CpkBaseChange

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

omit [NumberField.IsTotallyReal F] in
theorem map_borelSign {k : ℤ} {O R' : Type*} [Ring O] [Ring R'] (f : O →+* R')
    (b : GL (Fin 2) F) : f (borelSign k O b) = borelSign k R' b := by
  unfold borelSign
  split_ifs <;> simp

/-- Functorial pushforward `C_pkSpace p k 𝔫 O →+ C_pkSpace p k 𝔫 R'` along `f : O →+* R'`. -/
def C_pkSpace_mapRingHom {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {O R' : Type*} [CommRing O]
    [CommRing R'] (f : O →+* R') : C_pkSpace p k 𝔫 O →+ C_pkSpace p k 𝔫 R' where
  toFun φ :=
    ⟨fun g ↦ f (φ.1 g),
      fun g hg ↦ by dsimp only; rw [φ.2.1 g hg, map_zero],
      fun g u hu ↦ by dsimp only; rw [φ.2.2.1 g u hu],
      fun g b hb ↦ by dsimp only; rw [φ.2.2.2 g b hb, map_mul, map_borelSign]⟩
  map_zero' := Subtype.ext <| funext fun _ ↦ map_zero f
  map_add' φ₁ φ₂ := Subtype.ext <| funext fun g ↦ map_add f (φ₁.1 g) (φ₂.1 g)

omit [NumberField.IsTotallyReal F] in
theorem C_pkSpace_mapRingHom_diamond {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {O R' : Type*}
    [CommRing O] [CommRing R'] (f : O →+* R') (g : NarrowRayClassGroup 𝔫)
    (φ : C_pkSpace p k 𝔫 O) :
    C_pkSpace_mapRingHom k f (diamondCuspAction p k 𝔫 O g φ) =
      diamondCuspAction p k 𝔫 R' g (C_pkSpace_mapRingHom k f φ) := by
  obtain ⟨𝔞, rfl⟩ := rayClassMk_surjective (narrowRayModulus 𝔫) g
  apply Subtype.ext; funext x
  dsimp only [C_pkSpace_mapRingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [diamondCuspAction_rayClassMk, diamondCuspAction_rayClassMk]
  rfl

omit [NumberField.IsTotallyReal F] in
theorem C_pkSpace_mapRingHom_smul_bdry {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (a : CB.A_O) (φ : C_pkSpace p k 𝔫 O) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    C_pkSpace_mapRingHom k (algebraMap O R') (a • φ) =
      (a ⊗ₜ[O] (1 : R') : bdryExtRing O CB.A_O R') • C_pkSpace_mapRingHom k (algebraMap O R') φ := by
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  apply Subtype.ext; funext g
  classical
  dsimp only [C_pkSpace_mapRingHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  change algebraMap O R' (if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
      CB.σ_O a ⟨mkAdelicCusp 𝔫 g, h⟩ * φ.1 g else 0) =
    if h : mkAdelicCusp 𝔫 g ∈ CuspPUnram p 𝔫 then
      CB.σ_cusp R' (a ⊗ₜ[O] (1 : R')) ⟨mkAdelicCusp 𝔫 g, h⟩ * algebraMap O R' (φ.1 g) else 0
  split_ifs with hg
  · rw [map_mul, CB.σ_cusp_tmul R' a 1 ⟨mkAdelicCusp 𝔫 g, hg⟩, mul_one]
  · exact map_zero _

/-- Helper `A_O`-linear map `C_pkSpace p k 𝔫 O ⟶ restrictScalars (C_pkSpace p k 𝔫 R')`. -/
def baseChangeC_pkAdjHom {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O) ⟶
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))).obj
        (ModuleCat.of (bdryExtRing O CB.A_O R') (C_pkSpace p k 𝔫 R')) :=
  letI := cuspBdryModule k CB.σ_O
  letI := cuspBdryModule k (CB.σ_cusp R')
  let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
    Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
  let X : ModuleCat CB.A_O := ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)
  let Y : ModuleCat CB.A_O := (ModuleCat.restrictScalars inc).obj
    (ModuleCat.of (bdryExtRing O CB.A_O R') (C_pkSpace p k 𝔫 R'))
  let f : X →ₗ[CB.A_O] Y :=
    { toFun := fun φ ↦ C_pkSpace_mapRingHom k (algebraMap O R') φ
      map_add' := fun φ₁ φ₂ ↦ map_add (C_pkSpace_mapRingHom k (algebraMap O R')) φ₁ φ₂
      map_smul' := fun a φ ↦ C_pkSpace_mapRingHom_smul_bdry k CB a φ }
  ModuleCat.ofHom (X := X) (Y := Y) f

/-- Canonical `A_{R'}`-linear morphism `(extendScalars includeLeft).obj (C_pkSpace ... O) ⟶
C_pkSpace ... R'`. -/
def baseChangeC_pkHom {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    (ModuleCat.extendScalars
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))).obj
      (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)) ⟶
      ModuleCat.of (bdryExtRing O CB.A_O R') (C_pkSpace p k 𝔫 R') :=
  letI := cuspBdryModule k CB.σ_O
  letI := cuspBdryModule k (CB.σ_cusp R')
  let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
    Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
  ((ModuleCat.extendRestrictScalarsAdj inc).homEquiv _ _).symm (baseChangeC_pkAdjHom k CB)

omit [NumberField.IsTotallyReal F] in
theorem baseChangeC_pkHom_unit {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (φ : C_pkSpace p k 𝔫 O) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
      Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
    (baseChangeC_pkHom (R' := R') k CB).hom
        (((ModuleCat.extendRestrictScalarsAdj inc).unit.app
          (ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O))).hom φ) =
      C_pkSpace_mapRingHom k (algebraMap O R') φ := by
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
    Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
  have h1 : (ModuleCat.extendRestrictScalarsAdj inc).homEquiv _ _
      (baseChangeC_pkHom (R' := R') k CB) = baseChangeC_pkAdjHom (R' := R') k CB :=
    Equiv.apply_symm_apply _ _
  exact congrArg (fun g ↦ g.hom φ) h1

omit [NumberField.IsTotallyReal F] in
theorem baseChangeC_pkHom_diamond {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰}
    {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R'] {Y_O : Scheme.{0}}
    {s_O : Y_O ⟶ Spec (.of O)} {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec) (g : NarrowRayClassGroup 𝔫) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    (ModuleCat.extendScalars
        (Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R'))).map
        (ModuleCat.ofHom (cuspBdryDiamondAction k CB.σ_O CB.hσ_O_dia g)) ≫
      baseChangeC_pkHom k CB =
    baseChangeC_pkHom k CB ≫
      ModuleCat.ofHom (cuspBdryDiamondAction k (CB.σ_cusp R') (CB.hσ_cusp_dia R') g) := by
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
    Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
  apply ((ModuleCat.extendRestrictScalarsAdj inc).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  have hinv : (ModuleCat.extendRestrictScalarsAdj inc).homEquiv _ _ (baseChangeC_pkHom k CB) =
      baseChangeC_pkAdjHom k CB := Equiv.apply_symm_apply _ _
  rw [hinv]
  exact ModuleCat.hom_ext <| LinearMap.ext fun φ ↦
    C_pkSpace_mapRingHom_diamond k (algebraMap O R') g φ

omit [NumberField.IsTotallyReal F] in
/-- Evaluation of the `cuspBdryModule` action at the `Quotient.out` representative of a cusp. -/
theorem cuspBdryModule_smul_out {p : ℕ} (k : ℤ) {𝔫 : (Ideal (𝓞 F))⁰} {R' A : Type}
    [CommRing R'] [CommRing A] [Algebra R' A] (σ : A →ₐ[R'] (CuspPUnramFin p 𝔫 → R'))
    (a : A) (φ : C_pkSpace p k 𝔫 R') (c : CuspPUnramFin p 𝔫) :
    letI := cuspBdryModule k σ
    (a • φ).1 c.1.out = σ a c * φ.1 c.1.out := by
  let _ := cuspBdryModule k σ
  classical
  have hq : mkAdelicCusp 𝔫 c.1.out = c.1 := Quotient.out_eq c.1
  have hmem : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 := by rw [hq]; exact c.2
  change (if h : mkAdelicCusp 𝔫 c.1.out ∈ CuspPUnram p 𝔫 then
      σ a ⟨mkAdelicCusp 𝔫 c.1.out, h⟩ * φ.1 c.1.out else 0) = _
  simp only [hmem, ↓reduceDIte]
  rw [show (⟨mkAdelicCusp 𝔫 c.1.out, hmem⟩ : CuspPUnramFin p 𝔫) = c from Subtype.ext hq]

/-- Under `hpos` (admissible odd weight), `baseChangeC_pkHom` is an isomorphism in `ModuleCat`. -/
theorem isIso_baseChangeC_pkHom {p : ℕ} (P : PolarizationData F) {k : ℤ} (hk : ¬ Even k)
    {𝔫 : (Ideal (𝓞 F))⁰} {O R' : Type} [CommRing O] [CommRing R'] [Algebra O R']
    {Y_O : Scheme.{0}} {s_O : Y_O ⟶ Spec (.of O)}
    {sec : CuspPUnramFin p 𝔫 → (Spec (.of O) ⟶ Y_O)}
    (CB : S7ClosedBoundaryO O s_O p 𝔫 sec)
    (hpos : ∀ u : (𝓞 F)ˣ, (u : 𝓞 F) - 1 ∈ (pPartIdeal p 𝔫).1 →
      0 < Algebra.norm ℚ ((u : 𝓞 F) : F)) :
    letI := cuspBdryModule k CB.σ_O
    letI := cuspBdryModule k (CB.σ_cusp R')
    IsIso (baseChangeC_pkHom (R' := R') k CB) := by
  classical
  let _ := cuspBdryModule k CB.σ_O
  let _ := cuspBdryModule k (CB.σ_cusp R')
  let _ : Finite (CuspPUnramFin p 𝔫) := finite_cuspPUnramFin P p 𝔫
  let _ : Fintype (CuspPUnramFin p 𝔫) := Fintype.ofFinite _
  have := cuspBdryModule_isScalarTower k CB.σ_O
  let inc : CB.A_O →+* bdryExtRing O CB.A_O R' :=
    Algebra.TensorProduct.includeLeftRingHom (R := O) (A := CB.A_O) (B := R')
  have hk1 : Even (k - (1 : ℕ)) := by
    obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hk
    exact ⟨m, by omega⟩
  let eO := C_pkSpace_equiv_cuspPUnram_pi (R := O) (hadm := Or.inr (Or.inr hpos)) hk1
  let eR := C_pkSpace_equiv_cuspPUnram_pi (R := R') (hadm := Or.inr (Or.inr hpos)) hk1
  let b (c : CuspPUnramFin p 𝔫) : C_pkSpace p k 𝔫 O :=
    eO.symm (Pi.single (M := fun _ : CuspPUnramFin p 𝔫 ↦ O) c (1 : O))
  have heO_b (c : CuspPUnramFin p 𝔫) :
      eO (b c) = Pi.single (M := fun _ : CuspPUnramFin p 𝔫 ↦ O) c (1 : O) :=
    eO.apply_symm_apply _
  have heO_smul (a : CB.A_O) (φ : C_pkSpace p k 𝔫 O) (c : CuspPUnramFin p 𝔫) :
      eO (a • φ) c = CB.σ_O a c * eO φ c := cuspBdryModule_smul_out k CB.σ_O a φ c
  have heR_smul (s : bdryExtRing O CB.A_O R') (ψ : C_pkSpace p k 𝔫 R')
      (c : CuspPUnramFin p 𝔫) : eR (s • ψ) c = CB.σ_cusp R' s c * eR ψ c :=
    cuspBdryModule_smul_out k (CB.σ_cusp R') s ψ c
  have heR_map (φ : C_pkSpace p k 𝔫 O) (c : CuspPUnramFin p 𝔫) :
      eR (C_pkSpace_mapRingHom k (algebraMap O R') φ) c = algebraMap O R' (eO φ c) := rfl
  have hb_smul (a : CB.A_O) (c : CuspPUnramFin p 𝔫) : a • b c = CB.σ_O a c • b c := by
    apply eO.injective; funext c'
    rw [heO_smul, map_smul, heO_b, Pi.smul_apply, smul_eq_mul]
    by_cases hcc' : c' = c
    · rw [hcc']
    · rw [Pi.single_eq_of_ne hcc', mul_zero, mul_zero]
  have hspan (φ : C_pkSpace p k 𝔫 O) : φ = ∑ c : CuspPUnramFin p 𝔫, eO φ c • b c := by
    apply eO.injective; funext c'
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, heO_b, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c']
    · rw [Pi.single_eq_same, mul_one]
    · intro c _ hne; rw [Pi.single_eq_of_ne hne.symm, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c') h
  let MO : ModuleCat CB.A_O := ModuleCat.of CB.A_O (C_pkSpace p k 𝔫 O)
  let MR : ModuleCat (bdryExtRing O CB.A_O R') := ModuleCat.of _ (C_pkSpace p k 𝔫 R')
  let T : ModuleCat (bdryExtRing O CB.A_O R') := (ModuleCat.extendScalars inc).obj MO
  let f : T ⟶ MR := baseChangeC_pkHom (R' := R') k CB
  -- Hide the `restrictScalars` carrier of the adjunction unit behind an opaque additive map.
  obtain ⟨u, hu_smul, hu_f, hu_ext⟩ : ∃ u : C_pkSpace p k 𝔫 O →+ T,
      (∀ (a : CB.A_O) (φ : C_pkSpace p k 𝔫 O), u (a • φ) = inc a • u φ) ∧
      (∀ φ : C_pkSpace p k 𝔫 O, f.hom (u φ) = C_pkSpace_mapRingHom k (algebraMap O R') φ) ∧
      (∀ α β : T ⟶ T, (∀ φ, α.hom (u φ) = β.hom (u φ)) → α = β) :=
    ⟨((ModuleCat.extendRestrictScalarsAdj inc).unit.app MO).hom.toAddMonoidHom,
      fun a φ ↦ ((ModuleCat.extendRestrictScalarsAdj inc).unit.app MO).hom.map_smul a φ,
      fun φ ↦ baseChangeC_pkHom_unit k CB φ,
      fun α β h ↦ ModuleCat.ExtendScalars.hom_ext h⟩
  have hu_O (o : O) (φ : C_pkSpace p k 𝔫 O) : u (o • φ) =
      ((1 : CB.A_O) ⊗ₜ[O] algebraMap O R' o : bdryExtRing O CB.A_O R') • u φ := by
    rw [← algebraMap_smul CB.A_O o φ, hu_smul]
    congr 1
    change algebraMap O CB.A_O o ⊗ₜ[O] (1 : R') = (1 : CB.A_O) ⊗ₜ[O] algebraMap O R' o
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  have hS_b (s : bdryExtRing O CB.A_O R') (c : CuspPUnramFin p 𝔫) : s • u (b c) =
      ((1 : CB.A_O) ⊗ₜ[O] CB.σ_cusp R' s c : bdryExtRing O CB.A_O R') • u (b c) := by
    induction s using TensorProduct.inductionOn with
    | tmul a₀ r' =>
      have hσ : CB.σ_cusp R' (a₀ ⊗ₜ[O] r') c = algebraMap O R' (CB.σ_O a₀ c) * r' :=
        CB.σ_cusp_tmul R' a₀ r' c
      have h1 : (a₀ ⊗ₜ[O] r' : bdryExtRing O CB.A_O R') = ((1 : CB.A_O) ⊗ₜ[O] r') * inc a₀ := by
        change a₀ ⊗ₜ[O] r' = ((1 : CB.A_O) ⊗ₜ[O] r') * (a₀ ⊗ₜ[O] (1 : R'))
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [hσ, h1, mul_smul, ← hu_smul, hb_smul, hu_O, smul_smul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_comm]
    | add x y hx hy =>
      rw [add_smul, hx, hy, map_add, Pi.add_apply, TensorProduct.tmul_add, add_smul]
  let inv0 (ψ : C_pkSpace p k 𝔫 R') : T := ∑ c : CuspPUnramFin p 𝔫,
    ((1 : CB.A_O) ⊗ₜ[O] eR ψ c : bdryExtRing O CB.A_O R') • u (b c)
  have hinv_add (ψ₁ ψ₂ : C_pkSpace p k 𝔫 R') : inv0 (ψ₁ + ψ₂) = inv0 ψ₁ + inv0 ψ₂ := by
    simp only [inv0, map_add, Pi.add_apply, TensorProduct.tmul_add, add_smul,
      Finset.sum_add_distrib]
  have hinv_smul (s : bdryExtRing O CB.A_O R') (ψ : C_pkSpace p k 𝔫 R') :
      inv0 (s • ψ) = s • inv0 ψ := by
    simp only [inv0]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [heR_smul, smul_comm s, hS_b s, smul_smul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_comm]
  let invHom : MR ⟶ T := ModuleCat.ofHom (X := C_pkSpace p k 𝔫 R') (Y := T)
    { toFun := inv0, map_add' := hinv_add, map_smul' := hinv_smul }
  refine ⟨invHom, hu_ext _ _ fun φ ↦ ?_, ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦ ?_⟩
  · change inv0 (f.hom (u φ)) = u φ
    rw [hu_f]
    conv_rhs => rw [hspan φ]
    simp only [inv0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [hu_O, heR_map]
  · change f.hom (inv0 ψ) = ψ
    apply eR.injective; funext c'
    simp only [inv0, map_sum, map_smul, hu_f, Finset.sum_apply, heR_smul, heR_map, heO_b,
      S7ClosedBoundaryO.σ_cusp_tmul, map_one, Pi.one_apply, one_mul]
    rw [Finset.sum_eq_single c']
    · rw [Pi.single_eq_same, map_one, mul_one]
    · intro c _ hne; rw [Pi.single_eq_of_ne hne.symm, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ c') h

end CpkBaseChange

end Lib.HilbertModularForms.Silliman.ConstTerm
