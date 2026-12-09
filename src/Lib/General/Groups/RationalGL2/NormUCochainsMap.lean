module

public import Lib.General.Groups.RationalGL2.NormalizedUnipotentComplex
import Mathlib.Tactic.Lemma

/-!
# Functoriality of the normalized unipotent complex `C̄•(U, M)^T`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

/-- Functoriality of `normUCochains` on `B`-module morphisms `f : M ⟶ N`. -/
noncomputable def normUCochainsMap {M N : BMod R} (f : M ⟶ N) :
    (n : ℕ) → normUCochains R M n →ₗ[R] normUCochains R N n
  | 0 => f.toLinearMap
  | n + 1 => TensorProduct.map (normUCochainsMap f n) LinearMap.id

noncomputable def normUCochainsMapTHom {M N : BMod R} (f : M ⟶ N) :
    (n : ℕ) →
      letI := normUCochainsTComodule R M n
      letI := normUCochainsTComodule R N n
      TauCeti.Comodule.Hom R (OT R) (normUCochains R M n) (normUCochains R N n)
  | 0 => (resT R).map f
  | n + 1 =>
    letI := normUCochainsTComodule R M n
    letI := normUCochainsTComodule R N n
    letI := ouPosTComodule R
    TauCeti.Comodule.Hom.tensorMap (normUCochainsMapTHom f n)
      (TauCeti.Comodule.Hom.id R (OT R) (ouPos R))

lemma normUCochainsMapTHom_toLinearMap {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    letI := normUCochainsTComodule R M n
    letI := normUCochainsTComodule R N n
    (normUCochainsMapTHom R f n).toLinearMap = normUCochainsMap R f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := normUCochainsTComodule R M n
    let _ := normUCochainsTComodule R N n
    let _ := ouPosTComodule R
    change TensorProduct.map (normUCochainsMapTHom R f n).toLinearMap LinearMap.id =
      TensorProduct.map (normUCochainsMap R f n) LinearMap.id
    rw [ih]

/-- `normUCochainsMap` preserves `T`-invariants. -/
theorem normUCochainsMap_mapsTo_tFixed {M N : BMod R} (f : M ⟶ N) (n : ℕ)
    (x : normUCochainsTInv R M n) :
    letI := normUCochainsTComodule R N n
    normUCochainsMap R f n x.1 ∈
      TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R N n) := by
  let _ := normUCochainsTComodule R M n
  let _ := normUCochainsTComodule R N n
  rw [← normUCochainsMapTHom_toLinearMap R f n]
  exact (normUCochainsMapTHom R f n).mem_fixedSubcomodule x.2

lemma normUCochainsIncl_comp_map {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    normUCochainsIncl R N n ∘ₗ normUCochainsMap R f n =
      TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n ∘ₗ normUCochainsIncl R M n := by
  induction n with
  | zero =>
    ext x
    exact (TauCeti.Comodule.Cohomology.cochainsMap_zero_apply ((resU R).map f) x).symm
  | succ n ih =>
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, normUCochainsMap, normUCochainsIncl, TensorProduct.map_tmul,
      LinearMap.id_apply, TauCeti.Comodule.Cohomology.cochainsMap_succ, LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[R] ouPosIncl R y) (LinearMap.congr_fun ih x)

private lemma normUCochainsMap_comp_proj {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    normUCochainsMap R f n ∘ₗ normUCochainsProj R M n =
      normUCochainsProj R N n ∘ₗ TauCeti.Comodule.Cohomology.cochainsMap ((resU R).map f) n := by
  induction n with
  | zero =>
    ext x
    exact (TauCeti.Comodule.Cohomology.cochainsMap_zero_apply ((resU R).map f) x).symm
  | succ n ih =>
    refine TensorProduct.ext' fun x y ↦ ?_
    simp only [LinearMap.comp_apply, normUCochainsProj, normUCochainsMap, TensorProduct.map_tmul,
      LinearMap.id_apply, TauCeti.Comodule.Cohomology.cochainsMap_succ, LinearMap.rTensor_tmul]
    exact congrArg (· ⊗ₜ[R] ouPosProj R y) (LinearMap.congr_fun ih x)

/-- `normUCochainsMap` commutes with `normUD`. -/
theorem normUCochainsMap_comm {M N : BMod R} (f : M ⟶ N) (n : ℕ) :
    normUD R N n ∘ₗ normUCochainsMap R f n = normUCochainsMap R f (n + 1) ∘ₗ normUD R M n := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 := LinearMap.congr_fun (normUCochainsIncl_comp_map R f n) x
  have h2 := LinearMap.congr_fun
    (TauCeti.Comodule.Cohomology.d_comp_cochainsMap ((resU R).map f) n) (normUCochainsIncl R M n x)
  have h3 := LinearMap.congr_fun (normUCochainsMap_comp_proj R f (n + 1))
    (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n (normUCochainsIncl R M n x))
  simp only [LinearMap.comp_apply] at h1 h2 h3
  simp only [LinearMap.comp_apply, normUD, h1, h2, ← h3]

/-- Cochain map `C̄•(U, M)^T ⟶ C̄•(U, N)^T` induced by `f : M ⟶ N`. -/
noncomputable def normUCochainComplexTInvMap {M N : BMod R} (f : M ⟶ N) :
    normUCochainComplexTInv R M ⟶ normUCochainComplexTInv R N :=
  CochainComplex.ofHom
    (fun n ↦
      letI := normUCochainsTComodule R M n
      letI := normUCochainsTComodule R N n
      ModuleCat.ofHom
        (LinearMap.codRestrict
          (TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R N n)).toSubmodule
          (normUCochainsMap R f n ∘ₗ
            (TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M n)).toSubmodule.subtype)
          fun x ↦ normUCochainsMap_mapsTo_tFixed R f n x))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      simp only [normUCochainComplexTInv, CochainComplex.of_d, ModuleCat.hom_comp,
        ModuleCat.hom_ofHom]
      apply Subtype.ext
      exact LinearMap.congr_fun (normUCochainsMap_comm R f n) x.1)

end RationalGL2
