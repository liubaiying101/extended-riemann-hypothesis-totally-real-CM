module

public import Lib.General.Groups.RationalGL2.CochainsBaseChange
public import Lib.General.Groups.RationalGL2.UnipotentPositive
import Mathlib.Tactic.Lemma

/-!
# Normalized unipotent bar complex `C̄•(U, M)^T` and chain maps from `C•(B, M)`

This module constructs the normalized unipotent cochain complex `C̄•(U, M)` (using `ouPos R` from
`UnipotentPositive`), equips both `C•(U, M)` and `C̄•(U, M)` with the conjugation `T`-comodule
structure, takes `T`-invariants, and defines the chain maps:

`C•(B, M) —(borelToUCochainComplexMap)→ C•(U, M)^T ←(normUToUCochainComplexMap)— C̄•(U, M)^T`.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

section NormalizedComplex

/-- Normalized unipotent cochains `C̄ⁿ(U, M) = M ⊗ (ouPos R)^{⊗n}`. -/
noncomputable abbrev normUCochains (M : BMod R) : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R M
  | n + 1 => ModuleCat.of R (normUCochains M n ⊗[R] ouPos R)

/-- Degreewise inclusion `C̄ⁿ(U, M) →ₗ[R] Cⁿ(U, M)`. -/
noncomputable def normUCochainsIncl (M : BMod R) :
    (n : ℕ) → normUCochains R M n →ₗ[R]
      TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n
  | 0 => { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | n + 1 => TensorProduct.map (normUCochainsIncl M n) (ouPosIncl R)

/-- Degreewise projection `Cⁿ(U, M) →ₗ[R] C̄ⁿ(U, M)`. -/
noncomputable def normUCochainsProj (M : BMod R) :
    (n : ℕ) → TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n →ₗ[R]
      normUCochains R M n
  | 0 => { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  | n + 1 => TensorProduct.map (normUCochainsProj M n) (ouPosProj R)

/-- `normUCochainsProj` is a left inverse to `normUCochainsIncl`. -/
theorem normUCochainsProj_comp_incl (M : BMod R) (n : ℕ) :
    normUCochainsProj R M n ∘ₗ normUCochainsIncl R M n = LinearMap.id := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change TensorProduct.map (normUCochainsProj R M n) (ouPosProj R) ∘ₗ
        TensorProduct.map (normUCochainsIncl R M n) (ouPosIncl R) = LinearMap.id
    rw [← TensorProduct.map_comp, ih, ouPosProj_comp_incl, TensorProduct.map_id]

/-- Induced differential `d̄ⁿ : C̄ⁿ(U, M) →ₗ[R] C̄ⁿ⁺¹(U, M)`. -/
noncomputable def normUD (M : BMod R) (n : ℕ) :
    normUCochains R M n →ₗ[R] normUCochains R M (n + 1) :=
  normUCochainsProj R M (n + 1) ∘ₗ
    TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n ∘ₗ
    normUCochainsIncl R M n

/-- Conjugation `O(T)`-comodule structure on `C̄ⁿ(U, M)`. -/
@[instance_reducible]
noncomputable def normUCochainsTComodule (M : BMod R) :
    (n : ℕ) → TauCeti.Comodule R (OT R) (normUCochains R M n)
  | 0 => ((resT R).obj M).instComodule
  | n + 1 =>
    letI := normUCochainsTComodule M n
    letI := ouPosTComodule R
    TauCeti.Comodule.tensor R (OT R) (normUCochains R M n) (ouPos R)

/-- Conjugation `O(T)`-comodule structure on `Cⁿ(U, M)`. -/
@[instance_reducible]
noncomputable def uCochainsTComodule (M : BMod R) :
    (n : ℕ) → TauCeti.Comodule R (OT R)
      (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)
  | 0 => ((resT R).obj M).instComodule
  | n + 1 =>
    letI := uCochainsTComodule M n
    letI := ouConjComodule R
    TauCeti.Comodule.tensor R (OT R)
      (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) (OU R)

/-- `T`-invariant normalized unipotent cochains `C̄ⁿ(U, M)^T`. -/
noncomputable abbrev normUCochainsTInv (M : BMod R) (n : ℕ) : ModuleCat.{u} R :=
  letI := normUCochainsTComodule R M n
  ModuleCat.of R (TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M n)).toSubmodule

/-- `T`-invariant full unipotent cochains `Cⁿ(U, M)^T`. -/
noncomputable abbrev uCochainsTInv (M : BMod R) (n : ℕ) : ModuleCat.{u} R :=
  letI := uCochainsTComodule R M n
  ModuleCat.of R
    (TauCeti.Comodule.fixedSubcomodule R (OT R)
      (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)).toSubmodule

private lemma counit_ouPosIncl : Coalgebra.counit (R := R) ∘ₗ ouPosIncl R = 0 := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, ouPosIncl, Finsupp.lsingle_apply, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply, one_smul]
  rw [ouBasis_apply, ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_uGen, zero_pow (Nat.succ_ne_zero k)]

private lemma ouPosIncl_comp_ouPosProj :
    ouPosIncl R ∘ₗ ouPosProj R = LinearMap.id - (LinearMap.id (R := R)).smulRight (1 : OU R) ∘ₗ Coalgebra.counit (R := R) := by
  refine (ouBasis R).ext fun k ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply]
  rw [ouPosProj, Module.Basis.constr_basis]
  cases k with
  | zero => have h0 : ouBasis R 0 = 1 := (by rw [ouBasis_apply, pow_zero]); simp [h0]
  | succ k => have hc : Coalgebra.counit (R := R) (ouBasis R (k + 1)) = 0 := by
                rw [ouBasis_apply, ← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_uGen, zero_pow (Nat.succ_ne_zero k)]
              simp [ouPosIncl, hc]

private lemma counitOne_lTensor_eq (X : Type u) [AddCommGroup X] [Module R X] :
    ((LinearMap.id (R := R)).smulRight (1 : OU R) ∘ₗ Coalgebra.counit (R := R)).lTensor X =
      ((TensorProduct.mk R X (OU R)).flip 1) ∘ₗ (TensorProduct.rid R X).toLinearMap ∘ₗ (Coalgebra.counit (R := R) (A := OU R)).lTensor X :=
  TensorProduct.ext' fun x a ↦ by simp [TensorProduct.smul_tmul']

private lemma rTensor_counitOne_comul (h : OU R) :
    TensorProduct.map LinearMap.id ((LinearMap.id (R := R)).smulRight (1 : OU R) ∘ₗ Coalgebra.counit (R := R)) (Coalgebra.comul (R := R) h) = h ⊗ₜ[R] (1 : OU R) := by
  rw [← LinearMap.lTensor_def, ← LinearMap.comp_apply, counitOne_lTensor_eq]; simp [Coalgebra.lTensor_counit_comul]

private lemma incl_comp_proj_succ (M : BMod R) (n : ℕ) :
    normUCochainsIncl R M (n + 1) ∘ₗ normUCochainsProj R M (n + 1) = TensorProduct.map (normUCochainsIncl R M n ∘ₗ normUCochainsProj R M n) (ouPosIncl R ∘ₗ ouPosProj R) := by
  change TensorProduct.map (normUCochainsIncl R M n) (ouPosIncl R) ∘ₗ TensorProduct.map (normUCochainsProj R M n) (ouPosProj R) = _; rw [← TensorProduct.map_comp]

private lemma incl_proj_d_incl (M : BMod R) (n : ℕ) (x : normUCochains R M n) :
    normUCochainsIncl R M (n + 1) (normUCochainsProj R M (n + 1) (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n (normUCochainsIncl R M n x))) =
      TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n (normUCochainsIncl R M n x) := by
  let π := ouPosIncl R ∘ₗ ouPosProj R; let c1 : OU R →ₗ[R] OU R := (LinearMap.id (R := R)).smulRight (1 : OU R) ∘ₗ Coalgebra.counit (R := R)
  have hπ : π = LinearMap.id - c1 := ouPosIncl_comp_ouPosProj R
  have hπ1 : π (1 : OU R) = 0 := by simp [hπ, c1]
  induction n with
  | zero =>
    let m : (resU R).obj M := normUCochainsIncl R M 0 x
    have h0 : normUCochainsIncl R M 0 ∘ₗ normUCochainsProj R M 0 = LinearMap.id := LinearMap.ext fun _ ↦ rfl
    rw [← LinearMap.comp_apply, incl_comp_proj_succ, h0]
    change (TensorProduct.map LinearMap.id π) (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) 0 m) = _
    rw [TauCeti.Comodule.Cohomology.d_zero_apply, ← LinearMap.lTensor_def, hπ]
    simp only [LinearMap.lTensor_sub, LinearMap.lTensor_id, LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearMap.smulRight_apply, Bialgebra.counit_one, one_smul, c1]
    rw [counitOne_lTensor_eq R ((resU R).obj M)]; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [TauCeti.Comodule.lTensor_counit_coact]; erw [TensorProduct.rid_tmul, one_smul,
      LinearMap.flip_apply, TensorProduct.mk_apply]; simp only [sub_self, sub_zero]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul x v =>
      let y := normUCochainsIncl R M n x; let h := ouPosIncl R v; let P := normUCochainsIncl R M (n + 1) ∘ₗ normUCochainsProj R M (n + 1)
      have hy : (normUCochainsIncl R M n ∘ₗ normUCochainsProj R M n) y = y := by change (normUCochainsIncl R M n ∘ₗ (normUCochainsProj R M n ∘ₗ normUCochainsIncl R M n)) x = _; rw [normUCochainsProj_comp_incl, LinearMap.comp_id]
      have hc : Coalgebra.counit (R := R) h = 0 := LinearMap.congr_fun (counit_ouPosIncl R) v
      have hπh : π h = h := by change (ouPosIncl R ∘ₗ (ouPosProj R ∘ₗ ouPosIncl R)) v = _; rw [ouPosProj_comp_incl, LinearMap.comp_id]
      rw [← LinearMap.comp_apply, incl_comp_proj_succ]
      change (TensorProduct.map P π) (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) (y ⊗ₜ[R] h)) = _
      rw [TauCeti.Comodule.Cohomology.d_succ_tmul, map_add, map_smul, TensorProduct.map_tmul, LinearMap.comp_apply, ih x, hπh, map_sub, map_sub]
      have h1 : (TensorProduct.map P π) ((y ⊗ₜ[R] (1 : OU R)) ⊗ₜ[R] h) = 0 := by rw [TensorProduct.map_tmul, show P = _ from incl_comp_proj_succ R M n, TensorProduct.map_tmul, hπ1, TensorProduct.tmul_zero, TensorProduct.zero_tmul]
      have h2 : (TensorProduct.map P π) ((y ⊗ₜ[R] h) ⊗ₜ[R] (1 : OU R)) = 0 := by rw [TensorProduct.map_tmul, hπ1, TensorProduct.tmul_zero]
      have hassoc : ∀ t : OU R ⊗[R] OU R, (TensorProduct.map P π) ((TensorProduct.assoc R _ (OU R) (OU R)).symm (y ⊗ₜ[R] t)) = (TensorProduct.assoc R _ (OU R) (OU R)).symm (y ⊗ₜ[R] TensorProduct.map π π t) := fun t ↦ by
        induction t using TensorProduct.inductionOn with
        | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
        | tmul a b => rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, show P = _ from incl_comp_proj_succ R M n, TensorProduct.map_tmul, hy]; rfl
      have hsub : TensorProduct.map π π = TensorProduct.map LinearMap.id LinearMap.id - TensorProduct.map c1 LinearMap.id - TensorProduct.map LinearMap.id c1 + TensorProduct.map c1 c1 :=
        TensorProduct.ext' fun a b ↦ by simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_tmul, hπ, LinearMap.id_apply, TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
      have hl1 : TensorProduct.map c1 LinearMap.id (Coalgebra.comul (R := R) h) = (1 : OU R) ⊗ₜ[R] h := by
        have h1' : TensorProduct.map c1 (LinearMap.id (R := R) (M := OU R)) = (TensorProduct.mk R (OU R) (OU R) 1) ∘ₗ (TensorProduct.lid R (OU R)).toLinearMap ∘ₗ (Coalgebra.counit (R := R)).rTensor (OU R) :=
          TensorProduct.ext' fun (a b : OU R) ↦ by simp [c1, TensorProduct.smul_tmul']
        rw [← LinearMap.comp_apply, h1']; simp [Coalgebra.rTensor_counit_comul]
      have hr1 : TensorProduct.map LinearMap.id c1 (Coalgebra.comul (R := R) h) = h ⊗ₜ[R] (1 : OU R) := rTensor_counitOne_comul R h
      have hcc : TensorProduct.map c1 c1 (Coalgebra.comul (R := R) h) = 0 := by
        rw [show TensorProduct.map c1 c1 = TensorProduct.map c1 LinearMap.id ∘ₗ TensorProduct.map LinearMap.id c1 by rw [← TensorProduct.map_comp, LinearMap.comp_id, LinearMap.id_comp], LinearMap.comp_apply, hr1]; simp [c1, hc]
      have hππ : TensorProduct.map π π (Coalgebra.comul (R := R) h) = Coalgebra.comul (R := R) h - (1 : OU R) ⊗ₜ[R] h - h ⊗ₜ[R] (1 : OU R) := by
        rw [hsub]; simp only [LinearMap.add_apply, LinearMap.sub_apply, TensorProduct.map_id, LinearMap.id_apply, hl1, hr1, hcc, add_zero]
      rw [hassoc, hππ, TensorProduct.tmul_sub, TensorProduct.tmul_sub, map_sub, map_sub, h1, h2, sub_zero, sub_zero]
      simp only [TensorProduct.assoc_symm_tmul]
      exact (TauCeti.Comodule.Cohomology.d_succ_tmul R (OU R) ((resU R).obj M) n y h).symm

/-- The full Hochschild differential preserves the normalized subcomplex `im(normUCochainsIncl)`. -/
theorem normUCochainsIncl_comp_normUD (M : BMod R) (n : ℕ) :
    normUCochainsIncl R M (n + 1) ∘ₗ normUD R M n =
      TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n ∘ₗ normUCochainsIncl R M n :=
  LinearMap.ext (incl_proj_d_incl R M n)

/-- The normalized unipotent differential squares to zero. -/
theorem normUD_comp_normUD (M : BMod R) (n : ℕ) :
    normUD R M (n + 1) ∘ₗ normUD R M n = 0 := by
  calc normUD R M (n + 1) ∘ₗ normUD R M n
      = normUCochainsProj R M (n + 2) ∘ₗ
          TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) ∘ₗ
          (normUCochainsIncl R M (n + 1) ∘ₗ normUD R M n) := rfl
    _ = normUCochainsProj R M (n + 2) ∘ₗ
          ((TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) ∘ₗ
            TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n) ∘ₗ
          normUCochainsIncl R M n) := by
        rw [normUCochainsIncl_comp_normUD, LinearMap.comp_assoc]
    _ = 0 := by
        rw [TauCeti.Comodule.Cohomology.d_comp_d, LinearMap.zero_comp, LinearMap.comp_zero]

private lemma appendOne_map_coact (X : Type u) [AddCommGroup X] [Module R X] [TauCeti.Comodule R (OT R) X] :
    letI := ouConjComodule R; letI := TauCeti.Comodule.tensor R (OT R) X (OU R)
    TensorProduct.map ((TensorProduct.mk R X (OU R)).flip (1 : OU R)) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) (M := X) =
      TauCeti.Comodule.coact (R := R) (C := OT R) (M := X ⊗[R] OU R) ∘ₗ ((TensorProduct.mk R X (OU R)).flip (1 : OU R)) := by
  refine LinearMap.ext fun x ↦ ?_
  have h1 : ouConjCoact R (1 : OU R) = (1 : OU R) ⊗ₜ[R] (1 : OT R) := by
    have h0 : (1 : OU R) = ouBasis R 0 := by rw [ouBasis_apply, pow_zero]
    rw [h0, ouConjCoact, Module.Basis.constr_basis]; simp [torusWeight, ← MonoidAlgebra.one_def]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply, TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
  change _ = TauCeti.Comodule.tensorCombine (R := R) (C := OT R) (TauCeti.Comodule.coact (R := R) (C := OT R) (M := X) x ⊗ₜ[R] ouConjCoact R 1)
  rw [h1]; induction TauCeti.Comodule.coact (R := R) (C := OT R) (M := X) x using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | tmul a c => simp

private lemma assocSymm_map_coact (X Y Z : Type u) [AddCommGroup X] [Module R X] [TauCeti.Comodule R (OT R) X] [AddCommGroup Y] [Module R Y] [TauCeti.Comodule R (OT R) Y] [AddCommGroup Z] [Module R Z] [TauCeti.Comodule R (OT R) Z] :
    letI := TauCeti.Comodule.tensor R (OT R) X Y; letI := TauCeti.Comodule.tensor R (OT R) Y Z; letI := TauCeti.Comodule.tensor R (OT R) (X ⊗[R] Y) Z; letI := TauCeti.Comodule.tensor R (OT R) X (Y ⊗[R] Z)
    TensorProduct.map (TensorProduct.assoc R X Y Z).symm.toLinearMap LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) (M := X ⊗[R] (Y ⊗[R] Z)) =
      TauCeti.Comodule.coact (R := R) (C := OT R) (M := (X ⊗[R] Y) ⊗[R] Z) ∘ₗ (TensorProduct.assoc R X Y Z).symm.toLinearMap := by
  refine TensorProduct.ext' fun x yz ↦ ?_; induction yz using TensorProduct.inductionOn with
  | add _ _ ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul y z =>
    have h := congrArg (TensorProduct.map (TensorProduct.assoc R X Y Z).symm.toLinearMap LinearMap.id)
      (TauCeti.Comodule.tensorCombine_assoc (R := R) (C := OT R) (TauCeti.Comodule.coact (R := R) (C := OT R) x) (TauCeti.Comodule.coact (R := R) (C := OT R) y) (TauCeti.Comodule.coact (R := R) (C := OT R) z))
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp] at h; simpa [TauCeti.Comodule.tensor_coact] using h.symm

private lemma d_u_map_coact (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R M (n + 1)
    TensorProduct.map (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) =
      TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n := by
  induction n with
  | zero => rw [TauCeti.Comodule.Cohomology.d_zero, ← LinearMap.rTensor_def, LinearMap.rTensor_sub, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.rTensor_def, LinearMap.rTensor_def]; exact congrArg₂ (· - ·) (resU_coact_isTEquivariant R M) (appendOne_map_coact R ((resT R).obj M))
  | succ n ih =>
    let C_n : Type u := TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n
    let _ := uCochainsTComodule R M n; let _ := ouConjComodule R; let _ := TauCeti.Comodule.tensor R (OT R) (OU R) (OU R); let _ := TauCeti.Comodule.tensor R (OT R) C_n (OU R ⊗[R] OU R); let _ := uCochainsTComodule R M (n + 1); let _ := uCochainsTComodule R M (n + 2)
    let f1 := TauCeti.Comodule.Hom.tensorMap ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n, ih⟩ (TauCeti.Comodule.Hom.id R (OT R) (OU R))
    let f2 := (TauCeti.Comodule.Hom.mk (TensorProduct.assoc R C_n (OU R) (OU R)).symm.toLinearMap (assocSymm_map_coact R C_n (OU R) (OU R))).comp (TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id R (OT R) C_n) ⟨Coalgebra.comul, ouConjCoact_comul R⟩)
    let f3 := TauCeti.Comodule.Hom.tensorMap ⟨(TensorProduct.mk R C_n (OU R)).flip (1 : OU R), appendOne_map_coact R C_n⟩ (TauCeti.Comodule.Hom.id R (OT R) (OU R))
    let a2 : TauCeti.Comodule.Hom R (OT R) (C_n ⊗[R] OU R) ((C_n ⊗[R] OU R) ⊗[R] OU R) := ⟨(TensorProduct.mk R (C_n ⊗[R] OU R) (OU R)).flip (1 : OU R), appendOne_map_coact R (C_n ⊗[R] OU R)⟩
    have hd : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) = f1.toLinearMap + ((-1 : R) ^ (n + 1)) • (f2.toLinearMap - f3.toLinearMap - a2.toLinearMap) := TensorProduct.ext' fun x h ↦ by rw [TauCeti.Comodule.Cohomology.d_succ_tmul]; rfl
    rw [hd, ← LinearMap.rTensor_def, LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.rTensor_sub, LinearMap.rTensor_sub, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    simp only [LinearMap.rTensor_def, f1.map_coact, f2.map_coact, f3.map_coact, a2.map_coact]

private lemma ouPosIncl_map_coact :
    letI := ouPosTComodule R; letI := ouConjComodule R
    TensorProduct.map (ouPosIncl R) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) (M := ouPos R) = TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R) ∘ₗ ouPosIncl R := by
  refine Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring ?_
  change TensorProduct.map (ouPosIncl R) LinearMap.id (ouPosTCoact R (Finsupp.single k 1)) = ouConjCoact R (ouPosIncl R (Finsupp.single k 1)); simp [ouPosIncl, ouPosTCoact, ouConjCoact]

private lemma ouPosProj_map_coact :
    letI := ouConjComodule R; letI := ouPosTComodule R
    TensorProduct.map (ouPosProj R) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) (M := OU R) = TauCeti.Comodule.coact (R := R) (C := OT R) (M := ouPos R) ∘ₗ ouPosProj R := by
  refine (ouBasis R).ext fun k ↦ ?_
  change TensorProduct.map (ouPosProj R) LinearMap.id (ouConjCoact R (ouBasis R k)) = ouPosTCoact R (ouPosProj R (ouBasis R k))
  cases k with | zero => simp [ouPosProj, ouConjCoact] | succ k => simp [ouPosProj, ouConjCoact, ouPosTCoact]

private lemma normUCochainsIncl_map_coact (M : BMod R) (n : ℕ) :
    letI := normUCochainsTComodule R M n; letI := uCochainsTComodule R M n
    TensorProduct.map (normUCochainsIncl R M n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) = TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ normUCochainsIncl R M n := by
  induction n with
  | zero => refine LinearMap.ext fun m ↦ ?_; have hid : TensorProduct.map (normUCochainsIncl R M 0) (LinearMap.id (R := R) (M := OT R)) = LinearMap.id := TensorProduct.ext' fun _ _ ↦ rfl; simp only [LinearMap.comp_apply, hid]; rfl
  | succ n ih =>
    let _ := normUCochainsTComodule R M n; let _ := uCochainsTComodule R M n; let _ := ouPosTComodule R; let _ := ouConjComodule R
    exact TauCeti.Comodule.tensorCoact_natural ⟨normUCochainsIncl R M n, ih⟩ ⟨ouPosIncl R, ouPosIncl_map_coact R⟩

private lemma normUCochainsProj_map_coact (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := normUCochainsTComodule R M n
    TensorProduct.map (normUCochainsProj R M n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) = TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ normUCochainsProj R M n := by
  induction n with
  | zero => refine LinearMap.ext fun m ↦ ?_; have hid : TensorProduct.map (normUCochainsProj R M 0) (LinearMap.id (R := R) (M := OT R)) = LinearMap.id := TensorProduct.ext' fun _ _ ↦ rfl; simp only [LinearMap.comp_apply, hid]; rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := normUCochainsTComodule R M n; let _ := ouConjComodule R; let _ := ouPosTComodule R
    exact TauCeti.Comodule.tensorCoact_natural ⟨normUCochainsProj R M n, ih⟩ ⟨ouPosProj R, ouPosProj_map_coact R⟩

/-- The unipotent Hochschild differential preserves `T`-invariants. -/
theorem uD_mapsTo_tFixed (M : BMod R) (n : ℕ) (x : uCochainsTInv R M n) :
    letI := uCochainsTComodule R M (n + 1)
    TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n x.1 ∈
      TauCeti.Comodule.fixedSubcomodule R (OT R)
        (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) (n + 1)) :=
  letI := uCochainsTComodule R M n; letI := uCochainsTComodule R M (n + 1)
  TauCeti.Comodule.Hom.mem_fixedSubcomodule
    ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n, d_u_map_coact R M n⟩ x.2

/-- The normalized unipotent differential preserves `T`-invariants. -/
theorem normUD_mapsTo_tFixed (M : BMod R) (n : ℕ) (x : normUCochainsTInv R M n) :
    letI := normUCochainsTComodule R M (n + 1)
    normUD R M n x.1 ∈
      TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M (n + 1)) := by
  let _ := normUCochainsTComodule R M n; let _ := uCochainsTComodule R M n
  let _ := uCochainsTComodule R M (n + 1); let _ := normUCochainsTComodule R M (n + 1)
  exact ((TauCeti.Comodule.Hom.mk (normUCochainsProj R M (n + 1)) (normUCochainsProj_map_coact R M (n + 1))).comp
    ((TauCeti.Comodule.Hom.mk (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n)
      (d_u_map_coact R M n)).comp
      (TauCeti.Comodule.Hom.mk (normUCochainsIncl R M n) (normUCochainsIncl_map_coact R M n)))).mem_fixedSubcomodule x.2

/-- `normUCochainsIncl` preserves `T`-invariants. -/
theorem normUCochainsIncl_mapsTo_tFixed (M : BMod R) (n : ℕ) (x : normUCochainsTInv R M n) :
    letI := uCochainsTComodule R M n
    normUCochainsIncl R M n x.1 ∈
      TauCeti.Comodule.fixedSubcomodule R (OT R)
        (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n) :=
  letI := normUCochainsTComodule R M n; letI := uCochainsTComodule R M n
  TauCeti.Comodule.Hom.mem_fixedSubcomodule ⟨normUCochainsIncl R M n, normUCochainsIncl_map_coact R M n⟩ x.2

/-- The `T`-invariant full unipotent cochain complex `C•(U, M)^T`. -/
noncomputable def uCochainComplexTInv (M : BMod R) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (uCochainsTInv R M)
    (fun n ↦
      letI := uCochainsTComodule R M n
      letI := uCochainsTComodule R M (n + 1)
      ModuleCat.ofHom
        ((TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n).restrict
          fun x hx ↦ uD_mapsTo_tFixed R M n ⟨x, hx⟩))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero]
      exact TauCeti.Comodule.Cohomology.d_d R (OU R) ((resU R).obj M) n x.1)

/-- The `T`-invariant normalized unipotent cochain complex `C̄•(U, M)^T`. -/
noncomputable def normUCochainComplexTInv (M : BMod R) : CochainComplex (ModuleCat.{u} R) ℕ :=
  CochainComplex.of (normUCochainsTInv R M)
    (fun n ↦
      letI := normUCochainsTComodule R M n
      letI := normUCochainsTComodule R M (n + 1)
      ModuleCat.ofHom
        ((normUD R M n).restrict fun x hx ↦ normUD_mapsTo_tFixed R M n ⟨x, hx⟩))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
        ModuleCat.hom_zero, LinearMap.zero_apply, Submodule.coe_zero]
      exact LinearMap.congr_fun (normUD_comp_normUD R M n) x.1)

/-- Cochain map `C̄•(U, M)^T ⟶ C•(U, M)^T`. -/
noncomputable def normUToUCochainComplexMap (M : BMod R) :
    normUCochainComplexTInv R M ⟶ uCochainComplexTInv R M :=
  CochainComplex.ofHom
    (fun n ↦
      letI := normUCochainsTComodule R M n
      letI := uCochainsTComodule R M n
      ModuleCat.ofHom
        (LinearMap.codRestrict
          (TauCeti.Comodule.fixedSubcomodule R (OT R)
            (TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n)).toSubmodule
          (normUCochainsIncl R M n ∘ₗ
            (TauCeti.Comodule.fixedSubcomodule R (OT R) (normUCochains R M n)).toSubmodule.subtype)
          fun x ↦ normUCochainsIncl_mapsTo_tFixed R M n x))
    (fun n ↦ by
      apply ModuleCat.hom_ext
      ext x
      simp only [uCochainComplexTInv, normUCochainComplexTInv, CochainComplex.of_d,
        ModuleCat.hom_comp, ModuleCat.hom_ofHom]
      apply Subtype.ext
      exact (LinearMap.congr_fun (normUCochainsIncl_comp_normUD R M n) x.1).symm)

/-- Degreewise map `Cⁿ(B, M) →ₗ[R] Cⁿ(U, M)^T` given by restriction to `U` followed by `tFixedProj`. -/
noncomputable def borelToUCochainsTInv (M : BMod R) (n : ℕ) :
    TauCeti.Comodule.Cohomology.cochains R (OB R) M n →ₗ[R] uCochainsTInv R M n :=
  letI := uCochainsTComodule R M n
  let ψ : M →ₗ[R] (resU R).obj M :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  tFixedProj R _ ∘ₗ cochainsCorestrictMap R (bToU R).hom ψ n

/-- `borelToUCochainsTInv` commutes with differentials. -/
theorem borelToUCochainsTInv_comm (M : BMod R) (n : ℕ) :
    ((uCochainComplexTInv R M).d n (n + 1)).hom ∘ₗ borelToUCochainsTInv R M n =
      borelToUCochainsTInv R M (n + 1) ∘ₗ TauCeti.Comodule.Cohomology.d R (OB R) M n := by
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R M (n + 1)
  let ψ : M →ₗ[R] (resU R).obj M := { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let dH : TauCeti.Comodule.Hom R (OT R) _ _ := ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n, d_u_map_coact R M n⟩
  refine LinearMap.ext fun z ↦ Subtype.ext ?_
  have hL : (((uCochainComplexTInv R M).d n (n + 1)).hom (borelToUCochainsTInv R M n z)).1 =
      TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n
        (tAvg R _ (cochainsCorestrictMap R (bToU R).hom ψ n z)) := by
    simp only [uCochainComplexTInv, CochainComplex.of_d]; rfl
  have hR : (borelToUCochainsTInv R M (n + 1) (TauCeti.Comodule.Cohomology.d R (OB R) M n z)).1 =
      tAvg R _ (cochainsCorestrictMap R (bToU R).hom ψ (n + 1) (TauCeti.Comodule.Cohomology.d R (OB R) M n z)) := rfl
  exact hL.trans (Eq.trans (by
    have hd := LinearMap.congr_fun (d_comp_cochainsCorestrictMap R (bToU R).hom ψ (fun _ ↦ rfl) n) z
    simp only [LinearMap.comp_apply] at hd; rw [← hd]
    exact dH.map_coactComponent (torusIntegral R) (cochainsCorestrictMap R (bToU R).hom ψ n z)) hR.symm)

/-- Cochain map `C•(B, M) ⟶ C•(U, M)^T`. -/
noncomputable def borelToUCochainComplexMap (M : BMod R) :
    TauCeti.Comodule.Cohomology.cochainComplex R (OB R) M ⟶ uCochainComplexTInv R M :=
  CochainComplex.ofHom (fun n ↦ ModuleCat.ofHom (borelToUCochainsTInv R M n)) fun n ↦ by
    rw [TauCeti.Comodule.Cohomology.cochainComplex_d_succ]
    exact ModuleCat.hom_ext (borelToUCochainsTInv_comm R M n)

end NormalizedComplex

end RationalGL2
