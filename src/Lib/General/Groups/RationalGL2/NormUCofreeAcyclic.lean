module

public import Lib.General.Groups.RationalGL2.NormalizedUnipotentComplex
import Mathlib.Tactic.Lemma
import TauCeti.Algebra.Coalgebra.Comodule.Cointegral

/-!
# Cofree acyclicity of `C•(U, M)^T` and `C̄•(U, M)^T`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

universe u

variable (R : Type u) [CommRing R]

private noncomputable def uContraction (K : ModuleCat.{u} R) :
    (n : ℕ) → TauCeti.Comodule.Cohomology.cochains R (OU R)
        ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n + 1) →ₗ[R]
      TauCeti.Comodule.Cohomology.cochains R (OU R)
        ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) n
  | 0 => (TauCeti.Comodule.cofreeCounit R (OU R) K).rTensor (OU R)
  | n + 1 => (uContraction K n).rTensor (OU R)

private lemma uContraction_succ_tmul (K : ModuleCat.{u} R) (n : ℕ)
    (x : TauCeti.Comodule.Cohomology.cochains R (OU R)
      ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n + 1)) (h : OU R) :
    uContraction R K (n + 1) (x ⊗ₜ[R] h) = uContraction R K n x ⊗ₜ[R] h := rfl

private lemma d_comp_uContraction (K : ModuleCat.{u} R) (n : ℕ) :
    TauCeti.Comodule.Cohomology.d R (OU R) ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) n ∘ₗ
        uContraction R K n +
      uContraction R K (n + 1) ∘ₗ TauCeti.Comodule.Cohomology.d R (OU R)
        ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n + 1) = LinearMap.id := by
  let C := (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K
  let _ := TauCeti.Comodule.cofree R (OU R) K
  let e' : K ⊗[R] OU R →ₗ[R] TauCeti.Comodule.Cohomology.cochains R (OU R) C 0 :=
    { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  induction n with
  | zero =>
    refine TensorProduct.ext' fun x b ↦ ?_
    let y : K ⊗[R] OU R := x
    change TauCeti.Comodule.Cohomology.d R (OU R) C 0 (uContraction R K 0 (e' y ⊗ₜ[R] b)) +
        uContraction R K 1 (TauCeti.Comodule.Cohomology.d R (OU R) C 1 (e' y ⊗ₜ[R] b)) =
      e' y ⊗ₜ[R] b
    clear_value y
    induction y using TensorProduct.inductionOn generalizing b with
    | add p q hp hq =>
      simp only [map_add, TensorProduct.add_tmul]
      rw [add_add_add_comm, hp b, hq b]
    | tmul k a =>
      have hs0 (c d : OU R) : uContraction R K 0 (e' (k ⊗ₜ[R] c) ⊗ₜ[R] d) =
          Coalgebra.counit (R := R) c • e' (k ⊗ₜ[R] d) := by
        change (Coalgebra.counit (R := R) c • k) ⊗ₜ[R] d = _
        rw [← TensorProduct.smul_tmul']
        rfl
      have he_id (z : (K ⊗[R] OU R) ⊗[R] OU R) : e'.rTensor (OU R) z = z := by
        induction z using TensorProduct.inductionOn with
        | tmul _ _ => rfl
        | add _ _ hp hq => rw [map_add, hp, hq]; rfl
      have hco (c : OU R) : TauCeti.Comodule.coact (R := R) (C := OU R) (M := C) (e' (k ⊗ₜ[R] c)) =
          e'.rTensor (OU R) ((TensorProduct.assoc R K (OU R) (OU R)).symm
            (k ⊗ₜ[R] Coalgebra.comul c)) :=
        (TauCeti.Comodule.cofree_coact_tmul (R := R) (C := OU R) k c).trans (he_id _).symm
      have hret : uContraction R K 0 (TauCeti.Comodule.coact (R := R) (C := OU R) (M := C)
          (e' (k ⊗ₜ[R] a))) = e' (k ⊗ₜ[R] a) := by
        rw [hco a, he_id]
        exact LinearMap.congr_fun
          (TauCeti.Comodule.rTensor_cofreeCounit_comp_cofreeCoact (R := R) (C := OU R) (M := K))
          (k ⊗ₜ[R] a)
      rw [TauCeti.Comodule.Cohomology.d_succ_tmul, TauCeti.Comodule.Cohomology.d_zero_apply,
        pow_one, neg_one_smul, map_add, map_neg, map_sub, map_sub,
        uContraction_succ_tmul, TauCeti.Comodule.Cohomology.d_zero_apply, map_sub, hret,
        hs0 a 1, hs0 a b, map_smul, hco b, TensorProduct.sub_tmul]
      have hΔ : uContraction R K 1 ((TensorProduct.assoc R
            (TauCeti.Comodule.Cohomology.cochains R (OU R) C 0) (OU R) (OU R)).symm
          (e' (k ⊗ₜ[R] a) ⊗ₜ[R] Coalgebra.comul (R := R) b)) =
          Coalgebra.counit (R := R) a • e'.rTensor (OU R)
            ((TensorProduct.assoc R K (OU R) (OU R)).symm (k ⊗ₜ[R] Coalgebra.comul (R := R) b)) := by
        induction Coalgebra.comul (R := R) (A := OU R) b using TensorProduct.inductionOn with
        | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, smul_add, hp, hq]
        | tmul b₁ b₂ =>
          rw [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_symm_tmul,
            uContraction_succ_tmul, hs0 a b₁, LinearMap.rTensor_tmul, TensorProduct.smul_tmul']
      rw [hΔ, show uContraction R K 1 ((e' (k ⊗ₜ[R] a) ⊗ₜ[R] 1) ⊗ₜ[R] b) =
          Coalgebra.counit (R := R) a • (e' (k ⊗ₜ[R] 1) ⊗ₜ[R] b) from
          (uContraction_succ_tmul R K 0 _ b).trans (congrArg (· ⊗ₜ[R] b) (hs0 a 1)),
        show uContraction R K 1 ((e' (k ⊗ₜ[R] a) ⊗ₜ[R] b) ⊗ₜ[R] 1) =
          Coalgebra.counit (R := R) a • (e' (k ⊗ₜ[R] b) ⊗ₜ[R] 1) from
          (uContraction_succ_tmul R K 0 _ 1).trans (congrArg (· ⊗ₜ[R] 1) (hs0 a b))]
      simp only [← TensorProduct.smul_tmul']
      abel
  | succ n ih =>
    refine TensorProduct.ext' fun x h ↦ ?_
    have hih := LinearMap.congr_fun ih x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hih ⊢
    rw [uContraction_succ_tmul, TauCeti.Comodule.Cohomology.d_succ_tmul,
      TauCeti.Comodule.Cohomology.d_succ_tmul, map_add, map_smul, map_sub, map_sub,
      uContraction_succ_tmul, uContraction_succ_tmul, uContraction_succ_tmul,
      uContraction_succ_tmul, uContraction_succ_tmul]
    have hcomul : uContraction R K (n + 2)
        ((TensorProduct.assoc R (TauCeti.Comodule.Cohomology.cochains R (OU R) C (n + 1))
          (OU R) (OU R)).symm (x ⊗ₜ[R] Coalgebra.comul h)) =
        (TensorProduct.assoc R (TauCeti.Comodule.Cohomology.cochains R (OU R) C n)
          (OU R) (OU R)).symm (uContraction R K n x ⊗ₜ[R] Coalgebra.comul h) := by
      induction Coalgebra.comul (R := R) (A := OU R) h using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [TensorProduct.assoc_symm_tmul]
        rw [uContraction_succ_tmul, uContraction_succ_tmul]
      | add p q hp hq => simp only [TensorProduct.tmul_add, map_add, hp, hq]
    rw [hcomul, pow_succ (-1 : R) (n + 1), mul_neg_one, neg_smul]
    calc _ = (TauCeti.Comodule.Cohomology.d R (OU R) C n (uContraction R K n x) ⊗ₜ[R] h +
            uContraction R K (n + 1) (TauCeti.Comodule.Cohomology.d R (OU R) C (n + 1) x) ⊗ₜ[R] h) +
          0 := by abel
      _ = x ⊗ₜ[R] h := by rw [← TensorProduct.add_tmul, hih, add_zero]

private noncomputable def contractedU {M : BMod R} {K : ModuleCat.{u} R}
    (e : (resU R).obj M ≅ (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n : ℕ) :
    TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) (n + 1) →ₗ[R]
      TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n :=
  TauCeti.Comodule.Cohomology.cochainsMap e.inv n ∘ₗ uContraction R K n ∘ₗ
    TauCeti.Comodule.Cohomology.cochainsMap e.hom (n + 1)

private lemma d_contractedU_of_cocycle {M : BMod R} {K : ModuleCat.{u} R}
    (e : (resU R).obj M ≅ (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n : ℕ)
    (y : TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) (n + 1))
    (hy : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) y = 0) :
    TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n (contractedU R e n y) = y := by
  have hy' : TauCeti.Comodule.Cohomology.d R (OU R)
      ((TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n + 1)
      (TauCeti.Comodule.Cohomology.cochainsMap e.hom (n + 1) y) = 0 := by
    simpa only [LinearMap.comp_apply, hy, map_zero] using
      LinearMap.congr_fun (TauCeti.Comodule.Cohomology.d_comp_cochainsMap e.hom (n + 1)) y
  have hc := LinearMap.congr_fun (d_comp_uContraction R K n)
    (TauCeti.Comodule.Cohomology.cochainsMap e.hom (n + 1) y)
  simp only [LinearMap.add_apply, LinearMap.comp_apply, hy', map_zero, add_zero,
    LinearMap.id_apply] at hc
  have h5 := LinearMap.congr_fun (TauCeti.Comodule.Cohomology.d_comp_cochainsMap e.inv n)
    (uContraction R K n (TauCeti.Comodule.Cohomology.cochainsMap e.hom (n + 1) y))
  simp only [LinearMap.comp_apply] at h5
  have hid : TauCeti.Comodule.Cohomology.cochainsMap e.inv (n + 1)
      (TauCeti.Comodule.Cohomology.cochainsMap e.hom (n + 1) y) = y := by
    rw [← LinearMap.comp_apply, ← TauCeti.Comodule.Cohomology.cochainsMap_comp]
    change TauCeti.Comodule.Cohomology.cochainsMap (e.hom ≫ e.inv) (n + 1) y = y
    rw [e.hom_inv_id]; exact LinearMap.congr_fun (TauCeti.Comodule.Cohomology.cochainsMap_id (n + 1)) y
  exact h5.trans ((congrArg (TauCeti.Comodule.Cohomology.cochainsMap e.inv (n + 1)) hc).trans hid)

private lemma normUCochainsIncl_comp_proj_contractedU {M : BMod R} {K : ModuleCat.{u} R}
    (e : (resU R).obj M ≅ (TauCeti.ComoduleCat.cofreeFunctor R (OU R)).obj K) (n : ℕ) :
    normUCochainsIncl R M n ∘ₗ normUCochainsProj R M n ∘ₗ contractedU R e n ∘ₗ
        normUCochainsIncl R M (n + 1) =
      contractedU R e n ∘ₗ normUCochainsIncl R M (n + 1) := by
  induction n with
  | zero => ext x; rfl
  | succ n ih =>
    refine TensorProduct.ext' fun x y ↦ ?_
    have hx := LinearMap.congr_fun ih x
    have hsucc (a : TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) (n + 1))
        (b : OU R) : contractedU R e (n + 1) (a ⊗ₜ[R] b) = contractedU R e n a ⊗ₜ[R] b := by
      dsimp only [contractedU, LinearMap.comp_apply]
      rw [TauCeti.Comodule.Cohomology.cochainsMap_succ_tmul, uContraction_succ_tmul,
        TauCeti.Comodule.Cohomology.cochainsMap_succ_tmul]
    simp only [LinearMap.comp_apply] at hx ⊢
    change normUCochainsIncl R M (n + 1) (normUCochainsProj R M (n + 1)
        (contractedU R e (n + 1) (normUCochainsIncl R M (n + 1) x ⊗ₜ[R] ouPosIncl R y))) =
      contractedU R e (n + 1) (normUCochainsIncl R M (n + 1) x ⊗ₜ[R] ouPosIncl R y)
    rw [hsucc]
    change TensorProduct.map (normUCochainsIncl R M n) (ouPosIncl R)
        (TensorProduct.map (normUCochainsProj R M n) (ouPosProj R)
          (contractedU R e n (normUCochainsIncl R M (n + 1) x) ⊗ₜ[R] ouPosIncl R y)) = _
    have hy := LinearMap.congr_fun (ouPosProj_comp_incl R) y
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at hy
    simp only [TensorProduct.map_tmul, hx, hy]

/-- On any cofree `B`-comodule `N ⊗ O(B)`, the normalized unipotent complex `C̄•(U, N ⊗ O(B))`
is exact in positive degrees (via `resU_cofree_iso_cofree` and `hochschildCofreeContraction`). -/
theorem exactAt_normUCochains_cofree (N : ModuleCat.{u} R) (n : ℕ) :
    ∀ z : normUCochains R ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) (n + 1),
      normUD R _ (n + 1) z = 0 →
        ∃ w : normUCochains R ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N) n,
          normUD R _ n w = z := by
  intro z hz
  obtain ⟨e⟩ := resU_cofree_iso_cofree R N
  let M := (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N
  change normUD R M (n + 1) z = 0 at hz
  let w := normUCochainsProj R M n (contractedU R e n (normUCochainsIncl R M (n + 1) z))
  refine ⟨w, ?_⟩
  have hincl : normUCochainsIncl R M (n + 1) (normUD R M n w) = normUCochainsIncl R M (n + 1) z := by
    have h1 := LinearMap.congr_fun (normUCochainsIncl_comp_normUD R M n) w
    have h2 := LinearMap.congr_fun (normUCochainsIncl_comp_proj_contractedU R e n) z
    have h3 := LinearMap.congr_fun (normUCochainsIncl_comp_normUD R M (n + 1)) z
    simp only [LinearMap.comp_apply, hz, map_zero] at h1 h2 h3
    rw [h1, h2, d_contractedU_of_cocycle R e n _ h3.symm]
  simpa [LinearMap.comp_apply, normUCochainsProj_comp_incl] using
    (LinearMap.congr_fun (normUCochainsProj_comp_incl R M (n + 1)) (normUD R M n w)).symm.trans
      ((congrArg (normUCochainsProj R M (n + 1)) hincl).trans
        (LinearMap.congr_fun (normUCochainsProj_comp_incl R M (n + 1)) z))

private lemma ouConjCoact_one : ouConjCoact R 1 = (1 : OU R) ⊗ₜ[R] (1 : OT R) := by
  have h1 : (1 : OU R) = ouBasis R 0 := by rw [ouBasis_apply R 0, pow_zero]
  have hw : torusWeight (-((0 : ℕ) : ℤ)) ((0 : ℕ) : ℤ) = 1 := by simp [torusWeight]
  rw [h1, ouConjCoact, Module.Basis.constr_basis, hw, ← MonoidAlgebra.one_def]

private noncomputable def appendOneTHom (X : Type u) [AddCommGroup X] [Module R X]
    [TauCeti.Comodule R (OT R) X] :
    letI := ouConjComodule R; letI := TauCeti.Comodule.tensor R (OT R) X (OU R)
    TauCeti.Comodule.Hom R (OT R) X (X ⊗[R] OU R) :=
  letI := ouConjComodule R; letI := TauCeti.Comodule.tensor R (OT R) X (OU R)
  { toLinearMap := (TensorProduct.mk R X (OU R)).flip 1
    map_coact := LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul,
        show TauCeti.Comodule.coact (R := R) (C := OT R) (1 : OU R) = 1 ⊗ₜ[R] 1 from ouConjCoact_one R]
      induction TauCeti.Comodule.coact (R := R) (C := OT R) x using TensorProduct.inductionOn with
      | tmul a t => simp
      | add p q hp hq => simp only [TensorProduct.add_tmul, map_add, hp, hq] }

private lemma uD_coact (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := uCochainsTComodule R M (n + 1)
    TensorProduct.map (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n) LinearMap.id ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := OT R) =
      TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ
        TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n := by
  induction n with
  | zero =>
    let _ := uCochainsTComodule R M 0; let _ := uCochainsTComodule R M 1; let _ := ouConjComodule R
    rw [TauCeti.Comodule.Cohomology.d_zero, ← LinearMap.rTensor_def, LinearMap.rTensor_sub,
      LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.rTensor_def, LinearMap.rTensor_def]
    exact congrArg₂ (· - ·) (resU_coact_isTEquivariant R M) (appendOneTHom R _).map_coact
  | succ n ih =>
    let C : Type u := TauCeti.Comodule.Cohomology.cochains R (OU R) ((resU R).obj M) n
    let _ := uCochainsTComodule R M n; let _ := ouConjComodule R
    let _ := TauCeti.Comodule.tensor R (OT R) (OU R) (OU R)
    let _ := TauCeti.Comodule.tensor R (OT R) C (OU R ⊗[R] OU R)
    let _ := uCochainsTComodule R M (n + 1); let _ := uCochainsTComodule R M (n + 2)
    let ass : TauCeti.Comodule.Hom R (OT R) (C ⊗[R] (OU R ⊗[R] OU R)) ((C ⊗[R] OU R) ⊗[R] OU R) :=
      ⟨(TensorProduct.assoc R C (OU R) (OU R)).symm.toLinearMap, TensorProduct.ext_threefold' fun a b c ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.assoc_symm_tmul,
          TauCeti.Comodule.tensor_coact, TauCeti.Comodule.tensorCoact_tmul]
        exact TauCeti.Comodule.tensorCombine_assoc_symm _ _ _⟩
    let f1 := TauCeti.Comodule.Hom.tensorMap ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n, ih⟩
      (TauCeti.Comodule.Hom.id R (OT R) (OU R))
    let f2 := ass.comp (TauCeti.Comodule.Hom.tensorMap (TauCeti.Comodule.Hom.id R (OT R) C)
      ⟨Coalgebra.comul, ouConjCoact_comul R⟩)
    let f3 := TauCeti.Comodule.Hom.tensorMap (appendOneTHom R C) (TauCeti.Comodule.Hom.id R (OT R) (OU R))
    let f4 := appendOneTHom R (C ⊗[R] OU R)
    have hd : TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) (n + 1) =
        f1.toLinearMap + ((-1 : R) ^ (n + 1)) • (f2.toLinearMap - f3.toLinearMap - f4.toLinearMap) :=
      TensorProduct.ext' fun x h ↦ by rw [TauCeti.Comodule.Cohomology.d_succ_tmul]; rfl
    rw [hd, ← LinearMap.rTensor_def, LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.rTensor_sub,
      LinearMap.rTensor_sub, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_sub]
    simp only [LinearMap.rTensor_def, f1.map_coact, f2.map_coact, f3.map_coact, f4.map_coact]

private lemma normUCochainsIncl_coact (M : BMod R) (n : ℕ) :
    letI := normUCochainsTComodule R M n; letI := uCochainsTComodule R M n
    TensorProduct.map (normUCochainsIncl R M n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) =
      TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ normUCochainsIncl R M n := by
  induction n with
  | zero =>
    let _ := normUCochainsTComodule R M 0; let _ := uCochainsTComodule R M 0
    refine LinearMap.ext fun x ↦ ?_
    have hid : TensorProduct.map (normUCochainsIncl R M 0) (LinearMap.id (R := R) (M := OT R)) =
      LinearMap.id := TensorProduct.ext' fun _ _ ↦ rfl
    simp only [LinearMap.comp_apply, hid]; rfl
  | succ n ih =>
    let _ := normUCochainsTComodule R M n; let _ := uCochainsTComodule R M n
    let _ := ouPosTComodule R; let _ := ouConjComodule R
    let _ := normUCochainsTComodule R M (n + 1); let _ := uCochainsTComodule R M (n + 1)
    let f : TauCeti.Comodule.Hom R (OT R) (normUCochains R M n) _ := ⟨normUCochainsIncl R M n, ih⟩
    let incl : TauCeti.Comodule.Hom R (OT R) (ouPos R) (OU R) :=
      ⟨ouPosIncl R, Finsupp.lhom_ext' fun k ↦ LinearMap.ext_ring <| by
        change TensorProduct.map (ouPosIncl R) LinearMap.id (ouPosTCoact R (Finsupp.single k 1)) =
          ouConjCoact R (ouPosIncl R (Finsupp.single k 1))
        simp [ouPosIncl, ouPosTCoact, ouConjCoact]⟩
    exact TauCeti.Comodule.tensorCoact_natural f incl

private lemma normUCochainsProj_coact (M : BMod R) (n : ℕ) :
    letI := uCochainsTComodule R M n; letI := normUCochainsTComodule R M n
    TensorProduct.map (normUCochainsProj R M n) LinearMap.id ∘ₗ TauCeti.Comodule.coact (R := R) (C := OT R) =
      TauCeti.Comodule.coact (R := R) (C := OT R) ∘ₗ normUCochainsProj R M n := by
  induction n with
  | zero =>
    let _ := uCochainsTComodule R M 0; let _ := normUCochainsTComodule R M 0
    refine LinearMap.ext fun x ↦ ?_
    have hid : TensorProduct.map (normUCochainsProj R M 0) (LinearMap.id (R := R) (M := OT R)) =
      LinearMap.id := TensorProduct.ext' fun _ _ ↦ rfl
    simp only [LinearMap.comp_apply, hid]; rfl
  | succ n ih =>
    let _ := uCochainsTComodule R M n; let _ := normUCochainsTComodule R M n
    let _ := ouConjComodule R; let _ := ouPosTComodule R
    let _ := uCochainsTComodule R M (n + 1); let _ := normUCochainsTComodule R M (n + 1)
    let f : TauCeti.Comodule.Hom R (OT R) _ (normUCochains R M n) := ⟨normUCochainsProj R M n, ih⟩
    let proj : TauCeti.Comodule.Hom R (OT R) (OU R) (ouPos R) :=
      ⟨ouPosProj R, (ouBasis R).ext fun k ↦ by
        change TensorProduct.map (ouPosProj R) LinearMap.id (ouConjCoact R (ouBasis R k)) =
          ouPosTCoact R (ouPosProj R (ouBasis R k))
        cases k <;> simp [ouPosProj, ouConjCoact, ouPosTCoact]⟩
    exact TauCeti.Comodule.tensorCoact_natural f proj

lemma torusIntegral_one : torusIntegral R 1 = 1 := by simp [torusIntegral]

lemma fixedMap_exact_of_surj {X Y : Type u} [AddCommGroup X] [Module R X]
    [TauCeti.Comodule R (OT R) X] [AddCommGroup Y] [Module R Y] [TauCeti.Comodule R (OT R) Y]
    (f : TauCeti.Comodule.Hom R (OT R) X Y)
    (y : TauCeti.Comodule.fixedSubcomodule R (OT R) Y) (hx : ∃ x : X, f x = y.1) :
    ∃ x : TauCeti.Comodule.fixedSubcomodule R (OT R) X, f.fixedMap x = y := by
  obtain ⟨x, hx⟩ := hx
  refine ⟨⟨tAvg R X x, tAvg_mem_fixedSubcomodule R X x⟩, Subtype.ext ?_⟩
  rw [TauCeti.Comodule.Hom.fixedMap_apply]
  change f (TauCeti.Comodule.coactComponent (M := X) (torusIntegral R) x) = y.1
  rw [f.map_coactComponent (torusIntegral R) x, hx]
  exact ((isLeftCointegral_torusIntegral R).isProj_coactComponent (torusIntegral_one R) Y).map_id y.1 y.2

/-- Positive-degree exactness of `C•(U, N ⊗ O(B))^T` on cofree `B`-comodules. -/
theorem exactAt_uCochainComplexTInv_cofree (N : ModuleCat.{u} R) (n : ℕ) :
    (uCochainComplexTInv R ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  let M := (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R M (n + 1)
  obtain ⟨e⟩ := resU_cofree_iso_cofree R N
  have hd (k : ℕ) : ((uCochainComplexTInv R M).d k (k + 1)).hom =
      (TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) k).restrict
        (fun x hx ↦ uD_mapsTo_tFixed R M k ⟨x, hx⟩) := by
    dsimp only [uCochainComplexTInv]; simp only [CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
  intro z hz
  change ((uCochainComplexTInv R M).d (n + 1) (n + 2)).hom z = 0 at hz
  change ∃ w : uCochainsTInv R M n, ((uCochainComplexTInv R M).d n (n + 1)).hom w = z
  rw [hd (n + 1)] at hz; rw [hd n]
  obtain ⟨w, hw⟩ := fixedMap_exact_of_surj R ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n,
    uD_coact R M n⟩ z ⟨contractedU R e n z.1, d_contractedU_of_cocycle R e n z.1 (congrArg Subtype.val hz)⟩
  exact ⟨w, Subtype.ext <| (TauCeti.Comodule.Hom.fixedMap_apply _ w).symm.trans (congrArg Subtype.val hw)⟩

/-- Positive-degree exactness of `C̄•(U, N ⊗ O(B))^T` on cofree `B`-comodules. -/
theorem exactAt_normUCochainComplexTInv_cofree (N : ModuleCat.{u} R) (n : ℕ) :
    (normUCochainComplexTInv R
      ((TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N)).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n + 1) (n + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  let M := (TauCeti.ComoduleCat.cofreeFunctor R (OB R)).obj N
  let _ := normUCochainsTComodule R M n; let _ := normUCochainsTComodule R M (n + 1)
  let _ := uCochainsTComodule R M n; let _ := uCochainsTComodule R M (n + 1)
  let normUDHom : TauCeti.Comodule.Hom R (OT R) (normUCochains R M n) (normUCochains R M (n + 1)) :=
    TauCeti.Comodule.Hom.comp ⟨normUCochainsProj R M (n + 1), normUCochainsProj_coact R M (n + 1)⟩
      (TauCeti.Comodule.Hom.comp ⟨TauCeti.Comodule.Cohomology.d R (OU R) ((resU R).obj M) n,
        uD_coact R M n⟩ ⟨normUCochainsIncl R M n, normUCochainsIncl_coact R M n⟩)
  have hd (k : ℕ) : ((normUCochainComplexTInv R M).d k (k + 1)).hom =
      (normUD R M k).restrict (fun x hx ↦ normUD_mapsTo_tFixed R M k ⟨x, hx⟩) := by
    dsimp only [normUCochainComplexTInv]; simp only [CochainComplex.of_d, ModuleCat.hom_ofHom]; rfl
  intro z hz
  change ((normUCochainComplexTInv R M).d (n + 1) (n + 2)).hom z = 0 at hz
  change ∃ w : normUCochainsTInv R M n, ((normUCochainComplexTInv R M).d n (n + 1)).hom w = z
  rw [hd (n + 1)] at hz; rw [hd n]
  obtain ⟨w, hw⟩ := fixedMap_exact_of_surj R normUDHom z
    (exactAt_normUCochains_cofree R N n z.1 (congrArg Subtype.val hz))
  exact ⟨w, Subtype.ext <| (TauCeti.Comodule.Hom.fixedMap_apply _ w).symm.trans (congrArg Subtype.val hw)⟩


end RationalGL2
