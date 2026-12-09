module

public import Lib.General.Groups.RationalGL2.BorelCupSurjection
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper1
public import Lib.General.Groups.RationalGL2.BorelInvariantsRPolyHelper2
import Mathlib.Tactic.HaveI
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Helper part 3 for `BorelInvariantsRPoly`
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct

namespace RationalGL2

namespace BorelInvariantsRPolyHelper

universe u

section

variable (R₀ : Type) [CommRing R₀] [Module.Free ℤ R₀]

lemma bTwistTwistIso_nat (R : Type u) [CommRing R] {M N : BMod R} (f : M ⟶ N)
    (a b : ℤ) :
    bTwistMap R (bTwistMap R f a) b ≫ (bTwistTwistIso R N a b).hom =
      (bTwistTwistIso R M a b).hom ≫ bTwistMap R f (a + b) := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => erw [map_add, map_add, hu, hv]
  | tmul y c₂ =>
    induction y using TensorProduct.inductionOn with
    | add u v hu hv => erw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
    | tmul m c₁ => rfl

noncomputable def bTwistZeroIso (R : Type u) [CommRing R] (M : BMod R) :
    bTwist R M 0 ≅ M := by
  letI : TauCeti.Comodule R (OB R) (M ⊗[R] charModule R 0 (-0)) :=
    TauCeti.Comodule.tensor R (OB R) M (charModule R 0 (-0))
  let e : tensorBObj R M (charModule R 0 (-0)) ≃ₗ[R] M := TensorProduct.rid R M
  refine TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := OB R)
    (M := tensorBObj R M (charModule R 0 (-0))) (N := M) e
    (TensorProduct.ext' fun m c ↦ ?_)
  let r : R := c
  have hec : e (m ⊗ₜ[R] c) = r • m := TensorProduct.rid_tmul m r
  have hc : TauCeti.Comodule.coact (R := R) (C := OB R)
      (M := tensorBObj R M (charModule R 0 (-0))) (m ⊗ₜ[R] c) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
        (TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m ⊗ₜ[R] (c ⊗ₜ[R] (1 : OB R))) := by
    erw [TauCeti.Comodule.tensorCoact_tmul, TauCeti.Comodule.groupLike_coact_apply]
    simp [weightChar_zero, GroupLike.val_one]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hec, hc, map_smul]
  generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := M) m = zm
  induction zm using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.add_tmul, map_add, smul_add] at hu hv ⊢; rw [hu, hv]
  | tmul m' g =>
    simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, mul_one, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe]
    change (r • m') ⊗ₜ[R] g = r • (m' ⊗ₜ[R] g)
    exact (TensorProduct.smul_tmul' r m' g).symm

lemma bTwistZeroIso_nat (R : Type u) [CommRing R] {M N : BMod R} (f : M ⟶ N) :
    bTwistMap R f 0 ≫ (bTwistZeroIso R N).hom = (bTwistZeroIso R M).hom ≫ f := by
  refine TauCeti.Comodule.Hom.ext fun x ↦ ?_
  have h1 : ∀ (m : M) (c : charModule R 0 (-0)),
      (bTwistMap R f 0 ≫ (bTwistZeroIso R N).hom)
          ((m ⊗ₜ[R] c : M ⊗[R] charModule R 0 (-0)) : bTwist R M 0) =
      ((bTwistZeroIso R M).hom ≫ f)
          ((m ⊗ₜ[R] c : M ⊗[R] charModule R 0 (-0)) : bTwist R M 0) := fun m c ↦ by
    let r : R := c
    calc (bTwistMap R f 0 ≫ (bTwistZeroIso R N).hom)
          ((m ⊗ₜ[R] c : M ⊗[R] charModule R 0 (-0)) : bTwist R M 0)
        = (TensorProduct.rid R N) (f m ⊗ₜ[R] r) := rfl
      _ = r • f m := TensorProduct.rid_tmul (f m) r
      _ = f (r • m) := (map_smul f.toLinearMap r m).symm
      _ = f ((TensorProduct.rid R M) (m ⊗ₜ[R] r)) :=
        congrArg f.toLinearMap (TensorProduct.rid_tmul m r).symm
  induction x using TensorProduct.inductionOn with
  | add u v hu hv => erw [map_add, map_add, hu, hv]
  | tmul m c => exact h1 m c

noncomputable def rPolyEmptyIso (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) :
    (resB R).obj (matrixCoordExtObj R R₀ r) ≅ rPolyBMod R R₀ r ∅ := by
  have hbot : bIdeal R₀ (∅ : Finset (Fin r)) = ⊥ := by simp [bIdeal]
  let invAlg : rPolyRing R₀ r ∅ →ₐ[R₀] matrixCoordRing R₀ r :=
    Ideal.Quotient.liftₐ (bIdeal R₀ ∅) (AlgHom.id R₀ _) (fun x hx ↦ by rw [hbot] at hx; exact hx)
  let e : matrixCoordRing R₀ r ≃ₗ[R] rPolyRing R₀ r ∅ :=
    { toLinearMap := ((rPolyMk R₀ ∅).restrictScalars R).toLinearMap
      invFun := (invAlg.restrictScalars R).toLinearMap
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by induction y using Submodule.Quotient.induction_on with | _ p => rfl }
  exact TauCeti.ComoduleCat.isoOfLinearEquiv R (OB R) e (rPolyMkBHom R R₀ ∅).map_coact

noncomputable def gl2MulInv (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} (a : gl2Fixed R (matrixCoordExtObj R R₀ r)) :
    matrixCoordExtObj R R₀ r ⟶ matrixCoordExtObj R R₀ r :=
  let a' : matrixCoordRing R₀ r := a.1
  let mulLin : matrixCoordRing R₀ r →ₗ[R] matrixCoordRing R₀ r := LinearMap.mulLeft R a'
  { toLinearMap := mulLin
    map_coact := LinearMap.ext fun (p : matrixCoordRing R₀ r) ↦ by
      have ha : matrixCoordCoactAlgHom R R₀ r a' = a' ⊗ₜ[R] (1 : OGL2 R) :=
        (TauCeti.Comodule.mem_fixedSubcomodule (M := matrixCoordExtObj R R₀ r)).mp a.2
      change TensorProduct.map mulLin LinearMap.id (matrixCoordCoactAlgHom R R₀ r p) =
        matrixCoordCoactAlgHom R R₀ r (a' * p)
      rw [map_mul, ha]
      generalize matrixCoordCoactAlgHom R R₀ r p = z
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add, mul_add, hu, hv]
      | tmul q g =>
        simp only [TensorProduct.map_tmul, LinearMap.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul]; rfl }

noncomputable def trivTensorRPolyIso (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) (S : Finset (Fin r)) :
    tensorB R ((resB R).obj (trivialGL2 R)) (rPolyBMod R R₀ r S) ≅ rPolyBMod R R₀ r S := by
  letI : TauCeti.Comodule R (OB R) ((resB R).obj (trivialGL2 R) ⊗[R] rPolyBMod R R₀ r S) :=
    TauCeti.Comodule.tensor R (OB R) ((resB R).obj (trivialGL2 R)) (rPolyBMod R R₀ r S)
  let e : tensorBObj R ((resB R).obj (trivialGL2 R)) (rPolyBMod R R₀ r S) ≃ₗ[R]
      rPolyBMod R R₀ r S :=
    TensorProduct.lid R (rPolyRing R₀ r S)
  refine TauCeti.ComoduleCat.isoOfLinearEquiv (R := R) (C := OB R)
    (M := tensorBObj R ((resB R).obj (trivialGL2 R)) (rPolyBMod R R₀ r S))
    (N := rPolyBMod R R₀ r S) e (TensorProduct.ext' fun n p ↦ ?_)
  let n₀ : R := n
  have hp1 : TauCeti.Comodule.coact (R := R) (C := OB R)
      (M := tensorBObj R ((resB R).obj (trivialGL2 R)) (rPolyBMod R R₀ r S)) (n ⊗ₜ[R] p) =
      TauCeti.Comodule.tensorCombine (R := R) (C := OB R)
        ((TauCeti.Comodule.coact (R := R) (C := OB R)
          (M := (resB R).obj (trivialGL2 R)) n) ⊗ₜ[R]
          (TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r S) p)) := by
    erw [TauCeti.Comodule.tensorCoact_tmul]
  have hn : TauCeti.Comodule.coact (R := R) (C := OB R)
      (M := (resB R).obj (trivialGL2 R)) n = n ⊗ₜ[R] (1 : OB R) := by
    let n' : trivialGL2 R := n
    change (gl2ToB R).hom.toLinearMap.lTensor (trivialGL2 R)
        (TauCeti.Comodule.coact (R := R) (C := OGL2 R) (M := trivialGL2 R) n') = _
    rw [trivialGL2_coact, LinearMap.lTensor_tmul]
    change n' ⊗ₜ[R] (gl2ToB R).hom (1 : OGL2 R) = _
    rw [map_one]; rfl
  have he : e (n ⊗ₜ[R] p) = n₀ • p := TensorProduct.lid_tmul p n₀
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hp1, hn, he, map_smul]
  generalize TauCeti.Comodule.coact (R := R) (C := OB R) (M := rPolyBMod R R₀ r S) p = zp
  induction zp using TensorProduct.inductionOn with
  | add u v hu hv => simp only [TensorProduct.tmul_add, map_add, smul_add] at hu hv ⊢; rw [hu, hv]
  | tmul p' g =>
    simp only [TauCeti.Comodule.tensorCombine_tmul_tmul, one_mul, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_coe]
    change (n₀ • p') ⊗ₜ[R] g = n₀ • (p' ⊗ₜ[R] g)
    exact (TensorProduct.smul_tmul' n₀ p' g).symm

lemma isGoodIntModule_trivial : IsGoodIntModule (trivialGL2 ℤ) := by
  refine ⟨inferInstanceAs (Module.Flat ℤ ℤ), Unit, inferInstance, fun _ ↦ trivialGL2 ℤ,
    fun _ ↦ 𝟙 _, fun _ ↦ Function.injective_id, ?_, fun _ ↦ isGoodFiniteIntModule_basic.1⟩
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr ⟨?_, ?_⟩
  · intro i; simp
  · rw [show (fun _ : Unit ↦ LinearMap.range (toGL2LinearMap ℤ (𝟙 (trivialGL2 ℤ)))) =
      fun _ ↦ ⊤ from funext fun _ ↦ by
        rw [show toGL2LinearMap ℤ (𝟙 (trivialGL2 ℤ)) = LinearMap.id from rfl, LinearMap.range_id]]
    exact iSup_const

lemma rPolyBMod_eqToHom_mk (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) (p : matrixCoordRing R₀ r) :
    (eqToHom (congrArg (rPolyBMod R R₀ r) h)) (rPolyMk R₀ A p) = rPolyMk R₀ B p := by
  subst h; rfl

lemma rPolyBMod_eqToIso_fixedMap (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r : ℕ} {A B : Finset (Fin r)} (h : A = B) (x : rPolyRing R₀ r A)
    (hx : (x : rPolyBMod R R₀ r A) ∈ borelFixed R (rPolyBMod R R₀ r A)) :
    (((eqToIso (congrArg (rPolyBMod R R₀ r) h)).hom.fixedMap
      ⟨(x : rPolyBMod R R₀ r A), hx⟩ : borelFixed R (rPolyBMod R R₀ r B)) :
      rPolyBMod R R₀ r B) =
      (eqToHom (congrArg (rPolyBMod R R₀ r) h)) (x : rPolyBMod R R₀ r A) :=
  TauCeti.Comodule.Hom.fixedMap_apply _ _

noncomputable def gl2Unit (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) : trivialGL2 R ⟶ matrixCoordExtObj R R₀ r :=
  { toLinearMap := Algebra.linearMap R (matrixCoordRing R₀ r)
    map_coact := LinearMap.ext fun (c : R) ↦ by
      change TensorProduct.map (Algebra.linearMap R (matrixCoordRing R₀ r)) LinearMap.id
          (c ⊗ₜ[R] (1 : OGL2 R)) =
        matrixCoordCoactAlgHom R R₀ r (algebraMap R (matrixCoordRing R₀ r) c)
      rw [TensorProduct.map_tmul, LinearMap.id_apply, AlgHom.commutes,
        Algebra.TensorProduct.algebraMap_apply]; rfl }

noncomputable def embMulInvShortComplexHom (R : Type u) [CommRing R]
    (R₀ : Type u) [CommRing R₀] [Algebra R R₀] {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂)
    (S₁ : Finset (Fin r₁)) (τ : Fin r₁) (a : gl2Fixed R (matrixCoordExtObj R R₀ r₂)) :
    rPolyInsertShortComplex R R₀ S₁ τ ⟶ rPolyInsertShortComplex R R₀ (S₁.map e) (e τ) where
  τ₁ := bTwistMap R (rPolyEmb R₀ R e S₁ ≫ rPolyMulInv R₀ R (S₁.map e) a) 1
  τ₂ := rPolyEmb R₀ R e S₁ ≫ rPolyMulInv R₀ R (S₁.map e) a
  τ₃ := rPolyEmb R₀ R e (insert τ S₁) ≫
    eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁)) ≫
    rPolyMulInv R₀ R (insert (e τ) (S₁.map e)) a
  comm₁₂ := TauCeti.Comodule.Hom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | add u v hu hv => erw [map_add, map_add, hu, hv]
    | tmul u c =>
      induction u using Submodule.Quotient.induction_on with | _ p =>
      let c₀ : R := c
      let a' : matrixCoordRing R₀ r₂ := a.1
      let lhs₁ : rPolyRing R₀ r₂ (S₁.map e) :=
        (rPolyEmb R₀ R e S₁) (((rPolyMk R₀ S₁ (matB R₀ τ)) *
          (c₀ • rPolyMk R₀ S₁ p) : rPolyRing R₀ r₁ S₁) : rPolyBMod R R₀ r₁ S₁)
      have hemb : lhs₁ =
          rPolyMk R₀ (S₁.map e) (matB R₀ (e τ)) *
            (c₀ • rPolyMk R₀ (S₁.map e) (matrixCoordEmbAlgHom R₀ e p)) := by
        change rPolyMk R₀ (S₁.map e) (matrixCoordEmbAlgHom R₀ e (matB R₀ τ * (c₀ • p))) = _
        rw [map_mul, show matrixCoordEmbAlgHom R₀ e (c₀ • p) =
          c₀ • matrixCoordEmbAlgHom R₀ e p from
          ((matrixCoordEmbAlgHom R₀ e).restrictScalars R).toLinearMap.map_smul c₀ p]
        rw [map_mul, show rPolyMk R₀ (S₁.map e) (c₀ • matrixCoordEmbAlgHom R₀ e p) =
          c₀ • rPolyMk R₀ (S₁.map e) (matrixCoordEmbAlgHom R₀ e p) from
          ((rPolyMk R₀ (S₁.map e)).restrictScalars R).toLinearMap.map_smul c₀ _]
        have hmB : matrixCoordEmbAlgHom R₀ e (matB R₀ τ) = matB R₀ (e τ) := by
          show matrixCoordEmbAlgHom R₀ e (MvPolynomial.X (τ, 0, 1)) = MvPolynomial.X (e τ, 0, 1)
          simp [matrixCoordEmbAlgHom]
        rw [hmB]
      change (rPolyMk R₀ (S₁.map e) (matB R₀ (e τ))) *
          (c₀ • (rPolyMk R₀ (S₁.map e) a' *
            rPolyMk R₀ (S₁.map e) (matrixCoordEmbAlgHom R₀ e p))) =
        (rPolyMk R₀ (S₁.map e) a') * lhs₁
      simp only [hemb, Algebra.mul_smul_comm]; rw [mul_left_comm]
  comm₂₃ := TauCeti.Comodule.Hom.ext fun x ↦ by
    induction x using Submodule.Quotient.induction_on with | _ p =>
    let a' : matrixCoordRing R₀ r₂ := a.1
    let rhs₁ : rPolyRing R₀ r₂ (insert (e τ) (S₁.map e)) :=
      (eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_insert e τ S₁)))
        (rPolyMk R₀ ((insert τ S₁).map e) (matrixCoordEmbAlgHom R₀ e p))
    change rPolyMk R₀ (insert (e τ) (S₁.map e)) (a' * matrixCoordEmbAlgHom R₀ e p) =
      rPolyMk R₀ (insert (e τ) (S₁.map e)) a' * rhs₁
    have hrhs : rhs₁ =
        rPolyMk R₀ (insert (e τ) (S₁.map e)) (matrixCoordEmbAlgHom R₀ e p) :=
      rPolyBMod_eqToHom_mk R R₀ (Finset.map_insert e τ S₁) _
    rw [hrhs, map_mul]

noncomputable def bCohomologyIso (R : Type u) [CommRing R] {M N : BMod R}
    (e : M ≅ N) (j : ℕ) : borelCohomology R M j ≃ₗ[R] borelCohomology R N j :=
  ((borelCohomologyFunctor R j).mapIso e).toLinearEquiv

noncomputable def gl2H0ToFixed (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) (a₀ : gl2Cohomology R (matrixCoordExtObj R R₀ r) 0) :
    gl2Fixed R (matrixCoordExtObj R R₀ r) :=
  (TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R) _).hom a₀

noncomputable def gl2MulL (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) :
    gl2Cohomology R (matrixCoordExtObj R R₀ r) 0 →+
      (matrixCoordExtObj R R₀ r ⟶ matrixCoordExtObj R R₀ r) where
  toFun a₀ := gl2MulInv R R₀ (gl2H0ToFixed R R₀ r a₀)
  map_zero' := TauCeti.Comodule.Hom.ext fun (p : matrixCoordRing R₀ r) ↦ by
    let a0 : matrixCoordRing R₀ r := (gl2H0ToFixed R R₀ r 0).1
    have h0 : a0 = 0 := by
      change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
        (matrixCoordExtObj R R₀ r)).hom 0).1 = 0
      rw [map_zero]; rfl
    change a0 * p = 0
    rw [h0, zero_mul]
  map_add' a₀ b₀ := TauCeti.Comodule.Hom.ext fun (p : matrixCoordRing R₀ r) ↦ by
    let aab : matrixCoordRing R₀ r := (gl2H0ToFixed R R₀ r (a₀ + b₀)).1
    let aa : matrixCoordRing R₀ r := (gl2H0ToFixed R R₀ r a₀).1
    let ab : matrixCoordRing R₀ r := (gl2H0ToFixed R R₀ r b₀).1
    have hadd : aab = aa + ab := by
      change ((TauCeti.Comodule.Cohomology.cohomologyZeroIso R (OGL2 R)
        (matrixCoordExtObj R R₀ r)).hom (a₀ + b₀)).1 = _
      rw [map_add]; rfl
    change aab * p = aa * p + ab * p
    rw [hadd, add_mul]

lemma gl2Unit_mulL_eq (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂)
    (a₀ : gl2Cohomology R (matrixCoordExtObj R R₀ r₂) 0) :
    gl2Unit R R₀ r₁ ≫ matrixCoordEmbHom R₀ R e ≫ gl2MulL R R₀ r₂ a₀ =
      (trivialHomEquivFixed R (matrixCoordExtObj R R₀ r₂)).symm
        (gl2H0ToFixed R R₀ r₂ a₀) := by
  refine TauCeti.Comodule.Hom.ext fun (n : R) ↦ ?_
  let f1 := (gl2Unit R R₀ r₁ ≫ matrixCoordEmbHom R₀ R e ≫ gl2MulL R R₀ r₂ a₀).toLinearMap
  let f2 := ((trivialHomEquivFixed R (matrixCoordExtObj R R₀ r₂)).symm
    (gl2H0ToFixed R R₀ r₂ a₀)).toLinearMap
  let oneT : trivialGL2 R := (1 : R)
  let a' : matrixCoordRing R₀ r₂ := (gl2H0ToFixed R R₀ r₂ a₀).1
  have h1 : f1 oneT = a' := by
    change a' * matrixCoordEmbAlgHom R₀ e (algebraMap R (matrixCoordRing R₀ r₁) 1) = a'
    rw [map_one, map_one, mul_one]
  have h2 : f2 oneT = a' :=
    trivialHomEquivFixed_symm_one R (matrixCoordExtObj R R₀ r₂) (gl2H0ToFixed R R₀ r₂ a₀)
  let n' : trivialGL2 R := n
  have hn : n' = n • oneT := (smul_eq_mul n 1).trans (mul_one n) |>.symm
  change f1 n' = f2 n'
  rw [hn, map_smul, map_smul, h1, h2]

lemma my_intTensorLift_tmul {A B C : Type*} [AddCommGroup A] [mA : Module ℤ A]
    [AddCommGroup B] [mB : Module ℤ B] [AddCommGroup C] [mC : Module ℤ C]
    (f : A → B → C)
    (haddL : ∀ a₁ a₂ b, f (a₁ + a₂) b = f a₁ b + f a₂ b)
    (haddR : ∀ a b₁ b₂, f a (b₁ + b₂) = f a b₁ + f a b₂)
    (a : A) (b : B) :
    intTensorLift f haddL haddR (a ⊗ₜ[ℤ] b) = f a b := by
  have hA : mA = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  have hB : mB = AddCommGroup.toIntModule B := Subsingleton.elim _ _
  have hC : mC = AddCommGroup.toIntModule C := Subsingleton.elim _ _
  subst hA; subst hB; subst hC
  exact TensorProduct.lift.tmul a b

lemma rPolyEmptyIso_hom_apply (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] (r : ℕ) (p : matrixCoordRing R₀ r) :
    (rPolyEmptyIso R R₀ r).hom (p : (resB R).obj (matrixCoordExtObj R R₀ r)) =
      (rPolyMk R₀ ∅ p : rPolyBMod R R₀ r ∅) := rfl

lemma bTwistMap_comp (R : Type u) [CommRing R] {M N P : BMod R} (f : M ⟶ N) (g : N ⟶ P)
    (j : ℤ) : bTwistMap R (f ≫ g) j = bTwistMap R f j ≫ bTwistMap R g j :=
  TauCeti.Comodule.Hom.ext (LinearMap.congr_fun
    (TensorProduct.ext' (M := M) (N := charModule R j (-j)) fun _ _ ↦ rfl))

lemma twistBModuleMap_eq_bTwistMap (R : Type u) [CommRing R] {V W : GL2Mod R}
    (f : V ⟶ W) (j : ℤ) :
    twistBModuleMap R f j = bTwistMap R ((resB R).map f) j := rfl

lemma rPolyEmptyIso_base_comm (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂)
    (a : gl2Fixed R (matrixCoordExtObj R R₀ r₂)) :
    (resB R).map (matrixCoordEmbHom R₀ R e ≫ gl2MulInv R R₀ a) ≫
      (rPolyEmptyIso R R₀ r₂).hom ≫
        eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_empty (f := e)).symm) =
    (rPolyEmptyIso R R₀ r₁).hom ≫ rPolyEmb R₀ R e (∅ : Finset (Fin r₁)) ≫
      rPolyMulInv R₀ R ((∅ : Finset (Fin r₁)).map e) a := by
  refine TauCeti.Comodule.Hom.ext fun (p : matrixCoordRing R₀ r₁) ↦ ?_
  let a' : matrixCoordRing R₀ r₂ := a.1
  change eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_empty (f := e)).symm)
      ((rPolyEmptyIso R R₀ r₂).hom
        ((a' * matrixCoordEmbAlgHom R₀ e p : matrixCoordRing R₀ r₂) :
          (resB R).obj (matrixCoordExtObj R R₀ r₂))) =
    (rPolyMulInv R₀ R ((∅ : Finset (Fin r₁)).map e) a)
      ((rPolyEmb R₀ R e (∅ : Finset (Fin r₁))) ((rPolyEmptyIso R R₀ r₁).hom
        (p : (resB R).obj (matrixCoordExtObj R R₀ r₁))))
  rw [rPolyEmptyIso_hom_apply, rPolyEmptyIso_hom_apply,
    rPolyBMod_eqToHom_mk R R₀ (Finset.map_empty (f := e)).symm]
  change rPolyMk R₀ ((∅ : Finset (Fin r₁)).map e) (a' * matrixCoordEmbAlgHom R₀ e p) =
    rPolyMk R₀ ((∅ : Finset (Fin r₁)).map e) a' *
      rPolyMk R₀ ((∅ : Finset (Fin r₁)).map e) (matrixCoordEmbAlgHom R₀ e p)
  rw [map_mul]

lemma rPolyEmptyIso_comm (R : Type u) [CommRing R] (R₀ : Type u) [CommRing R₀]
    [Algebra R R₀] {r₁ r₂ : ℕ} (e : Fin r₁ ↪ Fin r₂) (j : ℕ)
    (a : gl2Fixed R (matrixCoordExtObj R R₀ r₂)) :
    twistBModuleMap R (matrixCoordEmbHom R₀ R e ≫ gl2MulInv R R₀ a) (j : ℤ) ≫
      bTwistMap R ((rPolyEmptyIso R R₀ r₂).hom ≫
        eqToHom (congrArg (rPolyBMod R R₀ r₂) (Finset.map_empty (f := e)).symm)) (j : ℤ) =
    bTwistMap R (rPolyEmptyIso R R₀ r₁).hom (j : ℤ) ≫
      bTwistMap R (rPolyEmb R₀ R e (∅ : Finset (Fin r₁)) ≫
        rPolyMulInv R₀ R ((∅ : Finset (Fin r₁)).map e) a) (j : ℤ) := by
  have htw := congrArg (fun φ ↦ bTwistMap R φ (j : ℤ)) (rPolyEmptyIso_base_comm R R₀ e a)
  rw [bTwistMap_comp] at htw
  conv_rhs at htw => rw [bTwistMap_comp]
  rw [twistBModuleMap_eq_bTwistMap]
  exact htw

end

end BorelInvariantsRPolyHelper

end RationalGL2
