module

public import Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula.BoundedComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.FreeShortExact
import Mathlib.Tactic.Lemma

/-!
# Canonical Determinant Isomorphism of a Bounded Complex over a Field

For a bounded cochain complex `C : BoundedComplex K N` (`0 → C 0 → ... → C (N-1) → 0`) of
finite-dimensional vector spaces over a field `K`:
1. `evenTensor` / `oddTensor`: recursive tensor products over even / odd degrees `< m` (bundled
   in `ModuleCat R` so `AddCommGroup` and `Module R` instances are automatic).
2. `fieldShortExactDetIso`: canonical basis-independent isomorphism
   `detLine K M ⊗[K] detLine K P ≃ₗ[K] detLine K N` for any short exact sequence `0 → M → N → P → 0`.
3. `complexDetIso`: canonical isomorphism
   `evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N ≃ₗ[K]
    oddTensor K (detC C) N ⊗[K] evenTensor K (detH C) N`.
4. `cancelRightTensorEquiv`: cancels a 1-dimensional tensor factor `L` from `X ⊗[K] L ≃ₗ[K] Y ⊗[K] L`
   independently of any basis of `L`.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula

/-! ### 1. Alternating Tensor Products (Bundled in `ModuleCat R`) -/

/-- Tensor product of `F k` over even `k < n`, bundled as an object of `ModuleCat.{0} R`. -/
def evenTensor (R : Type) [CommRing R] (F : ℕ → Type)
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | k + 1 => if Even k then ModuleCat.of R (evenTensor R F k ⊗[R] F k) else evenTensor R F k

/-- Tensor product of `F k` over odd `k < n`, bundled as an object of `ModuleCat.{0} R`. -/
def oddTensor (R : Type) [CommRing R] (F : ℕ → Type)
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] : ℕ → ModuleCat.{0} R
  | 0 => ModuleCat.of R R
  | k + 1 => if Odd k then ModuleCat.of R (oddTensor R F k ⊗[R] F k) else oddTensor R F k

/-- Element of `evenTensor R F n` formed from a family `v : ∀ k, F k`. -/
def evenTensorVec (R : Type) [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) :
    ∀ n, evenTensor R F n
  | 0 => (1 : R)
  | k + 1 => by dsimp only [evenTensor]; split_ifs; exacts [evenTensorVec R v k ⊗ₜ[R] v k, evenTensorVec R v k]

/-- Element of `oddTensor R F n` formed from a family `v : ∀ k, F k`. -/
def oddTensorVec (R : Type) [CommRing R] {F : ℕ → Type}
    [∀ k, AddCommGroup (F k)] [∀ k, Module R (F k)] (v : ∀ k, F k) :
    ∀ n, oddTensor R F n
  | 0 => (1 : R)
  | k + 1 => by dsimp only [oddTensor]; split_ifs; exacts [oddTensorVec R v k ⊗ₜ[R] v k, oddTensorVec R v k]

/-! ### 3. Top Exterior Power & Short Exact Determinant over a Field -/

/-- Top exterior power `⋀[K]^(finrank K M) M` of a `K`-vector space. -/
abbrev detLine (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module K M] : Type :=
  ⋀[K]^(Module.finrank K M) M

/-- Cast `⋀[K]^n M ≃ₗ[K] ⋀[K]^m M` along `h : n = m`. -/
def exteriorPowerCongr (K : Type) [CommRing K] (M : Type) [AddCommGroup M] [Module K M]
    {n m : ℕ} (h : n = m) : (⋀[K]^n M) ≃ₗ[K] (⋀[K]^m M) :=
  LinearEquiv.ofEq _ _ (congrArg (fun k ↦ ⋀[K]^k M) h)

@[simp]
lemma exteriorPowerCongr_ιMulti {K M : Type} [CommRing K] [AddCommGroup M] [Module K M]
    {n m : ℕ} (h : n = m) (v : Fin n → M) :
    exteriorPowerCongr K M h (exteriorPower.ιMulti K n v) =
      exteriorPower.ιMulti K m (v ∘ finCongr h.symm) := by
  subst h; rfl

/-- Canonical basis-independent determinant iso for a short exact sequence over a field `K`. -/
def fieldShortExactDetIso {K M N P : Type} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    [AddCommGroup P] [Module K P] [Module.Finite K P]
    {f : M →ₗ[K] N} {q : N →ₗ[K] P}
    (hf : Function.Injective f) (he : Function.Exact f q) (hq : Function.Surjective q) :
    detLine K M ⊗[K] detLine K P ≃ₗ[K] detLine K N := by
  let bM := Module.finBasis K M
  let bP := Module.finBasis K P
  have hdim : Module.finrank K M + Module.finrank K P = Module.finrank K N := by
    have hr := LinearMap.finrank_range_add_finrank_ker q
    rw [LinearMap.range_eq_top.mpr hq, finrank_top, he.linearMap_ker_eq,
      LinearMap.finrank_range_of_inj hf, add_comm] at hr
    exact hr
  exact (TauCeti.exteriorPower.shortExactEquivOfBasis hf he hq bM bP).trans
    (exteriorPowerCongr K N hdim)

lemma fieldShortExactDetIso_tmul_ιMulti {K M N P : Type} [Field K]
    [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] [Module.Finite K N]
    [AddCommGroup P] [Module K P] [Module.Finite K P]
    {f : M →ₗ[K] N} {q : N →ₗ[K] P}
    (hf : Function.Injective f) (he : Function.Exact f q) (hq : Function.Surjective q)
    (v : Fin (Module.finrank K M) → M) (z : Fin (Module.finrank K P) → N)
    (hdim : Module.finrank K M + Module.finrank K P = Module.finrank K N) :
    fieldShortExactDetIso hf he hq
      (exteriorPower.ιMulti K _ v ⊗ₜ[K] exteriorPower.ιMulti K _ (q ∘ z)) =
      exteriorPower.ιMulti K _ (Fin.append (f ∘ v) z ∘ finCongr hdim.symm) := by
  dsimp only [fieldShortExactDetIso]
  rw [LinearEquiv.trans_apply, TauCeti.exteriorPower.shortExactEquivOfBasis_tmul_ιMulti,
    exteriorPowerCongr_ιMulti]

/-- Trivialization of `detLine K M` when `M` is `Subsingleton`. -/
def detLineSubsingletonEquiv {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [Subsingleton M] : detLine K M ≃ₗ[K] K :=
  (exteriorPowerCongr K M (Module.finrank_zero_of_subsingleton (R := K) (M := M))).trans
    (Module.Basis.empty (ι := Fin 0) (R := K) (M := M)).exteriorPowerTopEquiv

lemma detLineSubsingletonEquiv_ιMulti {K M : Type} [Field K] [AddCommGroup M] [Module K M]
    [Subsingleton M] (v : Fin (Module.finrank K M) → M) :
    detLineSubsingletonEquiv (K := K) (exteriorPower.ιMulti K _ v) = 1 := by
  dsimp only [detLineSubsingletonEquiv]
  rw [LinearEquiv.trans_apply, exteriorPowerCongr_ιMulti,
    Module.Basis.exteriorPowerTopEquiv_apply_ιMulti]
  have hfn : v ∘ finCongr (Module.finrank_zero_of_subsingleton (R := K) (M := M)).symm =
      ⇑(Module.Basis.empty (ι := Fin 0) (R := K) (M := M)) := funext finZeroElim
  rw [hfn]
  exact Module.Basis.det_self (Module.Basis.empty (ι := Fin 0) (R := K) (M := M))

/-! ### 4. Inductive Complex Determinant Isomorphism over a Field -/

section ComplexDet

variable {K : Type} [Field K] {N : ℕ} (C : BoundedComplex K N) [∀ k, Module.Finite K (C.obj k)]

/-- Determinant line of `C^k`. -/
abbrev detC (k : ℕ) : Type := detLine K (C.obj k)

/-- Determinant line of `H^k(C)`. -/
abbrev detH (k : ℕ) : Type := detLine K (C.H k)

/-- Determinant line of `B^k(C)`. -/
abbrev detB (k : ℕ) : Type := detLine K (C.B k)

/-- Combined degree-`k` iso `(det B^k ⊗ det H^k) ⊗ det B^{k+1} ≃ₗ[K] det C^k`. -/
def degreeDetIso (k : ℕ) :
    (detB C k ⊗[K] detH C k) ⊗[K] detB C (k + 1) ≃ₗ[K] detC C k :=
  (TensorProduct.congr
      (fieldShortExactDetIso (C.BToZ_injective k) (C.exact_BToZ_mkQ k) (Submodule.mkQ_surjective _))
      (LinearEquiv.refl K _)).trans
    (fieldShortExactDetIso Subtype.val_injective (C.exact_Z_dToB k) (C.dToB_surjective k))

/-- Step-`m` LHS of the inductive complex determinant iso. -/
def stepLhs (m : ℕ) : ModuleCat.{0} K :=
  if Even m then
    ModuleCat.of K ((evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ⊗[K] detB C m)
  else
    ModuleCat.of K (evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m)

/-- Step-`m` RHS of the inductive complex determinant iso. -/
def stepRhs (m : ℕ) : ModuleCat.{0} K :=
  if Odd m then
    ModuleCat.of K ((oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) ⊗[K] detB C m)
  else
    ModuleCat.of K (oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m)

/-- Linear equivalence induced by an equality of objects in `ModuleCat.{0} K`. -/
def castMod {M N : ModuleCat.{0} K} (h : M = N) : M ≃ₗ[K] N :=
  (CategoryTheory.eqToIso h).toLinearEquiv

/-- Linear equivalence `M ≃ₗ[K] N` from `ModuleCat.of K M = N`. -/
def castFromOf {M : Type} [AddCommGroup M] [Module K M] {N : ModuleCat.{0} K}
    (h : ModuleCat.of K M = N) : M ≃ₗ[K] N where
  toFun := castMod h
  invFun := (castMod h).symm
  left_inv := (castMod h).left_inv
  right_inv := (castMod h).right_inv
  map_add' := (castMod h).map_add'
  map_smul' := (castMod h).map_smul'

/-- Step-`m` canonical isomorphism `stepLhs C m ≃ₗ[K] stepRhs C m`. -/
def stepDetIso : ∀ m, stepLhs C m ≃ₗ[K] stepRhs C m
  | 0 =>
    have h0e : Even (0 : ℕ) := Nat.even_iff.mpr rfl
    have h0o : ¬ Odd (0 : ℕ) := Nat.not_odd_iff_even.mpr h0e
    haveI : Subsingleton (C.B 0) := inferInstanceAs (Subsingleton (⊥ : Submodule K (C.obj 0)))
    let eL : stepLhs C 0 ≃ₗ[K] ((K ⊗[K] K) ⊗[K] detB C 0) :=
      castMod (ite_eq_left_iff.mpr fun h ↦ absurd h0e h : stepLhs C 0 = ModuleCat.of K _)
    let eR : (K ⊗[K] K) ≃ₗ[K] stepRhs C 0 :=
      castMod (ite_eq_right_iff.mpr fun h ↦ absurd h h0o : stepRhs C 0 = ModuleCat.of K _).symm
    let e0 : ((K ⊗[K] K) ⊗[K] detB C 0) ≃ₗ[K] (K ⊗[K] K) :=
      (TensorProduct.congr (LinearEquiv.refl K _) (detLineSubsingletonEquiv (K := K))).trans
        (TensorProduct.rid K (K ⊗[K] K))
    eL.trans (e0.trans eR)
  | m + 1 =>
    let ih := stepDetIso m
    if hm : Even m then
      have hmO : ¬ Odd m := Nat.not_odd_iff_even.mpr hm
      have hm1O : Odd (m + 1) := hm.add_one
      have hm1E : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm1O
      let ih' : ((evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ⊗[K] detB C m) ≃ₗ[K]
          (oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) :=
        (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hm h : stepLhs C m = ModuleCat.of K _).symm).trans <|
          ih.trans (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hmO : stepRhs C m = ModuleCat.of K _))
      let eEvC : evenTensor K (detC C) (m + 1) ≃ₗ[K] (evenTensor K (detC C) m ⊗[K] detC C m) :=
        (castFromOf (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm)).symm
      let eOddH : oddTensor K (detH C) (m + 1) ≃ₗ[K] oddTensor K (detH C) m :=
        castMod (by dsimp only [oddTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hmO)
      let eSrc : stepLhs C (m + 1) ≃ₗ[K]
          ((evenTensor K (detC C) m ⊗[K] detC C m) ⊗[K] oddTensor K (detH C) m) :=
        (castFromOf (by dsimp only [stepLhs]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm1E).symm)).symm.trans
          (TensorProduct.congr eEvC eOddH)
      let eOddC : oddTensor K (detC C) m ≃ₗ[K] oddTensor K (detC C) (m + 1) :=
        castMod (by dsimp only [oddTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hmO).symm)
      let eEvH : (evenTensor K (detH C) m ⊗[K] detH C m) ≃ₗ[K] evenTensor K (detH C) (m + 1) :=
        castFromOf (by dsimp only [evenTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm h).symm)
      let eTgt : ((oddTensor K (detC C) m ⊗[K] (evenTensor K (detH C) m ⊗[K] detH C m)) ⊗[K]
            detB C (m + 1)) ≃ₗ[K] stepRhs C (m + 1) :=
        (TensorProduct.congr (TensorProduct.congr eOddC eEvH) (LinearEquiv.refl K _)).trans
          (castFromOf (by dsimp only [stepRhs]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm1O h).symm))
      let eStep := (TensorProduct.congr
          (TensorProduct.congr (LinearEquiv.refl K _) (degreeDetIso C m).symm)
          (LinearEquiv.refl K _)).trans <|
        (TensorProduct.assoc K _ _ _).trans <|
        (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _)).trans <|
        (TensorProduct.assoc K _ _ _).symm.trans <|
        (TensorProduct.assoc K _ _ _).symm.trans <|
        (TensorProduct.congr
          ((TensorProduct.assoc K _ _ _).symm.trans
            (TensorProduct.congr ih' (LinearEquiv.refl K _)))
          (LinearEquiv.refl K _)).trans <|
        TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _)
      eSrc.trans (eStep.trans eTgt)
    else
      have hmO : Odd m := Nat.not_even_iff_odd.mp hm
      have hm1E : Even (m + 1) := hmO.add_one
      have hm1O : ¬ Odd (m + 1) := Nat.not_odd_iff_even.mpr hm1E
      let ih' : (evenTensor K (detC C) m ⊗[K] oddTensor K (detH C) m) ≃ₗ[K]
          ((oddTensor K (detC C) m ⊗[K] evenTensor K (detH C) m) ⊗[K] detB C m) :=
        (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hm : stepLhs C m = ModuleCat.of K _).symm).trans <|
          ih.trans (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hmO h : stepRhs C m = ModuleCat.of K _))
      let eEvC : evenTensor K (detC C) (m + 1) ≃ₗ[K] evenTensor K (detC C) m :=
        castMod (by dsimp only [evenTensor]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hm)
      let eOddH : oddTensor K (detH C) (m + 1) ≃ₗ[K] (oddTensor K (detH C) m ⊗[K] detH C m) :=
        (castFromOf (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm)).symm
      let eSrc : stepLhs C (m + 1) ≃ₗ[K]
          ((evenTensor K (detC C) m ⊗[K] (oddTensor K (detH C) m ⊗[K] detH C m)) ⊗[K]
            detB C (m + 1)) :=
        (castFromOf (by dsimp only [stepLhs]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hm1E h).symm)).symm.trans
          (TensorProduct.congr (TensorProduct.congr eEvC eOddH) (LinearEquiv.refl K _))
      let eOddC : (oddTensor K (detC C) m ⊗[K] detC C m) ≃ₗ[K] oddTensor K (detC C) (m + 1) :=
        castFromOf (by dsimp only [oddTensor]; exact (ite_eq_left_iff.mpr fun h ↦ absurd hmO h).symm)
      let eEvH : evenTensor K (detH C) m ≃ₗ[K] evenTensor K (detH C) (m + 1) :=
        castMod (by dsimp only [evenTensor]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm).symm)
      let eTgt : ((oddTensor K (detC C) m ⊗[K] detC C m) ⊗[K] evenTensor K (detH C) m) ≃ₗ[K]
          stepRhs C (m + 1) :=
        (TensorProduct.congr eOddC eEvH).trans
          (castFromOf (by dsimp only [stepRhs]; exact (ite_eq_right_iff.mpr fun h ↦ absurd h hm1O).symm))
      let eStep := (TensorProduct.congr
          ((TensorProduct.assoc K _ _ _).symm.trans
            (TensorProduct.congr ih' (LinearEquiv.refl K _)))
          (LinearEquiv.refl K _)).trans <|
        (TensorProduct.congr (TensorProduct.assoc K _ _ _) (LinearEquiv.refl K _)).trans <|
        (TensorProduct.assoc K _ _ _).trans <|
        (TensorProduct.congr (LinearEquiv.refl K _) (degreeDetIso C m)).trans <|
        (TensorProduct.assoc K _ _ _).trans <|
        (TensorProduct.congr (LinearEquiv.refl K _) (TensorProduct.comm K _ _)).trans <|
        (TensorProduct.assoc K _ _ _).symm
      eSrc.trans (eStep.trans eTgt)

/-- **Canonical determinant isomorphism of a bounded complex over a field `K`:**
`(⨂_{k even} det C^k) ⊗ (⨂_{k odd} det H^k) ≃ₗ[K] (⨂_{k odd} det C^k) ⊗ (⨂_{k even} det H^k)`. -/
def complexDetIso :
    (evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N) ≃ₗ[K]
      (oddTensor K (detC C) N ⊗[K] evenTensor K (detH C) N) :=
  haveI : Subsingleton (C.B N) := by
    have := C.subsingleton_ge N le_rfl
    exact Subtype.val_injective.subsingleton
  if hN : Even N then
    have hNO : ¬ Odd N := Nat.not_odd_iff_even.mpr hN
    let e' : ((evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N) ⊗[K] detB C N) ≃ₗ[K]
        (oddTensor K (detC C) N ⊗[K] evenTensor K (detH C) N) :=
      (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hN h : stepLhs C N = ModuleCat.of K _).symm).trans <|
        (stepDetIso C N).trans
          (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hNO : stepRhs C N = ModuleCat.of K _))
    ((TensorProduct.rid K _).symm.trans
      (TensorProduct.congr (LinearEquiv.refl K _) (detLineSubsingletonEquiv (K := K)).symm)).trans e'
  else
    have hNO : Odd N := Nat.not_even_iff_odd.mp hN
    let e' : (evenTensor K (detC C) N ⊗[K] oddTensor K (detH C) N) ≃ₗ[K]
        ((oddTensor K (detC C) N ⊗[K] evenTensor K (detH C) N) ⊗[K] detB C N) :=
      (castMod (ite_eq_right_iff.mpr fun h ↦ absurd h hN : stepLhs C N = ModuleCat.of K _).symm).trans <|
        (stepDetIso C N).trans
          (castMod (ite_eq_left_iff.mpr fun h ↦ absurd hNO h : stepRhs C N = ModuleCat.of K _))
    e'.trans ((TensorProduct.congr (LinearEquiv.refl K _)
      (detLineSubsingletonEquiv (K := K))).trans (TensorProduct.rid K _))

end ComplexDet

/-! ### 5. Basis-Independent Cancellation of a 1-Dimensional Tensor Factor -/

/-- Cancels a 1-dimensional `K`-vector space `L` from `e : X ⊗[K] L ≃ₗ[K] Y ⊗[K] L`. -/
def cancelRightTensorEquiv {K X Y L : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup L] [Module K L] (hL : Module.finrank K L = 1)
    (e : X ⊗[K] L ≃ₗ[K] Y ⊗[K] L) : X ≃ₗ[K] Y :=
  letI : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let eL : L ≃ₗ[K] K := (Module.finBasisOfFinrankEq K L hL).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) K K)
  (TensorProduct.rid K X).symm.trans <|
    (TensorProduct.congr (LinearEquiv.refl K X) eL.symm).trans <|
      e.trans <|
        (TensorProduct.congr (LinearEquiv.refl K Y) eL).trans (TensorProduct.rid K Y)

lemma cancelRightTensorEquiv_tmul {K X Y L : Type} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup L] [Module K L] (hL : Module.finrank K L = 1)
    (e : X ⊗[K] L ≃ₗ[K] Y ⊗[K] L) (x : X) (v : L) :
    e (x ⊗ₜ[K] v) = cancelRightTensorEquiv hL e x ⊗ₜ[K] v := by
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  let eL : L ≃ₗ[K] K := (Module.finBasisOfFinrankEq K L hL).equivFun.trans
    (LinearEquiv.funUnique (Fin 1) K K)
  have hv : v = eL v • eL.symm 1 := by apply eL.injective; simp [map_smul]
  let e1 := (TensorProduct.congr (LinearEquiv.refl K Y) eL).trans (TensorProduct.rid K Y)
  have h1 : e (x ⊗ₜ[K] eL.symm 1) = cancelRightTensorEquiv hL e x ⊗ₜ[K] eL.symm 1 := by
    apply e1.injective
    have hLhs : e1 (e (x ⊗ₜ[K] eL.symm 1)) = cancelRightTensorEquiv hL e x := rfl
    have hRhs : e1 (cancelRightTensorEquiv hL e x ⊗ₜ[K] eL.symm 1) = cancelRightTensorEquiv hL e x := by
      simp [e1]
    exact hLhs.trans hRhs.symm
  conv_lhs => rw [hv, TensorProduct.tmul_smul, map_smul, h1]
  conv_rhs => rw [hv, TensorProduct.tmul_smul]

end Lib.HilbertModularForms.Geometry.AbelianScheme.KeyFormula
