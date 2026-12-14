module

public import Lib.General.Groups.RationalGL2.RPolyDef
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper2
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

lemma isBEquiv_of_one_tmul (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (M N : RationalGL2.BMod R)
    (f : RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M →ₗ[R]
      RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N)
    (hf_mul : ∀ (p : RationalGL2.rPolyRing R₀ r B₀)
      (x : RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M),
      f (TensorProduct.map (Algebra.lmul R (RationalGL2.rPolyRing R₀ r B₀) p)
          (LinearMap.id : M →ₗ[R] M) x) =
        TensorProduct.map (Algebra.lmul R (RationalGL2.rPolyRing R₀ r B₀) p)
          (LinearMap.id : N →ₗ[R] N) (f x))
    (hf_one : ∀ m : M,
      TensorProduct.map f (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R)
          (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
            (M := RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M)
            ((1 : RationalGL2.rPolyRing R₀ r B₀) ⊗ₜ[R] m)) =
        TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
          (M := RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N)
          (f ((1 : RationalGL2.rPolyRing R₀ r B₀) ⊗ₜ[R] m))) :
    TensorProduct.map f (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R) ∘ₗ
        TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
          (M := RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M) =
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N) ∘ₗ f := by
  let A := RationalGL2.rPolyRing R₀ r B₀
  let AB := RationalGL2.rPolyBMod R R₀ r B₀
  let lmulAB (p₁ : A) : ↥AB →ₗ[R] ↥AB := Algebra.lmul R A p₁
  let lmulT (P : RationalGL2.BMod R) (p₁ : A) :
      RationalGL2.tensorB R AB P →ₗ[R] RationalGL2.tensorB R AB P :=
    TensorProduct.map (lmulAB p₁) (LinearMap.id : P →ₗ[R] P)
  let actOn (P : RationalGL2.BMod R) :
      (A ⊗[R] RationalGL2.OB R) →ₗ[R]
        ((RationalGL2.tensorB R AB P ⊗[R] RationalGL2.OB R) →ₗ[R]
          (RationalGL2.tensorB R AB P ⊗[R] RationalGL2.OB R)) :=
    TensorProduct.lift {
      toFun p₁ := {
        toFun g₁ := TensorProduct.map (lmulT P p₁) (LinearMap.mul R (RationalGL2.OB R) g₁)
        map_add' g₁ g₂ := by rw [map_add, TensorProduct.map_add_right]
        map_smul' c g₁ := by rw [map_smul, TensorProduct.map_smul_right]; rfl }
      map_add' p₁ p₂ := LinearMap.ext fun g₁ ↦ by
        have h1 : lmulT P (p₁ + p₂) = lmulT P p₁ + lmulT P p₂ := by
          refine TensorProduct.ext' fun x y ↦ ?_
          let x' : A := x
          change ((p₁ + p₂) * x') ⊗ₜ[R] y = (p₁ * x') ⊗ₜ[R] y + (p₂ * x') ⊗ₜ[R] y
          rw [add_mul, TensorProduct.add_tmul]
        change TensorProduct.map (lmulT P (p₁ + p₂)) (LinearMap.mul R (RationalGL2.OB R) g₁) =
          TensorProduct.map (lmulT P p₁) (LinearMap.mul R (RationalGL2.OB R) g₁) +
            TensorProduct.map (lmulT P p₂) (LinearMap.mul R (RationalGL2.OB R) g₁)
        rw [h1, TensorProduct.map_add_left]
      map_smul' c p₁ := LinearMap.ext fun g₁ ↦ by
        have h1 : lmulT P (c • p₁) = c • lmulT P p₁ := by
          refine TensorProduct.ext' fun x y ↦ ?_
          let x' : A := x
          change ((c • p₁) * x') ⊗ₜ[R] y = c • ((p₁ * x') ⊗ₜ[R] y)
          rw [smul_mul_assoc, TensorProduct.smul_tmul']
        change TensorProduct.map (lmulT P (c • p₁)) (LinearMap.mul R (RationalGL2.OB R) g₁) =
          c • TensorProduct.map (lmulT P p₁) (LinearMap.mul R (RationalGL2.OB R) g₁)
        rw [h1, TensorProduct.map_smul_left] }
  have hact_tmul (P : RationalGL2.BMod R) (p₁ : A) (g₁ : RationalGL2.OB R) (r' : A) (n : P)
      (h : RationalGL2.OB R) :
      actOn P (p₁ ⊗ₜ[R] g₁) ((r' ⊗ₜ[R] n) ⊗ₜ[R] h) = ((p₁ * r') ⊗ₜ[R] n) ⊗ₜ[R] (g₁ * h) := rfl
  have hcoact_lmul (P : RationalGL2.BMod R) (p : A)
      (y : RationalGL2.tensorB R AB P) :
      TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := RationalGL2.tensorB R AB P)
          (lmulT P p y) =
        actOn P (rPolyCoactAlgHom R R₀ r B₀ p)
          (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
            (M := RationalGL2.tensorB R AB P) y) := by
    have hgoal : (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
          (M := RationalGL2.tensorB R AB P)).comp (lmulT P p) =
        (actOn P (rPolyCoactAlgHom R R₀ r B₀ p)).comp
          (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
            (M := RationalGL2.tensorB R AB P)) := by
      refine TensorProduct.ext' (R := R) (M := ↥AB) (N := ↥P)
        (P₂ := ↥(RationalGL2.tensorB R AB P) ⊗[R] RationalGL2.OB R) fun r' n ↦ ?_
      let r'' : A := r'
      change TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
          (M := RationalGL2.tensorB R AB P) ((p * r'') ⊗ₜ[R] n) =
        actOn P (rPolyCoactAlgHom R R₀ r B₀ p)
          (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
            (M := RationalGL2.tensorB R AB P) (r'' ⊗ₜ[R] n))
      have hco : ∀ (a : AB) (b : P),
          TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
              (M := RationalGL2.tensorB R AB P) (a ⊗ₜ[R] b) =
            TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R)
              (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := AB) a ⊗ₜ[R]
                TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := P) b) :=
        fun a b ↦ (LinearMap.congr_fun (TauCeti.Comodule.tensor_coact (R := R) (C := RationalGL2.OB R)
          (M := AB) (N := P)) (a ⊗ₜ[R] b)).trans (TauCeti.Comodule.tensorCoact_tmul a b)
      let liftA0 : A →ₗ[R] ↥AB :=
        { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      let liftA : (A ⊗[R] RationalGL2.OB R) →ₗ[R] (↥AB ⊗[R] RationalGL2.OB R) :=
        TensorProduct.map liftA0 LinearMap.id
      let tcA : ((A ⊗[R] RationalGL2.OB R) ⊗[R] (↥P ⊗[R] RationalGL2.OB R)) →ₗ[R]
          (↥(RationalGL2.tensorB R AB P) ⊗[R] RationalGL2.OB R) :=
        (TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R)).comp
          (TensorProduct.map liftA LinearMap.id)
      have hliftA (z : A ⊗[R] RationalGL2.OB R) : liftA z = z := by
        induction z using TensorProduct.inductionOn with
        | add _ _ ha hb => rw [map_add, ha, hb]; rfl
        | tmul _ _ => rfl
      have htcA_tmul (a : A) (g : RationalGL2.OB R) (n₁ : ↥P) (k₁ : RationalGL2.OB R) :
          tcA ((a ⊗ₜ[R] g) ⊗ₜ[R] (n₁ ⊗ₜ[R] k₁)) = ((liftA0 a) ⊗ₜ[R] n₁) ⊗ₜ[R] (g * k₁) := by
        change TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R)
            (((liftA0 a) ⊗ₜ[R] g) ⊗ₜ[R] (n₁ ⊗ₜ[R] k₁)) = _
        rw [TauCeti.Comodule.tensorCombine_tmul_tmul]
      have hact_tmul_lift (p₁ : A) (g₁ : RationalGL2.OB R) (r' : A) (n₁ : ↥P)
          (h₁ : RationalGL2.OB R) :
          actOn P (p₁ ⊗ₜ[R] g₁) ((liftA0 r' ⊗ₜ[R] n₁) ⊗ₜ[R] h₁) =
            (liftA0 (p₁ * r') ⊗ₜ[R] n₁) ⊗ₜ[R] (g₁ * h₁) :=
        hact_tmul P p₁ g₁ r' n₁ h₁
      have htcA_eq (z : A ⊗[R] RationalGL2.OB R) (zn : ↥P ⊗[R] RationalGL2.OB R) :
          tcA (z ⊗ₜ[R] zn) =
            TauCeti.Comodule.tensorCombine (R := R) (C := RationalGL2.OB R)
              (liftA z ⊗ₜ[R] zn) := rfl
      have hcomb (zp zr : A ⊗[R] RationalGL2.OB R) (zn : ↥P ⊗[R] RationalGL2.OB R) :
          tcA ((zp * zr) ⊗ₜ[R] zn) = actOn P zp (tcA (zr ⊗ₜ[R] zn)) := by
        induction zp using TensorProduct.inductionOn with
        | add _ _ ha hb =>
          rw [add_mul, TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply, ha, hb]
        | tmul p₁ g₁ =>
          induction zr using TensorProduct.inductionOn with
          | add _ _ ha hb =>
            simp only [mul_add, TensorProduct.add_tmul, map_add, ha, hb]
          | tmul r₁ h₁ =>
            induction zn using TensorProduct.inductionOn with
            | add _ _ ha hb =>
              simp only [TensorProduct.tmul_add, map_add, ha, hb]
            | tmul n₁ k₁ =>
              rw [Algebra.TensorProduct.tmul_mul_tmul, htcA_tmul, htcA_tmul]
              refine Eq.trans ?_ (hact_tmul_lift p₁ g₁ r₁ n₁ (h₁ * k₁)).symm
              exact congrArg (fun z ↦ (liftA0 (p₁ * r₁) ⊗ₜ[R] n₁) ⊗ₜ[R] z) (mul_assoc g₁ h₁ k₁)
      rw [hco (p * r'') n, hco r'' n, ← rPolyCoactAlgHom_apply, ← rPolyCoactAlgHom_apply, map_mul]
      have hfin := hcomb (rPolyCoactAlgHom R R₀ r B₀ p) (rPolyCoactAlgHom R R₀ r B₀ r'')
        (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := P) n)
      simpa only [htcA_eq, hliftA] using hfin
    exact LinearMap.congr_fun hgoal y
  have hf_act (z : A ⊗[R] RationalGL2.OB R)
      (w : RationalGL2.tensorB R AB M ⊗[R] RationalGL2.OB R) :
      TensorProduct.map f (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R)
          (actOn M z w) =
        actOn N z (TensorProduct.map f (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R)
          w) := by
    induction z using TensorProduct.inductionOn with
    | add _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul p₁ g₁ =>
      induction w using TensorProduct.inductionOn with
      | add _ _ ha hb => simp only [map_add, ha, hb]
      | tmul x h =>
        dsimp only [actOn]
        erw [TensorProduct.lift.tmul]
        exact congrArg (· ⊗ₜ[R] (g₁ * h)) (hf_mul p₁ x)
  refine LinearMap.ext fun x ↦ ?_
  refine LinearMap.congr_fun (TensorProduct.ext' (M := ↥AB) (N := ↥M) fun p m ↦ ?_) x
  let p' : A := p
  have hpm : (p' ⊗ₜ[R] m : RationalGL2.tensorB R AB M) =
      lmulT M p' ((1 : A) ⊗ₜ[R] m) := by
    change p' ⊗ₜ[R] m = (p' * 1) ⊗ₜ[R] m; rw [mul_one]
  change (TensorProduct.map f LinearMap.id)
      (TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
        (M := RationalGL2.tensorB R AB M) (p' ⊗ₜ[R] m)) =
    TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R)
      (M := RationalGL2.tensorB R AB N) (f (p' ⊗ₜ[R] m))
  rw [hpm, hcoact_lmul M p' ((1 : A) ⊗ₜ[R] m), hf_act, hf_one m]
  have hfm : f (lmulT M p' ((1 : A) ⊗ₜ[R] m)) = lmulT N p' (f ((1 : A) ⊗ₜ[R] m)) :=
    hf_mul p' ((1 : A) ⊗ₜ[R] m)
  rw [hfm, hcoact_lmul N p' (f ((1 : A) ⊗ₜ[R] m))]

def coactB {R : Type} [CommRing R] (M : RationalGL2.BMod R) :
    M →ₗ[R] (M ⊗[R] RationalGL2.OB R) :=
  TauCeti.Comodule.coact (R := R) (C := RationalGL2.OB R) (M := M)

def mapCoactB {R : Type} [CommRing R] {M N : RationalGL2.BMod R} (f : M →ₗ[R] N) :
    (M ⊗[R] RationalGL2.OB R) →ₗ[R] (N ⊗[R] RationalGL2.OB R) :=
  TensorProduct.map f (LinearMap.id : RationalGL2.OB R →ₗ[R] RationalGL2.OB R)

def ofBHom {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (f : TauCeti.Comodule.Hom R (RationalGL2.OB R) M N) : M ⟶ N :=
  TauCeti.ComoduleCat.ofHom R (RationalGL2.OB R) f

lemma extBHom {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    {f g : M ⟶ N} (h : ∀ x : M, f x = g x) : f = g :=
  TauCeti.ComoduleCat.hom_ext R (RationalGL2.OB R) h

def IsBEquivPoly (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (M N : RationalGL2.BMod R)
    (f : RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M →ₗ[R]
      RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N) : Prop :=
  mapCoactB f ∘ₗ coactB (RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M) =
    coactB (RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N) ∘ₗ f

lemma isBEquivPoly_zero (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (M N : RationalGL2.BMod R) :
    IsBEquivPoly R R₀ r B₀ M N 0 := by
  rw [IsBEquivPoly, mapCoactB, TensorProduct.map_zero_left, LinearMap.zero_comp,
    LinearMap.comp_zero]

def mkPolyBHom {R R₀ : Type} [CommRing R] [CommRing R₀] [Algebra R R₀]
    {r : ℕ} {B₀ : Finset (Fin r)} {M N : RationalGL2.BMod R}
    (f : RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M →ₗ[R]
      RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N)
    (hf : IsBEquivPoly R R₀ r B₀ M N f) :
    RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M ⟶
      RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) N :=
  ofBHom { toLinearMap := f, map_coact := hf }

def lmulRPolyB (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (M : RationalGL2.BMod R)
    (p : RationalGL2.rPolyRing R₀ r B₀) :
    RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M →ₗ[R]
      RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M :=
  let lmulAB : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R]
      ↥(RationalGL2.rPolyBMod R R₀ r B₀) :=
    Algebra.lmul R (RationalGL2.rPolyRing R₀ r B₀) p
  TensorProduct.map lmulAB (LinearMap.id : M →ₗ[R] M)

lemma lmulRPolyB_tmul (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) (M : RationalGL2.BMod R)
    (p q : RationalGL2.rPolyRing R₀ r B₀) (m : M) :
    lmulRPolyB R R₀ r B₀ M p (q ⊗ₜ[R] m) = ((p * q : RationalGL2.rPolyRing R₀ r B₀) ⊗ₜ[R] m) :=
  rfl

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
