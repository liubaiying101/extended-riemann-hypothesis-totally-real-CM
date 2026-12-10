module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper6
import Mathlib.Tactic.Lemma

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

def rPolyTensorTensorEquiv (sh : MatrixShape) (A B : RationalGL2.BMod ℤ) :
    RPolyTensor sh (RationalGL2.tensorB ℤ A B) ≃ₗ[RPoly sh]
      (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
  let toRPoly : ↥(RPolyBMod sh) → RPoly sh := id
  let smulL {W : Type} [AddCommGroup W] [Module (RPoly sh) W] (u : W) :
      RPoly sh →ₗ[RPoly sh] W :=
    { toFun := fun q ↦ q • u
      map_add' := fun a b ↦ add_smul a b u
      map_smul' := fun a b ↦ mul_smul a b u }
  let lsmul {W : Type} [AddCommGroup W] [Module (RPoly sh) W] (q : RPoly sh) :
      W →ₗ[RPoly sh] W :=
    { toFun := fun u ↦ q • u
      map_add' := fun u₁ u₂ ↦ smul_add q u₁ u₂
      map_smul' := fun r u ↦ by rw [RingHom.id_apply, ← mul_smul, mul_comm q r, mul_smul] }
  let phi0 : (↥A ⊗[ℤ] ↥B) →ₗ[ℤ] (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
    TensorProduct.lift
      { toFun := fun a ↦
          { toFun := fun b ↦ (rPolyTensorTmul 1 a) ⊗ₜ[RPoly sh] (rPolyTensorTmul 1 b)
            map_add' := fun b₁ b₂ ↦ by
              have ha : rPolyTensorTmul (sh := sh) 1 (b₁ + b₂) =
                  rPolyTensorTmul 1 b₁ + rPolyTensorTmul 1 b₂ :=
                congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
              rw [ha, TensorProduct.tmul_add]
            map_smul' := fun (c : ℤ) b ↦ by
              rw [RingHom.id_apply, rPolyTensor_zsmul_tmul]
              exact map_zsmul (TensorProduct.mk (RPoly sh) (RPolyTensor sh A) (RPolyTensor sh B)
                (rPolyTensorTmul 1 a)) c (rPolyTensorTmul 1 b) }
        map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
          have ha : rPolyTensorTmul (sh := sh) 1 (a₁ + a₂) =
              rPolyTensorTmul 1 a₁ + rPolyTensorTmul 1 a₂ :=
            congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
          rw [ha, TensorProduct.add_tmul]
        map_smul' := fun (c : ℤ) a ↦ LinearMap.ext fun b ↦ by
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
          rw [rPolyTensor_zsmul_tmul]
          exact map_zsmul ((TensorProduct.mk (RPoly sh) (RPolyTensor sh A) (RPolyTensor sh B)).flip
            (rPolyTensorTmul 1 b)) c (rPolyTensorTmul 1 a) }
  let toTen : ↥(RationalGL2.tensorB ℤ A B) →ₗ[ℤ] (↥A ⊗[ℤ] ↥B) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun (c : ℤ) z ↦ by
        rw [RingHom.id_apply, id_eq, id_eq, intModule_smul_eq_zsmul, intModule_smul_eq_zsmul]
        rfl }
  let phi : ↥(RationalGL2.tensorB ℤ A B) →ₗ[ℤ] (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
    phi0.comp toTen
  let f0 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (RationalGL2.tensorB ℤ A B)) →ₗ[ℤ]
      (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
    TensorProduct.lift
      { toFun := fun (p : ↥(RPolyBMod sh)) ↦
          { toFun := fun z ↦ (toRPoly p) • phi z
            map_add' := fun z₁ z₂ ↦ by rw [map_add, smul_add]
            map_smul' := fun (c : ℤ) z ↦ by
              rw [RingHom.id_apply, map_zsmul]
              exact map_zsmul (lsmul (toRPoly p)) c (phi z) }
        map_add' := fun p₁ p₂ ↦ LinearMap.ext fun z ↦ by
          change (toRPoly p₁ + toRPoly p₂) • phi z =
            toRPoly p₁ • phi z + toRPoly p₂ • phi z
          exact add_smul _ _ _
        map_smul' := fun (c : ℤ) p ↦ LinearMap.ext fun z ↦ by
          have hcp : toRPoly (c • p) = c • toRPoly p := by
            change (c • p : ↥(RPolyBMod sh)) = c • toRPoly p
            rw [intModule_smul_eq_zsmul]; rfl
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
          rw [hcp]
          exact map_zsmul (smulL (phi z)) c (toRPoly p) }
  let f : RPolyTensor sh (RationalGL2.tensorB ℤ A B) →ₗ[RPoly sh]
      (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
    { toFun := fun x ↦ f0 x.val
      map_add' := fun x y ↦ f0.map_add x.val y.val
      map_smul' := fun p x ↦ by
        let actP : (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) →ₗ[ℤ]
            (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
          (lsmul p).restrictScalars ℤ
        have hcomp : f0.comp (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.tensorB ℤ A B) p) =
            actP.comp f0 := by
          dsimp only [RationalGL2.tensorB]
          refine TensorProduct.ext' fun q z ↦ ?_
          let q0 : RPoly sh := q
          let pq : ↥(RPolyBMod sh) := (p * q0 : RPoly sh)
          have hl : lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.tensorB ℤ A B) p
              (q ⊗ₜ[ℤ] z) = pq ⊗ₜ[ℤ] z :=
            lmulRPolyB_tmul ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.tensorB ℤ A B) p q0 z
          change f0 (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.tensorB ℤ A B) p
              (q ⊗ₜ[ℤ] z)) = p • f0 (q ⊗ₜ[ℤ] z)
          rw [hl]
          change (p * q0) • phi z = p • (q0 • phi z)
          exact mul_smul p q0 (phi z)
        exact LinearMap.congr_fun hcomp x.val }
  let mkB : ↥A →ₗ[ℤ] (↥B →ₗ[ℤ] ↥(RationalGL2.tensorB ℤ A B)) :=
    { toFun := fun a ↦
        { toFun := fun b ↦ (a ⊗ₜ[ℤ] b : ↥A ⊗[ℤ] ↥B)
          map_add' := fun b₁ b₂ ↦ TensorProduct.tmul_add a b₁ b₂
          map_smul' := fun (c : ℤ) b ↦ by
            rw [RingHom.id_apply, intModule_smul_eq_zsmul, intModule_smul_eq_zsmul]
            exact map_zsmul (TensorProduct.mk ℤ ↥A ↥B a) c b }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ TensorProduct.add_tmul a₁ a₂ b
      map_smul' := fun (c : ℤ) a ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
        rw [intModule_smul_eq_zsmul, intModule_smul_eq_zsmul]
        exact map_zsmul ((TensorProduct.mk ℤ ↥A ↥B).flip b) c a }
  let mapA (a : ↥A) : RPolyTensor sh B →ₗ[RPoly sh] RPolyTensor sh (RationalGL2.tensorB ℤ A B) :=
    rPolyTensorMapLinear sh (mkB a)
  let gA0 : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) A) →ₗ[ℤ]
      (RPolyTensor sh B →ₗ[RPoly sh] RPolyTensor sh (RationalGL2.tensorB ℤ A B)) :=
    TensorProduct.lift
      { toFun := fun (p : ↥(RPolyBMod sh)) ↦
          { toFun := fun a ↦ (toRPoly p) • mapA a
            map_add' := fun a₁ a₂ ↦ by
              dsimp only [mapA]
              rw [map_add, rPolyTensorMapLinear_add, smul_add]
            map_smul' := fun (c : ℤ) a ↦ by
              dsimp only [mapA]
              rw [RingHom.id_apply, map_zsmul, rPolyTensorMapLinear_zsmul]
              exact map_zsmul (lsmul (toRPoly p)) c (mapA a) }
        map_add' := fun p₁ p₂ ↦ LinearMap.ext fun a ↦ by
          change (toRPoly p₁ + toRPoly p₂) • mapA a =
            toRPoly p₁ • mapA a + toRPoly p₂ • mapA a
          exact add_smul _ _ _
        map_smul' := fun (c : ℤ) p ↦ LinearMap.ext fun a ↦ by
          have hcp : toRPoly (c • p) = c • toRPoly p := by
            change (c • p : ↥(RPolyBMod sh)) = c • toRPoly p
            rw [intModule_smul_eq_zsmul]; rfl
          simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
          rw [hcp]
          exact map_zsmul (smulL (mapA a)) c (toRPoly p) }
  let gA : RPolyTensor sh A →ₗ[RPoly sh]
      (RPolyTensor sh B →ₗ[RPoly sh] RPolyTensor sh (RationalGL2.tensorB ℤ A B)) :=
    { toFun := fun x ↦ gA0 x.val
      map_add' := fun x y ↦ gA0.map_add x.val y.val
      map_smul' := fun p x ↦ by
        induction x using rPolyTensor_induction with
        | htmul q a =>
          change gA0 (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 A p
              ((q : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] a)) =
            p • gA0 ((q : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] a)
          rw [lmulRPolyB_tmul]
          change (p * q) • mapA a = p • (q • mapA a)
          exact mul_smul p q (mapA a)
        | hadd u v hu hv =>
          have hadd : (u + v).val = u.val + v.val := rfl
          change gA0 (lmulRPolyB ℤ (R0Ring sh) sh.r sh.B0 A p (u + v).val) = p • gA0 (u + v).val
          rw [hadd, map_add, map_add, map_add, smul_add]
          exact congrArg₂ (· + ·) hu hv }
  let g : (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) →ₗ[RPoly sh]
      RPolyTensor sh (RationalGL2.tensorB ℤ A B) :=
    TensorProduct.lift gA
  have hg_tmul (p q : RPoly sh) (a : ↥A) (b : ↥B) :
      g (rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul q b) =
        rPolyTensorTmul (p * q) (mkB a b) := by
    dsimp only [g, gA, gA0]
    rw [TensorProduct.lift.tmul]
    change (p • mapA a) (rPolyTensorTmul q b) = rPolyTensorTmul (p * q) (mkB a b)
    rw [LinearMap.smul_apply]
    change p • rPolyTensorTmul q (mkB a b) = _
    exact rPolyTensor_smul_tmul p q (mkB a b)
  have hf_tmul (p : RPoly sh) (a : ↥A) (b : ↥B) :
      f (rPolyTensorTmul p (mkB a b)) =
        rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b := by
    dsimp only [f, f0]
    change p • (rPolyTensorTmul 1 a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b) =
      rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b
    have hsm := (((TensorProduct.mk (RPoly sh) (RPolyTensor sh A) (RPolyTensor sh B)).flip
      (rPolyTensorTmul 1 b)).map_smul p (rPolyTensorTmul 1 a)).symm
    change p • (rPolyTensorTmul 1 a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b) =
      (p • rPolyTensorTmul 1 a) ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b at hsm
    rw [hsm, rPolyTensor_smul_tmul, mul_one]
  LinearEquiv.ofLinearMap f g
    (TensorProduct.ext' fun x y ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using rPolyTensor_induction with
      | htmul p a =>
        induction y using rPolyTensor_induction with
        | htmul q b =>
          rw [hg_tmul, hf_tmul]
          have hpq : rPolyTensorTmul (p * q) a = q • rPolyTensorTmul p a := by
            rw [mul_comm, ← rPolyTensor_smul_tmul]
          rw [hpq, TensorProduct.smul_tmul, rPolyTensor_smul_tmul, mul_one]
        | hadd v₁ v₂ hv₁ hv₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, hv₁, hv₂]
      | hadd u₁ u₂ hu₁ hu₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, hu₁, hu₂])
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      induction x using rPolyTensor_induction with
      | htmul p z =>
        have hz : ∀ z₀ : ↥A ⊗[ℤ] ↥B,
            g (f (rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B)))) =
              rPolyTensorTmul p (z₀ : ↥(RationalGL2.tensorB ℤ A B)) := by
          intro z₀
          induction z₀ using TensorProduct.inductionOn with
          | tmul a b =>
            change g (f (rPolyTensorTmul p (mkB a b))) = rPolyTensorTmul p (mkB a b)
            rw [hf_tmul, hg_tmul, mul_one]
          | add z₁ z₂ hz₁ hz₂ =>
            have hadd : rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p
                  ((z₁ + z₂ : ↥A ⊗[ℤ] ↥B) : ↥(RationalGL2.tensorB ℤ A B)) =
                rPolyTensorTmul p (z₁ : ↥(RationalGL2.tensorB ℤ A B)) +
                  rPolyTensorTmul p (z₂ : ↥(RationalGL2.tensorB ℤ A B)) :=
              congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
            rw [hadd, map_add, map_add, hz₁, hz₂]
        exact hz z
      | hadd u₁ u₂ hu₁ hu₂ =>
        rw [map_add, map_add, hu₁, hu₂])

lemma rPolyTensorTensorEquiv_apply_tmul {sh : MatrixShape} (A B : RationalGL2.BMod ℤ)
    (p : RPoly sh) (a : A) (b : B) :
    rPolyTensorTensorEquiv sh A B (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) =
      rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b := by
  have h1 : rPolyTensorTensorEquiv sh A B
      (rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) 1 (a ⊗ₜ[ℤ] b)) =
      rPolyTensorTmul 1 a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b := by
    change (1 : RPoly sh) • (rPolyTensorTmul 1 a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b) = _
    exact one_smul _ _
  have htm : rPolyTensorTmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p (a ⊗ₜ[ℤ] b) =
      p • rPolyTensorTmul (M := RationalGL2.tensorB ℤ A B) 1 (a ⊗ₜ[ℤ] b) := by
    have hsm := rPolyTensor_smul_tmul (sh := sh) (M := RationalGL2.tensorB ℤ A B) p 1 (a ⊗ₜ[ℤ] b)
    rw [mul_one] at hsm
    exact hsm.symm
  rw [htm, map_smul, h1]
  have hsm := (((TensorProduct.mk (RPoly sh) (RPolyTensor sh A) (RPolyTensor sh B)).flip
    (rPolyTensorTmul 1 b)).map_smul p (rPolyTensorTmul 1 a)).symm
  change p • (rPolyTensorTmul 1 a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b) =
    (p • rPolyTensorTmul 1 a) ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b at hsm
  rw [hsm, rPolyTensor_smul_tmul, mul_one]

lemma rPolyTensorTensorEquiv_symm_tmul {sh : MatrixShape} (A B : RationalGL2.BMod ℤ)
    (p q : RPoly sh) (a : A) (b : B) :
    (rPolyTensorTensorEquiv sh A B).symm
        (rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul q b) =
      rPolyTensorTmul (p * q) (a ⊗ₜ[ℤ] b) := by
  apply (rPolyTensorTensorEquiv sh A B).injective
  rw [LinearEquiv.apply_symm_apply, rPolyTensorTensorEquiv_apply_tmul]
  rw [mul_comm p q, ← rPolyTensor_smul_tmul, TensorProduct.smul_tmul, rPolyTensor_smul_tmul,
    mul_one]

lemma mapCoactB_add {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (f g : ↥M →ₗ[R] ↥N) : mapCoactB (f + g) = mapCoactB f + mapCoactB g := by
  refine TensorProduct.ext' fun m c ↦ ?_
  change (f m + g m) ⊗ₜ[R] c = (f m ⊗ₜ[R] c) + (g m ⊗ₜ[R] c)
  exact TensorProduct.add_tmul (f m) (g m) c

lemma mapCoactB_neg {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (f : ↥M →ₗ[R] ↥N) : mapCoactB (-f) = -mapCoactB f := by
  refine TensorProduct.ext' fun m c ↦ ?_
  change (-f m) ⊗ₜ[R] c = -(f m ⊗ₜ[R] c)
  exact TensorProduct.neg_tmul (f m) c

lemma mapCoactB_zsmul {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (c : ℤ) (f : ↥M →ₗ[R] ↥N) : mapCoactB (c • f) = c • mapCoactB f := by
  refine TensorProduct.ext' fun m d ↦ ?_
  change (c • f m) ⊗ₜ[R] d = c • (f m ⊗ₜ[R] d)
  rw [intModule_smul_eq_zsmul, intModule_smul_eq_zsmul]
  exact map_zsmul ((TensorProduct.mk R ↥N (RationalGL2.OB R)).flip d) c (f m)

lemma mapCoactB_comp {R : Type} [CommRing R] {M N P : RationalGL2.BMod R}
    (f : ↥N →ₗ[R] ↥P) (g : ↥M →ₗ[R] ↥N) :
    mapCoactB (f.comp g) = (mapCoactB f).comp (mapCoactB g) := by
  refine TensorProduct.ext' fun m c ↦ rfl

lemma mapCoactB_congr {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    {f g : ↥M →ₗ[R] ↥N} (h : f = g) : mapCoactB f = mapCoactB g := by
  subst h; rfl

lemma bHom_coactB {R : Type} [CommRing R] {M N : RationalGL2.BMod R}
    (g : M ⟶ N) (x : M) :
    mapCoactB (RationalGL2.toBLinearMap R g) (coactB M x) =
      coactB N (RationalGL2.toBLinearMap R g x) :=
  LinearMap.congr_fun g.map_coact x

lemma isBEquivRPoly_congr {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f g : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N} (h : f = g)
    (hf : IsBEquivRPoly sh M N f) : IsBEquivRPoly sh M N g := by
  subst h; exact hf


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
