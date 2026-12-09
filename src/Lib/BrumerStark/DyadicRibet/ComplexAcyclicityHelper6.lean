module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper5
import Mathlib.Tactic.Ext
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

lemma lmulRPolyB_nat (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀]
    (r : ℕ) (B₀ : Finset (Fin r)) {M N : RationalGL2.BMod R} (g : ↥M →ₗ[R] ↥N)
    (p : RationalGL2.rPolyRing R₀ r B₀)
    (x : ↥(RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M)) :
    TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g
        (lmulRPolyB R R₀ r B₀ M p x) =
      lmulRPolyB R R₀ r B₀ N p
        (TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g x) := by
  have hcomp :
      (TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g).comp
          (lmulRPolyB R R₀ r B₀ M p) =
        (lmulRPolyB R R₀ r B₀ N p).comp
          (TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g) := by
    dsimp only [RationalGL2.tensorB]
    refine TensorProduct.ext' fun q m ↦ ?_
    let q0 : RationalGL2.rPolyRing R₀ r B₀ := q
    let pq : ↥(RationalGL2.rPolyBMod R R₀ r B₀) :=
      (p * q0 : RationalGL2.rPolyRing R₀ r B₀)
    have hl : lmulRPolyB R R₀ r B₀ M p (q ⊗ₜ[R] m) = pq ⊗ₜ[R] m :=
      lmulRPolyB_tmul R R₀ r B₀ M p q0 m
    have hr : lmulRPolyB R R₀ r B₀ N p (q ⊗ₜ[R] g m) = pq ⊗ₜ[R] g m :=
      lmulRPolyB_tmul R R₀ r B₀ N p q0 (g m)
    have hml : TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g
        (pq ⊗ₜ[R] m) = pq ⊗ₜ[R] g m := rfl
    have hmr : TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g
        (q ⊗ₜ[R] m) = q ⊗ₜ[R] g m := rfl
    change TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g
        (lmulRPolyB R R₀ r B₀ M p (q ⊗ₜ[R] m)) =
      lmulRPolyB R R₀ r B₀ N p
        (TensorProduct.map (LinearMap.id : ↥(RationalGL2.rPolyBMod R R₀ r B₀) →ₗ[R] _) g
          (q ⊗ₜ[R] m))
    rw [hl, hml, hmr, hr]
  exact LinearMap.congr_fun hcomp x

lemma piBProj_apply {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (i : ι) (x : piBMod R B) :
    (piBProj R B i) x = x i :=
  TauCeti.Comodule.piProj_apply (fun γ ↦ ↥(B γ)) (fun γ ↦ (B γ).instComodule) i x

lemma piBLift_apply {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (M : RationalGL2.BMod R) (f : ∀ i, M ⟶ B i)
    (x : M) (i : ι) :
    ((piBLift R B M f) x) i = f i x :=
  TauCeti.Comodule.piLift_apply (fun γ ↦ ↥(B γ)) (fun γ ↦ (B γ).instComodule) f x i

def rPolyTensorMap (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (g : M ⟶ N) : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N where
  toFun x := ⟨TensorProduct.map LinearMap.id (RationalGL2.toBLinearMap ℤ g) x.val⟩
  map_add' x y := congrArg RPolyTensor.mk
    ((TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
      (RationalGL2.toBLinearMap ℤ g)).map_add x.val y.val)
  map_smul' p x := congrArg RPolyTensor.mk
    (lmulRPolyB_nat ℤ (R0Ring sh) sh.r sh.B0 (RationalGL2.toBLinearMap ℤ g) p x.val)

def rPolyTensorValHom (sh : MatrixShape) (M : RationalGL2.BMod ℤ) :
    RPolyTensor sh M →+ ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) M) where
  toFun := RPolyTensor.val
  map_zero' := rfl
  map_add' _ _ := rfl

lemma rPolyTensor_sum_val {sh : MatrixShape} {M : RationalGL2.BMod ℤ} {ι : Type*}
    (s : Finset ι) (f : ι → RPolyTensor sh M) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum (rPolyTensorValHom sh M) f s

lemma rPolyTensor_induction {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    {motive : RPolyTensor sh M → Prop}
    (htmul : ∀ (p : RPoly sh) (m : M), motive (rPolyTensorTmul p m))
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (x : RPolyTensor sh M) : motive x := by
  obtain ⟨xv⟩ := x
  have hx : ∀ u : ↥(RPolyBMod sh) ⊗[ℤ] ↥M, motive ⟨u⟩ := by
    intro u
    induction u using TensorProduct.inductionOn with
    | tmul p m => exact htmul p m
    | add u₁ u₂ hu₁ hu₂ => exact hadd ⟨u₁⟩ ⟨u₂⟩ hu₁ hu₂
  exact hx xv

lemma rPolyTensor_zsmul_tmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (c : ℤ) (p : RPoly sh) (m : M) :
    rPolyTensorTmul (sh := sh) p (c • m) = c • rPolyTensorTmul (sh := sh) p m := by
  apply congrArg RPolyTensor.mk
  have hmk := map_zsmul (TensorProduct.mk ℤ ↥(RPolyBMod sh) ↥M (p : ↥(RPolyBMod sh))) c m
  change (p : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] (c • m) = c • ((p : ↥(RPolyBMod sh)) ⊗ₜ[ℤ] m)
  rw [intModule_smul_eq_zsmul, intModule_smul_eq_zsmul]
  exact hmk

lemma piBMod_sum_single {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (m : piBMod R B) :
    (∑ i : ι, piBSingle R B i (m i) : piBMod R B) = m := by
  let idPi : ↥(piBMod R B) →+ (∀ j : ι, ↥(B j)) :=
    { toFun := id, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  have hmap : idPi (∑ i : ι, piBSingle R B i (m i)) = idPi m := by
    rw [map_sum]
    ext k
    rw [Finset.sum_apply]
    have htm : ∀ i : ι,
        idPi (piBSingle R B i (m i)) k = (Pi.single i (m i) : ∀ j, ↥(B j)) k := fun i ↦ by
      have h1 : idPi (piBSingle R B i (m i)) = Pi.single i (m i) := piBSingle_apply R B i (m i)
      exact congrFun h1 k
    simp_rw [htm]
    refine (Finset.sum_eq_single k (fun i _ hik ↦ ?_)
      (fun hk ↦ absurd (Finset.mem_univ k) hk)).trans ?_
    · exact Pi.single_eq_of_ne (M := fun j ↦ ↥(B j)) (Ne.symm hik) (m i)
    · exact Pi.single_eq_same (M := fun j ↦ ↥(B j)) k (m k)
  exact hmap

def rPolyTensorPiEquiv (sh : MatrixShape) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod ℤ) :
    RPolyTensor sh (piBMod ℤ B) ≃ₗ[RPoly sh] (∀ i : ι, RPolyTensor sh (B i)) :=
  let f : RPolyTensor sh (piBMod ℤ B) →ₗ[RPoly sh] (∀ i : ι, RPolyTensor sh (B i)) :=
    LinearMap.pi fun i ↦ rPolyTensorMap sh (piBProj ℤ B i)
  let g : (∀ i : ι, RPolyTensor sh (B i)) →ₗ[RPoly sh] RPolyTensor sh (piBMod ℤ B) :=
    ∑ i : ι, (rPolyTensorMap sh (piBSingle ℤ B i)).comp (LinearMap.proj i)
  LinearEquiv.ofLinearMap f g
    (LinearMap.ext fun v ↦ by
      ext i
      simp only [LinearMap.comp_apply, LinearMap.id_apply, f, g, LinearMap.sum_apply,
        LinearMap.pi_apply, LinearMap.proj_apply, map_sum]
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · apply congrArg RPolyTensor.mk
        have hcomp :
            (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i))).comp
              (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B j))) = 0 := by
          dsimp only [RationalGL2.tensorB]
          refine TensorProduct.ext' fun q m ↦ ?_
          change q ⊗ₜ[ℤ] ((piBProj ℤ B i) ((piBSingle ℤ B j) m)) = 0
          rw [piBProj_apply, piBSingle_apply, Pi.single_eq_of_ne (Ne.symm hj),
            TensorProduct.tmul_zero]
        exact LinearMap.congr_fun hcomp (v j).val
      · apply congrArg RPolyTensor.mk
        have hcomp :
            (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i))).comp
              (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B i))) = LinearMap.id := by
          dsimp only [RationalGL2.tensorB]
          refine TensorProduct.ext' fun q m ↦ ?_
          change q ⊗ₜ[ℤ] ((piBProj ℤ B i) ((piBSingle ℤ B i) m)) = q ⊗ₜ[ℤ] m
          rw [piBProj_apply, piBSingle_apply, Pi.single_eq_same]
        exact LinearMap.congr_fun hcomp (v i).val)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      apply congrArg RPolyTensor.mk
      change (g (f x)).val = x.val
      have hfg : ((g (f x)).val) =
          (∑ i : ι,
            TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B i))
              (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i)) x.val)) := by
        dsimp only [f, g]
        rw [LinearMap.sum_apply, rPolyTensor_sum_val]
        rfl
      rw [hfg]
      have hsum : ∀ u : ↥(RationalGL2.tensorB ℤ (RPolyBMod sh) (piBMod ℤ B)),
          (∑ i : ι,
            TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B i))
              (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i)) u)) = u := by
        intro u
        have hz : ∀ z : ↥(RPolyBMod sh) ⊗[ℤ] ↥(piBMod ℤ B),
            (∑ i : ι,
              TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                  (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B i))
                (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                  (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i)) z)) = z := by
          intro z
          induction z using TensorProduct.inductionOn with
          | tmul q m =>
            have htm : ∀ i : ι,
                TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                    (RationalGL2.toBLinearMap ℤ (piBSingle ℤ B i))
                  (TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _)
                    (RationalGL2.toBLinearMap ℤ (piBProj ℤ B i)) (q ⊗ₜ[ℤ] m)) =
                  q ⊗ₜ[ℤ] (piBSingle ℤ B i (m i)) := fun i ↦ by
              rw [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.map_tmul,
                LinearMap.id_apply]
              change q ⊗ₜ[ℤ] ((piBSingle ℤ B i) ((piBProj ℤ B i) m)) = _
              rw [piBProj_apply]
            simp_rw [htm, ← TensorProduct.tmul_sum]
            exact congrArg (q ⊗ₜ[ℤ] ·) (piBMod_sum_single B m)
          | add u₁ u₂ hu₁ hu₂ =>
            simp only [map_add, Finset.sum_add_distrib, hu₁, hu₂]
        exact hz u
      exact hsum x.val)

def rPolyTensorMapLinear (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (g : ↥M →ₗ[ℤ] ↥N) : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N where
  toFun x := ⟨TensorProduct.map LinearMap.id g x.val⟩
  map_add' x y := congrArg RPolyTensor.mk
    ((TensorProduct.map (LinearMap.id : ↥(RPolyBMod sh) →ₗ[ℤ] _) g).map_add x.val y.val)
  map_smul' p x := congrArg RPolyTensor.mk
    (lmulRPolyB_nat ℤ (R0Ring sh) sh.r sh.B0 g p x.val)

lemma rPolyTensorMapLinear_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : ↥M →ₗ[ℤ] ↥N) (p : RPoly sh) (m : M) :
    rPolyTensorMapLinear sh g (rPolyTensorTmul p m) = rPolyTensorTmul p (g m) := rfl

lemma rPolyTensorMapLinear_add {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g₁ g₂ : ↥M →ₗ[ℤ] ↥N) :
    rPolyTensorMapLinear sh (g₁ + g₂) =
      rPolyTensorMapLinear sh g₁ + rPolyTensorMapLinear sh g₂ := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul p m =>
    simp only [rPolyTensorMapLinear_tmul, LinearMap.add_apply]
    exact congrArg RPolyTensor.mk (TensorProduct.tmul_add _ _ _)
  | hadd u v hu hv =>
    simp only [map_add, LinearMap.add_apply, hu, hv]

lemma rPolyTensorMapLinear_zsmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (c : ℤ) (g : ↥M →ₗ[ℤ] ↥N) :
    rPolyTensorMapLinear sh (c • g) = c • rPolyTensorMapLinear sh g := by
  refine LinearMap.ext fun x ↦ ?_
  induction x using rPolyTensor_induction with
  | htmul p m =>
    simp only [rPolyTensorMapLinear_tmul, LinearMap.smul_apply]
    exact rPolyTensor_zsmul_tmul c p (g m)
  | hadd u v hu hv =>
    simp only [map_add, LinearMap.smul_apply, hu, hv]


end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
