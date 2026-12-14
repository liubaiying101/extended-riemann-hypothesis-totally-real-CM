module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper5
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base change to `R_poly` over `ℤ`: maps, products and tensor products

Specialises the base-change API of `RPolyBaseChange` to `R = ℤ` and `R_poly = RPoly sh`:

* `rPolyTensorMap sh g` is `R_poly ⊗ g` for a morphism of `B`-modules `g`;
* `rPolyTensorPiEquiv sh B` identifies `R_poly ⊗ ∏ᵢ Bᵢ` with `∏ᵢ (R_poly ⊗ Bᵢ)`;
* `rPolyTensorTensorEquiv sh A B` identifies `R_poly ⊗ (A ⊗ B)` with
  `(R_poly ⊗ A) ⊗[R_poly] (R_poly ⊗ B)`.

It also records how `mapCoactB` interacts with the additive structure of linear maps, which is what
makes `B`-equivariant maps closed under sums and composition.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section PiBMod

lemma piBProj_apply {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (i : ι) (x : piBMod R B) :
    (piBProj R B i) x = x i :=
  TauCeti.Comodule.piProj_apply (fun γ ↦ ↥(B γ)) (fun γ ↦ (B γ).instComodule) i x

lemma piBLift_apply {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod R) (M : RationalGL2.BMod R) (f : ∀ i, M ⟶ B i)
    (x : M) (i : ι) :
    ((piBLift R B M f) x) i = f i x :=
  TauCeti.Comodule.piLift_apply (fun γ ↦ ↥(B γ)) (fun γ ↦ (B γ).instComodule) f x i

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

end PiBMod

section Map

/-- `R_poly ⊗ g` for a morphism `g : M ⟶ N` of `B`-modules. -/
def rPolyTensorMap (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (g : M ⟶ N) : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N :=
  rPolyBaseChange (R0Ring sh) sh.r sh.B0 (RationalGL2.toBLinearMap ℤ g)

@[simp]
lemma rPolyTensorMap_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ} (g : M ⟶ N)
    (p : RPoly sh) (m : M) :
    rPolyTensorMap sh g (rPolyTensorTmul p m) = rPolyTensorTmul p (g m) :=
  rPolyBaseChange_tmul (RationalGL2.toBLinearMap ℤ g) p m

/-- `R_poly ⊗ g` for a `ℤ`-linear map `g : M → N` between `B`-modules. -/
def rPolyTensorMapLinear (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (g : ↥M →ₗ[ℤ] ↥N) : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N :=
  rPolyBaseChange (R0Ring sh) sh.r sh.B0 g

lemma rPolyTensorMapLinear_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (g : ↥M →ₗ[ℤ] ↥N) (p : RPoly sh) (m : M) :
    rPolyTensorMapLinear sh g (rPolyTensorTmul p m) = rPolyTensorTmul p (g m) :=
  rPolyBaseChange_tmul _ p m

end Map

section Pi

/-- `R_poly ⊗ ∏ᵢ Bᵢ ≃ ∏ᵢ (R_poly ⊗ Bᵢ)` for a finite family of `B`-modules. -/
def rPolyTensorPiEquiv (sh : MatrixShape) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod ℤ) :
    RPolyTensor sh (piBMod ℤ B) ≃ₗ[RPoly sh] (∀ i : ι, RPolyTensor sh (B i)) :=
  rPolyPiEquiv (R0Ring sh) sh.r sh.B0 B

/-- The components of `rPolyTensorPiEquiv` are induced by the projections of the product. -/
lemma rPolyTensorPiEquiv_apply (sh : MatrixShape) {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : ι → RationalGL2.BMod ℤ) (x : RPolyTensor sh (piBMod ℤ B)) (i : ι) :
    rPolyTensorPiEquiv sh B x i = rPolyTensorMap sh (piBProj ℤ B i) x := by
  induction x using rPolyTensor_induction with
  | htmul p m =>
    rw [rPolyTensorMap_tmul, piBProj_apply]
    exact rPolyPiEquiv_tmul B p m i
  | hadd x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]

end Pi

section Tensor

/-- `R_poly ⊗ (A ⊗ B) ≃ (R_poly ⊗ A) ⊗[R_poly] (R_poly ⊗ B)` for `B`-modules `A`, `B`. -/
def rPolyTensorTensorEquiv (sh : MatrixShape) (A B : RationalGL2.BMod ℤ) :
    RPolyTensor sh (RationalGL2.tensorB ℤ A B) ≃ₗ[RPoly sh]
      (RPolyTensor sh A ⊗[RPoly sh] RPolyTensor sh B) :=
  rPolyTensorEquiv (R0Ring sh) sh.r sh.B0 A B

lemma rPolyTensorTensorEquiv_apply_tmul {sh : MatrixShape} (A B : RationalGL2.BMod ℤ)
    (p : RPoly sh) (a : A) (b : B) :
    rPolyTensorTensorEquiv sh A B (rPolyTensorTmul p (a ⊗ₜ[ℤ] b)) =
      rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul 1 b :=
  rPolyTensorEquiv_tmul A B p a b

lemma rPolyTensorTensorEquiv_symm_tmul {sh : MatrixShape} (A B : RationalGL2.BMod ℤ)
    (p q : RPoly sh) (a : A) (b : B) :
    (rPolyTensorTensorEquiv sh A B).symm
        (rPolyTensorTmul p a ⊗ₜ[RPoly sh] rPolyTensorTmul q b) =
      rPolyTensorTmul (p * q) (a ⊗ₜ[ℤ] b) :=
  rPolyTensorEquiv_symm_tmul A B p q a b

end Tensor

section MapCoactB

variable {R : Type} [CommRing R] {M N P : RationalGL2.BMod R}

lemma mapCoactB_add (f g : ↥M →ₗ[R] ↥N) : mapCoactB (f + g) = mapCoactB f + mapCoactB g :=
  TensorProduct.map_add_left f g LinearMap.id

lemma mapCoactB_neg (f : ↥M →ₗ[R] ↥N) : mapCoactB (-f) = -mapCoactB f :=
  TensorProduct.ext' fun m c ↦ TensorProduct.neg_tmul (f m) c

lemma mapCoactB_comp (f : ↥N →ₗ[R] ↥P) (g : ↥M →ₗ[R] ↥N) :
    mapCoactB (f.comp g) = (mapCoactB f).comp (mapCoactB g) :=
  TensorProduct.ext' fun _ _ ↦ rfl

/-- A morphism of `B`-modules commutes with the coactions. -/
lemma bHom_map_coactB (g : M ⟶ N) :
    mapCoactB (RationalGL2.toBLinearMap R g) ∘ₗ coactB M =
      coactB N ∘ₗ RationalGL2.toBLinearMap R g :=
  g.map_coact

lemma bHom_coactB (g : M ⟶ N) (x : M) :
    mapCoactB (RationalGL2.toBLinearMap R g) (coactB M x) =
      coactB N (RationalGL2.toBLinearMap R g x) :=
  LinearMap.congr_fun (bHom_map_coactB g) x

end MapCoactB

lemma isBEquivRPoly_congr {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    {f g : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N} (h : f = g)
    (hf : IsBEquivRPoly sh M N f) : IsBEquivRPoly sh M N g := by
  subst h; exact hf

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
