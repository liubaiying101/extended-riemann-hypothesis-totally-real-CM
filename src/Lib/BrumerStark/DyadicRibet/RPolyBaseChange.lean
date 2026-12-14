module

public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper3
public import Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper4
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.Tactic.Lemma

/-!
# Base change of `B`-modules to `R_poly`

For a rational `B`-module `M` over `R`, the `B`-module `R_poly ⊗[R] M` is also a module over the
ring `R_poly`, acting on the left tensor factor. This file puts that module structure on the
carrier of `tensorB R (rPolyBMod R R₀ r B₀) M` and transports Mathlib's base-change API to it:

* `rPolyBaseChange`: functoriality in `M` (`LinearMap.baseChange`);
* `rPolyPiEquiv`: compatibility with finite products (`TensorProduct.piRight`);
* `rPolyTensorEquiv`: compatibility with tensor products
  (`TensorProduct.AlgebraTensorModule.distribBaseChange`);
* `rPolyUnitEquiv`: the unit isomorphism `R_poly ⊗[R] R ≃ R_poly`
  (`TensorProduct.AlgebraTensorModule.rid`);
* `rPolyBasis`: an `R`-basis of `M` gives an `R_poly`-basis of `R_poly ⊗[R] M`
  (`Module.Basis.baseChange`).

Everything is stated over a general base ring `R`. There the only `R`-module structure on the
carrier of a `B`-module is the bundled one, so the Mathlib statements apply verbatim. For `R = ℤ`
every additive group carries a second, propositionally equal `ℤ`-module structure; specialising
the general statements avoids ever having to compare the two.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

section General

variable (R R₀ : Type) [CommRing R] [CommRing R₀] [Algebra R R₀] (r : ℕ) (B₀ : Finset (Fin r))

/-- The carrier of the `B`-module `R_poly ⊗[R] M`, regarded as an `R_poly`-module. -/
abbrev RPolyTensorOver (M : RationalGL2.BMod R) : Type :=
  ↥(RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M)

/-- The additive group structure on the carrier of a `B`-module, restated for `R_poly ⊗[R] M`.
Instance search finds this copy without having to re-derive the coalgebra structure of `O(B)`,
which matters for families `fun i ↦ R_poly ⊗[ℤ] M i`. -/
instance (M : RationalGL2.BMod R) : AddCommGroup (RPolyTensorOver R R₀ r B₀ M) :=
  inferInstanceAs
    (AddCommGroup ↥(RationalGL2.tensorB R (RationalGL2.rPolyBMod R R₀ r B₀) M))

/-- `R_poly ⊗[R] M` is an `R_poly`-module through its left factor. -/
instance rPolyTensorModule (M : RationalGL2.BMod R) :
    Module (RationalGL2.rPolyRing R₀ r B₀) (RPolyTensorOver R R₀ r B₀ M) :=
  inferInstanceAs (Module (RationalGL2.rPolyRing R₀ r B₀)
    (RationalGL2.rPolyRing R₀ r B₀ ⊗[R] ↥M))

instance (M : RationalGL2.BMod R) :
    IsScalarTower R (RationalGL2.rPolyRing R₀ r B₀) (RPolyTensorOver R R₀ r B₀ M) :=
  inferInstanceAs (IsScalarTower R (RationalGL2.rPolyRing R₀ r B₀)
    (RationalGL2.rPolyRing R₀ r B₀ ⊗[R] ↥M))

variable {R R₀ r B₀}

/-- The pure tensor `p ⊗ m` in `R_poly ⊗[R] M`. -/
def rPolyTmul {M : RationalGL2.BMod R} (p : RationalGL2.rPolyRing R₀ r B₀) (m : M) :
    RPolyTensorOver R R₀ r B₀ M :=
  (p : ↥(RationalGL2.rPolyBMod R R₀ r B₀)) ⊗ₜ[R] m

section Tmul

variable {M : RationalGL2.BMod R}

lemma rPolyTmul_add (p : RationalGL2.rPolyRing R₀ r B₀) (m₁ m₂ : M) :
    rPolyTmul p (m₁ + m₂) = rPolyTmul p m₁ + rPolyTmul p m₂ :=
  TensorProduct.tmul_add _ _ _

lemma rPolyTmul_zero (p : RationalGL2.rPolyRing R₀ r B₀) : rPolyTmul p (0 : M) = 0 :=
  TensorProduct.tmul_zero _ _

/-- `R_poly` acts on pure tensors by multiplication on the left factor. -/
lemma smul_rPolyTmul (p q : RationalGL2.rPolyRing R₀ r B₀) (m : M) :
    p • rPolyTmul q m = rPolyTmul (p * q) m :=
  show p • (q ⊗ₜ[R] m : RationalGL2.rPolyRing R₀ r B₀ ⊗[R] ↥M) = (p * q) ⊗ₜ[R] m from
    TensorProduct.smul_tmul' p q m

/-- Every element of `R_poly ⊗[R] M` is a sum of pure tensors. -/
@[elab_as_elim]
lemma rPolyTensorOver_induction {motive : RPolyTensorOver R R₀ r B₀ M → Prop}
    (htmul : ∀ (p : RationalGL2.rPolyRing R₀ r B₀) (m : M), motive (rPolyTmul p m))
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (x : RPolyTensorOver R R₀ r B₀ M) : motive x :=
  TensorProduct.inductionOn x htmul hadd

/-- The `R_poly`-action is the left multiplication `lmulRPolyB` used to test `B`-equivariance. -/
lemma lmulRPolyB_eq_smul (p : RationalGL2.rPolyRing R₀ r B₀) (x : RPolyTensorOver R R₀ r B₀ M) :
    lmulRPolyB R R₀ r B₀ M p x = p • x := by
  induction x using rPolyTensorOver_induction with
  | htmul q m => exact (lmulRPolyB_tmul R R₀ r B₀ M p q m).trans (smul_rPolyTmul p q m).symm
  | hadd x y hx hy => rw [map_add, smul_add, hx, hy]

end Tmul

section Restrict

variable {M N : RationalGL2.BMod R}

/-- The `R`-linear map underlying an `R_poly`-linear map `R_poly ⊗[R] M → R_poly ⊗[R] N`. This is
the map whose compatibility with the `B`-coactions is tested. -/
def rPolyRestrict
    (f : RPolyTensorOver R R₀ r B₀ M →ₗ[RationalGL2.rPolyRing R₀ r B₀] RPolyTensorOver R R₀ r B₀ N) :
    RPolyTensorOver R R₀ r B₀ M →ₗ[R] RPolyTensorOver R R₀ r B₀ N :=
  f.restrictScalars R

lemma rPolyRestrict_add
    (f g : RPolyTensorOver R R₀ r B₀ M →ₗ[RationalGL2.rPolyRing R₀ r B₀]
      RPolyTensorOver R R₀ r B₀ N) :
    rPolyRestrict (f + g) = rPolyRestrict f + rPolyRestrict g :=
  rfl

lemma rPolyRestrict_neg
    (f : RPolyTensorOver R R₀ r B₀ M →ₗ[RationalGL2.rPolyRing R₀ r B₀]
      RPolyTensorOver R R₀ r B₀ N) :
    rPolyRestrict (-f) = -rPolyRestrict f :=
  rfl

lemma rPolyRestrict_comp {P : RationalGL2.BMod R}
    (f : RPolyTensorOver R R₀ r B₀ N →ₗ[RationalGL2.rPolyRing R₀ r B₀]
      RPolyTensorOver R R₀ r B₀ P)
    (g : RPolyTensorOver R R₀ r B₀ M →ₗ[RationalGL2.rPolyRing R₀ r B₀]
      RPolyTensorOver R R₀ r B₀ N) :
    rPolyRestrict (f ∘ₗ g) = rPolyRestrict f ∘ₗ rPolyRestrict g :=
  rfl

end Restrict

section BaseChange

variable (R₀ r B₀)

/-- Base change `R_poly ⊗ g` of an `R`-linear map `g : M → N`. -/
def rPolyBaseChange {M N : RationalGL2.BMod R} (g : ↥M →ₗ[R] ↥N) :
    RPolyTensorOver R R₀ r B₀ M →ₗ[RationalGL2.rPolyRing R₀ r B₀] RPolyTensorOver R R₀ r B₀ N :=
  LinearMap.baseChange (RationalGL2.rPolyRing R₀ r B₀) g

variable {R₀ r B₀} {M N : RationalGL2.BMod R}

@[simp]
lemma rPolyBaseChange_tmul (g : ↥M →ₗ[R] ↥N) (p : RationalGL2.rPolyRing R₀ r B₀) (m : M) :
    rPolyBaseChange R₀ r B₀ g (rPolyTmul p m) = rPolyTmul p (g m) :=
  LinearMap.baseChange_tmul g p m

end BaseChange

section Pi

variable (R₀ r B₀) {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → RationalGL2.BMod R)

/-- Base change to `R_poly` commutes with finite products of `B`-modules. -/
def rPolyPiEquiv :
    RPolyTensorOver R R₀ r B₀ (piBMod R B) ≃ₗ[RationalGL2.rPolyRing R₀ r B₀]
      (∀ i : ι, RPolyTensorOver R R₀ r B₀ (B i)) :=
  TensorProduct.piRight R (RationalGL2.rPolyRing R₀ r B₀) (RationalGL2.rPolyRing R₀ r B₀)
    (fun i ↦ ↥(B i))

variable {R₀ r B₀}

@[simp]
lemma rPolyPiEquiv_tmul (p : RationalGL2.rPolyRing R₀ r B₀) (m : piBMod R B) (i : ι) :
    rPolyPiEquiv R₀ r B₀ B (rPolyTmul p m) i = rPolyTmul p (m i) :=
  rfl

end Pi

section Tensor

variable (R₀ r B₀) (M N : RationalGL2.BMod R)

/-- Base change to `R_poly` turns the tensor product of `B`-modules over `R` into the tensor
product over `R_poly`. -/
def rPolyTensorEquiv :
    RPolyTensorOver R R₀ r B₀ (RationalGL2.tensorB R M N) ≃ₗ[RationalGL2.rPolyRing R₀ r B₀]
      (RPolyTensorOver R R₀ r B₀ M ⊗[RationalGL2.rPolyRing R₀ r B₀] RPolyTensorOver R R₀ r B₀ N) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange R (RationalGL2.rPolyRing R₀ r B₀) ↥M ↥N

variable {R₀ r B₀}

@[simp]
lemma rPolyTensorEquiv_tmul (p : RationalGL2.rPolyRing R₀ r B₀) (a : M) (b : N) :
    rPolyTensorEquiv R₀ r B₀ M N (rPolyTmul p (a ⊗ₜ[R] b : ↥(RationalGL2.tensorB R M N))) =
      rPolyTmul p a ⊗ₜ[RationalGL2.rPolyRing R₀ r B₀] rPolyTmul 1 b :=
  rfl

@[simp]
lemma rPolyTensorEquiv_symm_tmul (p q : RationalGL2.rPolyRing R₀ r B₀) (a : M) (b : N) :
    (rPolyTensorEquiv R₀ r B₀ M N).symm
        (rPolyTmul p a ⊗ₜ[RationalGL2.rPolyRing R₀ r B₀] rPolyTmul q b) =
      rPolyTmul (p * q) (a ⊗ₜ[R] b : ↥(RationalGL2.tensorB R M N)) :=
  TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul R
    (RationalGL2.rPolyRing R₀ r B₀) a b p q

end Tensor

section Unit

variable (R R₀ r B₀)

/-- The unit isomorphism `R_poly ⊗[R] R ≃ R_poly`, `p ⊗ c ↦ c • p`. -/
def rPolyUnitEquiv :
    RPolyTensorOver R R₀ r B₀ (RationalGL2.trivialB R) ≃ₗ[RationalGL2.rPolyRing R₀ r B₀]
      RationalGL2.rPolyRing R₀ r B₀ :=
  TensorProduct.AlgebraTensorModule.rid R (RationalGL2.rPolyRing R₀ r B₀)
    (RationalGL2.rPolyRing R₀ r B₀)

end Unit

section Basis

variable (R₀ r B₀) {M : RationalGL2.BMod R} {ι : Type*}

/-- An `R`-basis `b` of `M` gives the `R_poly`-basis `1 ⊗ b i` of `R_poly ⊗[R] M`. -/
def rPolyBasis (b : Module.Basis ι R ↥M) :
    Module.Basis ι (RationalGL2.rPolyRing R₀ r B₀) (RPolyTensorOver R R₀ r B₀ M) :=
  b.baseChange (RationalGL2.rPolyRing R₀ r B₀)

variable {R₀ r B₀}

@[simp]
lemma rPolyBasis_apply (b : Module.Basis ι R ↥M) (i : ι) :
    rPolyBasis R₀ r B₀ b i = rPolyTmul 1 (b i) :=
  Module.Basis.baseChange_apply (RationalGL2.rPolyRing R₀ r B₀) b i

end Basis

section TensorB

/-- Every element of the tensor product `M ⊗ N` of `B`-modules is a sum of pure tensors. -/
@[elab_as_elim]
lemma tensorB_induction {M N : RationalGL2.BMod R}
    {motive : ↥(RationalGL2.tensorB R M N) → Prop}
    (tmul : ∀ (m : M) (n : N), motive (m ⊗ₜ[R] n))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (z : ↥(RationalGL2.tensorB R M N)) : motive z :=
  TensorProduct.inductionOn z tmul add

/-- The tensor product of two morphisms of `B`-modules acts factorwise on pure tensors. -/
lemma tensorB_tensorMap_tmul {M M' N N' : RationalGL2.BMod R} (f : M ⟶ M') (g : N ⟶ N')
    (m : M) (n : N) :
    (TauCeti.Comodule.Hom.tensorMap f g :
        RationalGL2.tensorB R M N ⟶ RationalGL2.tensorB R M' N') (m ⊗ₜ[R] n) =
      f m ⊗ₜ[R] g n :=
  rfl

end TensorB

end General

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
