module

public import Lib.BrumerStark.DyadicRibet.ComplexConstruction
public import Lib.BrumerStark.DyadicRibet.RPolyBaseChange
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# `B`-equivariant complexes of free `R_poly`-modules

The complexes of Theorem 7.1 are complexes of `R_poly`-modules whose terms are of the form
`R_poly ⊗[ℤ] M` for a `B`-module `M`, and whose differentials are `R_poly`-linear and commute with
the `B`-coactions. This file sets up that bookkeeping over `R = ℤ`:

* `RPolyTensor sh M` is `R_poly ⊗[ℤ] M`, an `R_poly`-module that is at the same time the carrier
  of the `B`-module `tensorB ℤ (RPolyBMod sh) M`;
* `IsBEquivRPoly` says that an `R_poly`-linear map between two such modules is `B`-equivariant, and
  `mkRPolyBHom` turns such a map into a morphism of `B`-modules;
* `RPolyBChain` is a complex of `R_poly`-modules together with such a presentation of each term,
  and `toBChainComplex` is the complex of `B`-modules it defines;
* `unitRPolyBChain` is the unit complex `R_poly` in degree `0`.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Matrix TensorProduct

namespace Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper

/-- `R_poly ⊗[ℤ] M` as a module over `R_poly = RPoly sh`. It is the carrier of the `B`-module
`tensorB ℤ (RPolyBMod sh) M`, so its elements can be fed to `B`-module maps and coactions. -/
abbrev RPolyTensor (sh : MatrixShape) (M : RationalGL2.BMod ℤ) : Type :=
  RPolyTensorOver ℤ (R0Ring sh) sh.r sh.B0 M

/-- The pure tensor `p ⊗ m` in `R_poly ⊗[ℤ] M`. -/
def rPolyTensorTmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p : RPoly sh) (m : M) : RPolyTensor sh M :=
  rPolyTmul p m

lemma rPolyTensorTmul_add {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p : RPoly sh) (m₁ m₂ : M) :
    rPolyTensorTmul p (m₁ + m₂) = rPolyTensorTmul p m₁ + rPolyTensorTmul p m₂ :=
  rPolyTmul_add p m₁ m₂

lemma rPolyTensorTmul_zero {sh : MatrixShape} {M : RationalGL2.BMod ℤ} (p : RPoly sh) :
    rPolyTensorTmul p (0 : M) = 0 :=
  rPolyTmul_zero p

lemma rPolyTensor_smul_tmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (p q : RPoly sh) (m : M) :
    p • rPolyTensorTmul q m = rPolyTensorTmul (p * q) m :=
  smul_rPolyTmul p q m

/-- Every element of `R_poly ⊗[ℤ] M` is a sum of pure tensors. -/
@[elab_as_elim]
lemma rPolyTensor_induction {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    {motive : RPolyTensor sh M → Prop}
    (htmul : ∀ (p : RPoly sh) (m : M), motive (rPolyTensorTmul p m))
    (hadd : ∀ x y, motive x → motive y → motive (x + y))
    (x : RPolyTensor sh M) : motive x :=
  rPolyTensorOver_induction htmul hadd x

/-- Pure tensors are additive in the module variable, as a bundled homomorphism. -/
def rPolyTensorTmulHom {sh : MatrixShape} {M : RationalGL2.BMod ℤ} (p : RPoly sh) :
    ↥M →+ RPolyTensor sh M :=
  AddMonoidHom.mk' (rPolyTensorTmul p) (rPolyTensorTmul_add p)

lemma rPolyTensorTmul_sum {sh : MatrixShape} {M : RationalGL2.BMod ℤ} {ι : Type*}
    (p : RPoly sh) (s : Finset ι) (m : ι → M) :
    rPolyTensorTmul p (∑ i ∈ s, m i) = ∑ i ∈ s, rPolyTensorTmul p (m i) :=
  map_sum (rPolyTensorTmulHom p) m s

lemma rPolyTensor_zsmul_tmul {sh : MatrixShape} {M : RationalGL2.BMod ℤ}
    (c : ℤ) (p : RPoly sh) (m : M) :
    rPolyTensorTmul (sh := sh) p (c • m) = c • rPolyTensorTmul (sh := sh) p m :=
  map_zsmul (rPolyTensorTmulHom p) c m

/-- An `R_poly`-linear map `R_poly ⊗ M → R_poly ⊗ N` is `B`-equivariant if its underlying additive
map commutes with the `B`-coactions. -/
def IsBEquivRPoly (sh : MatrixShape) (M N : RationalGL2.BMod ℤ)
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) : Prop :=
  IsBEquivPoly ℤ (R0Ring sh) sh.r sh.B0 M N (rPolyRestrict f)

/-- An `R_poly`-linear map is `B`-equivariant as soon as it commutes with the coaction on the
generators `1 ⊗ m`: both sides are semilinear over the coaction of `R_poly`. -/
lemma isBEquivRPoly_of_one_tmul {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hf_one : ∀ m : M,
      mapCoactB (rPolyRestrict f)
          (coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) M) (rPolyTensorTmul 1 m)) =
        coactB (RationalGL2.tensorB ℤ (RPolyBMod sh) N) (f (rPolyTensorTmul 1 m))) :
    IsBEquivRPoly sh M N f :=
  isBEquiv_of_one_tmul ℤ (R0Ring sh) sh.r sh.B0 M N (rPolyRestrict f)
    (fun p x ↦ (congrArg f (lmulRPolyB_eq_smul p x)).trans
      ((f.map_smul p x).trans (lmulRPolyB_eq_smul p (f x)).symm))
    hf_one

lemma isBEquivRPoly_zero (sh : MatrixShape) (M N : RationalGL2.BMod ℤ) :
    IsBEquivRPoly sh M N (0 : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N) :=
  isBEquivPoly_zero ℤ (R0Ring sh) sh.r sh.B0 M N

/-- A `B`-equivariant `R_poly`-linear map, as a morphism of `B`-modules. -/
def mkRPolyBHom (sh : MatrixShape) {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hf : IsBEquivRPoly sh M N f) :
    RationalGL2.tensorB ℤ (RPolyBMod sh) M ⟶ RationalGL2.tensorB ℤ (RPolyBMod sh) N :=
  mkPolyBHom (rPolyRestrict f) hf

@[simp]
lemma mkRPolyBHom_apply {sh : MatrixShape} {M N : RationalGL2.BMod ℤ}
    (f : RPolyTensor sh M →ₗ[RPoly sh] RPolyTensor sh N)
    (hf : IsBEquivRPoly sh M N f) (x : RPolyTensor sh M) :
    mkRPolyBHom sh f hf x = f x :=
  rfl

/-- A complex `C` of `R_poly`-modules whose term in degree `q` is presented as
`R_poly ⊗[ℤ] base q` for a `B`-module `base q`, such that the differentials are `B`-equivariant in
these presentations. -/
structure RPolyBChain (sh : MatrixShape) where
  base : ℕ → RationalGL2.BMod ℤ
  C : ChainComplex (ModuleCat.{0} (RPoly sh)) ℕ
  equiv : ∀ q : ℕ, RPolyTensor sh (base q) ≃ₗ[RPoly sh] ↥(C.X q)
  diffEquiv : ∀ q : ℕ,
    IsBEquivRPoly sh (base (q + 1)) (base q)
      ((equiv q).symm.toLinearMap.comp ((C.d (q + 1) q).hom.comp (equiv (q + 1)).toLinearMap))

/-- Consecutive differentials of an `RPolyBChain` compose to zero as maps of `B`-modules, because
they do so over `R_poly`. -/
lemma RPolyBChain.mkRPolyBHom_diff_comp {sh : MatrixShape} (P : RPolyBChain sh) (q : ℕ) :
    mkRPolyBHom sh _ (P.diffEquiv (q + 1)) ≫ mkRPolyBHom sh _ (P.diffEquiv q) = 0 := by
  refine extBHom fun x ↦ ?_
  have hdd : (P.C.d (q + 1) q).hom ((P.C.d (q + 2) (q + 1)).hom (P.equiv (q + 2) x)) = 0 := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, P.C.d_comp_d, ModuleCat.hom_zero,
      LinearMap.zero_apply]
  rw [TauCeti.ComoduleCat.comp_apply, mkRPolyBHom_apply, mkRPolyBHom_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hdd, map_zero]
  rfl

/-- The complex of `B`-modules `R_poly ⊗ base q` underlying an `RPolyBChain`. -/
def toBChainComplex {sh : MatrixShape} (P : RPolyBChain sh) :
    ChainComplex (RationalGL2.BMod ℤ) ℕ :=
  ChainComplex.of (fun q ↦ RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base q))
    (fun q ↦ mkRPolyBHom sh _ (P.diffEquiv q)) P.mkRPolyBHom_diff_comp

lemma tensorB_subsingleton_of_right {R : Type} [CommRing R]
    (M N : RationalGL2.BMod R) [Subsingleton N] :
    Subsingleton (RationalGL2.tensorB R M N) := by
  dsimp only [RationalGL2.tensorB]
  refine ⟨fun a b ↦ ?_⟩
  have hz : ∀ z : ↥M ⊗[R] ↥N, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul m n => rw [Subsingleton.elim n 0, TensorProduct.tmul_zero]
    | add _ _ hx hy => rw [hx, hy, add_zero]
  exact (hz a).trans (hz b).symm

lemma toBChainComplex_d {sh : MatrixShape} (P : RPolyBChain sh) (q : ℕ) :
    (toBChainComplex P).d (q + 1) q = mkRPolyBHom sh _ (P.diffEquiv q) :=
  ChainComplex.of_d (fun q ↦ RationalGL2.tensorB ℤ (RPolyBMod sh) (P.base q))
    (fun q ↦ mkRPolyBHom sh _ (P.diffEquiv q)) q

/-- A chain map over `R_poly` that is `B`-equivariant in each degree commutes with the differentials
as a map of `B`-modules. -/
lemma RPolyBChain.mkRPolyBHom_comm {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : P.C ⟶ Q.C)
    (hφ : ∀ q : ℕ, IsBEquivRPoly sh (P.base q) (Q.base q)
      ((Q.equiv q).symm.toLinearMap.comp ((φ.f q).hom.comp (P.equiv q).toLinearMap))) (q : ℕ) :
    mkRPolyBHom sh _ (hφ (q + 1)) ≫ mkRPolyBHom sh _ (Q.diffEquiv q) =
      mkRPolyBHom sh _ (P.diffEquiv q) ≫ mkRPolyBHom sh _ (hφ q) := by
  refine extBHom fun x ↦ ?_
  have hc : (Q.C.d (q + 1) q).hom ((φ.f (q + 1)).hom (P.equiv (q + 1) x)) =
      (φ.f q).hom ((P.C.d (q + 1) q).hom (P.equiv (q + 1) x)) := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, φ.comm (q + 1) q, ModuleCat.hom_comp,
      LinearMap.comp_apply]
  rw [TauCeti.ComoduleCat.comp_apply, TauCeti.ComoduleCat.comp_apply, mkRPolyBHom_apply,
    mkRPolyBHom_apply, mkRPolyBHom_apply, mkRPolyBHom_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  rw [hc]

lemma RPolyBChain.mkRPolyBHom_comm_d {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : P.C ⟶ Q.C)
    (hφ : ∀ q : ℕ, IsBEquivRPoly sh (P.base q) (Q.base q)
      ((Q.equiv q).symm.toLinearMap.comp ((φ.f q).hom.comp (P.equiv q).toLinearMap))) (q : ℕ) :
    mkRPolyBHom sh _ (hφ (q + 1)) ≫ (toBChainComplex Q).d (q + 1) q =
      (toBChainComplex P).d (q + 1) q ≫ mkRPolyBHom sh _ (hφ q) := by
  rw [toBChainComplex_d, toBChainComplex_d]
  exact RPolyBChain.mkRPolyBHom_comm φ hφ q

/-- A chain map over `R_poly` that is `B`-equivariant in each degree, as a chain map of
`B`-modules. -/
def toBChainMap {sh : MatrixShape} {P Q : RPolyBChain sh} (φ : P.C ⟶ Q.C)
    (hφ : ∀ q : ℕ, IsBEquivRPoly sh (P.base q) (Q.base q)
      ((Q.equiv q).symm.toLinearMap.comp ((φ.f q).hom.comp (P.equiv q).toLinearMap))) :
    toBChainComplex P ⟶ toBChainComplex Q :=
  ChainComplex.ofHom (fun q ↦ mkRPolyBHom sh _ (hφ q)) (RPolyBChain.mkRPolyBHom_comm_d φ hφ)

section UnitChain

/-- The `B`-modules underlying the unit complex: the trivial module `ℤ` in degree `0` and the zero
module (an empty product) in positive degrees. -/
def unitBase : ℕ → RationalGL2.BMod ℤ
  | 0 => RationalGL2.trivialB ℤ
  | _ + 1 => piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i)

lemma subsingleton_rPolyTensor_unitBase_succ (sh : MatrixShape) (n : ℕ) :
    Subsingleton (RPolyTensor sh (unitBase (n + 1))) :=
  haveI : Subsingleton (piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i)) :=
    ⟨fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  tensorB_subsingleton_of_right (RPolyBMod sh) (piBMod ℤ (fun i : Fin 0 ↦ Fin.elim0 i))

lemma subsingleton_unitChainComplex_X_succ (R : Type) [CommRing R] (n : ℕ) :
    Subsingleton ↥((unitChainComplex R).X (n + 1)) :=
  inferInstanceAs (Subsingleton PUnit)

lemma unitChainComplex_d (R : Type) [CommRing R] (q : ℕ) :
    (unitChainComplex R).d (q + 1) q = 0 :=
  ChainComplex.of_d (unitChainComplex R).X (fun _ ↦ 0) q

/-- The terms of the unit complex are `R_poly ⊗ ℤ ≃ R_poly` in degree `0` and zero above. -/
def unitEquiv (sh : MatrixShape) :
    ∀ q : ℕ, RPolyTensor sh (unitBase q) ≃ₗ[RPoly sh] ↥((unitChainComplex (RPoly sh)).X q)
  | 0 => rPolyUnitEquiv ℤ (R0Ring sh) sh.r sh.B0
  | n + 1 =>
    haveI := subsingleton_rPolyTensor_unitBase_succ sh n
    haveI := subsingleton_unitChainComplex_X_succ (RPoly sh) n
    LinearEquiv.ofSubsingleton _ _

/-- The differentials of the unit complex vanish, so they are trivially `B`-equivariant. -/
lemma unitEquiv_diff (sh : MatrixShape) (q : ℕ) :
    IsBEquivRPoly sh (unitBase (q + 1)) (unitBase q)
      ((unitEquiv sh q).symm.toLinearMap.comp
        (((unitChainComplex (RPoly sh)).d (q + 1) q).hom.comp
          (unitEquiv sh (q + 1)).toLinearMap)) := by
  rw [unitChainComplex_d, ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.comp_zero]
  exact isBEquivRPoly_zero sh _ _

/-- The unit complex `R_poly` in degree `0`, presented as `R_poly ⊗ ℤ`. -/
def unitRPolyBChain (sh : MatrixShape) : RPolyBChain sh where
  base := unitBase
  C := unitChainComplex (RPoly sh)
  equiv := unitEquiv sh
  diffEquiv := unitEquiv_diff sh

end UnitChain

end Lib.BrumerStark.DyadicRibet.ComplexAcyclicityHelper
